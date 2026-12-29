# SPDX-License-Identifier: Apache-2.0
"""Project the [packet validator](../../examples/first_slice.hf) onto the [Stage 0 evaluator](../rocq/native_stage0_ir.v).

Registers 8 and 9 hold the returned count and capability. The checksum loop
uses register 5 for its byte load. The copy loop uses 5 and 6 for its index
and byte. The scalar payload register selects one of five fixed widths for
the [copy and return](../rocq/native_packet.v) after length validation.
"""

from pathlib import Path
from typing import Any, cast

from toolchain import native_stage0_frames as frames
from toolchain import native_stage0_ir, packet_entry, rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

type Row = dict[str, Any]
type Slots = dict[str, int]

_DST = ("dst", "Span", "ref")
_PKT = ("pkt", "Span", "in")
_COUNT = ("payloadLen", "usize", "byval")
_META = (("magic", "u8"), ("rawLen", "u8"), ("expectedChecksum", "u8"), ("flags", "u8"))
_SIGNATURES = {
    "WritePacket8": ("Unit", (("pkt", "Span", "ref"), *((f"b{i}", "u8", "byval") for i in range(8))), ()),
    "PrepareSliceHeader": ("Span", (_DST,), (("i", "usize"), ("roView", "Span"))),
    "ComputePacketChecksum": ("u8", (_PKT, ("rawLen", "u8", "byval"), _COUNT), (("acc", "u8"), ("i", "usize"))),
    "CopyPacketToDst": ("Unit", (_DST, _PKT, _COUNT), (("payloadView", "Span"), ("pktPayload", "Span"))),
    "PrepareAndValidatePacket": ("Result", (_DST, _PKT), (*_META, ("payloadLen", "usize"), ("actualChecksum", "u8"))),
}
_ERRORS = ("FramingShort", "BadMagicOrFlags", "LengthOutOfBounds", "ChecksumRejected")
THEOREMS = ("validator_execution", "classifier_agrees", "authored_execution", "destination_bytes",
            "untouched_frame", "packet_unchanged", "view_authority")
_HELPER_THEOREMS = ("PacketHelpers.eight_writes", "PacketHelpers.clear_and_narrow")
_TRACE_THEOREMS = ("StageTrace.forget_events", "StageTrace.trace_memory", "packet_accesses")
_FROZEN_IR = "59c5a7dbbdad537f9630a554c459f4d0d2368bf788b6aaee7812f6bd4753283e"
_FROZEN_EVENTS = "856449c9b35b0f711543b0f1f274133f8e2ee303a99dca6f7a4c080da11ab92d"


def _require(condition: bool, detail: str) -> None:
    if not condition:
        raise ValueError(f"Stage 0 packet projection: {detail}")


def _reg(node: Row, slots: Slots) -> int:
    _require(node["op"] == "var" and node["name"] in slots, "unbound register")
    return slots[node["name"]]


def _literal(node: Row) -> int:
    _require(node["op"] == "const_nat" and "constant" not in node, "expected literal")
    value = int(node["literal"], 0)
    _require(0 <= value < 256, "literal exceeds byte range")
    return value


def _expr(node: Row, slots: Slots) -> str:
    match node["op"]:
        case "var":
            return f"(EVar {_reg(node, slots)})"
        case "const_nat":
            return f"(EConst {_literal(node)})"
        case "read_field" if node["field"] == "Length":
            return f"(ECapLen {_reg(node['target'], slots)})"
        case "scalar_binary":
            left, right = _expr(node["left"], slots), _expr(node["right"], slots)
            match node["operator"]:
                case ">":
                    return f"(EBin BLt {right} {left})"
                case "!=":
                    return f"(EUn UNot (EBin BEq {left} {right}))"
                case "+" | "^" | "<" | "==":
                    op = {"+": "BAdd", "^": "BXor", "<": "BLt", "==": "BEq"}[node["operator"]]
                    return f"(EBin {op} {left} {right})"
                case _:
                    pass
        case "scalar_unary" if node["operator"] == "!":
            return f"(EUn UNot {_expr(node['expr'], slots)})"
        case "cap_disjoint":
            other, = node["args"]
            left_cap, right_cap = _reg(node["cap"], slots), _reg(other, slots)
            return (f"(EBin BOr (EBin BLe (EBin BAdd (ECapBase {left_cap}) (ECapLen {left_cap})) (ECapBase {right_cap})) "
                    f"(EBin BLe (EBin BAdd (ECapBase {right_cap}) (ECapLen {right_cap})) (ECapBase {left_cap})))")
        case "scalar_intrinsic" if node["intrinsic"] == "From":
            arg, = node["args"]
            _require(node["target"]["op"] == "var" and node["target"]["name"] == "usize"
                     and _reg(arg, slots) == slots["rawLen"], "expected length widening")
            return _expr(arg, slots)
        case _:
            pass
    raise ValueError(f"unsupported packet expression at {node['site_id']}")


def _seq(items: list[str]) -> str:
    *prefix, result = items
    for term in reversed(prefix):
        result = f"(IRSeq {term} {result})"
    return result


def _read(node: Row, slots: Slots, dst: int) -> str:
    _require(node["op"] == "mem_read", "expected load")
    return f"(IRRead {dst} {_reg(node['cap'], slots)} {_expr(node['index'], slots)})"


def _call(node: Row, slots: Slots, callee: str, result_slot: int) -> str:
    _require(node["op"] == "call_static" and node["callee"] == callee and node["preserves_caller_frame"] is True,
             "expected static call")
    argument_slots = []
    for arg, (_, _, mode) in zip(node["args"], _SIGNATURES[callee][1], strict=True):
        if mode != "byval":
            _require(arg["op"] == "cap_borrow" and arg["mode"] == mode, "wrong borrow mode")
        value = arg if mode == "byval" else arg["expr"]
        argument_slots.append(f"{_reg(value, slots)}%nat")
    return f"(IRCall {0 if callee == 'ComputePacketChecksum' else 1} [{'; '.join(argument_slots)}] {result_slot})"


def _assign(node: Row, slots: Slots) -> str:
    _require(node["op"] == "val_assign" and node["slot_kind"] == "int"
             and node["slot"] == slots[node["dst"]], "wrong assignment")
    dst = slots[node["dst"]]
    expr = node["expr"]
    if expr["op"] == "mem_read":
        return _read(expr, slots, dst)
    if expr["op"] == "call_static":
        return _call(expr, slots, "ComputePacketChecksum", dst)
    return f"(IRValAssign {dst} {_expr(expr, slots)})"


def _single(block: Row) -> Row:
    _require(block["op"] == "seq", "expected block")
    stmt, = block["stmts"]
    return stmt


def _checksum(body: list[Row], slots: Slots) -> str:
    init, loop, ret = body
    _require(loop["op"] == "loop_bounded" and loop["bound_kind"] == "finite_range" and loop["bounded"] is True
             and loop["loans_restored_per_iter"] is True and _literal(loop["start"]) == 0, "wrong loop")
    index_slot, loop_bound = slots[loop["iter"]], _literal(loop["end"])
    guard = _single(loop["body"])
    _require(guard["op"] == "branch" and guard["else"]["op"] == "nop", "expected payload guard")
    store = _single(guard["then"])
    _require(store["op"] == "place_write" and store["operator"] == "=" and store["value"]["op"] == "scalar_binary"
             and store["value"]["operator"] == "^", "expected checksum update")
    read = _read(store["value"]["right"], slots, 5)
    accumulator = _expr(store["value"]["left"], slots)
    update = f"(IRSeq {read} (IRValAssign {slots[store['place']]} (EBin BXor {accumulator} (EVar 5))))"
    step = f"(IRBranch {_expr(guard['cond'], slots)} {update} IRNop)"
    _require(ret["op"] == "ret" and ret["loans_restored"] is True, "wrong checksum return")
    return _seq([_assign(init, slots), f"(IRValAssign {index_slot} (EConst 0))",
                 f"(IRLoop {loop_bound} (EConst 1) (IRSeq {step} (IRValAssign {index_slot} (EBin BAdd (EVar {index_slot}) (EConst 1)))))",
                 f"(IRValAssign 5 {_expr(ret['value'], slots)})"])


def _slice(node: Row, slots: Slots, dst: int) -> str:
    offset, size = node["args"]
    _require(node["op"] == "cap_narrow" and node["bounds_checked"] is True and node["widens_bounds"] is False
             and _reg(size, slots) == slots["payloadLen"], "wrong slice")
    return f"(IRCap {dst} {_reg(node['cap'], slots)} (CapNarrow {_literal(offset)} n))"


def _copy(body: list[Row], slots: Slots) -> str:
    destination_move, destination_spill, source_move, source_spill, action = body
    instructions = []
    for move, spill in ((destination_move, destination_spill), (source_move, source_spill)):
        dest = slots[move["dst"]]
        _require(move["op"] == "cap_move" and spill["op"] == "cap_spill"
                 and move["slot"] == spill["slot"] == dest == slots[spill["src"]]
                 and move["slot_kind"] == spill["slot_kind"] == "cap", "wrong copy spill")
        instructions.extend((_slice(move["expr"], slots, dest), f"(IRSpillCap {dest} {dest})"))
    copy = action["expr"]
    source, size = copy["args"]
    _require(action["op"] == "eval_stmt" and copy["op"] == "mem_copyprefix"
             and _reg(size, slots) == slots["payloadLen"], "wrong prefix copy")
    step = _seq([f"(IRRead 6 {_reg(source, slots)} (EVar 5))",
                 f"(IRWrite {_reg(copy['cap'], slots)} (EVar 5) (EVar 6))",
                 "(IRValAssign 5 (EBin BAdd (EVar 5) (EConst 1)))"])
    return _seq([*instructions, "(IRValAssign 5 (EConst 0))", f"(IRLoop n (EConst 1) {step})"])


def _guard(node: Row, slots: Slots) -> str:
    _require(node["op"] == "branch" and node["else"]["op"] == "nop", "expected refusal branch")
    fail = _single(node["then"])
    value = fail["value"]
    reason, = value["args"]
    _require(fail["op"] == "fail_exit" and fail["loans_restored"] is True and not fail["pending_loans"]
             and value["op"] == "construct_value" and value["ctor"] == "Err"
             and reason["op"] == "construct_union" and reason["ctor"] in _ERRORS, "wrong error return")
    error = f"(IRFailExit {1 + _ERRORS.index(reason['ctor'])})"

    def branch(cond: Row, rest: str) -> str:
        if cond["op"] == "short_circuit_branch" and cond["operator"] == "||":
            return branch(cond["left"], branch(cond["right"], rest))
        return f"(IRBranch {_expr(cond, slots)} {error} {rest})"

    return branch(node["cond"], "IRNop")


def _write(node: Row, slots: Slots) -> str:
    _require(node["op"] == "mem_write", "expected byte write")
    return f"(IRWrite {_reg(node['cap'], slots)} {_expr(node['index'], slots)} {_expr(node['value'], slots)})"


def _writer(body: list[Row], slots: Slots) -> str:
    _require(len(body) == 8, "expected eight packet writes")
    return _seq([_write(row, slots) for row in body])


def _header(body: list[Row], slots: Slots) -> str:
    loop, magic, flags, move, spill, ret = body
    _require(loop["op"] == "loop_bounded" and loop["bound_kind"] == "finite_range" and loop["bounded"] is True
             and loop["loans_restored_per_iter"] is True and _literal(loop["start"]) == 0
             and loop["iter"] == "i" and _expr(loop["end"], slots) == "(ECapLen 0)", "wrong header loop")
    i, view = slots["i"], slots["roView"]
    step = _seq([_write(_single(loop["body"]), slots), f"(IRValAssign {i} (EBin BAdd (EVar {i}) (EConst 1)))"])
    _require(move["op"] == "cap_move" and spill["op"] == "cap_spill"
             and move["dst"] == spill["src"] == "roView" and move["slot"] == spill["slot"] == view
             and move["slot_kind"] == spill["slot_kind"] == "cap", "wrong header spill")
    attenuate = move["expr"]
    _require(attenuate["op"] == "cap_attenuate" and attenuate["raises_perms"] is False
             and attenuate["keep_read"] is True and attenuate["keep_write"] is False, "wrong header permissions")
    narrow = attenuate["cap"]
    _require(narrow["op"] == "cap_narrow" and narrow["bounds_checked"] is True
             and narrow["widens_bounds"] is False, "wrong header slice")
    offset, size = narrow["args"]
    _require(ret["op"] == "ret" and ret["loans_restored"] is True
             and _reg(ret["value"], slots) == view, "wrong header return")
    return _seq([
        f"(IRValAssign {i} (EConst 0))",
        f"(IRLoop capacity (EBin BLt (EVar {i}) {_expr(loop['end'], slots)}) {step})",
        _write(magic, slots), _write(flags, slots),
        f"(IRCap {view} {_reg(narrow['cap'], slots)} (CapNarrow {_literal(offset)} {_literal(size)}))",
        f"(IRCap {view} {view} (CapAttenuate true false))",
        f"(IRSpillCap {view} {view})",
    ])


def _validator(body: list[Row], slots: Slots) -> str:
    (framing, scrub, magic, raw_length, expected_checksum, flags, widen_length,
     header, extent, compute_checksum, check_checksum, *writes, copy, ret) = body
    fill = scrub["expr"]
    _require(scrub["op"] == "eval_stmt" and fill["op"] == "mem_fill", "wrong scrub")
    offset, count, byte = fill["args"]
    start, width = _literal(offset), _literal(count)
    clear = [f"(IRWrite {_reg(fill['cap'], slots)} (EConst {start+i}) {_expr(byte, slots)})" for i in range(width)]
    actions = [
        _guard(framing, slots), _seq(clear),
        *(_assign(row, slots) for row in (magic, raw_length, expected_checksum, flags, widen_length)),
        _guard(header, slots), _guard(extent, slots), _assign(compute_checksum, slots), _guard(check_checksum, slots),
    ]
    actions.extend(_write(store, slots) for store in writes)
    _require(copy["op"] == "eval_stmt", "missing copy")
    actions.append(_call(copy["expr"], slots, "CopyPacketToDst", 8))
    ok = ret["value"]
    packet, = ok["args"]
    amount, borrow = packet["args"]
    view = borrow["expr"]
    _require(ret["op"] == "ret" and ret["loans_restored"] is True and ok["op"] == "construct_value"
             and ok["ctor"] == "Ok" and packet["op"] == "construct_value" and packet["ctor"] == "ValidatedPacket"
             and borrow["op"] == "cap_borrow" and borrow["mode"] == "in"
             and view["op"] == "cap_attenuate" and view["raises_perms"] is False, "wrong validated view")
    _require(type(view["keep_read"]) is bool and type(view["keep_write"]) is bool, "wrong view permissions")
    narrow = _slice(view["cap"], slots, 9)
    actions.extend([f"(IRValAssign 8 {_expr(amount, slots)})", f"(width_case {slots['payloadLen']} (fun n => {narrow}))",
                    f"(IRCap 9 9 (CapAttenuate {str(view['keep_read']).lower()} {str(view['keep_write']).lower()}))"])
    return _seq(actions)


def project(ir: Row) -> bytes:
    """Emit every packet function. Header register 2 is its read-only result."""
    _require(ir["schema"] == 2 and ir["module"] == "HoldFast.FirstSlice", "expected schema 2 packet")
    native_stage0_ir._validate_stage0_ir(ir)
    lines = [
        # REUSE-IgnoreStart
        "(* SPDX-License-Identifier: Apache-2.0 *)",
        # REUSE-IgnoreEnd
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import native_stage0_ir.",
        "Import ListNotations NativeStage0IR.",
        "Definition width_case (r : nat) (code : nat -> IRStmt) : IRStmt :=",
        "  fold_right (fun n rest => IRBranch (EBin BEq (EVar r) (EConst (N.of_nat n))) (code n) rest)",
        "    (IRFailExit 5) (seq 0 5).",
    ]
    for name, (result, params, local_slots) in _SIGNATURES.items():
        function, = [candidate for candidate in ir["functions"] if candidate["name"] == name]
        frame = function["frame"]
        _require(function["result_type"] == result and frame["op"] == "frame" and frame["function"] == name
                 and frame["body"]["op"] == "seq" and frame["loan_disciplined"] is True, f"wrong {name} frame")
        shape = [(slot_name, slot_type) for slot_name, slot_type, _ in params] + list(local_slots)
        slots = {slot_name: slot_index for slot_index, (slot_name, _) in enumerate(shape)}
        expected = [
            {"name": slot_name, "type": slot_type, "slot": slots[slot_name],
             "slot_kind": "cap" if slot_type == "Span" else "int"}
            for slot_name, slot_type in shape
        ]
        _require(frame["spill_slots"] == expected and function["parameters"] == [
            {**expected[slot_index], "mode": mode} for slot_index, (_, _, mode) in enumerate(params)
        ], f"wrong {name} slots or parameter modes")
        kinds = "; ".join("SlotCap" if slot_type == "Span" else "SlotInt" for _, slot_type in shape)
        emit = {"WritePacket8": _writer, "PrepareSliceHeader": _header, "ComputePacketChecksum": _checksum,
                "CopyPacketToDst": _copy, "PrepareAndValidatePacket": _validator}[name]
        body = emit(frame["body"]["stmts"], slots)
        if name == "CopyPacketToDst":
            body = f"(width_case {slots['payloadLen']} (fun n => {body}))"
        binder = " (capacity : nat)" if name == "PrepareSliceHeader" else ""
        lines.append(f"Definition emitted_{name}{binder} : IRStmt := IRFrame [{kinds}] {body}.")
    return ("\n".join(lines) + "\n").encode()


def project_source(root: Path) -> tuple[Row, bytes]:
    packet = native_stage0_ir.lower_source_to_stage0_ir(root, Path("examples/first_slice.hf"), schema=2)
    return packet, project(cast("Row", packet["erased_ir"]))


def _observations() -> bytes:
    """Rebuild the pinned consumer's packet_memory from [caller scenarios](packet_entry.py)."""
    cases = []
    traces = {}
    for case in packet_entry.SCENARIOS:
        pkt, dst = bytes.fromhex(case.packet), bytes.fromhex(case.before)
        p = case.packet_offset
        memory = bytearray(packet_entry.ARENA_BYTES)
        memory[64:64 + len(dst)] = dst
        memory[p:p + len(pkt)] = pkt
        _require(memory[64:64 + len(dst)] == dst, "inconsistent overlapping arguments")
        events = []
        if case.read_bytes:
            events.extend(("W", 64 + i, 0) for i in range(8))
            events.extend(("R", p + i, pkt[i]) for i in range(case.read_bytes))
        if not case.error:
            events.extend(("W", 64 + i, pkt[i]) for i in range(4))
            for i in range(4, 4 + case.copied):
                events.extend((("R", p + i, pkt[i]), ("W", 64 + i, pkt[i])))
        traces[case.name] = events
        log = "; ".join(f"{'Read' if op == 'R' else 'Write'} {a} {v}" for op, a, v in events)
        arena = "; ".join(map(str, memory))
        cases.append(f"  run_packet [{arena}] {len(dst)} {p} {len(pkt)} = Some [{log}]")
    _require(sha256_bytes(canonical_bytes(traces)) == _FROZEN_EVENTS, "ordered caller accesses changed")
    proof = """(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard emitted_packet native_packet.
Import ListNotations NativeStage0IR StageTrace.
Definition run_packet (arena : list N) dl p pl :=
  let st := mkState (fun i => nth i arena 0%N) (fun _ => VInt 0)
                    (init_frame_slots []) (fun i => (p <=? i)%nat && (i <? p + pl)%nat) in
  let initial := NativePacket.entry st 64 dl p pl in
  match StageGuard.execute 4096%N (fun i => i) 48 NativePacket.calls emitted_PrepareAndValidatePacket initial with
  | Some (ResOk _, events) | Some (ResErrExit _ _, events) => Some (rev events)
  | _ => None
  end.
Theorem packet_accesses :
"""
    return (proof + " /\\\n".join(cases) + ".\nProof. vm_compute. repeat split. Qed.\n").encode()


def frame_certificate(ir: Row, source: Row | None = None) -> frames.Certificate:
    return frames.certificate(ir, {name: f"emitted_{name}" for name in _SIGNATURES},
                              "NativePacket.calls", "emitted_packet native_packet",
                              ("ComputePacketChecksum", "CopyPacketToDst"), capacity_parameter="PrepareSliceHeader",
                              source=source)


def verify_projection(root: Path, projection: bytes, bounds: frames.Certificate | None = None) -> list[str]:
    units = [
        ("native_stage0_ir.v", native_stage0_ir.NATIVE_STAGE0_IR_V.read_bytes()),
        ("native_stage0_trace.v", (root / "tools/rocq/native_stage0_trace.v").read_bytes()),
        ("native_stage0_guard.v", (root / "tools/rocq/native_stage0_guard.v").read_bytes()),
        ("packet_span_layout.v", (root / "tools/rocq/packet_span_layout.v").read_bytes()),
        ("packet_authored_core.v", (root / "tools/rocq/packet_authored_core.v").read_bytes()),
        ("emitted_packet.v", projection),
        ("native_packet.v", (root / "tools/rocq/native_packet.v").read_bytes()),
        ("observed_packet.v", _observations()),
        ("native_stage0_packet_helpers.v", (root / "tools/rocq/native_stage0_packet_helpers.v").read_bytes()),
    ]
    imports, refs = frames.attach(units, bounds)
    for name, data in units:
        solver_ledger.check_kernel_profile(data.decode())
        if solver_ledger.ledger(data.decode()):
            raise ValueError(f"{name} introduces solver assumptions")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        units, audit_imports=("native_packet", "native_stage0_trace", "observed_packet", "native_stage0_packet_helpers", *imports),
        theorem_refs=[*refs, *_HELPER_THEOREMS, *_TRACE_THEOREMS, *(f"NativePacket.{name}" for name in THEOREMS)],
        module_name="NativePacket", prefix="holdfast-native-packet-",
    )
    if axioms:
        raise ValueError(f"unexpected packet replay assumptions: {axioms!r}")
    return axioms


def qualify_with_frames(root: Path) -> tuple[bytes, dict[str, object]]:
    packet, projection = project_source(root)
    digest = sha256_bytes(canonical_bytes(packet["erased_ir"]))
    _require(digest == _FROZEN_IR, "erased module differs from the independent packet replay")
    bounds = frame_certificate(packet["erased_ir"], packet)
    axioms = verify_projection(root, projection, bounds)
    return bounds.unit, {
        "accepted": True, "scope": "stage0-schema2-packet-replay",
        "source_sha256": packet["source_sha256"], "erased_ir_sha256": digest,
        "frames": bounds.report(),
        "helper_probes": {"theorems": list(_HELPER_THEOREMS), "cases": 4},
        "ordered_accesses": {"packet_memory_sha256": _FROZEN_EVENTS, "cases": len(packet_entry.SCENARIOS),
                             "proof_sha256": sha256_bytes(_observations()), "theorems": list(_TRACE_THEOREMS)},
        "projection_sha256": sha256_bytes(projection), "functions": list(_SIGNATURES),
        "theorems": list(THEOREMS), "axioms": axioms, "production_admission": False,
    }


def qualify(root: Path) -> dict[str, object]:
    _, report = qualify_with_frames(root)
    return report
