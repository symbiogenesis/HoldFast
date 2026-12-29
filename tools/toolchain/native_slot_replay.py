# SPDX-License-Identifier: Apache-2.0
"""Interpret a closed [copy service](../../examples/copy_service.hf) subset of schema 2.

The [Stage 0 evaluator](../rocq/native_stage0_ir.v) uses scalar registers for
tags. Register 5 holds a call result or conversion operand and 6 the return value.
The only dynamic slice offset is a parameter of the generated statement.
"""

import re
from pathlib import Path
from typing import Any, cast

from toolchain import native_stage0_ir, rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

type Row = dict[str, Any]

_STATES = ("Free", "Writing", "Submitted", "Accepted", "Terminal", "Reclaimed")
_PARAMS = (("current", "SlotState"), ("next", "SlotState"), ("readers", "u32"))
_INDICES = (("produced", "u32"), ("consumed", "u32"))
_SIGNATURES = {
    "CanTransitionSlot": ("bool", _PARAMS),
    "StepSlotTransition": ("SlotState", _PARAMS),
    "SlotStateCode": ("u8", (("state", "SlotState"),)),
    "DecodeSlotState": ("SlotState", (("code", "u8"),)),
    "WriteSlotStateBytes": ("Unit", (("meta", "Span"), ("metaOff", "usize"), ("stateCode", "u8"), ("readers", "u8"))),
    "RingOccupancy": ("u32", _INDICES),
    "ViewValid": ("bool", _INDICES),
    "SlotIndex": ("u32", (("index", "u32"),)),
    "PayloadLimit": ("usize", (("op", "u32"),)),
    "LowByte": ("u8", (("v", "u32"),)),
    "UsizeToU32": ("u32", (("v", "usize"),)),
    "WriteU32": ("Unit", (("buf", "Span"), ("off", "usize"), ("v", "u32"))),
    "ReadU32": ("u32", (("buf", "Span"), ("off", "usize"))),
}
_LOCALS = {
    "WriteSlotStateBytes": (("sub", "Span"),),
    "RingOccupancy": (("raw", "u32"),),
    "SlotIndex": (("raw", "u32"),),
    "LowByte": (("b", "u8"),),
    "UsizeToU32": (("x", "u32"),),
    "WriteU32": (("sub", "Span"),),
    "ReadU32": (("sub", "Span"), ("b0", "u32"), ("b1", "u32"), ("b2", "u32"), ("b3", "u32")),
}
THEOREMS = (
    "slot_guard_terminates", "slot_step_terminates", "slot_encoding", "slot_decode_roundtrip",
    "live_readers_prevent_reclamation", "metadata_execution", "metadata_writes_and_frame",
    "short_metadata_refused", "take_reclaim_guard", "slot_decode_total", "take_requires_read_permission",
    "occupancy_total", "wire_occupancy", "counter_occupancy", "wraparound_distance", "view_valid_total", "slot_index_total",
    "payload_limit_total", "low_byte_total", "usize_conversion_total",
    "read_word_execution", "write_word_execution", "packed_little_endian", "stored_bytes",
    "metadata_word_roundtrip", "short_word_refused", "scan_read_agrees", "denied_word_access",
    "publish_execution", "clear_execution", "record_layout", "record_readback", "disjoint_records",
)


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(f"Stage 0 slot projection: {message}")


def _literal(node: Row) -> int:
    token = node.get("literal")
    _require(node["op"] == "const_nat" and isinstance(token, str)
             and re.fullmatch(r"(?:[0-9]+|0x[0-9a-fA-F]+)", token) is not None, "expected unsigned literal")
    value = int(node["literal"], 16 if node["literal"].startswith("0x") else 10)
    _require(value <= 4096, "literal outside the selected range")
    return value


def _register(node: Row, slots: dict[str, int]) -> int:
    _require(node["op"] == "var" and node["name"] in slots, "unbound frame variable")
    return slots[node["name"]]


def _tag(node: Row) -> int:
    _require(node["ctor"] in _STATES and node.get("bindings", []) == [], "unknown slot tag or payload")
    return _STATES.index(node["ctor"])


def _expr(node: Row, slots: dict[str, int]) -> str:
    match node["op"]:
        case "var":
            return f"(EVar {_register(node, slots)})"
        case "const_nat":
            return f"(EConst {_literal(node)})"
        case "construct_union":
            return f"(EConst {_tag(node)})"
        case "pattern_test":
            return f"(EBin BEq {_expr(node['value'], slots)} (EConst {_tag(node)}))"
        case "scalar_binary" if node["operator"] in ("==", "<", "<=", "&", "|"):
            op = {"==": "BEq", "<": "BLt", "<=": "BLe", "&": "BAnd", "|": "BOr"}[node["operator"]]
            return f"(EBin {op} {_expr(node['left'], slots)} {_expr(node['right'], slots)})"
        case "scalar_intrinsic" if node["intrinsic"] == "WrappingSub":
            arg, = node["args"]
            left, right = _register(node["target"], slots), _register(arg, slots)
            _require(slots.get("produced") == 0 and slots.get("consumed") == 1, "expected u32 wire indices")
            return f"(EBin BAnd (EBin BSub (EBin BAdd (EVar {left}) (EConst 4294967296)) (EVar {right})) (EConst 4294967295))"
        case _:
            raise ValueError(f"unsupported slot expression at {node['site_id']}")


def _return(body: Row) -> Row:
    _require(body["op"] == "seq" and len(body["stmts"]) == 1, "expected one return")
    ret = body["stmts"][0]
    _require(ret["op"] == "ret" and ret["loans_restored"] is True, "expected restored return")
    return cast("Row", ret["value"])


def _branch_match(body: list[Row], slots: dict[str, int]) -> str:
    branch, = body
    _require(branch["op"] == "branch_match", "expected constructor match")
    selector = _expr(branch["scrutinee"], slots)
    arms = branch["arms"]
    _require(sorted(_tag(arm) for arm in arms) == list(range(6)), "incomplete slot arms")
    result = "(IRFailExit 1)"
    for arm in reversed(arms):
        _require(arm["op"] == "branch_arm" and arm["pattern_kind"] == "constructor_pattern", "wrong match arm")
        value = _return(arm["body"])
        if value["op"] == "short_circuit_branch":
            _require(value["operator"] == "&&", "expected short-circuit conjunction")
            left, right = _expr(value["left"], slots), _expr(value["right"], slots)
            action = f"(IRBranch {left} (IRValAssign 6 {right}) (IRValAssign 6 (EConst 0)))"
        else:
            action = f"(IRValAssign 6 {_expr(value, slots)})"
        result = f"(IRBranch (EBin BEq {selector} (EConst {_tag(arm)})) {action} {result})"
    return result


def _branches(body: list[Row], slots: dict[str, int]) -> str:
    *branches, ret = body
    _require(ret["op"] == "ret" and ret["loans_restored"] is True, "expected final return")
    result = f"(IRValAssign 6 {_expr(ret['value'], slots)})"
    for branch in reversed(branches):
        _require(branch["op"] == "branch" and branch["else"]["op"] == "nop", "expected fallthrough")
        cond = branch["cond"]
        called = cond["op"] == "call_static"
        test = "(EVar 5)" if called else _expr(cond, slots)
        value = _expr(_return(branch["then"]), slots)
        result = f"(IRBranch {test} (IRValAssign 6 {value}) {result})"
        if called:
            _require(cond["callee"] == "CanTransitionSlot" and len(cond["args"]) == 3, "unexpected static call")
            args = "; ".join(f"{_register(arg, slots)}%nat" for arg in cond["args"])
            result = f"(IRSeq (IRCall 0 [{args}] 5) {result})"
    return result


def _masked_index(body: list[Row], slots: dict[str, int]) -> str:
    raw, *rest = body
    _require(raw["op"] == "val_assign" and raw["slot_kind"] == "int"
             and raw["slot"] == slots[raw["dst"]] == slots["raw"], "wrong raw index assignment")
    params = {name: slot_index for name, slot_index in slots.items() if name != "raw"}
    return f"(IRSeq (IRValAssign {raw['slot']} {_expr(raw['expr'], params)}) {_branches(rest, slots)})"


def _view_valid(body: Row, slots: dict[str, int]) -> str:
    value = _return(body)
    _require(value["op"] == "scalar_binary" and value["operator"] == "<=", "expected capacity test")
    call = value["left"]
    _require(call["op"] == "call_static" and call["callee"] == "RingOccupancy"
             and call["preserves_caller_frame"] is True and len(call["args"]) == 2, "wrong occupancy call")
    args = "; ".join(f"{_register(arg, slots)}%nat" for arg in call["args"])
    return f"(IRSeq (IRCall 3 [{args}] 5) (IRValAssign 6 (EBin BLe (EVar 5) {_expr(value['right'], slots)})))"


def _conversion(body: list[Row], slots: dict[str, int], target: str, payload: Row) -> str:
    branch, = body
    _require(branch["op"] == "branch_match", "expected conversion arms")
    cast_op = branch["scrutinee"]
    _require(cast_op["op"] == "scalar_intrinsic" and cast_op["intrinsic"] == "TryFrom"
             and cast_op["target"]["op"] == "var" and cast_op["target"]["name"] == target, "wrong conversion")
    success_arm, error_arm = branch["arms"]
    _require(all(arm["op"] == "branch_arm" and arm["pattern_kind"] == "constructor_pattern"
                 for arm in (success_arm, error_arm))
             and success_arm["ctor"] == "Ok" and success_arm["bindings"] == [payload]
             and error_arm["ctor"] == "Err" and error_arm["bindings"] == [None], "wrong conversion payload")
    arg, = cast_op["args"]
    value = _expr(arg, {"v": 0})
    limit = {"u8": 256, "u32": 2**32}[target]
    success = _expr(_return(success_arm["body"]), slots)
    failure = _expr(_return(error_arm["body"]), {"v": 0})
    return (f"(IRSeq (IRValAssign 5 {value}) (IRBranch (EBin BLt (EVar 5) (EConst {limit})) "
            f"(IRSeq (IRValAssign {payload['slot']} (EVar 5)) (IRValAssign 6 {success})) (IRValAssign 6 {failure})))")


def _slice(move: Row, spill: Row, slots: dict[str, int]) -> list[str]:
    narrow = move["expr"]
    _require(move["op"] == "cap_move" and narrow["op"] == "cap_narrow", "missing slice")
    offset, width = narrow["args"]
    _require(_register(offset, slots) == 1 and _register(narrow["cap"], slots) == 0
             and narrow["bounds_checked"] is True and narrow["widens_bounds"] is False, "wrong metadata slice arguments")
    _require(move["slot"] == spill["slot"] == slots[move["dst"]] == slots["sub"] and spill["op"] == "cap_spill"
             and spill["src"] == move["dst"]
             and move["slot_kind"] == spill["slot_kind"] == "cap", "invalid capability slot")
    return [f"(IRCap {move['slot']} 0 (CapNarrow off {_literal(width)}))",
            f"(IRSpillCap {spill['slot']} {slots[spill['src']]})"]


def _sequence(instructions: list[str], result: str) -> str:
    for instruction in reversed(instructions):
        result = f"(IRSeq {instruction} {result})"
    return result


def _shift(node: Row, direction: str) -> tuple[Row, int]:
    if node["op"] != "scalar_intrinsic" or node["intrinsic"] != direction:
        return node, 0
    amount, = node["args"]
    bits = _literal(amount)
    _require(bits in (8, 16, 24), "unsupported u32 byte shift")
    return node["target"], bits


def _metadata(name: str, body: list[Row], slots: dict[str, int]) -> str:
    move, spill, *writes, ret = body
    instructions = _slice(move, spill, slots)
    state = name == "WriteSlotStateBytes"
    width = move["expr"]["args"][1]
    _require((width.get("constant") == "META_STRIDE" if state else _literal(width) == 4)
             and len(writes) == (2 if state else 4), "wrong metadata shape")
    _require(ret["op"] == "ret" and ret["value"]["op"] == "const_unit" and ret["loans_restored"] is True, "expected unit return")
    for write in writes:
        _require(write["op"] == "mem_write", "missing metadata write")
        buffer_register = _register(write["cap"], slots)
        if state:
            value = _expr(write["value"], slots)
        else:
            call = write["value"]
            _require(call["op"] == "call_static" and call["callee"] == "LowByte"
                     and call["preserves_caller_frame"] is True, "wrong byte extraction call")
            arg, = call["args"]
            src, bits = _shift(arg, "ShiftRight")
            source = _register(src, slots)
            _require(source == slots["v"], "wrong word operand")
            if bits:
                instructions.append(f"(IRValAssign 5 (EBin BShiftRight (EVar {source}) (EConst {bits})))")
                source = 5
            instructions.append(f"(IRCall 4 [{source}%nat] 5)")
            value = "(EVar 5)"
        instructions.append(f"(IRWrite {buffer_register} {_expr(write['index'], slots)} {value})")
    return _sequence(instructions, "IRNop")


def _read_word(body: list[Row], slots: dict[str, int]) -> str:
    move, spill, *loads, ret = body
    instructions = _slice(move, spill, slots)
    _require(_literal(move["expr"]["args"][1]) == 4 and len(loads) == 4, "wrong word read shape")
    for byte_index, load in enumerate(loads):
        dst = load["slot"]
        _require(load["op"] == "val_assign" and load["slot_kind"] == "int"
                 and dst == slots[load["dst"]] == slots[f"b{byte_index}"], "invalid byte destination")
        widen, bits = _shift(load["expr"], "ShiftLeft")
        _require(widen["op"] == "scalar_intrinsic" and widen["intrinsic"] == "From"
                 and widen["target"]["op"] == "var" and widen["target"]["name"] == "u32", "wrong byte widening")
        read, = widen["args"]
        _require(read["op"] == "mem_read", "expected a byte read")
        instructions.append(f"(IRRead {dst} {_register(read['cap'], slots)} {_expr(read['index'], slots)})")
        if bits:
            instructions.append(f"(IRValAssign {dst} (EBin BShiftLeft (EVar {dst}) (EConst {bits})))")
    _require(ret["op"] == "ret" and ret["loans_restored"] is True, "expected word return")
    return _sequence(instructions, f"(IRValAssign 6 {_expr(ret['value'], slots)})")


def _take_guard(function: Row) -> str:
    """Project the contiguous reader load through the rejection before the copy."""
    frame = function["frame"]
    slots = {slot["name"]: slot["slot"] for slot in frame["spill_slots"]}
    _require(len(frame["spill_slots"]) == 17 and slots["metaView"] == 12
             and frame["spill_slots"][12]["slot_kind"] == "cap", "wrong Take frame")
    loads, terminal, reclaimed, guard = frame["body"]["stmts"][11:15]
    instructions: list[str] = []

    def read(node: Row, dst: int) -> None:
        _require(node["op"] == "mem_read", "expected a metadata read")
        instructions.append(f"(IRRead {dst} {_register(node['cap'], slots)} {_expr(node['index'], slots)})")

    widen = loads["expr"]
    _require(loads["op"] == "val_assign" and loads["slot"] == slots[loads["dst"]]
             and widen["op"] == "scalar_intrinsic" and widen["intrinsic"] == "From"
             and widen["target"]["name"] == "u32", "wrong reader conversion")
    loaded, = widen["args"]
    read(loaded, loads["slot"])
    for step in (terminal, reclaimed):
        call = step["expr"]
        _require(step["op"] == "val_assign" and step["slot"] == slots[step["dst"]]
                 and call["op"] == "call_static" and call["callee"] == "StepSlotTransition",
                 "wrong Take step call")
        source, target, readers = call["args"]
        if source["op"] == "call_static":
            _require(source["callee"] == "DecodeSlotState", "wrong Take decode")
            metadata, = source["args"]
            read(metadata, 17)
            instructions.append("(IRCall 2 [17%nat] 17)")
            current = 17
        else:
            current = _register(source, slots)
        instructions.append(f"(IRValAssign 18 {_expr(target, slots)})")
        args = f"[{current}%nat; 18%nat; {_register(readers, slots)}%nat]"
        instructions.append(f"(IRCall 1 {args} {step['slot']})")
    cond = guard["cond"]
    reject = _return(guard["then"])
    _require(guard["op"] == "branch" and cond["op"] == "scalar_unary" and cond["operator"] == "!"
             and reject["op"] == "const_bool" and reject["literal"] is False
             and guard["else"]["op"] == "nop", "wrong Take refusal")
    result = f"(IRBranch (EUn UNot {_expr(cond['expr'], slots)}) (IRFailExit 0) IRNop)"
    return _sequence(instructions, result)


def _client_writes(function: Row) -> list[str]:
    """Project the contiguous metadata commit after the payload copy."""
    name = function["name"]
    frame = function["frame"]
    slots = {slot["name"]: slot["slot"] for slot in frame["spill_slots"]}
    _require(len(slots) == len(frame["spill_slots"])
             and all(type(index) is int and index == position for position, index in enumerate(slots.values())),
             "metadata caller needs distinct names and contiguous slots")
    if name == "Submit":
        begin, end, offset, ring_field = 18, 24, 11, "ring.Produced"
        inputs = {"requestId": 4, "op": 5, "length": 8, "stWriting": 15}
    else:
        begin, end, offset, ring_field = 16, 21, 8, "ring.Consumed"
        inputs = {"readers": 13, "stReclaimed": 15}
    inputs.update(meta=1, metaOff=offset)
    _require(len(frame["spill_slots"]) <= 20 and all(slots.get(key) == idx for key, idx in inputs.items())
             and function["parameters"][1] == {"mode": "ref", "name": "meta", "slot": 1, "slot_kind": "cap", "type": "Span"},
             "wrong metadata caller frame")
    body = frame["body"]["stmts"]
    before, after = body[begin - 1], body[end]
    copy = before["expr"]
    _require(before["op"] == "eval_stmt" and (copy["op"] == "mem_copyprefix" if name == "Submit"
             else copy["op"] == "call_static" and copy["callee"] == "CopyStagedPrefix")
             and after["op"] == "place_write" and after["place"] == ring_field, "wrong metadata commit boundary")
    instructions: list[str] = []
    writers: list[str] = []

    def static(call: Row, target: str) -> list[Row]:
        _require(call["op"] == "call_static" and call["callee"] == target
                 and call["preserves_caller_frame"] is True, f"wrong {name} call to {target}")
        return cast("list[Row]", call["args"])

    for stmt in body[begin:end]:
        call = stmt["expr"]
        if stmt["op"] == "val_assign":
            _require(stmt["slot_kind"] == "int" and stmt["dst"] not in inputs
                     and stmt["dst"] in slots and stmt["slot"] == slots[stmt["dst"]], "wrong transition slot")
            current, target, readers = static(call, "StepSlotTransition")
            instructions.extend([
                f"(IRValAssign 20 {_expr(target, slots)})", f"(IRValAssign 21 {_expr(readers, slots)})",
                f"(IRCall 1 [{_register(current, slots)}%nat; 20%nat; 21%nat] {stmt['slot']})",
            ])
            continue
        callee = call["callee"]
        _require(stmt["op"] == "eval_stmt" and callee in ("WriteU32", "WriteSlotStateBytes"), "wrong metadata write")
        cap, off, value, *rest = static(call, callee)
        _require(cap["op"] == "cap_borrow" and cap["mode"] == "ref"
                 and _register(cap["expr"], slots) == 1, "wrong metadata borrow")
        delta = 0
        if off["op"] == "scalar_binary":
            _require(off["operator"] == "+", "wrong offset operator")
            delta, off = _literal(off["right"]), off["left"]
        _require(_register(off, slots) == offset, "wrong offset base")
        instructions.append(f"(IRValAssign 20 (EBin BAdd (EVar {offset}) (EConst {delta})))")
        if callee == "WriteSlotStateBytes":
            state, = static(value, "SlotStateCode")
            readers, = rest
            instructions.extend([f"(IRCall 6 [{_register(state, slots)}%nat] 21)", f"(IRValAssign 22 {_expr(readers, slots)})"])
            args = "1%nat; 20%nat; 21%nat; 22%nat"
        else:
            _require(not rest, "extra word arguments")
            if value["op"] == "call_static":
                length, = static(value, "UsizeToU32")
                instructions.append(f"(IRCall 5 [{_register(length, slots)}%nat] 21)")
            else:
                instructions.append(f"(IRValAssign 21 {_expr(value, slots)})")
            args = "1%nat; 20%nat; 21%nat"
        instructions.append(f"(IRCall {7 + len(writers)} [{args}] 23)")
        specialized = f"(off + {delta})%nat" if delta else "off"
        writers.append(f"emitted_{callee} {specialized}")
    _require(len(writers) == 4, "incomplete metadata commit")
    return [
        f"Definition emitted_{name}_writers (off : nat) : list IRStmt := [{'; '.join(writers)}].",
        f"Definition emitted_{name}_commit : IRStmt := {_sequence(instructions, 'IRNop')}.",
    ]


def project(ir: Row) -> bytes:
    """Translate the erased client frames into the existing capability interpreter."""
    _require(ir["schema"] == 2 and ir["module"] == "Examples.CopyService", "expected schema 2 copy service")
    native_stage0_ir.verify_purecap_frames(ir)
    native_stage0_ir.verify_branch_loan_restoration(ir)
    native_stage0_ir.verify_capability_discipline(ir)
    lines = [
        # REUSE-IgnoreStart
        "(* SPDX-License-Identifier: Apache-2.0 *)",
        # REUSE-IgnoreEnd
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import native_stage0_ir.",
        "Import ListNotations NativeStage0IR.",
    ]
    for name, (result, params) in _SIGNATURES.items():
        function, = [candidate for candidate in ir["functions"] if candidate["name"] == name]
        frame = function["frame"]
        _require(function["result_type"] == result and frame["function"] == name and frame["op"] == "frame"
                 and frame["body"]["op"] == "seq", f"wrong {name} frame")
        expected = [
            {"name": key, "type": slot_type, "slot_kind": "cap" if slot_type == "Span" else "int", "slot": slot_index}
            for slot_index, (key, slot_type) in enumerate(params)
        ]
        span_mode = "in" if name == "ReadU32" else "ref"
        _require(function["parameters"] == [
            {**parameter_slot, "mode": span_mode if parameter_slot["type"] == "Span" else "byval"}
            for parameter_slot in expected
        ],
                 f"wrong {name} parameter modes")
        for key, slot_type in _LOCALS.get(name, ()):
            expected.append({"name": key, "type": slot_type,
                             "slot_kind": "cap" if slot_type == "Span" else "int", "slot": len(expected)})
        _require(frame["spill_slots"] == expected, f"wrong {name} slots")
        for node in native_stage0_ir._collect_ir_nodes(frame):
            if "constant" in node:
                constant = ir["constants"].get(node["constant"])
                _require(constant is not None and node["op"] == "const_nat"
                         and node["literal"] == constant["literal"] and node["type"] == constant["type"],
                         f"stale constant in {name}")
        slots = {slot["name"]: slot["slot"] for slot in frame["spill_slots"]}
        kinds = "; ".join("SlotCap" if slot["slot_kind"] == "cap" else "SlotInt" for slot in frame["spill_slots"])
        body = frame["body"]["stmts"]
        parameter = ""
        if name in ("SlotStateCode", "CanTransitionSlot"):
            term = _branch_match(body, slots)
        elif name in ("RingOccupancy", "SlotIndex"):
            term = _masked_index(body, slots)
        elif name == "ViewValid":
            term = _view_valid(frame["body"], slots)
        elif name in ("LowByte", "UsizeToU32"):
            term = _conversion(body, slots, result, expected[-1])
        elif name in ("WriteSlotStateBytes", "WriteU32", "ReadU32"):
            term = _read_word(body, slots) if name == "ReadU32" else _metadata(name, body, slots)
            parameter = " (off : nat)"
        else:
            term = _branches(body, slots)
        lines.append(f"Definition emitted_{name}{parameter} : IRStmt := IRFrame [{kinds}] {term}.")
    take, = [candidate for candidate in ir["functions"] if candidate["name"] == "Take"]
    lines.append(f"Definition emitted_take_guard : IRStmt := {_take_guard(take)}.")
    submit, = [candidate for candidate in ir["functions"] if candidate["name"] == "Submit"]
    lines.extend(_client_writes(submit))
    lines.extend(_client_writes(take))
    return ("\n".join(lines) + "\n").encode()


def verify_projection(root: Path, projection: bytes) -> list[str]:
    """Run the fixed consumer proofs against a projected module and audit their assumptions."""
    units = [
        ("native_stage0_ir.v", native_stage0_ir.NATIVE_STAGE0_IR_V.read_bytes()),
        ("copy_service_laws.v", (root / "tools/rocq/copy_service_laws.v").read_bytes()),
        ("emitted_slots.v", projection),
        ("native_slot_check.v", (root / "tools/rocq/native_slot_check.v").read_bytes()),
    ]
    for name, data in units:
        solver_ledger.check_kernel_profile(data.decode())
        if solver_ledger.ledger(data.decode()):
            raise ValueError(f"{name} introduces solver assumptions")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        units, audit_imports=("native_slot_check",),
        theorem_refs=[f"NativeSlots.{name}" for name in THEOREMS],
        module_name="NativeSlots", prefix="holdfast-native-slots-",
    )
    if axioms:
        raise ValueError(f"unexpected slot replay assumptions: {axioms!r}")
    return axioms


def project_source(root: Path) -> tuple[dict[str, object], bytes]:
    """Generate the slot unit from the checked copy service for both replay paths."""
    service = native_stage0_ir.lower_source_to_stage0_ir(root, Path("examples/copy_service.hf"), schema=2)
    return service, project(cast("Row", service["erased_ir"]))


def qualify_with_inputs(root: Path) -> tuple[dict[str, object], bytes, dict[str, object]]:
    """Return the actual schema 2 export and Rocq input alongside their proof report."""
    service, projection = project_source(root)
    ir = cast("Row", service["erased_ir"])
    axioms = verify_projection(root, projection)
    return service, projection, {
        "accepted": True, "scope": "stage0-schema2-copy-slot-replay",
        "source_sha256": service["source_sha256"], "erased_ir_sha256": sha256_bytes(canonical_bytes(ir)),
        "projection_sha256": sha256_bytes(projection), "functions": list(_SIGNATURES),
        "fragment": "Take reclamation guard and the Submit and Take metadata commits after payload copy",
        "theorems": list(THEOREMS), "axioms": axioms, "production_admission": False,
    }


def qualify(root: Path) -> dict[str, object]:
    _, _, report = qualify_with_inputs(root)
    return report
