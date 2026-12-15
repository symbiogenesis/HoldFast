# SPDX-License-Identifier: Apache-2.0
"""Interpret a closed [copy service](../../examples/copy_service.hf) subset of schema 2.

The [Stage 0 evaluator](../rocq/native_stage0_ir.v) uses scalar registers for
tags. Register 5 carries the one call result and 6 the enclosing return value.
The only dynamic slice offset is a parameter of the generated statement.
"""

from pathlib import Path
from typing import Any, cast

from toolchain import native_stage0_ir, rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

type Row = dict[str, Any]

_STATES = ("Free", "Writing", "Submitted", "Accepted", "Terminal", "Reclaimed")
_PARAMS = (("current", "SlotState"), ("next", "SlotState"), ("readers", "u32"))
_SIGNATURES = {
    "CanTransitionSlot": ("bool", _PARAMS),
    "StepSlotTransition": ("SlotState", _PARAMS),
    "SlotStateCode": ("u8", (("state", "SlotState"),)),
    "DecodeSlotState": ("SlotState", (("code", "u8"),)),
    "WriteSlotStateBytes": ("Unit", (("meta", "Span"), ("metaOff", "usize"), ("stateCode", "u8"), ("readers", "u8"))),
}
THEOREMS = (
    "slot_guard_terminates", "slot_step_terminates", "slot_encoding", "slot_decode_roundtrip",
    "live_readers_prevent_reclamation", "metadata_execution", "metadata_writes_and_frame",
    "short_metadata_refused", "take_reclaim_guard", "slot_decode_total", "take_requires_read_permission",
)


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(f"Stage 0 slot projection: {message}")


def _literal(node: Row) -> int:
    _require(node["op"] == "const_nat" and node["literal"].isascii() and node["literal"].isdecimal(), "expected unsigned literal")
    value = int(node["literal"])
    _require(value <= 255, "literal outside the selected range")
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
        case "scalar_binary" if node["operator"] == "==":
            return f"(EBin BEq {_expr(node['left'], slots)} {_expr(node['right'], slots)})"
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


def _metadata(body: list[Row], slots: dict[str, int], stride: Row) -> str:
    move, spill, first, second, ret = body
    narrow = move["expr"]
    _require(move["op"] == "cap_move" and narrow["op"] == "cap_narrow", "missing slice")
    offset, width = narrow["args"]
    _require(_register(offset, slots) == 1 and width["constant"] == "META_STRIDE"
             and (width["type"], width["literal"]) == (stride["type"], stride["literal"]), "wrong metadata slice arguments")
    _require(move["slot"] == spill["slot"] == slots[move["dst"]] == 4 and spill["op"] == "cap_spill"
             and spill["src"] == move["dst"]
             and move["slot_kind"] == spill["slot_kind"] == "cap", "invalid capability slot")
    _require(ret["op"] == "ret" and ret["value"]["op"] == "const_unit" and ret["loans_restored"] is True, "expected unit return")
    result = "IRNop"
    for write in (second, first):
        _require(write["op"] == "mem_write", "missing metadata write")
        reg = _register(write["cap"], slots)
        result = f"(IRSeq (IRWrite {reg} {_expr(write['index'], slots)} {_expr(write['value'], slots)}) {result})"
    result = f"(IRSeq (IRSpillCap {spill['slot']} {slots[spill['src']]}) {result})"
    return f"(IRSeq (IRCap {move['slot']} {_register(narrow['cap'], slots)} (CapNarrow off {_literal(width)})) {result})"


def _take_guard(fn: Row) -> str:
    """Project the contiguous reader load through the rejection before the copy."""
    frame = fn["frame"]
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
    for instruction in reversed(instructions):
        result = f"(IRSeq {instruction} {result})"
    return result


def project(ir: Row) -> bytes:
    """Translate the erased client frames into the existing capability interpreter."""
    _require(ir["schema"] == 2 and ir["module"] == "Examples.CopyService", "expected schema 2 copy service")
    native_stage0_ir.verify_purecap_frames(ir)
    native_stage0_ir.verify_branch_loan_restoration(ir)
    native_stage0_ir.verify_capability_discipline(ir)
    lines = [
        "(* SPDX-License-Identifier: Apache-2.0 *)",
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import native_stage0_ir.",
        "Import ListNotations NativeStage0IR.",
    ]
    for name, (result, params) in _SIGNATURES.items():
        fn, = [f for f in ir["functions"] if f["name"] == name]
        frame = fn["frame"]
        _require(fn["result_type"] == result and frame["function"] == name and frame["op"] == "frame"
                 and frame["body"]["op"] == "seq", f"wrong {name} frame")
        expected = [
            {"name": key, "type": ty, "slot_kind": "cap" if ty == "Span" else "int", "slot": i}
            for i, (key, ty) in enumerate(params)
        ]
        _require(fn["parameters"] == [{**p, "mode": "ref" if p["type"] == "Span" else "byval"} for p in expected],
                 f"wrong {name} parameter modes")
        if name == "WriteSlotStateBytes":
            expected.append({"name": "sub", "type": "Span", "slot_kind": "cap", "slot": 4})
        _require(frame["spill_slots"] == expected, f"wrong {name} slots")
        slots = {slot["name"]: slot["slot"] for slot in frame["spill_slots"]}
        kinds = "; ".join("SlotCap" if slot["slot_kind"] == "cap" else "SlotInt" for slot in frame["spill_slots"])
        body = frame["body"]["stmts"]
        parameter = ""
        if name in ("SlotStateCode", "CanTransitionSlot"):
            term = _branch_match(body, slots)
        elif name == "WriteSlotStateBytes":
            term = _metadata(body, slots, ir["constants"]["META_STRIDE"])
            parameter = " (off : nat)"
        else:
            term = _branches(body, slots)
        lines.append(f"Definition emitted_{name}{parameter} : IRStmt := IRFrame [{kinds}] {term}.")
    take, = [f for f in ir["functions"] if f["name"] == "Take"]
    lines.append(f"Definition emitted_take_guard : IRStmt := {_take_guard(take)}.")
    return ("\n".join(lines) + "\n").encode()


def verify_projection(root: Path, projection: bytes) -> list[str]:
    """Run the fixed consumer proofs against a projected module and audit their assumptions."""
    units = [
        ("native_stage0_ir.v", native_stage0_ir.NATIVE_STAGE0_IR_V.read_bytes()),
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


def qualify(root: Path) -> dict[str, object]:
    service, projection = project_source(root)
    ir = cast("Row", service["erased_ir"])
    axioms = verify_projection(root, projection)
    return {
        "accepted": True, "scope": "stage0-schema2-copy-slot-replay",
        "source_sha256": service["source_sha256"], "erased_ir_sha256": sha256_bytes(canonical_bytes(ir)),
        "projection_sha256": sha256_bytes(projection), "functions": list(_SIGNATURES),
        "fragment": "Take: metadata reads through the reclamation guard",
        "theorems": list(THEOREMS), "axioms": axioms, "production_admission": False,
    }
