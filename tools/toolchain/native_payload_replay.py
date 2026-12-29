# SPDX-License-Identifier: Apache-2.0
"""Interpret both [copy service](../../examples/copy_service.hf) payload transfers.

Keep the exported register numbers. Specialize the narrow offsets and
loop bounds to the corresponding entry arguments. Registers 20 and 21
are scratch registers beyond both [frames](../rocq/native_payload.v).
"""

from pathlib import Path
from typing import Any, cast

from toolchain import native_stage0_ir, rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

type Row = dict[str, Any]
THEOREMS = ("copy_loop", "submit_copy", "take_copy", "round_trip", "short_stage", "short_destination")


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(f"Stage 0 payload projection: {message}")


def _frame(ir: Row, name: str, width: int, bindings: dict[str, tuple[int, str]]) -> tuple[list[Row], str]:
    function, = [candidate for candidate in ir["functions"] if candidate["name"] == name]
    frame = function["frame"]
    slots = frame["spill_slots"]
    _require(frame["op"] == "frame" and frame["function"] == name and frame["body"]["op"] == "seq"
             and len(slots) == width and all(slot["slot"] == slot_index for slot_index, slot in enumerate(slots))
             and len({slot["name"] for slot in slots}) == width, f"wrong {name} frame")
    for key, (index, mode) in bindings.items():
        slot = slots[index]
        is_capability = key not in ("stageOff", "length", "count", "stagedLen")
        _require(slot == {"name": key, "slot": index, "type": "Span" if is_capability else "usize",
                          "slot_kind": "cap" if is_capability else "int"}, f"wrong {key} slot")
        if mode:
            _require(function["parameters"][index] == {**slot, "mode": mode}, f"wrong {key} mode")
    if name == "CopyStagedPrefix":
        _require(len(function["parameters"]) == 4 and function["result_type"] == "Unit", "wrong prefix signature")
    kinds = "; ".join("SlotCap" if slot["slot_kind"] == "cap" else "SlotInt" for slot in slots)
    return frame["body"]["stmts"], kinds


def _var(node: Row) -> str:
    _require(node["op"] == "var", "expected register")
    return cast("str", node["name"])


def _transfer(rows: list[Row], slots: dict[str, tuple[int, str]], count: str, frame: str) -> str:
    destination_move, destination_spill, source_move, source_spill, copy = rows
    instructions = []
    for move, spill in ((destination_move, destination_spill), (source_move, source_spill)):
        narrow = move["expr"]
        _require(move["op"] == "cap_move" and spill["op"] == "cap_spill"
                 and move["dst"] == spill["src"] and move["slot"] == spill["slot"] == slots[move["dst"]][0]
                 and move["slot_kind"] == spill["slot_kind"] == "cap" and narrow["op"] == "cap_narrow"
                 and narrow["bounds_checked"] is True and narrow["widens_bounds"] is False, "wrong slice or spill")
        offset, width = narrow["args"]
        _require(_var(width) == count, "wrong slice width")
        if offset["op"] == "const_nat":
            _require("constant" not in offset and offset["literal"] == "0", "nonzero local offset")
            offset_term = "0"
        else:
            _require(_var(offset) == "stageOff", "wrong staging offset")
            offset_term = "off"
        dst, src = slots[move["dst"]][0], slots[_var(narrow["cap"])][0]
        instructions.extend((f"(IRCap {dst} {src} (CapNarrow {offset_term} n))", f"(IRSpillCap {dst} {dst})"))
    expr = copy["expr"]
    source, width = expr["args"]
    _require(copy["op"] == "eval_stmt" and expr["op"] == "mem_copyprefix" and _var(width) == count, "wrong copy")
    dst, src = slots[_var(expr["cap"])][0], slots[_var(source)][0]
    result = f"(transfer {dst} {src} n)"
    for action in reversed(instructions):
        result = f"(IRSeq {action} {result})"
    return f"IRFrame [{frame}] {result}"


def project(ir: Row) -> bytes:
    _require(ir["schema"] == 2 and ir["module"] == "Examples.CopyService", "wrong module")
    native_stage0_ir._validate_stage0_ir(ir)
    submit = {"staging": (2, "ref"), "src": (6, "in"), "length": (8, "byval"),
              "stageOff": (12, ""), "stageSub": (16, ""), "srcSub": (17, "")}
    prefix = {"dst": (0, "ref"), "staging": (1, "in"), "stageOff": (2, "byval"),
              "count": (3, "byval"), "dstSub": (4, ""), "stageSub": (5, "")}
    take = {"dst": (3, "ref"), "staging": (2, "in"), "stageOff": (9, ""), "stagedLen": (10, "")}
    writes, caller = _frame(ir, "Submit", 20, submit)
    _require(writes[12]["expr"]["callee"] == "WriteSlotStateBytes"
             and writes[18]["expr"]["callee"] == "WriteU32", "wrong staging boundary")
    staged = _transfer(writes[13:18], submit, "length", caller)
    helper, callee = _frame(ir, "CopyStagedPrefix", 6, prefix)
    *moves, ret = helper
    _require(ret["op"] == "ret" and ret["loans_restored"] is True and ret["value"]["op"] == "const_unit", "wrong return")
    loaded = _transfer(moves, prefix, "count", callee)
    body, _ = _frame(ir, "Take", 17, take)
    call = body[15]["expr"]
    _require(body[14]["op"] == "branch" and body[15]["op"] == "eval_stmt"
             and body[16]["expr"]["callee"] == "StepSlotTransition" and call["op"] == "call_static"
             and call["callee"] == "CopyStagedPrefix" and call["preserves_caller_frame"] is True, "wrong Take call")
    args = []
    _require([_var(arg) for arg in call["args"][2:]] == ["stageOff", "stagedLen"], "wrong Take offset or length")
    for arg, mode in zip(call["args"], ("ref", "in", "", ""), strict=True):
        if mode:
            _require(arg["op"] == "cap_borrow" and arg["mode"] == mode, "wrong borrow mode")
        args.append(f"{take[_var(arg['expr'] if mode else arg)][0]}%nat")
    lines = [
        # REUSE-IgnoreStart
        "(* SPDX-License-Identifier: Apache-2.0 *)",
        # REUSE-IgnoreEnd
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import native_stage0_ir.",
        "Import ListNotations NativeStage0IR.",
        "Definition iteration (dst src : nat) : IRStmt :=",
        "  IRSeq (IRRead 21 src (EVar 20)) (IRSeq (IRWrite dst (EVar 20) (EVar 21))",
        "    (IRValAssign 20 (EBin BAdd (EVar 20) (EConst 1)))).",
        "Definition transfer (dst src n : nat) : IRStmt :=",
        "  IRSeq (IRValAssign 20 (EConst 0)) (IRLoop n (EConst 1) (iteration dst src)).",
        f"Definition staged (off n : nat) := {staged}.",
        f"Definition loaded (off n : nat) := {loaded}.",
        f"Definition take := IRCall 0 [{'; '.join(args)}] 20.",
    ]
    return ("\n".join(lines) + "\n").encode()


def verify_projection(root: Path, projection: bytes) -> list[str]:
    units = [
        ("native_stage0_ir.v", native_stage0_ir.NATIVE_STAGE0_IR_V.read_bytes()),
        ("emitted_payload.v", projection),
        ("native_payload.v", (root / "tools/rocq/native_payload.v").read_bytes()),
    ]
    for name, data in units:
        solver_ledger.check_kernel_profile(data.decode())
        if solver_ledger.ledger(data.decode()):
            raise ValueError(f"{name} introduces solver assumptions")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        units, audit_imports=("native_payload",),
        theorem_refs=[f"NativePayload.{name}" for name in THEOREMS],
        module_name="NativePayload", prefix="holdfast-native-payload-",
    )
    if axioms:
        raise ValueError(f"unexpected payload replay assumptions: {axioms!r}")
    return axioms


def qualify(root: Path) -> dict[str, object]:
    service = native_stage0_ir.lower_source_to_stage0_ir(root, Path("examples/copy_service.hf"), schema=2)
    projection = project(cast("Row", service["erased_ir"]))
    return {
        "accepted": True, "scope": "stage0-schema2-payload-replay",
        "source_sha256": service["source_sha256"], "erased_ir_sha256": sha256_bytes(canonical_bytes(service["erased_ir"])),
        "projection_sha256": sha256_bytes(projection), "function": "CopyStagedPrefix",
        "fragments": ["Submit payload copy", "Take payload call"],
        "theorems": list(THEOREMS), "axioms": verify_projection(root, projection), "production_admission": False,
    }
