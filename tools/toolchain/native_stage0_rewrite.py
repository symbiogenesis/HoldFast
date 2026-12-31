# SPDX-License-Identifier: Apache-2.0
"""Replay a [guarded rewrite](../../docs/extensions/proof-automation-kernel-diversity.md#opt-in-rewrite-lemmas)
on the annotated copy service, including every static consumer of the provider.
"""

from typing import Any, cast

from toolchain import (
    native_service_replay,
    native_stage0_frames,
    native_stage0_ir,
    native_stage0_pipeline,
    native_stage0_projection,
    rocq_cache,
    solver_ledger,
)
from toolchain.elaborate_types import CheckedElaboration
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

type Row = dict[str, Any]

RULE = "StageSpecialize.mask_lt"
_PASSES = ("native_stage0_opt", "native_stage0_control", "native_stage0_loops",
           "native_stage0_specialize", "native_stage0_inline", "native_stage0_pipeline")
_REFS = (RULE, "StageSpecialize.apply_mask_lt", "StageSpecialize.checked",
         "StageSpecialize.verified", "StageInline.call", "StagePipeline.verified",
         "StagePipeline.publication", "local_guard", "rewrite_call", "rewrite_sites", "rewrite_execution")

_HEADER = """(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List NArith.NArith Strings.String.
Require Import native_stage0_ir native_stage0_trace native_stage0_erasure native_stage0_specialize
  native_stage0_pipeline emitted_service projected_frames.
Import NativeStage0IR StagePipeline ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
"""

_APPLIED = """
Theorem local_guard env depth st log t seen :
  StageTrace.traced depth env (IRValAssign 1 (mask 63)) st log = Some (ResOk t, seen) ->
  eval_expr (st_regs t) (EBin BLt (EVar 1) (EConst 64)) = eval_expr (st_regs t) (EConst 1).
Proof.
  exact (StageSpecialize.apply_mask_lt env depth (IRValAssign 1 (mask 63))
    st log t seen 1 63%N 64%N eq_refl eq_refl).
Qed.
"""

_MISSED = r"""
Theorem local_guard :
  let start := mkState (fun _ => 0%N) (fun _ => VInt 64) (init_frame_slots []) (fun _ => false) in
  let result code := option_map (fun r => st_regs (res_state r) 6)
    (eval_stage0 8 (dispatch service_calls) code start) in
  StageSpecialize.post StageSpecialize.empty (IRValAssign 1 (mask 127)) 1 = StageSpecialize.Upper 127 /\
  (127 <? 64)%N = false /\
  result (emit service_calls emitted_SlotIndex) = Some (VInt 0) /\
  result (unchecked 127) = Some (VInt 64).
Proof. vm_compute. repeat split. Qed.
"""


def _registers(ir: Row, site: Row) -> tuple[int, int]:
    """Recover both registers independently of the projected and optimized instruction lists."""
    frame = native_service_replay._Frame(ir, site["function"])
    assignment, = [node for node in native_stage0_ir._collect_ir_nodes(frame.body)
                   if node["op"] == "val_assign" and cast("Row", node["expr"])["site_id"] == site["site_id"]]
    arg, = cast("Row", assignment["expr"])["args"]
    match arg:
        case {"op": "var", "name": "wireIdx"}:
            src = frame.regs["wireIdx"]
        case {"op": "read_field", "target": {"op": "var", "name": "ring"}, "field": str(field)}:
            src = frame.fields[f"ring.{field}"]
        case _:
            raise ValueError("unsupported SlotIndex argument")
    dst = frame.regs[str(assignment["dst"])]
    if type(src) is not int or type(dst) is not int or min(src, dst) < 0:
        raise ValueError("invalid SlotIndex call registers")
    return src, dst


def _proof(ir: Row, site: Row) -> bytes:
    """Compare each source call to its argument and destination after the actual passes."""
    entries = native_service_replay.projected_entries()
    rows = native_stage0_projection.rows(ir, "client", entries)
    applied = site["decision"] == "eliminated"
    mask = site["mask"]
    checks = [
        f"emitted_SlotIndex = slot {mask}",
        f"service_calls 5 = ([],slot {mask},6)",
        f"emit service_calls emitted_SlotIndex = {'unchecked' if applied else 'slot'} {mask}",
    ]
    callers = {call["function"]: call for call in site["calls"]}
    for name, term in entries.items():
        if name == "SlotIndex":
            continue
        operands = "[]"
        if name in callers:
            call = callers[name]
            src, dst = _registers(ir, call)
            call.update(argument_register=src, result_register=dst, decision=site["call_decision"])
            operands = f"[([{src}],{dst})]"
        checks.extend((
            f"calls 5 {term} = {operands}",
            f"copies {term} = []",
            f"calls 5 (emit service_calls {term}) = {'[]' if applied else operands}",
            f"copies (emit service_calls {term}) = {operands if applied else '[]'}",
        ))
    checks.insert(0, "table service_calls 4256 4256 inputs = true")
    application = "slot_copy (dispatch service_calls) arg dst st" if applied else (
        "slot_call (dispatch service_calls) 127%N arg dst st eq_refl")
    proof = [
        _HEADER, _APPLIED if applied else _MISSED,
        "Theorem rewrite_call arg dst st :",
        "  eval_stage0 5 (dispatch service_calls) (emit service_calls (IRCall 5 [arg] dst)) st =",
        f"  slot_result {mask} arg dst st.",
        f"Proof. exact ({application}). Qed.",
        f"Definition inputs := {rows}.",
        "Theorem rewrite_sites :\n  " + " /\\\n  ".join(checks) + ".",
        "Proof. vm_compute. repeat split. Qed.",
        "Theorem rewrite_execution name p st :",
        f"  StageErasure.observe (StageErasure.load_before annotated_json {native_stage0_projection.identity(ir)} 0)",
        "    name p 4256 service_calls st =",
        "  StageErasure.observe (Some (optimized service_calls inputs)) name p 4256 (dispatch service_calls) st.",
        "Proof.",
        "  eapply exports; [exact client_erasure|exact (proj1 projected_frames)|exact (proj1 rewrite_sites)].",
        "Qed.",
    ]
    return ("\n".join(proof) + "\n").encode()


def replay(checked: CheckedElaboration, source: bytes, binding: Row, rule: str, retained: Row | None) -> Row:
    """Rebuild all proof inputs before comparing a retained certificate. Never execute supplied terms."""
    if rule != RULE:
        raise ValueError("unknown Stage 0 rewrite theorem")
    if binding["mask"] not in (63, 127) or binding["capacity"] != 64:
        raise ValueError("expected the copy-service mask 63 or 127 and capacity 64")
    lowered = native_stage0_ir.lower_checked_to_stage0_ir("examples/copy_service.hf", checked, schema=2)
    ir = cast("Row", lowered["erased_ir"])
    site = native_stage0_pipeline._index(ir, binding["mask"], source)
    if (site["source_sha256"] != binding["source_sha256"] or site["guard"]["span"] != binding["guard_span"]
            or site["mask_expression"]["span"] != binding["mask_span"]
            or site["provider"]["declaration"] != binding["declaration"]):
        raise ValueError("mismatched source and Stage 0 rewrite sites")
    frames = native_service_replay.frame_certificate(ir, lowered)
    units = native_service_replay._trace_units(native_service_replay.project(ir))
    imports, refs = native_stage0_frames.attach(units, frames)
    for module in _PASSES:
        path = native_stage0_ir.NATIVE_STAGE0_IR_V.with_name(f"{module}.v")
        units.append((path.name, path.read_bytes()))
    units.append(("slot_rewrite.v", _proof(ir, site)))
    for name, unit in units:
        if solver_ledger.ledger(unit.decode()):
            raise ValueError(f"unexpected solver assumptions in {name}")
    applied = site["mask"] < site["capacity"]
    certificate = {
        **site, "stage": "Stage 0", "pass": "scalar specialization", "theorem": RULE,
        "pattern": "BLt (EVar r) (EConst k)", "replacement": "EConst 1",
        "premise": {"register": 1, "upper": site["mask"], "limit": site["capacity"], "holds": applied},
        "reason": "mask bounds the assigned value below capacity" if applied else "index 64 reaches the fallback",
        "instantiation": "local_guard", "depth": 4256, "annotated_sha256": frames.annotated_sha256,
        "units_sha256": {name: sha256_bytes(data) for name, data in units},
        "theorems": [*refs, *_REFS],
    }
    if retained is not None:
        stage0 = retained.get("stage0")
        if not isinstance(stage0, dict) or canonical_bytes(stage0.get("certificate")) != canonical_bytes(certificate):
            raise ValueError("stale or changed Stage 0 rewrite certificate")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        units, audit_imports=(*imports, *_PASSES, "slot_rewrite"), theorem_refs=certificate["theorems"],
        module_name="SlotRewrite", prefix="holdfast-slot-rewrite-",
    )
    if axioms:
        raise ValueError(f"unexpected Stage 0 rewrite assumptions: {axioms}")
    return {"status": "checked", "axioms": axioms, "certificate": certificate}
