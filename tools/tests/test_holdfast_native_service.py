# SPDX-License-Identifier: Apache-2.0
"""Stage 0 service execution and independent consumer controls."""

import copy
import io
import json
import shutil
from contextlib import redirect_stdout
from dataclasses import replace
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import native_service_observations as observations
from toolchain import native_service_replay as service
from toolchain import native_slot_replay, native_stage0_ir
from toolchain.cli import holdfast_parser
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

ROOT = TOOLS.parent


def _service_case() -> None:
    output = io.StringIO()
    with temporary_directory() as work, redirect_stdout(output):
        path = work / "service-frames.v"
        status = holdfast_parser.main(["check-native-ir", "--service", "--frames-output", str(path)])
        ensure(status == 0, "service replay failed")
        frames = path.read_bytes()
    report = json.loads(output.getvalue())
    source = ROOT / "examples/copy_service.hf"
    lowered = native_stage0_ir.lower_source_to_stage0_ir(ROOT, source, schema=2)
    ir = cast("service.Row", lowered["erased_ir"])
    with patch.object(native_stage0_ir, "_frame_rows", wraps=native_stage0_ir._frame_rows) as index:
        projected, slots = service.project_with_slots(ir)
    ensure(index.call_count == 1, "the service and its slots must validate the same module once")
    ensure(projected.startswith(slots) and slots == native_slot_replay.project(ir),
           "service slot bytes differ from standalone replay")
    trace = report["ordered_accesses"]
    bounds = report["frames"]["static_frame_bounds"]
    ensure(
        report["accepted"] and report["axioms"] == [] and not report["production_admission"]
        and report["source_sha256"] == sha256_bytes(source.read_bytes())
        and report["erased_ir_sha256"] == sha256_bytes(canonical_bytes(ir))
        and report["projection_sha256"] == sha256_bytes(projected)
        and report["frames"]["proof_sha256"] == sha256_bytes(frames)
        and frames == service.frame_certificate(ir, lowered).unit
        and report["frames"]["annotated_sha256"] == sha256_bytes(canonical_bytes(lowered["pre_erasure_ir"]))
        and set(report["frames"]["projected_functions"]) == set(bounds) == {fn["name"] for fn in ir["functions"]}
        and {"StageProjection.observations", "StageExport.observations", "StageAuthority.represented_execution",
             "StageAuthority.frame_trace", "StageGuard.exact_run", "StageEntry.publication", "StageDepth.refusal",
             "StageErasure.execution", "client_erasure", "client_histories"}
        <= set(report["frames"]["theorems"])
        and bounds["Submit"] == {"frames": 4, "slots": 51, "cap_slots": 12, "int_slots": 39}
        and bounds["Take"] == {"frames": 3, "slots": 32, "cap_slots": 8, "int_slots": 24}
        and report["trace_theorems"] == ["StageTrace.forget_events", "StageTrace.trace_memory"]
        and trace["frozen"] == {
            "calls": 1200, "arena_accesses": 153526,
            "cases_sha256": "d38f78a4ccf5581e2d2c2953073dfb44560b6b9a0c3f7196b29ee7f5edc7b82c",
            "arena_accesses_sha256": "6b1636e746da19527b8ee3deb9cffdfba56ad72cc810602e1c20e70eedf626ac",
        }
        and trace["controls"] == {
            "calls": 6, "arena_accesses": 132,
            "cases_sha256": "f4848d0d4e27ca9ffe9d8090c0f2dd8c97402a70643d55ea18ee54c7baa2edbc",
            "arena_accesses_sha256": "fa3e5cfd02af3b658cbed7c8d7173d00feba5fb7455de307d6d2dbd5cd09b9bc",
        }
        and {"Submit", "Take", "CanSubmit", "CanTake", "HasLiveRequestId", "ReadU32"} <= set(report["functions"])
        and report["theorems"] == [
            "scan_execution", "scan_membership", "scan_wrapped", "service_round_trip", "service_refusals",
            "generation_execution", "generation_exits", "service_counter_wrap",
            "can_take", "can_submit", "submission_law", "retrieval_law", "submit_refused", "take_refused",
            "transfer", "take_success", "submit_success", "submit_queue", "take_queue", "staged_round_trip",
            "reconstruct", "submit_preserves", "take_preserves", "empty_ring", "projection_exact",
            "successive_calls", "wrapped_history",
        ], f"incomplete replay report: {report}",
    )
    proof = service.frame_certificate(ir)
    # Keep the Python projection, static call graph and observed outputs
    # fixed. The reader must still bind a nested address and a borrow mode.
    for control in ("offset", "mode", "constant"):
        stale = copy.deepcopy(ir)
        rows = {fn["name"]: fn["frame"]["body"]["stmts"] for fn in stale["functions"]}
        if control == "offset":
            rows["ReadU32"][2]["expr"]["args"][0]["index"]["literal"] = "1"
        elif control == "constant":
            stale["constants"]["META_BYTES"]["literal"] = "1023"
        else:
            rows["Take"][8]["expr"]["args"][0]["mode"] = "ref"
        with raises(RuntimeError, msg=f"accepted stale service {control}") as failure:
            service.verify_projection(ROOT, projected, service.frame_certificate(stale))
        ensure("projected_frames.v" in str(failure.exception), f"wrong service {control} refusal: {failure.exception}")
    for before, after in (
        (b"service_trial 2 true = None", b"service_trial 2 false = None"),
        (b"StageDepth.within service_calls service_Submit 4256", b"StageDepth.within service_calls service_Submit 4096"),
        (b"service_Submit 4 51 12 39", b"service_Submit 4 50 12 39"),
        (b"shape emitted_ViewValid [SlotInt; SlotInt] [3]", b"shape emitted_ViewValid [SlotInt; SlotInt] [2]"),
    ):
        ensure(proof.unit.count(before) == 1, "ambiguous frame claim")
        with raises(RuntimeError, msg="accepted a changed frame claim") as failure:
            service.verify_projection(ROOT, projected, replace(proof, unit=proof.unit.replace(before, after)))
        ensure("projected_frames.v" in str(failure.exception), f"wrong frame refusal: {failure.exception}")
    cyclic = copy.deepcopy(ir)
    submit, = [fn for fn in cyclic["functions"] if fn["name"] == "Submit"]
    call = next(row for row in native_stage0_ir._collect_ir_nodes(submit["frame"]) if row["op"] == "call_static")
    call["callee"] = "Submit"
    with raises(ValueError, msg="accepted a recursive frame") as recursive:
        service.frame_certificate(cyclic)
    ensure("recursive" in str(recursive.exception), f"wrong cycle refusal: {recursive.exception}")
    # An extra payload load leaves all final scalar outputs and bytes unchanged.
    read = b"(IRRead 81 src (EBin BAdd start (EVar 80)))"
    ensure(projected.count(read) == 1, "ambiguous payload read")
    extra = projected.replace(read, b"(IRSeq " + read + b" " + read + b")")
    with raises(ValueError, msg="accepted an extra service read") as failure:
        observations.compare(ROOT, service._trace_units(extra))
    ensure("ordered arena accesses differ" in str(failure.exception), f"wrong event refusal: {failure.exception}")
    initial = next(observations._frozen())
    for row, reason in ((b"[[1,0,0,0],[]]", "scalar response"), (b"[[1,0,0,1],[]]", "case inventory")):
        with raises(ValueError, msg=f"accepted changed {reason}") as failure:
            observations._check("frozen", 0, [initial], iter([row]))
        ensure(reason in str(failure.exception), f"wrong refusal: {failure.exception}")
    # These boundary changes preserve the earlier concrete service cases.
    consumers = {
        "operation limit": "native_service_guards.v",
        "maximum payload": "native_service_guards.v",
        "short loop": "native_service_copy.v",
        "early producer wrap": "native_service_execution.v",
        "early consumer wrap": "native_service_execution.v",
    }
    for control in ("mode", "stale", "wide", "slice", "skip first", "signal", "wrong id", *consumers):
        changed = copy.deepcopy(ir)
        frames = {fn["name"]: fn["frame"]["body"]["stmts"] for fn in changed["functions"]}
        scan = frames["HasLiveRequestId"][3]
        body = scan["body"]["stmts"]
        if control == "mode":
            call = body[3]["then"]["stmts"][3]["then"]["stmts"][0]["expr"]
            call["args"][0]["mode"] = "ref"
        elif control == "stale":
            body[2]["expr"]["right"]["literal"] = "8"
        elif control == "wide":
            body[3]["then"]["stmts"][2]["expr"]["args"][0]["index"]["literal"] = "16"
        elif control == "slice":
            args = body[3]["then"]["stmts"][0]["expr"]["args"]
            args[1] = {"op": "const_nat", "literal": "17", "rule_family": "value",
                       "site_id": args[1]["site_id"], "span": args[1]["span"]}
        elif control == "skip first":
            scan["start"]["literal"] = "1"
        elif control == "signal":
            frames["Submit"][-2]["value"]["literal"] = "1"
        elif control == "wrong id":
            frames["Take"][-2]["value"]["name"] = "readers"
        elif control == "operation limit":
            frames["CanSubmit"][1]["cond"]["operator"] = ">"
        elif control == "maximum payload":
            frames["CanTake"][-2]["cond"]["left"]["operator"] = ">="
        elif control == "early producer wrap":
            frames["Submit"][-3]["value"]["right"]["literal"] = "0x7F"
        elif control == "early consumer wrap":
            frames["Take"][-4]["value"]["right"]["literal"] = "0x7F"
        if control in ("mode", "stale", "wide", "slice"):
            with raises(ValueError) as refusal:
                service.project(changed)
            expected = {"mode": "wrong ReadU32 parameter modes", "stale": "stale constant META_STRIDE"}.get(
                control, "Stage 0 service projection")
            ensure(expected in str(refusal.exception), f"wrong refusal for {control}: {refusal.exception}")
            continue
        mutant = service.project(changed)
        if control == "short loop":
            mutant = mutant.replace(b"IRLoop 4096", b"IRLoop 4095")
        ensure(mutant != projected, f"service projection dropped {control}")
        with raises(RuntimeError, msg=f"proof accepted {control}") as refused:
            service.verify_projection(ROOT, mutant)
        expected = consumers.get(control, "native_service.v")
        ensure(expected in str(refused.exception), f"missed consumer proof for {control}: {refused.exception}")


def _history_case() -> None:
    lowered = native_stage0_ir.lower_source_to_stage0_ir(ROOT, Path("examples/copy_service.hf"), schema=2)
    projected = service.project(cast("service.Row", lowered["erased_ir"]))
    with temporary_directory(prefix="holdfast-service-history-") as root:
        units = root / "tools/rocq"
        units.mkdir(parents=True)
        for unit in ("copy_service_laws", *service._PROOFS):
            shutil.copyfile(ROOT / f"tools/rocq/{unit}.v", units / f"{unit}.v")
        path = units / "native_service_history.v"
        original = path.read_bytes()
        for label, before, after in (
            ("operation read from length", b"(field_at (off + 4)%N)", b"(field_at (off + 8)%N)"),
            ("duplicate overwrites signal", b"false both [46]%N", b"false both [0]%N"),
            ("stale payload", b"[21;22;73]%N", b"[37;38;73]%N"),
            ("clobbered suffix", b"[37;82;83]%N", b"[37;82;0]%N"),
        ):
            ensure(original.count(before) == 1, f"ambiguous history control: {label}")
            path.write_bytes(original.replace(before, after))
            with raises(RuntimeError, msg=f"proof accepted {label}") as refusal:
                service.verify_projection(root, projected)
            ensure(path.name in str(refusal.exception), f"wrong consumer for {label}: {refusal.exception}")


def cases() -> list[Case]:
    return [
        Case("Q25dd Stage 0 live ID membership and service paths", _service_case, lane="toolchain"),
        Case("Q25dd Stage 0 queue decoding and ordered responses", _history_case, lane="toolchain"),
    ]
