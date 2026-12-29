# SPDX-License-Identifier: Apache-2.0
"""Bind the [composed passes](../rocq/native_stage0_pipeline.v) to both client exports."""

from typing import Any

from toolchain import native_stage0_ir, native_stage0_projection
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest

type Node = dict[str, Any]

PASSES = ("native_stage0_loops", "native_stage0_specialize", "native_stage0_inline", "native_stage0_pipeline")
THEOREMS = (
    "StagePass.guarded", "StagePass.budget",
    "StageLoops.traces", "StageLoops.verified", "StageLoops.controls",
    "StageSpecialize.learned", "StageSpecialize.traces", "StageSpecialize.peak_unchanged", "StageSpecialize.verified",
    "StageInline.arguments", "StageInline.call", "StageInline.traces", "StageInline.bound", "StageInline.verified",
    "StagePipeline.linked", "StagePipeline.verified", "StagePipeline.guarded_at", "StagePipeline.invoke",
    "StagePipeline.publication", "StagePipeline.exports", "StagePipeline.controls",
    "packet_effects.client_erasure", "packet_effects.pipeline_checks",
    "packet_effects.pipeline_execution_3", "packet_effects.pipeline_execution_9",
    "slots_effects.client_erasure", "slots_effects.pipeline_checks", "slots_effects.pipeline_execution_0",
)


def _site(node: Node) -> Node:
    return {"site_id": node["site_id"], "span": node["span"]}


def _index(ir: Node, mask: int, source: bytes) -> Node:
    """Tie each index operation and caller to the current source revision."""
    functions = {row["name"]: row["frame"] for row in ir["functions"]}
    binding, branch, _ = functions["SlotIndex"]["body"]["stmts"]
    expr, condition = binding["expr"], branch["cond"]
    if (expr.get("operator") != "&" or expr["right"].get("literal") != str(mask)
            or condition.get("operator") != "<" or condition["right"].get("literal") != "64"):
        raise ValueError("stale SlotIndex range probe")
    sites = [
        {"function": name, **_site(op)}
        for name, frame in functions.items()
        for op in native_stage0_ir._collect_ir_nodes(frame)
        if op["op"] == "call_static" and op["callee"] == "SlotIndex"
    ]
    if (len(sites) != 5 or len({s["site_id"] for s in sites}) != len(sites)
            or {s["function"] for s in sites} != {"HasLiveRequestId", "CanSubmit", "Submit", "CanTake", "Take"}):
        raise ValueError("changed SlotIndex caller inventory")
    if sha256_bytes(source) != ir["source_sha256"]:
        raise ValueError("stale SlotIndex source")
    for node, owner, expected in (
        (expr, "SlotIndex", f"index & {mask}u32"),
        (condition, "SlotIndex", "raw < CAPACITY"),
        *((s, s["function"], "SlotIndex(") for s in sites),
    ):
        start, end = node["span"]
        text = source[start:end]
        matches = text.startswith(b"SlotIndex(") and text.endswith(b")") if expected == "SlotIndex(" else (
            text == expected.encode()
        )
        if (not matches or not 0 <= start < end <= len(source)
                or not node["site_id"].startswith(f"{ir['module']}.{owner}@{start}:{end}#")):
            raise ValueError(f"stale SlotIndex operation for {owner}")
    return {
        "source_sha256": ir["source_sha256"], "ir_sha256": json_digest(ir),
        "mask": mask, "mask_expression": _site(expr), "guard": _site(condition), "capacity": 64,
        "decision": "eliminated" if mask == 63 else "retained",
        "call_decision": "inlined" if mask == 63 else "retained", "calls": sites,
        "index_64": {"raw": 64 & mask, "guard": (64 & mask) < 64, "result": 0},
    }


def _service(ir: Node, neighbor: Node, env: str, entries: dict[str, str], source: bytes) -> tuple[list[str], Node]:
    good = _index(ir, 63, source)
    bad = _index(neighbor, 127, source.replace(b"index & 63u32", b"index & 127u32"))
    wide = {**entries, "SlotIndex": "(StagePipeline.slot 127)"}
    raw, loaded = native_stage0_projection.module(neighbor, "wide", wide, "0")
    lines = [
        raw, f"Definition alternate : FuncEnv := fun id => if Nat.eqb id 5 then ([], slot 127, 6) else {env} id.",
        f"Definition wide_table := {native_stage0_projection.rows(neighbor, 'wide', wide)}.",
    ]
    checks = [
        loaded, '  nth_error service_names 5 = Some "SlotIndex"',
        f"  {env} 5 = ([],slot 63,6)",
        f"  emit {env} {entries['SlotIndex']} = unchecked 63",
        "  emit alternate (slot 127) = slot 127",
        "  table alternate 4256 4256 wide_table = true",
        f"  branches (emit {env} {entries['RingOccupancy']}) = 0",
        f"  branches (emit {env} {entries['LowByte']}) = 0",
        f"  branches (emit {env} {entries['UsizeToU32']}) = 1",
        f"  StageFrames.peak {env} StageFrames.frame 32 {entries['ViewValid']} = Some 2",
        f"  StageFrames.peak (dispatch {env}) StageFrames.frame 32 (emit {env} {entries['ViewValid']}) = Some 1",
        f"  StageDepth.within (dispatch {env}) (emit {env} {entries['Submit']}) 4096 = false",
    ]
    for name, term in entries.items():
        if name == "SlotIndex":
            continue
        count = sum(row["function"] == name for row in good["calls"])
        checks.extend((
            f"  List.length (calls 5 {term}) = {count}",
            f"  copies {term} = []",
            f"  copies (emit {env} {term}) = calls 5 {term}",
            f"  calls 5 (emit {env} {term}) = []",
            f"  calls 5 (emit alternate {term}) = calls 5 {term}",
            f"  copies (emit alternate {term}) = []",
        ))
    lines.append("Theorem pipeline_checks :\n" + " /\\\n".join(checks) + ".")
    return lines, {"slot_index": [good, bad], "view_valid_frame_peak": [2, 1]}


def proof(
    source: Node, env: str, entries: dict[str, str], neighbor: Node | None, frozen_proof: str, authored: bytes,
) -> tuple[list[str], Node]:
    """Replay all rows at fixed depths and compare named entries against annotated bytes."""
    ir = source["erased_ir"]
    packet = neighbor is None
    limit = 48 if packet else 4256
    lines = [
        "Require Import native_stage0_pipeline native_stage0_erasure native_stage0_frames native_stage0_depth.",
        "Import StagePipeline.",
        native_stage0_projection.erasure(source, after="frozen_json"),
    ]
    if neighbor is None:
        name = entries["ComputePacketChecksum"]
        lines.extend((
            "Theorem pipeline_checks :",
            f"  reads (emit {env} {name}) = [EConst 4; EConst 5; EConst 6; EConst 7] /\\",
            f"  branches (emit {env} {name}) = 4.",
        ))
        report: Node = {"checksum_offsets": [4, 5, 6, 7], "checksum_guards": 4}
    else:
        checks, report = _service(ir, neighbor, env, entries, authored)
        lines.extend(checks)
    lines.append("Proof. vm_compute. repeat split. Qed.")
    for capacity in ((3, 9) if packet else (0,)):
        terms = {fn: t.replace(" capacity)", f" {capacity})") for fn, t in entries.items()}
        rows = native_stage0_projection.rows(ir, "frozen", terms)
        bound = frozen_proof.replace("packet_bindings", f"(packet_bindings {capacity})")
        lines.extend((
            f"Definition inputs_{capacity} := {rows}.",
            f"Theorem pipeline_execution_{capacity} name p st :",
            f"  StageErasure.observe (StageErasure.load_before annotated_json {native_stage0_projection.identity(ir)}",
            f"    {capacity}) name p {limit} {env} st =",
            f"  StageErasure.observe (Some (optimized {env} inputs_{capacity}))",
            f"    name p {limit} (dispatch {env}) st.",
            "Proof.",
            "  eapply exports; [exact client_erasure| |].",
            f"  - exact {bound}.",
            "  - vm_compute. reflexivity.",
            "Qed.",
        ))
    return lines, {**report, "annotated_sha256": json_digest(source["pre_erasure_ir"]), "depth": limit}
