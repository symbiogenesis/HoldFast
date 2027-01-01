# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25dd Stage-0 native capability IR, closed census, proof erasure, and Rocq proofs."""

from __future__ import annotations

import copy
import io
import json
import re
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
from pathlib import Path
from typing import Any, Final, cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import (
    native_packet_replay,
    native_payload_replay,
    native_slot_replay,
    native_stage0_ir,
    rocq_cache,
    solver_ledger,
)
from toolchain.cli import holdfast_parser
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

INDEPENDENT_CASES = True
ROOT = TOOLS.parent
type Row = dict[str, Any]

# FreeHold's two reviewed schema 1 exports at the 0e19e94 pilot pin.
_V1_EXPORTS: Final = {
    "first_slice.hf": "af0eb1b429c0628282f8554e5d2ca7cc17bce2736e40522f2da0ccd0ac9af2c1",
    "copy_service.hf": "65e0824935953ca4967f38d58805726607228efacbb8daafc425920dcbb65f65",
}

EXPECTED_THEOREMS: Final[tuple[str, ...]] = (
    "stage0_erasure_preserves_semantics",
    "stage0_frame_preserves_disjoint_store",
    "stage0_capability_no_forgery",
    "stage0_loop_bounded_terminates",
    "stage0_branch_restores_loans_every_exit",
    "stage0_census_rejects_unknown_op",
    "stage0_call_preserves_caller_frame",
    "stage0_integer_spill_breaks_tag_refused",
)

EXPECTED_RULE_FAMILIES: Final[tuple[str, ...]] = (
    "value",
    "read",
    "write",
    "capability",
    "sequence",
    "branch",
    "loop",
    "frame",
    "call",
)


def _rocq_proofs_case() -> None:
    rocq_text = native_stage0_ir.NATIVE_STAGE0_IR_V.read_text(encoding="utf-8")
    ensure(not solver_ledger.ledger(rocq_text), "native_stage0_ir.v must declare zero axioms")
    ensure(
        native_stage0_ir.NATIVE_STAGE0_IR_THEOREMS == EXPECTED_THEOREMS,
        f"unexpected theorem tuple: {native_stage0_ir.NATIVE_STAGE0_IR_THEOREMS!r}",
    )

    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("native_stage0_ir.v", rocq_text.encode("utf-8"))],
        audit_imports=("native_stage0_ir",),
        theorem_refs=[f"NativeStage0IR.{name}" for name in EXPECTED_THEOREMS],
        module_name="NativeStage0IR",
        audit_filename="AuditNativeStage0IRTest.v",
        prefix="holdfast-stage0-ir-test-rocq-",
    )
    ensure(axioms == [], f"expected 0 axioms under rocqchk, got {axioms!r}")


def _at_reviewed_service_locations(export: Row) -> Row:
    """Check the two added guarantees account for every change from the frozen byte offsets."""
    source = (ROOT / "examples/copy_service.hf").read_bytes()
    current = sha256_bytes(source)
    additions: list[tuple[int, int]] = []
    for guarantee in (
        b"    ensures result == (if (((produced.WrappingSub(consumed)) & 0xFFu32) <= 255u32)\n"
        b"        (produced.WrappingSub(consumed)) & 0xFFu32 else 0u32)\n",
        b"    ensures result == (generation != 0u32 && RingOccupancy(old(ring.Produced), old(ring.Consumed)) == 0u32)\n",
    ):
        ensure(source.count(guarantee) == 1, f"expected one added guarantee {guarantee!r}")
        start = source.index(guarantee)
        additions.append((start, start + len(guarantee)))
    original = source
    for start, end in reversed(additions):
        original = original[:start] + original[end:]
    reviewed = sha256_bytes(original)
    ensure(reviewed == "621bcbbc53e57ff7a6d0e5da31517a900fdea58709e1fbc9677f9c87b413a9ad",
           "copy service differs outside the two new guarantees")

    def offset(position: int) -> int:
        ensure(all(not a < position < b for a, b in additions), "executable site within a new guarantee")
        return position - sum(b - a for a, b in additions if position >= b)

    def site(match: re.Match[str]) -> str:
        return f"@{offset(int(match[1]))}:{offset(int(match[2]))}#"

    def relocate(value: Row) -> Row:
        if "source_sha256" in value:
            ensure(value["source_sha256"] == current, "unexpected source identity")
            value["source_sha256"] = reviewed
        if "span" in value:
            value["span"] = [offset(n) for n in value["span"]]
        if "site_id" in value:
            value["site_id"] = re.sub(r"@(\d+):(\d+)#", site, value["site_id"])
        return value

    result: Row = json.loads(canonical_bytes(export), object_hook=relocate)
    if "proof_erasure" in result:
        result["proof_erasure"]["erased_ir_sha256"] = sha256_bytes(canonical_bytes(result["erased_ir"]))
    return result


def _clients_lowering_and_erasure_case() -> None:
    ensure(
        native_stage0_ir.RULE_FAMILIES == EXPECTED_RULE_FAMILIES,
        f"unexpected RULE_FAMILIES: {native_stage0_ir.RULE_FAMILIES!r}",
    )
    for rel in (Path("examples/first_slice.hf"), Path("examples/copy_service.hf")):
        report = native_stage0_ir.lower_source_to_stage0_ir(ROOT, rel)
        reviewed = report
        if rel.name == "copy_service.hf":
            ensure(sha256_bytes(canonical_bytes(report) + b"\n") ==
                   "1fe296a68b09b4881bd906dd3bb5e4b93b12fd1c82c75ce3c90293145e70d826", "current service export changed")
            reviewed = _at_reviewed_service_locations(report)
        ensure(sha256_bytes(canonical_bytes(reviewed) + b"\n") == _V1_EXPORTS[rel.name], f"reviewed v1 export changed for {rel}")
        ensure(report.get("schema") == 1, f"unexpected schema for {rel}: {report.get('schema')!r}")
        ensure(
            report.get("scope") == "holdfast-native-stage0-ir-v1",
            f"unexpected scope for {rel}: {report.get('scope')!r}",
        )

        census = cast("dict[str, object]", report["census"])
        ensure(census.get("unknown_sites") == [], f"unexpected unknown_sites for {rel}: {census!r}")
        ensure(
            census.get("closed_families") == list(EXPECTED_RULE_FAMILIES),
            f"unexpected closed_families for {rel}: {census!r}",
        )
        counts = cast("dict[str, int]", census["family_counts"])
        ensure(set(counts) == set(EXPECTED_RULE_FAMILIES), f"missing families in {rel}: {counts!r}")
        for rule_family, count in counts.items():
            ensure(count > 0, f"expected positive node count for family {rule_family!r} in {rel}, got {count}")

        frame_check = cast("dict[str, object]", report["purecap_frame_check"])
        ensure(frame_check.get("passed") is True, f"purecap frame check failed for {rel}: {frame_check!r}")
        ensure(
            frame_check.get("dynamic_allocation_sites") == [],
            f"dynamic allocation detected in {rel}: {frame_check!r}",
        )
        ensure(
            frame_check.get("integer_capability_spill_sites") == [],
            f"integer capability spill detected in {rel}: {frame_check!r}",
        )

        erasure = cast("dict[str, object]", report["proof_erasure"])
        ensure(erasure.get("byte_identical") is True, f"proof erasure not byte-identical for {rel}: {erasure!r}")

        pre_ir = cast("dict[str, object]", report["pre_erasure_ir"])
        erased_ir = cast("dict[str, object]", report["erased_ir"])
        re_erased, _ = native_stage0_ir.erase_ir_proofs(pre_ir)
        ensure(
            canonical_bytes(re_erased) == canonical_bytes(erased_ir),
            f"erase_ir_proofs is not idempotent/byte-identical on {rel}",
        )

        if rel.name == "first_slice.hf":
            ensure(
                cast("int", erasure["ghost_nodes_removed"]) > 0,
                f"expected ghost proof markers erased in first_slice.hf, got {erasure!r}",
            )


def _export(name: str) -> Row:
    output = io.StringIO()
    with redirect_stdout(output):
        status = holdfast_parser.main(["emit-native-ir", str(ROOT / "examples" / name)])
    ensure(status == 0, f"unable to export {name}")
    report = json.loads(output.getvalue())
    erased, count = native_stage0_ir.erase_ir_proofs(report["pre_erasure_ir"])
    ensure(erased == report["erased_ir"] and count == report["proof_erasure"]["ghost_nodes_removed"],
           "schema 2 proof erasure changed the module")
    ensure(sha256_bytes(canonical_bytes(erased)) == report["proof_erasure"]["erased_ir_sha256"], "wrong erased digest")
    for doc in (report, erased, report["pre_erasure_ir"]):
        ensure(doc["schema"] == 2 and doc["scope"] == "holdfast-native-stage0-ir-v2", "wrong schema 2 header")
    return report["erased_ir"]


def _copy_export_case() -> None:
    packet = _export("first_slice.hf")
    ensure(packet["constants"] == {}, "unexpected packet module constants")
    original = native_stage0_ir.lower_source_to_stage0_ir(ROOT, Path("examples/first_slice.hf"))
    ensure(packet["functions"] == original["functions"], "schema 2 changed packet instructions")

    service = _export("copy_service.hf")
    constants = service["constants"]
    ensure(len(constants) == 14, "incomplete copy-service constant inventory")
    frames = {function["name"]: function["frame"] for function in service["functions"]}
    for name, frame in frames.items():
        slots = {slot["name"] for slot in frame["spill_slots"]}
        for node in native_stage0_ir._collect_ir_nodes(frame):
            if node["op"] == "var":
                ensure(node["name"] in slots | {"u8", "u32", "usize"}, f"unresolved variable in {name}")
            if "constant" in node:
                source = constants[node["constant"]]
                ensure(node["op"] == "const_nat" and (node["type"], node["literal"]) == (source["type"], source["literal"]),
                       f"stale constant in {name}")
    for name, ctor in (("Submit", "Writing"), ("Take", "Reclaimed"), ("CanSubmit", "Free"),
                       ("CanTake", "Accepted"), ("HasLiveRequestId", "Free")):
        nodes = cast("list[Row]", native_stage0_ir._collect_ir_nodes(frames[name]))
        ensure([node["ctor"] for node in nodes if node["op"] == "pattern_test"] == [ctor], f"wrong test in {name}")
        if name in {"Submit", "Take"}:
            uses = {node["constant"]: int(node["literal"]) for node in nodes if "constant" in node}
            ensure(uses["META_BYTES"] == 1024 and uses["STAGING_BYTES"] == 262144, f"wrong {name} guards")

    def arms(name: str) -> dict[str, Row]:
        branch, = frames[name]["body"]["stmts"]
        ensure(branch["op"] == "branch_match", f"missing match in {name}")
        return {arm["ctor"]: arm for arm in branch["arms"]}

    def returned(arm: Row) -> Row:
        result, = arm["body"]["stmts"]
        ensure(result["op"] == "ret" and arm["loans_restored"], "missing match return")
        return result["value"]

    states = ("Free", "Writing", "Submitted", "Accepted", "Terminal", "Reclaimed")
    codes, transitions = arms("SlotStateCode"), arms("CanTransitionSlot")
    for index, state in enumerate(states):
        ensure(int(returned(codes[state])["literal"]) == index, f"wrong wire state for {state}")
        test = returned(transitions[state])
        if state == "Terminal":
            check = test["right"]
            ensure(test["operator"] == "&&" and check["operator"] == "==" and check["left"]["name"] == "readers"
                   and check["right"]["literal"] == "0", "lost the live-reader guard")
            test = test["left"]
        ensure(test["op"] == "pattern_test" and test["value"]["name"] == "next"
               and test["ctor"] == states[(index + 1) % len(states)], f"wrong transition from {state}")
    for name, target_type in (("LowByte", "u8"), ("UsizeToU32", "u32")):
        conversion = arms(name)
        scrutinee = frames[name]["body"]["stmts"][0]["scrutinee"]
        ensure(scrutinee["intrinsic"] == "TryFrom" and scrutinee["target"]["name"] == target_type, f"wrong {name} conversion")
        ok, err = conversion["Ok"], conversion["Err"]
        slot, = ok["bindings"]
        ensure(slot == frames[name]["spill_slots"][slot["slot"]] and slot["type"] == target_type
               and slot["slot_kind"] == "int" and returned(ok)["name"] == slot["name"], f"lost {name} payload")
        ensure(err["bindings"] == [None] and returned(err)["literal"] == "0", f"wrong {name} fallback")


def _frame_output_case() -> None:
    with temporary_directory() as work:
        path = work / "frames.v"
        path.write_bytes(b"previous")
        command = ["check-native-ir", "--frames-output", str(path)]
        for mode in ([], ["--slots"], ["--payload"], ["--no-rocq"]):
            with redirect_stderr(io.StringIO()) as error:
                status = holdfast_parser.main([*command, *mode])
            ensure(status == 1 and "--frames-output requires --packet or --service" in error.getvalue(),
                   f"unexpected frame output handling for {mode}")
        with (
            patch.object(native_packet_replay, "qualify_with_frames", side_effect=RuntimeError("proof failed")),
            redirect_stderr(io.StringIO()) as error,
        ):
            status = holdfast_parser.main([*command, "--packet"])
        ensure(status == 1 and "proof failed" in error.getvalue() and path.read_bytes() == b"previous",
               "failed frame check replaced the previous output")
        frames = b"Definition checked := true.\n"
        for accepted in (False, True):
            report = {"accepted": accepted, "frames": {"proof_sha256": sha256_bytes(frames)}}
            with (
                patch.object(native_packet_replay, "qualify_with_frames", return_value=(frames, report)),
                redirect_stdout(io.StringIO()) as output,
            ):
                status = holdfast_parser.main([*command, "--packet"])
            ensure(status == int(not accepted) and json.loads(output.getvalue()) == report,
                   "frame export changed the proof verdict or report")
            ensure(path.read_bytes() == (frames if accepted else b"previous"), "wrong frame export bytes")


def _projected_packet_case() -> None:
    output = io.StringIO()
    with temporary_directory() as work, redirect_stdout(output):
        path = work / "packet-frames.v"
        status = holdfast_parser.main(["check-native-ir", "--packet", "--frames-output", str(path)])
        ensure(status == 0, "packet replay failed")
        frames = path.read_bytes()
    report = json.loads(output.getvalue())
    packet = _export("first_slice.hf")
    projection = native_packet_replay.project(packet)
    annotated = native_stage0_ir.lower_source_to_stage0_ir(ROOT, Path("examples/first_slice.hf"), schema=2)
    ensure(
        report["accepted"] and report["axioms"] == [] and not report["production_admission"]
        and report["erased_ir_sha256"] == sha256_bytes(canonical_bytes(packet))
        and report["projection_sha256"] == sha256_bytes(projection)
        and report["frames"]["proof_sha256"] == sha256_bytes(frames)
        and frames == native_packet_replay.frame_certificate(packet, annotated).unit
        and report["frames"]["annotated_sha256"] == sha256_bytes(canonical_bytes(annotated["pre_erasure_ir"]))
        and report["functions"] == [
            "WritePacket8", "PrepareSliceHeader", "ComputePacketChecksum", "CopyPacketToDst", "PrepareAndValidatePacket",
        ]
        and report["helper_probes"] == {
            "cases": 4, "theorems": ["PacketHelpers.eight_writes", "PacketHelpers.clear_and_narrow"],
        }
        and report["frames"]["static_frame_bounds"]["WritePacket8"] ==
        {"frames": 1, "slots": 9, "cap_slots": 1, "int_slots": 8}
        and report["frames"]["static_frame_bounds"]["PrepareSliceHeader"] ==
        {"frames": 1, "slots": 3, "cap_slots": 2, "int_slots": 1}
        and report["frames"]["projected_functions"] == report["functions"]
        and {"StageProjection.observations", "StageJSON.malformed", "StageExport.observations",
             "StageAuthority.checked_execution", "StageAuthority.history_controls", "StageGuard.exact_run",
             "StageEntry.publication", "StageDepth.refusal", "StageErasure.execution", "client_erasure", "client_histories"}
        <= set(report["frames"]["theorems"])
        and report["frames"]["static_frame_bounds"]["PrepareAndValidatePacket"] ==
        {"frames": 2, "slots": 13, "cap_slots": 6, "int_slots": 10}
        and report["ordered_accesses"]["cases"] == 9
        and report["ordered_accesses"]["theorems"] == ["StageTrace.forget_events", "StageTrace.trace_memory", "packet_accesses"]
        and report["ordered_accesses"]["packet_memory_sha256"] ==
        "856449c9b35b0f711543b0f1f274133f8e2ee303a99dca6f7a4c080da11ab92d"
        and report["theorems"] == [
            "validator_execution", "classifier_agrees", "authored_execution", "destination_bytes",
            "untouched_frame", "packet_unchanged", "view_authority",
        ],
        f"incomplete packet replay: {report}",
    )
    # Hold the executable projection fixed while changing only the annotated module.
    for change in ("ghost kind", "runtime store"):
        altered = copy.deepcopy(annotated)
        full = cast("Row", altered["pre_erasure_ir"])
        statements = {fn["name"]: fn["frame"]["body"]["stmts"] for fn in full["functions"]}
        if change == "ghost kind":
            marker = next(node for node in statements["PrepareSliceHeader"] if node["op"] == "proof_ghost")
            marker["ghost_kind"] = "assert"
        else:
            writes = statements["WritePacket8"]
            writes[0], writes[1] = writes[1], writes[0]
        with raises(RuntimeError, msg=f"accepted annotated {change} drift") as drift:
            native_packet_replay.verify_projection(ROOT, projection, native_packet_replay.frame_certificate(packet, altered))
        ensure("projected_frames.v" in str(drift.exception), f"wrong erasure refusal: {drift.exception}")
    # Reconstruct the literal bytes in the theorem independently. Alter
    # only the byte stream, keeping every projected instruction intact.
    proof = native_packet_replay.frame_certificate(packet)
    _, embedded = proof.unit.split(b'Definition client_json := String.concat "" [\n', 1)
    chunks, _ = embedded.split(b"].\n", 1)
    data = b"".join(line[1:-1].replace(b'""', b'"') for line in chunks.split(b";\n"))
    ensure(data == canonical_bytes(packet), "kernel input diverged from the erased packet export")
    marker = b'""loan_disciplined"":true'
    ensure(marker in proof.unit, "missing loan discipline metadata")
    broken = replace(proof, unit=proof.unit.replace(marker, b'""loan_disciplined"":0', 1))
    with raises(RuntimeError, msg="accepted a malformed loan flag in the JSON bytes") as refusal:
        native_packet_replay.verify_projection(ROOT, projection, broken)
    ensure("projected_frames.v" in str(refusal.exception), f"wrong flag refusal: {refusal.exception}")
    # Leave the operations, parameter-to-slot consistency and frame kinds intact.
    # Only comparison with the reviewed declaration can detect the type drift.
    for change in ("widened byte argument", "wrong result type"):
        stale = copy.deepcopy(packet)
        checksum, = [fn for fn in stale["functions"] if fn["name"] == "ComputePacketChecksum"]
        if change == "widened byte argument":
            checksum["parameters"][1]["type"] = "u32"
            checksum["frame"]["spill_slots"][1]["type"] = "u32"
        else:
            checksum["result_type"] = "usize"
        with raises(RuntimeError, msg=f"accepted {change}") as drift:
            native_packet_replay.verify_projection(ROOT, projection, native_packet_replay.frame_certificate(stale))
        ensure("projected_frames.v" in str(drift.exception), f"wrong {change} refusal: {drift.exception}")
    # A redundant read is invisible to the classifier, returned view and final memory.
    read = b"(IRRead 2 1 (EConst 0))"
    ensure(projection.count(read) == 1, "ambiguous magic read")
    extra_read = projection.replace(read, b"(IRSeq " + read + b" " + read + b")")
    with raises(RuntimeError, msg="packet observations accepted a duplicate read") as refusal:
        native_packet_replay.verify_projection(ROOT, extra_read)
    ensure("observed_packet.v" in str(refusal.exception), f"wrong duplicate-read refusal: {refusal.exception}")
    # Reclassify an unused spill without changing any reads or returned bytes.
    shape = b"emitted_PrepareAndValidatePacket : IRStmt := IRFrame [SlotCap; SlotCap;"
    ensure(projection.count(shape) == 1, "ambiguous packet frame")
    damaged = projection.replace(shape, shape.replace(b"SlotCap", b"SlotInt", 1))
    with raises(RuntimeError, msg="accepted a changed frame") as refusal:
        native_packet_replay.verify_projection(ROOT, damaged, native_packet_replay.frame_certificate(packet))
    ensure("projected_frames.v" in str(refusal.exception), f"wrong frame refusal: {refusal.exception}")
    # Swap disjoint stores only in the export. The frame and final bytes
    # still agree, but the independent reader must reject the old projection.
    stale = copy.deepcopy(packet)
    writer, = [fn for fn in stale["functions"] if fn["name"] == "WritePacket8"]
    writes = writer["frame"]["body"]["stmts"]
    writes[:2] = reversed(writes[:2])
    with raises(RuntimeError, msg="accepted stale packet store order") as refusal:
        native_packet_replay.verify_projection(ROOT, projection, native_packet_replay.frame_certificate(stale))
    ensure("projected_frames.v" in str(refusal.exception), f"wrong store order refusal: {refusal.exception}")
    helper_controls = ("wrong byte", "wrong magic")
    for control in ("source mode", "borrow mode", "width", "wrong checksum", "aliased copy", "writable view", *helper_controls):
        mutant = copy.deepcopy(packet)
        functions = {function["name"]: function for function in mutant["functions"]}
        body = functions["PrepareAndValidatePacket"]["frame"]["body"]["stmts"]
        copy_body = functions["CopyPacketToDst"]["frame"]["body"]["stmts"]
        if control == "source mode":
            functions["CopyPacketToDst"]["parameters"][1]["mode"] = "ref"
        elif control == "borrow mode":
            body[-2]["expr"]["args"][0]["mode"] = "in"
        elif control == "width":
            copy_body[0]["expr"]["args"][1]["name"] = "pkt"
        elif control == "wrong byte":
            functions["WritePacket8"]["frame"]["body"]["stmts"][7]["value"]["name"] = "b6"
        elif control == "wrong magic":
            functions["PrepareSliceHeader"]["frame"]["body"]["stmts"][1]["value"]["literal"] = "0x55"
        elif control == "wrong checksum":
            functions["ComputePacketChecksum"]["frame"]["body"]["stmts"][0]["expr"]["left"]["literal"] = "0x5B"
        elif control == "aliased copy":
            copy_body[2]["expr"]["cap"]["name"] = "dst"
        else:
            body[-1]["value"]["args"][0]["args"][1]["expr"]["keep_write"] = True
        if control in ("source mode", "borrow mode", "width"):
            with raises(ValueError) as refused:
                native_packet_replay.project(mutant)
            expected = "Stage 0 packet projection" if control == "width" else "wrong CopyPacketToDst parameter modes"
            ensure(expected in str(refused.exception), f"wrong refusal for {control}: {refused.exception}")
            continue
        changed = native_packet_replay.project(mutant)
        ensure(changed != projection, f"packet projector dropped changed {control}")
        with raises(RuntimeError, msg=f"Rocq accepted {control}") as refusal:
            native_packet_replay.verify_projection(ROOT, changed)
        detail = str(refusal.exception)
        proof = "native_stage0_packet_helpers.v" if control in helper_controls else "native_packet.v"
        ensure(proof in detail and "Unable to unify" in detail,
               f"{control} missed the execution theorem: {detail[:700]}")


def _payload_case() -> None:
    output = io.StringIO()
    with redirect_stdout(output):
        status = holdfast_parser.main(["check-native-ir", "--payload"])
    ensure(status == 0, "payload replay failed")
    report = json.loads(output.getvalue())
    service = _export("copy_service.hf")
    projection = native_payload_replay.project(service)
    ensure(
        report["accepted"] and report["axioms"] == [] and not report["production_admission"]
        and report["erased_ir_sha256"] == sha256_bytes(canonical_bytes(service))
        and report["projection_sha256"] == sha256_bytes(projection)
        and report["theorems"] == [
            "copy_loop", "submit_copy", "take_copy", "round_trip", "short_stage", "short_destination",
        ],
        f"incomplete payload replay: {report}",
    )
    for control in ("width", "mode", "arguments", "alias", "stage"):
        mutant = copy.deepcopy(service)
        frames = {function["name"]: function["frame"]["body"]["stmts"] for function in mutant["functions"]}
        if control == "width":
            frames["Submit"][13]["expr"]["args"][1]["name"] = "extent"
        elif control == "mode":
            frames["Take"][15]["expr"]["args"][0]["mode"] = "in"
        elif control == "arguments":
            args = frames["Take"][15]["expr"]["args"]
            args[2], args[3] = args[3], args[2]
        elif control == "alias":
            frames["Submit"][17]["expr"]["args"][0]["name"] = "stageSub"
        else:
            args = frames["CopyStagedPrefix"][2]["expr"]["args"]
            args[0] = {"op": "const_nat", "literal": "0", "rule_family": "value",
                       "site_id": args[0]["site_id"], "span": args[0]["span"]}
        if control in ("width", "mode", "arguments"):
            with raises(ValueError) as refused:
                native_payload_replay.project(mutant)
            expected = "wrong CopyStagedPrefix parameter modes" if control == "mode" else "Stage 0 payload projection"
            ensure(expected in str(refused.exception), f"wrong refusal for {control}: {refused.exception}")
            continue
        changed = native_payload_replay.project(mutant)
        ensure(changed != projection, f"payload projector dropped changed {control}")
        with raises(RuntimeError, msg=f"Rocq accepted {control}") as refusal:
            native_payload_replay.verify_projection(ROOT, changed)
        ensure("native_payload.v" in str(refusal.exception), f"wrong consumer refusal: {refusal.exception}")


def _projected_slot_case() -> None:
    output = io.StringIO()
    with redirect_stdout(output):
        status = holdfast_parser.main(["check-native-ir", "--slots"])
    ensure(status == 0, "slot replay failed")
    report = json.loads(output.getvalue())
    ensure(
        report["accepted"] and report["axioms"] == [] and not report["production_admission"]
        and report["theorems"] == [
            "slot_guard_terminates", "slot_step_terminates", "slot_encoding", "slot_decode_roundtrip",
            "live_readers_prevent_reclamation", "metadata_execution", "metadata_writes_and_frame",
            "short_metadata_refused", "take_reclaim_guard", "slot_decode_total", "take_requires_read_permission",
            "occupancy_total", "wire_occupancy", "counter_occupancy", "wraparound_distance", "view_valid_total",
            "slot_index_total", "payload_limit_total", "low_byte_total", "usize_conversion_total",
            "read_word_execution", "write_word_execution", "packed_little_endian", "stored_bytes",
            "metadata_word_roundtrip", "short_word_refused", "scan_read_agrees", "denied_word_access",
            "publish_execution", "clear_execution", "record_layout", "record_readback", "disjoint_records",
        ],
        f"incomplete slot interpretation: {report}",
    )
    service = _export("copy_service.hf")
    projection = native_slot_replay.project(service)
    ensure(
        sha256_bytes(canonical_bytes(service)) == report["erased_ir_sha256"]
        == "028c8a6c9f591537f234e726ff13d379b31cb25657602aa05d62622012976787"
        and sha256_bytes(canonical_bytes(_at_reviewed_service_locations(service)))
        == "1f949d5e7983ba7a7bf42c102e9aa03a0f1d5277810b2e7197ef8ab1d45659cc"
        and report["projection_sha256"] == sha256_bytes(projection),
        "proof subject diverges from the schema 2 command export",
    )
    stale = copy.deepcopy(service)
    stale["constants"]["CAPACITY"]["literal"] = "63"
    with raises(ValueError) as refused:
        native_slot_replay.project(stale)
    ensure("stale constant" in str(refused.exception), "changed capacity missed its binding")
    moved = copy.deepcopy(service)
    submit, = [function for function in moved["functions"] if function["name"] == "Submit"]
    submit["frame"]["body"]["stmts"][24]["place"] = "ring.Consumed"
    with raises(ValueError) as boundary:
        native_slot_replay.project(moved)
    ensure("wrong metadata commit boundary" in str(boundary.exception), "lost the Submit fragment boundary")
    for alias in ("spill", "destination"):
        changed_frame = copy.deepcopy(service)
        frame, = [function["frame"] for function in changed_frame["functions"] if function["name"] == "Submit"]
        transition = frame["body"]["stmts"][22]
        transition["slot"] = 11
        if alias == "spill":
            accepted, = [slot for slot in frame["spill_slots"] if slot["name"] == "stAccepted"]
            accepted["slot"] = 11
            expected = "contiguous slots"
        else:
            transition["dst"] = "metaOff"
            expected = "wrong transition slot"
        with raises(ValueError) as collision:
            native_slot_replay.project(changed_frame)
        ensure(expected in str(collision.exception), f"metadata offset collision: {collision.exception}")
    for control in ("wrong ReadU32 parameter modes", "unsupported u32 byte shift"):
        bad_word = copy.deepcopy(service)
        reader, = [function for function in bad_word["functions"] if function["name"] == "ReadU32"]
        if control == "wrong ReadU32 parameter modes":
            reader["parameters"][0]["mode"] = "ref"
        else:
            reader["frame"]["body"]["stmts"][5]["expr"]["args"][0]["literal"] = "32"
        with raises(ValueError) as rejected:
            native_slot_replay.project(bad_word)
        ensure(control in str(rejected.exception), f"wrong word projection refusal: {rejected.exception}")
    for control in (
        "reader guard", "metadata source", "caller read", "swapped indices", "low byte", "size fallback",
        "word load shift", "word store shift", "aliased length", "cleared operation", "publication state",
    ):
        mutant = copy.deepcopy(service)
        frames = {function["name"]: function["frame"]["body"]["stmts"] for function in mutant["functions"]}
        if control == "reader guard":
            arms = frames["CanTransitionSlot"][0]["arms"]
            terminal, = (arm for arm in arms if arm["ctor"] == "Terminal")
            terminal["body"]["stmts"][0]["value"]["right"]["right"]["literal"] = "1"
        elif control == "metadata source":
            frames["WriteSlotStateBytes"][2]["value"]["name"] = "readers"
        elif control == "caller read":
            frames["Take"][11]["expr"]["args"][0]["index"]["literal"] = "12"
        elif control == "swapped indices":
            frames["ViewValid"][0]["value"]["left"]["args"].reverse()
        elif control == "low byte":
            frames["LowByte"][0]["scrutinee"]["args"][0]["right"]["literal"] = "0x7F"
        elif control == "size fallback":
            frames["UsizeToU32"][0]["arms"][1]["body"]["stmts"][0]["value"]["literal"] = "1"
        elif control == "word load shift":
            frames["ReadU32"][3]["expr"]["args"][0]["literal"] = "16"
        elif control == "word store shift":
            frames["WriteU32"][5]["value"]["args"][0]["args"][0]["literal"] = "8"
        elif control == "aliased length":
            frames["Submit"][20]["expr"]["args"][1]["right"]["literal"] = "4"
        elif control == "cleared operation":
            frames["Take"][18]["expr"]["args"][2]["literal"] = "1"
        else:
            frames["Submit"][23]["expr"]["args"][2]["args"][0]["name"] = "stSubmitted"
        changed = native_slot_replay.project(mutant)
        ensure(changed != projection, f"slot projector dropped changed {control}")
        with raises(RuntimeError, msg=f"Rocq accepted changed {control}") as refusal:
            native_slot_replay.verify_projection(ROOT, changed)
        detail = str(refusal.exception)
        reason = "Found no subterm" if control in ("low byte", "aliased length") else "Unable to unify"
        ensure("native_slot_check.v" in detail and reason in detail,
               f"{control} missed the consumer equation: {detail[:700]}")


def _export_refusals_case() -> None:
    with temporary_directory() as tmp:
        path = tmp / "cases.hf"
        for control, declaration in (
            ("unsupported_constant", "public const u32 Count = 1u32 + 2u32;"),
            ("unsupported_payload", """public union Item { Empty; Full(u32 number); }
public u32 Value(Item item) {
    match (item) {
        Empty => { return 0u32; },
        Full(x) => { return x; }
    }
}"""),
            ("guarded_arm", """public union Flag { On; Off; }
public bool Check(Flag flag, bool enabled) {
    match (flag) {
        On when enabled => { return true; },
        On => { return false; },
        Off => { return false; }
    }
}"""),
        ):
            path.write_text(f"module Cases;\n{declaration}\n", encoding="utf-8")
            with raises(native_stage0_ir.Stage0IRRefusalError) as caught:
                native_stage0_ir.lower_source_to_stage0_ir(ROOT, path, schema=2)
            ensure(caught.exception.control == control, f"expected {control} refusal")


def _indexed_compound_case() -> None:
    source = """module Cases;
public Unit Halve(ref Span<byte> data)
    requires data.CanRead && data.CanWrite && data.Length > 0
{
    (data[0]) /= 2;
}
"""
    with temporary_directory() as tmp:
        path = tmp / "cases.hf"
        for schema in (1, 2):
            path.write_text(source, encoding="utf-8")
            with raises(native_stage0_ir.Stage0IRRefusalError) as caught:
                native_stage0_ir.lower_source_to_stage0_ir(ROOT, path, schema=schema)
            error = caught.exception
            ensure(error.control == "indexed_compound_assignment" and "/=" in error.reason,
                   f"schema {schema} lost the indexed compound operation: {error}")

            local = "var value = data[0]; value /= 2; data[0] = value;"
            path.write_text(source.replace("(data[0]) /= 2;", local), encoding="utf-8")
            report = native_stage0_ir.lower_source_to_stage0_ir(ROOT, path, schema=schema)
            frame = cast("list[Row]", report["functions"])[0]["frame"]
            writes = [node for node in native_stage0_ir._collect_ir_nodes(frame) if node["rule_family"] == "write"]
            ensure([(write["op"], write.get("operator")) for write in writes] == [("place_write", "/="), ("mem_write", None)],
                   f"schema {schema} changed the local compound or plain indexed store: {writes}")


def _negative_controls_case() -> None:
    first_rep = native_stage0_ir.lower_source_to_stage0_ir(ROOT, Path("examples/first_slice.hf"))
    base_ir = cast("dict[str, object]", first_rep["erased_ir"])

    def _first_seq(doc: dict[str, object]) -> list[dict[str, object]]:
        function = cast("list[dict[str, object]]", doc["functions"])[0]
        frame = cast("dict[str, object]", function["frame"])
        body = cast("dict[str, object]", frame["body"])
        return cast("list[dict[str, object]]", body["stmts"])

    # 1. unknown_ir_op_refused
    m_unknown = copy.deepcopy(base_ir)
    _first_seq(m_unknown).insert(0, {
        "op": "unregistered_simd_op",
        "rule_family": "unknown",
        "site_id": "test@neg:unknown_op",
        "span": [0, 0],
    })
    with raises(native_stage0_ir.Stage0IRRefusalError) as exc_unknown:
        native_stage0_ir.run_closed_census(m_unknown)
    ensure(exc_unknown.exception.control == "unknown_ir_op_refused", "wrong control for unknown op")
    ensure(exc_unknown.exception.site_id == "test@neg:unknown_op", "wrong site_id for unknown op")

    # 2. capability_bound_widening_refused
    m_widen = copy.deepcopy(base_ir)
    _first_seq(m_widen).insert(0, {
        "op": "cap_widen",
        "rule_family": "capability",
        "site_id": "test@neg:cap_widen",
        "span": [0, 0],
        "widens_bounds": True,
    })
    with raises(native_stage0_ir.Stage0IRRefusalError) as exc_widen:
        native_stage0_ir.verify_capability_discipline(m_widen)
    ensure(exc_widen.exception.control == "capability_bound_widening_refused", "wrong control for cap widen")
    ensure(exc_widen.exception.site_id == "test@neg:cap_widen", "wrong site_id for cap widen")

    # 3. integer_capability_spill_refused
    m_spill = copy.deepcopy(base_ir)
    _first_seq(m_spill).insert(0, {
        "op": "cap_spill",
        "rule_family": "capability",
        "site_id": "test@neg:int_spill",
        "span": [0, 0],
        "slot": 1,
        "slot_kind": "int",
    })
    with raises(native_stage0_ir.Stage0IRRefusalError) as exc_spill:
        native_stage0_ir.verify_purecap_frames(m_spill)
    ensure(exc_spill.exception.control == "integer_capability_spill_refused", "wrong control for int spill")
    ensure(exc_spill.exception.site_id == "test@neg:int_spill", "wrong site_id for int spill")

    # 4. unbounded_loop_refused
    m_loop = copy.deepcopy(base_ir)
    _first_seq(m_loop).insert(0, {
        "op": "loop_bounded",
        "rule_family": "loop",
        "site_id": "test@neg:unbounded_loop",
        "span": [0, 0],
        "bounded": False,
        "body": {"op": "nop", "rule_family": "sequence", "site_id": "test@neg:nop", "span": [0, 0]},
    })
    with raises(native_stage0_ir.Stage0IRRefusalError) as exc_loop:
        native_stage0_ir.verify_bounded_loops(m_loop)
    ensure(exc_loop.exception.control == "unbounded_loop_refused", "wrong control for unbounded loop")
    ensure(exc_loop.exception.site_id == "test@neg:unbounded_loop", "wrong site_id for unbounded loop")

    # 5. missing_error_exit_restoration_refused
    m_loan = copy.deepcopy(base_ir)
    _first_seq(m_loan).insert(0, {
        "op": "fail_exit",
        "rule_family": "branch",
        "site_id": "test@neg:fail_exit",
        "span": [0, 0],
        "loans_restored": False,
    })
    with raises(native_stage0_ir.Stage0IRRefusalError) as exc_loan:
        native_stage0_ir.verify_branch_loan_restoration(m_loan)
    ensure(
        exc_loan.exception.control == "missing_error_exit_restoration_refused",
        "wrong control for missing error-exit restoration",
    )
    ensure(exc_loan.exception.site_id == "test@neg:fail_exit", "wrong site_id for missing error-exit restoration")


def _qualify_end_to_end_case() -> None:
    report = native_stage0_ir.qualify_native_stage0_ir(ROOT, replay_rocq=True)
    ensure(report.get("schema") == 1, f"unexpected schema: {report.get('schema')!r}")
    ensure(report.get("scope") == "holdfast-native-stage0-ir-v1", f"unexpected scope: {report.get('scope')!r}")
    ensure(report.get("accepted") is True, f"expected accepted=True: {report!r}")
    ensure(report.get("rocq_verified") is True, "expected rocq_verified=True")
    ensure(report.get("axioms") == [], f"expected 0 axioms, got {report.get('axioms')!r}")
    ensure(report.get("theorems") == list(EXPECTED_THEOREMS), f"unexpected theorems: {report.get('theorems')!r}")
    ensure(report.get("rule_families") == list(EXPECTED_RULE_FAMILIES), f"unexpected families: {report.get('rule_families')!r}")

    ensure(report.get("interim_compiler_retired") is False, "interim_compiler_retired must remain False")
    ensure(report.get("production_admission") is False, "production_admission must remain False")
    open_prereqs = cast("dict[str, object]", report["open_prerequisites"])
    ensure(
        {"freehold_m1_10_selection", "Q25dh", "Q25dk"} <= set(open_prereqs),
        f"missing open_prerequisites: {open_prereqs!r}",
    )

    neg = cast("list[dict[str, object]]", report["negative_controls"])
    expected_controls = [
        "unknown_ir_op_refused",
        "capability_bound_widening_refused",
        "integer_capability_spill_refused",
        "unbounded_loop_refused",
        "missing_error_exit_restoration_refused",
    ]
    ensure(
        [c.get("name") for c in neg] == expected_controls
        and all(c.get("refused") is True and bool(c.get("site_id")) and bool(c.get("reason")) for c in neg),
        f"unexpected negative_controls: {neg!r}",
    )

    clients = cast("dict[str, dict[str, object]]", report["clients"])
    ensure({"first_slice", "copy_service"} <= set(clients), f"missing clients: {clients!r}")


def cases() -> list[Case]:
    return [
        Case("Stage 0 frame export requires a successful packet or service check", _frame_output_case),
        Case("Q25dd Rocq Stage-0 IR proofs (8 theorems, 0 axioms under rocqchk)", _rocq_proofs_case, lane="toolchain"),
        Case("Q25dd Stage-0 IR lowering, closed 9-family census, and proof erasure", _clients_lowering_and_erasure_case, lane="toolchain"),
        Case("Q25dd schema 2 copy constants, slot transitions and conversion arms", _copy_export_case, lane="toolchain"),
        Case("Q25dd schema 2 slot interpretation, frame and caller controls", _projected_slot_case, lane="toolchain"),
        Case("Q25dd schema 2 packet and source execution agree on all exits", _projected_packet_case, lane="toolchain"),
        Case("Q25dd schema 2 staging and retrieval round trip", _payload_case, lane="toolchain"),
        Case("Q25dd schema 2 refuses unsupported constants, payloads and guards", _export_refusals_case, lane="toolchain"),
        Case("Q25dd Stage-0 IR 5 independent negative controls", _negative_controls_case, lane="toolchain"),
        Case("Q25dd qualify_native_stage0_ir end-to-end", _qualify_end_to_end_case, lane="toolchain"),
        Case("Stage 0 rejects indexed compounds without losing plain stores", _indexed_compound_case, lane="toolchain"),
    ]
