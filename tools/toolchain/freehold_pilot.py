# SPDX-License-Identifier: Apache-2.0
"""Prepare the [FreeHold packet pilot](../README.md#freehold-packet-pilot-replay) for independent review."""

import re
import tempfile
from concurrent.futures import ThreadPoolExecutor
from itertools import batched
from pathlib import Path
from typing import cast

from toolchain import (
    copy_service_trial,
    corpus,
    first_slice,
    freehold_handoff,
    native_slot_replay,
    native_stage0_ir,
    packet_bundle,
    packet_clight,
    packet_clight_representation,
    packet_protected,
)
from toolchain.atomic import write_report
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import canonical_bytes, json_digest

type Report = dict[str, object]


def _changes(root: Path, base: str, revision: str, closure: dict[str, str]) -> dict[str, str | None]:
    """Match the consumer's byte inventories, including both sides of renames."""
    if (len(base) != len(revision) or not re.fullmatch("[0-9a-f]+", base)
            or corpus._git(root, "--no-replace-objects", "log", "-1", "--format=%H%x00", base, "--") != [base]):
        raise ValueError("FreeHold review base must be a full HoldFast commit ID")
    changes = corpus._git(root, "--no-replace-objects", "diff-tree", "-r", "-z", "--no-renames", "--raw",
                          "--no-abbrev", base, revision, "--")
    result = {}
    for header, name in batched(changes, 2, strict=True):
        _, _, old_blob, new_blob, _ = header.split()
        if old_blob != new_blob:
            result[name] = closure.get(name)
    return result


def _check_fields(report: object, label: str, /, **expected: object) -> None:
    """Compare JSON identities without accepting integers as Boolean verdicts."""
    if not isinstance(report, dict):
        raise TypeError(f"expected a {label} report object")
    for key, value in expected.items():
        if key not in report or canonical_bytes(report[key]) != canonical_bytes(value):
            raise ValueError(f"pilot {label} differs at {key}")


def _native_reports(root: Path, closure: dict[str, str], directory: Path) -> dict[str, str]:
    """Keep the exact projected Rocq input with both erased client exports."""
    packet = native_stage0_ir.lower_source_to_stage0_ir(root, Path(first_slice.EXAMPLE), schema=2)
    service, projection, slots = native_slot_replay.qualify_with_inputs(root)
    for client, source in ((packet, first_slice.EXAMPLE), (service, copy_service_trial.COPY_SERVICE_EXAMPLE.as_posix())):
        for module in (client, client.get("pre_erasure_ir"), client.get("erased_ir")):
            _check_fields(module, source, schema=2, scope="holdfast-native-stage0-ir-v2",
                          source_path=source, source_sha256=closure[source])
        _check_fields(client.get("proof_erasure"), source, byte_identical=True,
                      erased_ir_sha256=json_digest(client["erased_ir"]))
    projection_sha = sha256_bytes(projection)
    _check_fields(slots, "slot proof", scope="stage0-schema2-copy-slot-replay", accepted=True,
                  production_admission=False, axioms=[], source_sha256=service["source_sha256"],
                  erased_ir_sha256=json_digest(service["erased_ir"]), projection_sha256=projection_sha,
                  functions=list(native_slot_replay._SIGNATURES), theorems=list(native_slot_replay.THEOREMS))
    files = {"emitted_slots.v": projection_sha}
    (directory / "emitted_slots.v").write_bytes(projection)
    for name, report in (("packet-ir.json", packet), ("copy-ir.json", service), ("copy-slots.json", slots)):
        write_report(directory / name, report)
        files[name] = file_sha256(directory / name)
    return files


def _histories(root: Path, compiler: Path, protected: Report, closure_sha: str) -> tuple[Path, str]:
    """Reconstruct all ten histories in place and retain the original producer bytes."""
    history = packet_protected.qualify(root, compiler, all_exits=True)
    path = packet_bundle.subject(Path(str(history["directory"])), "report.json")
    verified = packet_protected.verify_histories(root, compiler, path)
    _check_fields(verified, "history replay", report=str(path), rocq_verified=True, deployed_claims_closed=False)
    digest = str(verified["report_sha256"])
    _, retained = packet_bundle.read_report(path, first_slice.RECEIPT_BYTES, digest)
    if canonical_bytes(retained) != canonical_bytes(history):
        raise ValueError("pilot protected history changed after execution")
    shared = ("producer_revision", "source_sha256", "component_sha256", "preprocessed_sha256",
              "component_assembly_sha256", "producers")
    _check_fields(retained, "protected history", scope=packet_protected.HISTORY_SCOPE,
                  source_closure_sha256=closure_sha, deployed_claims_closed=False,
                  **{key: protected[key] for key in shared})
    return path, digest


def _check_instance(header: Report, decision: Report) -> None:
    """Bind the specialized dispatcher to the decision's receipt, dump and compiler."""
    shared = ("schema", "producer_revision", "source_closure_sha256", "receipt_sha256", "ccomp_sha256",
              "clight_sha256", "assembly_sha256", "source_package", "compiler_replayed", "proof_replayed",
              "production_admission", "full_machine_refinement_closed", "missing_deployed_evidence")
    _check_fields(header, "Clight instance", scope="holdfast-packet-clight-instance",
                  **{key: decision[key] for key in shared})
    model = header.get("operation_model")
    if (not isinstance(model, dict) or not isinstance(instructions := model.get("instructions"), dict)
            or len(instructions) != 314 or not isinstance(rows := model.get("rows_sha256"), str)):
        raise ValueError("pilot Clight instance lacks the operation model")
    _check_fields(header.get("instance"), "dispatcher", discharged=len(instructions), machine_effects_proved=False,
                  instructions_sha256=json_digest(instructions), rows_sha256=rows)


def prepare(root: Path, output: Path, ccomp: Path, *, base: str | None = None, with_replays: bool = False) -> Report:
    """Publish only after fresh execution, transport verification and both proof replays."""
    if with_replays and base is None:
        raise ValueError("--with-replays requires --base for FreeHold's source comparison")
    compiler = ccomp.resolve(strict=True)
    if file_sha256(compiler) != packet_clight._CCOMP:
        raise ValueError("FreeHold pilot requires the reviewed Q39 compiler")
    revision = corpus.git_revision(root)
    closure = corpus.committed_source_closure(root, revision)
    closure_sha = json_digest(closure)
    changes = {} if base is None else _changes(root, base, revision, closure)
    with packet_bundle.destination(output) as stage:
        pending = stage
        if with_replays:
            pending = stage / "review"
            pending.mkdir()
        files = _native_reports(root, closure, pending)
        packet = first_slice.qualify(root, ccomp_path=compiler)
        protected = packet_protected.qualify(root, compiler)
        # Use the [per-run journal](first_slice.py#qualify). Another run can replace the latest receipt.
        receipt = Path(str(packet["directory"])) / "attempt.json"
        entry = Path(str(protected["directory"])) / "report.json"
        bundle = pending / "handoff"
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "handoff.json"
            manifest = freehold_handoff.build_handoff(
                root, output_path=path, ccomp_path=compiler, packet_receipt_path=receipt,
                protected_entry_path=entry, run_live_checks=True, replay_rocq=True,
            )
            files["handoff/handoff.json"] = file_sha256(path)
            freehold_handoff.verify_handoff(root, path, export_bundle=bundle)
        verified = freehold_handoff.verify_handoff(root, bundle, ccomp_path=compiler)
        _check_fields(manifest, "live handoff", run_live_checks=True, replay_rocq=True, git_revision=revision)
        _check_fields(verified, "portable handoff", git_revision=revision, manifest_sha256=manifest["manifest_sha256"],
                      protected_entry=manifest["protected_entry"], packet_replay=manifest["packet_replay"])
        # Q25ba records pending [deployed claims](../../PLAN.md#q25ba) even on a successful pilot.
        producers = manifest.get("local_producers")
        if not isinstance(producers, dict) or producers.keys() != {spec.item for spec in freehold_handoff.PRODUCER_SPECS}:
            raise ValueError("incomplete FreeHold pilot producer inventory")
        for item, producer in producers.items():
            live = producer.get("live_check") if isinstance(producer, dict) else None
            _check_fields(live, item, ran=True, accepted=item != "Q25ba")
        packet_dir = bundle / "packet"
        if with_replays:
            # Each Clight replay builds its own compiler and kernel context.
            with ThreadPoolExecutor(max_workers=2) as pool:
                instance = pool.submit(packet_clight_representation.qualify, root, packet_dir, compiler, instantiate=True)
                comparison = pool.submit(packet_clight_representation.qualify, root, packet_dir, compiler, decision=True)
                history, history_sha = _histories(root, compiler, protected, closure_sha)
                decision, header = comparison.result(), instance.result()
            _check_instance(header, decision)
            write_report(stage / "packet-header.json", header)
            raw, _ = packet_bundle.read_report(history, first_slice.RECEIPT_BYTES, history_sha)
            (stage / "protected-history.json").write_bytes(raw)
        else:
            decision = packet_clight_representation.qualify(root, packet_dir, compiler, decision=True)
        replay = cast("Report", verified["packet_replay"])
        _check_fields(decision, "Clight decision", schema=1, scope="holdfast-packet-clight-decision",
                      producer_revision=revision, source_closure_sha256=closure_sha,
                      receipt_sha256=replay["receipt_sha256"], ccomp_sha256=packet_clight._CCOMP,
                      compiler_replayed=True, proof_replayed=True, production_admission=False,
                      full_machine_refinement_closed=False,
                      missing_deployed_evidence=first_slice._unqualified_deployed_claims())
        protected_entry = cast("Report", verified["protected_entry"])
        if with_replays and (file_sha256(receipt) != replay["receipt_sha256"]
                             or file_sha256(entry) != protected_entry["report_sha256"]):
            raise ValueError("pilot original run changed before publication")
        # Recheck the staged bytes after the long compiler and proof replays.
        for name, digest in {
            **files, "handoff/packet/qualification.json": replay["receipt_sha256"],
            "handoff/protected/report.json": protected_entry["report_sha256"],
        }.items():
            if file_sha256(packet_bundle.subject(pending, name)) != digest:
                raise ValueError(f"pilot evidence changed before publication: {name}")
        write_report(pending / "packet-decision.json", decision)
        files["packet-decision.json"] = file_sha256(pending / "packet-decision.json")
        review: Report = {
            "schema": 1, "scope": "holdfast-freehold-pilot-review", "git_revision": revision,
            **({"base_revision": base, "changed_sources": changes} if base is not None else {}),
            "source_closure_sha256": closure_sha, "manifest_sha256": verified["manifest_sha256"],
            "receipt_sha256": replay["receipt_sha256"], "protected_entry": verified["protected_entry"],
            "slot_projection_sha256": files["emitted_slots.v"], "files_sha256": files,
            "deployed_claims": verified["deployed_claims"], "production_admission": False,
            "artifact_accepted": False, "full_machine_refinement_closed": False,
        }
        write_report(pending / "review.json", review)
        if with_replays:
            # FreeHold reads an exact six-file index and locates both reports beside the review directory.
            replays: Report = {
                "schema": 1, "scope": "holdfast-freehold-prepared-replays", "git_revision": revision,
                "base_revision": base, "prepared_pilot": str(output.absolute() / "review"),
                "review_sha256": file_sha256(pending / "review.json"),
                "prepared_header_sha256": file_sha256(stage / "packet-header.json"),
                "prepared_history_sha256": file_sha256(stage / "protected-history.json"),
                "deployed_claims": verified["deployed_claims"], "production_admission": False,
                "artifact_accepted": False, "full_machine_refinement_closed": False,
            }
            write_report(stage / "replays.json", replays)
            return replays
    return review
