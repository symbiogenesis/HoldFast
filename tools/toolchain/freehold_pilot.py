# SPDX-License-Identifier: Apache-2.0
"""Prepare the [FreeHold packet pilot](../README.md#freehold-packet-pilot-replay) for independent review."""

import re
import tempfile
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
from toolchain.jsonutil import json_digest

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


def _native_reports(root: Path, closure: dict[str, str], directory: Path) -> Report:
    """Keep the exact projected Rocq input with both erased client exports."""
    packet = native_stage0_ir.lower_source_to_stage0_ir(root, Path(first_slice.EXAMPLE), schema=2)
    service, projection, slots = native_slot_replay.qualify_with_inputs(root)
    if (packet["source_sha256"] != closure[first_slice.EXAMPLE]
            or service["source_sha256"] != closure[copy_service_trial.COPY_SERVICE_EXAMPLE.as_posix()]):
        raise ValueError("Stage 0 clients differ from the committed pilot sources")
    if (slots["source_sha256"] != service["source_sha256"]
            or slots["erased_ir_sha256"] != json_digest(service["erased_ir"])
            or slots["projection_sha256"] != sha256_bytes(projection)
            or slots["accepted"] is not True or slots["axioms"] != []):
        raise ValueError("slot proof does not match the exported copy service")
    write_report(directory / "packet-ir.json", packet)
    write_report(directory / "copy-ir.json", service)
    write_report(directory / "copy-slots.json", slots)
    (directory / "emitted_slots.v").write_bytes(projection)
    return slots


def prepare(root: Path, output: Path, ccomp: Path, *, base: str | None = None) -> Report:
    """Publish only after fresh execution, transport verification and both proof replays."""
    compiler = ccomp.resolve(strict=True)
    if file_sha256(compiler) != packet_clight._CCOMP:
        raise ValueError("FreeHold pilot requires the reviewed Q39 compiler")
    revision = corpus.git_revision(root)
    closure = corpus.committed_source_closure(root, revision)
    changes = {} if base is None else _changes(root, base, revision, closure)
    with packet_bundle.destination(output) as pending:
        slots = _native_reports(root, closure, pending)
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
            freehold_handoff.verify_handoff(root, path, export_bundle=bundle)
        verified = freehold_handoff.verify_handoff(root, bundle, ccomp_path=compiler)
        if (verified["manifest_sha256"] != manifest["manifest_sha256"] or verified["git_revision"] != revision
                or verified["protected_entry"] != manifest["protected_entry"]):
            raise ValueError("portable handoff differs from the live pilot")
        # Q25ba records pending [deployed claims](../../PLAN.md#q25ba) even on a successful pilot.
        producers = cast("dict[str, Report]", manifest["local_producers"])
        for item, producer in producers.items():
            live = producer["live_check"]
            if not isinstance(live, dict) or live.get("accepted") is not (item != "Q25ba"):
                raise ValueError(f"unexpected pilot producer verdict for {item}")
        decision = packet_clight_representation.qualify(root, bundle / "packet", compiler, decision=True)
        replay = cast("Report", verified["packet_replay"])
        if (decision["producer_revision"] != revision or decision["source_closure_sha256"] != json_digest(closure)
                or decision["receipt_sha256"] != replay["receipt_sha256"]
                or decision["ccomp_sha256"] != packet_clight._CCOMP or decision["proof_replayed"] is not True):
            raise ValueError("Clight decision does not match the portable pilot")
        write_report(pending / "packet-decision.json", decision)
        reports = ("handoff/handoff.json", "packet-decision.json", "packet-ir.json",
                   "copy-ir.json", "copy-slots.json", "emitted_slots.v")
        review: Report = {
            "schema": 1, "scope": "holdfast-freehold-pilot-review", "git_revision": revision,
            **({"base_revision": base, "changed_sources": changes} if base is not None else {}),
            "source_closure_sha256": json_digest(closure), "manifest_sha256": verified["manifest_sha256"],
            "receipt_sha256": replay["receipt_sha256"], "protected_entry": verified["protected_entry"],
            "slot_projection_sha256": slots["projection_sha256"],
            "files_sha256": {name: file_sha256(pending / name) for name in reports},
            "deployed_claims": verified["deployed_claims"], "production_admission": False,
            "artifact_accepted": False, "full_machine_refinement_closed": False,
        }
        write_report(pending / "review.json", review)
    return review
