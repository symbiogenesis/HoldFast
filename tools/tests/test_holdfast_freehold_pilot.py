# SPDX-License-Identifier: Apache-2.0
"""Check the [pilot export](../toolchain/freehold_pilot.py) across producer and portable boundaries."""

import json
from pathlib import Path
from unittest.mock import patch

from tests.fanout_fixture import commit, committed_sandbox, git
from tests.harness import Case, ensure, raises
from toolchain import (
    corpus,
    first_slice,
    freehold_handoff,
    freehold_pilot,
    native_slot_replay,
    native_stage0_ir,
    packet_clight,
    packet_clight_representation,
    packet_protected,
)
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import json_digest


def _changes() -> None:
    with committed_sandbox({"old proof": "proof", "keep": "same", "helper": "old"}, configured=True) as (root, base):
        git(root, "mv", "old proof", "new proof")
        git(root, "update-index", "--chmod=+x", "keep")
        (root / "helper").write_bytes(b"new")
        git(root, "add", "helper")
        revision = commit(root, "change helper, rename proof and mark keep executable")
        closure = corpus.committed_source_closure(root, revision)
        ensure(freehold_pilot._changes(root, base, revision, closure) == {
            "old proof": None, "new proof": sha256_bytes(b"proof"), "helper": sha256_bytes(b"new"),
        }, "byte changes omitted or incorrectly hashed, or mode-only change reported")
        for wrong in ("HEAD", base[:12], "--all", git(root, "rev-parse", "HEAD^{tree}")):
            with raises((ValueError, RuntimeError), msg="review accepted a non-commit base"):
                freehold_pilot._changes(root, wrong, revision, closure)


def _publish() -> None:
    copy = "examples/copy_service.hf"
    with committed_sandbox({first_slice.EXAMPLE: "packet", copy: "copy"}) as (root, revision):
        output = root / "pilot"
        compiler = root / "ccomp"
        compiler.write_bytes(b"compiler")
        closure = corpus.committed_source_closure(root, revision)
        service = {"source_sha256": closure[copy], "erased_ir": {"value": 1}}
        projection = b"projection"
        slots = {
            "accepted": True, "source_sha256": closure[copy], "erased_ir_sha256": json_digest(service["erased_ir"]),
            "projection_sha256": sha256_bytes(projection), "axioms": [],
        }
        producer = {"live_check": {"accepted": True}}
        manifest = {
            "git_revision": revision, "manifest_sha256": "manifest", "protected_entry": {"report_sha256": "entry"},
            "local_producers": {"Q25ba": {"live_check": {"accepted": False}}, "Q25bb": producer},
        }
        portable: dict[str, object] = {
            **manifest, "packet_replay": {"receipt_sha256": "receipt"}, "deployed_claims": {},
        }
        decision = {
            "producer_revision": revision, "source_closure_sha256": json_digest(closure),
            "receipt_sha256": "receipt", "ccomp_sha256": file_sha256(compiler), "proof_replayed": True,
        }

        def verify(_root: Path, path: Path, *, export_bundle: Path | None = None,
                   ccomp_path: Path | None = None) -> dict[str, object]:
            if export_bundle is not None:
                export_bundle.mkdir()
                (export_bundle / "handoff.json").write_bytes(b"manifest")
                return {}
            ensure(path.name == "handoff" and ccomp_path == compiler, "portable binding check skipped")
            return portable

        with (
            patch.object(packet_clight, "_CCOMP", file_sha256(compiler)),
            patch.object(native_stage0_ir, "lower_source_to_stage0_ir",
                         return_value={"source_sha256": closure[first_slice.EXAMPLE]}),
            patch.object(native_slot_replay, "qualify_with_inputs", return_value=(service, projection, slots)),
            patch.object(first_slice, "qualify", return_value={"directory": str(root / "slice")}),
            patch.object(packet_protected, "qualify", return_value={"directory": str(root / "entry")}),
            patch.object(freehold_handoff, "build_handoff", return_value=manifest) as build,
            patch.object(freehold_handoff, "verify_handoff", side_effect=verify),
            patch.object(packet_clight_representation, "qualify", return_value=decision) as replay,
        ):
            for target, key, bad in (
                (slots, "projection_sha256", "other"), (slots, "erased_ir_sha256", "other"),
                (service, "source_sha256", "other"), (producer, "live_check", {"accepted": False}),
                (portable, "manifest_sha256", "other"), (portable, "protected_entry", {}),
                (decision, "producer_revision", "other"), (decision, "receipt_sha256", "other"),
                (decision, "source_closure_sha256", "other"), (decision, "proof_replayed", False),
            ):
                with patch.dict(target, {key: bad}), raises(ValueError, msg=f"pilot accepted changed {key}"):
                    freehold_pilot.prepare(root, output, compiler)
                ensure(not output.exists(), f"published partial evidence after changed {key}")
            review = freehold_pilot.prepare(root, output, compiler)
            args = build.call_args.kwargs
            ensure(args["packet_receipt_path"] == root / "slice/attempt.json"
                   and args["protected_entry_path"] == root / "entry/report.json"
                   and args["run_live_checks"] and args["replay_rocq"], "pilot skipped fresh evidence")
            ensure(replay.call_args.args[1].parts[-2:] == ("handoff", "packet")
                   and replay.call_args.kwargs["decision"], "decision used local evidence")
            ensure(json.loads((output / "review.json").read_bytes()) == review
                   and review["git_revision"] == revision and review["production_admission"] is False
                   and review["files_sha256"] == {name: file_sha256(output / name) for name in (
                       "handoff/handoff.json", "packet-decision.json", "copy-ir.json", "packet-ir.json",
                       "copy-slots.json", "emitted_slots.v",
                   )}, "review does not identify the published evidence")
            with raises(ValueError, msg="existing export was replaced"):
                freehold_pilot.prepare(root, output, compiler)


def cases() -> list[Case]:
    return [
        Case("FreeHold pin review lists changed and deleted sources relative to a commit", _changes),
        Case("FreeHold pilot refuses mixed proof inputs and publishes a complete handoff", _publish),
    ]
