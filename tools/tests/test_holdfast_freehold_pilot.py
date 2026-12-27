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
from toolchain.atomic import write_report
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

        def client(source: str) -> dict[str, object]:
            module = {"schema": 2, "scope": "holdfast-native-stage0-ir-v2",
                      "source_path": source, "source_sha256": closure[source]}
            return {
                **module, "pre_erasure_ir": module.copy(), "erased_ir": module,
                "proof_erasure": {"byte_identical": True, "erased_ir_sha256": json_digest(module)},
            }

        packet = client(first_slice.EXAMPLE)
        service = client(copy)
        projection = b"projection"
        slots = {
            "accepted": True, "source_sha256": closure[copy], "erased_ir_sha256": json_digest(service["erased_ir"]),
            "projection_sha256": sha256_bytes(projection), "axioms": [], "production_admission": False,
            "scope": "stage0-schema2-copy-slot-replay", "functions": list(native_slot_replay._SIGNATURES),
            "theorems": list(native_slot_replay.THEOREMS),
        }
        producers = {
            spec.item: {"live_check": {"ran": True, "accepted": spec.item != "Q25ba"}}
            for spec in freehold_handoff.PRODUCER_SPECS
        }
        manifest: dict[str, object] = {
            "git_revision": revision, "manifest_sha256": "manifest", "run_live_checks": True, "replay_rocq": True,
            "protected_entry": {"report_sha256": sha256_bytes(b"entry")}, "local_producers": producers,
            "packet_replay": {"receipt_sha256": sha256_bytes(b"receipt")},
        }
        portable = {**manifest, "deployed_claims": {}}
        decision: dict[str, object] = {
            "scope": "holdfast-packet-clight-decision", "schema": 1,
            "producer_revision": revision, "source_closure_sha256": json_digest(closure),
            "receipt_sha256": sha256_bytes(b"receipt"), "ccomp_sha256": file_sha256(compiler),
            "compiler_replayed": True, "proof_replayed": True, "production_admission": False,
            "full_machine_refinement_closed": False,
            "missing_deployed_evidence": first_slice._unqualified_deployed_claims(),
            "clight_sha256": "dump", "assembly_sha256": "assembly", "source_package": {"packet": "source"},
        }

        def handoff(_root: Path, *, output_path: Path, **_options: object) -> dict[str, object]:
            output_path.write_bytes(b"manifest")
            return manifest

        tamper = ""

        def verify(_root: Path, path: Path, *, export_bundle: Path | None = None,
                   ccomp_path: Path | None = None) -> dict[str, object]:
            if export_bundle is not None:
                (export_bundle / "packet").mkdir(parents=True)
                (export_bundle / "protected").mkdir()
                (export_bundle / "handoff.json").write_bytes(path.read_bytes())
                (export_bundle / "packet/qualification.json").write_bytes(b"receipt")
                (export_bundle / "protected/report.json").write_bytes(b"entry")
                return {}
            ensure(path.name == "handoff" and ccomp_path == compiler, "portable binding check skipped")
            if tamper:
                (path.parent / tamper).write_bytes(b"changed")
            return portable

        with (
            patch.object(packet_clight, "_CCOMP", file_sha256(compiler)),
            patch.object(native_stage0_ir, "lower_source_to_stage0_ir", return_value=packet),
            patch.object(native_slot_replay, "qualify_with_inputs", return_value=(service, projection, slots)),
            patch.object(first_slice, "qualify", return_value={"directory": str(root / "slice")}),
            patch.object(packet_protected, "qualify", return_value={"directory": str(root / "entry")}),
            patch.object(freehold_handoff, "build_handoff", side_effect=handoff) as build,
            patch.object(freehold_handoff, "verify_handoff", side_effect=verify),
            patch.object(packet_clight_representation, "qualify", return_value=decision) as replay,
        ):
            for target, key, bad in (
                (slots, "projection_sha256", "other"), (slots, "erased_ir_sha256", "other"),
                (slots, "scope", "other"), (slots, "production_admission", True), (slots, "theorems", []),
                (packet, "schema", 1), (service, "source_sha256", "other"), (packet, "source_path", copy),
                (packet, "erased_ir", service["erased_ir"]), (service, "pre_erasure_ir", packet["pre_erasure_ir"]),
                (service, "erased_ir", {}), (packet, "proof_erasure", {}),
                (manifest, "replay_rocq", False), (manifest, "run_live_checks", False),
                (manifest, "local_producers", {k: v for k, v in producers.items() if k != "Q25dd"}),
                (producers["Q25bb"], "live_check", {"ran": True, "accepted": False}),
                (producers["Q25ba"], "live_check", {"accepted": False}),
                (portable, "manifest_sha256", "other"), (portable, "protected_entry", {}),
                (portable, "packet_replay", {"receipt_sha256": "other"}),
                (decision, "producer_revision", "other"), (decision, "receipt_sha256", "other"),
                (decision, "source_closure_sha256", "other"), (decision, "proof_replayed", False),
                (decision, "scope", "other"), (decision, "schema", True), (decision, "compiler_replayed", 1),
                (decision, "production_admission", True), (decision, "full_machine_refinement_closed", True),
                (decision, "missing_deployed_evidence", {}),
            ):
                with patch.dict(target, {key: bad}), raises(ValueError, msg=f"pilot accepted changed {key}"):
                    freehold_pilot.prepare(root, output, compiler)
                ensure(not output.exists(), f"published partial evidence after changed {key}")
            for tamper in ("packet-ir.json", "copy-ir.json", "copy-slots.json", "emitted_slots.v",
                           "handoff/handoff.json", "handoff/packet/qualification.json", "handoff/protected/report.json"):
                with raises(ValueError, msg=f"pilot accepted altered {tamper}"):
                    freehold_pilot.prepare(root, output, compiler)
                ensure(not output.exists(), f"published partial evidence after altered {tamper}")
            tamper = ""
            review = freehold_pilot.prepare(root, output, compiler, base=revision)
            args = build.call_args.kwargs
            ensure(args["packet_receipt_path"] == root / "slice/attempt.json"
                   and args["protected_entry_path"] == root / "entry/report.json"
                   and args["run_live_checks"] and args["replay_rocq"], "pilot skipped fresh evidence")
            ensure(replay.call_args.args[1].parts[-2:] == ("handoff", "packet")
                   and replay.call_args.kwargs["decision"], "decision used local evidence")
            ensure(json.loads((output / "review.json").read_bytes()) == review
                   and review["git_revision"] == revision and review["production_admission"] is False
                   and review["base_revision"] == revision and review["changed_sources"] == {}
                   and review["slot_projection_sha256"] == file_sha256(output / "emitted_slots.v")
                   and review["files_sha256"] == {name: file_sha256(output / name) for name in (
                       "handoff/handoff.json", "packet-decision.json", "copy-ir.json", "packet-ir.json",
                       "copy-slots.json", "emitted_slots.v",
                   )}, "review does not identify the published evidence")
            with raises(ValueError, msg="existing export was replaced"):
                freehold_pilot.prepare(root, output, compiler)
            _replays(root, compiler, revision, decision, review)


def _replays(root: Path, compiler: Path, revision: str, decision: dict[str, object], review: dict[str, object]) -> None:
    output = root / "prepared"
    for directory in ("entry", "slice", "history"):
        (root / directory).mkdir()
    (root / "entry/report.json").write_bytes(b"entry")
    (root / "slice/attempt.json").write_bytes(b"receipt")
    original = root / "history/report.json"
    entry: dict[str, object] = {
        "directory": str(root / "entry"), "producer_revision": revision, "source_sha256": "source",
        "component_sha256": "component", "preprocessed_sha256": "preprocessed",
        "component_assembly_sha256": "assembly", "producers": {"ccomp": "compiler"},
    }
    history = {
        **entry, "scope": packet_protected.HISTORY_SCOPE, "directory": str(original.parent),
        "source_closure_sha256": decision["source_closure_sha256"], "deployed_claims_closed": False,
    }
    instructions = {str(i): "move" for i in range(314)}
    instance = {"discharged": 314, "machine_effects_proved": False, "rows_sha256": "rows",
                "instructions_sha256": json_digest(instructions)}
    header = {
        **decision, "scope": "holdfast-packet-clight-instance", "instance": instance,
        "operation_model": {"instructions": instructions, "rows_sha256": "rows"},
    }
    verification = {"report": str(original), "rocq_verified": True, "deployed_claims_closed": False}

    def execute(_root: Path, _compiler: Path, *, all_exits: bool = False) -> dict[str, object]:
        if not all_exits:
            return entry
        write_report(original, history)
        return history

    def verify(_root: Path, _compiler: Path, path: Path) -> dict[str, object]:
        ensure(path == original, "history verification moved away from the simulator outputs")
        return {"report_sha256": file_sha256(path), **verification}

    def clight(_root: Path, path: Path, _compiler: Path, **modes: bool) -> dict[str, object]:
        ensure(path.parts[-3:] == ("review", "handoff", "packet"), "Clight skipped the prepared receipt")
        ensure(modes in ({"decision": True}, {"instantiate": True}), "wrong Clight replay")
        return header if "instantiate" in modes else decision

    with (
        patch.object(packet_protected, "qualify", side_effect=execute),
        patch.object(packet_protected, "verify_histories", side_effect=verify),
        patch.object(packet_clight_representation, "qualify", side_effect=clight),
    ):
        with raises(ValueError, msg="prepared replay omitted the previous pin"):
            freehold_pilot.prepare(root, output, compiler, with_replays=True)
        for target, key, bad in (
            (header, "scope", "holdfast-packet-clight-header"), (header, "receipt_sha256", "other"),
            (header, "clight_sha256", "other"), (header, "source_closure_sha256", "other"),
            (header, "proof_replayed", 1), (header, "operation_model", {}),
            (instance, "instructions_sha256", "other"), (instance, "discharged", 313),
            (instance, "machine_effects_proved", True), (history, "scope", packet_protected.REPORT_SCOPE),
            (history, "component_assembly_sha256", "other"), (history, "producers", {}),
            (history, "deployed_claims_closed", 0), (verification, "rocq_verified", False),
            (verification, "report_sha256", "other"),
        ):
            with patch.dict(target, {key: bad}), raises(ValueError, msg=f"prepared replay accepted changed {key}"):
                freehold_pilot.prepare(root, output, compiler, base=revision, with_replays=True)
            ensure(not output.exists(), f"published partial replay after changed {key}")
        result = freehold_pilot.prepare(root, output, compiler, base=revision, with_replays=True)
        pilot = output / "review"
        ensure(json.loads((pilot / "review.json").read_bytes()) == review
               and json.loads((output / "replays.json").read_bytes()) == result
               and result["prepared_pilot"] == str(pilot)
               and result["review_sha256"] == file_sha256(pilot / "review.json")
               and result["prepared_header_sha256"] == file_sha256(output / "packet-header.json")
               and result["prepared_history_sha256"] == file_sha256(original)
               and (output / "protected-history.json").read_bytes() == original.read_bytes()
               and json.loads((output / "packet-header.json").read_bytes()) == header
               and result["production_admission"] is False, "prepared reports or review identities changed")


def cases() -> list[Case]:
    return [
        Case("FreeHold pin review lists changed and deleted sources relative to a commit", _changes),
        Case("FreeHold pilot refuses mixed proof inputs and publishes a complete handoff", _publish),
    ]
