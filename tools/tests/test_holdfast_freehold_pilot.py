# SPDX-License-Identifier: Apache-2.0
"""Check the [pilot export](../toolchain/freehold_pilot.py) across producer and portable boundaries."""

import json
from functools import cache
from pathlib import Path
from threading import Event
from typing import cast
from unittest.mock import patch

from tests.fanout_fixture import commit, committed_sandbox, git
from tests.harness import Case, ensure, raises
from toolchain import (
    corpus,
    first_slice,
    freehold_handoff,
    freehold_pilot,
    native_packet_replay,
    native_payload_replay,
    native_service_replay,
    native_slot_replay,
    native_stage0_ir,
    native_stage0_opt,
    packages,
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
    sources = {first_slice.EXAMPLE: "packet", copy: "copy", "tools/rocq/paired_sort.v": "proof",
               "tools/toolchain/loan_saturation.py": "loans"}
    with committed_sandbox(sources) as (root, revision):
        output = root / "pilot"
        compiler = root / "ccomp"
        compiler.write_bytes(b"compiler")
        closure = corpus.committed_source_closure(root, revision)

        def client(source: str) -> dict[str, object]:
            module = {"schema": 2, "scope": "holdfast-native-stage0-ir-v2",
                      "source_path": source, "source_sha256": closure[source]}
            return {
                **module, "pre_erasure_ir": {**module, "proof": True}, "erased_ir": module,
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
            # This fixture keeps one immutable commit throughout the refusal matrix. Reuse
            # its Git listings only. Every run still checks the current worktree bytes.
            patch.object(corpus, "_git", cache(corpus._git)),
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
            for subject in (compiler, root / copy):
                original = subject.read_bytes()

                def change_input(*_args: object, path: Path = subject, **_kwargs: object) -> dict[str, object]:
                    path.write_bytes(b"changed")
                    return decision

                with patch.object(packet_clight_representation, "qualify", side_effect=change_input), raises(
                        ValueError, msg=f"pilot accepted a change to {subject.name} during the decision proof"):
                    freehold_pilot.prepare(root, output, compiler)
                ensure(not output.exists(), "published a pilot after its inputs changed")
                subject.write_bytes(original)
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
        ensure(corpus.git_revision(root) == revision, "pilot changed the frozen fixture revision")
        ensure(corpus.committed_source_closure(root, revision) == closure, "pilot modified tracked inputs")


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
    scope = packet_protected._execution_scope(
        {case: sha256_bytes(case.encode()) for case in packet_protected.ALL_CASES},
        validation="simulator-observed", all_exits=True,
    )
    history = {
        **entry, "scope": packet_protected.HISTORY_SCOPE, "directory": str(original.parent),
        "source_closure_sha256": decision["source_closure_sha256"], "deployed_claims_closed": False,
        "execution_scope": scope,
    }
    instructions = {str(i): "move" for i in range(314)}
    instance = {"discharged": 314, "machine_effects_proved": False, "rows_sha256": "rows",
                "instructions_sha256": json_digest(instructions)}
    header = {
        **decision, "scope": "holdfast-packet-clight-instance", "instance": instance,
        "operation_model": {"instructions": instructions, "rows_sha256": "rows"},
    }
    verification = {"report": str(original), "rocq_verified": True, "deployed_claims_closed": False,
                    "execution_scope": {**scope, "validation": "retained-trace-replay"}}

    def execute(_root: Path, _compiler: Path, *, all_exits: bool = False) -> dict[str, object]:
        if not all_exits:
            return entry
        write_report(original, history)
        return history

    def verify(_root: Path, _compiler: Path, path: Path) -> dict[str, object]:
        ensure(path == original, "history verification moved away from the simulator outputs")
        return {"report_sha256": file_sha256(path), **verification}

    supplemental = {kind: {**decision, "scope": f"holdfast-packet-clight-{kind}"}
                    for kind in ("caller", "loop", "read", "representation")}

    def clight(_root: Path, path: Path, _compiler: Path, **modes: bool) -> dict[str, object]:
        ensure(path.parts[-3:] == ("review", "handoff", "packet"), "Clight skipped the prepared receipt")
        if modes.keys() == {"caller", "loop", "read"}:
            selected = [name for name, enabled in modes.items() if enabled]
            ensure(len(selected) <= 1, "multiple supplemental proof modes")
            return supplemental[selected[0] if selected else "representation"]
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
            (verification, "report_sha256", "other"), (verification, "execution_scope", scope),
            (verification, "report_sha256", None), (scope, "cases", {}), (verification, "report", "other"),
        ):
            with patch.dict(target, {key: bad}), raises(ValueError, msg=f"prepared replay accepted changed {key}"):
                freehold_pilot.prepare(root, output, compiler, base=revision, with_replays=True)
            ensure(not output.exists(), f"published partial replay after changed {key}")
        with patch.object(corpus, "git_revision", side_effect=[revision, "0" * len(revision)]), raises(
                ValueError, msg="prepared replay accepted a different final revision"):
            freehold_pilot.prepare(root, output, compiler, base=revision, with_replays=True)
        ensure(not output.exists(), "published a replay across revisions")
        result = freehold_pilot.prepare(root, output, compiler, base=revision, with_replays=True)
        pilot = output / "review"
        ensure(json.loads((pilot / "review.json").read_bytes()) == review
               and json.loads((output / "replays.json").read_bytes()) == result
               and result["prepared_pilot"] == str(pilot)
               and result["review_sha256"] == file_sha256(pilot / "review.json")
               and result["prepared_header_sha256"] == file_sha256(output / "packet-header.json")
               and result["prepared_history_sha256"] == file_sha256(original)
               and (output / "protected-history.json").read_bytes() == original.read_bytes()
               and json.loads((output / "protected-recheck.json").read_bytes())
               == {**verification, "report_sha256": result["prepared_history_sha256"]}
               and json.loads((output / "packet-header.json").read_bytes()) == header
               and result["production_admission"] is False, "prepared reports or review identities changed")
        ensure(not (output / "bundle.json").exists(), "legacy replay unexpectedly wrote a bundle")
        _supplements(root, revision, compiler, pilot, result, decision, supplemental)


def _supplements(root: Path, revision: str, compiler: Path, pilot: Path, replays: dict[str, object],
                 decision: dict[str, object], clight: dict[str, dict[str, object]]) -> None:
    common = {"schema": 1, "accepted": True, "rocq_verified": True, "axioms": []}
    clients, optimized = {}, {}
    ir: dict[str, object] = {
        **common, "scope": "holdfast-native-stage0-ir-v1", "clients": clients, "production_admission": False,
        "theorems": list(native_stage0_ir.NATIVE_STAGE0_IR_THEOREMS),
    }
    opt = {**common, "scope": "holdfast-native-stage0-opt-v1", "clients": optimized,
           "theorems": list(native_stage0_opt.NATIVE_STAGE0_OPT_THEOREMS),
           "translation_validation": {"rocq_verified": True, "production_admission": False}}
    reports: dict[str, dict[str, object]] = {}
    frames = {}
    for kind, name, export, theorems in (
        ("packet", "first_slice", "packet-ir.json", native_packet_replay.THEOREMS),
        ("service", "copy_service", "copy-ir.json", native_service_replay.THEOREMS),
    ):
        client = json.loads((pilot / export).read_bytes())
        clients[name] = {key: client[key] for key in ("source_path", "source_sha256")}
        annotated, erased = json_digest(client["pre_erasure_ir"]), json_digest(client["erased_ir"])
        optimized[name] = {"input_ir_sha256": annotated, "optimized_ir_sha256": erased, "idempotent": True}
        proof = name.encode("ascii")
        frames[kind] = {"annotated_sha256": annotated, "proof_sha256": sha256_bytes(proof)}
        reports[kind] = {
            "scope": f"stage0-schema2-{kind}-replay", "accepted": True, "production_admission": False,
            "source_sha256": client["source_sha256"], "erased_ir_sha256": erased,
            "frames": frames[kind], "axioms": [], "theorems": list(theorems),
        }
    payload = {**reports["service"], "scope": "stage0-schema2-payload-replay",
               "theorems": list(native_payload_replay.THEOREMS)}
    additions = {**decision, "scope": "holdfast-packet-clight-additions"}
    inventories = {
        "clight": ("packet-caller.json", "packet-clight.json", "packet-loop.json", "packet-read.json",
                   "packet-representation.json"),
        "native": ("copy-ir.json", "copy_service-frames.v", "first_slice-frames.v", "native-opt.json",
                   "native-packet.json", "native-payload.json", "native-service.json", "native-stage0-ir.json",
                   "packet-ir.json"),
    }

    def prepare(directory: Path, *groups: str, replay: bool = True) -> dict[str, object]:
        return freehold_pilot.prepare(root, directory, compiler, base=revision, with_replays=replay,
                                     with_clight="clight" in groups, with_native="native" in groups)

    inputs = {"toolchain/../rocq/paired_sort.v": sha256_bytes(b"proof"),
              "toolchain/loan_saturation.py": sha256_bytes(b"loans")}
    with (
        patch.object(packages, "PRODUCER_INPUTS", tuple(inputs)),
        patch.object(packet_clight, "qualify", return_value=additions) as add,
        patch.object(native_stage0_ir, "qualify_native_stage0_ir", return_value=ir) as stage0,
        patch.object(native_stage0_opt, "qualify_native_stage0_opt", return_value=opt) as optimizer,
        patch.object(native_packet_replay, "qualify_with_frames", return_value=(b"first_slice", reports["packet"])),
        patch.object(native_service_replay, "qualify_with_frames", return_value=(b"copy_service", reports["service"])),
        patch.object(native_payload_replay, "qualify", return_value=payload) as check_payload,
    ):
        for selection in (("clight",), ("native",), ("clight", "native")):
            directory = root / "-".join(selection)
            with raises(ValueError, msg="supplement accepted without prepared replays"):
                prepare(directory, *selection, replay=False)
            with patch.object(freehold_pilot, "inner_worker_budget", return_value=1):
                index = prepare(directory, *selection)
            ensure(json.loads((directory / "bundle.json").read_bytes()) == index
                   and index["scope"] == "holdfast-freehold-replay-bundle" and index["schema"] == 1
                   and index["package_frontend"] == {"inputs_sha256": inputs, "frontend_sha256": json_digest(inputs)}
                   and index["base_revision"] == index["git_revision"] == revision
                   and index["prepared_replays_sha256"] == file_sha256(directory / "replays.json")
                   and all(index[key] == decision[key] for key in ("ccomp_sha256", "source_closure_sha256", "receipt_sha256"))
                   and all(index[key] is False for key in ("production_admission", "artifact_accepted",
                                                            "full_machine_refinement_closed")), "wrong bundle identity")
            ensure(json.loads((directory / "replays.json").read_bytes()) == {
                **replays, "prepared_pilot": str(directory / "review"),
            }, "bundle changed the existing replay index")
            sections = cast("dict[str, object]", index["sections"])
            ensure(sections.keys() == set(selection), "unexpected supplemental group")
            for group, names in inventories.items():
                if group not in selection:
                    ensure(all(not (directory / name).exists() for name in names), "unrequested evidence emitted")
                    continue
                files = {name: file_sha256(directory / name) for name in names}
                # FreeHold hashes these records in this order, independently of JSON key order.
                rows = [revision, *(f"{files[name]}  {name}" for name in names), ""]
                ensure(sections[group] == {"files_sha256": files,
                                           "inventory_sha256": sha256_bytes("\n".join(rows).encode("ascii"))},
                       f"{group} inventory incompatible with FreeHold")
            if "native" in selection:
                for export in ("copy-ir.json", "packet-ir.json"):
                    ensure((directory / export).read_bytes() == (pilot / export).read_bytes(), "export bytes changed")
                ensure((directory / "first_slice-frames.v").read_bytes() == b"first_slice"
                       and (directory / "copy_service-frames.v").read_bytes() == b"copy_service", "mixed proofs")
        ensure(add.call_count == stage0.call_count == optimizer.call_count == check_payload.call_count == 2,
               "ran unrequested replays")
        stage0.assert_called_with(root, replay_rocq=True)
        optimizer.assert_called_with(root, replay_rocq=True)

        caller_started, native_started = Event(), Event()
        histories, clight_report = freehold_pilot._histories, freehold_pilot._clight_report

        def blocked_history(source: Path, compiler_path: Path, protected: dict[str, object],
                            closure_sha: str) -> tuple[Path, str, dict[str, object]]:
            ensure(caller_started.wait(10), "supplemental proofs waited for unrelated history checks")
            return histories(source, compiler_path, protected, closure_sha)

        def overlap(source: Path, packet: Path, compiler_path: Path, kind: str) -> dict[str, object]:
            if kind == "caller":
                caller_started.set()
                ensure(native_started.wait(10), "native proofs waited for the caller report")
            return clight_report(source, packet, compiler_path, kind)

        def mark_native(_root: Path, *, replay_rocq: bool) -> dict[str, object]:
            ensure(replay_rocq, "parallel native replay skipped Rocq")
            native_started.set()
            return ir

        with (
            patch.object(freehold_pilot, "inner_worker_budget", return_value=3) as budget,
            patch.object(freehold_pilot, "_histories", side_effect=blocked_history),
            patch.object(freehold_pilot, "_clight_report", side_effect=overlap),
            patch.object(native_stage0_ir, "qualify_native_stage0_ir", side_effect=mark_native),
        ):
            parallel = prepare(root / "parallel", *inventories)
            budget.assert_called_once_with(3)
            ensure(parallel["sections"] == index["sections"], "parallel replay changed a report or proof inventory")

        failed = root / "failed"
        read_failed = Event()

        def refuse(source: Path, packet: Path, compiler_path: Path, kind: str) -> dict[str, object]:
            if kind == "read":
                read_failed.set()
                raise RuntimeError("reader refused")
            if kind == "caller":
                ensure(read_failed.wait(10), "independent proof could not run while caller was busy")
                raise ValueError("caller refused")
            return clight_report(source, packet, compiler_path, kind)

        with (
            patch.object(freehold_pilot, "inner_worker_budget", return_value=3),
            patch.object(freehold_pilot, "_clight_report", side_effect=refuse),
            raises(ValueError, msg="accepted failed Clight proofs") as refusal,
        ):
            prepare(failed, "clight")
        ensure(str(refusal.exception) == "caller refused" and not failed.exists(),
               "parallel replay reported an out-of-order failure or published incomplete evidence")
        with patch.object(packages, "PRODUCER_INPUTS", ("missing.py",)), raises(
                ValueError, msg="accepted package input missing from the committed files"):
            prepare(failed, "clight")
        ensure(not failed.exists(), "published a bundle with an incomplete package fingerprint")
        for target, key, bad in (
            (additions, "receipt_sha256", "different"), (clight["read"], "ccomp_sha256", "wrong"),
            (clight["loop"], "producer_revision", "other"), (clight["caller"], "proof_replayed", 1),
            (clight["representation"], "scope", "wrong"), (ir, "rocq_verified", False),
            (clients["copy_service"], "source_sha256", "other"), (opt, "accepted", 1),
            (optimized["first_slice"], "input_ir_sha256", "other"), (reports["service"], "axioms", ["unexpected"]),
            (frames["packet"], "proof_sha256", "other"), (frames["service"], "annotated_sha256", "other"),
            (payload, "erased_ir_sha256", "other"), (reports["packet"], "production_admission", True),
        ):
            with patch.dict(target, {key: bad}), raises(ValueError, msg=f"bundle accepted changed {key}"):
                prepare(failed, *inventories)
            ensure(not failed.exists(), f"published partial bundle on changed {key}")

        def tamper(_root: Path) -> str:
            # The final revision check follows every worker, regardless of completion order.
            if add.called:
                stage = add.call_args.args[1].parents[2]
                ensure((stage / subject).is_file(), "tamper control ran before the corresponding evidence existed")
                (stage / subject).write_bytes(b"changed")
            return revision

        for subject in ("packet-read.json", "copy-ir.json", "first_slice-frames.v", "protected-history.json",
                        "protected-recheck.json", "packet-header.json", "review/packet-ir.json",
                        str(root / "history/report.json")):
            add.reset_mock()
            with (patch.object(corpus, "git_revision", side_effect=tamper),
                  raises(ValueError, msg=f"bundle accepted modified {subject}")):
                prepare(failed, *inventories)
            ensure(not failed.exists(), "modified evidence published")


def cases() -> list[Case]:
    return [
        Case("FreeHold pin review lists changed and deleted sources relative to a commit", _changes),
        Case("FreeHold pilot refuses mixed proof inputs and publishes a complete handoff", _publish),
    ]
