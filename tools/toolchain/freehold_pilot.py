# SPDX-License-Identifier: Apache-2.0
"""Prepare the [FreeHold packet pilot](../README.md#freehold-packet-pilot-replay) for independent review."""

import posixpath
import re
import tempfile
from concurrent.futures import Future, ThreadPoolExecutor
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
    packages,
    packet_bundle,
    packet_clight,
    packet_clight_representation,
    packet_protected,
)
from toolchain.atomic import write_report
from toolchain.hashing import file_sha256, inner_worker_budget, sha256_bytes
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


def _histories(root: Path, compiler: Path, protected: Report, closure_sha: str) -> tuple[Path, str, Report]:
    """Reconstruct all ten histories in place and retain the original producer bytes."""
    history = packet_protected.qualify(root, compiler, all_exits=True)
    path = packet_bundle.subject(Path(str(history["directory"])), "report.json")
    verified = packet_protected.verify_histories(root, compiler, path)
    scope = history.get("execution_scope")
    if (not isinstance(scope, dict) or not isinstance(cases := scope.get("cases"), dict)
            or cases.keys() != set(packet_protected.ALL_CASES)):
        raise ValueError("pilot protected history lacks the complete case inventory")
    _check_fields(scope, "history execution", endpoint=packet_protected.HISTORY_SCOPE, validation="simulator-observed")
    _check_fields(verified, "history replay", report=str(path), rocq_verified=True, deployed_claims_closed=False,
                  execution_scope={**scope, "validation": "retained-trace-replay"})
    digest = verified.get("report_sha256")
    if not isinstance(digest, str) or not re.fullmatch("[0-9a-f]{64}", digest):
        raise ValueError("pilot protected history lacks the verified report digest")
    _, retained = packet_bundle.read_report(path, first_slice.RECEIPT_BYTES, digest)
    if canonical_bytes(retained) != canonical_bytes(history):
        raise ValueError("pilot protected history changed after execution")
    shared = ("producer_revision", "source_sha256", "component_sha256", "preprocessed_sha256",
              "component_assembly_sha256", "producers")
    _check_fields(retained, "protected history", scope=packet_protected.HISTORY_SCOPE,
                  source_closure_sha256=closure_sha, deployed_claims_closed=False,
                  **{key: protected[key] for key in shared})
    return path, digest, verified


def _check_clight(report: Report, decision: Report, kind: str) -> None:
    """All packet proofs must use the decision's exact receipt, dump and compiler."""
    shared = ("schema", "producer_revision", "source_closure_sha256", "receipt_sha256", "ccomp_sha256",
              "clight_sha256", "assembly_sha256", "source_package", "compiler_replayed", "proof_replayed",
              "production_admission", "full_machine_refinement_closed", "missing_deployed_evidence")
    _check_fields(report, f"Clight {kind}", scope=f"holdfast-packet-clight-{kind}",
                  **{key: decision[key] for key in shared})


def _check_instance(header: Report, decision: Report) -> None:
    _check_clight(header, decision, "instance")
    model = header.get("operation_model")
    if (not isinstance(model, dict) or not isinstance(instructions := model.get("instructions"), dict)
            or len(instructions) != 314 or not isinstance(rows := model.get("rows_sha256"), str)):
        raise ValueError("pilot Clight instance lacks the operation model")
    _check_fields(header.get("instance"), "dispatcher", discharged=len(instructions), machine_effects_proved=False,
                  instructions_sha256=json_digest(instructions), rows_sha256=rows)


def _clight_report(root: Path, packet: Path, compiler: Path, kind: str) -> Report:
    if kind == "clight":
        return packet_clight.qualify(root, packet, compiler)
    return packet_clight_representation.qualify(root, packet, compiler, read=kind == "read",
                                                caller=kind == "caller", loop=kind == "loop")


def _clight_reports(stage: Path, decision: Report, proofs: dict[str, Future[Report]]) -> dict[str, str]:
    files = {}
    for kind in ("caller", "clight", "loop", "read", "representation"):
        report = proofs[kind].result()
        _check_clight(report, decision, "additions" if kind == "clight" else kind)
        path = stage / f"packet-{kind}.json"
        write_report(path, report)
        files[path.name] = file_sha256(path)
    return files


def _client(report: Report, name: str) -> object:
    clients = report.get("clients")
    if not isinstance(clients, dict) or clients.keys() != {"first_slice", "copy_service"}:
        raise ValueError("pilot native replay requires both clients")
    return clients[name]


def _native_replays(root: Path, stage: Path, pilot: dict[str, str]) -> dict[str, str]:
    """Join each producer's proof inputs to the exact schema 2 exports in the pilot."""
    from toolchain import (
        native_packet_replay,
        native_payload_replay,
        native_service_replay,
        native_stage0_opt,
    )

    ir = native_stage0_ir.qualify_native_stage0_ir(root, replay_rocq=True)
    _check_fields(ir, "native IR", schema=1, scope="holdfast-native-stage0-ir-v1", accepted=True,
                  rocq_verified=True, axioms=[], production_admission=False,
                  theorems=list(native_stage0_ir.NATIVE_STAGE0_IR_THEOREMS))
    opt = native_stage0_opt.qualify_native_stage0_opt(root, replay_rocq=True)
    _check_fields(opt, "native optimizer", schema=1, scope="holdfast-native-stage0-opt-v1", accepted=True,
                  rocq_verified=True, axioms=[], theorems=list(native_stage0_opt.NATIVE_STAGE0_OPT_THEOREMS))
    _check_fields(opt.get("translation_validation"), "native translation", rocq_verified=True, production_admission=False)
    reports = {"stage0-ir": ir, "opt": opt}
    files = {}
    for name, kind, export, producer in (
        ("first_slice", "packet", "packet-ir.json", native_packet_replay),
        ("copy_service", "service", "copy-ir.json", native_service_replay),
    ):
        raw, client = packet_bundle.read_report(packet_bundle.subject(stage / "review", export),
                                                first_slice.RECEIPT_BYTES, pilot[export])
        (stage / export).write_bytes(raw)
        files[export] = pilot[export]
        source = client["source_sha256"]
        annotated, erased = json_digest(client["pre_erasure_ir"]), json_digest(client["erased_ir"])
        _check_fields(_client(ir, name), name, source_path=client["source_path"], source_sha256=source)
        _check_fields(_client(opt, name), name, input_ir_sha256=annotated, optimized_ir_sha256=erased, idempotent=True)
        frames, report = producer.qualify_with_frames(root)
        _check_fields(report, kind, scope=f"stage0-schema2-{kind}-replay", accepted=True, production_admission=False,
                      source_sha256=source, erased_ir_sha256=erased, axioms=[], theorems=list(producer.THEOREMS))
        digest = sha256_bytes(frames)
        _check_fields(report.get("frames"), name, annotated_sha256=annotated, proof_sha256=digest)
        proof = stage / f"{name}-frames.v"
        proof.write_bytes(frames)
        files[proof.name] = digest
        reports[kind] = report
        if kind == "service":
            payload = native_payload_replay.qualify(root)
            _check_fields(payload, "payload", scope="stage0-schema2-payload-replay", accepted=True,
                          source_sha256=source, erased_ir_sha256=erased, production_admission=False,
                          axioms=[], theorems=list(native_payload_replay.THEOREMS))
            reports["payload"] = payload
    for kind, report in reports.items():
        path = stage / f"native-{kind}.json"
        write_report(path, report)
        files[path.name] = file_sha256(path)
    return files


def _section(revision: str, files: dict[str, str]) -> Report:
    """Match FreeHold's revision line and sorted sha256sum records, including the final LF."""
    inventory = revision + "\n" + "".join(f"{files[name]}  {name}\n" for name in sorted(files))
    return {"files_sha256": files, "inventory_sha256": sha256_bytes(inventory.encode("ascii"))}


def _package_frontend(closure: dict[str, str]) -> Report:
    """Preserve the literal [lock keys](packages.py#_producer) when looking up committed paths."""
    try:
        inputs = {name: closure[posixpath.normpath(f"tools/{name}")] for name in packages.PRODUCER_INPUTS}
    except KeyError as error:
        raise ValueError(f"missing committed package input: {error.args[0]}") from error
    return {"inputs_sha256": inputs, "frontend_sha256": json_digest(inputs)}


def prepare(root: Path, output: Path, ccomp: Path, *, base: str | None = None, with_replays: bool = False,
            with_clight: bool = False, with_native: bool = False) -> Report:
    """Publish the pilot and all requested replay groups in a single directory rename."""
    if (with_clight or with_native) and not with_replays:
        raise ValueError("--with-clight and --with-native require --with-replays")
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
        replay = cast("Report", verified["packet_replay"])
        prepared: dict[str, str] = {}
        originals: dict[Path, object] = {}
        proofs: dict[str, Future[Report]] = {}
        groups = {}
        pool = ThreadPoolExecutor(max_workers=inner_worker_budget(3))
        try:
            if with_replays:
                # Each Clight replay builds its own compiler and kernel context. Fill freed slots
                # with the longest standalone checks first, then collect in review order.
                histories = pool.submit(_histories, root, compiler, protected, closure_sha)
                comparison = pool.submit(packet_clight_representation.qualify, root, packet_dir, compiler, decision=True)
                instance = pool.submit(packet_clight_representation.qualify, root, packet_dir, compiler, instantiate=True)
                if with_clight:
                    proofs = {
                        kind: pool.submit(_clight_report, root, packet_dir, compiler, kind)
                        for kind in ("caller", "read", "representation", "loop", "clight")
                    }
                history, history_sha, recheck = histories.result()
                decision, header = comparison.result(), instance.result()
                _check_instance(header, decision)
                write_report(stage / "packet-header.json", header)
                prepared["packet-header.json"] = file_sha256(stage / "packet-header.json")
                prepared["protected-history.json"] = history_sha
                originals[history] = history_sha
                raw, _ = packet_bundle.read_report(history, first_slice.RECEIPT_BYTES, history_sha)
                (stage / "protected-history.json").write_bytes(raw)
                # Keep the local verifier result beside the consumer's fixed-schema indexes.
                write_report(stage / "protected-recheck.json", recheck)
                prepared["protected-recheck.json"] = file_sha256(stage / "protected-recheck.json")
            else:
                decision = packet_clight_representation.qualify(root, packet_dir, compiler, decision=True)
            _check_fields(decision, "Clight decision", schema=1, scope="holdfast-packet-clight-decision",
                          producer_revision=revision, source_closure_sha256=closure_sha,
                          receipt_sha256=replay["receipt_sha256"], ccomp_sha256=packet_clight._CCOMP,
                          compiler_replayed=True, proof_replayed=True, production_admission=False,
                          full_machine_refinement_closed=False,
                          missing_deployed_evidence=first_slice._unqualified_deployed_claims())
            native = pool.submit(_native_replays, root, stage, files) if with_native else None
            if with_clight:
                groups["clight"] = _clight_reports(stage, decision, proofs)
            if native is not None:
                groups["native"] = native.result()
        finally:
            # Drain running producers before the staging directory can be removed or published.
            pool.shutdown(cancel_futures=True)
        for group in groups.values():
            prepared.update(group)
        if (file_sha256(compiler) != packet_clight._CCOMP or corpus.git_revision(root) != revision
                or corpus.committed_source_closure(root, revision) != closure):
            raise ValueError("pilot compiler or source changed during replay")
        protected_entry = cast("Report", verified["protected_entry"])
        if with_replays:
            originals[receipt] = replay["receipt_sha256"]
            originals[entry] = protected_entry["report_sha256"]
        if any(file_sha256(path) != digest for path, digest in originals.items()):
            raise ValueError("pilot original run changed before publication")
        # Recheck the staged bytes after the long compiler and proof replays.
        for name, digest in prepared.items():
            if file_sha256(packet_bundle.subject(stage, name)) != digest:
                raise ValueError(f"prepared evidence changed before publication: {name}")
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
                "prepared_header_sha256": prepared["packet-header.json"],
                "prepared_history_sha256": prepared["protected-history.json"],
                "deployed_claims": verified["deployed_claims"], "production_admission": False,
                "artifact_accepted": False, "full_machine_refinement_closed": False,
            }
            write_report(stage / "replays.json", replays)
            if groups:
                index: Report = {
                    "schema": 1, "scope": "holdfast-freehold-replay-bundle",
                    "git_revision": revision, "base_revision": base, "source_closure_sha256": closure_sha,
                    "ccomp_sha256": decision["ccomp_sha256"], "receipt_sha256": review["receipt_sha256"],
                    "manifest_sha256": review["manifest_sha256"],
                    "prepared_replays_sha256": file_sha256(stage / "replays.json"),
                    "package_frontend": _package_frontend(closure),
                    "sections": {key: _section(revision, group) for key, group in groups.items()},
                    "deployed_claims": verified["deployed_claims"], "production_admission": False,
                    "artifact_accepted": False, "full_machine_refinement_closed": False,
                }
                write_report(stage / "bundle.json", index)
                return index
            return replays
    return review
