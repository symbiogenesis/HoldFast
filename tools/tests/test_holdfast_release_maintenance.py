# SPDX-License-Identifier: Apache-2.0
"""Behavioral tests for Q25bc release closure qualification and Q25bd maintenance rehearsal.

Modules under test:
- [Release closure](../toolchain/release_closure.py)
- [Maintenance rehearsal](../toolchain/maintenance_rehearsal.py)
"""

from __future__ import annotations

import copy
import json
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import maintenance_rehearsal, offline_reference, packages, parser, release_closure
from toolchain.ast import HoldFastError
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import canonical_bytes

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _as_dict(value: object, what: str) -> dict[str, object]:
    ensure(isinstance(value, dict), f"expected dict for {what}, got {value!r}")
    return cast("dict[str, object]", value)


def _as_list(value: object, what: str) -> list[object]:
    ensure(isinstance(value, list), f"expected list for {what}, got {value!r}")
    return cast("list[object]", value)


def _claim_boundary_and_triage_host_controls() -> None:
    triage = maintenance_rehearsal._triage_prover_advisories(ROOT)
    ensure(triage["baseline_register_findings"] == [], f"unexpected baseline register findings: {triage}")
    advisories = _as_list(triage["advisories"], "advisories")
    ensure(len(advisories) == 2, f"expected 2 triage advisories, got {advisories}")
    by_id = {str(_as_dict(item, "advisory")["advisory_id"]): _as_dict(item, "advisory") for item in advisories}

    sprop_case = by_id["rocq-rehearsal-sprop-vm-cast"]
    ensure(
        sprop_case["applicability"] == "not-applicable"
        and sprop_case["excluded_by_minimal_cic_profile"] is True
        and sprop_case["blocks_upgrade_gate"] is False,
        f"unexpected SProp/VM triage outcome: {sprop_case}",
    )

    guard_case = by_id["rocq-rehearsal-cic-guard-9.2.0"]
    ensure(
        guard_case["applicability"] == "applicable-blocking"
        and guard_case["blocks_upgrade_gate"] is True
        and guard_case["upgrade_gate_passed"] is False
        and bool(_as_list(guard_case["gate_findings"], "gate_findings")),
        f"unexpected core CIC guard triage outcome: {guard_case}",
    )

    cache_rep = maintenance_rehearsal._rehearse_cache_invalidation(replay_rocq=False)
    ensure(
        cache_rep["cold_compile_count"] == 1
        and cache_rep["warm_hit_compile_count"] == 0
        and cache_rep["source_mutation_compile_count"] == 1
        and cache_rep["fingerprint_mutation_compile_count"] == 1
        and cache_rep["stale_keys_rejected"] is True,
        f"unexpected semantic cache invalidation report: {cache_rep}",
    )

    endpoints = copy.deepcopy(release_closure.GUARANTEE_ENDPOINTS)
    valid_boundary = {
        "exact_image_admitted": release_closure.PENDING_ENDPOINT,
        "pending_external_blockers": dict(release_closure.EXTERNAL_FREEHOLD_BLOCKERS),
        "guarantee_endpoints": endpoints,
    }
    blockers = release_closure._check_claim_boundary(valid_boundary, replay_rocq=True)
    ensure("Q35*" in blockers and "Q39" in blockers and "M7.1" in blockers, f"missing blockers: {blockers}")
    endpoints["first-slice-c11-compcert-lowered"]["admitted_locally"] = False
    with raises(ValueError) as forged:
        release_closure._check_claim_boundary(valid_boundary, replay_rocq=True)
    ensure("endpoints differ from the declared Rocq replay policy" in str(forged.exception), str(forged.exception))


def _starter_imports() -> None:
    """Exercise the installed command imports without the source checkout on the search path."""
    with TemporaryDirectory() as temp:
        for relative in release_closure._starter_paths(ROOT):
            target = Path(temp) / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / relative, target)
        probe = ("import sys; sys.path.insert(0, 'tools'); "
                 "from toolchain.cli import holdfast, holdfast_lsp, holdfast_parser, holdfast_test; "
                 "from toolchain import contract_audit, package_cases, package_selection, "
                 "suite_mutation, suite_properties, testing")
        result = subprocess.run([sys.executable, "-I", "-B", "-c", probe], cwd=temp,
                                check=False, capture_output=True, timeout=30)
        ensure(result.returncode == 0, result.stderr.decode(errors="replace"))


def _release_closure_qualification() -> None:
    with temporary_directory(prefix="holdfast-q25bc-out-") as tmp_dir:
        out_dir = tmp_dir / "bundle"
        with patch.object(release_closure, "build_release_closure", wraps=release_closure.build_release_closure) as build:
            report = release_closure.qualify_release_closure(ROOT, output_dir=out_dir, replay_rocq=True)
        ensure(build.call_count == 2, "publishing the cold bundle rebuilt its proofs")

        ensure(report["item"] == "Q25bc", f"unexpected item: {report}")
        ensure(report["format"] == release_closure.CLOSURE_FORMAT, f"unexpected format: {report}")
        ensure(report["accepted_locally"] is True, f"release closure not locally accepted: {report}")
        ensure(report["cold_reproducible"] is True, f"release closure not cold reproducible: {report}")
        installed = _as_dict(report["installed_lookup"], "installed_lookup")
        ensure(report["installer_sha256"] == file_sha256(out_dir / "artifacts/tools/starter.py")
               and installed["manifest_sha256"] == file_sha256(out_dir / "manifest.json")
               and installed["recovered"] is True and installed["kernel_assumptions"] == []
               and installed["participant_trial"] == "pending"
               and _as_dict(installed["editor"], "editor")["cleared_on_repair"] is True,
               "the published installation lacks an independent replay of the lookup exercise")
        steps = cast("list[dict[str, object]]", installed["steps"])
        checks = [(args[1:-2], step["exit"]) for step in steps
                  if (args := cast("list[str]", step["args"]))[0] == "holdfast"]
        ensure(checks == [
            (["test", "lesson"], 0), (["verify", "lesson"], 0), (["test", "lesson", "--integration"], 0),
            (["verify", "lesson"], 1), (["test", "recovered"], 0),
        ], f"unexpected installed tests, repaired proof, native edit, stale lock or recovery: {checks}")
        ensure(
            report["exact_image_admitted"] == "pending-external-freehold",
            f"exact_image_admitted boundary violated: {report}",
        )

        endpoints = _as_dict(report["guarantee_endpoints"], "guarantee_endpoints")
        exact_ep = _as_dict(endpoints["exact-image-admitted"], "exact-image-admitted")
        ensure(
            exact_ep["endpoint"] == "pending-external-freehold" and exact_ep["admitted_locally"] is False,
            f"invalid exact-image-admitted endpoint: {exact_ep}",
        )
        source_ep = _as_dict(endpoints["source-language-and-proofs"], "source-language-and-proofs")
        c11_ep = _as_dict(endpoints["first-slice-c11-compcert-lowered"], "first-slice-c11-compcert-lowered")
        ensure(source_ep["endpoint"] == "source-verified", f"unexpected source endpoint: {source_ep}")
        ensure(c11_ep["endpoint"] == "c11-compcert-lowered", f"unexpected C11 endpoint: {c11_ep}")

        walkthrough = _as_dict(report["walkthrough"], "walkthrough")
        ensure(walkthrough["all_passed"] is True, f"walkthrough did not pass: {walkthrough}")
        traces = _as_list(walkthrough["traces"], "walkthrough.traces")
        edits = _as_list(walkthrough["edited_refusals"], "walkthrough.edited_refusals")
        ensure(len(traces) == 4 and len(edits) == 3, f"expected 4 traces and 3 edits: {walkthrough}")

        neg_controls = _as_list(report["negative_verifier_controls"], "negative_verifier_controls")
        ensure(
            set(neg_controls) == {"tampered-artifact", "missing-notice", "duplicate-json-key", "overclaimed-exact-image"},
            f"unexpected negative verifier controls: {neg_controls}",
        )
        ensure((out_dir / "manifest.json").is_file(), "output bundle missing manifest.json")

        manifest_path = out_dir / "manifest.json"
        manifest = json.loads(manifest_path.read_bytes())
        reference = out_dir / "artifacts" / offline_reference.PAGE
        ensure("Rocq and rocqchk passed" in reference.read_text(encoding="utf-8"),
               "installed reference lacks kernel replay")
        inventory = json.loads((out_dir / "artifacts" / offline_reference.SIGNATURES).read_bytes())["locks"]
        ensure(set(inventory) == {offline_reference.LOCK, *manifest["categories"]["package_locks"]},
               "missing signatures for published locks")
        for lock_path, api in inventory.items():
            ensure(api["lock_sha256"] == manifest["artifact_sha256"][lock_path],
                   f"signatures for {lock_path} lost their lock")
        search = inventory[offline_reference.LOCK]["modules"]["Sequences.Search"]["declarations"]
        ensure(search["LowerBound"]["contracts"] and "body" not in search["LowerBound"],
               "missing exported LowerBound contracts")
        upgrade = out_dir / "artifacts" / offline_reference.UPGRADE
        example = json.loads((upgrade / "api-diff.json").read_bytes())
        ensure(example["client_replay"]["baseline_client_replayed"] and example["client_replay"]["candidate_client_replayed"]
               and example["client_replay"]["client_module"] == "Roster.Shifts" and example["kernel_replayed"]
               and example["verdict"] == "breaking-contract-change" and not example["contract_diff"]["effects_changes"]
               and "Math.Maps.Fill" in (upgrade / "UPGRADE.md").read_text(encoding="utf-8"),
               "missing frozen proof or misclassified transparent definition change")
        claims = manifest["package_claims"]
        ensure(set(claims) == {"scale@v1", "weights@v1"}, f"missing locked release packages: {claims}")
        scale = claims["scale@v1"]
        unused = next(claim for claim in scale["claims"] if claim["declaration"] == "ScaleReadings")
        ensure(unused["status"] == "established" and unused["endpoint"] == "source-verified"
               and unused["assumptions"] == [] and scale["coverage"]["kernel_checked"] is True,
               f"unused exported lemma lacks source evidence: {unused}")

        scale["claims"].remove(unused)
        scale["claims_sha256"] = sha256_bytes(canonical_bytes(scale["claims"]))
        scale["coverage"]["claim_counts"]["established"] -= 1
        module = scale["coverage"]["modules"]["Scale.Calibration"]
        module["claims_total"] -= 1
        module["by_status"]["established"] -= 1
        del manifest["closure_sha256"]
        manifest["closure_sha256"] = sha256_bytes(canonical_bytes(manifest))
        manifest_path.write_bytes(canonical_bytes(manifest))
        with raises(ValueError) as missing_claim:
            release_closure.verify_release_closure(ROOT, out_dir)
        ensure("missing claim 'Scale.Calibration.ScaleReadings'" in str(missing_claim.exception),
               f"unexpected refusal for rehashed inventory: {missing_claim.exception}")


def _release_closure_verifier_refusals() -> None:
    with temporary_directory(prefix="holdfast-q25bc-neg-") as tmp:
        clean = tmp / "clean"
        artifacts = clean / "artifacts"
        workspace = artifacts / release_closure.PACKAGE_WORKSPACE
        locks = [artifacts / release_closure._package_lock_path(name, "v1") for name in ("scale", "weights")]
        with patch.object(packages, "checked_modules", wraps=packages.checked_modules) as checks:
            release_closure.build_release_closure(ROOT, clean, replay_rocq=False)
        ensure([call.args[2] for call in checks.call_args_list if call.args[1] == workspace] == locks,
               "building release signatures must reuse the effect check for each package")
        (clean / "artifacts/tools/toolchain/packet.c").write_bytes(b"#error unbundled packet implementation\n")
        with patch.object(packages, "checked_modules", wraps=packages.checked_modules) as checks:
            verified = release_closure.verify_release_closure(ROOT, clean, replay_rocq=False)
        ensure([call.args[2] for call in checks.call_args_list if call.args[1] == workspace] == locks,
               "the verifier must independently check each release package once")
        ensure(verified["status"] == "verified", f"clean bundle failed verification: {verified}")
        ensure(verified["package_claims"] == {"scale@v1": None, "weights@v1": None}
               and verified["package_claim_replay"] is False, "skipped replay claimed source evidence")
        endpoints = _as_dict(verified["guarantee_endpoints"], "guarantee_endpoints")
        source_endpoint = _as_dict(endpoints["source-language-and-proofs"], "source-language-and-proofs")
        ensure(source_endpoint["endpoint"] == "diagnostic-only" and source_endpoint["admitted_locally"] is False,
               f"skipped Rocq replay claimed a source proof verdict: {source_endpoint}")
        clean_manifest_path = clean / "manifest.json"
        clean_manifest = clean_manifest_path.read_bytes()
        ensure(verified["walkthrough"] == json.loads(clean_manifest)["walkthrough"],
               "verified packet replay differs from the published walkthrough")

        lock = locks[0]
        signatures = release_closure._release_signatures(ROOT, workspace, lock)
        lock.write_bytes(signatures.raw_lock + b"\n")
        with raises(ValueError) as stale:
            offline_reference.render(ROOT, artifacts, replay_rocq=False,
                                     releases={lock.relative_to(artifacts).as_posix(): signatures})
        ensure("package lock changed" in str(stale.exception), "reference accepted signatures for a changed lock")
        lock.write_bytes(signatures.raw_lock)

        manifest = json.loads(clean_manifest)
        manifest["guarantee_endpoints"] = release_closure.GUARANTEE_ENDPOINTS
        del manifest["closure_sha256"]
        manifest["closure_sha256"] = sha256_bytes(canonical_bytes(manifest))
        clean_manifest_path.write_bytes(canonical_bytes(manifest))
        with raises(ValueError) as altered_endpoints:
            release_closure.verify_release_closure(ROOT, clean, replay_rocq=False)
        ensure("endpoints differ from the declared diagnostic replay policy" in str(altered_endpoints.exception),
               f"unexpected refusal for changed endpoints: {altered_endpoints.exception}")

        manifest = json.loads(clean_manifest)
        manifest["rocq_and_tcb"]["replay_rocq"] = True
        manifest["rocq_and_tcb"]["replayed_units"] = ["ReleaseFirstSlice", "packet_span_layout", "release_effects"]
        del manifest["closure_sha256"]
        manifest["closure_sha256"] = sha256_bytes(canonical_bytes(manifest))
        clean_manifest_path.write_bytes(canonical_bytes(manifest))
        with raises(ValueError) as altered_tcb:
            release_closure.verify_release_closure(ROOT, clean, replay_rocq=False)
        ensure("Rocq and TCB evidence differs from bundled replay" in str(altered_tcb.exception),
               f"unexpected refusal for changed proof report: {altered_tcb.exception}")

        manifest = json.loads(clean_manifest)
        page = clean / "artifacts" / offline_reference.PAGE
        original = page.read_bytes()
        page.write_bytes(original.replace(b"Core.Ranges.OffsetBound", b"Core.Ranges.Missing"))
        manifest["artifact_sha256"][offline_reference.PAGE] = file_sha256(page)
        del manifest["closure_sha256"]
        manifest["closure_sha256"] = sha256_bytes(canonical_bytes(manifest))
        clean_manifest_path.write_bytes(canonical_bytes(manifest))
        with raises(ValueError) as changed:
            release_closure.verify_release_closure(ROOT, clean, replay_rocq=False)
        ensure("library reference differs" in str(changed.exception), str(changed.exception))
        page.write_bytes(original)

        for path in (offline_reference.SIGNATURES, f"{offline_reference.UPGRADE}/UPGRADE.md"):
            artifact = clean / "artifacts" / path
            original = artifact.read_bytes()
            artifact.write_bytes(original + b"\n")
            manifest = json.loads(clean_manifest)
            manifest["artifact_sha256"][path] = file_sha256(artifact)
            del manifest["closure_sha256"]
            manifest["closure_sha256"] = sha256_bytes(canonical_bytes(manifest))
            clean_manifest_path.write_bytes(canonical_bytes(manifest))
            with raises(ValueError) as forged:
                release_closure.verify_release_closure(ROOT, clean, replay_rocq=False)
            ensure("library reference differs" in str(forged.exception) and path in str(forged.exception),
                   str(forged.exception))
            artifact.write_bytes(original)

        manifest = json.loads(clean_manifest)
        omitted_proof = manifest["categories"]["library_proofs"].pop()
        del manifest["artifact_sha256"][omitted_proof]
        del manifest["closure_sha256"]
        manifest["closure_sha256"] = sha256_bytes(canonical_bytes(manifest))
        clean_manifest_path.write_bytes(canonical_bytes(manifest))
        with raises(ValueError) as omitted:
            release_closure.verify_release_closure(ROOT, clean, replay_rocq=False)
        ensure("category coverage" in str(omitted.exception) and "library_proofs" in str(omitted.exception),
               f"unexpected refusal for rehashed inventory: {omitted.exception}")

        manifest = json.loads(clean_manifest)
        manifest["walkthrough"]["traces"][0]["output_sha256"] = sha256_bytes(b"different output")
        del manifest["closure_sha256"]
        manifest["closure_sha256"] = sha256_bytes(canonical_bytes(manifest))
        clean_manifest_path.write_bytes(canonical_bytes(manifest))
        with raises(ValueError) as altered:
            release_closure.verify_release_closure(ROOT, clean, replay_rocq=False)
        ensure("walkthrough evidence differs from bundled replay" in str(altered.exception),
               f"unexpected refusal for changed trace: {altered.exception}")

        clean_manifest_path.write_bytes(clean_manifest)
        with raises(ValueError) as skipped_replay:
            release_closure.verify_release_closure(ROOT, clean)
        ensure("endpoints differ from the declared Rocq replay policy" in str(skipped_replay.exception),
               f"unexpected refusal for skipped replay: {skipped_replay.exception}")

        # Tampered artifact
        tampered = tmp / "tampered"
        tampered.mkdir()
        for item in clean.iterdir():
            if item.name == "manifest.json":
                (tampered / "manifest.json").write_bytes(item.read_bytes())

        shutil.copytree(clean / "artifacts", tampered / "artifacts")
        target = tampered / "artifacts" / "examples/first_slice.hf"
        target.write_bytes(target.read_bytes() + b"\n// mutated\n")
        with raises(ValueError, msg="verifier accepted tampered artifact"):
            release_closure.verify_release_closure(ROOT, tampered)

        # Missing notice file and missing notice entry
        missing_notice = tmp / "missing-notice"
        shutil.copytree(clean, missing_notice)
        (missing_notice / "artifacts" / "COPYRIGHT.md").unlink()
        with raises(ValueError, msg="verifier accepted missing notice file"):
            release_closure.verify_release_closure(ROOT, missing_notice)

        # Duplicate JSON key
        dup_json = tmp / "dup-json"
        shutil.copytree(clean, dup_json)
        manifest_path = dup_json / "manifest.json"
        raw = manifest_path.read_text(encoding="utf-8")
        manifest_path.write_text(
            raw.replace('"format":', f'"format": "{release_closure.CLOSURE_FORMAT}",\n  "format":', 1),
            encoding="utf-8",
            newline="\n",
        )
        with raises(ValueError, msg="verifier accepted duplicate JSON key"):
            release_closure.verify_release_closure(ROOT, dup_json)

        # Over-claimed exact-image-admitted flag
        overclaim = tmp / "overclaim"
        shutil.copytree(clean, overclaim)
        over_path = overclaim / "manifest.json"
        over_obj = json.loads(over_path.read_text(encoding="utf-8"))
        over_obj["exact_image_admitted"] = True
        over_path.write_text(json.dumps(over_obj, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
        with raises(ValueError, msg="verifier accepted over-claimed exact_image_admitted=True"):
            release_closure.verify_release_closure(ROOT, overclaim)


def _release_package_effect_bounds() -> None:
    with temporary_directory(prefix="holdfast-release-package-effects-") as directory:
        producer = directory / "producer"
        bundle = directory / "bundle"
        inputs = {path for paths in release_closure._collect_closure_paths(ROOT).values() for path in paths}
        inputs.update(parser.INPUT_PATHS)
        inputs.update(f"tools/{name}" for name in packages.PRODUCER_INPUTS)
        for rel in inputs:
            dest = producer / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, dest)

        module = "examples/packages/scale/Calibration.hf"
        source = producer / module
        exported = b"\npublic u32 Sample(u32 value) ~> none => value;\n"
        source.write_bytes(source.read_bytes() + exported)
        release_closure.build_release_closure(producer, bundle, replay_rocq=False)
        verified = release_closure.verify_release_closure(producer, bundle, replay_rocq=False)
        ensure(verified["package_claim_replay"] is False, "diagnostic build claimed proof replay")

        unbounded = source.read_bytes().replace(exported, exported.replace(b" ~> none", b""))
        source.write_bytes(unbounded)
        with raises(HoldFastError) as missing:
            release_closure.build_release_closure(producer, directory / "refused", replay_rocq=False)
        message = "requires an explicit effects clause on public callable 'Sample'"
        ensure(message in missing.exception.message, str(missing.exception))

        # Rebind every changed input so verification reaches the export itself.
        artifacts = bundle / "artifacts"
        (artifacts / module).write_bytes(unbounded)
        lock_rel = release_closure._package_lock_path("scale", "v1")
        packages.lock_package(producer, artifacts / release_closure.PACKAGE_WORKSPACE, "scale", "v1", artifacts / lock_rel)
        manifest_path = bundle / "manifest.json"
        manifest = json.loads(manifest_path.read_bytes())
        for rel in (module, lock_rel):
            manifest["artifact_sha256"][rel] = file_sha256(artifacts / rel)
        del manifest["closure_sha256"]
        manifest["closure_sha256"] = sha256_bytes(canonical_bytes(manifest))
        manifest_path.write_bytes(canonical_bytes(manifest))
        with raises(HoldFastError) as rechecked:
            release_closure.verify_release_closure(producer, bundle, replay_rocq=False)
        ensure(message in rechecked.exception.message, str(rechecked.exception))


def _maintenance_cycle_rehearsal() -> None:
    report = maintenance_rehearsal.rehearse_maintenance_cycle(ROOT, replay_rocq=True)
    ensure(report["item"] == "Q25bd" and report["accepted"] is True, f"unexpected rehearsal report: {report}")

    cache_rep = _as_dict(report["semantic_cache_invalidation"], "semantic_cache_invalidation")
    ensure(
        cache_rep["cold_compile_count"] == 1
        and cache_rep["warm_hit_compile_count"] == 0
        and cache_rep["source_mutation_compile_count"] == 1
        and cache_rep["fingerprint_mutation_compile_count"] == 1
        and cache_rep["stale_keys_rejected"] is True,
        f"unexpected Rocq cache invalidation result: {cache_rep}",
    )

    pkg = _as_dict(report["package_evidence_comparison"], "package_evidence_comparison")
    compat = _as_dict(pkg["compatible_upgrade"], "compatible_upgrade")
    ensure(
        compat["verdict"] == "compatible-source-verified"
        and compat["client_replayed"] is True
        and compat["added_assumptions"] == [],
        f"unexpected compatible upgrade result: {compat}",
    )

    brk = _as_dict(pkg["breaking_upgrade"], "breaking_upgrade")
    ensure(
        brk["verdict"] == "breaking-contract-change"
        and brk["failed_search_detected"] is True
        and bool(brk["first_useful_diagnostic"]),
        f"unexpected breaking upgrade result: {brk}",
    )

    trust = _as_dict(pkg["trust_expanding_upgrade"], "trust_expanding_upgrade")
    ensure(
        trust["verdict"] == "trust-policy-violation"
        and trust["unchanged_signature_trust_expanded"] is True
        and bool(trust["first_useful_diagnostic"]),
        f"unexpected trust-expanding upgrade result: {trust}",
    )

    rb = _as_dict(report["rollback_verification"], "rollback_verification")
    ensure(
        rb["exact_digest_restored"] is True
        and rb["rolled_back_snapshot_sha256"] == rb["baseline_snapshot_sha256"]
        and rb["upgraded_snapshot_sha256"] != rb["baseline_snapshot_sha256"]
        and rb["rollback_verdict"] == "compatible-source-verified",
        f"unexpected rollback result: {rb}",
    )

    effort = _as_dict(report["effort"], "effort")
    ensure(
        isinstance(effort["machine_seconds"], float)
        and effort["machine_seconds"] >= 0.0
        and effort["human_hours"] == "n/a"
        and effort["agent_hours"] == "n/a",
        f"unexpected effort accounting: {effort}",
    )


def _publication_rollback() -> None:
    with temporary_directory() as temp:
        bundle, output = temp / "verified", temp / "output"
        for directory, contents in ((bundle, "new"), (output, "old")):
            (directory / "artifacts").mkdir(parents=True)
            (directory / "artifacts/program").write_text(contents, encoding="utf-8")
            (directory / "manifest.json").write_text(contents, encoding="utf-8")
        (bundle / "artifacts/notice").write_text("added", encoding="utf-8")
        (output / "notes").write_text("retain", encoding="utf-8")
        with (patch.object(release_closure, "verify_release_closure", side_effect=ValueError("refused destination")),
              raises(ValueError)):
            release_closure._publish_verified_closure(ROOT, bundle, output, replay_rocq=True)
        ensure((output / "artifacts/program").read_text(encoding="utf-8") == "old"
               and (output / "manifest.json").read_text(encoding="utf-8") == "old"
               and not (output / "artifacts/notice").exists(), "failed replay changed the previous bundle")
        with patch.object(release_closure, "verify_release_closure") as verify:
            release_closure._publish_verified_closure(ROOT, bundle, output, replay_rocq=True)
        verify.assert_called_once_with(ROOT, output.resolve(), replay_rocq=True)
        ensure((output / "manifest.json").read_text(encoding="utf-8") == "new"
               and (output / "notes").read_text(encoding="utf-8") == "retain", "destination retry lost user files")


def cases() -> list[Case]:
    return [
        Case("claim-boundary-and-triage-host-controls", _claim_boundary_and_triage_host_controls),
        Case("release closure destination replay failure and retry", _publication_rollback),
        Case("installed starter imports the package checks without a checkout", _starter_imports),
        Case("release-closure-qualification", _release_closure_qualification, lane="toolchain"),
        Case("release-closure-verifier-refusals", _release_closure_verifier_refusals, lane="toolchain"),
        Case("offline release checks runtime export bounds on build and verification", _release_package_effect_bounds,
             lane="toolchain"),
        Case("maintenance-cycle-rehearsal", _maintenance_cycle_rehearsal, lane="toolchain"),
    ]
