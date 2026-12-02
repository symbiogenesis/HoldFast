# SPDX-License-Identifier: Apache-2.0
"""Behavioral and adversarial refusal tests for Q25ar VerifiedOS readiness handoff."""

from __future__ import annotations

import copy
import hashlib
import json
import subprocess
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import first_slice, packet_protected, verifiedos_handoff
from toolchain.jsonutil import json_digest

INDEPENDENT_CASES = True
ROOT = TOOLS.parent

EXPECTED_HOLDFAST_ITEMS: tuple[str, ...] = (
    "Q25as",
    "Q25at",
    "Q25au",
    "Q25av",
    "Q25aw",
    "Q25ay",
    "Q25az",
    "Q25ba",
    "Q25bb",
    "Q25bc",
    "Q25bd",
    "Q25be",
    "Q25bg",
    "Q25bi",
    "Q25bj",
    "Q25bl",
    "Q25cd",
    "Q25cf",
    "Q25cg",
    "Q25cq",
    "Q25cx",
    "Q25cy",
    "Q25dt",
    "Q25eg",
    "Q25em",
    "Q25ep",
    "Q25fd",
)

EXPECTED_SOURCE_CLOSURE_PATHS: tuple[str, ...] = (
    "examples/first_slice.hf",
    "examples/copy_service.hf",
    "examples/word_count.hf",
    "tools/tests/fixtures/q25bb-copy-client.h",
    "tools/tests/fixtures/q25bb-copy-client.c",
    "tools/opam/menhir.lock",
    "tools/opam/rocq.lock",
    "tools/pyproject.toml",
    "tools/run.py",
    "tools/toolchain/parser/parser.mly",
    "tools/toolchain/rocq_cache.py",
    "tools/uv.lock",
    "docs/assurance/compiler-route-contract.md",
    "tools/rocq/packet_span_layout.v",
    "tools/rocq/copy_service_laws.v",
    "tools/rocq/runtime_primitives.v",
    "tools/rocq/runtime_ownership.v",
    "tools/rocq/two_phase_lowering.v",
    "tools/rocq/release_effects.v",
    "tools/rocq/sync_core.v",
    "tools/rocq/prepare_and_inspect.v",
    "tools/rocq/graded_core_metatheory.v",
    "tools/rocq/graded_core_closure.v",
    "tools/rocq/meta_hygiene.v",
    "tools/rocq/quotient_transfer.v",
    "tools/rocq/proof_transfer_trial.v",
    "tools/rocq/extension_clients.v",
)


def _resign(manifest: dict[str, object]) -> dict[str, object]:
    unsigned = {key: value for key, value in manifest.items() if key != "manifest_sha256"}
    return {**unsigned, "manifest_sha256": json_digest(unsigned)}


def _write_manifest(path: Path, manifest: dict[str, object]) -> None:
    path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def _expect_refusal(action: Callable[[], object], expected_fragment: str) -> None:
    with raises(ValueError) as caught:
        action()
    ensure(
        expected_fragment in str(caught.exception),
        f"expected ValueError containing {expected_fragment!r}, got {caught.exception!r}",
    )


def _manifest_generation_and_roundtrip() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-roundtrip-") as temporary:
        out_path = Path(temporary) / "nested" / "verifiedos-handoff.json"
        manifest = verifiedos_handoff.build_verifiedos_handoff(ROOT, output_path=out_path)
        ensure(out_path.is_file(), "atomic export did not publish handoff manifest")
        disk_manifest = json.loads(out_path.read_text(encoding="utf-8"))
        ensure(disk_manifest == manifest, "written manifest differs from returned manifest")

        ensure(manifest.get("schema") == 1, f"unexpected schema: {manifest.get('schema')!r}")
        ensure(manifest["packet_replay"] is None, "inventory-only handoff carries a packet replay")
        ensure(
            manifest.get("scope") == "holdfast-verifiedos-handoff-v1",
            f"unexpected scope: {manifest.get('scope')!r}",
        )
        git_rev = cast("str", manifest.get("git_revision", ""))
        ensure(40 <= len(git_rev) <= 64, f"unexpected git revision: {git_rev!r}")

        closure = cast("dict[str, str]", manifest["source_closure"])
        for rel in EXPECTED_SOURCE_CLOSURE_PATHS:
            digest = closure.get(rel)
            ensure(
                isinstance(digest, str) and len(digest) == 64,
                f"missing or invalid source closure digest for {rel}: {digest!r}",
            )
            actual = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
            ensure(digest == actual, f"source closure digest mismatch for {rel}")

        producers = cast("dict[str, dict[str, object]]", manifest["local_producers"])
        ensure(
            set(producers) == set(EXPECTED_HOLDFAST_ITEMS),
            f"local_producers missing/extra items: {set(producers) ^ set(EXPECTED_HOLDFAST_ITEMS)}",
        )
        for item in EXPECTED_HOLDFAST_ITEMS:
            entry = producers[item]
            mod_path = cast("str", entry["module_path"])
            present = entry["present"]
            ensure(isinstance(present, bool), f"{item} present must be bool")
            if present:
                mod_sha = cast("str", entry["module_sha256"])
                ensure(
                    isinstance(mod_sha, str) and len(mod_sha) == 64,
                    f"{item} present producer missing sha256",
                )
                ensure(
                    mod_sha == hashlib.sha256((ROOT / mod_path).read_bytes()).hexdigest(),
                    f"{item} module_sha256 mismatch",
                )
            else:
                ensure(entry["module_sha256"] is None, f"absent {item} should have None module_sha256")
            ensure(bool(entry.get("cli_command")), f"{item} missing cli_command")
            ensure(bool(entry.get("local_status")), f"{item} missing local_status")
            ensure(entry.get("live_check") is None, f"{item} live_check should be None by default")

        deployed = cast("dict[str, dict[str, object]]", manifest["deployed_claims"])
        for claim in verifiedos_handoff.Q25BA_DEPLOYED_CLAIMS:
            ensure(deployed["Q25ba"][claim] is False, f"Q25ba.{claim} must be False")
        for claim in verifiedos_handoff.Q25BB_DEPLOYED_CLAIMS:
            ensure(deployed["Q25bb"][claim] is False, f"Q25bb.{claim} must be False")
        ensure(manifest["production_admission"] is False, "production_admission must be False")
        ensure(manifest["artifact_accepted"] is False, "artifact_accepted must be False")
        ensure(
            manifest["full_machine_refinement_closed"] is False,
            "full_machine_refinement_closed must be False",
        )

        blockers = cast("dict[str, str]", manifest["blocking_dependencies"])
        for blocker in verifiedos_handoff.REQUIRED_EXTERNAL_BLOCKERS:
            ensure(
                isinstance(blockers.get(blocker), str) and bool(blockers[blocker].strip()),
                f"missing required external blocker {blocker!r}",
            )

        verified = verifiedos_handoff.verify_verifiedos_handoff(ROOT, out_path)
        ensure(verified["status"] == "matched", f"expected matched status, got {verified!r}")
        ensure(verified["manifest_sha256"] == manifest["manifest_sha256"], "verified digest mismatch")
        ensure(verified["packet_replay"] is None, "inventory-only verification reports a packet replay")
        ensure(verified["production_admission"] is False, "verified production_admission must be False")
        ensure(verified["artifact_accepted"] is False, "verified artifact_accepted must be False")
        ensure(
            verified["full_machine_refinement_closed"] is False,
            "verified full_machine_refinement_closed must be False",
        )


def _check_source_closure_format(object_format: str) -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-pinned-closure-") as temporary:
        root = Path(temporary)
        source = root / "source file.txt"
        later_source = root / "z second.txt"
        output = root / "handoff.json"
        original = b"committed source\n"
        modified = b"modified source\n"
        source.write_bytes(original)
        later_source.write_bytes(original)
        for args in (
            ("init", "--quiet", f"--object-format={object_format}"),
            ("-c", "core.autocrlf=false", "add", "--", source.name, later_source.name),
            ("-c", "user.name=HoldFast Test", "-c", "user.email=test@example.invalid",
             "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "Pin source"),
            ("update-index", "--assume-unchanged", "--", source.name),
        ):
            subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)

        manifest = verifiedos_handoff.build_verifiedos_handoff(root, output_path=output)
        verified = verifiedos_handoff.verify_verifiedos_handoff(root, output)
        ensure(verified["status"] == "matched", "committed source failed verification")

        source.write_bytes(modified)
        later_source.write_bytes(modified)
        refusal = f"differs from Git revision {manifest['git_revision']}: {source.name}"
        _expect_refusal(lambda: verifiedos_handoff.build_verifiedos_handoff(root), refusal)
        later_source.write_bytes(original)
        closure = cast("dict[str, str]", manifest["source_closure"])
        closure[source.name] = hashlib.sha256(modified).hexdigest()
        _write_manifest(output, _resign(manifest))
        _expect_refusal(lambda: verifiedos_handoff.verify_verifiedos_handoff(root, output), refusal)

        source.write_bytes(original)
        with patch.object(
            verifiedos_handoff, "_collect_local_producers",
            side_effect=lambda *_args, **_kwargs: source.write_bytes(modified),
        ):
            _expect_refusal(
                lambda: verifiedos_handoff.build_verifiedos_handoff(root, run_live_checks=True),
                refusal,
            )

        for args in (
            ("update-index", "--no-assume-unchanged", "--", source.name),
            ("-c", "core.autocrlf=false", "add", "--", source.name),
        ):
            subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)
        tree = subprocess.check_output(["git", "write-tree"], cwd=root, text=True).strip()
        alternate = subprocess.check_output(
            ["git", "-c", "user.name=HoldFast Test", "-c", "user.email=test@example.invalid",
             "commit-tree", tree, "-m", "Replace source"], cwd=root, text=True,
        ).strip()
        subprocess.run(
            ["git", "replace", str(manifest["git_revision"]), alternate],
            cwd=root, check=True, capture_output=True,
        )
        _expect_refusal(lambda: verifiedos_handoff.build_verifiedos_handoff(root), refusal)


def _source_closure_requires_committed_bytes() -> None:
    for object_format in ("sha1", "sha256"):
        _check_source_closure_format(object_format)


def _optional_verifiedos_tool_bindings() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-tools-") as temporary:
        tmp = Path(temporary)
        fake_ccomp = tmp / "ccomp"
        fake_sim = tmp / "sail_riscv_sim"
        fake_profile = tmp / "verifiedos.json"
        fake_ccomp.write_bytes(b"fake-ccomp-binary-v1")
        fake_sim.write_bytes(b"fake-sail-sim-v1")
        fake_profile.write_text('{"profile":"verifiedos-rv64d-purecap"}\n', encoding="utf-8")

        manifest_path = tmp / "handoff-tools.json"
        manifest = verifiedos_handoff.build_verifiedos_handoff(
            ROOT,
            output_path=manifest_path,
            ccomp_path=fake_ccomp,
            simulator_path=fake_sim,
            profile_path=fake_profile,
        )
        tools = cast("dict[str, dict[str, str]]", manifest["verifiedos_tools"])
        ensure(
            tools["ccomp"]["sha256"] == hashlib.sha256(b"fake-ccomp-binary-v1").hexdigest(),
            "ccomp sha256 mismatch",
        )
        ensure(
            tools["simulator"]["sha256"] == hashlib.sha256(b"fake-sail-sim-v1").hexdigest(),
            "simulator sha256 mismatch",
        )
        ensure(
            tools["profile"]["sha256"] == hashlib.sha256(fake_profile.read_bytes()).hexdigest(),
            "profile sha256 mismatch",
        )
        verified = verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path)
        ensure(verified["status"] == "matched", f"expected matched with tools, got {verified!r}")

        # Modifying a recorded tool invalidates verification.
        fake_sim.write_bytes(b"fake-sail-sim-v2-tampered")
        _expect_refusal(
            lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
            "simulator",
        )
        fake_sim.write_bytes(b"fake-sail-sim-v1")

        # Deleting a recorded tool invalidates verification.
        fake_ccomp.unlink()
        _expect_refusal(
            lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
            "ccomp",
        )
        fake_ccomp.write_bytes(b"fake-ccomp-binary-v1")

        # Modifying the profile invalidates verification.
        fake_profile.write_text('{"profile":"tampered"}\n', encoding="utf-8")
        _expect_refusal(
            lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
            "profile",
        )


def _packet_receipt_bindings() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-packet-") as temporary:
        root = Path(temporary).resolve()
        receipt = root / "qualification.json"
        receipt.write_bytes(b"packet qualification")
        receipt_digest = hashlib.sha256(receipt.read_bytes()).hexdigest()
        tools = {}
        for name in ("ccomp", "simulator", "profile"):
            path = root / name
            raw = name.encode("ascii")
            path.write_bytes(raw)
            tools[name] = {"path": str(path), "sha256": hashlib.sha256(raw).hexdigest()}
        source = "examples/first_slice.hf"
        source_digest = hashlib.sha256((ROOT / source).read_bytes()).hexdigest()
        component = root / "packet_component.c"
        component_digest = _write_packet_subject(component)
        execution = {"files": tools, "compcert_available": True, "python_version": "3.15"}
        binding = {
            "schema": 1,
            "scope": "holdfast-first-slice-binding-check",
            "status": "matched",
            "receipt": str(receipt),
            "receipt_sha256": receipt_digest,
            "proof_replayed": False,
            "artifact_accepted": False,
            "production_admission": False,
            "missing_deployed_evidence": first_slice._unqualified_deployed_claims(),
            "inputs": {source: source_digest},
            "execution_inputs": execution,
            "protected_component_sha256": component_digest,
        }
        replay = {"receipt": str(receipt), "receipt_sha256": receipt_digest, "proof_replayed": False}
        output = root / "handoff.json"
        with patch.object(first_slice, "verify_bindings", return_value=binding) as verify:
            manifest = verifiedos_handoff.build_verifiedos_handoff(
                ROOT, output_path=output, packet_receipt_path=receipt,
            )
            checked = verifiedos_handoff.verify_verifiedos_handoff(ROOT, output)
            ensure(verify.call_count == 2, "build and verification must each bind the packet receipt")
            verify.assert_called_with(ROOT, receipt)
            for report in (manifest, checked):
                ensure(report["packet_replay"] == replay, "packet replay identity was dropped or changed")
                ensure(report["verifiedos_tools"] == tools, "tool identities differ from the packet replay")
                ensure(report["artifact_accepted"] is False, "development replay granted artifact acceptance")

            for altered in ({"receipt_sha256": "0" * 64}, {"proof_replayed": True}):
                _write_manifest(output, _resign({**manifest, "packet_replay": {**replay, **altered}}))
                _expect_refusal(lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, output), "packet")

            other_simulator = root / "different-simulator"
            other_simulator.write_bytes(b"different")
            _expect_refusal(
                lambda: verifiedos_handoff.build_verifiedos_handoff(
                    ROOT, packet_receipt_path=receipt, simulator_path=other_simulator,
                ),
                "simulator",
            )
            other_tool = {
                "path": str(other_simulator), "sha256": hashlib.sha256(b"different").hexdigest(),
            }
            _write_manifest(output, _resign({**manifest, "verifiedos_tools": {**tools, "simulator": other_tool}}))
            _expect_refusal(lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, output), "tool identity")

            _write_manifest(output, manifest)
            verify.side_effect = ValueError("first-slice receipt source inputs or producer revision changed")
            _expect_refusal(
                lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, output),
                "producer revision changed",
            )

        host_execution = {
            **execution, "files": {name: tool for name, tool in tools.items() if name != "ccomp"},
            "compcert_available": False,
        }
        with patch.object(first_slice, "verify_bindings", return_value={**binding, "execution_inputs": host_execution}):
            _expect_refusal(
                lambda: verifiedos_handoff.build_verifiedos_handoff(ROOT, packet_receipt_path=receipt), "CompCert",
            )
        with patch.object(first_slice, "verify_bindings", return_value={**binding, "inputs": {source: "0" * 64}}):
            _expect_refusal(
                lambda: verifiedos_handoff.build_verifiedos_handoff(ROOT, packet_receipt_path=receipt), source,
            )

        entry_path = root / "report.json"
        entry_report: dict[str, object] = {
            "scope": "compiled-development-protected-packet-entry",
            "producer_revision": verifiedos_handoff._git_revision(ROOT),
            "source_sha256": source_digest,
            "component_sha256": component_digest,
            "producers": {"ccomp": tools["ccomp"], "simulator": tools["simulator"], "configuration": tools["profile"]},
        }
        (root / "compiler").mkdir()
        for field, name in (("preprocessed_sha256", "compiler/packet_component.i"),
                            ("component_assembly_sha256", "compiler/packet_component.s")):
            entry_report[field] = _write_packet_subject(root / name)
        entry_report["cases"] = {
            case: {field: _write_packet_subject(root / f"{case}.{suffix}") for field, suffix in (
                ("assembly_sha256", "s"), ("elf_sha256", "elf"), ("log_sha256", "sail.log"),
            )}
            for case in ("short", "overlap", "truncated")
        }
        _write_manifest(entry_path, entry_report)
        _expect_refusal(
            lambda: verifiedos_handoff.build_verifiedos_handoff(ROOT, protected_entry_path=entry_path),
            "compiler-backed packet receipt",
        )
        with patch.object(first_slice, "verify_bindings", return_value=binding):
            attached = verifiedos_handoff.build_verifiedos_handoff(
                ROOT, output_path=output, packet_receipt_path=receipt, protected_entry_path=entry_path,
            )
            protected_entry = {
                "report": str(entry_path), "report_sha256": hashlib.sha256(entry_path.read_bytes()).hexdigest(),
            }
            ensure(attached["protected_entry"] == protected_entry, "handoff lost protected entry identity")
            verified = verifiedos_handoff.verify_verifiedos_handoff(ROOT, output)
            ensure(verified["protected_entry"] == protected_entry, "verification lost protected entry identity")
            scope = cast("dict[str, object]", verified["protected_entry_scope"])
            ensure(scope["endpoint"] == packet_protected.REPORT_SCOPE, "changed protected-entry endpoint")
            ensure(scope["validation"] == "retained-subject-binding", "binding claimed simulator replay")
            ensure(scope["instruction_limit"] == packet_protected.INSTRUCTION_LIMIT, "missing instruction bound")
            ensure(set(cast("dict[str, str]", scope["premises"])) == {"machine", "caller", "linkage"},
                   "verification omitted protected-entry premises")
            for case, reported in cast("dict[str, dict[str, object]]", scope["cases"]).items():
                reached = packet_protected.REFUSE if case == "truncated" else packet_protected.RAW
                ensure(reported["linked_path"] == [packet_protected.GUARD, reached, packet_protected.RESUME],
                       f"verification changed the declared linked path for {case}")
                ensure(reported["elf_sha256"] == hashlib.sha256((root / f"{case}.elf").read_bytes()).hexdigest(),
                       f"verification lost the ELF identity for {case}")
            _write_manifest(entry_path, {
                **entry_report, "execution_scope": {**scope, "validation": "simulator-observed", "premises": {}},
            })
            _expect_refusal(
                lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, output), "execution scope",
            )
            _write_manifest(entry_path, entry_report)
            _write_manifest(output, _resign({**attached, "packet_replay": None}))
            _expect_refusal(lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, output), "packet receipt")
            _write_manifest(output, attached)
            _write_manifest(entry_path, {**entry_report, "producer_revision": "0" * 40})
            _expect_refusal(lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, output), "revision")
            component.write_bytes(b"changed component")
            _write_manifest(entry_path, {
                **entry_report, "component_sha256": hashlib.sha256(component.read_bytes()).hexdigest(),
            })
            resigned_entry = {**protected_entry, "report_sha256": hashlib.sha256(entry_path.read_bytes()).hexdigest()}
            _write_manifest(output, _resign({**attached, "protected_entry": resigned_entry}))
            _expect_refusal(lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, output), "checked packet lowering")
            _expect_refusal(
                lambda: verifiedos_handoff.build_verifiedos_handoff(
                    ROOT, packet_receipt_path=receipt, protected_entry_path=entry_path,
                ),
                "checked packet lowering",
            )
            _write_packet_subject(component)
            _write_manifest(output, attached)
            _write_manifest(entry_path, entry_report)
            (root / "short.elf").write_bytes(b"changed ELF")
            _expect_refusal(lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, output), "short.elf")


def _write_packet_subject(path: Path) -> str:
    raw = path.name.encode("ascii")
    path.write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


def _adversarial_refusals() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-refusals-") as temporary:
        tmp = Path(temporary)
        manifest_path = tmp / "handoff.json"
        base = verifiedos_handoff.build_verifiedos_handoff(ROOT, output_path=manifest_path)

        # 1. Tampered manifest_sha256.
        tampered_digest = copy.deepcopy(base)
        orig_sha = cast("str", tampered_digest["manifest_sha256"])
        tampered_digest["manifest_sha256"] = ("0" if orig_sha[0] != "0" else "1") + orig_sha[1:]
        _write_manifest(manifest_path, tampered_digest)
        _expect_refusal(
            lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
            "manifest_sha256 mismatch",
        )

        # 2. Duplicate JSON key rejected by unique_object.
        _write_manifest(manifest_path, base)
        raw_text = manifest_path.read_text(encoding="utf-8")
        dup_text = raw_text.replace('"schema": 1,', '"schema": 1,\n  "schema": 1,', 1)
        ensure(dup_text != raw_text, "failed to inject duplicate JSON key")
        manifest_path.write_text(dup_text, encoding="utf-8")
        _expect_refusal(
            lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
            "duplicate JSON key",
        )

        # 3. Stale source digest (resigned manifest with stale digest in source_closure).
        for rel in (
            "examples/first_slice.hf",
            "tools/uv.lock",
            "tools/rocq/copy_service_laws.v",
            "tools/toolchain/parser/parser.mly",
            "tools/toolchain/rocq_cache.py",
        ):
            stale_src = copy.deepcopy(base)
            cast("dict[str, str]", stale_src["source_closure"])[rel] = "a" * 64
            _write_manifest(manifest_path, _resign(stale_src))
            _expect_refusal(
                lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
                f"source_closure digests do not match checkout: {rel}",
            )

        missing_transitive_input = copy.deepcopy(base)
        del cast("dict[str, str]", missing_transitive_input["source_closure"])["tools/toolchain/parser/lexer.mll"]
        _write_manifest(manifest_path, _resign(missing_transitive_input))
        _expect_refusal(
            lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
            "source_closure digests do not match checkout: tools/toolchain/parser/lexer.mll",
        )

        # 4. Stale git revision.
        _write_manifest(manifest_path, base)
        with patch.object(verifiedos_handoff, "_git_revision", return_value="b" * 40):
            _expect_refusal(
                lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
                "git_revision",
            )

        # 5. Stale producer module SHA-256.
        stale_prod = copy.deepcopy(base)
        cast("dict[str, dict[str, object]]", stale_prod["local_producers"])["Q25bb"]["module_sha256"] = "c" * 64
        _write_manifest(manifest_path, _resign(stale_prod))
        _expect_refusal(
            lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
            "Q25bb",
        )

        closed_prod = copy.deepcopy(base)
        cast("dict[str, dict[str, object]]", closed_prod["local_producers"])["Q25bb"]["local_status"] = "closed"
        _write_manifest(manifest_path, _resign(closed_prod))
        _expect_refusal(
            lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
            "Q25bb has invalid local_status",
        )

        fabricated_live = copy.deepcopy(base)
        cast("dict[str, dict[str, object]]", fabricated_live["local_producers"])["Q25bb"]["live_check"] = {
            "ran": True, "accepted": True,
        }
        _write_manifest(manifest_path, _resign(fabricated_live))
        _expect_refusal(
            lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
            "Q25bb has an unexpected live_check",
        )

        # 6. Host-for-deployed claim substitution for both Q25ba and Q25bb (all 6 claims).
        for claim in verifiedos_handoff.Q25BA_DEPLOYED_CLAIMS:
            sub = copy.deepcopy(base)
            cast("dict[str, dict[str, object]]", sub["deployed_claims"])["Q25ba"][claim] = True
            _write_manifest(manifest_path, _resign(sub))
            _expect_refusal(
                lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
                claim,
            )

        for claim in verifiedos_handoff.Q25BB_DEPLOYED_CLAIMS:
            sub = copy.deepcopy(base)
            cast("dict[str, dict[str, object]]", sub["deployed_claims"])["Q25bb"][claim] = True
            _write_manifest(manifest_path, _resign(sub))
            _expect_refusal(
                lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
                claim,
            )

        # Replacing Q25ba descriptions with host output must also fail.
        sub_desc = copy.deepcopy(base)
        cast("dict[str, dict[str, dict[str, str]]]", sub_desc["deployed_claims"])["Q25ba"]["descriptions"][
            "returned_view_authority"
        ] = "host packet example printed Ok"
        _write_manifest(manifest_path, _resign(sub_desc))
        _expect_refusal(
            lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
            "Q25ba.descriptions",
        )

        # 7. Unqualified top-level admission flags set to True.
        for flag in verifiedos_handoff.REQUIRED_ADMISSION_FLAGS:
            bad_flag = copy.deepcopy(base)
            bad_flag[flag] = True
            _write_manifest(manifest_path, _resign(bad_flag))
            _expect_refusal(
                lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
                flag,
            )

        # 8. Stripped blocking_dependencies (removing any required external blocker).
        for blocker in verifiedos_handoff.REQUIRED_EXTERNAL_BLOCKERS:
            stripped = copy.deepcopy(base)
            del cast("dict[str, str]", stripped["blocking_dependencies"])[blocker]
            _write_manifest(manifest_path, _resign(stripped))
            _expect_refusal(
                lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, manifest_path),
                blocker,
            )


def _live_checks_handoff() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-live-") as temporary:
        out_path = Path(temporary) / "verifiedos-handoff-live.json"
        manifest = verifiedos_handoff.build_verifiedos_handoff(
            ROOT,
            output_path=out_path,
            run_live_checks=True,
            replay_rocq=False,
        )
        producers = cast("dict[str, dict[str, object]]", manifest["local_producers"])
        for item in (
            "Q25as",
            "Q25au",
            "Q25av",
            "Q25aw",
            "Q25ay",
            "Q25az",
            "Q25bb",
            "Q25bg",
            "Q25bi",
            "Q25bj",
            "Q25bl",
            "Q25cd",
            "Q25cg",
            "Q25cq",
            "Q25cx",
            "Q25cy",
            "Q25dt",
            "Q25em",
            "Q25ep",
            "Q25fd",
        ):
            live = cast("dict[str, object] | None", producers[item]["live_check"])
            ensure(
                live is not None and live.get("ran") is True and live.get("accepted") is True,
                f"expected live_check accepted=True for {item}, got {live!r}",
            )
        q25ba_live = cast("dict[str, object] | None", producers["Q25ba"]["live_check"])
        ensure(
            q25ba_live is not None and q25ba_live.get("ran") is True and q25ba_live.get("accepted") is False,
            f"Q25ba live_check must remain accepted=False, got {q25ba_live!r}",
        )
        ensure(
            q25ba_live is not None and q25ba_live.get("check") == "foundation-inventory",
            f"Q25ba live check should identify its foundation inventory, got {q25ba_live!r}",
        )
        verified = verifiedos_handoff.verify_verifiedos_handoff(ROOT, out_path)
        ensure(verified["status"] == "matched", f"live-check manifest verification failed: {verified!r}")

        cast("dict[str, object]", q25ba_live)["accepted"] = True
        _write_manifest(out_path, _resign(manifest))
        _expect_refusal(
            lambda: verifiedos_handoff.verify_verifiedos_handoff(ROOT, out_path),
            "Q25ba live_check asserts pending packet acceptance",
        )


def cases() -> list[Case]:
    return [
        Case(
            "Q25ar VerifiedOS handoff manifest generation and clean round-trip",
            _manifest_generation_and_roundtrip,
        ),
        Case(
            "Q25ar VerifiedOS handoff requires the committed bytes of its source revision",
            _source_closure_requires_committed_bytes,
        ),
        Case(
            "Q25ar VerifiedOS optional tool identity bindings and tampering refusals",
            _optional_verifiedos_tool_bindings,
        ),
        Case(
            "Q25ar VerifiedOS handoff binds and rechecks a compiler-backed packet receipt",
            _packet_receipt_bindings,
        ),
        Case(
            "Q25ar VerifiedOS handoff adversarial claim, blocker, and digest refusals",
            _adversarial_refusals,
        ),
        Case(
            "Q25ar VerifiedOS handoff live producer checks without Rocq replay",
            _live_checks_handoff,
            lane="toolchain",
        ),
    ]
