# SPDX-License-Identifier: Apache-2.0
"""Behavioral and adversarial refusal tests for Q25ar FreeHold readiness handoff."""

from __future__ import annotations

import copy
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from collections.abc import Callable, Generator
from contextlib import ExitStack, contextmanager, nullcontext
from functools import partial
from pathlib import Path
from types import SimpleNamespace
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_packet_protected import _trace
from toolchain import (
    commit_trace,
    copy_live_id_binding,
    copy_service_trial,
    core_soundness,
    corpus,
    dialect,
    elaborate,
    first_slice,
    frontend_correspondence,
    graded_core_closure,
    hashing,
    packet_entry_audit,
    packet_protected,
    packet_source_core,
    parser,
    rocq_cache,
)
from toolchain import compiler_diff as cd
from toolchain import freehold_handoff as handoff
from toolchain.hashing import file_sha256
from toolchain.jsonutil import json_digest

INDEPENDENT_CASES = True
ROOT = TOOLS.parent

EXPECTED_HOLDFAST_ITEMS: tuple[str, ...] = (
    "Q25ap",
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
    "Q25bf",
    "Q25bg",
    "Q25bh",
    "Q25bi",
    "Q25bj",
    "Q25bl",
    "Q25bp",
    "Q25bs",
    "Q25bx",
    "Q25cd",
    "Q25cf",
    "Q25cg",
    "Q25cq",
    "Q25cx",
    "Q25cy",
    "Q25dd",
    "Q25dt",
    "Q25eg",
    "Q25ek",
    "Q25em",
    "Q25ep",
    "Q25eq",
    "Q25fd",
    "Q25fe",
    "Q25fg",
    "Q25fp",
)

EXPECTED_SOURCE_CLOSURE_PATHS: tuple[str, ...] = (
    "tools/cheriasm-pin.json",
    "tools/generated/dialect-table.json",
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
    "tools/rocq/packet_entry_exclusion.v",
    "tools/rocq/packet_authored_core.v",
    "tools/rocq/packet_package_syntax.v",
    "tools/rocq/packet_outcome_syntax.v",
    "tools/rocq/packet_caller.v",
    "tools/rocq/packet_contract.v",
    "tools/rocq/packet_auxiliary.v",
    "tools/rocq/packet_laws.v",
    "tools/rocq/packet_resources.v",
    "tools/rocq/packet_entry_bridge.v",
    "tools/rocq/packet_guarded_resources.v",
    "tools/rocq/packet_result_storage.v",
    "tools/rocq/copy_service_laws.v",
    "tools/rocq/runtime_primitives.v",
    "tools/toolchain/utf8_scan.py",
    "tools/toolchain/utf8_scan.c",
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
    "tools/rocq/secret_tag_verify.v",
    "tools/rocq/arena_systems_trial.v",
    "tools/rocq/loan_trace_interface.v",
    "tools/rocq/opaque_loan_trial.v",
    "tools/rocq/native_stage0_ir.v",
    "tools/rocq/smt_reflect.v",
)


def _assembly_inputs(root: Path) -> dict[str, str]:
    return {name: file_sha256(root / name) for name in dialect.assembly_inputs(root)}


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


@contextmanager
def _unchanged_sources(root: Path) -> Generator[None]:
    """Check the real checkout before and after varying only reports or external artifacts."""
    root = root.resolve(strict=True)
    revision = corpus.git_revision(root)
    closure = corpus.committed_source_closure(root, revision)

    def fixture_revision(checkout: Path) -> str:
        ensure(checkout == root, "handoff requested a different checkout")
        return revision

    def fixture_closure(checkout: Path, requested: str) -> dict[str, str]:
        ensure(requested == fixture_revision(checkout), "handoff requested a different revision")
        return closure.copy()

    try:
        with (patch.object(handoff, "_git_revision", fixture_revision),
              patch.object(handoff, "_compute_source_closure", fixture_closure)):
            yield
    finally:
        ensure(corpus.git_revision(root) == revision, "checkout revision changed during handoff refusals")
        ensure(corpus.committed_source_closure(root, revision) == closure,
               "committed sources changed during handoff refusals")


def _manifest_generation_and_roundtrip() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-roundtrip-") as temporary:
        out_path = Path(temporary) / "nested" / "freehold-handoff.json"
        manifest = handoff.build_handoff(ROOT, output_path=out_path)
        ensure(out_path.is_file(), "atomic export did not publish handoff manifest")
        disk_manifest = json.loads(out_path.read_text(encoding="utf-8"))
        ensure(disk_manifest == manifest, "written manifest differs from returned manifest")

        ensure(manifest.get("schema") == 1, f"unexpected schema: {manifest.get('schema')!r}")
        ensure(manifest["packet_replay"] is None, "inventory-only handoff carries a packet replay")
        ensure(
            manifest.get("scope") == "holdfast-freehold-handoff-v1",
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
        ensure(producers["Q25fd"]["module_path"] == "tools/toolchain/graded_core_closure.py",
               "graded core handoff must bind the check-graded-core producer")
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
        for claim in handoff.Q25BA_DEPLOYED_CLAIMS:
            ensure(deployed["Q25ba"][claim] is False, f"Q25ba.{claim} must be False")
        for claim in handoff.Q25BB_DEPLOYED_CLAIMS:
            ensure(deployed["Q25bb"][claim] is False, f"Q25bb.{claim} must be False")
        ensure(manifest["production_admission"] is False, "production_admission must be False")
        ensure(manifest["artifact_accepted"] is False, "artifact_accepted must be False")
        ensure(
            manifest["full_machine_refinement_closed"] is False,
            "full_machine_refinement_closed must be False",
        )

        blockers = cast("dict[str, str]", manifest["blocking_dependencies"])
        for blocker in handoff.REQUIRED_EXTERNAL_BLOCKERS:
            ensure(
                isinstance(blockers.get(blocker), str) and bool(blockers[blocker].strip()),
                f"missing required external blocker {blocker!r}",
            )

        packet_blockers = cast("dict[str, str]", first_slice.build_foundation_inventory()["blocking_dependencies"])
        ensure("Q43" in handoff.REQUIRED_EXTERNAL_BLOCKERS, "handoff does not require Q43")
        for item in ("Q39", "Q43"):
            ensure(blockers[item] == packet_blockers[item], f"handoff lost the packet's {item} prerequisite")
        ensure(blockers["M7.1"].startswith(packet_blockers["M7.1"])
               and "standalone copy-service product" in blockers["M7.1"]
               and "installed per-class storage peaks" in blockers["M7.1"],
               "handoff lost an installed packet or copy-service prerequisite")

        verified = handoff.verify_handoff(ROOT, out_path)
        ensure(verified["status"] == "matched", f"expected matched status, got {verified!r}")
        ensure(verified["manifest_sha256"] == manifest["manifest_sha256"], "verified digest mismatch")
        ensure(verified["packet_replay"] is None, "inventory-only verification reports a packet replay")
        ensure(verified["production_admission"] is False, "verified production_admission must be False")
        ensure(verified["artifact_accepted"] is False, "verified artifact_accepted must be False")
        ensure(
            verified["full_machine_refinement_closed"] is False,
            "verified full_machine_refinement_closed must be False",
        )


def _pin_sources(root: Path, object_format: str, *paths: str) -> None:
    for args in (
        ("init", "--quiet", f"--object-format={object_format}"),
        ("-c", "core.autocrlf=false", "add", "--", *paths),
        ("-c", "user.name=HoldFast Test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "Pin source"),
    ):
        subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)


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
        _pin_sources(root, object_format, source.name, later_source.name)
        subprocess.run(["git", "update-index", "--assume-unchanged", "--", source.name], cwd=root, check=True)

        manifest = handoff.build_handoff(root, output_path=output)
        verified = handoff.verify_handoff(root, output)
        ensure(verified["status"] == "matched", "committed source failed verification")

        source.write_bytes(modified)
        later_source.write_bytes(modified)
        refusal = f"differs from Git revision {manifest['git_revision']}: {source.name}"
        _expect_refusal(lambda: handoff.build_handoff(root), refusal)
        later_source.write_bytes(original)
        closure = cast("dict[str, str]", manifest["source_closure"])
        closure[source.name] = hashlib.sha256(modified).hexdigest()
        _write_manifest(output, _resign(manifest))
        _expect_refusal(lambda: handoff.verify_handoff(root, output), refusal)

        source.write_bytes(original)
        with patch.object(
            handoff, "_collect_local_producers",
            side_effect=lambda *_args, **_kwargs: source.write_bytes(modified),
        ):
            _expect_refusal(
                lambda: handoff.build_handoff(root, run_live_checks=True),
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
        _expect_refusal(lambda: handoff.build_handoff(root), refusal)

        # Warm racily-clean cache hit must still detect edits and file symlinks.
        subprocess.run(["git", "replace", "-d", str(manifest["git_revision"])], cwd=root, check=True, capture_output=True)
        source.write_bytes(original)
        future_ns = max(source.stat().st_mtime_ns, source.stat().st_ctime_ns) + hashing.RACILY_CLEAN_NS + 5_000_000_000
        rev = str(manifest["git_revision"])
        with patch.object(hashing.time, "time_ns", return_value=future_ns):
            ensure(
                corpus.committed_source_closure(root.resolve(), rev)[source.name]
                == hashlib.sha256(original).hexdigest(),
                "warm source closure cache returned wrong digest",
            )
            source.write_bytes(modified)
            _expect_refusal(lambda: corpus.committed_source_closure(root.resolve(), rev), refusal)
            source.write_bytes(original)
            if os.name == "posix":
                outside = root / "outside.txt"
                outside.write_bytes(original)
                source.unlink()
                source.symlink_to(outside)
                _expect_refusal(
                    lambda: corpus.committed_source_closure(root.resolve(), rev),
                    f"missing or redirected source closure file: {source.name}",
                )


def _source_closure_requires_committed_bytes() -> None:
    for object_format in ("sha1", "sha256"):
        _check_source_closure_format(object_format)


def _producer_census_requires_committed_modules() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-producer-closure-") as temporary:
        root = Path(temporary).resolve()
        output = root / "handoff.json"
        frontend = "tools/toolchain/frontend_correspondence.py"
        unpinned_primary = "tools/toolchain/core_soundness.py"
        unpinned_sibling = "tools/toolchain/packet_source_core.py"
        module = root / frontend
        module.parent.mkdir(parents=True)
        module.write_bytes(b"# committed producer fixture\n")
        _pin_sources(root, "sha1", frontend)

        manifest = handoff.build_handoff(root, output_path=output)
        closure = cast("dict[str, str]", manifest["source_closure"])
        producers = cast("dict[str, dict[str, object]]", manifest["local_producers"])
        ensure(producers["Q25at"]["module_sha256"] == closure[frontend], "committed producer lost its identity")
        ensure(producers["Q25as"]["present"] is False, "absent producer unexpectedly present")
        ensure(handoff.verify_handoff(root, output)["status"] == "matched",
               "committed producer census failed to verify")

        for relative in (unpinned_primary, unpinned_sibling):
            path = root / relative
            path.write_bytes(b"# uncommitted producer fixture\n")
            if relative == unpinned_sibling:
                subprocess.run(["git", "add", "--", relative], cwd=root, check=True, capture_output=True)
            refusal = f"producer is outside the committed source closure: {relative}"
            with patch.object(handoff, "_run_producer_live_check",
                              side_effect=AssertionError("uncommitted producer should not be run")):
                _expect_refusal(partial(handoff.build_handoff, root, run_live_checks=True),
                                refusal)
                _expect_refusal(partial(handoff.build_handoff, root), refusal)

            substituted = copy.deepcopy(manifest)
            entries = cast("dict[str, dict[str, object]]", substituted["local_producers"])
            if relative == unpinned_primary:
                entries["Q25as"].update({
                    "present": True, "module_sha256": file_sha256(path),
                    "local_status": "local-qualified-pending-external",
                })
            else:
                entries["Q25at"]["optional_sibling_modules"] = {relative: file_sha256(path)}
            _write_manifest(output, _resign(substituted))
            _expect_refusal(partial(handoff.verify_handoff, root, output), refusal)
            path.unlink()

        def arrived_during_live_check(*_args: object, **_kwargs: object) -> dict[str, object]:
            (root / unpinned_sibling).write_bytes(b"# producer appeared during replay\n")
            return {"ran": True, "accepted": False}

        with patch.object(handoff, "_run_producer_live_check", side_effect=arrived_during_live_check):
            _expect_refusal(partial(handoff.build_handoff, root, run_live_checks=True),
                            f"producer is outside the committed source closure: {unpinned_sibling}")


def _optional_target_tool_bindings() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-tools-") as temporary:
        tmp = Path(temporary)
        fake_ccomp = tmp / "ccomp"
        fake_sim = tmp / "sail_riscv_sim"
        fake_profile = tmp / "profile.json"
        fake_ccomp.write_bytes(b"fake-ccomp-binary-v1")
        fake_sim.write_bytes(b"fake-sail-sim-v1")
        fake_profile.write_text('{"profile":"freehold-rv64d-purecap"}\n', encoding="utf-8")

        manifest_path = tmp / "handoff-tools.json"
        manifest = handoff.build_handoff(
            ROOT,
            output_path=manifest_path,
            ccomp_path=fake_ccomp,
            simulator_path=fake_sim,
            profile_path=fake_profile,
        )
        tools = cast("dict[str, dict[str, str]]", manifest["freehold_tools"])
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
        verified = handoff.verify_handoff(ROOT, manifest_path)
        ensure(verified["status"] == "matched", f"expected matched with tools, got {verified!r}")

        # Modifying a recorded tool invalidates verification.
        fake_sim.write_bytes(b"fake-sail-sim-v2-tampered")
        _expect_refusal(
            lambda: handoff.verify_handoff(ROOT, manifest_path),
            "simulator",
        )
        fake_sim.write_bytes(b"fake-sail-sim-v1")

        # Deleting a recorded tool invalidates verification.
        fake_ccomp.unlink()
        _expect_refusal(
            lambda: handoff.verify_handoff(ROOT, manifest_path),
            "ccomp",
        )
        fake_ccomp.write_bytes(b"fake-ccomp-binary-v1")

        # Modifying the profile invalidates verification.
        fake_profile.write_text('{"profile":"tampered"}\n', encoding="utf-8")
        _expect_refusal(
            lambda: handoff.verify_handoff(ROOT, manifest_path),
            "profile",
        )


@patch("toolchain.env.typed_ccomp_flag", new=lambda: "-ftest-typed")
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
        proof_audit = {
            "assumption_exports_count": 84,
            "statements_sha256": "a" * 64,
            "solver_trusted_count": 0,
            first_slice.PACKET_SOURCE_PROOF.unit: {
                "theorems": list(first_slice.PACKET_SOURCE_PROOF.theorems), "statements_sha256": "b" * 64,
            },
        }
        binding = {
            "schema": 1,
            "scope": "holdfast-first-slice-binding-check",
            "status": "matched",
            "receipt": str(receipt),
            "receipt_sha256": receipt_digest,
            "proof_replayed": False,
            "source_proof_audit": proof_audit,
            "artifact_accepted": False,
            "production_admission": False,
            "missing_deployed_evidence": first_slice._unqualified_deployed_claims(),
            "inputs": {source: source_digest, **_assembly_inputs(ROOT)},
            "execution_inputs": execution,
            "protected_component_sha256": component_digest,
        }
        replay = {"receipt": str(receipt), "receipt_sha256": receipt_digest, "source_proof_audit": proof_audit,
                  "proof_replayed": False}
        output = root / "handoff.json"
        with patch.object(first_slice, "verify_bindings", return_value=binding) as verify, ExitStack() as refusals:
            manifest = handoff.build_handoff(
                ROOT, output_path=output, packet_receipt_path=receipt,
            )
            checked = handoff.verify_handoff(ROOT, output)
            ensure(verify.call_count == 2, "build and verification must each bind the packet receipt")
            verify.assert_called_with(ROOT, receipt)
            for report in (manifest, checked):
                ensure(report["packet_replay"] == replay, "packet replay identity was dropped or changed")
                ensure(report["freehold_tools"] == tools, "tool identities differ from the packet replay")
                ensure(report["artifact_accepted"] is False, "development replay granted artifact acceptance")

            refusals.enter_context(_unchanged_sources(ROOT))
            for altered in ({"receipt_sha256": "0" * 64}, {"proof_replayed": True}):
                _write_manifest(output, _resign({**manifest, "packet_replay": {**replay, **altered}}))
                _expect_refusal(lambda: handoff.verify_handoff(ROOT, output), "packet")

            for changed_audit in ({}, {**proof_audit, "solver_trusted_count": False},
                                  {**proof_audit, "statements_sha256": "0" * 64}):
                altered_replay = {**replay, "source_proof_audit": changed_audit}
                _write_manifest(output, _resign({**manifest, "packet_replay": altered_replay}))
                _expect_refusal(lambda: handoff.verify_handoff(ROOT, output), "source proof audit")

            other_simulator = root / "different-simulator"
            other_simulator.write_bytes(b"different")
            _expect_refusal(
                lambda: handoff.build_handoff(
                    ROOT, packet_receipt_path=receipt, simulator_path=other_simulator,
                ),
                "simulator",
            )
            other_tool = {
                "path": str(other_simulator), "sha256": hashlib.sha256(b"different").hexdigest(),
            }
            _write_manifest(output, _resign({**manifest, "freehold_tools": {**tools, "simulator": other_tool}}))
            _expect_refusal(lambda: handoff.verify_handoff(ROOT, output), "tool identity")

            _write_manifest(output, manifest)
            verify.side_effect = ValueError("first-slice receipt source inputs or producer revision changed")
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, output),
                "producer revision changed",
            )

        host_execution = {
            **execution, "files": {name: tool for name, tool in tools.items() if name != "ccomp"},
            "compcert_available": False,
        }
        with patch.object(first_slice, "verify_bindings", return_value={**binding, "execution_inputs": host_execution}):
            _expect_refusal(
                lambda: handoff.build_handoff(ROOT, packet_receipt_path=receipt), "CompCert",
            )
        changed = {source: "0" * 64, **_assembly_inputs(ROOT)}
        with patch.object(first_slice, "verify_bindings", return_value={**binding, "inputs": changed}):
            _expect_refusal(
                lambda: handoff.build_handoff(ROOT, packet_receipt_path=receipt), source,
            )

        entry_path = root / "report.json"
        entry_report: dict[str, object] = {
            "scope": packet_protected.REPORT_SCOPE,
            "producer_revision": handoff._git_revision(ROOT),
            "source_sha256": source_digest,
            "component_sha256": component_digest,
            "directory": str(root),
            "producers": {"ccomp": tools["ccomp"], "simulator": tools["simulator"], "configuration": tools["profile"]},
        }
        compiler = root / "compiler"
        compiler.mkdir()
        entry_report["compiler_processes"] = _write_compiler_processes(root, tools["ccomp"]["path"])
        entry_report["preprocessed_sha256"] = _write_packet_subject(compiler / "packet_component.i")
        component_stream = f"{packet_protected.RAW}:\naddi zero, zero, 0\nret\n"
        component_assembly = compiler / "packet_component.s"
        component_assembly.write_bytes(component_stream.encode("utf-8"))
        entry_report["component_assembly_sha256"] = file_sha256(component_assembly)
        cases = {
            case: _write_protected_case(root, case, component_stream, tools)
            for case in packet_protected.CASES
        }
        entry_report["cases"] = cases
        entry_report["execution_scope"] = packet_protected._execution_scope(
            {case: cast("str", details["elf_sha256"]) for case, details in cases.items()},
            validation="simulator-observed",
        )
        _write_manifest(entry_path, entry_report)
        _expect_refusal(
            lambda: handoff.build_handoff(ROOT, protected_entry_path=entry_path),
            "compiler-backed packet receipt",
        )
        with patch.object(first_slice, "verify_bindings", return_value=binding), ExitStack() as refusals:
            attached = handoff.build_handoff(
                ROOT, output_path=output, packet_receipt_path=receipt, protected_entry_path=entry_path,
            )
            protected_entry = {
                "report": str(entry_path), "report_sha256": hashlib.sha256(entry_path.read_bytes()).hexdigest(),
            }
            ensure(attached["protected_entry"] == protected_entry, "handoff lost protected entry identity")
            verified = handoff.verify_handoff(ROOT, output)
            ensure(verified["protected_entry"] == protected_entry, "verification lost protected entry identity")
            scope = cast("dict[str, object]", verified["protected_entry_scope"])
            ensure(scope["endpoint"] == packet_protected.REPORT_SCOPE, "changed protected-entry endpoint")
            ensure(scope["validation"] == "retained-trace-replay", "verification did not replay retained traces")
            ensure(verified["artifact_accepted"] is False, "development trace granted artifact acceptance")
            ensure(scope["instruction_limit"] == packet_protected.INSTRUCTION_LIMIT, "missing instruction bound")
            ensure(set(cast("dict[str, str]", scope["premises"])) == {"machine", "caller", "linkage"},
                   "verification omitted protected-entry premises")
            for case, reported in cast("dict[str, dict[str, object]]", scope["cases"]).items():
                reached = packet_protected.REFUSE if case == "truncated" else packet_protected.RAW
                ensure(reported["linked_path"] == [packet_protected.GUARD, reached, packet_protected.RESUME],
                       f"verification changed the declared linked path for {case}")
                ensure(reported["elf_sha256"] == hashlib.sha256((root / f"{case}.elf").read_bytes()).hexdigest(),
                       f"verification lost the ELF identity for {case}")
            refusals.enter_context(_unchanged_sources(ROOT))
            _write_manifest(entry_path, {
                **entry_report, "execution_scope": {**scope, "validation": "simulator-observed", "premises": {}},
            })
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, output), "execution scope",
            )
            _write_manifest(entry_path, entry_report)
            _write_manifest(output, _resign({**attached, "packet_replay": None}))
            _expect_refusal(lambda: handoff.verify_handoff(ROOT, output), "packet receipt")
            _write_manifest(output, attached)
            _write_manifest(entry_path, {**entry_report, "producer_revision": "0" * 40})
            _expect_refusal(lambda: handoff.verify_handoff(ROOT, output), "revision")
            component.write_bytes(b"changed component")
            _write_manifest(entry_path, {
                **entry_report, "component_sha256": hashlib.sha256(component.read_bytes()).hexdigest(),
            })
            resigned_entry = {**protected_entry, "report_sha256": hashlib.sha256(entry_path.read_bytes()).hexdigest()}
            _write_manifest(output, _resign({**attached, "protected_entry": resigned_entry}))
            _expect_refusal(lambda: handoff.verify_handoff(ROOT, output), "checked packet lowering")
            _expect_refusal(
                lambda: handoff.build_handoff(
                    ROOT, packet_receipt_path=receipt, protected_entry_path=entry_path,
                ),
                "checked packet lowering",
            )
            _write_packet_subject(component)
            _write_manifest(output, attached)
            _write_manifest(entry_path, entry_report)
            short_elf = root / "short.elf"
            original_elf = short_elf.read_bytes()
            short_elf.write_bytes(b"changed ELF")
            _expect_refusal(lambda: handoff.verify_handoff(ROOT, output), "short.elf")
            short_elf.write_bytes(original_elf)

            _protected_replay_refusals(root, entry_path, entry_report, attached, output)


def _write_packet_subject(path: Path) -> str:
    raw = path.name.encode("ascii")
    path.write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


def _write_compiler_processes(root: Path, ccomp: str) -> list[dict[str, object]]:
    compiler = root / "compiler"
    processes: list[dict[str, object]] = []
    for stage, cwd, args in (
        ("preprocess", root, ["-E", "packet_component.c", "-o", str(compiler / "packet_component.i")]),
        ("compile", compiler, ["-S", "packet_component.i", "-o", "packet_component.s"]),
    ):
        command = [ccomp, "-ftest-typed", "-dclight", *args]
        cd._observe_process(command, subprocess.CompletedProcess(command, 0, stage, "\n"),
                            compiler / f"packet_component.{stage}.log", processes, cwd)
    return processes


def _write_protected_case(
    root: Path, case: str, component_stream: str, tools: dict[str, dict[str, str]],
) -> dict[str, object]:
    assembly = root / f"{case}.s"
    elf = root / f"{case}.elf"
    stream = packet_protected.assembly(case) + component_stream
    assembly.write_bytes(stream.encode("utf-8"))
    labels: dict[str, tuple[str, int]] = {}
    refusals, _ = cd.assemble(stream, case, elf, labels=labels)
    ensure(not refusals, f"protected-entry fixture assembly failed: {refusals}")
    text = first_slice._linked_text(elf.read_bytes())
    records = _trace(case, labels, text=text)
    htif_store = labels["__holdfast_halt"][1] - 4
    htif_at = htif_store - cd.asm.TEXT_BASE
    store_word = int.from_bytes(text[htif_at:htif_at + 4], "little")
    records.extend((f"I {htif_store:016X} {store_word:08X}", f"W {labels['tohost'][1]:016X} 8 0 0000000000000001"))
    rows = []
    order = 0
    for record in records:
        if record.startswith("I "):
            rows.append(f"I {order} {record[2:]}")
            order += 1
        else:
            rows.append(record)
    log = root / f"{case}.sail.log"
    command = [tools["simulator"]["path"], "--config", tools["profile"]["path"], "--trace-commit",
               "--inst-limit", str(packet_protected.INSTRUCTION_LIMIT), "--terminal-log", str(root / f"{case}.term"),
               str(elf)]
    processes: list[dict[str, object]] = []
    cd._observe_process(command, subprocess.CompletedProcess(command, 0, "\n".join([*rows, "SUCCESS", ""]), ""),
                        log, processes)
    return {
        **packet_protected.observe(case, records, labels),
        "symbols": {label: labels[label][1] for label in (
            packet_protected.GUARD, packet_protected.REFUSE, packet_protected.PACKET_BOUND_CHECK,
            packet_protected.RAW, packet_protected.RESUME, "tohost",
        )},
        "assembly_sha256": file_sha256(assembly),
        "elf_sha256": file_sha256(elf),
        "log_sha256": file_sha256(log),
        "normalized_trace_digest": commit_trace.digest(records),
        "process": processes[0],
    }


def _protected_replay_refusals(
    root: Path, report_path: Path, report: dict[str, object], manifest: dict[str, object], manifest_path: Path,
) -> None:
    cases = cast("dict[str, dict[str, object]]", report["cases"])
    short = cases["short"]

    def verify_changed(changed: dict[str, object], expected: str) -> None:
        _write_manifest(report_path, changed)
        attachment = {"report": str(report_path), "report_sha256": file_sha256(report_path)}
        _write_manifest(manifest_path, _resign({**manifest, "protected_entry": attachment}))
        _expect_refusal(lambda: handoff.verify_handoff(ROOT, manifest_path), expected)

    verify_changed({**report, "cases": {**cases, "short": {**short, "outcome": "descriptor-refused"}}},
                   "observation differs")

    preprocess, compile_stage = cast("list[dict[str, object]]", report["compiler_processes"])
    verify_changed({key: value for key, value in report.items() if key != "compiler_processes"},
                   "compiler process coverage")
    for bad in ([preprocess], [compile_stage, preprocess], [preprocess, preprocess],
                [preprocess, {**compile_stage, "command": preprocess["command"]}],
                [{**preprocess, "cwd": compile_stage["cwd"]}, compile_stage],
                [preprocess, {**compile_stage, "returncode": False}],
                [{**preprocess, "log": compile_stage["log"]}, compile_stage]):
        verify_changed({**report, "compiler_processes": bad}, "compiler process")
    verify_changed({**report, "compiler_processes": [preprocess, {**compile_stage, "stdout_sha256": "0" * 64}]},
                   "process stream hashes")

    log = root / "short.sail.log"
    original_log = log.read_bytes()
    lines = original_log.decode("utf-8").splitlines()
    guard_pc = cast("int", short["guard_pc"])
    guard_at = next(index for index, line in enumerate(lines) if f" {guard_pc:016X} " in line)
    process = cast("dict[str, object]", short["process"])
    write_permission = f"W {cast('int', short['result_address']) + 48:X} 1 0 00"
    ensure(lines.count(write_permission) == 1, "expected one initialization of the view write permission")
    for changed_rows, expected in (
        ([*lines[:guard_at + 1], "R 80001000 1 0 00", *lines[guard_at + 1:]], "guard touched memory"),
        ([line if line != write_permission else line[:-1] + "1" for line in lines], "invalidated destination view"),
        ([*lines[:-2], lines[-1]], "HTIF"),
    ):
        changed_log = "\n".join([*changed_rows, ""]).encode("utf-8")
        log.write_bytes(changed_log)
        digest = file_sha256(log)
        changed_short = {
            **short, "log_sha256": digest,
            "process": {**process, "log_sha256": digest, "stdout_bytes": len(changed_log), "stdout_sha256": digest},
            "normalized_trace_digest": commit_trace.digest(commit_trace.normalize_records(changed_rows)),
        }
        verify_changed({**report, "cases": {**cases, "short": changed_short}}, expected)
    log.write_bytes(original_log)

    elf = root / "short.elf"
    original_elf = elf.read_bytes()
    elf.write_bytes(original_elf + b"changed executable bytes")
    changed_short = {**short, "elf_sha256": file_sha256(elf)}
    scope = packet_protected._execution_scope(
        {case: file_sha256(root / f"{case}.elf") for case in cases}, validation="simulator-observed",
    )
    verify_changed({**report, "cases": {**cases, "short": changed_short}, "execution_scope": scope}, "ELF")
    elf.write_bytes(original_elf)

    padding = f"\n.data\n.space {packet_protected.SUBJECT_BYTES + 1}\n".encode("ascii")
    component = root / "compiler" / "packet_component.s"
    component.write_bytes(component.read_bytes() + padding)
    padded_cases = {}
    for case, details in cases.items():
        assembly = root / f"{case}.s"
        assembly.write_bytes(assembly.read_bytes() + padding)
        padded_cases[case] = {**details, "assembly_sha256": file_sha256(assembly)}
    verify_changed({**report, "component_assembly_sha256": file_sha256(component), "cases": padded_cases},
                   "bounded section size")


def _adversarial_refusals() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-refusals-") as temporary, ExitStack() as refusals:
        tmp = Path(temporary)
        manifest_path = tmp / "handoff.json"
        base = handoff.build_handoff(ROOT, output_path=manifest_path)
        refusals.enter_context(_unchanged_sources(ROOT))

        # 1. Tampered manifest_sha256.
        tampered_digest = copy.deepcopy(base)
        orig_sha = cast("str", tampered_digest["manifest_sha256"])
        tampered_digest["manifest_sha256"] = ("0" if orig_sha[0] != "0" else "1") + orig_sha[1:]
        _write_manifest(manifest_path, tampered_digest)
        _expect_refusal(
            lambda: handoff.verify_handoff(ROOT, manifest_path),
            "manifest_sha256 mismatch",
        )

        # 2. Duplicate JSON key rejected by unique_object.
        _write_manifest(manifest_path, base)
        raw_text = manifest_path.read_text(encoding="utf-8")
        dup_text = raw_text.replace('"schema": 1,', '"schema": 1,\n  "schema": 1,', 1)
        ensure(dup_text != raw_text, "failed to inject duplicate JSON key")
        manifest_path.write_text(dup_text, encoding="utf-8")
        _expect_refusal(
            lambda: handoff.verify_handoff(ROOT, manifest_path),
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
                lambda: handoff.verify_handoff(ROOT, manifest_path),
                f"source_closure digests do not match checkout: {rel}",
            )

        missing_transitive_input = copy.deepcopy(base)
        del cast("dict[str, str]", missing_transitive_input["source_closure"])["tools/toolchain/parser/lexer.mll"]
        _write_manifest(manifest_path, _resign(missing_transitive_input))
        _expect_refusal(
            lambda: handoff.verify_handoff(ROOT, manifest_path),
            "source_closure digests do not match checkout: tools/toolchain/parser/lexer.mll",
        )

        # 4. Stale git revision.
        _write_manifest(manifest_path, base)
        with patch.object(handoff, "_git_revision", return_value="b" * 40):
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, manifest_path),
                "git_revision",
            )

        # 5. Stale producer module SHA-256.
        stale_prod = copy.deepcopy(base)
        cast("dict[str, dict[str, object]]", stale_prod["local_producers"])["Q25bb"]["module_sha256"] = "c" * 64
        _write_manifest(manifest_path, _resign(stale_prod))
        _expect_refusal(
            lambda: handoff.verify_handoff(ROOT, manifest_path),
            "Q25bb",
        )

        closed_prod = copy.deepcopy(base)
        cast("dict[str, dict[str, object]]", closed_prod["local_producers"])["Q25bb"]["local_status"] = "closed"
        _write_manifest(manifest_path, _resign(closed_prod))
        _expect_refusal(
            lambda: handoff.verify_handoff(ROOT, manifest_path),
            "Q25bb has invalid local_status",
        )

        fabricated_live = copy.deepcopy(base)
        cast("dict[str, dict[str, object]]", fabricated_live["local_producers"])["Q25bb"]["live_check"] = {
            "ran": True, "accepted": True,
        }
        _write_manifest(manifest_path, _resign(fabricated_live))
        _expect_refusal(
            lambda: handoff.verify_handoff(ROOT, manifest_path),
            "Q25bb has an unexpected live_check",
        )

        # 6. Host-for-deployed claim substitution for both Q25ba and Q25bb (all 6 claims).
        for claim in handoff.Q25BA_DEPLOYED_CLAIMS:
            sub = copy.deepcopy(base)
            cast("dict[str, dict[str, object]]", sub["deployed_claims"])["Q25ba"][claim] = True
            _write_manifest(manifest_path, _resign(sub))
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, manifest_path),
                claim,
            )

        for claim in handoff.Q25BB_DEPLOYED_CLAIMS:
            sub = copy.deepcopy(base)
            cast("dict[str, dict[str, object]]", sub["deployed_claims"])["Q25bb"][claim] = True
            _write_manifest(manifest_path, _resign(sub))
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, manifest_path),
                claim,
            )

        for client in ("Q25ba", "Q25bb"):
            for value in (True, False, "host observation"):
                extra_claim = copy.deepcopy(base)
                cast("dict[str, dict[str, object]]", extra_claim["deployed_claims"])[client]["unexpected"] = value
                _write_manifest(manifest_path, _resign(extra_claim))
                _expect_refusal(
                    lambda: handoff.verify_handoff(ROOT, manifest_path),
                    f"unexpected deployed claims: {client}.unexpected",
                )

        extra_client = copy.deepcopy(base)
        cast("dict[str, object]", extra_client["deployed_claims"])["Q25zz"] = {"unexpected": True}
        _write_manifest(manifest_path, _resign(extra_client))
        _expect_refusal(
            lambda: handoff.verify_handoff(ROOT, manifest_path),
            "unexpected deployed claims: Q25zz",
        )

        # Replacing Q25ba descriptions with host output must also fail.
        sub_desc = copy.deepcopy(base)
        cast("dict[str, dict[str, dict[str, str]]]", sub_desc["deployed_claims"])["Q25ba"]["descriptions"][
            "returned_view_authority"
        ] = "host packet example printed Ok"
        _write_manifest(manifest_path, _resign(sub_desc))
        _expect_refusal(
            lambda: handoff.verify_handoff(ROOT, manifest_path),
            "Q25ba.descriptions",
        )

        # 7. Unqualified top-level admission flags set to True.
        for flag in handoff.REQUIRED_ADMISSION_FLAGS:
            bad_flag = copy.deepcopy(base)
            bad_flag[flag] = True
            _write_manifest(manifest_path, _resign(bad_flag))
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, manifest_path),
                flag,
            )

        # 8. Stripped blocking_dependencies (removing any required external blocker).
        for blocker in handoff.REQUIRED_EXTERNAL_BLOCKERS:
            stripped = copy.deepcopy(base)
            del cast("dict[str, str]", stripped["blocking_dependencies"])[blocker]
            _write_manifest(manifest_path, _resign(stripped))
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, manifest_path),
                blocker,
            )


def _packet_core_coverage_binding() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-core-") as temporary:
        root = Path(temporary)
        output = root / "handoff.json"
        relative = "tools/toolchain/core_soundness.py"
        module = root / relative
        module.parent.mkdir(parents=True)
        module.write_bytes((ROOT / relative).read_bytes())
        _pin_sources(root, "sha1", relative)
        manifest = handoff.build_handoff(root, run_live_checks=True, replay_rocq=False)
        producers = cast("dict[str, dict[str, object]]", manifest["local_producers"])
        core = producers["Q25as"]
        baseline = cast("dict[str, object]", core["live_check"])

        def verify(live: dict[str, object]) -> dict[str, object]:
            core["live_check"] = live
            _write_manifest(output, _resign(manifest))
            return handoff.verify_handoff(root, output)

        with patch.object(core_soundness.CoreSoundnessChecker, "verify_in_rocq", side_effect=AssertionError):
            ensure(verify(baseline)["status"] == "matched", "host packet model coverage was refused")
            outcomes = dict(cast("dict[str, str]", baseline["packet_outcomes"]))
            outcomes["bad_magic_or_flags"] = "ChecksumRejected"
            controls = dict(cast("dict[str, str]", baseline["negative_controls"]))
            controls["dropped_error_loan_restore"] = "Uninit"
            for field, changed in (
                ("packet_outcomes", outcomes),
                ("positive_cases", cast("list[str]", baseline["positive_cases"])[1:]),
                ("negative_controls", controls),
                ("proof_erasure_verified", 1),
                ("rocq_units", ["sync_core"]),
            ):
                _expect_refusal(partial(verify, {**baseline, field: changed}), f"Q25as live_check {field}")
                omitted = {key: value for key, value in baseline.items() if key != field}
                _expect_refusal(partial(verify, omitted), f"Q25as live_check {field}")

            manifest["replay_rocq"] = True
            units = ["sync_core", *(f"sync_core_prog_{i}" for i in range(1, 7)),
                     "packet_span_layout", "packet_authored_core", "packet_caller", "packet_core_erasure"]
            replayed = {**baseline, "rocq_verified": True, "rocq_units": units}
            ensure(verify(replayed)["status"] == "matched", "packet core replay coverage was refused")
            _expect_refusal(lambda: verify({**replayed, "rocq_units": [u for u in units if u != "packet_caller"]}),
                            "Q25as live_check rocq_units")
            _expect_refusal(lambda: verify({**replayed, "rocq_units": units[:-1]}), "Q25as live_check rocq_units")
            _expect_refusal(lambda: verify({**replayed, "rocq_units": [*units[:-1], "sync_core_prog_6"]}),
                            "Q25as live_check rocq_units")
            failed: dict[str, object] = {"ran": True, "check": "packet-core-model", "accepted": False, "rocq_verified": False}
            ensure(verify(failed)["status"] == "matched", "a declined packet core qualification was refused")


def _copy_service_coverage_binding() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-copy-laws-") as temporary:
        root = Path(temporary).resolve()
        output = root / "handoff.json"
        module = "tools/toolchain/copy_service_trial.py"
        example = copy_service_trial.COPY_SERVICE_EXAMPLE.as_posix()
        laws = copy_service_trial.COPY_SERVICE_LAWS_V.as_posix()
        for relative in (module, example, laws):
            path = root / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes((ROOT / relative).read_bytes())
        _pin_sources(root, "sha1", module, example, laws)
        gallina = "Definition sample_source := 0.\n"
        binding = "Definition sample_binding := 1.\n"

        def qualify(path: Path, *, ccomp_path: Path | None, replay_rocq: bool) -> dict[str, object]:
            ensure(path == root and ccomp_path is None, "copy-service qualification used unexpected inputs")
            return {
                "accepted": True,
                "rocq_laws_verified": replay_rocq,
                "rocq_laws_axioms": [],
                "rocq_laws_theorems": list(copy_service_trial.COPY_SERVICE_THEOREMS),
                "source_example": {
                    "source_sha256": file_sha256(root / example),
                    "gallina_sha256": hashing.sha256_bytes(gallina.encode("utf-8")),
                    "solver_ledger": [],
                    "rocq_replayed": replay_rocq,
                    "rocq_axioms": [],
                    "live_id_binding": {
                        "binding_sha256": hashing.sha256_bytes(binding.encode("utf-8")),
                        "laws_sha256": file_sha256(root / laws),
                        "theorems": [f"CopyLiveIdBinding.{name}" for name in copy_live_id_binding.BINDING_THEOREMS],
                        "rocq_replayed": replay_rocq,
                    },
                },
            }

        with (
            patch.object(parser, "cached_build", side_effect=lambda _: nullcontext(None)),
            patch.object(parser, "parse_source", return_value={}),
            patch.object(elaborate, "elaborate", return_value=SimpleNamespace(gallina=gallina)),
            patch.object(copy_live_id_binding, "render_binding", return_value=binding) as render,
        ):
            def verify(manifest: dict[str, object], live: dict[str, object]) -> dict[str, object]:
                producers = cast("dict[str, dict[str, object]]", manifest["local_producers"])
                producers["Q25bb"]["live_check"] = live
                _write_manifest(output, _resign(manifest))
                with patch.object(copy_service_trial, "qualify_copy_service", side_effect=AssertionError):
                    return handoff.verify_handoff(root, output)

            with patch.object(copy_service_trial, "qualify_copy_service", side_effect=qualify):
                for replay_rocq in (False, True):
                    manifest = handoff.build_handoff(
                        root, run_live_checks=True, replay_rocq=replay_rocq,
                    )
                    producers = cast("dict[str, dict[str, object]]", manifest["local_producers"])
                    baseline = cast("dict[str, object]", producers["Q25bb"]["live_check"])
                    verdict = verify(manifest, baseline)
                    ensure(verdict["copy_service_source_laws"] == baseline, "copy-service laws were not retained")
                    ensure(baseline["rocq_laws_verified"] is replay_rocq, str(baseline))
                    ensure(verdict["production_admission"] is False, "local law coverage claimed deployment")
                    source = cast("dict[str, object]", baseline["source_example"])
                    live_binding = cast("dict[str, object]", source["live_id_binding"])
                    for candidate in (
                        {**baseline, "rocq_laws_verified": not replay_rocq},
                        {**baseline, "rocq_laws_theorems": []},
                        {**baseline, "rocq_laws_axioms": ["unresolved"]},
                        {key: value for key, value in baseline.items() if key != "source_example"},
                        {**baseline, "source_example": {**source, "source_sha256": "0" * 64}},
                        {**baseline, "source_example": {**source, "gallina_sha256": "0" * 64}},
                        {**baseline, "source_example": {**source, "rocq_replayed": not replay_rocq}},
                        {**baseline, "source_example": {**source, "solver_ledger": ["unresolved"]}},
                        *(
                            {**baseline, "source_example": {**source, "live_id_binding": {
                                **live_binding, field: value,
                            }}}
                            for field, value in (
                                ("binding_sha256", "0" * 64),
                                ("laws_sha256", "0" * 64),
                                ("theorems", []),
                                ("rocq_replayed", not replay_rocq),
                            )
                        ),
                    ):
                        _expect_refusal(partial(verify, manifest, candidate), "Q25bb copy-service source-law coverage differs")
                    ensure(verify(manifest, baseline)["status"] == "matched", "unchanged source-law coverage was refused")
                render.return_value = "Definition different_binding := 2.\n"
                _expect_refusal(
                    lambda: handoff.build_handoff(root, run_live_checks=True),
                    "Q25bb copy-service source-law coverage differs",
                )


def _entry_bridge_coverage_binding() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-entry-") as temporary:
        root = Path(temporary).resolve()
        output = root / "handoff.json"
        module = "tools/toolchain/packet_entry_audit.py"
        proof_units = (
            "packet_entry_exclusion.v", "packet_span_layout.v", "packet_entry_bridge.v",
        )
        paths = (module, *(f"tools/rocq/{unit}" for unit in proof_units))
        for relative in paths:
            source = root / relative
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_text(f"fixture for {relative}\n", encoding="utf-8")
        _pin_sources(root, "sha1", *paths)
        unit_sha256 = {unit: file_sha256(root / "tools/rocq" / unit) for unit in proof_units}

        def bridge(path: Path, *, replay_rocq: bool) -> dict[str, object]:
            ensure(path == root, f"wrong entry bridge checkout: {path}")
            return {
                "rocq_verified": replay_rocq,
                "axioms": [],
                "theorems": ["guard_reach_raw_establishes_entry", "guard_reach_raw_metadata_and_backing"],
                "store_history": {
                    "theorems": ["caller_stores_establish_entry"],
                    "premises": ["exact_pre_entry_store_history"],
                },
                "unit_sha256": dict(unit_sha256),
                "premises": ["initialized_descriptor_fields", "represented_destination_and_packet_spans"],
                "deployed_claims_closed": False,
            }

        def audit(path: Path, *, ccomp_path: Path | None, replay_rocq: bool,
                  simulator_path: Path | None, profile_path: Path | None) -> dict[str, object]:
            ensure((ccomp_path, simulator_path, profile_path) == (None, None, None),
                   "the abstract bridge audit received an explicit target tool")
            return {
                "production_admission": False,
                "ccomp_used": False,
                "ccomp_producer": None,
                "sail_executed": False,
                "sail_producers": None,
                "raw_entry_exclusion": {"raw_binding": "STB_LOCAL"},
                "cold_branch_control": {"scanner_refused": True},
                "rocq_verified": replay_rocq,
                "axioms": [],
                "entry_bridge": bridge(path, replay_rocq=replay_rocq),
            }

        with (
            patch.object(packet_entry_audit, "audit_packet_entry", side_effect=audit),
            patch.object(packet_entry_audit, "entry_bridge_proof_audit", side_effect=bridge, create=True) as proof,
        ):
            for replay_rocq in (False, True):
                manifest = handoff.build_handoff(
                    root, run_live_checks=True, replay_rocq=replay_rocq,
                )
                producers = cast("dict[str, dict[str, object]]", manifest["local_producers"])
                baseline = cast("dict[str, object]", producers["Q25ap"]["live_check"])
                coverage = cast("dict[str, object]", baseline["entry_bridge"])

                def verify(live: dict[str, object], manifest: dict[str, object] = manifest) -> dict[str, object]:
                    entries = cast("dict[str, dict[str, object]]", manifest["local_producers"])
                    entries["Q25ap"]["live_check"] = live
                    _write_manifest(output, _resign(manifest))
                    return handoff.verify_handoff(root, output)

                ensure(verify(baseline)["status"] == "matched", "entry bridge coverage was refused")
                ensure(coverage == bridge(root, replay_rocq=replay_rocq), str(coverage))
                for field, changed in (
                    ("deployed_claims_closed", True),
                    ("rocq_verified", not replay_rocq),
                    ("axioms", ["unexpected_axiom"]),
                    ("theorems", []),
                    ("premises", []),
                    ("store_history", {"theorems": ["caller_stores_establish_entry"], "premises": []}),
                    ("unit_sha256", {**unit_sha256, "packet_span_layout.v": "0" * 64}),
                    ("unit_sha256", {unit: digest for unit, digest in unit_sha256.items()
                                     if unit != "packet_entry_bridge.v"}),
                ):
                    _expect_refusal(
                        partial(verify, {**baseline, "entry_bridge": {**coverage, field: changed}}),
                        "Q25ap packet entry bridge coverage differs from replay",
                    )
                _expect_refusal(
                    partial(verify, {key: value for key, value in baseline.items() if key != "entry_bridge"}),
                    "Q25ap omits packet entry bridge",
                )
                _expect_refusal(partial(verify, {**baseline, "rocq_verified": not replay_rocq}),
                                "Q25ap has inconsistent Rocq replay status")
                with patch.dict(unit_sha256, {"packet_entry_bridge.v": "0" * 64}):
                    _expect_refusal(partial(verify, baseline),
                                    "Q25ap entry bridge proof units differ from the committed sources")
                    _expect_refusal(
                        partial(handoff.build_handoff, root, run_live_checks=True,
                                replay_rocq=replay_rocq),
                        "Q25ap entry bridge proof units differ from the committed sources",
                    )
            ensure(all(call.kwargs == {"replay_rocq": False} for call in proof.call_args_list),
                   "handoff binding attempted a fresh entry bridge kernel replay")


def _entry_target_tools() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-entry-tools-") as temporary:
        root = Path(temporary).resolve()
        module = "tools/toolchain/packet_entry_audit.py"
        (root / module).parent.mkdir(parents=True)
        (root / module).write_text("# packet entry fixture\n", encoding="utf-8")
        _pin_sources(root, "sha1", module)
        output = root / "handoff.json"
        selected = {role: root / role for role in ("ccomp", "simulator", "profile")}
        ambient = root / "ambient-simulator"
        ambient_profile = root / "ambient-profile"
        for path in (*selected.values(), ambient, ambient_profile):
            path.write_bytes(path.name.encode("ascii"))

        def identity(path: Path) -> dict[str, str]:
            return {"path": str(path), "sha256": file_sha256(path)}

        def audit(path: Path, *, ccomp_path: Path | None, replay_rocq: bool,
                  simulator_path: Path | None, profile_path: Path | None) -> dict[str, object]:
            ensure(path == root, "entry audit ran against a different checkout")
            return {
                "production_admission": False, "raw_entry_exclusion": {"raw_binding": "STB_LOCAL"},
                "cold_branch_control": {"scanner_refused": True}, "rocq_verified": replay_rocq, "axioms": [],
                "ccomp_used": ccomp_path is not None, "ccomp_producer": identity(ccomp_path) if ccomp_path else None,
                "sail_executed": True, "sail_producers": {
                    "simulator": identity(simulator_path or ambient), "profile": identity(profile_path or ambient_profile),
                },
            }

        build = partial(handoff.build_handoff, root, run_live_checks=True, output_path=output)
        with patch.object(packet_entry_audit, "audit_packet_entry", side_effect=audit):
            discovered = build(profile_path=selected["profile"])
            ensure(discovered["freehold_tools"] == {
                "ccomp": None, "simulator": identity(ambient), "profile": identity(selected["profile"]),
            }, "ambient Sail selection was lost")
            manifest = build(ccomp_path=selected["ccomp"], simulator_path=selected["simulator"],
                             profile_path=selected["profile"])
            expected = {role: identity(path) for role, path in selected.items()}
            ensure(manifest["freehold_tools"] == expected, "entry audit used different target tools")
            verified = handoff.verify_handoff(root, output)
            ensure(verified["freehold_tools"] == expected, "verified target tool selection changed")

            producers = cast("dict[str, dict[str, object]]", manifest["local_producers"])
            baseline = cast("dict[str, object]", producers["Q25ap"]["live_check"])
            for bad in (
                {**baseline, "target_tools": {**expected, "simulator": identity(ambient)}},
                {**baseline, "target_tools": {**expected, "profile": None}},
                {key: value for key, value in baseline.items() if key != "target_tools"},
                {**baseline, "ccomp_used": False}, {**baseline, "sail_executed": 1},
            ):
                producers["Q25ap"]["live_check"] = bad
                _write_manifest(output, _resign(manifest))
                _expect_refusal(lambda: handoff.verify_handoff(root, output),
                                "Q25ap target tool")

            receipt = root / "qualification.json"
            receipt.write_bytes(b"qualified packet")
            packet = handoff._PacketReplay({}, dict(expected), "a" * 64)
            cached = dict(baseline)

            with patch.object(handoff, "_bind_packet_replay", return_value=packet):
                inherited = build(packet_receipt_path=receipt)
                ensure(inherited["freehold_tools"] == expected, "live audit did not inherit receipt target tools")
                live_checks = cast("dict[str, dict[str, object]]", inherited["local_producers"])
                entry = cast("dict[str, object]", live_checks["Q25ap"]["live_check"])
                ensure(entry["target_tools"] == expected, "live audit used ambient tools instead of receipt tools")
                _expect_refusal(lambda: build(packet_receipt_path=receipt, simulator_path=ambient),
                                "simulator does not match the packet replay tool identity")
                _expect_refusal(lambda: build(packet_receipt_path=receipt, profile_path=ambient_profile),
                                "profile does not match the packet replay tool identity")

            def precomputed(spec: handoff.ProducerSpec, root: Path, *,
                            ccomp_path: Path | None, replay_rocq: bool,
                            simulator_path: Path | None = None, profile_path: Path | None = None) -> dict[str, object]:
                ensure(root == receipt.parent and not replay_rocq, "wrong precomputed checkout or replay mode")
                ensure(spec.item == "Q25ap" and ccomp_path == selected["ccomp"], "wrong precomputed check")
                ensure(simulator_path == selected["simulator"] and profile_path == selected["profile"],
                       "precomputed check did not receive receipt target paths")
                return cached

            with (
                patch.object(handoff, "_bind_packet_replay", return_value=packet),
                patch.object(handoff, "_run_producer_live_check", precomputed),
            ):
                ensure(build(packet_receipt_path=receipt)["freehold_tools"] == expected,
                       "receipt-backed handoff refused the matching precomputed entry audit")
                cached["target_tools"] = {**expected, "simulator": identity(ambient)}
                _expect_refusal(lambda: build(packet_receipt_path=receipt),
                                "Q25ap target tools differ from the selected FreeHold tools")


def _frontend_coverage_binding() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-frontend-") as temporary:
        root = Path(temporary).resolve()
        output = root / "handoff.json"
        frontend = "tools/toolchain/frontend_correspondence.py"
        source_core = "tools/toolchain/packet_source_core.py"
        proof_units = (
            "packet_span_layout.v", "packet_source_correspondence.v",
            "packet_authored_core.v", "packet_elaborated_execution.v",
            "packet_package_syntax.v", "packet_outcome_syntax.v", "sync_core.v", "packet_caller.v",
            "packet_contract.v", "packet_auxiliary.v", "packet_laws.v", "packet_resources.v",
            "packet_entry_exclusion.v", "packet_entry_bridge.v", "packet_guarded_resources.v", "packet_result_storage.v",
        )
        examples = ("examples/first_slice.hf", "examples/copy_service.hf", "examples/word_count.hf")
        sources = (frontend, source_core, *examples, "tools/cheriasm-pin.json", dialect.TABLE_PATH)
        shutil.copytree(TOOLS / "cheriasm", root / "tools/cheriasm", ignore=shutil.ignore_patterns("__pycache__"))
        for relative in sources:
            source = root / relative
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes((ROOT / relative).read_bytes())
        proof_dir = root / "tools/rocq"
        proof_dir.mkdir()
        for unit in proof_units:
            (proof_dir / unit).write_text(f"(* fixture for {unit} *)\n", encoding="utf-8")
        _pin_sources(root, "sha1", *sources, *(f"tools/rocq/{unit}" for unit in proof_units))
        common_units = {
            "HoldFastPrelude.v": hashing.sha256_bytes(rocq_cache.prelude_source()),
            "FirstSlice.v": "3" * 64,
        }
        module_units = {**common_units, "PacketWithoutTheorems.v": "4" * 64, "PacketModuleErasure.v": "e" * 64}
        unit_sha256 = {
            **{unit: file_sha256(proof_dir / unit) for unit in proof_units},
            **module_units,
            "PacketAuthoredBinding.v": "a" * 64,
        }
        example_sources = {path: file_sha256(root / path) for path in examples}
        validator = (root / examples[0]).read_bytes()
        package_theorems = list(packet_source_core.PACKET_PACKAGE_THEOREMS)
        reconstruction = list(packet_source_core.PACKET_RECONSTRUCTION_THEOREMS)
        outcome_theorems = list(packet_source_core.PACKET_OUTCOME_THEOREMS)
        guard_theorems = ["binding_guard_source_sites", "binding_guard_word_equations", "binding_guard_nonoverflow"]
        declarations = []
        for raw in validator.split(b"\n\n")[1:]:
            declaration = raw.rstrip()
            name = declaration.split(b"\n")[0].split(b"(")[0].split(b"<region ")[0].split()[-1]
            start = validator.index(declaration)
            declarations.append({"name": name.decode("ascii"), "span": [start, start + len(declaration)]})
        packet_file = {"source_hex": validator.hex(), "declarations": declarations}
        erased_source = validator
        erased_theorems = []
        for raw in validator.split(b"\n\n"):
            if raw.startswith(b"public theorem "):
                erased_theorems.append(raw.split(b"(")[0].split()[-1].decode("ascii"))
                erased_source = erased_source.replace(raw.rstrip(), b" " * len(raw.rstrip()))
        destination_writes = []
        for statement in (
            b"dst.Fill(0, 8, 0x00);", b"dst[0] = magic;", b"dst[1] = rawLen;",
            b"dst[2] = expectedChecksum;", b"dst[3] = flags;",
        ):
            start = validator.index(statement)
            destination_writes.append({"span": [start, start + len(statement)], "statement_hex": statement.hex()})
        destination_write_theorems = ["binding_parses_authored_destination_writes"]
        returns = []
        for statement in (
            b"return Err(FramingShort);", b"return Err(BadMagicOrFlags);",
            b"return Err(LengthOutOfBounds);", b"return Err(ChecksumRejected);",
            b"return Ok(ValidatedPacket(payloadLen, in dst.Slice(4, payloadLen).ReadOnly()));",
        ):
            start = validator.index(statement)
            returns.append({"span": [start, start + len(statement)], "statement_hex": statement.hex()})
        return_theorems = ["binding_parses_authored_returns"]
        helper_bodies = {}
        helper_calls = {}
        for name, statement in (
            ("CopyPacketToDst", b"CopyPacketToDst(ref dst, in pkt, payloadLen);"),
            ("ComputePacketChecksum", b"let actualChecksum = ComputePacketChecksum(in pkt, rawLen, payloadLen);"),
        ):
            start = validator.index(b"\n{", validator.index(name.encode("ascii"))) + 1
            end = validator.index(b"\n}", start) + 2
            helper_bodies[name] = {"span": [start, end], "body_hex": validator[start:end].hex()}
            start = validator.index(statement)
            helper_calls[name] = {"span": [start, start + len(statement)], "statement_hex": statement.hex()}
        helper_theorems = ["binding_parses_authored_helpers"]
        validator_start = validator.index(b"\n{", validator.index(b"PrepareAndValidatePacket<region")) + 1
        validator_end = validator.index(b"\n}", validator_start) + 2
        validator_body = {"span": [validator_start, validator_end],
                          "body_hex": validator[validator_start:validator_end].hex()}
        validator_body_theorems = ["binding_parses_authored_validator_body"]
        declaration_headers = {}
        for name, prefix, end_marker in (
            ("ValidationError", b"public union ValidationError", b"}"),
            ("ValidatedPacket", b"public record ValidatedPacket", b";"),
            ("CopyPacketToDst", b"private Unit CopyPacketToDst", b"requires"),
            ("ComputePacketChecksum", b"private u8 ComputePacketChecksum", b"requires"),
            ("PrepareAndValidatePacket", b"public Result<ValidatedPacket", b"requires"),
        ):
            start = validator.index(prefix)
            end = validator.index(end_marker, start)
            if end_marker != b"requires":
                end += len(end_marker)
            declaration_headers[name] = {"span": [start, end], "header_hex": validator[start:end].hex()}
        declaration_theorems = ["binding_parses_packet_declarations"]
        contract_blocks = {}
        for name, body in {**helper_bodies, "PrepareAndValidatePacket": validator_body}.items():
            start = cast("list[int]", declaration_headers[name]["span"])[1]
            end = cast("list[int]", body["span"])[0]
            contract_blocks[name] = {"span": [start, end], "contract_hex": validator[start:end].hex()}
        contract_theorems = ["binding_parses_packet_contracts", "binding_guards_supply_helper_requirements"]
        pairs = ["width_boundaries_and_range", "first_slice_contextual_literals"]
        operators = ["%", "*", "+", "-", "/", "ShiftLeft", "ShiftRight", "unary-"]
        controls = [
            "ambiguous_runtime_literal", "conflicting_width_suffix", "conflicting_range_suffix",
            "out_of_range_literal", "unstable_index_expression", "unguarded_partial_overflow",
            "exhausted_analysis_budget", "stale_source_digest", "stale_syntax_snapshot", "tampered_partial_guard",
        ]
        theorems = list(frontend_correspondence.FRONTEND_CORRESPONDENCE_THEOREMS)
        report: dict[str, object] = {
            "accepted": True,
            "rocq_verified": False,
            "axioms": [],
            "theorems": theorems,
            "examples": [
                {"source_package": {"source_path": str(root / path), "source_sha256": digest}}
                for path, digest in example_sources.items()
            ],
            "equivalence_pairs": [
                {"name": name, "gallina_equivalent": True, "c11_byte_identical": True} for name in pairs
            ],
            "partial_word_fixture": {"covered_operators": operators, "proof_erasure_byte_identical": True},
            "negative_controls": [{"name": name} for name in controls],
        }
        core_report: dict[str, object] = {
            "accepted": True,
            "deployed_claims_closed": False,
            "core": {
                "source_package": {
                    "source_sha256": example_sources[examples[0]],
                    "syntax_sha256": "1" * 64,
                    "elaboration_sha256": "2" * 64,
                    "lowered_c_sha256": hashing.sha256_bytes(b"packet C"),
                },
                "lowered_c_hex": b"packet C".hex(),
                "runtime_projection_sha256": {
                    "WritePacket8": "4" * 64,
                    "CopyPacketToDst": "5" * 64,
                    "ComputePacketChecksum": "6" * 64,
                    "PrepareAndValidatePacket": "7" * 64,
                },
                "proof_erasure_runtime_projection_identical": True,
                "destination_write_statements": destination_writes,
                "return_statements": returns,
                "helper_bodies": helper_bodies,
                "helper_call_statements": helper_calls,
                "validator_body": validator_body,
                "declaration_headers": declaration_headers,
                "packet_file": packet_file,
                "contract_blocks": contract_blocks,
                "scrub_calls": [{"span": [7, 8], "target": "dst", "offset": 0, "length": 8, "fill": 0}],
                "copy_program": {
                    "header_writes": [[0, 0], [1, 1], [2, 2], [3, 3]],
                    "destination_offset": 4, "packet_offset": 4,
                },
                "copy_sites": [{"operation": "payload helper call", "span": [9, 10]}],
                "returned_view": {
                    "origin": "dst", "offset": 4, "length_binding": "payloadLen", "read_only": True,
                    "slice_span": [11, 12], "read_only_span": [11, 13],
                },
                "framing_program": {"destination_minimum": 8, "packet_minimum": 4},
                "framing_sites": [
                    {"operation": "destination extent", "span": [1, 2]},
                    {"operation": "packet extent", "span": [3, 4]},
                    {"operation": "disjoint call", "span": [5, 6]},
                ],
                "header_program": {"magic_offset": 0, "magic_byte": 86, "flags_offset": 3, "flags_byte": 1},
                "header_sites": [{"operation": "flags comparison", "span": [1, 2]}],
                "length_program": {"byte_offset": 1, "payload_limit": 4, "packet_offset": 4, "destination_offset": 4},
                "length_sites": [{"operation": "packet extent", "span": [3, 4]}],
                "checksum_sites": [{"role": "payload_read"}],
            },
            "pure_inline_proof_neighbor": {
                "runtime_projection_identical": True,
                "normalized_c11_identical": True,
                "erased_steps_identical": True,
                "unit_sha256": {**common_units, "PacketProofErasure.v": "d" * 64},
                "theorems": ["equal_holdfast_d54_PrepareAndValidatePacket_post_dst"],
            },
            "negative_controls": [{"name": "checksum_payload_offset", "refused": True}],
        }

        def qualify_core(path: Path, *, replay_rocq: bool) -> dict[str, object]:
            ensure(path == root, f"packet source core used the wrong checkout: {path}")
            return {
                **core_report,
                "module_erasure": {
                    "erased_theorems": erased_theorems,
                    "original_elaboration_sha256": "2" * 64,
                    "source_sha256": hashing.sha256_bytes(erased_source),
                    "theorems": ["retained_PrepareAndValidatePacket_post_dst"],
                    "contract_statements_sha256": "b" * 64,
                    "contract_equalities": ["contract_PrepareAndValidatePacket_ensures_0"],
                    "contract_witnesses": ["Original.holdfast_d54_PrepareAndValidatePacket_ensures_0"],
                    "unit_sha256": module_units,
                    "rocq_verified": replay_rocq,
                },
                "pure_inline_proof_neighbor": {
                    **cast("dict[str, object]", core_report["pure_inline_proof_neighbor"]),
                    "rocq_verified": replay_rocq,
                },
                "rocq": {
                    "rocq_verified": replay_rocq,
                    "axioms": [],
                    "binding_sha256": "a" * 64,
                    "unit_sha256": dict(unit_sha256),
                    "binding_theorems": [
                        "binding_protocol_error_scrub_extent", "binding_accepted_destination_matches_reference",
                        "binding_returned_view_reads_payload", "binding_rejected_returns_no_view",
                        "binding_elaborated_execution", "binding_elaborated_classifier",
                    ],
                    "destination_write_syntax_theorems": destination_write_theorems,
                    "return_syntax_theorems": return_theorems,
                    "helper_syntax_theorems": helper_theorems,
                    "validator_body_syntax_theorems": validator_body_theorems,
                    "declaration_syntax_theorems": declaration_theorems,
                    "contract_syntax_theorems": contract_theorems,
                    "package_theorems": package_theorems,
                    "reconstruction_theorems": reconstruction,
                    "guard_site_theorems": guard_theorems,
                    "outcome_theorems": outcome_theorems,
                    **({"compile_ms": 5, "rocqchk_ms": 10} if replay_rocq else {}),
                },
            }

        with (
            patch.object(frontend_correspondence, "qualify_frontend_correspondence", return_value=report),
            patch.object(packet_source_core, "qualify_packet_source_core", side_effect=qualify_core) as qualify,
        ):
            manifest = handoff.build_handoff(root, run_live_checks=True, replay_rocq=False)
            report["rocq_verified"] = True
            replay_manifest = handoff.build_handoff(root, run_live_checks=True, replay_rocq=True)
        ensure([call.kwargs for call in qualify.call_args_list] == [{"replay_rocq": False}, {"replay_rocq": True}],
               str(qualify.call_args_list))

        # Both producers could agree on a stale file, so check their inputs against the pinned sources.
        with (
            _unchanged_sources(root),
            patch.object(frontend_correspondence, "qualify_frontend_correspondence", return_value=report),
            patch.object(packet_source_core, "qualify_packet_source_core", side_effect=qualify_core),
        ):
            for unit in unit_sha256:
                with patch.dict(unit_sha256, {unit: "0" * 64}):
                    refusal = "packet composition proof units differ"
                    _expect_refusal(
                        lambda: handoff.build_handoff(root, run_live_checks=True, replay_rocq=True),
                        refusal,
                    )
                    _write_manifest(output, replay_manifest)
                    _expect_refusal(lambda: handoff.verify_handoff(root, output), refusal)

        _check_frontend_receipt_attachment(root, output, examples[0], example_sources[examples[0]], report, qualify_core)

        producers = cast("dict[str, dict[str, object]]", manifest["local_producers"])
        replay_producers = cast("dict[str, dict[str, object]]", replay_manifest["local_producers"])
        baseline = cast("dict[str, object]", producers["Q25at"]["live_check"])
        replayed = cast("dict[str, object]", replay_producers["Q25at"]["live_check"])

        def verify(candidate: dict[str, object], live: dict[str, object]) -> dict[str, object]:
            candidate_producers = cast("dict[str, dict[str, object]]", candidate["local_producers"])
            candidate_producers["Q25at"]["live_check"] = live
            _write_manifest(output, _resign(candidate))
            return handoff.verify_handoff(root, output)

        with (
            patch.object(frontend_correspondence, "qualify_frontend_correspondence", side_effect=AssertionError),
            patch.object(packet_source_core, "qualify_packet_source_core", side_effect=qualify_core) as qualify,
            ExitStack() as refusals,
        ):
            ensure(verify(manifest, baseline)["status"] == "matched", "frontend coverage was refused")
            replay_verdict = verify(replay_manifest, replayed)
            ensure(replay_verdict["status"] == "matched", "replayed frontend coverage was refused")
            bound = cast("dict[str, object]", replay_verdict["packet_source_core"])
            audit = cast("dict[str, object]", bound["rocq"])
            binding_theorems = cast("list[str]", audit["binding_theorems"])
            core = cast("dict[str, object]", bound["core"])
            runtime_projection = cast("dict[str, str]", core["runtime_projection_sha256"])
            scrub, = cast("list[dict[str, object]]", core["scrub_calls"])
            copy_program = cast("dict[str, object]", core["copy_program"])
            returned_view = cast("dict[str, object]", core["returned_view"])
            framing = cast("dict[str, int]", core["framing_program"])
            framing_sites = cast("list[object]", core["framing_sites"])
            header = cast("dict[str, int]", core["header_program"])
            length = cast("dict[str, int]", core["length_program"])
            ensure(core["destination_write_statements"] == destination_writes,
                   "handoff lost the authored destination-write statements")
            ensure(core["return_statements"] == returns, "handoff lost the authored return statements")
            ensure(core["helper_bodies"] == helper_bodies, "handoff lost the authored helper bodies")
            ensure(core["helper_call_statements"] == helper_calls, "handoff lost the authored helper calls")
            ensure(core["validator_body"] == validator_body, "handoff lost the complete validator body")
            ensure(core["declaration_headers"] == declaration_headers, "handoff lost the packet declaration headers")
            ensure(core["contract_blocks"] == contract_blocks, "handoff lost the packet contract intervals")
            ensure(audit == {
                "rocq_verified": True, "axioms": [], "binding_sha256": "a" * 64,
                "unit_sha256": unit_sha256,
                "binding_theorems": [
                    "binding_protocol_error_scrub_extent", "binding_accepted_destination_matches_reference",
                    "binding_returned_view_reads_payload", "binding_rejected_returns_no_view",
                    "binding_elaborated_execution", "binding_elaborated_classifier",
                ],
                "destination_write_syntax_theorems": destination_write_theorems,
                "return_syntax_theorems": return_theorems,
                "helper_syntax_theorems": helper_theorems,
                "validator_body_syntax_theorems": validator_body_theorems,
                "declaration_syntax_theorems": declaration_theorems,
                "contract_syntax_theorems": contract_theorems,
                "package_theorems": package_theorems,
                "reconstruction_theorems": reconstruction,
                "guard_site_theorems": guard_theorems,
                "outcome_theorems": outcome_theorems,
            }, str(audit))
            copy_contract = contract_blocks["CopyPacketToDst"]
            erasure = cast("dict[str, object]", bound["module_erasure"])
            start, end = cast("list[int]", copy_contract["span"])
            refusals.enter_context(_unchanged_sources(root))
            for stale, refusal in (
                ({**bound, "module_erasure": {**erasure, "original_elaboration_sha256": "0" * 64}},
                 "erasure proof units differ from the packet elaboration"),
                ({**bound, "module_erasure": {**erasure, "unit_sha256": {**module_units, "FirstSlice.v": "0" * 64}}},
                 "erasure proof units differ from the packet elaboration"),
                ({**bound, "module_erasure": {
                    **erasure, "unit_sha256": {**module_units, "PacketWithoutTheorems.v": "0" * 64},
                }}, "composition proof units differ"),
                ({**bound, "module_erasure": {**erasure, "source_sha256": hashing.sha256_bytes(validator)}},
                 "module erasure differs from the pinned validator"),
                ({**bound, "module_erasure": {**erasure, "erased_theorems": erased_theorems[1:]}},
                 "module erasure differs from the pinned validator"),
                ({**bound, "core": {**core, "packet_file": {**packet_file, "source_hex": validator[:-1].hex()}}},
                 "packet file bytes differ from the pinned validator"),
                ({**bound, "core": {**core, "packet_file": {**packet_file, "declarations": declarations[:-1]}}},
                 "packet file declarations differ from the pinned validator"),
                ({**bound, "rocq": {**audit, "package_theorems": package_theorems[:-1]}},
                 "packet file or outcome theorem inventory differs"),
                ({**bound, "rocq": {**audit, "unit_sha256": {**unit_sha256, "packet_guarded_resources.v": "0" * 64}}},
                 "composition proof units differ"),
                ({**bound, "rocq": {**audit, "unit_sha256": {**unit_sha256, "packet_result_storage.v": "0" * 64}}},
                 "composition proof units differ"),
                ({**bound, "rocq": {**audit, "outcome_theorems": []}},
                 "packet file or outcome theorem inventory differs"),
                ({**bound, "rocq": {**audit, "reconstruction_theorems": reconstruction[:-1]}},
                 "packet reconstruction theorem inventory differs"),
                ({**bound, "rocq": {**audit, "reconstruction_theorems": package_theorems}},
                 "packet reconstruction theorem inventory differs"),
                ({**bound, "rocq": {**audit, "guard_site_theorems": guard_theorems[:-1]}},
                 "packet guard theorem inventory differs"),
                ({**bound, "core": {**core, "lowered_c_hex": b"changed C".hex()}},
                 "packet guard bytes differ from the lowered C"),
                ({**bound, "core": {**core, "contract_blocks": {**contract_blocks, "CopyPacketToDst": {
                    "span": [start + 1, end], "contract_hex": validator[start + 1:end].hex(),
                }}}}, "packet contract blocks differ from the pinned validator"),
                ({**bound, "core": {**core, "contract_blocks": {**contract_blocks, "CopyPacketToDst": {
                    **copy_contract, "contract_hex": contract_blocks["ComputePacketChecksum"]["contract_hex"],
                }}}}, "packet contract blocks differ from the pinned validator"),
                ({**bound, "rocq": {**audit, "contract_syntax_theorems": contract_theorems[:1]}},
                 "packet contract theorem inventory differs"),
            ):
                # A producer and retained report can agree on an incomplete contract.
                with (
                    patch.object(frontend_correspondence, "qualify_frontend_correspondence", return_value=report),
                    patch.object(packet_source_core, "qualify_packet_source_core", return_value=stale),
                ):
                    _expect_refusal(
                        lambda: handoff.build_handoff(root, run_live_checks=True), refusal,
                    )
                    _expect_refusal(partial(verify, replay_manifest, {**replayed, "packet_source_core": stale}), refusal)
            for forged in (
                {**bound, "deployed_claims_closed": 0},
                {key: value for key, value in bound.items() if key != "module_erasure"},
                *({**bound, "module_erasure": {**erasure, key: value}}
                  for key, value in (("rocq_verified", False), ("unit_sha256", {}), ("theorems", []),
                                     ("contract_statements_sha256", "f" * 64), ("contract_witnesses", []),
                                     ("contract_equalities", []))),
                {**bound, "negative_controls": []},
                {**bound, "pure_inline_proof_neighbor": {
                    **cast("dict[str, object]", bound["pure_inline_proof_neighbor"]),
                    "runtime_projection_identical": False,
                }},
                {key: value for key, value in bound.items() if key != "pure_inline_proof_neighbor"},
                *(
                    {**bound, "pure_inline_proof_neighbor": {
                        **cast("dict[str, object]", bound["pure_inline_proof_neighbor"]), key: value,
                    }}
                    for key, value in (("rocq_verified", False), ("unit_sha256", {}), ("theorems", []))
                ),
                {**bound, "core": {key: value for key, value in core.items() if key != "runtime_projection_sha256"}},
                {**bound, "core": {**core, "proof_erasure_runtime_projection_identical": False}},
                *(
                    {**bound, "core": {**core, "runtime_projection_sha256": {**runtime_projection, name: "0" * 64}}}
                    for name in runtime_projection
                ),
                {**bound, "core": {
                    **core, "runtime_projection_sha256": {
                        name: digest for name, digest in runtime_projection.items() if name != "ComputePacketChecksum"
                    },
                }},
                {**bound, "core": {**core, "checksum_sites": []}},
                {**bound, "core": {**core, "framing_program": {**framing, "destination_minimum": 7}}},
                {**bound, "core": {**core, "framing_sites": framing_sites[:-1]}},
                {**bound, "core": {**core, "scrub_calls": []}},
                {**bound, "core": {key: value for key, value in core.items() if key != "destination_write_statements"}},
                {**bound, "core": {**core, "destination_write_statements": destination_writes[:-1]}},
                {**bound, "core": {**core, "destination_write_statements": [
                    {**destination_writes[0], "statement_hex": "00"}, *destination_writes[1:],
                ]}},
                {**bound, "core": {**core, "destination_write_statements": [
                    {**destination_writes[0], "span": [0, 1]}, *destination_writes[1:],
                ]}},
                {**bound, "core": {key: value for key, value in core.items() if key != "return_statements"}},
                {**bound, "core": {**core, "return_statements": returns[:-1]}},
                {**bound, "core": {**core, "return_statements": [returns[1], returns[0], *returns[2:]]}},
                {**bound, "core": {**core, "return_statements": [
                    {**returns[0], "statement_hex": "00"}, *returns[1:],
                ]}},
                {**bound, "core": {**core, "return_statements": [
                    {**returns[0], "span": [0, 1]}, *returns[1:],
                ]}},
                *(
                    {**bound, "core": {key: value for key, value in core.items() if key != field}}
                    for field in ("helper_bodies", "helper_call_statements")
                ),
                *(
                    {**bound, "core": {**core, field: {"CopyPacketToDst": rows["CopyPacketToDst"]}}}
                    for field, rows in (("helper_bodies", helper_bodies), ("helper_call_statements", helper_calls))
                ),
                {**bound, "core": {**core, "helper_bodies": {**helper_bodies, "CopyPacketToDst": {
                    **helper_bodies["CopyPacketToDst"], "body_hex": "00",
                }}}},
                {**bound, "core": {**core, "helper_call_statements": {**helper_calls, "ComputePacketChecksum": {
                    **helper_calls["ComputePacketChecksum"], "span": [0, 1],
                }}}},
                {**bound, "core": {key: value for key, value in core.items() if key != "validator_body"}},
                {**bound, "core": {**core, "validator_body": {**validator_body, "body_hex": ""}}},
                {**bound, "core": {**core, "validator_body": {**validator_body, "span": [0, 1]}}},
                {**bound, "core": {key: value for key, value in core.items() if key != "declaration_headers"}},
                {**bound, "core": {**core, "declaration_headers": {
                    name: row for name, row in declaration_headers.items() if name != "ValidatedPacket"
                }}},
                {**bound, "core": {**core, "declaration_headers": {
                    **declaration_headers, "PrepareAndValidatePacket": declaration_headers["CopyPacketToDst"],
                }}},
                {**bound, "core": {key: value for key, value in core.items() if key != "contract_blocks"}},
                {**bound, "core": {**core, "contract_blocks": {
                    name: block for name, block in contract_blocks.items() if name != "ComputePacketChecksum"
                }}},
                {**bound, "core": {**core, "contract_blocks": {
                    **contract_blocks, "PrepareAndValidatePacket": contract_blocks["CopyPacketToDst"],
                }}},
                *(
                    {**bound, "core": {**core, "scrub_calls": [{**scrub, field: value}]}}
                    for field, value in (("span", [7, 9]), ("target", "pkt"), ("offset", 1), ("length", 7), ("fill", 1))
                ),
                {**bound, "core": {**core, "copy_sites": []}},
                {**bound, "core": {**core, "copy_program": {**copy_program, "packet_offset": 3}}},
                {**bound, "core": {key: value for key, value in core.items() if key != "copy_program"}},
                {**bound, "core": {key: value for key, value in core.items() if key != "returned_view"}},
                *(
                    {**bound, "core": {**core, "returned_view": {**returned_view, field: value}}}
                    for field, value in (
                        ("origin", "pkt"), ("offset", 3), ("length_binding", "rawLen"),
                        ("read_only", False), ("slice_span", [10, 12]),
                    )
                ),
                {**bound, "core": {**core, "header_program": {**header, "flags_byte": 0}}},
                {**bound, "core": {**core, "length_program": {**length, "packet_offset": 3}}},
                {**bound, "core": {**core, "length_sites": []}},
                {**bound, "core": {key: value for key, value in core.items() if key != "header_sites"}},
                {**bound, "rocq": {**audit, "binding_theorems": binding_theorems[1:]}},
                {**bound, "rocq": {**audit, "binding_theorems": binding_theorems[:-1]}},
                {**bound, "rocq": {key: value for key, value in audit.items() if key != "destination_write_syntax_theorems"}},
                {**bound, "rocq": {**audit, "destination_write_syntax_theorems": []}},
                {**bound, "rocq": {key: value for key, value in audit.items() if key != "return_syntax_theorems"}},
                {**bound, "rocq": {**audit, "return_syntax_theorems": []}},
                {**bound, "rocq": {**audit, "return_syntax_theorems": destination_write_theorems}},
                {**bound, "rocq": {key: value for key, value in audit.items() if key != "helper_syntax_theorems"}},
                {**bound, "rocq": {**audit, "helper_syntax_theorems": []}},
                {**bound, "rocq": {**audit, "helper_syntax_theorems": return_theorems}},
                {**bound, "rocq": {key: value for key, value in audit.items() if key != "validator_body_syntax_theorems"}},
                {**bound, "rocq": {**audit, "validator_body_syntax_theorems": []}},
                {**bound, "rocq": {key: value for key, value in audit.items() if key != "declaration_syntax_theorems"}},
                {**bound, "rocq": {**audit, "declaration_syntax_theorems": validator_body_theorems}},
                {**bound, "rocq": {key: value for key, value in audit.items() if key != "contract_syntax_theorems"}},
                {**bound, "rocq": {**audit, "contract_syntax_theorems": contract_theorems[:1]}},
                {**bound, "rocq": {**audit, "contract_syntax_theorems": declaration_theorems}},
                {**bound, "rocq": {**audit, "binding_sha256": "b" * 64}},
                {**bound, "rocq": {
                    **audit, "unit_sha256": {name: digest for name, digest in unit_sha256.items() if name != "FirstSlice.v"},
                }},
                {**bound, "rocq": {**audit, "rocq_verified": False}},
            ):
                _expect_refusal(
                    partial(verify, replay_manifest, {**replayed, "packet_source_core": forged}),
                    "Q25at packet source-core coverage differs from replay",
                )
            omitted_source_core = {key: value for key, value in replayed.items() if key != "packet_source_core"}
            _expect_refusal(partial(verify, replay_manifest, omitted_source_core), "omits packet source-core coverage")
            ensure(all(call.kwargs == {"replay_rocq": False} for call in qualify.call_args_list),
                   "handoff verification attempted a fresh kernel replay")
            for field, changed in (
                ("example_sources", {**example_sources, examples[0]: "0" * 64}),
                ("equivalence_pairs", pairs[1:]),
                ("partial_word_operators", operators[:-1]),
                ("proof_erasure_verified", 1),
                ("negative_controls", controls[:-1]),
                ("rocq_theorems", theorems),
                ("axioms", ["unexpected_axiom"]),
            ):
                refusal = f"Q25at live_check {field}"
                _expect_refusal(partial(verify, manifest, {**baseline, field: changed}), refusal)
                omitted = {key: value for key, value in baseline.items() if key != field}
                _expect_refusal(partial(verify, manifest, omitted), refusal)
            _expect_refusal(
                partial(verify, replay_manifest, {**replayed, "rocq_theorems": theorems[:-1]}),
                "Q25at live_check rocq_theorems",
            )
            failed: dict[str, object] = {
                "ran": True, "check": "frontend-qualification", "accepted": False, "rocq_verified": False,
            }
            ensure(verify(replay_manifest, failed)["status"] == "matched", "declined frontend qualification was refused")


def _check_frontend_receipt_attachment(
    root: Path, output: Path, source: str, source_digest: str, frontend_report: dict[str, object],
    qualify_core: Callable[..., dict[str, object]],
) -> None:
    receipt = root / "qualification.json"
    bundle = root / "portable"
    tools: dict[str, dict[str, str]] = {}
    for name in ("ccomp", "simulator", "profile"):
        path = root / name
        path.write_text(name, encoding="utf-8")
        tools[name] = {"path": str(path), "sha256": file_sha256(path)}
    execution = {"files": tools, "compcert_available": True}
    lowering = {
        "source_sha256": source_digest,
        "syntax_sha256": "1" * 64,
        "gallina_sha256": "2" * 64,
        "lowered_c_sha256": hashing.sha256_bytes(b"packet C"),
    }

    def bind(_root: Path, path: Path, *, ccomp_path: Path | None = None) -> dict[str, object]:
        if path == bundle / "packet":
            ensure(ccomp_path == root / "ccomp", "portable verification did not receive the selected compiler")
            path /= "qualification.json"
        return {
            "receipt": str(path), "receipt_sha256": file_sha256(path),
            "inputs": {source: source_digest, **_assembly_inputs(root)},
            "execution_inputs": execution, "protected_component_sha256": "c" * 64, "source_proof_audit": {},
        }

    def export(path: Path, _binding: dict[str, object], target: Path) -> None:
        target.mkdir()
        shutil.copyfile(path, target / "qualification.json")

    def build() -> dict[str, object]:
        return handoff.build_handoff(
            root, output_path=output, packet_receipt_path=receipt, run_live_checks=True, replay_rocq=True,
        )

    _write_manifest(receipt, {"lowering_provenance": lowering})
    with (
        patch.object(frontend_correspondence, "qualify_frontend_correspondence", return_value=frontend_report),
        patch.object(packet_source_core, "qualify_packet_source_core", side_effect=qualify_core),
        patch.object(first_slice, "verify_bindings", side_effect=bind),
        patch.object(first_slice, "export_bundle", side_effect=export),
        patch.object(first_slice, "_execution_inputs", return_value=execution),
    ):
        manifest = build()
        verified = handoff.verify_handoff(root, output, export_bundle=bundle)
        ensure(verified["status"] == "matched", "matching packet source package was refused")
        receipt.unlink()
        consumer_ccomp = root / "ccomp"
        relocated = handoff.verify_handoff(root, bundle, ccomp_path=consumer_ccomp)
        ensure(relocated["status"] == "matched", "matching bundled packet source package was refused")

        bundled_receipt = bundle / "packet" / "qualification.json"
        for field in lowering:
            package_field = "elaboration_sha256" if field == "gallina_sha256" else field
            refusal = f"packet source-core {package_field} differs from first-slice qualification"
            changed: dict[str, object] = {"lowering_provenance": {**lowering, field: "0" * 64}}
            _write_manifest(receipt, changed)
            _expect_refusal(build, refusal)

            _write_manifest(bundled_receipt, changed)
            replay = cast("dict[str, object]", manifest["packet_replay"])
            updated = {**manifest, "packet_replay": {**replay, "receipt_sha256": file_sha256(receipt)}}
            _write_manifest(output, _resign(updated))
            _write_manifest(bundle / "handoff.json", _resign(updated))
            _expect_refusal(lambda: handoff.verify_handoff(root, output), refusal)
            _expect_refusal(
                lambda: handoff.verify_handoff(root, bundle, ccomp_path=consumer_ccomp), refusal,
            )


def _packet_foundation_coverage_binding() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-foundation-") as temporary:
        root = Path(temporary).resolve()
        output = root / "handoff.json"
        relative = "tools/toolchain/first_slice.py"
        module = root / relative
        module.parent.mkdir(parents=True)
        module.write_bytes((ROOT / relative).read_bytes())
        _pin_sources(root, "sha1", relative)
        manifest = handoff.build_handoff(root, run_live_checks=True)
        producers = cast("dict[str, dict[str, object]]", manifest["local_producers"])
        packet = producers["Q25ba"]
        baseline = cast("dict[str, object]", packet["live_check"])
        claims = sorted(handoff.Q25BA_DEPLOYED_CLAIMS)
        ensure(baseline["missing_deployed_claims"] == claims, str(baseline))

        def verify(live: dict[str, object]) -> dict[str, object]:
            packet["live_check"] = live
            _write_manifest(output, _resign(manifest))
            return handoff.verify_handoff(root, output)

        ensure(verify(baseline)["status"] == "matched", "packet foundation inventory was refused")
        for field, changed in (
            ("carrier_laws_count", len(first_slice.EXPECTED_LAWS) + 1),
            ("missing_deployed_claims", claims[1:]),
        ):
            refusal = f"Q25ba live_check {field} differs from the foundation inventory"
            _expect_refusal(partial(verify, {**baseline, field: changed}), refusal)
            omitted = {key: value for key, value in baseline.items() if key != field}
            _expect_refusal(partial(verify, omitted), refusal)
        for field in ("proof_replayed", "compcert_available"):
            _expect_refusal(
                partial(verify, {**baseline, field: True}), "Q25ba live_check has unexpected foundation inventory fields",
            )


def _graded_core_replay_modes() -> None:
    spec = handoff._PRODUCER_SPEC_BY_ITEM["Q25fd"]
    for replay in (False, True):
        audit: dict[str, object] = {"replayed": replay}
        if replay:
            audit.update(print_assumptions_axioms=[], rocqchk_axioms=[])
        controls = {
            "missing_carrier_refused": True,
            "altered_carrier_refused": True,
            "rocq_missing_carrier_refused": replay,
            "seeded_controls_verified": replay,
        }
        report = {"unit": "graded_core_closure", "negative_controls": controls, "rocq_replay": audit}
        with patch.object(graded_core_closure, "qualify_graded_core_closure", return_value=report) as qualify:
            result = handoff._run_producer_live_check(spec, ROOT, ccomp_path=None, replay_rocq=replay)
            qualify.assert_called_once_with(ROOT, replay_rocq=replay)
            ensure(result["accepted"] is True and result["rocq_replayed"] is replay, str(result))
            audit["replayed"] = not replay
            mismatch = handoff._run_producer_live_check(spec, ROOT, ccomp_path=None, replay_rocq=replay)
            ensure(mismatch["accepted"] is False, "graded core accepted a different replay mode")
            if replay:
                audit.update(replayed=True, rocqchk_axioms=["unexpected"])
                unclean = handoff._run_producer_live_check(spec, ROOT, ccomp_path=None, replay_rocq=True)
                ensure(unclean["accepted"] is False, "graded core accepted an unclean audit")


def _opaque_loan_replay_modes() -> None:
    spec = handoff._PRODUCER_SPEC_BY_ITEM["Q25fg"]
    skipped: dict[str, object] = {"replayed": False, "zero_axioms": None, "reported_axioms": None}
    audited: dict[str, object] = {"replayed": True, "zero_axioms": True, "reported_axioms": []}

    def check(replay: bool, trial: dict[str, object], client: dict[str, object], *, accepted: bool,
              override: dict[str, object] | None = None) -> None:
        report = {
            "schema": 2,
            "trial": "Q25fg",
            "production_admission": False,
            "decision": "fixture-comparison",
            "rocq_replay": {"kernel_profile_ok": True, **trial},
            "package_trial": {"rocq_package_audit": client},
            "paired_packages": {"baseline": client, "candidate": client, "comparison_passed": True, **(override or {})},
        }
        with patch.object(handoff, "_call_attr", return_value=report):
            result = handoff._run_producer_live_check(spec, ROOT, ccomp_path=None, replay_rocq=replay)
        ensure(result["accepted"] is accepted and result["rocq_replayed"] is (accepted and replay), str(result))

    for replay, expected, wrong in ((False, skipped, audited), (True, audited, skipped)):
        check(replay, expected, expected, accepted=True)
        check(replay, {**expected, "kernel_profile_ok": False}, expected, accepted=False)
        for mismatch in ({"baseline": wrong}, {"candidate": {}}, {"comparison_passed": False}):
            check(replay, expected, expected, accepted=False, override=dict(mismatch))
        for invalid in (wrong, {}, {**expected, "zero_axioms": not replay}, {**expected, "reported_axioms": ["A"]}):
            check(replay, invalid, expected, accepted=False)
            check(replay, expected, invalid, accepted=False)


def _live_checks_handoff() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-live-") as temporary:
        out_path = Path(temporary) / "freehold-handoff-live.json"
        manifest = handoff.build_handoff(
            ROOT,
            output_path=out_path,
            run_live_checks=True,
            replay_rocq=False,
        )
        producers = cast("dict[str, dict[str, object]]", manifest["local_producers"])
        for item in (
            "Q25ap",
            "Q25as",
            "Q25at",
            "Q25au",
            "Q25av",
            "Q25aw",
            "Q25ay",
            "Q25az",
            "Q25bb",
            "Q25bf",
            "Q25bg",
            "Q25bh",
            "Q25bi",
            "Q25bj",
            "Q25bl",
            "Q25bp",
            "Q25bs",
            "Q25bx",
            "Q25cd",
            "Q25cg",
            "Q25cq",
            "Q25cx",
            "Q25cy",
            "Q25dd",
            "Q25dt",
            "Q25ek",
            "Q25ep",
            "Q25eq",
            "Q25fd",
            "Q25fe",
            "Q25fg",
            "Q25fp",
        ):
            live = cast("dict[str, object] | None", producers[item]["live_check"])
            ensure(
                live is not None and live.get("ran") is True and live.get("accepted") is True,
                f"expected live_check accepted=True for {item}, got {live!r}",
            )
        effects_live = cast("dict[str, object]", producers["Q25em"]["live_check"])
        ensure(effects_live["ran"] is True and effects_live["accepted"] is False, str(effects_live))
        effects_live["accepted"] = True
        _write_manifest(out_path, _resign(manifest))
        _expect_refusal(
            lambda: handoff.verify_handoff(ROOT, out_path),
            "release effect qualification requires Rocq replay",
        )
        effects_live["accepted"] = False
        _write_manifest(out_path, _resign(manifest))
        core_live = cast("dict[str, object]", producers["Q25as"]["live_check"])
        frontend_live = cast("dict[str, object]", producers["Q25at"]["live_check"])
        ensure(core_live["check"] == "packet-core-model" and core_live["rocq_verified"] is False, str(core_live))
        ensure(bool(core_live["positive_cases"]) and bool(core_live["negative_controls"]), str(core_live))
        ensure(frontend_live["check"] == "frontend-qualification" and frontend_live["rocq_verified"] is False,
               str(frontend_live))
        q25ba_live = cast("dict[str, object] | None", producers["Q25ba"]["live_check"])
        ensure(
            q25ba_live is not None and q25ba_live.get("ran") is True and q25ba_live.get("accepted") is False,
            f"Q25ba live_check must remain accepted=False, got {q25ba_live!r}",
        )
        ensure(
            q25ba_live is not None and q25ba_live.get("check") == "foundation-inventory",
            f"Q25ba live check should identify its foundation inventory, got {q25ba_live!r}",
        )
        verified = handoff.verify_handoff(ROOT, out_path)
        ensure(verified["status"] == "matched", f"live-check manifest verification failed: {verified!r}")
        ensure(verified["packet_source_core"] == frontend_live["packet_source_core"],
               "live handoff verification omitted the packet source-core evidence")
        ensure(verified["copy_service_source_laws"] == producers["Q25bb"]["live_check"],
               "live handoff verification omitted the copy-service source laws")

        for item, live in (("Q25as", core_live), ("Q25at", frontend_live)):
            live["rocq_verified"] = True
            _write_manifest(out_path, _resign(manifest))
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, out_path),
                f"{item} has inconsistent Rocq replay status",
            )
            live["rocq_verified"] = False

        cast("dict[str, object]", q25ba_live)["accepted"] = True
        _write_manifest(out_path, _resign(manifest))
        _expect_refusal(
            lambda: handoff.verify_handoff(ROOT, out_path),
            "Q25ba live_check asserts pending packet acceptance",
        )


def _live_frontend_refusal() -> None:
    spec = next(spec for spec in handoff.PRODUCER_SPECS if spec.item == "Q25at")
    ccomp = Path("ccomp")
    report = {"accepted": False, "rocq_verified": False}
    with patch.object(frontend_correspondence, "qualify_frontend_correspondence", return_value=report) as qualify:
        live = handoff._run_producer_live_check(spec, ROOT, ccomp_path=ccomp, replay_rocq=True)
    qualify.assert_called_once_with(ROOT, ccomp_path=ccomp, replay_rocq=True)
    ensure(live["accepted"] is False and live["rocq_verified"] is False, str(live))


@patch("toolchain.env.typed_ccomp_flag", new=lambda: "-ftest-typed")
def _portable_handoff_bundle() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-q25ar-bundle-") as temporary:
        workspace = Path(temporary).resolve()
        producer = workspace / "producer"
        consumer = workspace / "consumer"
        producer.mkdir()
        consumer.mkdir()
        receipt = producer / "qualification.json"
        receipt.write_bytes(b"packet qualification")
        receipt_digest = hashlib.sha256(receipt.read_bytes()).hexdigest()
        tools: dict[str, dict[str, str]] = {}
        local_files: dict[str, dict[str, str]] = {}
        for name in ("ccomp", "simulator", "profile"):
            raw = name.encode("ascii")
            digest = hashlib.sha256(raw).hexdigest()
            path = producer / name
            path.write_bytes(raw)
            tools[name] = {"path": str(path), "sha256": digest}
            local_path = consumer / name
            local_path.write_bytes(raw)
            local_files[name] = {"path": str(local_path), "sha256": digest}
        local_ccomp = consumer / "ccomp"
        source = "examples/first_slice.hf"
        source_digest = hashlib.sha256((ROOT / source).read_bytes()).hexdigest()
        component = producer / "packet_component.c"
        component_digest = _write_packet_subject(component)
        execution = {"files": tools, "compcert_available": True, "python_version": "3.15"}
        local_execution = {"files": local_files, "compcert_available": True, "python_version": "3.15"}
        proof_audit = {
            "assumption_exports_count": 84,
            "statements_sha256": "a" * 64,
            "solver_trusted_count": 0,
            first_slice.PACKET_SOURCE_PROOF.unit: {
                "theorems": list(first_slice.PACKET_SOURCE_PROOF.theorems), "statements_sha256": "b" * 64,
            },
        }
        binding: dict[str, object] = {
            "schema": 1,
            "scope": "holdfast-first-slice-binding-check",
            "status": "matched",
            "receipt": str(receipt),
            "receipt_sha256": receipt_digest,
            "proof_replayed": False,
            "source_proof_audit": proof_audit,
            "artifact_accepted": False,
            "production_admission": False,
            "missing_deployed_evidence": first_slice._unqualified_deployed_claims(),
            "inputs": {source: source_digest, **_assembly_inputs(ROOT)},
            "execution_inputs": execution,
            "protected_component_sha256": component_digest,
        }

        entry_path = producer / "report.json"
        compiler = producer / "compiler"
        compiler.mkdir()
        component_stream = f"{packet_protected.RAW}:\naddi zero, zero, 0\nret\n"
        component_assembly = compiler / "packet_component.s"
        component_assembly.write_bytes(component_stream.encode("utf-8"))
        cases = {
            case: _write_protected_case(producer, case, component_stream, tools)
            for case in packet_protected.CASES
        }
        entry_report: dict[str, object] = {
            "scope": packet_protected.REPORT_SCOPE,
            "producer_revision": handoff._git_revision(ROOT),
            "source_sha256": source_digest,
            "component_sha256": component_digest,
            "directory": str(producer),
            "producers": {"ccomp": tools["ccomp"], "simulator": tools["simulator"], "configuration": tools["profile"]},
            "preprocessed_sha256": _write_packet_subject(compiler / "packet_component.i"),
            "compiler_processes": _write_compiler_processes(producer, tools["ccomp"]["path"]),
            "component_assembly_sha256": file_sha256(component_assembly),
            "cases": cases,
            "execution_scope": packet_protected._execution_scope(
                {case: cast("str", details["elf_sha256"]) for case, details in cases.items()},
                validation="simulator-observed",
            ),
        }
        _write_manifest(entry_path, entry_report)

        output = producer / "handoff.json"
        bundle_dir = workspace / "handoff-bundle"
        receipt_bytes = receipt.read_bytes()

        def fake_verify_bindings(_root: Path, target: Path, *, ccomp_path: Path | None = None) -> dict[str, object]:
            if target == bundle_dir / "packet":
                ensure(ccomp_path == local_ccomp, f"expected consumer ccomp {local_ccomp}, got {ccomp_path}")
            return binding

        def fake_export_bundle(_src: Path, _binding: dict[str, object], dest: Path) -> None:
            (dest / "artifacts").mkdir(parents=True, exist_ok=True)
            (dest / "artifacts" / "FirstSlice.v").write_bytes(b"module FirstSlice.\n")
            (dest / "qualification.json").write_bytes(receipt_bytes)

        with (
            patch.object(first_slice, "verify_bindings", side_effect=fake_verify_bindings),
            patch.object(first_slice, "export_bundle", side_effect=fake_export_bundle),
            patch.object(first_slice, "_execution_inputs", return_value=local_execution),
            ExitStack() as refusals,
        ):
            attached = handoff.build_handoff(
                ROOT, output_path=output, packet_receipt_path=receipt, protected_entry_path=entry_path,
            )
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, output, ccomp_path=local_ccomp),
                "portable handoff bundle",
            )
            handoff.verify_handoff(ROOT, output, export_bundle=bundle_dir)
            ensure(
                (bundle_dir / "handoff.json").is_file()
                and (bundle_dir / "packet" / "qualification.json").is_file()
                and (bundle_dir / "protected" / "report.json").is_file(),
                "exported handoff bundle omitted required files",
            )
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, output, export_bundle=bundle_dir),
                "already exists",
            )
            _expect_refusal(
                lambda: handoff.verify_handoff(
                    ROOT, bundle_dir, export_bundle=workspace / "reexport",
                ),
                "original producer manifest",
            )

            no_packet = producer / "no_packet.json"
            _write_manifest(no_packet, _resign({**attached, "packet_replay": None}))
            _expect_refusal(
                lambda: handoff.verify_handoff(
                    ROOT, no_packet, export_bundle=workspace / "no_packet_bundle",
                ),
                "compiler-backed packet receipt",
            )

            # Remove the producer workspace so verification relies solely on the portable bundle.
            shutil.rmtree(producer)

            relocated = handoff.verify_handoff(ROOT, bundle_dir, ccomp_path=local_ccomp)
            ensure(
                relocated["status"] == "matched"
                and relocated["artifact_accepted"] is False
                and relocated["protected_entry"] == attached["protected_entry"],
                f"portable handoff verification failed: {relocated!r}",
            )
            scope = cast("dict[str, object]", relocated["protected_entry_scope"])
            ensure(scope["validation"] == "retained-trace-replay", f"unexpected scope: {scope!r}")

            refusals.enter_context(_unchanged_sources(ROOT))
            compile_log = bundle_dir / "protected/compiler/packet_component.compile.log"
            original_log = compile_log.read_bytes()
            compile_log.write_bytes(b"other compiler output")
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, bundle_dir, ccomp_path=local_ccomp),
                "packet_component.compile.log",
            )
            compile_log.write_bytes(original_log)

            # Tampering local tool bytes, bundled ELF, bundled report, or bundled manifest must fail.
            local_ccomp.write_bytes(b"tampered-ccomp")
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, bundle_dir, ccomp_path=local_ccomp),
                "SHA-256 changed",
            )
            local_ccomp.write_bytes(b"ccomp")

            short_elf = bundle_dir / "protected" / "short.elf"
            original_elf = short_elf.read_bytes()
            short_elf.write_bytes(b"tampered elf")
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, bundle_dir, ccomp_path=local_ccomp),
                "short.elf",
            )
            short_elf.write_bytes(original_elf)

            bundled_report = bundle_dir / "protected" / "report.json"
            original_report = bundled_report.read_bytes()
            bundled_report.write_bytes(original_report + b" ")
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, bundle_dir, ccomp_path=local_ccomp),
                "report identity changed",
            )
            bundled_report.write_bytes(original_report)

            bundled_manifest = bundle_dir / "handoff.json"
            parsed_manifest = cast("dict[str, object]", json.loads(bundled_manifest.read_bytes()))
            parsed_manifest["manifest_sha256"] = "0" * 64
            bundled_manifest.write_text(json.dumps(parsed_manifest), encoding="utf-8")
            _expect_refusal(
                lambda: handoff.verify_handoff(ROOT, bundle_dir, ccomp_path=local_ccomp),
                "manifest_sha256",
            )


def cases() -> list[Case]:
    return [
        Case("Q25ar packet core live coverage binding", _packet_core_coverage_binding),
        Case("Q25ar copy-service source-law live coverage binding", _copy_service_coverage_binding),
        Case("Q25ar packet entry bridge live coverage binding", _entry_bridge_coverage_binding),
        Case("Q25ar packet entry uses and binds the selected target tools", _entry_target_tools),
        Case("Q25ar frontend live coverage binding", _frontend_coverage_binding),
        Case("Q25ar packet foundation inventory live coverage binding", _packet_foundation_coverage_binding),
        Case("Q25ar graded core handoff checks the selected replay mode", _graded_core_replay_modes),
        Case("Q25ar opaque loan package and model replay modes agree", _opaque_loan_replay_modes),
        Case(
            "Q25ar FreeHold handoff manifest generation and clean round-trip",
            _manifest_generation_and_roundtrip,
        ),
        Case(
            "Q25ar FreeHold handoff requires the committed bytes of its source revision",
            _source_closure_requires_committed_bytes,
        ),
        Case(
            "Q25ar FreeHold producer census requires committed module and sibling identities",
            _producer_census_requires_committed_modules,
        ),
        Case(
            "Q25ar FreeHold optional tool identity bindings and tampering refusals",
            _optional_target_tool_bindings,
        ),
        Case(
            "Q25ar FreeHold handoff binds and rechecks a compiler-backed packet receipt",
            _packet_receipt_bindings,
        ),
        Case(
            "Q25ar FreeHold portable handoff bundle export and verification",
            _portable_handoff_bundle,
        ),
        Case(
            "Q25ar FreeHold handoff adversarial claim, blocker, and digest refusals",
            _adversarial_refusals,
        ),
        Case(
            "Q25ar FreeHold handoff propagates the live frontend qualification verdict",
            _live_frontend_refusal,
        ),
        Case(
            "Q25ar FreeHold handoff live producer checks without Rocq replay",
            _live_checks_handoff,
            lane="toolchain",
        ),
    ]
