# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25ap/Q25aq protected packet entry exclusion, 10-case guard matrix, and scalar profile."""

from __future__ import annotations

import io
import tempfile
from contextlib import redirect_stdout
from hashlib import sha256
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_packet_protected import BOUND_CHECK, GUARD, REFUSAL, SYMBOLS, _trace
from toolchain import (
    commit_trace,
    first_slice,
    packet_entry_audit,
    packet_protected,
    rocq_cache,
    solver_ledger,
)
from toolchain import compiler_diff as cd

INDEPENDENT_CASES = True
ROOT = TOOLS.parent

EXPECTED_CASE_NAMES = (
    "short",
    "overlap",
    "untagged_arena",
    "sealed_packet",
    "shifted_cursor",
    "misaligned_base",
    "truncated_packet",
    "truncated_result",
    "writable_packet_perm",
    "overlapping_arg_objects",
)


def _rocq_packet_entry_exclusion_case() -> None:
    rocq_text = packet_entry_audit.PACKET_ENTRY_EXCLUSION_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_text)
    ensure(not solver_ledger.ledger(rocq_text), "packet_entry_exclusion.v must declare zero axioms")
    ensure(
        len(packet_entry_audit.PACKET_ENTRY_EXCLUSION_THEOREMS) == 9,
        f"expected 9 Rocq theorems, got {len(packet_entry_audit.PACKET_ENTRY_EXCLUSION_THEOREMS)}",
    )
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("packet_entry_exclusion.v", rocq_text.encode("utf-8"))],
        audit_imports=("packet_entry_exclusion",),
        theorem_refs=[
            f"PacketEntryExclusion.{name}" for name in packet_entry_audit.PACKET_ENTRY_EXCLUSION_THEOREMS
        ],
        module_name="PacketEntryExclusion",
        audit_filename="AuditPacketEntryExclusionTest.v",
        prefix="holdfast-packet-entry-test-rocq-",
    )
    ensure(axioms == [], f"expected 0 axioms under rocqchk, got {axioms!r}")


def _entry_bridge_proof_audit_case() -> None:
    expected_theorems = [
        "guard_reach_raw_establishes_entry",
        "guard_reach_raw_metadata_and_backing",
        "missing_packet_initialization_not_established",
        "arena_address_bound_not_established",
        "valid_short_guard_enters_layout",
        "guard_without_metadata_does_not_establish_entry",
    ]
    expected_units = ("packet_entry_exclusion.v", "packet_span_layout.v", "packet_entry_bridge.v")
    expected_premises = [
        "decoded_tag_seal_and_permissions",
        "36_bit_address_bounds",
        "initialized_descriptor_fields",
        "represented_destination_and_packet_spans",
    ]
    offline = packet_entry_audit.entry_bridge_proof_audit(ROOT, replay_rocq=False)
    ensure(offline == {
        "rocq_verified": False,
        "axioms": [],
        "theorems": expected_theorems,
        "unit_sha256": {name: sha256((TOOLS / "rocq" / name).read_bytes()).hexdigest() for name in expected_units},
        "premises": expected_premises,
        "store_history": {
            "theorems": [
                "decoded_descriptor_valid", "caller_stores_establish_entry",
                "short_caller_stores_enter_layout", "invalid_caller_stores_refused",
            ],
            "premises": [
                "decoded_tag_seal_and_permissions", "36_bit_address_bounds",
                "exact_pre_entry_store_history", "successful_destination_and_packet_decoding",
            ],
        },
        "deployed_claims_closed": False,
    }, f"abstract guard-to-layout inventory changed: {offline!r}")
    replayed = packet_entry_audit.entry_bridge_proof_audit(ROOT, replay_rocq=True)
    ensure(replayed == {**offline, "rocq_verified": True}, f"bridge replay mismatch: {replayed!r}")
    with tempfile.TemporaryDirectory(prefix="holdfast-entry-bridge-test-") as tmp:
        root = Path(tmp)
        proof_dir = root / "tools" / "rocq"
        proof_dir.mkdir(parents=True)
        for name in expected_units:
            (proof_dir / name).write_bytes((TOOLS / "rocq" / name).read_bytes())
        ensure(packet_entry_audit.entry_bridge_proof_audit(root, replay_rocq=False) == offline,
               "relocated proof closure must bind the same evidence")
        bridge = proof_dir / "packet_entry_bridge.v"
        original = bridge.read_bytes()
        bridge.write_bytes(original + b"\n(* changed bytes *)\n")
        changed = packet_entry_audit.entry_bridge_proof_audit(root, replay_rocq=False)
        ensure(changed["unit_sha256"] != offline["unit_sha256"], "changed proof bytes must change identity")
        bridge.write_bytes(original + b"\nAxiom fake_bridge : False.\n")
        with raises(ValueError, msg="proof source with an axiom must refuse"):
            packet_entry_audit.entry_bridge_proof_audit(root, replay_rocq=False)


def _adversarial_guard_matrix_and_elf_case() -> None:
    names = tuple(case.name for case in packet_entry_audit.ADVERSARIAL_CASES)
    ensure(names == EXPECTED_CASE_NAMES, f"unexpected 10-case matrix names: {names!r}")
    raw_stream = packet_entry_audit.raw_stub_assembly(export_raw_entry=False)

    with tempfile.TemporaryDirectory(prefix="holdfast-entry-matrix-") as tmp:
        workdir = Path(tmp)
        for case in packet_entry_audit.ADVERSARIAL_CASES:
            stream = packet_entry_audit.build_case_assembly(case.name, export_guard=True) + raw_stream
            labels: dict[str, tuple[str, int]] = {}
            elf_bytes = packet_entry_audit.assemble_protected_elf(
                stream, case.name, workdir / f"{case.name}.elf", labels=labels,
            )
            packet_protected.verify_guard_elf(elf_bytes, labels)
            symtab = packet_entry_audit.audit_raw_entry_exclusion(elf_bytes)
            ensure(symtab["guard_bind"] == "STB_GLOBAL", f"{case.name}: GUARD must be STB_GLOBAL")
            ensure(symtab["raw_bind"] == "STB_LOCAL", f"{case.name}: RAW must be STB_LOCAL")
            words = packet_entry_audit.check_scalar_profile(elf_bytes)
            ensure(words > 0, f"{case.name}: expected non-empty executable text")

    report = packet_entry_audit.audit_packet_entry(ROOT, replay_rocq=False)
    ensure(report["production_admission"] is False, "production_admission must remain False")
    ensure(isinstance(report["sail_executed"], bool), "sail_executed must be bool")
    cases = cast("dict[str, dict[str, object]]", report["cases"])
    ensure(tuple(cases) == EXPECTED_CASE_NAMES, f"missing cases in report: {tuple(cases)!r}")
    blockers = cast("dict[str, str]", report["open_blockers"])
    for key in ("deployed_installation", "Q35*", "Q39", "Q25am", "Q25an", "Q25ao", "Q25ap", "Q25aq"):
        ensure(key in blockers, f"open_blockers missing {key!r}")


def _refusal_trace_case() -> None:
    trace = _trace("truncated")
    verify = packet_entry_audit.verify_refusal_trace
    observed = verify("truncated_packet", trace, SYMBOLS)
    ensure(observed["guard_steps_executed"] == 62, "the packet length comparison must cause refusal")

    def instruction_at(pc: int) -> int:
        return next(i for i, record in enumerate(trace) if record.startswith(f"I {pc:016X} "))

    length = instruction_at(BOUND_CHECK - 8) + 1
    expected = instruction_at(BOUND_CHECK - 4) + 1
    branch = instruction_at(BOUND_CHECK)
    refusal = instruction_at(REFUSAL)
    for name, changed, reason in (
        ("truncated_result", trace, "unexpected scalar effects"),
        ("sealed_packet", trace, "unexpected scalar effects"),
        ("truncated_packet", [*trace[:length], "X 5 0 0000000000000028", *trace[length + 1:]],
         "unexpected scalar effects"),
        ("truncated_packet", [*trace[:expected], *trace[expected + 1:]], "unexpected scalar effects"),
        ("truncated_packet", [*trace[:branch], *trace[refusal:]], "unexpected guard or refusal instruction"),
        ("truncated_packet", [*trace[:instruction_at(GUARD + 8)], *trace[refusal:]],
         "unexpected guard or refusal instruction"),
        ("truncated_packet", [*trace[:refusal + 1], "X 5 0 0000000000000020", *trace[refusal + 1:]],
         "unexpected scalar effects"),
        ("short", trace, "expected a malformed-capability case"),
    ):
        with raises(ValueError, msg=f"{name}: misattributed refusal accepted") as failure:
            verify(name, changed, SYMBOLS)
        ensure(reason in str(failure.exception), f"{name}: unexpected refusal reason: {failure.exception}")


def _raw_entry_export_refusal_case() -> None:
    good_stream = (
        packet_entry_audit.build_case_assembly("short", export_guard=True)
        + packet_entry_audit.raw_stub_assembly(export_raw_entry=False)
    )
    bad_stream = (
        packet_entry_audit.build_case_assembly("short", export_guard=True)
        + packet_entry_audit.raw_stub_assembly(export_raw_entry=True)
    )
    with tempfile.TemporaryDirectory(prefix="holdfast-raw-excl-") as tmp:
        workdir = Path(tmp)
        good_elf = packet_entry_audit.assemble_protected_elf(good_stream, "good", workdir / "good.elf")
        symtab = packet_entry_audit.audit_raw_entry_exclusion(good_elf)
        ensure(symtab["guard_bind"] == "STB_GLOBAL" and symtab["raw_bind"] == "STB_LOCAL", f"bad symtab: {symtab!r}")

        bad_elf = packet_entry_audit.assemble_protected_elf(bad_stream, "bad", workdir / "bad.elf")
        with raises(ValueError, msg="exported RAW (.globl) must be refused") as failure:
            packet_entry_audit.audit_raw_entry_exclusion(bad_elf)
        ensure("raw_entry_exported" in str(failure.exception), f"unexpected refusal: {failure.exception}")
        inline = good_stream + f"another_label: .GLOBAL {packet_protected.RAW}\n"
        exported, _ = packet_entry_audit.assemble_protected_bytes(inline, "inline_export")
        with raises(ValueError, msg="exported RAW after an inline label must be refused"):
            packet_entry_audit.audit_raw_entry_exclusion(exported)

        # The ordinary harness exports all symbols, which must also refuse.
        all_global_elf = workdir / "all_global.elf"
        refusals, _ = cd.assemble(good_stream, "all_global", all_global_elf)
        ensure(not refusals, f"assembly failed: {refusals}")
        with raises(ValueError, msg="all-global ELF must be refused") as global_failure:
            packet_entry_audit.audit_raw_entry_exclusion(all_global_elf.read_bytes())
        ensure("raw_entry_exported" in str(global_failure.exception), f"unexpected refusal: {global_failure.exception}")

        # localize_component_exports strips .globl directives while keeping instructions/labels intact.
        unlocalized_comp = (
            ".text\n"
            f".globl {packet_protected.RAW}, helper_fn\n"
            f"{packet_protected.RAW}:\n"
            "sw zero, 0(c11)\n"
            "li t0, 1\n"
            "sw t0, 4(c11)\n"
            "ret\n"
        )
        localized_comp, stripped = packet_entry_audit.localize_component_exports(unlocalized_comp)
        ensure(stripped == (packet_protected.RAW, "helper_fn"), f"unexpected stripped symbols: {stripped!r}")
        ensure(".globl" not in localized_comp, "localize_component_exports left .globl behind")
        ensure(f"{packet_protected.RAW}:" in localized_comp and "sw t0, 4(c11)" in localized_comp,
               "localize_component_exports dropped body lines")
        unlocalized_elf = packet_entry_audit.assemble_protected_elf(
            packet_entry_audit.build_case_assembly("short", export_guard=True) + unlocalized_comp,
            "unlocalized_comp",
            workdir / "unlocalized_comp.elf",
        )
        with raises(ValueError, msg="unlocalized compiled component must refuse") as comp_failure:
            packet_entry_audit.audit_raw_entry_exclusion(unlocalized_elf)
        ensure("raw_entry_exported" in str(comp_failure.exception), f"unexpected refusal: {comp_failure.exception}")
        localized_elf = packet_entry_audit.assemble_protected_elf(
            packet_entry_audit.build_case_assembly("short", export_guard=True) + localized_comp,
            "localized_comp",
            workdir / "localized_comp.elf",
        )
        loc_symtab = packet_entry_audit.audit_raw_entry_exclusion(localized_elf)
        ensure(loc_symtab["guard_bind"] == "STB_GLOBAL" and loc_symtab["raw_bind"] == "STB_LOCAL",
               f"bad localized symtab: {loc_symtab!r}")


def _cold_branch_scalar_profile_case() -> None:
    stream = (
        packet_entry_audit.build_case_assembly("short", export_guard=True)
        + packet_entry_audit.raw_stub_assembly(export_raw_entry=False)
    )
    with tempfile.TemporaryDirectory(prefix="holdfast-cold-branch-") as tmp:
        labels: dict[str, tuple[str, int]] = {}
        elf_bytes = packet_entry_audit.assemble_protected_elf(
            stream, "short_cold", Path(tmp) / "short_cold.elf", labels=labels,
        )
        packet_entry_audit.check_scalar_profile(elf_bytes)
        mutated, refuse_pc = packet_entry_audit.patch_cold_branch_word(
            elf_bytes, labels, first_slice.SCALAR_COLD_BRANCH_WORD,
        )
        with raises(ValueError, msg="cold-branch 0x022180D7 must be rejected by scalar profile") as failure:
            packet_entry_audit.check_scalar_profile(mutated)
        msg = str(failure.exception)
        ensure(f"{refuse_pc:#x}" in msg, f"missing exact PC {refuse_pc:#x} in error: {msg}")
        ensure("0x022180d7" in msg, f"missing 0x022180d7 encoding in error: {msg}")


def _cold_branch_trace_collision() -> None:
    trace = _trace("short")
    fingerprint = sha256("\n".join(trace).encode()).hexdigest()[:16]
    ensure(commit_trace.digest(trace) == fingerprint, "FreeHold trace fingerprint changed")
    process = {"returncode": 0}
    changed = [*trace[:-1], "T 0 1"]
    with (
        patch.object(first_slice, "_resolve_ccomp", return_value=None),
        patch.object(packet_entry_audit, "_resolve_sail", return_value=(Path(__file__), Path(__file__))),
        patch.object(packet_entry_audit, "ADVERSARIAL_CASES", packet_entry_audit.ADVERSARIAL_CASES[:1]),
        patch.object(packet_entry_audit, "_run_sail_case", side_effect=[(trace, process), (changed, process)]),
        patch.object(packet_protected, "observe", return_value={}),
        patch.object(commit_trace, "digest", return_value=fingerprint),
        raises(ValueError, msg="a matching fingerprint hid a changed cold-branch trace") as failure,
    ):
        packet_entry_audit.audit_packet_entry(ROOT, replay_rocq=False)
    ensure("altered the passing Sail execution trace" in str(failure.exception), f"wrong refusal: {failure.exception}")


def _end_to_end_audit_with_rocq_and_sail_case() -> None:
    report = packet_entry_audit.audit_packet_entry(ROOT, replay_rocq=True)
    ensure(report["rocq_verified"] is True, "expected rocq_verified=True")
    ensure(report["axioms"] == [], f"expected 0 axioms, got {report['axioms']!r}")
    ensure(report["production_admission"] is False, "expected production_admission=False")
    bridge = cast("dict[str, object]", report["entry_bridge"])
    ensure(bridge == packet_entry_audit.entry_bridge_proof_audit(ROOT, replay_rocq=True),
           "end-to-end entry report must bind the checked abstract bridge")
    ensure(
        tuple(cast("list[str]", report["theorems"])) == packet_entry_audit.PACKET_ENTRY_EXCLUSION_THEOREMS,
        "theorem list mismatch",
    )

    raw_excl = cast("dict[str, object]", report["raw_entry_exclusion"])
    neg_ctrl = cast("dict[str, object]", raw_excl["negative_control"])
    ensure(neg_ctrl.get("refused") is True, f"raw_entry_exclusion negative control failed: {neg_ctrl!r}")
    ensure("raw_entry_exported" in str(neg_ctrl.get("reason")), f"missing raw_entry_exported: {neg_ctrl!r}")

    cold = cast("dict[str, object]", report["cold_branch_control"])
    ensure(cold.get("scanner_refused") is True, "cold_branch_control must refuse")
    ensure(cold.get("word_hex") == "0x022180d7", f"unexpected cold word: {cold!r}")
    ensure(
        str(cold["pc_hex"]) in str(cold["scanner_error"]) and "0x022180d7" in str(cold["scanner_error"]),
        f"cold branch error omitted PC/word: {cold!r}",
    )

    cases = cast("dict[str, dict[str, object]]", report["cases"])
    if report["sail_executed"]:
        ensure(cold.get("sail_passing_trace_matches") is True, "cold branch altered passing Sail trace")
        for case in packet_entry_audit.ADVERSARIAL_CASES:
            sail = cast("dict[str, object]", cases[case.name]["sail"])
            observed = cast("dict[str, object]", sail["observed"])
            ensure(sail["returncode"] == 0, f"{case.name}: expected Sail process returncode 0")
            ensure(observed["guard_memory_events"] == 0, f"{case.name}: guard touched memory")
            if case.expect_raw:
                ensure(observed["outcome"] == "FramingShort", f"{case.name}: expected FramingShort")
                ensure(isinstance(observed["body_pc"], int), f"{case.name}: expected body_pc")
                ensure(observed["refusal_pc"] is None, f"{case.name}: unexpected refusal_pc")
            else:
                ensure(observed["raw_reached"] is False, f"{case.name}: must not reach RAW")
                ensure(observed["return_code"] == 1, f"{case.name}: expected refusal return code 1")
                ensure(isinstance(observed["refusal_pc"], int), f"{case.name}: expected refusal_pc")
                counts = {
                    "untagged_arena": 2, "sealed_packet": 54, "shifted_cursor": 57, "misaligned_base": 59,
                    "truncated_packet": 62, "truncated_result": 28, "writable_packet_perm": 65,
                    "overlapping_arg_objects": 66,
                }
                ensure(observed["guard_steps_executed"] == counts[case.name],
                       f"{case.name}: wrong guard branch caused refusal")

    stdout = io.StringIO()
    with redirect_stdout(stdout):
        rc = packet_entry_audit.main(["--no-rocq"])
    ensure(rc == 0, f"main(['--no-rocq']) returned {rc}")
    ensure('"production_admission": false' in stdout.getvalue(), "CLI output omitted production_admission: false")


def _ccomp_backed_audit_case() -> None:
    ccomp = first_slice.default_freehold_ccomp()
    if ccomp is None:
        return
    report = packet_entry_audit.audit_packet_entry(ROOT, ccomp_path=ccomp, replay_rocq=False)
    ensure(report["ccomp_used"] is True, f"expected ccomp_used=True, got {report['ccomp_used']!r}")
    ensure(report["production_admission"] is False, "production_admission must remain False")
    raw_excl = cast("dict[str, object]", report["raw_entry_exclusion"])
    ensure(raw_excl["guard_binding"] == "STB_GLOBAL", f"unexpected guard_binding: {raw_excl!r}")
    ensure(raw_excl["raw_binding"] == "STB_LOCAL", f"unexpected raw_binding: {raw_excl!r}")
    cold = cast("dict[str, object]", report["cold_branch_control"])
    ensure(cold["scanner_refused"] is True, f"cold branch not refused: {cold!r}")
    if report["sail_executed"]:
        ensure(cold["sail_passing_trace_matches"] is True, f"cold branch trace mismatch: {cold!r}")
        cases = cast("dict[str, dict[str, object]]", report["cases"])
        for case in packet_entry_audit.ADVERSARIAL_CASES:
            sail = cast("dict[str, object]", cases[case.name]["sail"])
            observed = cast("dict[str, object]", sail["observed"])
            ensure(sail["returncode"] == 0, f"{case.name}: Sail returncode != 0")
            ensure(observed["guard_memory_events"] == 0, f"{case.name}: guard touched memory")


def cases() -> list[Case]:
    return [
        Case("Q25ap/Q25aq Rocq packet_entry_exclusion proofs (0 axioms under rocqchk)",
             _rocq_packet_entry_exclusion_case, lane="toolchain"),
        Case("Q25ap guard-to-layout Rocq bridge and exact proof closure",
             _entry_bridge_proof_audit_case, lane="toolchain"),
        Case("Q25ap 10-case protected-entry matrix and ELF guard encoding verification",
             _adversarial_guard_matrix_and_elf_case, lane="any"),
        Case("Q25ap refusal traces identify the failing capability check and scalar effects",
             _refusal_trace_case, lane="any"),
        Case("Q25ap raw-entry .globl export refusal control",
             _raw_entry_export_refusal_case, lane="any"),
        Case("Q25aq cold-branch 0x022180D7 scalar-profile detection with exact PC",
             _cold_branch_scalar_profile_case, lane="any"),
        Case("Q25aq matching trace fingerprints cannot hide different records",
             _cold_branch_trace_collision, lane="any"),
        Case("Q25ap/Q25aq end-to-end audit with Rocq replay and Sail execution",
             _end_to_end_audit_with_rocq_and_sail_case, lane="toolchain"),
        Case("Q25ap/Q25aq CompCert-backed protected-entry audit with localized exports",
             _ccomp_backed_audit_case, lane="toolchain"),
    ]
