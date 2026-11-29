# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq LayoutLenses proofs and declarative CHERI bit-layout synthesizer."""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.layout_algebra import BitFieldSpec, LayoutLensRuntime, LayoutSpec, LayoutValidator

INDEPENDENT_CASES = True

_LAYOUT_PROOFS = (
    "get_set_other",
    "set_set_same",
    "get_set_same",
    "zero_padding_preserves_field",
    "zero_padding_clears_pad_bit",
    "cheri_cap_disjoint_from_header",
)


def _rocq_layout_lenses_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "layout_lenses.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "layout_lenses.v must declare zero axioms")

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-layout-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("layout_lenses.v", rocq_source.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditLayout.v"
        audit_lines = ["Require Import layout_lenses."]
        audit_lines.extend(f"Print Assumptions LayoutLenses.{name}." for name in _LAYOUT_PROOFS)
        audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        report = subprocess.run(
            [*compiler, audit_file.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=180,
        )
        solver_ledger.audit(report.stdout, len(_LAYOUT_PROOFS), "LayoutLenses", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["layout_lenses"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _lens_runtime_cheri_and_rocq_replay() -> None:
    spec = LayoutSpec(
        name="CheriPacketDesc",
        total_bits=256,
        fields=(
            BitFieldSpec("flags", 0, 5),
            BitFieldSpec("kind", 5, 11),
            BitFieldSpec("cap_ptr", 128, 128, is_cheri_cap=True),
        ),
    )
    verdict = LayoutValidator().validate(spec)
    ensure(verdict.accepted, "valid CHERI descriptor layout must be accepted")
    solver_ledger.check_kernel_profile(verdict.emitted_gallina)

    lens = LayoutLensRuntime(spec)
    raw = bytes([0xFF] * 32)
    zeroed = lens.zero_padding(raw)
    ensure(lens.get(zeroed, "flags") == 0x1F, "flags corrupted by padding zeroization")
    ensure(lens.get(zeroed, "kind") == 0x7FF, "kind corrupted by padding zeroization")
    # Bits 16..127 are declared padding and must be cleared to 0
    ensure(all(b == 0 for b in zeroed[2:16]), f"padding bytes not zeroed: {zeroed[2:16]!r}")

    updated = lens.set(zeroed, "kind", 0x2A5)
    ensure(lens.get(updated, "kind") == 0x2A5, "lens set/get roundtrip failed")
    ensure(lens.get(updated, "flags") == 0x1F, "frame law violated on sibling bitfield")

    base_rocq = (TOOLS / "rocq" / "layout_lenses.v").read_bytes()
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-layout-emit-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [
                ("layout_lenses.v", base_rocq),
                ("emitted_layout.v", verdict.emitted_gallina.encode("utf-8")),
            ],
            compiler=compiler,
        )
        audit_file = directory / "AuditEmittedLayout.v"
        audit_file.write_text(
            "Require Import emitted_layout.\n"
            "Print Assumptions LayoutModel_CheriPacketDesc.disjoint_flags_kind.\n"
            "Print Assumptions LayoutModel_CheriPacketDesc.disjoint_flags_cap_ptr.\n"
            "Print Assumptions LayoutModel_CheriPacketDesc.cheri_aligned_cap_ptr.\n"
            "Print Assumptions LayoutModel_CheriPacketDesc.get_set_same_kind.\n"
            "Print Assumptions LayoutModel_CheriPacketDesc.get_set_other_flags_kind.\n"
            "Print Assumptions LayoutModel_CheriPacketDesc.zero_padding_preserves_cap_ptr.\n"
            "Print Assumptions LayoutModel_CheriPacketDesc.layout_total_byte_aligned.\n",
            encoding="utf-8",
        )
        report = subprocess.run(
            [*compiler, audit_file.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=180,
        )
        solver_ledger.audit(report.stdout, 7, "LayoutModel_CheriPacketDesc", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["layout_lenses", "emitted_layout"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _layout_refusals() -> None:
    validator = LayoutValidator()
    overlap = LayoutSpec(
        name="Overlap",
        total_bits=32,
        fields=(BitFieldSpec("a", 0, 12), BitFieldSpec("b", 10, 8)),
    )
    ensure(not validator.validate(overlap).accepted, "overlapping bitfields allowed")

    misaligned_cap = LayoutSpec(
        name="MisalignedCap",
        total_bits=256,
        fields=(BitFieldSpec("cap", 64, 128, is_cheri_cap=True),),
    )
    v_cap = validator.validate(misaligned_cap)
    ensure(not v_cap.accepted and "128-bit offset alignment" in v_cap.errors[0], "misaligned cap allowed")

    oob = LayoutSpec(name="OOB", total_bits=16, fields=(BitFieldSpec("x", 12, 8),))
    ensure(not validator.validate(oob).accepted, "out-of-bounds field allowed")


def cases() -> list[Case]:
    return [
        Case("Rocq LayoutLenses proofs under minimal CIC and rocqchk", _rocq_layout_lenses_proofs, lane="toolchain"),
        Case("CHERI layout lens roundtrip, padding zeroization, and Rocq replay", _lens_runtime_cheri_and_rocq_replay, lane="toolchain"),
        Case("overlapping bitfield, misaligned CHERI cap, and OOB refusals", _layout_refusals),
    ]
