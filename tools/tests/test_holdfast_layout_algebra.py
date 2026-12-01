# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq LayoutLenses proofs and declarative CHERI bit-layout synthesizer."""

from __future__ import annotations

from tests.harness import TOOLS, Case, ensure
from toolchain import rocq_cache, solver_ledger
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
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("layout_lenses.v", rocq_source.encode("utf-8"))],
        audit_imports=("layout_lenses",),
        theorem_refs=[f"LayoutLenses.{name}" for name in _LAYOUT_PROOFS],
        module_name="LayoutLenses",
        audit_filename="AuditLayout.v",
        prefix="holdfast-layout-",
    )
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
    ensure(updated == bytes.fromhex("bf54") + bytes(14) + raw[16:], "wrong exact layout bytes")
    overwritten = lens.set(updated, "kind", 0x12)
    ensure(overwritten == lens.set(zeroed, "kind", 0x12), "earlier field write survived overwrite")

    base_rocq = (TOOLS / "rocq" / "layout_lenses.v").read_bytes()
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [
            ("layout_lenses.v", base_rocq),
            ("emitted_layout.v", verdict.emitted_gallina.encode("utf-8")),
        ],
        audit_imports=("emitted_layout",),
        theorem_refs=(
            "LayoutModel_CheriPacketDesc.disjoint_flags_kind",
            "LayoutModel_CheriPacketDesc.disjoint_flags_cap_ptr",
            "LayoutModel_CheriPacketDesc.cheri_aligned_cap_ptr",
            "LayoutModel_CheriPacketDesc.range_cap_ptr",
            "LayoutModel_CheriPacketDesc.get_set_same_kind",
            "LayoutModel_CheriPacketDesc.get_set_other_flags_kind",
            "LayoutModel_CheriPacketDesc.set_set_same_kind",
            "LayoutModel_CheriPacketDesc.zero_padding_preserves_cap_ptr",
            "LayoutModel_CheriPacketDesc.zero_padding_clears",
            "LayoutModel_CheriPacketDesc.layout_total_byte_aligned",
        ),
        module_name="LayoutModel_CheriPacketDesc",
        audit_filename="AuditEmittedLayout.v",
        prefix="holdfast-layout-emit-",
    )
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
