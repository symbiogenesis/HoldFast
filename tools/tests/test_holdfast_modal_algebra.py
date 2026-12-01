# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq ModalAdjoint mechanization and Python modal/capture algebra."""

from __future__ import annotations

from tests.harness import TOOLS, Case, ensure
from toolchain import rocq_cache, solver_ledger
from toolchain.modal_algebra import (
    CaptureSet,
    Contention,
    Linearity,
    Locality,
    ModalChecker,
    ModalType,
    Mode,
    Portability,
    Uniqueness,
    lower_surface_mode,
)

INDEPENDENT_CASES = True

_MODAL_ADJOINT_PROOFS = (
    "mode_le_refl",
    "mode_le_antisym",
    "mode_le_trans",
    "mode_join_ub_l",
    "mode_join_ub_r",
    "mode_join_lub",
    "mode_meet_lb_l",
    "mode_meet_lb_r",
    "mode_meet_glb",
    "cap_sub_refl",
    "cap_sub_trans",
    "cap_disjoint_sym",
    "mode_cross_scalar_global",
    "mode_cross_immutable_flat_local_to_global",
    "mode_cross_immutable_flat_aliased_to_unique_refused",
    "mode_cross_ref_refused",
    "mode_cross_cap_refused",
    "capture_crossing_requires_subtyping",
    "lock_unlock_galois",
    "unlock_lock_counit",
    "lock_unlock_unit",
    "local_capture_cannot_escape_global",
    "modal_typed_closure_valid",
    "modal_subsumption_sound",
)


def _rocq_modal_adjoint_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "modal_adjoint.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "modal_adjoint.v must declare zero axioms")
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("modal_adjoint.v", rocq_source.encode("utf-8"))],
        audit_imports=("modal_adjoint",),
        theorem_refs=[f"ModalAdjoint.{name}" for name in _MODAL_ADJOINT_PROOFS],
        module_name="ModalAdjoint",
        audit_filename="AuditModal.v",
        prefix="holdfast-modal-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _lattice_and_surface_lowering() -> None:
    m_ref = lower_surface_mode("ref", region_scoped=True)
    m_in = lower_surface_mode("in", region_scoped=False)
    m_owned = lower_surface_mode("owned")
    ensure(m_ref.locality == Locality.LOCAL and m_ref.uniqueness == Uniqueness.UNIQUE, "unexpected ref lowering")
    ensure(m_owned.linearity == Linearity.ONCE and m_owned.portability == Portability.PORTABLE, "unexpected owned")
    joined = m_ref.join(m_in)
    ensure(m_ref.leq(joined) and m_in.leq(joined), "join must be an upper bound")
    met = m_ref.meet(m_in)
    ensure(met.leq(m_ref) and met.leq(m_in), "meet must be a lower bound")
    ensure(met.join(m_ref) == m_ref, "lattice absorption failed")
    ensure(m_owned.leq(m_owned) and not m_in.leq(m_owned), "order failed on linearity/uniqueness")


def _mode_crossing_and_capture_escape() -> None:
    checker = ModalChecker()
    global_portable = Mode(
        Locality.GLOBAL, Uniqueness.ALIASED, Linearity.MANY, Contention.SHARED, Portability.PORTABLE
    )
    local_scalar = ModalType(
        "count",
        "scalar",
        Mode(Locality.LOCAL, Uniqueness.UNIQUE, Linearity.ONCE, Contention.UNCONTENDED, Portability.NONPORTABLE),
    )
    local_ref = ModalType(
        "buf_ref",
        "mutable_ref",
        lower_surface_mode("ref", region_scoped=True),
    )
    local_cap = ModalType(
        "dma_cap",
        "capability",
        lower_surface_mode("ref", region_scoped=True),
    )

    ensure(checker.check_crossing(local_scalar, global_portable).accepted, "scalar must cross to Global")
    local_flat = ModalType(
        "hdr_bytes",
        "immutable_flat",
        Mode(Locality.LOCAL, Uniqueness.UNIQUE, Linearity.ONCE, Contention.UNCONTENDED, Portability.NONPORTABLE),
    )
    ensure(
        checker.check_crossing(local_flat, global_portable).accepted,
        "immutable_flat must cross Local/Once/Nonportable -> Global/Many/Portable",
    )
    aliased_flat = ModalType(
        "shared_hdr",
        "immutable_flat",
        Mode(Locality.GLOBAL, Uniqueness.ALIASED, Linearity.MANY, Contention.SHARED, Portability.PORTABLE),
    )
    unique_target = Mode(
        Locality.GLOBAL, Uniqueness.UNIQUE, Linearity.ONCE, Contention.UNCONTENDED, Portability.PORTABLE
    )
    ensure(
        not checker.check_crossing(aliased_flat, unique_target).accepted,
        "immutable_flat must refuse Aliased -> Unique",
    )
    ref_verdict = checker.check_crossing(local_ref, global_portable)
    ensure(not ref_verdict.accepted and ref_verdict.diagnostics[0].code == "modal-illegal-crossing", "ref escaped")
    cap_verdict = checker.check_crossing(local_cap, global_portable)
    ensure(not cap_verdict.accepted, "capability must not cross Local -> Global")

    env = {"count": local_scalar, "buf_ref": local_ref}
    ok_closure = checker.check_closure(
        declared_mode=global_portable,
        captures=CaptureSet(frozenset({"count"})),
        env=env,
    )
    ensure(ok_closure.accepted, "scalar-only capture closure should cross into Global")
    bad_closure = checker.check_closure(
        declared_mode=global_portable,
        captures=CaptureSet(frozenset({"buf_ref"})),
        env=env,
    )
    ensure(
        not bad_closure.accepted and bad_closure.diagnostics[0].code == "modal-local-capture-escape",
        "local mutable ref capture must not escape into Global closure",
    )

    wrapped = CaptureSet(frozenset({"buf_ref"}))
    local_wrapper = ModalType("wrapped", "scalar", local_scalar.mode, wrapped)
    ensure(not checker.check_crossing(local_wrapper, global_portable).accepted, "scalar crossing hid a loan")
    env["wrapped"] = ModalType("wrapped", "scalar", global_portable, wrapped)
    indirect = checker.check_closure(
        declared_mode=global_portable,
        captures=CaptureSet(frozenset({"wrapped"})),
        env=env,
    )
    ensure(
        not indirect.accepted and indirect.captures.caps == frozenset({"wrapped", "buf_ref"}),
        "nested mutable capture must be retained and refused",
    )
    ensure(indirect.diagnostics[0].offending == "buf_ref", "refusal must locate the nested capture")

    disjoint = checker.check_disjoint_call(
        left_captures=CaptureSet(frozenset({"rx_buf"})),
        right_captures=CaptureSet(frozenset({"tx_buf"})),
        require_exclusive=True,
    )
    ensure(disjoint.accepted, "disjoint capabilities must pass")
    overlap = checker.check_disjoint_call(
        left_captures=CaptureSet(frozenset({"rx_buf"})),
        right_captures=CaptureSet(frozenset({"rx_buf", "tx_buf"})),
        require_exclusive=True,
    )
    ensure(not overlap.accepted and overlap.diagnostics[0].code == "modal-overlapping-captures", "overlap missed")


def cases() -> list[Case]:
    return [
        Case("Rocq ModalAdjoint proofs under minimal CIC and rocqchk", _rocq_modal_adjoint_proofs, lane="toolchain"),
        Case("five-axis modal lattice and surface mode lowering", _lattice_and_surface_lowering),
        Case("mode crossing, capture escape refusal, and capability separation", _mode_crossing_and_capture_escape),
    ]
