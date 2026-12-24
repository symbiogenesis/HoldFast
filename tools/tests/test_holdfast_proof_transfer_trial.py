# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25cg representation-proof transfer trial (native vs QuotientTransfer)."""

from __future__ import annotations

from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import proof_transfer_trial, proofenv, rocq_cache, solver_ledger

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _host_lock_comparison_and_metrics() -> None:
    report = proof_transfer_trial.run_proof_transfer_trial(ROOT, replay_rocq=False)
    ensure(report["trial"] == "Q25cg", f"unexpected trial id: {report['trial']!r}")

    trial_src = (ROOT / proof_transfer_trial.PROOF_TRANSFER_TRIAL_V).read_text(encoding="utf-8")
    ensure("graded_cbv_span_carrier" not in trial_src, "proof_transfer_trial.v must not import graded_cbv_span_carrier")
    solver_ledger.check_kernel_profile(trial_src)
    ensure(not solver_ledger.ledger(trial_src), "proof_transfer_trial.v must declare zero axioms")

    meas = cast("dict[str, int]", report["measurements"])
    ensure(meas["total_trial_loc"] > 0, f"expected positive trial LOC: {meas}")
    ensure(meas["native_baseline_loc"] > 0, f"expected positive native baseline LOC: {meas}")
    ensure(meas["trocq_candidate_loc"] > 0, f"expected positive trocq candidate LOC: {meas}")
    ensure(meas["generated_gallina_bytes"] > 0, f"expected positive generated Gallina bytes: {meas}")
    ensure(meas["theorem_count"] == 13, f"expected 13 audited theorems: {meas}")

    lock_audit = cast("dict[str, object]", report["lock_audit"])
    core = f"rocq-core.{proofenv.ROCQ_VERSION}"
    ensure(lock_audit["rocq_core"] == core, f"unexpected rocq-core pin: {lock_audit}")
    ensure(lock_audit["rocq_stdlib"] == "rocq-stdlib.9.2.0", f"unexpected rocq-stdlib pin: {lock_audit}")
    ensure(lock_audit["minimal_cic_closure_clean"] is True, f"lock closure not clean: {lock_audit}")

    comparison = cast("list[dict[str, object]]", report["upstream_comparison"])
    by_name = {str(row["candidate"]): row for row in comparison}
    ensure("CoqEAL" in by_name and by_name["CoqEAL"]["version"] == "2.0.3", f"missing CoqEAL row: {comparison}")
    ensure(by_name["CoqEAL"]["disposition"] == "declined", f"CoqEAL must be declined: {comparison}")
    ensure("Trocq" in by_name and "0.2.0" in str(by_name["Trocq"]["version"]), f"missing Trocq row: {comparison}")
    ensure(by_name["Trocq"]["disposition"] == "declined", f"Trocq-Elpi must be declined: {comparison}")
    ensure(
        "HoldFast QuotientTransfer" in by_name
        and by_name["HoldFast QuotientTransfer"]["disposition"] == "adopted",
        f"HoldFast QuotientTransfer must be adopted: {comparison}",
    )

    disposition = cast("dict[str, str]", report["disposition"])
    ensure(
        disposition["verdict"] == "keep_native_baseline_and_adopt_in_tree_quotient_transfer",
        f"unexpected disposition: {disposition}",
    )

    bad_lock = f'roots: ["{core}"]\ninstalled: ["{core}" "coq-elpi.2.3.0"]'
    bad_audit = proof_transfer_trial.audit_rocq_lock(bad_lock)
    ensure(bad_audit["package_count"] == 2, "opam roots were counted twice")
    ensure(bad_audit["minimal_cic_closure_clean"] is False, "plugin in lock must fail clean-closure check")
    stale = f'roots: ["{core}"]\ninstalled: ["rocq-core.9.3.0"]'
    ensure(not proof_transfer_trial.audit_rocq_lock(stale)["minimal_cic_closure_clean"],
           "a current root masked an outdated installed prover")

    with raises(ValueError):
        proof_transfer_trial._extract_marked_section("(* empty *)", "missing_tag")


def _rocq_proof_transfer_replay_and_controls() -> None:
    report = proof_transfer_trial.run_proof_transfer_trial(ROOT, replay_rocq=True)
    rocq_audit = cast("dict[str, object]", report["rocq_audit"])
    ensure(rocq_audit["replayed"] is True, f"expected replayed=True: {rocq_audit}")
    ensure(rocq_audit["zero_axioms"] is True, f"expected zero axioms: {rocq_audit}")
    ensure(rocq_audit["reported_axioms"] == [], f"unexpected axioms: {rocq_audit}")
    ensure(int(cast("int", rocq_audit["compile_ns"])) > 0, f"expected positive compile_ns: {rocq_audit}")
    ensure(int(cast("int", rocq_audit["chk_ns"])) > 0, f"expected positive chk_ns: {rocq_audit}")

    # Verify negative controls are explicitly present and zero-axiom under rocqchk
    quot_src = (ROOT / proof_transfer_trial.QUOTIENT_TRANSFER_V).read_bytes()
    trial_src = (ROOT / proof_transfer_trial.PROOF_TRANSFER_TRIAL_V).read_bytes()
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("quotient_transfer.v", quot_src), ("proof_transfer_trial.v", trial_src)],
        audit_imports=("proof_transfer_trial",),
        theorem_refs=(
            "ProofTransferTrial.insufficient_class_refused",
            "ProofTransferTrial.broken_relation_counterexample",
        ),
        module_name="ProofTransferTrial",
        audit_filename="AuditProofTransferNegControls.v",
        prefix="holdfast-pt-neg-",
    )
    ensure(not axioms, f"negative control theorems reported axioms: {axioms}")


def cases() -> list[Case]:
    return [
        Case(
            "Q25cg lock audit, LOC/bytes metrics, and CoqEAL/Trocq comparison table",
            _host_lock_comparison_and_metrics,
        ),
        Case(
            "Q25cg Rocq + rocqchk replay of baseline, Trocq transfer, and negative controls",
            _rocq_proof_transfer_replay_and_controls,
            lane="toolchain",
        ),
    ]
