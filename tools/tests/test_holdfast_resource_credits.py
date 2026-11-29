# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq ResourceCredits proofs and linear/amortized credit checker."""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.resource_credits import CostStep, CreditChecker

INDEPENDENT_CASES = True

_CREDIT_PROOFS = (
    "credit_soundness",
    "credit_frame_rule",
    "credit_conservation",
    "credit_split",
    "finite_credit_implies_termination",
    "loop_exec_bounded_by_credits",
    "potential_judg_sound",
    "two_stack_enqueue_amortized",
    "two_stack_dequeue_amortized",
    "two_stack_enqueue_potential_judg",
    "two_stack_dequeue_potential_judg",
)


def _rocq_resource_credit_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "resource_credits.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "resource_credits.v must declare zero axioms")

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-credits-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("resource_credits.v", rocq_source.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditCredits.v"
        audit_lines = ["Require Import resource_credits."]
        audit_lines.extend(
            f"Print Assumptions ResourceCredits.{name}." for name in _CREDIT_PROOFS
        )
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
        solver_ledger.audit(report.stdout, len(_CREDIT_PROOFS), "ResourceCredits", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["resource_credits"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _emitted_budget_rocq_replay() -> None:
    checker = CreditChecker()
    # Two enqueues (each costs 1 + deposits 1 potential), then dequeue flush draws 2 potential
    verdict1 = checker.verify_budget(
        name="TwoStackFlush",
        initial_credits=5,
        initial_potential=0,
        steps=(
            CostStep("enq1_work", "tick", 1),
            CostStep("enq1_phi", "deposit_potential", 1),
            CostStep("enq2_work", "tick", 1),
            CostStep("enq2_phi", "deposit_potential", 1),
            CostStep("flush_pay", "release_potential", 2),
            CostStep("flush_rev_work", "tick", 3),
        ),
        require_exact_zero=True,
    )
    verdict2 = checker.verify_budget(
        name="BoundedLoopBatch",
        initial_credits=8,
        initial_potential=1,
        steps=(
            CostStep("hdr_work", "tick", 2),
            CostStep("scan_loop", "loop", 2, iterations=3),
        ),
        require_exact_zero=True,
    )
    ensure(verdict1.accepted and verdict1.remaining_credits == 0, "amortized queue budget should pass")
    ensure(verdict2.accepted and verdict2.remaining_credits == 0, "loop batch budget should pass")
    ensure(verdict1.emitted_gallina != verdict2.emitted_gallina, "distinct step sequences must compile distinctly")
    solver_ledger.check_kernel_profile(verdict1.emitted_gallina)
    solver_ledger.check_kernel_profile(verdict2.emitted_gallina)

    base_rocq = (TOOLS / "rocq" / "resource_credits.v").read_bytes()
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-credits-emit-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [
                ("resource_credits.v", base_rocq),
                ("credit_budget1.v", verdict1.emitted_gallina.encode("utf-8")),
                ("credit_budget2.v", verdict2.emitted_gallina.encode("utf-8")),
            ],
            compiler=compiler,
        )
        audit_file = directory / "AuditBudget.v"
        audit_file.write_text(
            "Require Import credit_budget1 credit_budget2.\n"
            "Print Assumptions CreditBudget_TwoStackFlush.budget_terminates_and_conserves.\n"
            "Print Assumptions CreditBudget_BoundedLoopBatch.budget_terminates_and_conserves.\n",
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
        solver_ledger.audit(report.stdout, 2, "CreditBudget_Compiled", ())
        reported_axioms = rocq_cache.check_kernel(
            directory, ["resource_credits", "credit_budget1", "credit_budget2"]
        )
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _credit_refusals() -> None:
    checker = CreditChecker()
    underflow = checker.verify_budget(
        name="Underflow",
        initial_credits=2,
        initial_potential=0,
        steps=(CostStep("step1", "tick", 3),),
    )
    ensure(not underflow.accepted and "credit underflow" in underflow.errors[0], "underflow allowed")

    forged = checker.verify_budget(
        name="ForgedPhi",
        initial_credits=1,
        initial_potential=1,
        steps=(CostStep("cheat", "release_potential", 2),),
    )
    ensure(not forged.accepted and "forged/insufficient potential" in forged.errors[0], "forging allowed")

    zero_step_loop = checker.verify_budget(
        name="ZeroLoop",
        initial_credits=10,
        initial_potential=0,
        steps=(CostStep("spin", "loop", 0, iterations=4),),
    )
    ensure(not zero_step_loop.accepted and "consume >= 1" in zero_step_loop.errors[0], "free loop allowed")


def cases() -> list[Case]:
    return [
        Case("Rocq ResourceCredits proofs under minimal CIC and rocqchk", _rocq_resource_credit_proofs, lane="toolchain"),
        Case("emitted amortized credit budget replay in Rocq and rocqchk", _emitted_budget_rocq_replay, lane="toolchain"),
        Case("credit underflow, forged potential, and non-terminating loop refusals", _credit_refusals),
    ]
