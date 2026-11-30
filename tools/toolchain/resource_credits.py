# SPDX-License-Identifier: Apache-2.0
"""Unified linear resource credits and AARA amortized potential checker (Q25es)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal


@dataclass(frozen=True)
class AffineCost:
    constant: int
    slope: int = 0


@dataclass(frozen=True)
class PotentialTransition:
    label: str
    before: AffineCost
    after: AffineCost
    cost: AffineCost
    budget: AffineCost


def infer_potential(transitions: tuple[PotentialTransition, ...]) -> int:
    """Find the least natural coefficient for potential proportional to the tracked size."""
    lower = 0
    upper: int | None = None
    lower_source = "nonnegative potential"
    upper_source = ""
    if not transitions:
        raise ValueError("potential inference requires at least one transition")
    for row in transitions:
        terms = (row.before, row.after, row.cost, row.budget)
        for part, values in (("constant", [term.constant for term in terms]), ("slope", [term.slope for term in terms])):
            before, after, cost, budget = values
            if min(before, after, cost, budget) < 0:
                raise ValueError(f"{row.label}: negative {part}")
            delta = before - after
            required = cost - budget
            if delta > 0:
                bound = -(-required // delta)
                if bound > lower:
                    lower, lower_source = bound, row.label
            elif delta < 0:
                bound = required // delta
                if upper is None or bound < upper:
                    upper, upper_source = bound, row.label
            elif required > 0:
                raise ValueError(f"{row.label}: {part} cost exceeds budget without a potential transfer")
    if upper is not None and lower > upper:
        raise ValueError(f"potential conflict: {lower_source} requires at least {lower}, {upper_source} allows at most {upper}")
    return lower


def emit_potential_certificate(transitions: tuple[PotentialTransition, ...]) -> tuple[int, str]:
    """Emit a reflected certificate for the original transition rows and inferred coefficient."""
    coefficient = infer_potential(transitions)
    rows = ";\n  ".join(
        "(mkPotentialTransition " + " ".join(
            f"(mkAffineCost {term.constant} {term.slope})"
            for term in (row.before, row.after, row.cost, row.budget)
        ) + ")"
        for row in transitions
    )
    return coefficient, (
        "(* SPDX-License-Identifier: Apache-2.0 *)\n"
        "From Stdlib Require Import Lists.List.\n"
        "Require Import resource_credits.\n"
        "Import ListNotations ResourceCredits.\n"
        f"Definition inferred_coefficient : nat := {coefficient}.\n"
        f"Definition transitions : list PotentialTransition := [\n  {rows}\n].\n"
        "Lemma transitions_valid : forallb (potential_transition_valid inferred_coefficient) transitions = true.\n"
        "Proof. reflexivity. Qed.\n"
        "Theorem inferred_budget :\n"
        "  forall row, In row transitions -> forall n,\n"
        "    potential_inequality inferred_coefficient row n.\n"
        "Proof. exact (potential_transitions_sound _ _ transitions_valid). Qed.\n"
    )


@dataclass(frozen=True)
class CostStep:
    label: str
    kind: Literal["tick", "deposit_potential", "release_potential", "frame_call", "loop"]
    amount: int
    iterations: int = 1


@dataclass(frozen=True)
class CreditVerdict:
    accepted: bool
    initial_credits: int
    remaining_credits: int
    remaining_potential: int
    total_steps_bounded: int
    emitted_gallina: str
    errors: tuple[str, ...]


class CreditChecker:
    """Checks linear credit conservation, frame preservation, potential funding, and termination."""

    def verify_budget(
        self,
        *,
        name: str,
        initial_credits: int,
        initial_potential: int,
        steps: tuple[CostStep, ...],
        require_exact_zero: bool = False,
    ) -> CreditVerdict:
        errors: list[str] = []
        if initial_credits < 0 or initial_potential < 0:
            errors.append("initial credits and potential must be nonnegative")
            return CreditVerdict(False, initial_credits, 0, 0, 0, "", tuple(errors))

        balance = initial_credits
        potential = initial_potential
        bounded_steps = 0

        for step in steps:
            if step.amount < 0 or step.iterations < 0:
                errors.append(f"{step.label}: negative credit or iteration count is illegal")
                continue
            if step.kind == "tick":
                if balance < step.amount:
                    errors.append(
                        f"{step.label}: credit underflow (needed {step.amount}, available {balance})"
                    )
                else:
                    balance -= step.amount
                    bounded_steps += step.amount
            elif step.kind == "deposit_potential":
                if balance < step.amount:
                    errors.append(
                        f"{step.label}: insufficient credits ({balance}) to deposit potential {step.amount}"
                    )
                else:
                    balance -= step.amount
                    potential += step.amount
            elif step.kind == "release_potential":
                if potential < step.amount:
                    errors.append(
                        f"{step.label}: forged/insufficient potential (requested {step.amount}, stored {potential})"
                    )
                else:
                    potential -= step.amount
                    balance += step.amount
            elif step.kind == "frame_call":
                if balance < step.amount:
                    errors.append(
                        f"{step.label}: caller frame lacks {step.amount} credits (available {balance})"
                    )
                else:
                    balance -= step.amount
                    bounded_steps += step.amount
            else:
                # step.kind == "loop"
                if step.iterations > 0 and step.amount == 0:
                    errors.append(
                        f"{step.label}: positive-iteration loop must consume >= 1 credit/step for termination"
                    )
                    continue
                need = step.iterations * step.amount
                if balance < need:
                    errors.append(
                        f"{step.label}: loop budget underflow (needed {need}, available {balance})"
                    )
                else:
                    balance -= need
                    bounded_steps += need

        if require_exact_zero and balance != 0:
            errors.append(f"{name}: exact linear budget leaves unspent credits ({balance})")

        if errors:
            return CreditVerdict(False, initial_credits, balance, potential, bounded_steps, "", tuple(errors))

        op_expr, proof_expr = self._render_credit_derivation(steps, initial_credits, initial_potential)
        gallina = (
            "(* SPDX-License-Identifier: Apache-2.0 *)\n"
            "From Stdlib Require Import Arith.PeanoNat.\n"
            "Require Import resource_credits.\n"
            f"Module CreditBudget_{name}.\n"
            f"Definition prog_op : ResourceCredits.CreditOp := {op_expr}.\n"
            "Lemma prog_potential_judg :\n"
            f"  ResourceCredits.PotentialJudg {initial_credits} {initial_potential} prog_op {balance} {potential}.\n"
            "Proof.\n"
            f"  {proof_expr}\n"
            "Qed.\n"
            "Theorem budget_terminates_and_conserves :\n"
            f"  {initial_credits} + {initial_potential} >= ResourceCredits.op_steps prog_op + {balance} + {potential}.\n"
            "Proof.\n"
            "  exact (ResourceCredits.potential_judg_sound _ _ _ _ _ prog_potential_judg).\n"
            "Qed.\n"
            f"End CreditBudget_{name}.\n"
        )
        return CreditVerdict(
            accepted=True,
            initial_credits=initial_credits,
            remaining_credits=balance,
            remaining_potential=potential,
            total_steps_bounded=bounded_steps,
            emitted_gallina=gallina,
            errors=(),
        )

    def _render_credit_derivation(
        self,
        steps: tuple[CostStep, ...],
        initial_credits: int,
        initial_potential: int,
    ) -> tuple[str, str]:
        if not steps:
            return (
                "ResourceCredits.OpNoop",
                f"exact (ResourceCredits.PJ_Base {initial_credits} {initial_credits} {initial_potential} "
                f"ResourceCredits.OpNoop (ResourceCredits.CJ_Noop {initial_credits})).",
            )
        bal = initial_credits
        pot = initial_potential
        compiled: list[tuple[str, int, int, int, int, str]] = []
        for s in steps:
            b0, p0 = bal, pot
            if s.kind in ("tick", "frame_call"):
                bal -= s.amount
                op = f"(ResourceCredits.OpTick {s.amount})"
                pr = (
                    f"(ResourceCredits.PJ_Base {b0} {bal} {p0} {op} "
                    f"(eq_rect ({s.amount} + {bal}) (fun k => ResourceCredits.CreditJudg k {op} {bal}) "
                    f"(ResourceCredits.CJ_Tick {s.amount} {bal}) {b0} eq_refl))"
                )
            elif s.kind == "deposit_potential":
                bal -= s.amount
                pot += s.amount
                op = "(ResourceCredits.OpTick 0)"
                pr = (
                    f"(eq_rect ({s.amount} + {bal}) "
                    f"(fun k => ResourceCredits.PotentialJudg k {p0} {op} {bal} {pot}) "
                    f"(eq_rect ({p0} + {s.amount}) (fun kp => ResourceCredits.PotentialJudg ({s.amount} + {bal}) {p0} {op} {bal} kp) "
                    f"(ResourceCredits.PJ_Deposit {bal} {p0} {s.amount}) {pot} eq_refl) {b0} eq_refl)"
                )
            elif s.kind == "release_potential":
                pot -= s.amount
                bal += s.amount
                op = "(ResourceCredits.OpTick 0)"
                pr = (
                    f"(eq_rect ({s.amount} + {pot}) "
                    f"(fun kp => ResourceCredits.PotentialJudg {b0} kp {op} {bal} {pot}) "
                    f"(eq_rect ({b0} + {s.amount}) (fun k => ResourceCredits.PotentialJudg {b0} ({s.amount} + {pot}) {op} k {pot}) "
                    f"(ResourceCredits.PJ_Release {b0} {pot} {s.amount}) {bal} eq_refl) {p0} eq_refl)"
                )
            else:
                need = s.iterations * s.amount
                bal -= need
                body = f"(ResourceCredits.OpTick {s.amount})"
                op = f"(ResourceCredits.OpRepeat {s.iterations} {body})"
                inner = (
                    f"(eq_rect ({s.amount} + 0) (fun k => ResourceCredits.CreditJudg k {body} 0) "
                    f"(ResourceCredits.CJ_Tick {s.amount} 0) {s.amount} eq_refl)"
                )
                rep_cj = (
                    f"(eq_rect ({s.iterations} * {s.amount} + {bal}) "
                    f"(fun k => ResourceCredits.CreditJudg k {op} {bal}) "
                    f"(ResourceCredits.CJ_Repeat {s.iterations} {bal} {body} {s.amount} {inner}) {b0} eq_refl)"
                )
                pr = f"(ResourceCredits.PJ_Base {b0} {bal} {p0} {op} {rep_cj})"
            compiled.append((op, b0, p0, bal, pot, pr))

        if len(compiled) == 1:
            return compiled[0][0], f"exact {compiled[0][5]}."

        acc_op, b_start, p_start, _, _, acc_pr = compiled[0]
        for op, _, _, b_end, p_end, pr in compiled[1:]:
            acc_op = f"(ResourceCredits.OpSeq {acc_op} {op})"
            acc_pr = (
                f"(ResourceCredits.PJ_Seq {b_start} {p_start} _ _ {b_end} {p_end} _ _ {acc_pr} {pr})"
            )
        return acc_op, f"exact {acc_pr}."
