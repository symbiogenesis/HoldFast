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
        # REUSE-IgnoreStart
        "(* SPDX-License-Identifier: Apache-2.0 *)\n"
        # REUSE-IgnoreEnd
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
            # REUSE-IgnoreStart
            "(* SPDX-License-Identifier: Apache-2.0 *)\n"
            # REUSE-IgnoreEnd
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
        balance = initial_credits
        potential = initial_potential
        compiled: list[tuple[str, int, int, int, int, str]] = []
        for step in steps:
            prior_balance, prior_potential = balance, potential
            if step.kind in ("tick", "frame_call"):
                balance -= step.amount
                operation = f"(ResourceCredits.OpTick {step.amount})"
                proof = (
                    f"(ResourceCredits.PJ_Base {prior_balance} {balance} {prior_potential} {operation} "
                    f"(eq_rect ({step.amount} + {balance}) (fun k => ResourceCredits.CreditJudg k {operation} {balance}) "
                    f"(ResourceCredits.CJ_Tick {step.amount} {balance}) {prior_balance} eq_refl))"
                )
            elif step.kind == "deposit_potential":
                balance -= step.amount
                potential += step.amount
                operation = "(ResourceCredits.OpTick 0)"
                proof = (
                    f"(eq_rect ({step.amount} + {balance}) "
                    f"(fun k => ResourceCredits.PotentialJudg k {prior_potential} {operation} {balance} {potential}) "
                    f"(eq_rect ({prior_potential} + {step.amount}) (fun kp => "
                    f"ResourceCredits.PotentialJudg ({step.amount} + {balance}) {prior_potential} {operation} {balance} kp) "
                    f"(ResourceCredits.PJ_Deposit {balance} {prior_potential} {step.amount}) "
                    f"{potential} eq_refl) {prior_balance} eq_refl)"
                )
            elif step.kind == "release_potential":
                potential -= step.amount
                balance += step.amount
                operation = "(ResourceCredits.OpTick 0)"
                proof = (
                    f"(eq_rect ({step.amount} + {potential}) "
                    f"(fun kp => ResourceCredits.PotentialJudg {prior_balance} kp {operation} {balance} {potential}) "
                    f"(eq_rect ({prior_balance} + {step.amount}) (fun k => "
                    f"ResourceCredits.PotentialJudg {prior_balance} ({step.amount} + {potential}) {operation} k {potential}) "
                    f"(ResourceCredits.PJ_Release {prior_balance} {potential} {step.amount}) "
                    f"{balance} eq_refl) {prior_potential} eq_refl)"
                )
            else:
                need = step.iterations * step.amount
                balance -= need
                loop_body = f"(ResourceCredits.OpTick {step.amount})"
                operation = f"(ResourceCredits.OpRepeat {step.iterations} {loop_body})"
                body_proof = (
                    f"(eq_rect ({step.amount} + 0) (fun k => ResourceCredits.CreditJudg k {loop_body} 0) "
                    f"(ResourceCredits.CJ_Tick {step.amount} 0) {step.amount} eq_refl)"
                )
                loop_proof = (
                    f"(eq_rect ({step.iterations} * {step.amount} + {balance}) "
                    f"(fun k => ResourceCredits.CreditJudg k {operation} {balance}) "
                    f"(ResourceCredits.CJ_Repeat {step.iterations} {balance} {loop_body} "
                    f"{step.amount} {body_proof}) {prior_balance} eq_refl)"
                )
                proof = f"(ResourceCredits.PJ_Base {prior_balance} {balance} {prior_potential} {operation} {loop_proof})"
            compiled.append((operation, prior_balance, prior_potential, balance, potential, proof))

        sequence, starting_balance, starting_potential, _, _, sequence_proof = compiled[0]
        for operation, _, _, final_balance, final_potential, proof in compiled[1:]:
            sequence = f"(ResourceCredits.OpSeq {sequence} {operation})"
            sequence_proof = (
                f"(ResourceCredits.PJ_Seq {starting_balance} {starting_potential} _ _ "
                f"{final_balance} {final_potential} _ _ {sequence_proof} {proof})"
            )
        return sequence, f"exact {sequence_proof}."
