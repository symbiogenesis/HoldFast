# SPDX-License-Identifier: Apache-2.0
"""Unified linear resource credits and AARA amortized potential checker (Q25es)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal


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

        gallina = (
            "(* SPDX-License-Identifier: Apache-2.0 *)\n"
            "From Stdlib Require Import Arith.PeanoNat Lia.\n"
            f"Module CreditBudget_{name}.\n"
            f"Definition budget_init : nat := {initial_credits}.\n"
            f"Definition budget_steps : nat := {bounded_steps}.\n"
            f"Definition budget_rem : nat := {balance}.\n"
            "Theorem budget_terminates_and_conserves :\n"
            f"  budget_steps + budget_rem <= budget_init + {max(0, initial_potential - potential)}.\n"
            "Proof.\n"
            "  unfold budget_steps, budget_rem, budget_init. lia.\n"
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
