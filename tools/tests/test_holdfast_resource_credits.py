# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq ResourceCredits proofs and linear/amortized credit checker."""

from __future__ import annotations

import contextlib
import io
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_package_evidence import _format_and_lock
from tests.test_holdfast_packages import _write
from toolchain import package_evidence, packages, rocq_cache, solver_ledger
from toolchain.cli.holdfast_parser import main as parser_main
from toolchain.resource_credits import (
    AffineCost,
    CostStep,
    CreditChecker,
    PotentialTransition,
    emit_potential_certificate,
)

INDEPENDENT_CASES = True

_CREDIT_PROOFS = (
    "credit_soundness",
    "credit_frame_rule",
    "credit_conservation",
    "credit_split",
    "finite_credit_implies_termination",
    "finite_positive_credit_loop_terminates",
    "loop_exec_bounded_by_credits",
    "potential_judg_sound",
    "two_stack_enqueue_amortized",
    "two_stack_dequeue_amortized",
    "two_stack_enqueue_potential_judg",
    "two_stack_dequeue_potential_judg",
    "potential_transitions_sound",
    "queue_run_correct",
)


def _rocq_resource_credit_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "resource_credits.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "resource_credits.v must declare zero axioms")
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("resource_credits.v", rocq_source.encode("utf-8"))],
        audit_imports=("resource_credits",),
        theorem_refs=[f"ResourceCredits.{name}" for name in _CREDIT_PROOFS],
        module_name="ResourceCredits",
        audit_filename="AuditCredits.v",
        prefix="holdfast-credits-",
    )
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
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [
            ("resource_credits.v", base_rocq),
            ("credit_budget1.v", verdict1.emitted_gallina.encode("utf-8")),
            ("credit_budget2.v", verdict2.emitted_gallina.encode("utf-8")),
        ],
        audit_imports=("credit_budget1", "credit_budget2"),
        theorem_refs=(
            "CreditBudget_TwoStackFlush.budget_terminates_and_conserves",
            "CreditBudget_BoundedLoopBatch.budget_terminates_and_conserves",
        ),
        module_name="CreditBudget_Compiled",
        audit_filename="AuditBudget.v",
        prefix="holdfast-credits-emit-",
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


def _queue_transitions(transfer_cost: int) -> tuple[PotentialTransition, ...]:
    depth, zero, tick = AffineCost(0, 1), AffineCost(0), AffineCost(1)
    return (
        PotentialTransition("enqueue", depth, AffineCost(1, 1), tick, AffineCost(3)),
        PotentialTransition("ready or empty dequeue", depth, depth, tick, tick),
        PotentialTransition("refill", depth, zero, AffineCost(1, transfer_cost), tick),
    )


def _potential_refusals() -> None:
    with raises(ValueError) as conflicting:
        emit_potential_certificate(_queue_transitions(3))
    ensure("refill requires at least 3, enqueue allows at most 2" in str(conflicting.exception),
           "potential conflict must retain the originating transitions")
    zero = AffineCost(0)
    with raises(ValueError) as duplicated:
        emit_potential_certificate((PotentialTransition("duplicate", zero, zero, AffineCost(0, 1), zero),))
    ensure("duplicate: slope cost exceeds budget without a potential transfer" in str(duplicated.exception),
           "inference accepted a cost with no remaining potential")
    row = PotentialTransition("rounded lower bound", AffineCost(0, 2), zero, AffineCost(0, 3), zero)
    coefficient, _ = emit_potential_certificate((row,))
    ensure(coefficient == 2, "potential inference must round a fractional lower bound up")


def _potential_cli() -> None:
    rows = [{"label": "refill", "before": [0, 1], "after": [0, 0], "cost": [1, 2], "budget": [1, 0]}]
    with TemporaryDirectory() as temporary:
        spec = Path(temporary) / "potential.json"
        spec.write_text(json.dumps({"transitions": rows}), encoding="utf-8")
        arguments = ["check-credits", "--infer-potential", "--spec", str(spec)]
        output, error = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(output), contextlib.redirect_stderr(error):
            status = parser_main(arguments)
        ensure(status == 0, error.getvalue())
        report = json.loads(output.getvalue())
        ensure(report["accepted"] and report["coefficient"] == 2 and report["assumptions"] == [],
               f"unexpected checked potential report: {report}")
        error = io.StringIO()
        with (patch.object(rocq_cache, "verify_gallina_units", return_value=(["Unexpected"], 0, 0)),
              contextlib.redirect_stderr(error)):
            status = parser_main(arguments)
        ensure(status == 1 and "unexpected assumptions: Unexpected" in error.getvalue(),
               "potential inference accepted an assumption reported by kernel replay")
        rows.append({"label": "enqueue", "before": [0, 1], "after": [1, 1], "cost": [1, 0], "budget": [2, 0]})
        spec.write_text(json.dumps({"transitions": rows}), encoding="utf-8")
        error = io.StringIO()
        with contextlib.redirect_stderr(error):
            status = parser_main(arguments)
        ensure(status == 1 and "refill requires at least 2, enqueue allows at most 1" in error.getvalue(),
               "conflicting transition bounds did not fail at the CLI")


def _inferred_queue_model() -> None:
    model = (TOOLS / "rocq" / "resource_credits.v").read_bytes()
    units = [("resource_credits.v", model)]
    for name, rate in (("QueueOriginal", 1), ("QueueRefactor", 2)):
        coefficient, certificate = emit_potential_certificate(_queue_transitions(rate))
        ensure(coefficient == rate, f"expected the least potential coefficient {rate}")
        units.append((f"{name}.v", certificate.encode()))
    client = b"""
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import resource_credits QueueOriginal QueueRefactor.
Import ListNotations ResourceCredits.

Theorem both_implementations_respect_fifo_and_budget : forall commands,
  let empty := mkQueue [] [] in
  let '(original, q, original_cost) := queue_run 1 commands empty in
  let '(refactored, q', refactored_cost) := queue_run 2 commands empty in
  (original, queue_model q) = fifo_run commands [] /\\
  (refactored, queue_model q') = fifo_run commands [] /\\
  original_cost <= queue_budget commands /\\ refactored_cost <= queue_budget commands.
Proof.
  intro commands. cbn zeta.
  destruct (queue_run 1 commands (mkQueue [] [])) as [[original q] cost] eqn:Original.
  destruct (queue_run 2 commands (mkQueue [] [])) as [[refactored q'] cost'] eqn:Refactored.
  pose proof (queue_run_correct 1 QueueOriginal.inferred_coefficient commands _ _ _ _
    QueueOriginal.transitions_valid Original)
    as [OriginalFifo OriginalCost].
  pose proof (queue_run_correct 2 QueueRefactor.inferred_coefficient commands _ _ _ _
    QueueRefactor.transitions_valid Refactored)
    as [RefactoredFifo RefactoredCost].
  cbn [queue_model q_front q_back rev app] in OriginalFifo, RefactoredFifo.
  cbn [queue_phi q_front length] in OriginalCost, RefactoredCost.
  rewrite !Nat.mul_0_r, !Nat.add_0_r in OriginalCost, RefactoredCost.
  split; [exact OriginalFifo |].
  split; [exact RefactoredFifo |].
  split; eapply Nat.le_trans; [apply Nat.le_add_r | exact OriginalCost | apply Nat.le_add_r | exact RefactoredCost].
Qed.

Example stale_coefficient_refused :
  forallb (potential_transition_valid QueueOriginal.inferred_coefficient) (queue_transitions 2) = false.
Proof. reflexivity. Qed.

Example exact_model_distinguishes_provider_costs :
  let commands := [Pop; Push 7; Push 9; Pop; Push 11; Pop; Pop; Pop] in
  queue_run 1 commands (mkQueue [] []) = ([None; Some 7; Some 9; Some 11; None], mkQueue [] [], 11) /\\
  queue_run 2 commands (mkQueue [] []) = ([None; Some 7; Some 9; Some 11; None], mkQueue [] [], 14).
Proof. split; reflexivity. Qed.
"""
    units.append(("QueueCreditClient.v", client))
    reported, _, _ = rocq_cache.verify_gallina_units(
        units,
        audit_imports=("QueueCreditClient",),
        theorem_refs=("QueueOriginal.inferred_budget", "QueueRefactor.inferred_budget",
                      "both_implementations_respect_fifo_and_budget", "stale_coefficient_refused",
                      "exact_model_distinguishes_provider_costs"),
        module_name="QueueCreditClient",
    )
    ensure(not reported, f"unexpected queue assumptions: {reported}")


_QUEUE_PROVIDER = """module QueueProvider;
private record Queue(Seq<Nat> Pending, Seq<Nat> Ready);
private record Removal(Nat Item, Queue Rest, Nat Cost);
public record Observation(Nat First, Nat Second, Nat Cost);

private definition Queue Empty() => Queue(Seq.Empty<Nat>(), Seq.Empty<Nat>());
private definition Queue Enqueue(Queue queue, Nat item) =>
    Queue(Seq.Singleton(item).Append(queue.Pending), queue.Ready);

private definition Seq<Nat> Reverse(Nat depth, Seq<Nat> pending, Seq<Nat> ready)
    decreases depth
=> match (depth) {
    0 => ready,
    Succ(rest) => if (1 <= pending.Count)
        Reverse(rest, pending.Skip(1), Seq.Singleton(pending[0]).Append(ready)) else ready,
};

private definition Nat PendingSize(Queue queue) => queue.Pending.Count;
private definition Nat RefillCost(Nat size) => 1 + size;

private definition Removal PopReady(Queue queue, Nat cost) => if (1 <= queue.Ready.Count)
    Removal(queue.Ready[0], Queue(queue.Pending, queue.Ready.Skip(1)), cost)
    else Removal(0, queue, cost);

private definition Removal Pop(Queue queue) => if (queue.Ready.Count == 0)
    PopReady(Queue(Seq.Empty<Nat>(), Reverse(PendingSize(queue), queue.Pending, Seq.Empty<Nat>())),
        RefillCost(PendingSize(queue)))
    else PopReady(queue, 1);

public Observation Run(Nat first, Nat second)
    ensures result.First == first
    ensures result.Second == second
    ensures result.Cost <= 8
{
    let initial = Enqueue(Enqueue(Empty(), first), second);
    let one = Pop(initial);
    let two = Pop(one.Rest);
    return Observation(one.Item, two.Item, 2 + one.Cost + two.Cost);
}
"""

_QUEUE_CLIENT = b"""module FrozenQueueClient;
import QueueProvider as Queue;
public Nat ReadFirst(Nat first, Nat second) => Queue.Run(first, second).First;
public Nat ReadSecond(Nat first, Nat second) => Queue.Run(first, second).Second;
public Nat MeasuredWork(Nat first, Nat second) => Queue.Run(first, second).Cost;
"""


def _replay_queue_source(workspace: Path, lock: Path, rate: int) -> None:
    _, _, modules = packages.checked_modules(TOOLS.parent, workspace, lock)
    gallina = modules["FrozenQueueClient"].gallina
    module = re.search(r"^Module (\w+)\.$", gallina, re.MULTILINE)
    if module is None:
        raise AssertionError("could not find the checked queue module")
    proof = f"""
From Stdlib Require Import Lists.List.
Require Import resource_credits QueueInferredPotential.
Import ListNotations ResourceCredits.

Theorem authored_cost_and_fifo_match first second :
  let commands := [Push first; Push second; Pop; Pop] in
  let '(results, _, cost) := queue_run {rate} commands (mkQueue [] []) in
  ([Some ({{module}}.{{def:ReadFirst}} first second); Some ({{module}}.{{def:ReadSecond}} first second)],
    {{module}}.{{def:MeasuredWork}} first second) = (results, cost).
Proof. reflexivity. Qed.

Theorem authored_cost_is_covered first second : {{module}}.{{def:MeasuredWork}} first second <= 8.
Proof.
  pose proof (queue_run_correct {rate} QueueInferredPotential.inferred_coefficient
    [Push first; Push second; Pop; Pop] (mkQueue [] []) [Some first; Some second] (mkQueue [] []) {4 + 2 * rate}
    QueueInferredPotential.transitions_valid eq_refl) as [_ Bound].
  exact Bound.
Qed.
"""
    _, certificate = emit_potential_certificate(_queue_transitions(rate))
    proof = package_evidence._render_rocq_snippet(gallina, module.group(1), proof)
    verified, _, _ = rocq_cache.verify_gallina_units(
        [("resource_credits.v", (TOOLS / "rocq" / "resource_credits.v").read_bytes()),
         ("QueueInferredPotential.v", certificate.encode("utf-8")),
         ("QueueSource.v", (gallina + proof).encode("utf-8"))],
        audit_imports=("QueueSource",),
        theorem_refs=("authored_cost_and_fifo_match", "authored_cost_is_covered"),
        module_name="QueueSource",
    )
    ensure(not verified, f"unexpected source queue assumptions: {verified}")


def _locked_queue_client() -> None:
    with TemporaryDirectory() as temporary:
        baseline = Path(temporary) / "baseline"
        candidate = Path(temporary) / "candidate"
        baseline_lock = baseline / "lock.json"
        candidate_lock = candidate / "lock.json"
        refactor = _QUEUE_PROVIDER.replace("Seq<Nat> Ready);", "Seq<Nat> Ready, Nat PendingCount);")
        refactor = refactor.replace("Queue(Seq.Empty<Nat>(), Seq.Empty<Nat>())", "Queue(Seq.Empty<Nat>(), Seq.Empty<Nat>(), 0)")
        refactor = refactor.replace("queue.Ready);", "queue.Ready, queue.PendingCount + 1);")
        refactor = refactor.replace("Queue(queue.Pending, queue.Ready.Skip(1))",
                                    "Queue(queue.Pending, queue.Ready.Skip(1), queue.PendingCount)")
        refactor = refactor.replace("queue.Pending, Seq.Empty<Nat>())),", "queue.Pending, Seq.Empty<Nat>()), 0),")
        refactor = refactor.replace("=> queue.Pending.Count;", "=> queue.PendingCount;")
        refactor = refactor.replace("=> 1 + size;", "=> 1 + size + size;")
        for workspace, lock, source in (
            (baseline, baseline_lock, _QUEUE_PROVIDER),
            (candidate, candidate_lock, refactor),
        ):
            provider = _write(workspace, "queue", "v1", {}, "QueueProvider")
            provider_path = provider / "module.hf"
            provider_path.write_text(source, encoding="utf-8")
            consumer = _write(workspace, "consumer", "v1", {"queue": "v1"}, "FrozenQueueClient")
            consumer_path = consumer / "module.hf"
            consumer_path.write_bytes(_QUEUE_CLIENT)
            _format_and_lock(workspace, "consumer", "v1", lock, [provider_path, consumer_path])

        proof = """
From Stdlib Require Import Arith.PeanoNat.
Example frozen_fifo_and_budget first second :
  {module}.{def:ReadFirst} first second = first /\\
  {module}.{def:ReadSecond} first second = second /\\
  {module}.{def:MeasuredWork} first second <= 8.
Proof.
  split; [exact ({module}.{def:Run_ensures_0} first second) |].
  split; [exact ({module}.{def:Run_ensures_1} first second) |].
  apply Nat.leb_le. exact ({module}.{def:Run_ensures_2} first second).
Qed.
Print Assumptions frozen_fifo_and_budget.
"""
        report = package_evidence.compare_locked_packages(
            TOOLS.parent, baseline, baseline_lock, candidate, candidate_lock,
            client_module="FrozenQueueClient", client_rocq_check=proof,
        )
        ensure(report["verdict"] == "compatible-source-verified", f"queue provider upgrade failed: {report}")
        _replay_queue_source(baseline, baseline_lock, 1)
        _replay_queue_source(candidate, candidate_lock, 2)


def cases() -> list[Case]:
    return [
        Case("Rocq ResourceCredits proofs under minimal CIC and rocqchk", _rocq_resource_credit_proofs, lane="toolchain"),
        Case("emitted amortized credit budget replay in Rocq and rocqchk", _emitted_budget_rocq_replay, lane="toolchain"),
        Case("credit underflow, forged potential, and non-terminating loop refusals", _credit_refusals),
        Case("affine potential inference bounds and refusals", _potential_refusals),
        Case("check-credits kernel-checks inferred potential", _potential_cli, lane="toolchain"),
        Case("inferred queue potentials validate FIFO and amortized budgets", _inferred_queue_model, lane="toolchain"),
        Case("locked queue client survives a private amortization change", _locked_queue_client, lane="toolchain"),
    ]
