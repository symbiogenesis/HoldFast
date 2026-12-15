(* SPDX-License-Identifier: Apache-2.0 *)
(* [Resource rules](../../docs/language/core-design.md#ownership-loops) for the
   [worker](../../docs/language/reference.md#ownership-loops) and
   [publisher](../../docs/assurance/verification-strategy.md#bounded-publication-retries).
   The external operations are arbitrary total transitions on the designated
   job or slot payload. They cannot access the disjoint frame. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
Import ListNotations.

Module OwnershipLoops.

Inductive Event := Check (job : nat) | Advance (job : nat).

(* A related execution lends the current job just for Check, consumes it on
   Advance, and returns exactly one owner. No Check occurs at zero. *)
Inductive Work (done : nat -> bool) (advance : nat -> nat)
    : nat -> nat -> list Event -> nat -> Prop :=
| WZero : forall j, Work done advance 0 j [] j
| WDone : forall n j, done j = true ->
    Work done advance (S n) j [Check j] j
| WNext : forall n j trace result, done j = false ->
    Work done advance n (advance j) trace result ->
    Work done advance (S n) j (Check j :: Advance j :: trace) result.

Fixpoint worker (done : nat -> bool) (advance : nat -> nat)
    (budget job : nat) : list Event * nat :=
  match budget with
  | 0 => ([], job)
  | S n =>
      if done job then ([Check job], job)
      else let '(trace, result) := worker done advance n (advance job) in
           (Check job :: Advance job :: trace, result)
  end.

Theorem worker_transfers : forall done advance n j,
    let '(trace, result) := worker done advance n j in
    Work done advance n j trace result.
Proof.
  intros done advance n. induction n as [|n IH]; intros j; cbn.
  - constructor.
  - destruct (done j) eqn:E.
    + now apply WDone.
    + specialize (IH (advance j)). destruct (worker done advance n (advance j)).
      now apply WNext.
Qed.

Theorem worker_call_bound : forall done advance n j trace result,
    Work done advance n j trace result -> length trace <= 2 * n.
Proof.
  intros done advance n j trace result H. induction H; cbn; lia.
Qed.

Inductive Permit := Populated (id : nat) | Published (id : nat).
Definition terminal (id : nat) (error : option nat) :=
  match error with None => Published id | Some _ => Populated id end.

(* One permit at each edge. A write records the payload visible after each
   exclusive call. The final return includes the unchanged enclosing frame. *)
Inductive Publish (step : nat -> nat * option nat)
    : nat -> Permit -> nat * nat -> list nat -> option nat -> Permit -> nat * nat -> Prop :=
| PSuccess : forall n id x frame y, step x = (y, None) ->
    Publish step (S n) (Populated id) (x, frame) [y] None (Published id) (y, frame)
| PExhausted : forall id x frame y error, step x = (y, Some error) ->
    Publish step 1 (Populated id) (x, frame) [y] (Some error) (Populated id) (y, frame)
| PAgain : forall n id x frame y error writes result permit final,
    step x = (y, Some error) ->
    Publish step (S n) (Populated id) (y, frame) writes result permit final ->
    Publish step (S (S n)) (Populated id) (x, frame) (y :: writes) result permit final.

(* The represented back edge carries the slot and one unsigned counter.
   Its strictly positive value is S fuel. No permit selects a branch. *)
Fixpoint erased (step : nat -> nat * option nat) (fuel x : nat)
    : list nat * option nat * nat :=
  let '(y, error) := step x in
  match error, fuel with
  | Some _, S n =>
      let '(writes, result, final) := erased step n y in
      (y :: writes, result, final)
  | _, _ => ([y], error, y)
  end.

Theorem publication_transfers : forall step id frame fuel x,
    let '(writes, result, final) := erased step fuel x in
    Publish step (S fuel) (Populated id) (x, frame)
      writes result (terminal id result) (final, frame).
Proof.
  intros step id frame fuel. induction fuel as [|n IH]; intros x; cbn;
    destruct (step x) as [y [e|]] eqn:E; cbn.
  - now apply PExhausted.
  - now apply PSuccess.
  - specialize (IH y). destruct (erased step n y) as [[writes result] final].
    now apply PAgain with (y := y) (error := e).
  - now apply PSuccess.
Qed.

Theorem publication_attempt_bound : forall step budget permit slot writes result output final,
    Publish step budget permit slot writes result output final ->
    1 <= length writes <= budget.
Proof.
  intros step budget permit slot writes result output final H. induction H; cbn; lia.
Qed.

Theorem transfer_progress : forall lower left limit,
    lower <= left <= limit -> left <> lower ->
    lower <= left - 1 <= limit /\ left - 1 < left.
Proof. intros. lia. Qed.

End OwnershipLoops.
