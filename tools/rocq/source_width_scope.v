(* SPDX-License-Identifier: Apache-2.0 *)
(* Replay [scoped obligations](../../PLAN.md#q25tf). Bounds selected by the
   producer are checked against the premises before accepting coverage.
   A witness must reach a false conclusion through defined, true premises. *)
From Stdlib Require Import List Bool ZArith Lia.
Require Import source_width source_width_decide.
Import ListNotations Width WidthDecision.
Open Scope Z_scope.

Module Scope.

Section Obligation.
Context {g : list column}.

Fixpoint under (ps : list (formula g)) (q : formula g) :=
  match ps with
  | [] => q
  | p :: tail => When p (under tail q)
  end.

Fixpoint holds (ps : list (formula g)) (q : formula g) r : Prop :=
  match ps with
  | [] => means q r true
  | p :: tail => means p r false \/ (means p r true /\ holds tail q r)
  end.

Lemma exact ps q r : means (under ps q) r true <-> holds ps q r.
Proof.
  induction ps as [|p ps IH]; cbn [under holds means]; [reflexivity|].
  rewrite IH. tauto.
Qed.

Definition typed (r : list Z) := Forall2 (fun c x => fits (kind c) x = true) g r.
Definition satisfied ps q := forall r, typed r -> holds ps q r.

(* A producer may use any initial segment of the premises to restrict the
   search. All remaining rows must be discharged by that prefix alone.
   Nothing after a partial operation can justify skipping the operation. *)
Fixpoint skipped (ps : list (formula g)) r : Prop :=
  match ps with
  | [] => False
  | p :: tail => means p r false \/ (means p r true /\ skipped tail r)
  end.

Definition bounds ps := forall r, typed r -> skipped ps r \/ valuation g r.

Lemma limit p ps r b : direct p r = Some b ->
  (b = true -> skipped ps r \/ valuation g r) ->
  skipped (p :: ps) r \/ valuation g r.
Proof.
  intros D H. apply direct_exact in D. destruct b.
  - specialize (H eq_refl). cbn [skipped]. tauto.
  - now left; left.
Qed.

Lemma skip ps tail q r : skipped ps r -> holds (ps ++ tail) q r.
Proof.
  induction ps; cbn [skipped app holds]; tauto.
Qed.

Lemma legal_typed r : valuation g r -> typed r.
Proof.
  unfold valuation, typed. intro H. induction H; constructor; tauto || apply H.
Qed.

Theorem restrict ps tail q : bounds ps ->
  (valid (under (ps ++ tail) q) <-> satisfied (ps ++ tail) q).
Proof.
  intro B. split.
  - intros H r T. destruct (B r T) as [S|V].
    + now apply skip.
    + apply exact, H, V.
  - intros H r V. apply exact, H, legal_typed, V.
Qed.

(* Linear-time replay of a canonical cover, avoiding quadratic membership
   tests for a trace generated in the reference order. *)
Definition cover ps q := forallb (passes (under ps q)) (rows g).
Theorem coverage ps tail q : bounds ps ->
  (cover (ps ++ tail) q = true <-> satisfied (ps ++ tail) q).
Proof.
  intros B. rewrite <- (restrict ps tail q B).
  unfold cover, valid. rewrite forallb_forall.
  setoid_rewrite exhaustive. setoid_rewrite passes_exact. reflexivity.
Qed.

Definition witness (ps : list (formula g)) (q : formula g) r :=
  admissible g r && forallb (fun p => passes p r) ps && passes (Neg q) r.

Theorem refutation ps q r : witness ps q r = true <->
  valuation g r /\ Forall (fun p => means p r true) ps /\ means q r false.
Proof.
  unfold witness. rewrite !andb_true_iff, admissible_exact, forallb_forall,
    Forall_forall, passes_exact. cbn [means]. setoid_rewrite passes_exact. tauto.
Qed.

Lemma reaches ps q r : Forall (fun p => means p r true) ps ->
  holds ps q r -> means q r true.
Proof.
  intro H. induction H; cbn [holds]; [auto|].
  intros [N|[_ R]]; [|auto]. apply direct_exact in N, H. congruence.
Qed.

Theorem rejects ps q r : witness ps q r = true -> ~ satisfied ps q.
Proof.
  rewrite refutation. intros [V [P N]] H.
  pose proof (reaches ps q r P (H r (legal_typed r V))) as T.
  apply direct_exact in T, N. congruence.
Qed.

Theorem decision ps tail q : bounds ps ->
  (decide (under (ps ++ tail) q) = Cover (rows g) <-> satisfied (ps ++ tail) q).
Proof. intros. now rewrite exact_decision, restrict. Qed.

End Obligation.

Lemma word_bounds signed top x :
  fits (Word signed top) x = true ->
  minimum signed top <= x <= maximum signed top.
Proof. cbn [fits]. rewrite andb_true_iff, !Z.leb_le. tauto. Qed.

(* Check the producer's proposed box independently of the enumeration. The
   only accepted cuts are initial comparisons of a local with a literal. *)
Ltac check_bounds :=
  intros r T; unfold typed in T;
  repeat match goal with H : Forall2 _ _ _ |- _ => inversion H; subst; clear H end;
  cbn [kind] in *;
  repeat match goal with
  | H : fits Natural _ = true |- _ => apply Z.leb_le in H
  | H : fits (Word _ _) _ = true |- _ => apply word_bounds in H
  end;
  repeat match goal with
  | |- skipped (_ :: _) _ \/ _ =>
    eapply limit; [cbn [direct evaluate source accept fits nth_error test]; reflexivity|];
    let B := fresh "cut" in intro B;
    first [apply Z.ltb_lt in B | apply Z.leb_le in B | apply Z.eqb_eq in B]
  end;
  right; unfold valuation; repeat constructor; cbn [lower upper kind];
  try (apply andb_true_iff; rewrite !Z.leb_le); try apply Z.leb_le;
  repeat match goal with
  | H : context[minimum ?s ?n] |- _ =>
    let k := eval vm_compute in (minimum s n) in change (minimum s n) with k in *
  | H : context[maximum ?s ?n] |- _ =>
    let k := eval vm_compute in (maximum s n) in change (maximum s n) with k in *
  end; lia.

End Scope.
