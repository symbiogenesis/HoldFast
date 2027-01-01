(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool.
Require Import sync_core source_safety_resources source_safety source_safety_ranges
  source_safety_protected.
Import ListNotations SyncCore SourceResources SourceSafety RangeLoans.

(* The [exclusive child](../../docs/assurance/source-theory.md#mixed-ranges-across-opaque-calls)
   can update a backed cell without temporarily restoring its parent. *)
Module ExclusiveChild.

Definition loan p id token := mkLoan id p false true true token.
Definition matches p id token x :=
  (ln_parent x =? p) && (ln_id x =? id) && (ln_duty x =? token) &&
  negb (ln_shared x) && ln_local x && ln_active x.

Definition permits d p id token :=
  match lookup_init (d_init d) p, lookup_owner (d_owners d) p with
  | Some Init, Some OwnerSuspended =>
      existsb (matches p id token) (d_loans d) && existsb (Nat.eqb token) (d_duties d)
  | _, _ => false
  end.

Lemma exact_match p id token x : matches p id token x = true <-> x = loan p id token.
Proof.
  destruct x as [i q s l a t]. unfold matches, loan. cbn.
  rewrite !andb_true_iff, !Nat.eqb_eq, negb_true_iff.
  split; [intros [[[[[-> ->] ->] ->] ->] ->]; reflexivity|].
  now injection 1 as -> -> -> -> -> ->.
Qed.

Theorem policy d p id token : resources d ->
  (permits d p id token = true <->
    lookup_init (d_init d) p = Some Init /\ In (loan p id token) (d_loans d)).
Proof.
  intro ok. unfold permits. split.
  - destruct (lookup_init (d_init d) p) as [[|]|], (lookup_owner (d_owners d) p) as [[| |]|];
      try discriminate.
    rewrite andb_true_iff, existsb_exists.
    intros [[x [part eq]] _]. apply exact_match in eq. subst x. now split.
  - intros [init part]. pose proof (suspended _ ok _ part) as busy.
    cbn [loan ln_parent] in busy. rewrite init, busy, andb_true_iff, !existsb_exists.
    split.
    + exists (loan p id token). now split; [|apply exact_match].
    + exists token. split; [|apply Nat.eqb_refl].
      apply (Permutation_in _ (exact_duties _ ok)).
      exact (in_map ln_duty _ _ part).
Qed.

Definition get st d p id token :=
  if permits d p id token then store_get p st else None.
Definition put st d p id token v :=
  if permits d p id token then Some (store_set p v st) else None.

Theorem access sig st d p id token v :
  represented st d -> lookup_init (d_init d) p = Some Init ->
  In (loan p id token) (d_loans d) ->
  exists old after,
    get st d p id token = Some old /\ store_get p st = Some old /\
    put st d p id token v = Some after /\
    represented after d /\ get after d p id token = Some v /\
    (forall q, q <> p -> store_get q after = store_get q st) /\
    eval_cmd sig after d (CRead p) = None /\
    eval_cmd sig after d (CWrite p (VNat v)) = None /\
    (forall other, In other (d_loans d) -> ln_parent other = p -> other = loan p id token).
Proof.
  intros [back ok] init part. destruct (back _ init) as [old got].
  exists old, (store_set p v st).
  assert (allowed : permits d p id token = true) by (apply (policy _ _ _ _ ok); auto).
  unfold get, put. rewrite allowed, got, store_get_set_eq.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - split; [|exact ok]. intros q ready. destruct (Nat.eq_dec q p) as [->|ne].
    + exists v. apply store_get_set_eq.
    + rewrite store_get_set_neq by assumption. now apply back.
  - split; [reflexivity|]. split; [intros; now apply store_get_set_neq|].
    pose proof (suspended _ ok _ part) as busy. cbn [loan ln_parent] in busy.
    split.
    + cbn [eval_cmd]. unfold owner_can_read. rewrite busy.
      destruct (has_only_shared_loans_for p (d_loans d)) eqn:sharing; [|reflexivity].
      apply (shared _ _ ok) in sharing. destruct sharing as [_ all].
      discriminate (all _ part eq_refl).
    + split; [cbn [eval_cmd]; now rewrite busy|].
      intros x member same. destruct (Nat.eq_dec id (ln_id x)) as [eq|ne].
      * exact (LoanFrame.same_key _ _ (unique_loans _ ok) _ _ member part (eq_sym eq)).
      * discriminate (compatible _ ok _ _ part member ne (eq_sym same)).
Qed.

End ExclusiveChild.
