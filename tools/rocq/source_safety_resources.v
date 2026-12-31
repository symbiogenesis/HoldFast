(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool.
Require Import sync_core.
Import ListNotations SyncCore.

(* Each live loan names a parent and has its own outstanding restoration
   token. The [command model](sync_core.v#CmdJudg) admits local exclusive
   loans and shared loans that can survive a returned view. *)
Module SourceResources.

Definition admissible ln :=
  ln_active ln = true /\ (ln_local ln = true \/ ln_shared ln = true).

Record resources d : Prop := {
  unique_loans : NoDup (map ln_id (d_loans d));
  unique_duties : NoDup (d_duties d);
  exact_duties : Permutation (map ln_duty (d_loans d)) (d_duties d);
  live : Forall admissible (d_loans d);
  suspended : forall ln, In ln (d_loans d) ->
    lookup_owner (d_owners d) (ln_parent ln) = Some OwnerSuspended;
  compatible : forall x y, In x (d_loans d) -> In y (d_loans d) ->
    ln_id x <> ln_id y -> ln_parent x = ln_parent y -> ln_shared x = true
}.

Lemma other_owner p l mode owners :
  p <> l -> lookup_owner (set_owner l mode owners) p = lookup_owner owners p.
Proof.
  intros ne. induction owners as [|[k m] rest ih]; cbn.
  - now rewrite (proj2 (Nat.eqb_neq _ _) ne).
  - destruct (Nat.eqb_spec l k) as [->|]; cbn.
    + now rewrite (proj2 (Nat.eqb_neq _ _) ne).
    + destruct (p =? k); auto.
Qed.

Lemma add d ln :
  resources d -> admissible ln ->
  ~ In (ln_id ln) (map ln_id (d_loans d)) ->
  ~ In (ln_duty ln) (d_duties d) ->
  (forall x, In x (d_loans d) -> ln_parent ln = ln_parent x ->
    ln_shared ln = true /\ ln_shared x = true) ->
  resources (add_loan_entry ln d).
Proof.
  intros [ids tokens exacts valid parents sharing] ok fresh unused coexist. constructor; cbn.
  - now constructor.
  - now constructor.
  - now apply perm_skip.
  - now constructor.
  - intros x [<-|member]; [apply lookup_set_owner_eq|].
    destruct (Nat.eq_dec (ln_parent x) (ln_parent ln)) as [->|ne].
    + apply lookup_set_owner_eq.
    + rewrite other_owner by assumption. now apply parents.
  - intros x y [<-|left] [<-|right] ne eq.
    + contradiction.
    + exact (proj1 (coexist _ right eq)).
    + exact (proj2 (coexist _ left (eq_sym eq))).
    + eapply sharing; eassumption.
Qed.

Theorem acquire d ln :
  resources d -> can_acquire ln d = true -> resources (add_loan_entry ln d).
Proof.
  unfold can_acquire. rewrite !andb_true_iff, !negb_true_iff.
  intros ok [[[[active local] id] duty] allowed]. apply add; [assumption|now split; auto| | |].
  - rewrite in_map_iff. intros [x [same member]].
    assert (existsb (fun x => ln_id ln =? ln_id x) (d_loans d) = true).
    { apply existsb_exists. exists x. split; [assumption|now apply Nat.eqb_eq]. }
    congruence.
  - intro member. assert (existsb (Nat.eqb (ln_duty ln)) (d_duties d) = true).
    { apply existsb_exists. exists (ln_duty ln). now split; [|apply Nat.eqb_refl]. }
    congruence.
  - intros x member same. rewrite same, (suspended _ ok x member) in allowed.
    unfold has_only_shared_loans_for in allowed. rewrite !andb_true_iff in allowed.
    destruct allowed as [request [_ others]]. split; [assumption|].
    rewrite forallb_forall in others. specialize (others _ member).
    destruct (proj1 (Forall_forall _ _) (live _ ok) _ member) as [active_x _].
    now rewrite active_x, Nat.eqb_refl in others.
Qed.

Lemma pop_token k xs ys :
  remove_one_nat k xs = Some ys -> Permutation xs (k :: ys).
Proof.
  revert ys. induction xs as [|x xs ih]; intros ys; cbn; [discriminate|].
  destruct (Nat.eqb_spec k x) as [->|]; [injection 1 as <-; reflexivity|].
  destruct (remove_one_nat k xs) as [tail|]; [|discriminate].
  injection 1 as <-. eapply Permutation_trans; [apply perm_skip, ih; reflexivity|apply perm_swap].
Qed.

Lemma pop_many ks xs ys :
  consume_duties_once ks xs = Some ys -> Permutation xs (ks ++ ys).
Proof.
  revert xs. induction ks as [|k rest ih]; intros xs; cbn; [injection 1 as ->; reflexivity|].
  destruct (remove_one_nat k xs) as [tail|] eqn:pop; [|discriminate].
  intro more. eapply Permutation_trans; [exact (pop_token _ _ _ pop)|]. apply perm_skip. now apply ih.
Qed.

Lemma pick id loans x rest : close_single_loan id loans = Some (x,rest) ->
  ln_id x = id /\ Permutation loans (x::rest).
Proof.
  revert x rest. induction loans as [|ln tail ih]; intros x rest; cbn; [discriminate|].
  destruct ((ln_id ln =? id) && ln_active ln) eqn:hit.
  - injection 1 as <- <-. rewrite andb_true_iff, Nat.eqb_eq in hit. now split; [apply hit|].
  - destruct (close_single_loan id tail) as [[a left]|]; [|discriminate].
    injection 1 as <- <-. destruct (ih _ _ eq_refl) as [same perm]. split; [assumption|].
    eapply Permutation_trans; [apply perm_skip; exact perm|apply perm_swap].
Qed.

(* Removing any subset of loans preserves the bijection when the same
   multiset of duties is consumed. This covers non-head loans as well. *)
Lemma drop d removed remaining duties owners :
  resources d -> Permutation (d_loans d) (removed ++ remaining) ->
  Permutation (d_duties d) (map ln_duty removed ++ duties) ->
  (forall x, In x remaining -> lookup_owner owners (ln_parent x) = Some OwnerSuspended) ->
  resources (mkDelta (d_init d) owners remaining duties).
Proof.
  intros [ids tokens exacts valid _ compatible] loans paid parents.
  pose proof (Permutation_map ln_id loans) as indices.
  pose proof (Permutation_map ln_duty loans) as keys.
  rewrite map_app in indices, keys. constructor; cbn.
  - eapply NoDup_app_remove_l. exact (Permutation_NoDup indices ids).
  - eapply NoDup_app_remove_l. exact (Permutation_NoDup paid tokens).
  - apply (Permutation_app_inv_l (map ln_duty removed)).
    eapply Permutation_trans; [symmetry; exact keys|]. now transitivity (d_duties d).
  - apply Forall_forall. intros ln member. apply (proj1 (Forall_forall _ _) valid).
    eapply Permutation_in; [symmetry; exact loans|now apply in_or_app; right].
  - exact parents.
  - intros x y hx hy. apply compatible.
    + eapply Permutation_in; [symmetry; exact loans|now apply in_or_app; right].
    + eapply Permutation_in; [symmetry; exact loans|now apply in_or_app; right].
Qed.

Lemma parent d removed remaining ln :
  resources d -> Permutation (d_loans d) (removed ++ remaining) -> In ln remaining ->
  lookup_owner (d_owners d) (ln_parent ln) = Some OwnerSuspended /\
  has_active_loan_for (ln_parent ln) remaining = true.
Proof.
  intros ok perm member.
  assert (present : In ln (d_loans d)).
  { eapply Permutation_in; [symmetry; exact perm|now apply in_or_app; right]. }
  split; [exact (suspended _ ok ln present)|].
  apply existsb_exists. exists ln. split; [exact member|].
  destruct (proj1 (Forall_forall _ _) (live _ ok) _ present) as [active _].
  now rewrite active, Nat.eqb_refl.
Qed.

Theorem close d id after : resources d -> close_loan_in_delta id d = Some after ->
  resources after /\ d_init after = d_init d.
Proof.
  intros ok. unfold close_loan_in_delta.
  destruct (close_single_loan id (d_loans d)) as [[ln remaining]|] eqn:one; [|discriminate].
  destruct (remove_one_nat _ _) as [duties|] eqn:pop; [|discriminate].
  injection 1 as <-. split; [|reflexivity].
  pose proof (proj2 (pick _ _ _ _ one)) as perm.
  apply (drop d [ln] _ _ _ ok perm (pop_token _ _ _ pop)).
  intros x member. destruct (parent _ [ln] _ _ ok perm member) as [owner active].
  destruct (has_active_loan_for (ln_parent ln) remaining) eqn:more; [exact owner|].
  rewrite other_owner; [assumption|intro eq; rewrite eq in active; congruence].
Qed.

Definition locals := filter (fun ln => ln_active ln && ln_local ln).
Definition kept ex := filter (fun ln => ln_active ln && negb (ln_local ln) &&
  match ex with ExitReturnedLoan => ln_shared ln | _ => true end).

Lemma partition ex loans : Forall admissible loans ->
  Permutation loans (locals loans ++ kept ex loans).
Proof.
  induction 1 as [|x xs [active mode] valid ih]; [reflexivity|].
  unfold locals, kept in *. cbn [filter]. rewrite active. destruct (ln_local x) eqn:local.
  - apply perm_skip. exact ih.
  - assert (shared : ln_shared x = true) by intuition congruence.
    rewrite shared. destruct ex; cbn [andb negb]. all: eapply Permutation_trans;
      [apply perm_skip; exact ih|apply Permutation_middle].
Qed.

Lemma finish ex d clean :
  resources d -> close_non_escaping_loans ex d = Some clean ->
  resources clean /\ d_init clean = d_init d /\ NoActiveLocalLoans clean.
Proof.
  intros ok cleanup.
  pose proof (loan_restoration_all_exits _ _ _ cleanup) as restored.
  unfold close_non_escaping_loans in cleanup.
  destruct (consume_duties_once _ _) as [remaining|] eqn:pay; [|discriminate].
  assert (survivors :
    (match ex with
     | ExitReturnedLoan => filter (fun ln => ln_active ln && negb (ln_local ln) && ln_shared ln) (d_loans d)
     | _ => filter (fun ln => ln_active ln && negb (ln_local ln)) (d_loans d)
     end) = kept ex (d_loans d)).
  { destruct ex; unfold kept; try reflexivity;
      apply filter_ext; intros ln; now rewrite andb_true_r. }
  rewrite survivors in cleanup. injection cleanup as <-. split; [|split; [reflexivity|apply restored]].
  pose proof (partition ex _ (live _ ok)) as perm.
  apply (drop _ _ _ _ _ ok perm (pop_many _ _ _ pay)).
  intros ln member. destruct (parent _ _ _ _ ok perm member) as [owner active].
  rewrite (lookup_restore_owner _ _ _ _ _ owner), active. reflexivity.
Qed.

Lemma absent id loans : Forall admissible loans -> close_single_loan id loans = None ->
  ~ In id (map ln_id loans).
Proof.
  induction 1 as [|x tail [active _] valid ih]; [easy|]. cbn. rewrite active, andb_true_r.
  destruct (Nat.eqb_spec (ln_id x) id); [discriminate|].
  destruct (close_single_loan id tail) as [[ln rest]|]; [discriminate|].
  intuition congruence.
Qed.

Theorem handoff id d p after :
  resources d -> transfer_shared_loan id d = Some (p,after) ->
  resources after /\ d_init after = d_init d /\ NoActiveLocalLoans after /\
  returned_view_parent (VReturnedView id p) after = Some p.
Proof.
  intros ok. unfold transfer_shared_loan.
  destruct (close_single_loan id (d_loans d)) as [[ln rest]|] eqn:one; [|discriminate].
  destruct (ln_local ln && ln_shared ln); [|discriminate].
  destruct (remove_one_nat _ _) as [duties|] eqn:pop; [|discriminate].
  pose proof (proj2 (pick _ _ _ _ one)) as perm.
  assert (remaining : resources (mkDelta (d_init d) (d_owners d) rest duties)).
  { apply (drop d [ln] _ _ _ ok perm (pop_token _ _ _ pop)).
    intros x member. exact (proj1 (parent _ [ln] _ _ ok perm member)). }
  destruct (close_non_escaping_loans _ _) as [clean|] eqn:done; [|discriminate].
  destruct (finish _ _ _ remaining done) as [valid [init no_local]].
  destruct (close_single_loan id (d_loans clean)) as [[x xs]|] eqn:fresh; [discriminate|].
  destruct (existsb _ _) eqn:exists_token; [discriminate|]. injection 1 as <- <-.
  split.
  - apply add; [assumption|now split; auto|exact (absent _ _ (live _ valid) fresh)| |].
    + intro member. apply Bool.diff_false_true. rewrite <- exists_token.
      apply existsb_exists. exists (ln_duty ln). now split; [|apply Nat.eqb_refl].
    + intros x member _. split; [reflexivity|].
      destruct (proj1 (Forall_forall _ _) (live _ valid) _ member) as [_ mode].
      rewrite (no_local _ member) in mode. intuition congruence.
  - split; [exact init|]. split.
    + intros x [<-|member]; [reflexivity|now apply no_local].
    + cbn. rewrite Nat.eqb_refl. cbn. now rewrite !Nat.eqb_refl.
Qed.

End SourceResources.
