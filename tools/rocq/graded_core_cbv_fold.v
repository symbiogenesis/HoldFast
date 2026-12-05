(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat.
Require Import graded_pure graded_domains graded_cbv graded_cbv_fold graded_core graded_core_erasure.
Import ListNotations GradedPure GradedDomains GradedCbv GradedCbvFold GradedCore GradedCoreErasure.

Module GradedCoreCbvFold.

Fixpoint embed_index {D : JoinDomain} (location : nat -> nat) (subject : index) : cidx D :=
  match subject with
  | IndexVar name => CIdxVar (location name)
  | IndexLit value => CIdxLit value
  | IndexAdd lhs rhs => CIdxAdd (embed_index location lhs) (embed_index location rhs)
  end.

Definition step_location (binders : fold_binders) (location : nat -> nat) (name : nat) : nat :=
  if Nat.eqb name (accumulator binders) then 0
  else if Nat.eqb name (predecessor binders) then 1
  else S (S (location name)).

Definition embed_fold {D : JoinDomain} (binders : fold_binders) (location : nat -> nat)
    (recursive_allowance : grade D) (base step : index) (depth : nat) : cterm D :=
  CFix (predecessor binders) (accumulator binders) recursive_allowance CNat
    (CNatVal (CIdxLit depth)) (CNatVal (embed_index location base))
    (CNatVal (embed_index (step_location binders location) step)).

Fixpoint index_names (subject : index) : list nat :=
  match subject with
  | IndexVar name => [name]
  | IndexLit _ => []
  | IndexAdd lhs rhs => index_names lhs ++ index_names rhs
  end.

Definition value_matches_location {D : JoinDomain} (rho : list (@crval D))
    (location values : nat -> nat) (name : nat) : Prop :=
  nth_error rho (location name) = Some (RNat (values name)).

Definition matches_index_locations {D : JoinDomain} (rho : list (@crval D))
    (location values : nat -> nat) (subject : index) : Prop :=
  forall name, In name (index_names subject) -> value_matches_location rho location values name.

Lemma evaluate_embedded_index : forall D rho location values subject,
  @matches_index_locations D rho location values subject ->
  eval_cidx rho (embed_index location subject) = Some (fst (evaluate_index values subject)).
Proof.
  intros D rho location values subject.
  induction subject as [name|value|lhs IHlhs rhs IHrhs]; intros matched;
    cbn [embed_index eval_cidx evaluate_index].
  - unfold matches_index_locations, value_matches_location in matched.
    now rewrite (matched name (or_introl eq_refl)).
  - reflexivity.
  - rewrite IHlhs, IHrhs.
    + now destruct (evaluate_index values lhs), (evaluate_index values rhs).
    + intros name member. apply matched, in_or_app. now right.
    + intros name member. apply matched, in_or_app. now left.
Qed.

Lemma fold_step_preserves_locations : forall D rho binders location values step iteration previous,
  (forall name, In name (index_names step) -> name <> accumulator binders ->
    name <> predecessor binders -> @value_matches_location D rho location values name) ->
  matches_index_locations (RNat previous :: RNat iteration :: rho)
    (step_location binders location) (step_values binders values iteration previous) step.
Proof.
  intros D rho binders location values step iteration previous matched name member.
  unfold value_matches_location, step_location, step_values, extend_values.
  destruct (Nat.eqb name (accumulator binders)) eqn:acc;
    destruct (Nat.eqb name (predecessor binders)) eqn:pred; cbn; try reflexivity.
  apply matched; [exact member | now apply Nat.eqb_neq | now apply Nat.eqb_neq].
Qed.

Theorem core_fix_agrees_with_counted_fold :
  forall D rho binders location values recursive_allowance base step depth fuel,
  @matches_index_locations D rho location values base ->
  (forall name, In name (index_names step) -> name <> accumulator binders ->
    name <> predecessor binders -> @value_matches_location D rho location values name) ->
  eval_cterm (S (S fuel)) rho (embed_fold binders location recursive_allowance base step depth) =
    Some (RNat (fst (evaluate_fold binders values base step depth))).
Proof.
  intros D rho binders location values recursive_allowance base step depth fuel base_matched step_matched.
  cbn [embed_fold eval_cterm eval_cidx option_map].
  rewrite (evaluate_embedded_index _ _ _ _ base base_matched).
  unfold evaluate_fold. destruct (evaluate_index values base) as [initial base_reads].
  induction depth as [|depth IH].
  - reflexivity.
  - cbn [evaluate_steps]. destruct (evaluate_steps binders values step depth initial)
      as [previous reads].
    cbn in IH |- *. rewrite IH.
    rewrite (evaluate_embedded_index _ _ _ _ step
      (fold_step_preserves_locations _ _ binders _ _ step depth previous step_matched)).
    now destruct (evaluate_index (step_values binders values depth previous) step).
Qed.

Example core_fix_returns_counted_value_with_repeated_accumulator :
  eval_cterm 2 [@RNat NatExactJoin 3]
    (@embed_fold NatExactJoin trial_binders (fun _ => 0) 2 trial_base trial_step 2) = Some (RNat 22).
Proof. reflexivity. Qed.

Lemma erased_nat_slots_agree : forall D slots location subject,
  @eval_ecidx D (map EVNat slots) (embed_index location subject) =
  @eval_cidx D (map RNat slots) (embed_index location subject).
Proof.
  intros D slots location subject. induction subject as [x|n|l IHl r IHr].
  - cbn [embed_index eval_ecidx eval_cidx]. rewrite !nth_error_map.
    now destruct (nth_error slots (location x)).
  - reflexivity.
  - cbn [embed_index eval_ecidx eval_cidx]. now rewrite IHl, IHr.
Qed.

Theorem erased_fix_agrees_with_counted_fold :
  forall D env slots binders location values allowance base step depth fuel,
  @matches_index_locations D (map RNat slots) location values base ->
  (forall name, In name (index_names step) -> name <> accumulator binders ->
    name <> predecessor binders -> @value_matches_location D (map RNat slots) location values name) ->
  @eval_ecterm D (S (S fuel)) (map EVNat slots)
    (erase_cterm env (embed_fold binders location allowance base step depth)) =
    Some (EVNat (fst (evaluate_fold binders values base step depth))).
Proof.
  intros D env slots binders location values allowance base step depth fuel base_ok step_ok.
  cbn [embed_fold erase_cterm eval_ecterm eval_ecidx option_map].
  rewrite erased_nat_slots_agree, (evaluate_embedded_index _ _ _ _ base base_ok).
  unfold evaluate_fold. destruct (evaluate_index values base) as [initial base_reads].
  induction depth as [|depth IH]; [reflexivity |].
  cbn [evaluate_steps]. destruct (evaluate_steps binders values step depth initial) as [prev reads].
  cbn in IH |- *. rewrite IH.
  change (EVNat prev :: EVNat depth :: map EVNat slots) with
    (map (@EVNat D) (prev :: depth :: slots)).
  rewrite erased_nat_slots_agree.
  cbn [map].
  rewrite (evaluate_embedded_index _ _ _ _ step
    (fold_step_preserves_locations _ _ binders _ _ step depth prev step_ok)).
  now destruct (evaluate_index (step_values binders values depth prev) step).
Qed.

End GradedCoreCbvFold.
