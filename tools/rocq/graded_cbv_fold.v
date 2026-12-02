(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool.
Require Import graded_pure graded_cbv.
Import ListNotations GradedPure GradedCbv.

Module GradedCbvFold.

Record fold_binders := { predecessor : nat; accumulator : nat }.

Definition step_values (binders : fold_binders) (values : nat -> nat)
    (iteration previous : nat) : nat -> nat :=
  extend_values (extend_values values (predecessor binders) iteration)
    (accumulator binders) previous.

Fixpoint evaluate_steps (binders : fold_binders) (values : nat -> nat)
    (step : index) (depth initial : nat) : nat * list (list nat) :=
  match depth with
  | 0 => (initial, [])
  | S iteration =>
      let '(previous, previous_reads) := evaluate_steps binders values step iteration initial in
      let '(value, reads) := evaluate_index (step_values binders values iteration previous) step in
      (value, reads :: previous_reads)
  end.

Definition evaluate_fold (binders : fold_binders) (values : nat -> nat)
    (base step : index) (depth : nat) : nat * list nat :=
  let '(initial, base_reads) := evaluate_index values base in
  let '(value, step_reads) := evaluate_steps binders values step depth initial in
  (value, base_reads ++ concat (rev step_reads)).

Definition execute_fold {State Event : Type} (binders : fold_binders)
    (values : nat -> nat) (base step : index) (argument : State -> execution State Event)
    (initial : State) : execution State (observation Event) :=
  sequence_argument argument
    (fun depth state =>
      let '(value, reads) := evaluate_fold binders values base step depth in
      {| final_state := state; trace := map BodyRead reads; result := Returned value |})
    initial.

Definition fold_step_context (env : context) (binders : fold_binders) : context :=
  natural_binding (accumulator binders) :: natural_binding (predecessor binders) :: env.

Definition fold_capture_demand (base step : demand) (depth name : nat) : nat :=
  uses base name + depth * uses step name.

Definition check_fold (allowsb : nat -> nat -> bool) (env : context)
    (binders : fold_binders) (base step : index) (depth before previous : nat)
    (capture_allowance : nat -> nat) : bool :=
  let p := predecessor binders in
  let a := accumulator binders in
  match index_demand env base, index_demand (fold_step_context env binders) step with
  | Some base_row, Some step_row =>
      (fresh env p && fresh env a && negb (Nat.eqb p a)) &&
      (allowsb (uses step_row p) before && allowsb (uses step_row a) previous) &&
      forallb (fun entry => allowsb (fold_capture_demand base_row step_row depth (binder entry))
        (capture_allowance (binder entry))) env
  | _, _ => false
  end.

Lemma evaluate_steps_accounted : forall env binders step step_row,
  IndexDemand (fold_step_context env binders) step step_row ->
  forall values depth initial,
    let reads := snd (evaluate_steps binders values step depth initial) in
    length reads = depth /\
    Forall (fun iteration_reads => forall name,
      count_occ Nat.eq_dec iteration_reads name = uses step_row name) reads.
Proof.
  intros env binders step step_row checked values depth.
  induction depth as [|depth IH]; intros initial.
  - cbn. split; constructor.
  - specialize (IH initial).
    cbn [evaluate_steps]. destruct (evaluate_steps binders values step depth initial)
      as [previous previous_reads].
    pose proof (index_reads_match_demand _ _ _ checked
      (step_values binders values depth previous)) as step_count.
    destruct (evaluate_index (step_values binders values depth previous) step)
      as [value reads].
    cbn in *. destruct IH as [previous_length previous_count].
    split; [now rewrite previous_length | now constructor].
Qed.

Lemma constant_iteration_count : forall name count steps,
  Forall (fun reads => count_occ Nat.eq_dec reads name = count) steps ->
  count_occ Nat.eq_dec (concat (rev steps)) name = length steps * count.
Proof.
  intros name count steps every.
  induction every as [|reads steps reads_count steps_count IH]; cbn.
  - reflexivity.
  - rewrite concat_app, count_occ_app, IH. cbn.
    rewrite app_nil_r, reads_count. apply Nat.add_comm.
Qed.

Theorem evaluate_fold_captures : forall env binders base step base_row step_row,
  IndexDemand env base base_row -> IndexDemand (fold_step_context env binders) step step_row ->
  forall values depth name,
    count_occ Nat.eq_dec (snd (evaluate_fold binders values base step depth)) name =
      fold_capture_demand base_row step_row depth name.
Proof.
  intros env binders base step base_row step_row base_checked step_checked values depth name.
  unfold evaluate_fold, fold_capture_demand.
  pose proof (index_reads_match_demand _ _ _ base_checked values name) as base_count.
  destruct (evaluate_index values base) as [initial base_reads].
  pose proof (evaluate_steps_accounted _ _ _ _ step_checked values depth initial) as steps_count.
  destruct (evaluate_steps binders values step depth initial) as [value step_reads].
  cbn in *. destruct steps_count as [step_length step_count].
  rewrite count_occ_app, base_count, (constant_iteration_count name (uses step_row name)),
    step_length; [reflexivity |].
  eapply Forall_impl; [|exact step_count].
  intros reads counted. apply counted.
Qed.

Theorem checked_fold_sound : forall allows allowsb,
  (forall actual allowance, allowsb actual allowance = true -> allows actual allowance) ->
  forall env binders base step depth before previous capture_allowance,
  check_fold allowsb env binders base step depth before previous capture_allowance = true ->
  forall values,
    (forall name, In name (map binder env) ->
      allows (count_occ Nat.eq_dec (snd (evaluate_fold binders values base step depth)) name)
        (capture_allowance name)) /\
    (forall initial,
      let steps := snd (evaluate_steps binders values step depth initial) in
      length steps = depth /\
      Forall (fun reads =>
        allows (count_occ Nat.eq_dec reads (predecessor binders)) before /\
        allows (count_occ Nat.eq_dec reads (accumulator binders)) previous) steps).
Proof.
  intros allows allowsb reflected env binders base step depth before previous capture checked values.
  unfold check_fold in checked.
  destruct (index_demand env base) as [base_row|] eqn:base_checked; [|discriminate].
  destruct (index_demand (fold_step_context env binders) step) as [step_row|] eqn:step_checked;
    [|discriminate].
  apply index_demand_sound in base_checked, step_checked.
  apply andb_true_iff in checked as [binders_checked capture_checked].
  apply andb_true_iff in binders_checked as [_ local_checked].
  apply andb_true_iff in local_checked as [predecessor_checked accumulator_checked].
  split.
  - intros name member. apply in_map_iff in member as [entry [<- member]].
    erewrite evaluate_fold_captures by eassumption.
    apply reflected, (proj1 (forallb_forall _ _) capture_checked), member.
  - intros initial. destruct (evaluate_steps_accounted _ _ _ _ step_checked values depth initial)
      as [step_length counted].
    split; [exact step_length |].
    eapply Forall_impl; [|exact counted].
    intros reads counts. rewrite !counts. split; now apply reflected.
Qed.

Theorem checked_fold_accepts_shorter_depth : forall env binders base step limit depth before previous capture,
  depth <= limit ->
  check_fold Nat.leb env binders base step limit before previous capture = true ->
  check_fold Nat.leb env binders base step depth before previous capture = true.
Proof.
  intros env binders base step limit depth before previous capture within checked.
  unfold check_fold in *.
  destruct (index_demand env base) as [base_row|]; [|discriminate].
  destruct (index_demand (fold_step_context env binders) step) as [step_row|]; [|discriminate].
  apply andb_true_iff in checked as [locals captures].
  rewrite locals. cbn. apply forallb_forall. intros entry member.
  apply Nat.leb_le. apply forallb_forall with (x := entry) in captures; [|exact member].
  apply Nat.leb_le in captures. eapply Nat.le_trans; [|exact captures].
  unfold fold_capture_demand. now apply Nat.add_le_mono_l, Nat.mul_le_mono_r.
Qed.

Theorem execute_fold_preserves_argument : forall State Event binders values base step
    (argument : State -> execution State Event) initial after effects depth value reads,
  argument initial = {| final_state := after; trace := effects; result := Returned depth |} ->
  evaluate_fold binders values base step depth = (value, reads) ->
  execute_fold binders values base step argument initial =
    {| final_state := after;
       trace := map ArgumentEvent effects ++ ArgumentReturned depth :: map BodyRead reads;
       result := Returned value |}.
Proof.
  intros. unfold execute_fold, sequence_argument. rewrite H. cbn. now rewrite H0.
Qed.

Theorem execute_fold_preserves_failure : forall State Event binders values base step
    (argument : State -> execution State Event) initial after effects reason,
  argument initial = {| final_state := after; trace := effects; result := Failed reason |} ->
  execute_fold binders values base step argument initial =
    {| final_state := after; trace := map ArgumentEvent effects; result := Failed reason |}.
Proof.
  intros. unfold execute_fold, sequence_argument. now rewrite H.
Qed.

Definition trial_binders : fold_binders := {| predecessor := 1; accumulator := 2 |}.
Definition trial_captures : context := [natural_binding 4].
Definition trial_base : index := IndexVar 4.
Definition trial_step : index :=
  IndexAdd (IndexAdd (IndexVar 2) (IndexVar 2)) (IndexAdd (IndexVar 4) (IndexVar 1)).

Example zero_depth_runs_base_once :
  check_fold Nat.eqb trial_captures trial_binders trial_base trial_step 0 1 2
    (fun _ => 1) = true /\
  evaluate_fold trial_binders (fun _ => 3) trial_base trial_step 0 = (3, [4]).
Proof. split; reflexivity. Qed.

Example unused_accumulator_keeps_all_iterations :
  check_fold Nat.eqb trial_captures trial_binders trial_base (IndexVar 4) 2 0 0
    (fun _ => 3) = true /\
  evaluate_fold trial_binders (fun _ => 3) trial_base (IndexVar 4) 2 = (3, [4; 4; 4]).
Proof. split; reflexivity. Qed.

Example repeated_accumulator_reuses_the_previous_value :
  check_fold Nat.eqb trial_captures trial_binders trial_base trial_step 2 1 2
    (fun _ => 3) = true /\
  evaluate_fold trial_binders (fun _ => 3) trial_base trial_step 2 =
    (22, [4; 2; 2; 4; 1; 2; 2; 4; 1]).
Proof. split; reflexivity. Qed.

Example rejects_hidden_second_accumulator_read :
  check_fold Nat.eqb trial_captures trial_binders trial_base trial_step 2 1 1
    (fun _ => 3) = false /\
  check_fold Nat.leb trial_captures trial_binders trial_base trial_step 2 1 1
    (fun _ => 3) = false.
Proof. split; reflexivity. Qed.

Example checks_exact_and_bounded_captures :
  check_fold Nat.eqb trial_captures trial_binders trial_base trial_step 2 1 2
    (fun _ => 4) = false /\
  check_fold Nat.leb trial_captures trial_binders trial_base trial_step 2 1 2
    (fun _ => 4) = true /\
  check_fold Nat.leb trial_captures trial_binders trial_base trial_step 2 1 2
    (fun _ => 2) = false.
Proof. repeat split; reflexivity. Qed.

Example rejects_a_captured_name_as_a_step_binder :
  check_fold Nat.eqb trial_captures {| predecessor := 4; accumulator := 2 |}
    trial_base trial_step 2 2 2 (fun _ => 3) = false.
Proof. reflexivity. Qed.

End GradedCbvFold.
