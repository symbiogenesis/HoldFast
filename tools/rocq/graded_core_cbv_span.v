(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List.
Require Import graded_pure graded_domains graded_core graded_core_source graded_cbv graded_cbv_span_carrier
  graded_cbv_span graded_core_meta_base graded_core_erasure.
Import ListNotations GradedDomains GradedCore GradedCoreSource GradedCbv GradedCbvSpan
  GradedCoreMetaBase GradedCoreErasure.

Module GradedCoreCbvSpan.

Definition core_slice_argument {D : JoinDomain} (allowance : nat -> grade D)
    (argument : slice_argument) : core_cbv_argument D byte_span span_event :=
  {| cbv_param := (fst (binder_grade argument), allowance (snd (binder_grade argument)));
     cbv_run := fun owner =>
       let executed := run_slice_argument argument owner in
       {| core_final_state := final_state executed;
          core_trace := trace executed;
          core_result := match result executed with
                         | Returned value => CoreReturned value
                         | Failed reason => CoreFailed reason
                         end |} |}.

Theorem core_span_sequence_preserves_owner : forall (D : JoinDomain)
    (allowance : nat -> grade D) arguments rho (body : cidx D) owner,
  let final := core_final_state
    (evaluate_core_cbv (map (core_slice_argument allowance) arguments) rho body owner) in
  span_descriptor final = span_descriptor owner /\
  (forall index,
    (forall argument, In argument arguments -> holdfast_int_ne 4 (owner_index argument) index = true) ->
    span_read final index = span_read owner index).
Proof.
  intros D allowance arguments.
  induction arguments as [| argument rest IH]; intros rho body owner.
  - cbn. split; reflexivity.
  - pose proof (scoped_argument_preserves_owner argument owner) as preserved.
    cbn [map evaluate_core_cbv core_slice_argument cbv_run].
    destruct (run_slice_argument argument owner) as [after events outcome].
    cbn [final_state trace result core_final_state core_trace core_result] in *.
    destruct preserved as [descriptor frame].
    destruct outcome as [value | reason]; cbn [core_final_state].
    + destruct (IH (RNat value :: rho) body after) as [rest_descriptor rest_frame].
      split; [now rewrite rest_descriptor |].
      intros index outside.
      rewrite rest_frame by (intros later member; apply outside; now right).
      apply frame, outside. now left.
    + split; [exact descriptor |].
      intros index outside. apply frame, outside. now left.
Qed.

Definition continue_scoped_argument (evaluated : execution byte_span span_event)
    (consume : nat -> option nat) : execution byte_span span_event :=
  match result evaluated with
  | Failed _ => evaluated
  | Returned payload =>
      {| final_state := final_state evaluated;
         trace := trace evaluated;
         result := match consume payload with Some n => Returned n | None => Failed 0 end |}
  end.

Definition select_span_sample {D : JoinDomain} fuel (consumer : cterm D)
    (source_input : nat -> list (@crval D)) (sample : nat) : option nat :=
  match eval_cterm fuel (source_input sample) consumer with
  | Some (RNat selected) => Some selected
  | _ => None
  end.

Definition select_erased_span_sample {D : JoinDomain} fuel (env : cenv D) (consumer : cterm D)
    (erased_input : nat -> list (@ecval D)) (sample : nat) : option nat :=
  match eval_ecterm fuel (erased_input sample) (erase_cterm env consumer) with
  | Some (EVNat selected) => Some selected
  | _ => None
  end.

Definition evaluate_scoped_consumer {D : JoinDomain} fuel (consumer : cterm D)
    (source_input : nat -> list (@crval D)) executed :=
  continue_scoped_argument executed (select_span_sample fuel consumer source_input).

Definition evaluate_erased_scoped_consumer {D : JoinDomain} fuel (env : cenv D)
    (consumer : cterm D) (erased_input : nat -> list (@ecval D)) executed :=
  continue_scoped_argument executed (select_erased_span_sample fuel env consumer erased_input).

Theorem checked_scoped_consumer_erasure : forall (D : JoinDomain) fuel theta (env : cenv D)
    (consumer : cterm D) rows source_input erased_input executed,
  ErasureDomain D ->
  source_check_core_sub env consumer CNat = Ok rows ->
  erasure_wf_cterm env consumer ->
  (forall payload, EnvRel theta env (hd [] rows) (source_input payload) (erased_input payload)) ->
  (forall payload, result executed = Returned payload ->
    exists value, eval_cterm fuel (source_input payload) consumer = Some (RNat value)) ->
  let erased := evaluate_erased_scoped_consumer fuel env consumer erased_input executed in
  erased = evaluate_scoped_consumer fuel consumer source_input executed /\
  final_state erased = final_state executed.
Proof.
  intros D fuel theta env consumer rows source_input erased_input executed
    domain checked well_formed inputs_related returns.
  unfold evaluate_erased_scoped_consumer, evaluate_scoped_consumer, continue_scoped_argument,
    select_span_sample, select_erased_span_sample.
  destruct executed as [after events outcome].
  cbn [result trace final_state] in *.
  destruct outcome as [payload | reason]; cbn [final_state].
  - destruct (returns payload eq_refl) as [value source].
    destruct (core_source_open_sub_erasure_sound D fuel theta env
      consumer CNat rows _ _ (RNat value) domain checked well_formed
      (inputs_related payload) source) as (erased & evaluated & related).
    inversion related; subst erased.
    now rewrite source, evaluated.
  - split; reflexivity.
Qed.

Definition span_state_agrees (left right : byte_span) : Prop :=
  span_descriptor left = span_descriptor right /\
  forall index, span_read left index = span_read right index.

Definition span_execution_agrees (left right : execution byte_span span_event) : Prop :=
  span_state_agrees (final_state left) (final_state right) /\
  trace left = trace right /\ result left = result right.

Lemma usable_slice_agrees : forall argument left right,
  span_descriptor left = span_descriptor right ->
  usable_slice argument left = usable_slice argument right.
Proof.
  intros argument left right descriptor. destruct left, right. inversion descriptor. now subst.
Qed.

Theorem run_slice_argument_observations_agree : forall argument left right,
  span_state_agrees left right ->
  span_execution_agrees (run_slice_argument argument left) (run_slice_argument argument right).
Proof.
  intros argument left right [descriptor reads].
  unfold run_slice_argument. rewrite (usable_slice_agrees argument left right descriptor).
  destruct (usable_slice argument right); unfold span_execution_agrees;
    cbn [final_state trace result].
  - rewrite !restore_written_slice.
    split.
    + split; [exact descriptor |]. intro index.
      change ((if holdfast_int_eq 4 index (owner_index argument) then replacement argument
        else span_read left index) =
        (if holdfast_int_eq 4 index (owner_index argument) then replacement argument
        else span_read right index)).
      now rewrite (reads index).
    + split; [reflexivity |].
      destruct (failure_after_write argument); [reflexivity |].
      change (Returned (holdfast_int_to_nat 0 (span_read left (owner_index argument))) =
        Returned (holdfast_int_to_nat 0 (span_read right (owner_index argument)))).
      now rewrite (reads (owner_index argument)).
  - repeat split; assumption || reflexivity.
Qed.

Theorem checked_scoped_consumer_observations_agree : forall (D : JoinDomain)
    fuel theta (env : cenv D) (consumer : cterm D) rows left_input right_input left right,
  ErasureDomain D ->
  source_check_core_sub env consumer CNat = Ok rows ->
  erasure_wf_cterm env consumer ->
  span_state_agrees (final_state left) (final_state right) ->
  trace left = trace right ->
  (match result left, result right with
   | Returned left_payload, Returned right_payload =>
       exists erased_input left_value right_value,
         EnvRel theta env (hd [] rows) (left_input left_payload) erased_input /\
         EnvRel theta env (hd [] rows) (right_input right_payload) erased_input /\
         eval_cterm fuel (left_input left_payload) consumer = Some (RNat left_value) /\
         eval_cterm fuel (right_input right_payload) consumer = Some (RNat right_value)
   | Failed left_reason, Failed right_reason => left_reason = right_reason
   | _, _ => False
   end) ->
  let evaluated_left := evaluate_scoped_consumer fuel consumer left_input left in
  let evaluated_right := evaluate_scoped_consumer fuel consumer right_input right in
  span_state_agrees (final_state evaluated_left) (final_state evaluated_right) /\
  trace evaluated_left = trace evaluated_right /\
  result evaluated_left = result evaluated_right.
Proof.
  intros D fuel theta env consumer rows left_input right_input left right
    domain checked well_formed state_agrees trace_agrees outcome.
  destruct left as [left_state left_trace [left_payload | left_reason]];
    destruct right as [right_state right_trace [right_payload | right_reason]];
    cbn [evaluate_scoped_consumer continue_scoped_argument final_state trace result] in *;
    try contradiction.
  - destruct outcome as
      (erased & left_value & right_value & left_related & right_related & left_run & right_run).
    destruct (core_source_open_sub_erasure_sound D fuel theta env
      consumer CNat rows _ _ _ domain checked well_formed left_related left_run)
      as (left_erased & left_evaluated & left_value_related).
    destruct (core_source_open_sub_erasure_sound D fuel theta env
      consumer CNat rows _ _ _ domain checked well_formed right_related right_run)
      as (right_erased & right_evaluated & right_value_related).
    inversion left_value_related; subst left_erased.
    inversion right_value_related; subst right_erased.
    rewrite left_evaluated in right_evaluated.
    split; [exact state_agrees |]. split; [exact trace_agrees |].
    unfold select_span_sample. rewrite left_run, right_run. congruence.
  - split; [exact state_agrees |]. split; [exact trace_agrees |].
    now subst right_reason.
Qed.

Definition evaluate_slice_consumer {D : JoinDomain} fuel (consumer : cterm D)
    (source_input : nat -> list (@crval D)) argument owner :=
  evaluate_scoped_consumer fuel consumer source_input (run_slice_argument argument owner).

Definition evaluate_erased_slice_consumer {D : JoinDomain} fuel (env : cenv D)
    (consumer : cterm D) (erased_input : nat -> list (@ecval D)) argument owner :=
  evaluate_erased_scoped_consumer fuel env consumer erased_input (run_slice_argument argument owner).

Theorem checked_slice_consumer_erasure_preserves_owner : forall (D : JoinDomain) fuel theta (env : cenv D)
    (consumer : cterm D) rows source_input erased_input argument owner,
  ErasureDomain D ->
  source_check_core_sub env consumer CNat = Ok rows ->
  erasure_wf_cterm env consumer ->
  (forall payload, EnvRel theta env (hd [] rows) (source_input payload) (erased_input payload)) ->
  (forall payload, result (run_slice_argument argument owner) = Returned payload ->
    exists value, eval_cterm fuel (source_input payload) consumer = Some (RNat value)) ->
  let erased := evaluate_erased_slice_consumer fuel env consumer erased_input argument owner in
  let final := final_state erased in
  erased = evaluate_slice_consumer fuel consumer source_input argument owner /\
  span_descriptor final = span_descriptor owner /\
  (forall index, holdfast_int_ne 4 (owner_index argument) index = true ->
    span_read final index = span_read owner index).
Proof.
  intros D fuel theta env consumer rows source_input erased_input argument owner
    domain checked well_formed inputs_related returns.
  unfold evaluate_erased_slice_consumer, evaluate_slice_consumer. cbn zeta.
  destruct (checked_scoped_consumer_erasure D fuel theta env consumer rows source_input erased_input
    (run_slice_argument argument owner) domain checked well_formed inputs_related returns) as [agree final].
  split; [exact agree |]. rewrite final. apply scoped_argument_preserves_owner.
Qed.

Definition continue_scoped_execution (executed : execution byte_span span_event)
    (continue : nat -> byte_span -> execution byte_span span_event) :=
  match result executed with
  | Failed _ => executed
  | Returned payload =>
      let next := continue payload (final_state executed) in
      {| final_state := final_state next;
         trace := trace executed ++ trace next;
         result := result next |}
  end.

Theorem checked_scoped_reborrow_observations_agree : forall (D : JoinDomain)
    fuel theta (env : cenv D) (consumer : cterm D) rows source_input next left right,
  ErasureDomain D ->
  source_check_core_sub env consumer CNat = Ok rows ->
  erasure_wf_cterm env consumer ->
  span_state_agrees (final_state left) (final_state right) ->
  trace left = trace right ->
  (match result left, result right with
   | Returned left_extent, Returned right_extent =>
       forall payload, exists erased_input left_value right_value,
         EnvRel theta env (hd [] rows) (source_input left_extent payload) erased_input /\
         EnvRel theta env (hd [] rows) (source_input right_extent payload) erased_input /\
         eval_cterm fuel (source_input left_extent payload) consumer = Some (RNat left_value) /\
         eval_cterm fuel (source_input right_extent payload) consumer = Some (RNat right_value)
   | Failed left_reason, Failed right_reason => left_reason = right_reason
   | _, _ => False
   end) ->
  span_execution_agrees
    (continue_scoped_execution left (fun extent after =>
       evaluate_slice_consumer fuel consumer (source_input extent) next after))
    (continue_scoped_execution right (fun extent after =>
       evaluate_slice_consumer fuel consumer (source_input extent) next after)).
Proof.
  intros D fuel theta env consumer rows source_input next
    [left_state left_trace [left_extent | left_reason]]
    [right_state right_trace [right_extent | right_reason]]
    domain checked well_formed state_agrees trace_agrees outcomes;
    cbn [span_execution_agrees continue_scoped_execution final_state trace result] in *;
    try contradiction.
  - destruct (run_slice_argument_observations_agree next left_state right_state state_agrees)
      as [next_state [next_trace next_result]].
    pose proof (checked_scoped_consumer_observations_agree D fuel theta env consumer rows
      (source_input left_extent) (source_input right_extent)
      (run_slice_argument next left_state) (run_slice_argument next right_state)
      domain checked well_formed next_state next_trace) as agrees.
    assert (related : span_execution_agrees
        (evaluate_slice_consumer fuel consumer (source_input left_extent) next left_state)
        (evaluate_slice_consumer fuel consumer (source_input right_extent) next right_state)).
    { apply agrees. rewrite next_result.
      destruct (result (run_slice_argument next right_state)); [apply outcomes | reflexivity]. }
    destruct related as [final [events outcome]].
    split; [exact final |]. split; [now rewrite trace_agrees, events | exact outcome].
  - now subst right_reason right_trace.
Qed.

Theorem checked_nested_then_slice_erasure : forall (D : JoinDomain) fuel theta (env : cenv D)
    (consumer : cterm D) rows source_input erased_input first second owner,
  ErasureDomain D ->
  source_check_core_sub env consumer CNat = Ok rows ->
  erasure_wf_cterm env consumer ->
  (forall extent payload, EnvRel theta env (hd [] rows)
    (source_input extent payload) (erased_input extent payload)) ->
  (forall extent payload,
    result (run_nested_slice_argument first owner) = Returned extent ->
    result (run_slice_argument second (final_state (run_nested_slice_argument first owner))) = Returned payload ->
    exists value, eval_cterm fuel (source_input extent payload) consumer = Some (RNat value)) ->
  let prefix := run_nested_slice_argument first owner in
  let erased := continue_scoped_execution prefix (fun extent after =>
    evaluate_erased_slice_consumer fuel env consumer (erased_input extent) second after) in
  let final := final_state erased in
  erased = continue_scoped_execution prefix (fun extent after =>
    evaluate_slice_consumer fuel consumer (source_input extent) second after) /\
  span_descriptor final = span_descriptor owner /\
  (forall index,
    holdfast_int_ne 4 (nested_owner_index first) index = true ->
    holdfast_int_ne 4 (owner_index second) index = true ->
    span_read final index = span_read owner index).
Proof.
  intros D fuel theta env consumer rows source_input erased_input first second owner
    domain checked well_formed inputs_related returns.
  pose proof (nested_slice_argument_preserves_owner first owner) as preserved.
  cbn zeta in *.
  destruct (run_nested_slice_argument first owner) as [after events [extent | reason]];
    cbn [continue_scoped_execution final_state result trace] in *;
    destruct preserved as [prefix_descriptor prefix_frame].
  - destruct (checked_slice_consumer_erasure_preserves_owner D fuel theta env consumer rows
      (source_input extent) (erased_input extent) second after domain checked well_formed
      (inputs_related extent) (fun payload => returns extent payload eq_refl))
      as [agrees [suffix_descriptor suffix_frame]].
    rewrite agrees. rewrite agrees in suffix_descriptor, suffix_frame.
    split; [reflexivity |]. split; [now rewrite suffix_descriptor |].
    intros index outside_first outside_second. now rewrite suffix_frame, prefix_frame.
  - split; [reflexivity |]. split; [exact prefix_descriptor |].
    intros index outside_first _. now apply prefix_frame.
Qed.

Theorem checked_lending_loop_erasure_preserves_owner : forall (D : JoinDomain) fuel theta (env : cenv D)
    (consumer : cterm D) rows source_input erased_input steps accept owner,
  ErasureDomain D ->
  source_check_core_sub env consumer CNat = Ok rows ->
  erasure_wf_cterm env consumer ->
  (forall sample, EnvRel theta env (hd [] rows) (source_input sample) (erased_input sample)) ->
  (forall sample, exists selected, eval_cterm fuel (source_input sample) consumer = Some (RNat selected)) ->
  let erased := run_lending_loop steps (select_erased_span_sample fuel env consumer erased_input) accept owner in
  let source := run_lending_loop steps (select_span_sample fuel consumer source_input) accept owner in
  erased = source /\
  span_descriptor (lending_owner erased) = span_descriptor owner /\
  (forall index,
    (forall value, ~ In (ElementWritten index value) (lending_trace erased)) ->
    span_read (lending_owner erased) index = span_read owner index).
Proof.
  intros D fuel theta env consumer rows source_input erased_input steps accept owner
    domain checked well_formed inputs_related returns.
  cbn zeta. split.
  - apply lending_loop_selectors_agree. intro sample.
    destruct (returns sample) as [selected source].
    destruct (core_source_open_sub_erasure_sound D fuel theta env
      consumer CNat rows _ _ (RNat selected) domain checked well_formed (inputs_related sample) source)
      as (erased & evaluated & related).
    inversion related; subst erased.
    unfold select_erased_span_sample, select_span_sample. now rewrite evaluated, source.
  - apply lending_loop_preserves_owner.
Qed.

Definition lending_exit_agrees (left right : lending_exit) : Prop :=
  match left, right with
  | LendingView left_view, LendingView right_view => span_state_agrees left_view right_view
  | _, _ => left = right
  end.

Definition lending_execution_agrees (left right : lending_execution) : Prop :=
  span_state_agrees (lending_owner left) (lending_owner right) /\
  lending_trace left = lending_trace right /\
  lending_exit_agrees (lending_result left) (lending_result right).

Lemma read_only_slice_agrees : forall offset size left right,
  span_state_agrees left right ->
  span_state_agrees (holdfast_Span_ReadOnly _ (span_slice left offset size))
    (holdfast_Span_ReadOnly _ (span_slice right offset size)).
Proof.
  intros offset size left right [descriptor reads]. split.
  - destruct left, right. inversion descriptor. now subst.
  - intro index.
    change (span_read left (holdfast_int_add 4 offset index) =
      span_read right (holdfast_int_add 4 offset index)).
    apply reads.
Qed.

Theorem lending_loop_observations_agree : forall steps left_select right_select accept left right,
  (forall sample, left_select sample = right_select sample) ->
  span_state_agrees left right ->
  lending_execution_agrees (run_lending_loop steps left_select accept left)
    (run_lending_loop steps right_select accept right).
Proof.
  induction steps as [| argument rest IH]; intros left_select right_select accept left right selectors owners.
  - split; [exact owners | split; reflexivity].
  - cbn [run_lending_loop].
    rewrite (usable_slice_agrees argument left right (proj1 owners)).
    destruct (usable_slice argument right); [| split; [exact owners | split; reflexivity]].
    rewrite (proj2 owners (owner_index argument)), selectors.
    destruct (right_select (holdfast_int_to_nat 0 (span_read right (owner_index argument))))
      as [[| selected] |].
    + destruct (run_slice_argument_observations_agree argument left right owners)
        as [after [events outcomes]].
      rewrite outcomes.
      destruct (result (run_slice_argument argument right)).
      * destruct (IH left_select right_select accept _ _ selectors after)
          as [next_owner [next_trace next_result]].
        split; [exact next_owner |]. split; [| exact next_result].
        cbn [lending_trace]. now rewrite events, next_trace.
      * split; [exact after |]. split; [| reflexivity].
        cbn [stop_lending lending_trace]. now rewrite events.
    + destruct accept.
      * split; [exact owners |]. split; [reflexivity |].
        apply read_only_slice_agrees. exact owners.
      * split; [exact owners | split; reflexivity].
    + split; [exact owners | split; reflexivity].
Qed.

Theorem checked_lending_loop_observations_agree : forall (D : JoinDomain)
    fuel theta (env : cenv D) (consumer : cterm D) rows
    left_input right_input erased_input steps accept left right,
  ErasureDomain D ->
  source_check_core_sub env consumer CNat = Ok rows ->
  erasure_wf_cterm env consumer ->
  (forall sample, EnvRel theta env (hd [] rows) (left_input sample) (erased_input sample)) ->
  (forall sample, EnvRel theta env (hd [] rows) (right_input sample) (erased_input sample)) ->
  (forall sample, exists selected, eval_cterm fuel (left_input sample) consumer = Some (RNat selected)) ->
  (forall sample, exists selected, eval_cterm fuel (right_input sample) consumer = Some (RNat selected)) ->
  span_state_agrees left right ->
  lending_execution_agrees
    (run_lending_loop steps (select_span_sample fuel consumer left_input) accept left)
    (run_lending_loop steps (select_span_sample fuel consumer right_input) accept right).
Proof.
  intros D fuel theta env consumer rows left_input right_input erased_input steps accept left right
    domain checked well_formed left_related right_related left_returns right_returns owners.
  destruct (checked_lending_loop_erasure_preserves_owner D fuel theta env consumer rows
    left_input erased_input steps accept left domain checked well_formed left_related left_returns)
    as [left_erases _].
  destruct (checked_lending_loop_erasure_preserves_owner D fuel theta env consumer rows
    right_input erased_input steps accept right domain checked well_formed right_related right_returns)
    as [right_erases _].
  rewrite <- left_erases, <- right_erases.
  apply lending_loop_observations_agree; [reflexivity | exact owners].
Qed.

Definition continue_lending_execution (executed : execution byte_span span_event)
    (continue : nat -> byte_span -> lending_execution) : lending_execution :=
  let next := match result executed with
              | Returned value => continue value (final_state executed)
              | Failed reason => stop_lending (final_state executed) (LendingFailed reason)
              end in
  {| lending_owner := lending_owner next;
     lending_trace := trace executed ++ lending_trace next;
     lending_result := lending_result next |}.

Theorem checked_nested_then_lending_erasure : forall (D : JoinDomain)
    fuel theta (env : cenv D) (consumer : cterm D) rows
    source_input erased_input first steps accept owner,
  ErasureDomain D ->
  source_check_core_sub env consumer CNat = Ok rows ->
  erasure_wf_cterm env consumer ->
  (forall extent sample, EnvRel theta env (hd [] rows) (source_input extent sample) (erased_input sample)) ->
  (forall extent sample, exists selected,
    eval_cterm fuel (source_input extent sample) consumer = Some (RNat selected)) ->
  let prefix := run_nested_slice_argument first owner in
  let erased := continue_lending_execution prefix (fun _ after =>
    run_lending_loop steps (select_erased_span_sample fuel env consumer erased_input) accept after) in
  let source := continue_lending_execution prefix (fun extent after =>
    run_lending_loop steps (select_span_sample fuel consumer (source_input extent)) accept after) in
  erased = source /\
  span_descriptor (lending_owner erased) = span_descriptor owner /\
  (forall index,
    (forall value, ~ In (ElementWritten index value) (lending_trace erased)) ->
    span_read (lending_owner erased) index = span_read owner index).
Proof.
  intros D fuel theta env consumer rows source_input erased_input first steps accept owner
    domain checked well_formed inputs_related returns.
  pose proof (proj1 (nested_slice_argument_preserves_owner first owner)) as prefix_descriptor.
  pose proof (nested_slice_argument_preserves_trace_frame first owner) as prefix_frame.
  cbn zeta in *.
  destruct (run_nested_slice_argument first owner) as [after events [extent | reason]];
    unfold continue_lending_execution;
    cbn [final_state trace result lending_owner lending_trace lending_result stop_lending] in *.
  - destruct (checked_lending_loop_erasure_preserves_owner D fuel theta env consumer rows
      (source_input extent) erased_input steps accept after domain checked well_formed
      (inputs_related extent) (returns extent)) as [agrees [descriptor frame]].
    split; [now rewrite agrees |]. split; [now rewrite descriptor |].
    intros index outside.
    rewrite frame by (intros value member; apply (outside value), in_or_app; now right).
    apply prefix_frame. intros value member. apply (outside value), in_or_app. now left.
  - split; [reflexivity |]. split; [exact prefix_descriptor |].
    intros index outside. apply prefix_frame.
    intros value member. apply (outside value), in_or_app. now left.
Qed.

Theorem checked_lending_reborrow_observations_agree : forall (D : JoinDomain)
    fuel theta (env : cenv D) (consumer : cterm D) rows source_input erased_input
    steps accept (left right : execution byte_span span_event),
  ErasureDomain D ->
  source_check_core_sub env consumer CNat = Ok rows ->
  erasure_wf_cterm env consumer ->
  (forall extent sample, EnvRel theta env (hd [] rows) (source_input extent sample) (erased_input sample)) ->
  (forall extent sample, exists selected,
    eval_cterm fuel (source_input extent sample) consumer = Some (RNat selected)) ->
  span_state_agrees (final_state left) (final_state right) ->
  trace left = trace right ->
  (match result left, result right with
   | Returned _, Returned _ => True
   | Failed left_reason, Failed right_reason => left_reason = right_reason
   | _, _ => False
   end) ->
  lending_execution_agrees
    (continue_lending_execution left (fun extent after =>
       run_lending_loop steps (select_span_sample fuel consumer (source_input extent)) accept after))
    (continue_lending_execution right (fun extent after =>
       run_lending_loop steps (select_span_sample fuel consumer (source_input extent)) accept after)).
Proof.
  intros D fuel theta env consumer rows source_input erased_input steps accept
    [left_state left_trace [left_extent | left_reason]]
    [right_state right_trace [right_extent | right_reason]]
    domain checked well_formed inputs_related returns owners events outcomes;
    unfold lending_execution_agrees, continue_lending_execution;
    cbn [final_state trace result lending_owner lending_trace lending_result stop_lending] in *;
    try contradiction.
  - destruct (checked_lending_loop_observations_agree D fuel theta env consumer rows
      (source_input left_extent) (source_input right_extent) erased_input steps accept left_state right_state
      domain checked well_formed (inputs_related left_extent) (inputs_related right_extent)
      (returns left_extent) (returns right_extent) owners) as [states [traces exits]].
    split; [exact states |]. split; [| exact exits].
    now rewrite events, traces.
  - subst right_reason right_trace. split; [exact owners | split; reflexivity].
Qed.

Definition slice_box_env {D : JoinDomain} binder (q : grade D) : cenv D :=
  [{| cbinder := binder; cannotation := CBox q CNat; ctype_uses := [] |}].

Definition erased_slice_box {D : JoinDomain} (q : grade D) (payload : nat) : @ecval D :=
  EVBox (if grade_eqb q zero then EVErased else EVNat payload).

Lemma slice_box_env_rel : forall (D : JoinDomain) binder (q : grade D) row payload,
  EnvRel [DNat] (slice_box_env binder q) row [RBox (RNat payload)] [erased_slice_box q payload].
Proof.
  intros D binder q row payload. repeat split.
  intros [| index] entry found _; [| destruct index; discriminate].
  inversion found; subst entry.
  exists (RBox (RNat payload)), (erased_slice_box q payload).
  repeat split. unfold erased_slice_box. cbn [cannotation eval_dcty skipn].
  destruct (grade_eqb_spec D q zero); [subst; apply VR_Box_Zero | apply VR_Box; [assumption | constructor]].
Qed.

Definition evaluate_slice_box {D : JoinDomain} fuel (consumer : cterm D) argument owner :=
  evaluate_slice_consumer fuel consumer (fun payload => [RBox (RNat payload)]) argument owner.

Definition evaluate_erased_slice_box {D : JoinDomain} fuel binder (q : grade D)
    (consumer : cterm D) argument owner :=
  evaluate_erased_slice_consumer fuel (slice_box_env binder q) consumer
    (fun payload => [erased_slice_box q payload]) argument owner.

Theorem checked_slice_box_erasure_preserves_owner : forall (D : JoinDomain) fuel binder (q : grade D)
    (consumer : cterm D) rows argument owner,
  ErasureDomain D ->
  source_check_core_sub (slice_box_env binder q) consumer CNat = Ok rows ->
  erasure_wf_cterm (slice_box_env binder q) consumer ->
  (forall payload, result (run_slice_argument argument owner) = Returned payload ->
    exists value, eval_cterm fuel [RBox (RNat payload)] consumer = Some (RNat value)) ->
  let erased := evaluate_erased_slice_box fuel binder q consumer argument owner in
  let final := final_state erased in
  erased = evaluate_slice_box fuel consumer argument owner /\
  span_descriptor final = span_descriptor owner /\
  (forall index, holdfast_int_ne 4 (owner_index argument) index = true ->
    span_read final index = span_read owner index).
Proof.
  intros D fuel binder q consumer rows argument owner domain checked well_formed returns.
  unfold evaluate_erased_slice_box, evaluate_slice_box.
  eapply checked_slice_consumer_erasure_preserves_owner with (theta := [DNat]).
  - exact domain.
  - exact checked.
  - exact well_formed.
  - intro payload. apply slice_box_env_rel.
  - exact returns.
Qed.

End GradedCoreCbvSpan.
