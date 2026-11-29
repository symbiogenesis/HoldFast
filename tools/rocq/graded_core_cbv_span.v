(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List.
Require Import graded_domains graded_core graded_core_source graded_cbv graded_cbv_span_carrier
  graded_cbv_span graded_core_metatheory graded_core_erasure.
Import ListNotations GradedDomains GradedCore GradedCoreSource GradedCbv GradedCbvSpan
  GradedCoreMetatheory GradedCoreErasure.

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

Definition evaluate_scoped_consumer {D : JoinDomain} fuel (consumer : cterm D)
    (source_input : nat -> list (@crval D)) executed :=
  continue_scoped_argument executed (fun payload =>
    match eval_cterm fuel (source_input payload) consumer with
    | Some (RNat value) => Some value
    | _ => None
    end).

Definition evaluate_erased_scoped_consumer {D : JoinDomain} fuel (env : cenv D)
    (consumer : cterm D) (erased_input : nat -> list (@ecval D)) executed :=
  continue_scoped_argument executed (fun payload =>
    match eval_ecterm fuel (erased_input payload) (erase_cterm env consumer) with
    | Some (EVNat value) => Some value
    | _ => None
    end).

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
  unfold evaluate_erased_scoped_consumer, evaluate_scoped_consumer, continue_scoped_argument.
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
