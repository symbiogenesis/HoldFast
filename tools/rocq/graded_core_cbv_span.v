(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List.
Require Import graded_domains graded_core graded_cbv graded_cbv_span_carrier graded_cbv_span graded_core_erasure.
Import ListNotations GradedDomains GradedCore GradedCbv GradedCbvSpan GradedCoreErasure.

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

End GradedCoreCbvSpan.
