(* SPDX-License-Identifier: Apache-2.0 *)
(* Replay the [three exchanges](../tests/fixtures/graded-exchange.hf) against
   [erased span evaluation](../rocq/graded_cbv_erasure.v). *)
From Stdlib Require Import List ZArith Lia.
Require Import graded_cbv_span_carrier graded_cbv graded_cbv_span graded_cbv_erasure
  graded_pure ExchangeWords.
Import ListNotations GradedPure GradedCbv GradedCbvSpan GradedCbvErasure HoldFast_GradedExchange.

Module GradedExchange.
Import GradedByte.
Local Abbreviation read := (holdfast_int_to_nat 0).
Local Abbreviation add := (holdfast_int_wrap_add 0).

Definition action name q fresh failure :=
  {| binder_grade := (name, q); start := at_index 1; GradedCbvSpan.length := at_index 2;
     element := at_index 0; replacement := fresh; failure_after_write := failure |}.
Definition bound mode := match mode with ExactMode => 2 | BoundMode => 3 end.
Definition calls mode x y z stop :=
  [action 1 (bound mode) x None;
   action 2 0 y (if holdfast_int_eq 0 x stop then Some 1 else None);
   action 3 1 z None].
Definition body := IndexAdd (twice 1) (IndexVar 3).
Definition run mode owner x y z stop :=
  evaluate_erased_span_sequence (calls mode x y z stop) (fun _ => 0) body owner.
Definition write owner x := span_write owner (at_index 1) x.
Definition prior owner := span_read owner (at_index 1).
Definition ready owner := usable_slice store_prefix owner = true.

Theorem retained_arguments mode x y z stop :
  keep_nonzero_parameters (map binder_grade (calls mode x y z stop)) = [1; 3] /\
  (exists cert, infer_with (mode_allowsb mode) []
    (natural_telescope (map binder_grade (calls mode x y z stop)) body) = Some cert).
Proof. destruct mode; split; try reflexivity; eexists; reflexivity. Qed.

Theorem erase_sequence mode owner x y z stop :
  run mode owner x y z stop =
    evaluate_span_sequence (calls mode x y z stop) (fun _ => 0) body owner /\
  span_descriptor (final_state (run mode owner x y z stop)) = span_descriptor owner /\
  (forall i, holdfast_int_ne 4 (at_index 1) i = true ->
    span_read (final_state (run mode owner x y z stop)) i = span_read owner i).
Proof.
  destruct (proj2 (retained_arguments mode x y z stop)) as [cert ok].
  destruct (cbv_span_erasure_preserves_owner_and_frame mode _ _ _ _ (fun _ => 0) owner ok)
    as [agree [descriptor [frame _]]].
  split; [exact agree |]. split; [exact descriptor |].
  intros i outside. apply frame. intros a present.
  cbn [calls In] in present. destruct present as [<-|[<-|[<-|[]]]]; exact outside.
Qed.

Definition events x : list (observation span_event) :=
  [ArgumentEvent (SliceBorrowed (at_index 1) (at_index 2));
   ArgumentEvent (ElementWritten (at_index 1) x); ArgumentEvent OwnerRestored].

Lemma step owner name q fresh failure : ready owner ->
  run_slice_argument (action name q fresh failure) owner =
  {| final_state := write owner fresh;
     trace := [SliceBorrowed (at_index 1) (at_index 2);
               ElementWritten (at_index 1) fresh; OwnerRestored];
     result := match failure with Some reason => Failed reason | None => Returned (read (prior owner)) end |}.
Proof.
  intro ok. unfold run_slice_argument.
  assert (H : usable_slice (action name q fresh failure) owner = true) by exact ok.
  rewrite H.
  reflexivity.
Qed.

Definition expected owner x y z stop : execution byte_span (observation span_event) :=
  let prefix := events x ++ [ArgumentReturned (read (prior owner))] ++ events y in
  if holdfast_int_eq 0 x stop then
    {| final_state := write (write owner x) y; trace := prefix; result := Failed 1 |}
  else
    {| final_state := write (write (write owner x) y) z;
       trace := prefix ++ [ArgumentReturned (read x)] ++ events z ++
         [ArgumentReturned (read y); BodyRead 1; BodyRead 1; BodyRead 3];
       result := Returned (holdfast_erased_ExactUse (read (prior owner)) (read y)) |}.

Lemma prior_write owner x : prior (write owner x) = x.
Proof. apply holdfast_Span_Read_write_same. Qed.

Theorem ordered_trace mode owner x y z stop : ready owner ->
  run mode owner x y z stop = expected owner x y z stop.
Proof.
  intro ok. rewrite (proj1 (erase_sequence mode owner x y z stop)).
  unfold evaluate_span_sequence, calls, expected.
  cbn [map evaluate_natural_sequence scoped_argument run_argument].
  unfold sequence_argument. rewrite step by exact ok. cbn [result final_state trace].
  rewrite step by exact ok. destruct (holdfast_int_eq 0 x stop); [reflexivity |].
  cbn [result final_state trace]. rewrite step by exact ok.
  rewrite !prior_write. reflexivity.
Qed.

Theorem emitted_writes mode owner x y z stop : ready owner ->
  holdfast_d11_Sequence_post_dst owner x y z stop = final_state (run mode owner x y z stop).
Proof.
  intro ok. rewrite ordered_trace by exact ok.
  unfold holdfast_d11_Sequence_post_dst, expected.
  destruct (holdfast_int_eq 0 x stop); reflexivity.
Qed.

Theorem last_write mode owner x y z stop : ready owner ->
  prior (final_state (run mode owner x y z stop)) =
    if holdfast_int_eq 0 x stop then y else z.
Proof.
  intro ok. rewrite ordered_trace by exact ok.
  unfold expected. destruct (holdfast_int_eq 0 x stop); apply prior_write.
Qed.

Definition observe (v : holdfast_Result span_byte unit) :=
  match v with inl _ => Failed 1 | inr b => Returned (read b) end.
Definition narrow answer :=
  match answer with Failed e => Failed e | Returned n => Returned (n mod 256) end.

Theorem erased_result mode owner x y z stop : ready owner ->
  observe (holdfast_d11_Sequence owner x y z stop) = narrow (result (run mode owner x y z stop)).
Proof.
  intro ok. rewrite ordered_trace by exact ok. unfold expected, holdfast_d11_Sequence.
  destruct (holdfast_int_eq 0 x stop); [reflexivity |].
  change (Returned (read (add (add (prior owner) (prior owner)) (prior (write (write owner x) y)))) =
          Returned ((read (prior owner) + read (prior owner) + read y) mod 256)).
  rewrite prior_write, !byte_sum. now rewrite Nat.Div0.add_mod_idemp_l.
Qed.

Theorem zero_use_and_reuse a b c :
  holdfast_d0_ExactUse a b c = holdfast_erased_ExactUse a c /\
  holdfast_d1_BoundedUse a b c = holdfast_erased_ExactUse a c /\
  holdfast_erased_ExactUse a c = a + a + c.
Proof.
  rewrite holdfast_erased_ExactUse_correspondence, holdfast_erased_BoundedUse_correspondence.
  repeat split; reflexivity.
Qed.
End GradedExchange.
