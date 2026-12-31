(* SPDX-License-Identifier: Apache-2.0 *)
(* Every word selected by an in-range prologue or epilogue preserves
   the caller's live continuation, regardless of data and register modes. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_bank native_stage0_machine native_stage0_window
  native_stage0_return native_stage0_overflow native_stage0_arguments native_stage0_destination
  native_stage0_activation native_stage0_link.
Import ListNotations NativeStage0IR StageBank StageMachine.
Local Open Scope nat_scope.

Module StageLinkWords.
Import StageActivation StageLink.

Lemma live n r : In r (W.active n) -> In r (W.active 24).
Proof. rewrite !W.live. unfold window. lia. Qed.

Lemma inputs r i cap :
  In r (W.active 24) -> i < 82 -> ordinary (A.load r (N.of_nat i) cap) = true.
Proof.
  assert (check : forallb (fun d => forallb (fun i =>
    ordinary (A.load d i true) && ordinary (A.load d i false)) A.inputs) (W.active 24) = true)
    by (vm_compute; reflexivity).
  intros hit bound. rewrite forallb_forall in check. specialize (check r hit).
  rewrite forallb_forall in check. specialize (check (N.of_nat i)).
  assert (slot : In (N.of_nat i) A.inputs) by (apply in_map; apply in_seq; lia).
  specialize (check slot). apply andb_true_iff in check. now destruct cap.
Qed.

Lemma registers r cap :
  In r (W.active 24) ->
  ordinary (W.store r cap) = true /\ ordinary (W.load r cap) = true /\
  ordinary (W.clear r) = true /\ ordinary (O.move r cap) = true /\ ordinary (A.zero r) = true.
Proof.
  assert (check : forallb (fun d => forallb (fun mode =>
      ordinary (W.store d mode) && ordinary (W.load d mode) && ordinary (W.clear d) &&
      ordinary (O.move d mode) && ordinary (A.zero d)) [true;false]) (W.active 24) = true)
    by (vm_compute; reflexivity).
  intro hit. rewrite forallb_forall in check. specialize (check r hit).
  rewrite forallb_forall in check. specialize (check cap ltac:(destruct cap; simpl; auto)).
  rewrite !andb_true_iff in check. tauto.
Qed.

Lemma spills n child pos r cap :
  O.reserved n child pos -> In r (O.area n child) ->
  ordinary (O.clear r) = true /\ ordinary (O.load r cap) = true.
Proof.
  assert (check : forallb (fun d =>
    ordinary (O.clear d) && ordinary (O.load d true) && ordinary (O.load d false)) O.rows = true)
    by (vm_compute; reflexivity).
  intros reserved hit. rewrite forallb_forall in check.
  specialize (check r (proj1 (O.footprint _ _ _ _ reserved hit))).
  rewrite !andb_true_iff in check. now destruct cap; tauto.
Qed.

Lemma destinations i cap : i < 82 -> ordinary (D.word i cap) = true.
Proof.
  assert (check : forallb (fun d => ordinary (D.word d true) && ordinary (D.word d false))
    (List.seq 0 82) = true) by (vm_compute; reflexivity).
  intro hit. rewrite forallb_forall in check. specialize (check i ltac:(apply in_seq; lia)).
  apply andb_true_iff in check. now destruct cap.
Qed.

Lemma failure e : (e < 32)%N -> ordinary (O.error e) = true.
Proof.
  assert (check : forallb ordinary O.errors = true) by (vm_compute; reflexivity).
  intro hit. rewrite forallb_forall in check. apply check. apply in_map.
  apply in_map_iff. exists (N.to_nat e). rewrite N2Nat.id,in_seq. lia.
Qed.

Lemma mapped {X} (f : X -> N) xs :
  (forall x, In x xs -> ordinary (f x) = true) -> forallb ordinary (map f xs) = true.
Proof.
  rewrite forallb_forall. intros H w hit. apply in_map_iff in hit as [x [<- h]]. now apply H.
Qed.

Lemma sweep n child pos :
  O.reserved n child pos -> forallb ordinary (O.clean n child) = true.
Proof. intros R. apply mapped. intros r hit. exact (proj1 (spills _ _ _ _ false R hit)). Qed.

Theorem prefix compact n child b args s pos cold :
  O.reserved n child pos -> A.region n cold pos -> arguments compact args <= n ->
  forallb ordinary (A.prefix compact n child b args s) = true.
Proof.
  intros R [[_ [width _]] _] bound.
  unfold A.prefix,O.prefix. rewrite (proj1 (W.selection _ _)),!forallb_app,!andb_true_iff.
  split.
  - split; [|exact (sweep _ _ _ R)]. apply mapped. intros r hit.
    exact (proj1 (registers r _ (live _ _ hit))).
  - apply mapped. intros r hit. unfold A.choose.
    destruct (nth_error args _) as [k|] eqn:E.
    + apply inputs; [now apply (live child)|]. pose proof (A.actual _ _ _ _ _ bound E). lia.
    + exact (proj2 (proj2 (proj2 (proj2 (registers r false (live _ _ hit)))))).
Qed.

Theorem suffix compact n child src out final s dst u pos cold :
  O.reserved n child pos -> A.region n cold pos ->
  place compact src < child -> place compact dst < n ->
  O.fits n child pos out final u ->
  forallb ordinary (D.suffix compact n child src out final s dst) = true.
Proof.
  intros R [[_ [width _]] _] src_ok dst_ok fits.
  unfold D.suffix,O.suffix. rewrite (proj1 (proj2 (W.selection _ _))),W.wipe_words,
    !forallb_app,(sweep _ _ _ R),!andb_true_iff.
  split.
  - split.
    + unfold O.select. destruct out; [|now rewrite forallb_forall; intros w [<-|[]]; apply failure|reflexivity].
      rewrite forallb_forall. intros w [<-|[]]. destruct (place compact src <? window) eqn:H.
      * apply Nat.ltb_lt in H.
        assert (hit : In (N.of_nat (8+place compact src)) (W.active 24)) by
          (apply W.live; unfold window in *; lia).
        exact (proj1 (proj2 (proj2 (proj2 (registers _ _ hit))))).
      * apply Nat.ltb_ge in H. exact (proj2 (spills n child pos _ _ R (O.location n _ _ (conj H src_ok)))).
    + split; [reflexivity|]. split; apply mapped; intros r hit.
      * exact (proj1 (proj2 (registers _ _ (live _ _ hit)))).
      * exact (proj1 (proj2 (proj2 (registers _ false (live _ _ hit))))).
  - unfold D.finish. destruct (D.result _ _ _ _ _); [|reflexivity].
    rewrite forallb_forall. intros w [<-|[]]. apply destinations. lia.
Qed.

End StageLinkWords.
