(* SPDX-License-Identifier: Apache-2.0 *)
(* Explain a refusal in the [allocated program](native_stage0_delivery.v#invoke)
   by the earliest rejected access in the reference semantics. This is
   a specification, not a second execution of a denied read. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_depth
  native_stage0_entry native_stage0_authority native_stage0_delivery native_stage0_pipeline.
Import NativeStage0IR StageTrace StageGuard StageDelivery ListNotations.
Local Open Scope nat_scope.

Module StageFault.

Definition access e :=
  match e with
  | Read a _ => (a,None)
  | Write a v => (a,Some v)
  end.

(* Logs are newest first. Search the tail first, keeping the legal prefix
   in the same orientation and omitting the value of a denied read. *)
Fixpoint first p seen :=
  match seen with
  | [] => None
  | e :: prior =>
    match first p prior with
    | Some fault => Some fault
    | None => if permits p e then None else Some (prior,access e)
    end
  end.

Theorem legal p seen : first p seen = None <-> clean p seen = true.
Proof.
  unfold clean. induction seen as [|e seen IH]; [now split|].
  cbn [first forallb]. rewrite andb_true_iff, <- IH.
  destruct (first p seen), (permits p e); intuition discriminate.
Qed.

Theorem earliest p seen prior key :
  first p seen = Some (prior,key) <->
  exists later e, seen = later ++ (e :: prior) /\
    access e = key /\ clean p prior = true /\ permits p e = false.
Proof.
  split.
  - induction seen as [|e seen IH]; [discriminate|]. cbn [first].
    destruct (first p seen) as [[before denied]|] eqn:F.
    + intro E. destruct (IH E) as [tail [event [-> H]]]. exists (e :: tail),event. now split.
    + destruct (permits p e) eqn:D; [discriminate|].
      injection 1 as <- <-. exists [],e. apply legal in F. auto.
  - intros [later [e [-> [<- [P D]]]]]. apply legal in P.
    induction later as [|a later IH]; cbn [app first].
    + now rewrite P,D.
    + now rewrite IH.
Qed.

Definition unrestricted : Policy := fun _ _ => true.

Lemma unfiltered depth env code st :
  run unrestricted depth env code st [] = traced depth env code st [].
Proof.
  rewrite simulation by reflexivity. unfold select.
  destruct (traced _ _ _ _ _) as [[r seen]|]; [|reflexivity].
  assert (H : clean unrestricted seen = true).
  { unfold clean. apply forallb_forall. intros [] _. all: reflexivity. }
  now rewrite H.
Qed.

Theorem same_trace env d code st :
  check env d code = true ->
  traced d env code st [] = traced d (target env) (output env code) st [].
Proof. intro H. rewrite <- !unfiltered. now apply execution. Qed.

Definition diagnosis p d env code st :=
  match traced d env code st [] with
  | Some (_,seen) => first p seen
  | None => None
  end.

Theorem refusal env d code p st :
  check env d code = true ->
  diagnosis p d env code st = diagnosis p d (target env) (output env code) st /\
  (run p d (target env) (output env code) st [] = None <->
    exists r seen prior key,
      traced d env code st [] = Some (r,seen) /\ first p seen = Some (prior,key)).
Proof.
  intro H. split; [unfold diagnosis; now rewrite (same_trace _ _ _ _ H)|].
  pose proof H as ok. unfold check in ok. apply andb_true_iff in ok as [_ depth].
  rewrite (StageDepth.refusal _ _ _ _ _ depth), (same_trace env d code st) by assumption.
  split.
  - intros [r [seen [e [R [member bad]]]]].
    destruct (first p seen) as [[a b]|] eqn:F.
    + exists r,seen,a,b. split; assumption.
    + apply legal in F. unfold clean in F. rewrite forallb_forall in F. specialize (F _ member). congruence.
  - intros [r [seen [prior [key [R F]]]]]. apply earliest in F as [later [e [-> [_ [_ bad]]]]].
    exists r,(later ++ e :: prior),e. split; [exact R|].
    split; [apply in_or_app; right; now left|exact bad].
Qed.

Theorem no_publication env d code origin history args ranges slots :
  check env d code = true ->
  let st := StageEntry.initial origin history args ranges slots in
  let p := byte_policy origin (fun a => a) (StageEntry.held ranges) in
  StageEntry.invoke origin history args ranges slots d (target env) (output env code) = None <->
  StageEntry.check origin history args = false \/
  (StageEntry.check origin history args = true /\
    exists r seen prior key,
      traced d env code st [] = Some (r,seen) /\ first p seen = Some (prior,key)).
Proof.
  intro H. cbn zeta. rewrite <- (proj2 (refusal _ _ _ _ _ H)).
  unfold check in H. rewrite !andb_true_iff in H. destruct H as [[[_ F] _] _].
  unfold StageEntry.invoke, execute. rewrite F,andb_true_r.
  destruct (StageEntry.check _ _ _); intuition discriminate.
Qed.

Example controls :
  let p : Policy := fun i _ => i <? 8 in
  let prefix := [Read 2 11; Write 3 1] in
  first p (Write 10 6 :: Read 8 99 :: prefix) = Some (prefix,(8,None)) /\
  first p (Read 8 99 :: Write 10 6 :: prefix) = Some (prefix,(10,Some 6%N)) /\
  first p (Read 8 123 :: prefix) = first p (Read 8 99 :: prefix) /\
  first p prefix = None.
Proof. vm_compute. repeat split. Qed.

End StageFault.
