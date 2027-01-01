(* SPDX-License-Identifier: Apache-2.0 *)
(* [Reset observations](../../docs/tooling/model-checking.md#checking-every-edge). *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import source_machine source_machine_progress source_machine_decision
  source_machine_model source_machine_refinement.
Import ListNotations SourceMachine MachineProgress MachineDecision MachineModel MachineRefinement.

Module Observation.

Record recording := sample { start_state : state; events : list event; finish : state }.

Definition replay_run m r :=
  same (reset m) (start_state r) && follows m (start_state r) (events r) (finish r).

Definition seen records e :=
  existsb (fun r => existsb (fun x => identical [x] [e]) (events r)) records.

Definition audit d graph records :=
  match records with
  | [] => false
  | _ :: _ => checked_graph d graph && forallb (replay_run (interpret d)) records &&
                forallb (seen records) graph
  end.

Definition conforms d graph records :=
  let m := interpret d in
  validated d graph /\ records <> [] /\
  (forall r, In r records -> start_state r = reset m /\
    path m (start_state r) (events r) (finish r)) /\
  (forall s a t, reachable m s /\ transition m s a t <->
     exists r, In r records /\ In (s,a,t) (events r)).

Lemma recorded records e : seen records e = true <->
  exists r, In r records /\ In e (events r).
Proof.
  unfold seen. rewrite existsb_exists. split.
  - intros [r [member yes]]. apply existsb_exists in yes as [x [appears eq]].
    apply same_edges in eq. inversion eq; subst. eauto.
  - intros [r [member yes]]. exists r. split; [exact member|].
    apply existsb_exists. exists e. split; [exact yes|]. apply same_edges. reflexivity.
Qed.

Lemma actual m s log t :
  path m s log t -> reachable m s -> forall x a y, In (x,a,y) log ->
  reachable m x /\ transition m x a y.
Proof.
  induction 1 as [s|s b u rest f step more ih]; intros reached x a y member.
  - contradiction.
  - destruct member as [eq|later].
    + inversion eq; subst. auto.
    + apply ih; [eapply Follow; eassumption|assumption].
Qed.

Theorem agreement d graph records : audit d graph records = true -> conforms d graph records.
Proof.
  assert (nonempty : audit d graph records = true -> records <> []).
  { intros passed empty. subst. discriminate. }
  intro passed. specialize (nonempty passed).
  assert (facts : checked_graph d graph = true /\
    (forall r, In r records -> replay_run (interpret d) r = true) /\
    forall e, In e graph -> seen records e = true).
  { destruct records; [contradiction|]. unfold audit in passed.
    rewrite !andb_true_iff, !forallb_forall in passed. tauto. }
  destruct facts as [valid [runs coverage]]. apply validated_graph in valid.
  unfold conforms. split; [assumption|]. split; [assumption|].
  assert (paths : forall r, In r records -> start_state r = reset (interpret d) /\
    path (interpret d) (start_state r) (events r) (finish r)).
  { intros r member. specialize (runs r member). unfold replay_run in runs.
    rewrite andb_true_iff, same_iff, replay in runs. intuition. }
  split; [assumption|]. intros s a t. split.
  - intro edge. apply recorded, coverage.
    destruct valid as [[xs [done eq]] _]. rewrite eq. now apply (exact_edges _ _ _ done).
  - intros [r [member appears]]. destruct (paths r member) as [eq walk].
    eapply actual; [exact walk|rewrite eq; constructor|assumption].
Qed.

Definition spin := resolved [Literal 0] [move (Literal 1) [None]; move (Literal 1) [None]] [] [].
Definition graph : list event := [([0],0,[0]); ([0],1,[0])].
Definition run := sample [0] graph [0].
Theorem controls :
  audit spin graph [run] = true /\
  audit spin graph [] = false /\
  audit spin graph [sample [0] (tl graph) [0]] = false /\
  audit spin graph [sample [1] graph [0]] = false /\
  audit spin graph [run; sample [0] [([0],0,[1])] [1]] = false.
Proof. vm_compute. repeat split. Qed.

End Observation.
