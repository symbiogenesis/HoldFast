(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Wf_nat Bool.Bool.
Require Import handler_async_laws.
Import ListNotations HandlerAsyncLaws.

(* [Checkpoint progress](../../docs/extensions/handlers-async.md#checkpoint-progress).
   The rank counts edges independently of elapsed time. A zero-cost cycle
   without a decision must still fail the certificate. *)
Module HandlerProgress.

Inductive Operation :=
| Work | Wait | Masked | Checkpoint | AwaitReady | AwaitPending | Exit.

Definition decides op :=
  match op with
  | Checkpoint | AwaitReady | AwaitPending | Exit => true
  | _ => false
  end.

Record Site := site {
  operation : Operation;
  charge : nat;
  successors : list nat;
  rank : nat;
  distance : nat
}.

Definition edge_ok (graph : list Site) (s : Site) (pc : nat) :=
  match nth_error graph pc with
  | None => false
  | Some t => decides (operation s) ||
      ((rank t <? rank s) && (charge s + distance t <=? distance s))
  end.

Definition site_ok graph limit s :=
  (distance s <=? limit) &&
  forallb (edge_ok graph s) (successors s) &&
  if decides (operation s) then charge s =? distance s
  else existsb (fun pc =>
    match nth_error graph pc with
    | Some t => charge s + distance t =? distance s
    | None => false
    end) (successors s).

Definition checked graph limit := forallb (site_ok graph limit) graph.

(* A segment stops at the first decision, even for an immediately ready helper. *)
Inductive Segment (graph : list Site) : Site -> nat -> Prop :=
| Final s : decides (operation s) = true -> Segment graph s (charge s)
| Step s pc t time :
    decides (operation s) = false ->
    In pc (successors s) ->
    nth_error graph pc = Some t ->
    Segment graph t time ->
    Segment graph s (charge s + time).

(* Inductive universal branching excludes both dead ends and infinite paths. *)
Inductive Progress (graph : list Site) : Site -> Prop :=
| Done s : decides (operation s) = true -> Progress graph s
| More s :
    successors s <> [] ->
    (forall pc, In pc (successors s) ->
       exists t, nth_error graph pc = Some t /\ Progress graph t) ->
    Progress graph s.

Lemma edge_decreases graph s pc :
  forallb (edge_ok graph s) (successors s) = true ->
  decides (operation s) = false ->
  In pc (successors s) ->
  exists t, nth_error graph pc = Some t /\
            rank t < rank s /\ charge s + distance t <= distance s.
Proof.
  intros H E M. apply forallb_forall with (x := pc) in H; [|exact M].
  unfold edge_ok in H. rewrite E in H.
  destruct (nth_error graph pc) as [t|]; [|discriminate].
  cbn [orb] in H. apply andb_true_iff in H as [A B].
  exists t. split; [reflexivity|]. split.
  - now apply Nat.ltb_lt.
  - now apply Nat.leb_le.
Qed.

Theorem all_schedules_stop graph limit :
  checked graph limit = true ->
  forall s, In s graph -> Progress graph s /\ Segment graph s (distance s).
Proof.
  intros H s M. remember (rank s) as fuel eqn:E.
  revert s E M. induction fuel as [fuel IH] using lt_wf_ind.
  intros s E M. unfold checked in H.
  apply forallb_forall with (x := s) in H; [|exact M].
  unfold site_ok in H. apply andb_true_iff in H as [H Tight].
  apply andb_true_iff in H as [_ Edges].
  destruct (decides (operation s)) eqn:D.
  - apply Nat.eqb_eq in Tight. rewrite <- Tight.
    split; constructor; exact D.
  - assert (Next : forall pc, In pc (successors s) ->
      exists t, nth_error graph pc = Some t /\
        Progress graph t /\ Segment graph t (distance t)).
    { intros pc I. destruct (edge_decreases graph s pc Edges D I) as [t [L [R _]]].
      exists t. split; [exact L|]. apply (IH (rank t)).
      - now rewrite E.
      - reflexivity.
      - eapply nth_error_In. exact L. }
    apply existsb_exists in Tight as [pc [I T]].
    destruct (Next pc I) as [t [L [_ Path]]].
    split.
    + apply More.
      * intro Empty. rewrite Empty in I. contradiction.
      * intros p J. destruct (Next p J) as [u [A [B _]]]. now exists u.
    + rewrite L in T. apply Nat.eqb_eq in T. rewrite <- T.
      eapply Step; eassumption.
Qed.

Theorem segment_bound graph limit :
  checked graph limit = true ->
  forall s time, Segment graph s time -> In s graph ->
    time <= distance s /\ distance s <= limit.
Proof.
  unfold checked. intros H s time Path. induction Path as [s D|s pc t time D I L _ IH];
    intros M; pose proof (proj1 (forallb_forall _ _) H s M) as Ok;
    unfold site_ok in Ok; apply andb_true_iff in Ok as [Ok T];
    apply andb_true_iff in Ok as [Upper Edges]; apply Nat.leb_le in Upper;
    split; try assumption.
  - rewrite D in T. apply Nat.eqb_eq in T. now rewrite T.
  - destruct (edge_decreases graph s pc Edges D I) as [u [A [_ B]]].
    rewrite L in A. inversion A; subst.
    eapply Nat.le_trans; [|exact B]. apply Nat.add_le_mono_l.
    apply IH. eapply nth_error_In. exact L.
Qed.

Theorem cancellation_paths graph bounds terminal :
  checked graph (b_checkpoint bounds) = true ->
  b_terminal_min bounds <= terminal ->
  forall s time delivery, In s graph -> Segment graph s time ->
    delivery <= b_deliver bounds ->
    (forall tail, tail <= b_cancel_suffix bounds -> delivery + time + tail <= terminal) /\
    (forall remaining tail, remaining <= b_normal_remaining bounds ->
      tail <= b_tail bounds -> delivery + time + (remaining + tail) <= terminal) /\
    (forall cleanup, cleanup <= b_unstarted_suffix bounds -> delivery + time + cleanup <= terminal).
Proof.
  intros H Bound s time delivery M Path Delivery.
  destruct (segment_bound _ _ H s time Path M) as [L R].
  assert (Decision : delivery + time <= b_decide bounds).
  { apply Nat.add_le_mono; [exact Delivery|]. eapply Nat.le_trans; eassumption. }
  pose proof (proj1 ha_terminal_bound_sound bounds terminal) as End.
  split.
  - intros. apply End; [exact Bound|]. apply EPCancel; assumption.
  - split; intros; apply End; try exact Bound.
    + apply EPCommit; assumption.
    + apply EPUnstarted; assumption.
Qed.

End HandlerProgress.
