(* SPDX-License-Identifier: Apache-2.0 *)
(* [Forwarding sessions](../../docs/extensions/quotients-relational-sessions.md#dependent-linear-session-types-and-choreographies). *)

From Stdlib Require Import Lists.List Arith.PeanoNat.
Import ListNotations.

Module Relay.

Record hop := wire { sender : nat; receiver : nat; payload : nat; priority : nat }.

(* Every new send depends on the previous receive. Roles may recur. *)
Fixpoint valid (owner floor : nat) (path : list hop) : bool :=
  match path with
  | [] => true
  | h :: rest =>
      (owner =? sender h) && negb (sender h =? receiver h) &&
      (floor <=? priority h) && valid (receiver h) (S (priority h)) rest
  end%bool.

Inductive op := Send (h : hop) | Receive (h : hop).

Fixpoint code (role : nat) (path : list hop) : list op :=
  match path with
  | [] => []
  | h :: rest =>
      let tail := code role rest in
      if role =? sender h then Send h :: tail
      else if role =? receiver h then Receive h :: tail
      else tail
  end.

Definition bank := nat -> list op.

Definition consume (b : bank) (role : nat) : bank :=
  fun r => if r =? role then tl (b r) else b r.

(* The transport has room for one message. Local steps consult only the
   current endpoint instruction and the message in flight. *)
Inductive step : bank -> option hop -> op -> bank -> option hop -> Prop :=
| emit b h k :
    b (sender h) = Send h :: k ->
    step b None (Send h) (consume b (sender h)) (Some h)
| accept b h k :
    b (receiver h) = Receive h :: k ->
    step b (Some h) (Receive h) (consume b (receiver h)) None.

Inductive run : bank -> option hop -> list op -> bank -> option hop -> Prop :=
| stop b q : run b q [] b q
| advance b q a c p log d s :
    step b q a c p -> run c p log d s -> run b q (a :: log) d s.

Definition matches (b : bank) (path : list hop) := forall r, b r = code r path.

Lemma head owner floor h rest :
  valid owner floor (h :: rest) = true ->
  owner = sender h /\ sender h <> receiver h /\
  valid (receiver h) (S (priority h)) rest = true.
Proof.
  cbn. rewrite !Bool.andb_true_iff, Bool.negb_true_iff, Nat.eqb_eq, Nat.eqb_neq.
  intuition.
Qed.

Lemma unique_sender path owner floor r h k :
  valid owner floor path = true -> code r path = Send h :: k ->
  r = owner /\ exists rest, path = h :: rest.
Proof.
  revert owner floor. induction path as [|a path ih]; intros owner floor ok send.
  - discriminate.
  - destruct (head _ _ _ _ ok) as [eq [_ tail]]. cbn in send.
    destruct (r =? sender a) eqn:left.
    + apply Nat.eqb_eq in left. inversion send; subst. eauto.
    + destruct (r =? receiver a) eqn:right; [discriminate|].
      apply Nat.eqb_neq in right. destruct (ih _ _ tail send). contradiction.
Qed.

Lemma ready b h rest :
  matches b (h :: rest) ->
  step b None (Send h) (consume b (sender h)) (Some h).
Proof.
  intro proj. eapply emit. rewrite proj. cbn. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma pending b h rest :
  sender h <> receiver h -> matches b (h :: rest) ->
  step (consume b (sender h)) (Some h) (Receive h)
    (consume (consume b (sender h)) (receiver h)) None /\
  matches (consume (consume b (sender h)) (receiver h)) rest.
Proof.
  intros diff proj. split.
  - eapply accept. unfold consume.
    assert (ne : (receiver h =? sender h) = false) by (apply Nat.eqb_neq; congruence).
    rewrite ne, proj. cbn. rewrite ne, Nat.eqb_refl. reflexivity.
  - intro r. unfold consume.
    destruct (r =? sender h) eqn:s, (r =? receiver h) eqn:t.
    + apply Nat.eqb_eq in s. apply Nat.eqb_eq in t. congruence.
    + rewrite proj. cbn. rewrite s. reflexivity.
    + rewrite proj. cbn. rewrite s, t. reflexivity.
    + rewrite proj. cbn. rewrite s, t. reflexivity.
Qed.

Fixpoint schedule (path : list hop) : list op :=
  match path with
  | [] => []
  | h :: rest => Send h :: Receive h :: schedule rest
  end.

Theorem complete path owner floor b :
  valid owner floor path = true -> matches b path ->
  exists d, run b None (schedule path) d None /\ (forall r, d r = []).
Proof.
  revert owner floor b. induction path as [|h rest ih]; intros owner floor b ok proj.
  - exists b. split; [constructor|exact proj].
  - destruct (head _ _ _ _ ok) as [_ [diff tail]].
    destruct (pending _ _ _ diff proj) as [take next].
    destruct (ih _ _ _ tail next) as [d [steps done]].
    exists d. split; [|assumption]. cbn.
    econstructor; [exact (ready _ _ _ proj)|]. econstructor; eassumption.
Qed.

(* Any run, even when stopped between sending and receiving, is a prefix
   of the same complete schedule. No fairness or successful run is assumed. *)
Theorem prefixes path owner floor b log d q :
  valid owner floor path = true -> matches b path -> run b None log d q ->
  exists suffix final, schedule path = log ++ suffix /\
    run d q suffix final None /\ (forall r, final r = []).
Proof.
  revert owner floor b log. induction path as [|a rest ih]; intros owner floor b log ok proj steps.
  - inversion steps; subst.
    + exists [], d. repeat split; [constructor|exact proj].
    + match goal with H : step _ _ _ _ _ |- _ => inversion H; subst end.
      match goal with H : b _ = _ |- _ => rewrite proj in H; discriminate end.
  - destruct (head _ _ _ _ ok) as [_ [diff tail]].
    destruct (pending _ _ _ diff proj) as [take next].
    inversion steps; subst.
    + destruct (complete _ _ _ _ ok proj) as [f [finish done]].
      exists (schedule (a :: rest)), f. auto.
    + match goal with H : step _ _ _ _ _ |- _ => inversion H; subst end.
      match goal with H : b _ = _ |- _ =>
        rewrite proj in H; destruct (unique_sender _ _ _ _ _ _ ok H) as [_ [? same]];
        inversion same; subst end.
      match goal with H : run _ (Some _) _ _ _ |- _ => inversion H; subst end.
      * destruct (complete _ _ _ _ tail next) as [f [finish done]].
        eexists _, f. split; [reflexivity|].
        split; [econstructor; eassumption|assumption].
      * match goal with H : step _ (Some _) _ _ _ |- _ => inversion H; subst end.
        match goal with H : run _ None _ _ _ |- _ =>
          destruct (ih _ _ _ _ tail next H) as [suffix [f [eq more]]] end.
        exists suffix, f. split; [cbn; rewrite eq; reflexivity|exact more].
Qed.

Theorem exact_length path : length (schedule path) = 2 * length path.
Proof.
  induction path; [reflexivity|]. cbn [schedule length]. rewrite IHpath, Nat.mul_succ_r.
  rewrite Nat.add_comm. reflexivity.
Qed.

End Relay.
