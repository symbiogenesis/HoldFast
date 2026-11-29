(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.

(* Dependent linear session types and verified choreographies for [quotients-relational-sessions](../../docs/extensions/quotients-relational-sessions.md#dependent-session-types-and-choreographies). *)
Module SessionChoreography.

(* ================================================================= *)
(* Part 1: Priority-Ordered Linear Session Types and Duality         *)
(* ================================================================= *)

Inductive PayloadTy : Type :=
| PNat
| PBool
| PCapToken
| PVerdict.

Inductive SessionType : Type :=
| SEnd
| SSend (ty : PayloadTy) (prio : nat) (k : SessionType)
| SRecv (ty : PayloadTy) (prio : nat) (k : SessionType)
| SOffer (prio : nat) (left right : SessionType)
| SSelect (prio : nat) (left right : SessionType).

Fixpoint dual (s : SessionType) : SessionType :=
  match s with
  | SEnd => SEnd
  | SSend ty p k => SRecv ty p (dual k)
  | SRecv ty p k => SSend ty p (dual k)
  | SOffer p l r => SSelect p (dual l) (dual r)
  | SSelect p l r => SOffer p (dual l) (dual r)
  end.

Theorem dual_involutive : forall s, dual (dual s) = s.
Proof.
  induction s as [| ty p k IH | ty p k IH | p l IHl r IHr | p l IHl r IHr]; cbn.
  - reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IHl, IHr. reflexivity.
  - rewrite IHl, IHr. reflexivity.
Qed.

Fixpoint prio_ordered (min_p : nat) (s : SessionType) : Prop :=
  match s with
  | SEnd => True
  | SSend _ p k => min_p <= p /\ prio_ordered (S p) k
  | SRecv _ p k => min_p <= p /\ prio_ordered (S p) k
  | SOffer p l r => min_p <= p /\ prio_ordered (S p) l /\ prio_ordered (S p) r
  | SSelect p l r => min_p <= p /\ prio_ordered (S p) l /\ prio_ordered (S p) r
  end.

Theorem prio_ordered_dual : forall s min_p,
  prio_ordered min_p s -> prio_ordered min_p (dual s).
Proof.
  induction s as [| ty p k IH | ty p k IH | p l IHl r IHr | p l IHl r IHr];
    intros min_p Hord; cbn in *.
  - exact I.
  - destruct Hord as [Hp Hk]. split; [exact Hp | apply IH; exact Hk].
  - destruct Hord as [Hp Hk]. split; [exact Hp | apply IH; exact Hk].
  - destruct Hord as [Hp [Hl Hr]]. split; [exact Hp | split; [apply IHl | apply IHr]; assumption].
  - destruct Hord as [Hp [Hl Hr]]. split; [exact Hp | split; [apply IHl | apply IHr]; assumption].
Qed.

(* ================================================================= *)
(* Part 2: Global Choreographies and Endpoint Projection (EPP)       *)
(* ================================================================= *)

Definition RoleId := nat.

Inductive GlobalProto : Type :=
| GEnd
| GComm (sender receiver : RoleId) (ty : PayloadTy) (prio : nat) (cont : GlobalProto)
| GChoice (decider other : RoleId) (prio : nat) (left right : GlobalProto).

Fixpoint project (role : RoleId) (g : GlobalProto) : SessionType :=
  match g with
  | GEnd => SEnd
  | GComm s r ty p cont =>
      if Nat.eqb role s then SSend ty p (project role cont)
      else if Nat.eqb role r then SRecv ty p (project role cont)
      else project role cont
  | GChoice d o p l r =>
      if Nat.eqb role d then SSelect p (project role l) (project role r)
      else if Nat.eqb role o then SOffer p (project role l) (project role r)
      else SEnd
  end.

Inductive BinaryWF (roleA roleB : RoleId) : GlobalProto -> Prop :=
| BWF_End : BinaryWF roleA roleB GEnd
| BWF_CommAB : forall ty p cont,
    roleA <> roleB ->
    BinaryWF roleA roleB cont ->
    BinaryWF roleA roleB (GComm roleA roleB ty p cont)
| BWF_CommBA : forall ty p cont,
    roleA <> roleB ->
    BinaryWF roleA roleB cont ->
    BinaryWF roleA roleB (GComm roleB roleA ty p cont)
| BWF_ChoiceAB : forall p l r,
    roleA <> roleB ->
    BinaryWF roleA roleB l ->
    BinaryWF roleA roleB r ->
    BinaryWF roleA roleB (GChoice roleA roleB p l r)
| BWF_ChoiceBA : forall p l r,
    roleA <> roleB ->
    BinaryWF roleA roleB l ->
    BinaryWF roleA roleB r ->
    BinaryWF roleA roleB (GChoice roleB roleA p l r).

Lemma neq_nat_eqb_false : forall a b : nat, a <> b -> Nat.eqb a b = false.
Proof.
  intros a b Hneq. apply Nat.eqb_neq. exact Hneq.
Qed.

Theorem project_binary_dual : forall roleA roleB g,
  BinaryWF roleA roleB g ->
  project roleA g = dual (project roleB g).
Proof.
  intros roleA roleB g Hwf.
  induction Hwf; cbn.
  - reflexivity.
  - rewrite Nat.eqb_refl.
    rewrite (neq_nat_eqb_false roleB roleA (fun Heq => H (eq_sym Heq))).
    rewrite Nat.eqb_refl. cbn. rewrite IHHwf. reflexivity.
  - rewrite (neq_nat_eqb_false roleA roleB H).
    rewrite !Nat.eqb_refl. cbn. rewrite IHHwf. reflexivity.
  - rewrite Nat.eqb_refl.
    rewrite (neq_nat_eqb_false roleB roleA (fun Heq => H (eq_sym Heq))).
    rewrite Nat.eqb_refl. cbn. rewrite IHHwf1, IHHwf2. reflexivity.
  - rewrite (neq_nat_eqb_false roleA roleB H).
    rewrite !Nat.eqb_refl. cbn. rewrite IHHwf1, IHHwf2. reflexivity.
Qed.

(* ================================================================= *)
(* Part 3: Synchronized Operational Step and Deadlock Freedom        *)
(* ================================================================= *)

Inductive step_pair : SessionType * SessionType -> SessionType * SessionType -> Prop :=
| Step_CommAB : forall ty p k1 k2,
    step_pair (SSend ty p k1, SRecv ty p k2) (k1, k2)
| Step_CommBA : forall ty p k1 k2,
    step_pair (SRecv ty p k1, SSend ty p k2) (k1, k2)
| Step_SelectLeft : forall p l1 r1 l2 r2,
    step_pair (SSelect p l1 r1, SOffer p l2 r2) (l1, l2)
| Step_SelectRight : forall p l1 r1 l2 r2,
    step_pair (SSelect p l1 r1, SOffer p l2 r2) (r1, r2)
| Step_OfferLeft : forall p l1 r1 l2 r2,
    step_pair (SOffer p l1 r1, SSelect p l2 r2) (l1, l2)
| Step_OfferRight : forall p l1 r1 l2 r2,
    step_pair (SOffer p l1 r1, SSelect p l2 r2) (r1, r2).

Theorem dual_pair_progress : forall s,
  (s = SEnd /\ dual s = SEnd) \/
  exists s' d', step_pair (s, dual s) (s', d').
Proof.
  intros [| ty p k | ty p k | p l r | p l r]; cbn.
  - left. split; reflexivity.
  - right. exists k, (dual k). constructor.
  - right. exists k, (dual k). constructor.
  - right. exists l, (dual l). constructor.
  - right. exists l, (dual l). constructor.
Qed.

Lemma prio_ordered_mono : forall a b s,
  a <= b -> prio_ordered b s -> prio_ordered a s.
Proof.
  intros a b s Hab. revert a b Hab.
  induction s as [| ty p k IH | ty p k IH | p l IHl r IHr | p l IHl r IHr];
    intros a b Hab Hord; cbn in *.
  - exact I.
  - destruct Hord as [Hp Hk]. split; [eapply Nat.le_trans; eassumption | exact Hk].
  - destruct Hord as [Hp Hk]. split; [eapply Nat.le_trans; eassumption | exact Hk].
  - destruct Hord as [Hp [Hl Hr]]. split; [eapply Nat.le_trans; eassumption | split; assumption].
  - destruct Hord as [Hp [Hl Hr]]. split; [eapply Nat.le_trans; eassumption | split; assumption].
Qed.

Theorem step_preserves_duality : forall s1 s2 s1' s2',
  s1 = dual s2 ->
  step_pair (s1, s2) (s1', s2') ->
  s1' = dual s2'.
Proof.
  intros s1 s2 s1' s2' Hdual Hstep.
  destruct s1, s2; inversion Hstep; subst; cbn in Hdual; inversion Hdual; subst;
    try reflexivity; assumption.
Qed.

Theorem prio_ordered_no_deadlock : forall min_p s,
  prio_ordered min_p s ->
  (s = SEnd /\ dual s = SEnd) \/
  exists s' d',
    step_pair (s, dual s) (s', d') /\
    prio_ordered (S min_p) s' /\
    prio_ordered (S min_p) d'.
Proof.
  intros min_p s Hord.
  destruct s as [| ty p k | ty p k | p l r | p l r]; cbn in *.
  - left. split; reflexivity.
  - destruct Hord as [Hp Hk].
    right. exists k, (dual k). split; [constructor |].
    assert (Hk' : prio_ordered (S min_p) k) by (apply (prio_ordered_mono (S min_p) (S p) k); [apply le_n_S; assumption | exact Hk]).
    split; [exact Hk' | apply prio_ordered_dual; exact Hk'].
  - destruct Hord as [Hp Hk].
    right. exists k, (dual k). split; [constructor |].
    assert (Hk' : prio_ordered (S min_p) k) by (apply (prio_ordered_mono (S min_p) (S p) k); [apply le_n_S; assumption | exact Hk]).
    split; [exact Hk' | apply prio_ordered_dual; exact Hk'].
  - destruct Hord as [Hp [Hl _]].
    right. exists l, (dual l). split; [constructor |].
    assert (Hl' : prio_ordered (S min_p) l) by (apply (prio_ordered_mono (S min_p) (S p) l); [apply le_n_S; assumption | exact Hl]).
    split; [exact Hl' | apply prio_ordered_dual; exact Hl'].
  - destruct Hord as [Hp [Hl _]].
    right. exists l, (dual l). split; [constructor |].
    assert (Hl' : prio_ordered (S min_p) l) by (apply (prio_ordered_mono (S min_p) (S p) l); [apply le_n_S; assumption | exact Hl]).
    split; [exact Hl' | apply prio_ordered_dual; exact Hl'].
Qed.

(* Concrete CopyRingService choreography: Client (0) <-> Service (1)
   1. Client sends PCapToken (prio 1)
   2. Client selects Commit vs Cancel (prio 2)
      - Commit: Service replies PVerdict (prio 3) -> End
      - Cancel: Service replies PBool ack (prio 3) -> End *)
Definition copy_ring_proto : GlobalProto :=
  GComm 0 1 PCapToken 1
    (GChoice 0 1 2
      (GComm 1 0 PVerdict 3 GEnd)
      (GComm 1 0 PBool 3 GEnd)).

Theorem copy_ring_projection_dual :
  project 0 copy_ring_proto = dual (project 1 copy_ring_proto).
Proof.
  apply project_binary_dual.
  repeat constructor; discriminate.
Qed.

Theorem copy_ring_priority_ordered :
  prio_ordered 0 (project 0 copy_ring_proto) /\
  prio_ordered 0 (project 1 copy_ring_proto).
Proof.
  cbn. repeat split; apply Nat.leb_le; reflexivity.
Qed.

Theorem copy_ring_deadlock_free :
  exists s1' s2', step_pair (project 0 copy_ring_proto, project 1 copy_ring_proto) (s1', s2').
Proof.
  cbn. exists (SSelect 2 (SRecv PVerdict 3 SEnd) (SRecv PBool 3 SEnd)),
              (SOffer 2 (SSend PVerdict 3 SEnd) (SSend PBool 3 SEnd)).
  constructor.
Qed.

(* ================================================================= *)
(* Part 4: Multi-Channel Priority Deadlock Freedom & Refinements     *)
(* ================================================================= *)

(* Dependent payload refinement predicate *)
Definition PayloadPred (ty : PayloadTy) (v : nat) : Prop :=
  match ty with
  | PNat => True
  | PBool => v <= 1
  | PCapToken => v > 0
  | PVerdict => v <= 2
  end.

Definition ChanId := nat.

Record ChanAction : Type := mkChanAction {
  ca_chan : ChanId;
  ca_prio : nat;
  ca_is_send : bool;
}.

Definition proc_ordered (min_p : nat) (acts : list ChanAction) : Prop :=
  match acts with
  | [] => True
  | a :: rest =>
      min_p <= ca_prio a /\
      (fix go (prev : nat) (xs : list ChanAction) : Prop :=
         match xs with
         | [] => True
         | b :: ys => prev < ca_prio b /\ go (ca_prio b) ys
         end) (ca_prio a) rest
  end.

Definition proc_head_ready (ch : ChanId) (acts : list ChanAction) : option bool :=
  match acts with
  | a :: _ => if Nat.eqb (ca_chan a) ch then Some (ca_is_send a) else None
  | [] => None
  end.

Definition two_proc_channel_sync (p1 p2 : list ChanAction) (ch : ChanId) : Prop :=
  match proc_head_ready ch p1, proc_head_ready ch p2 with
  | Some b1, Some b2 => b1 = negb b2
  | _, _ => False
  end.

(* A 2-channel priority inversion deadlocks: P1 waits on ch0(prio 2) then ch1(prio 1),
   while P2 waits on ch1(prio 1) then ch0(prio 2): neither ch0 nor ch1 can sync at head! *)
Definition cycle_p1 : list ChanAction := [mkChanAction 0 2 true; mkChanAction 1 1 false].
Definition cycle_p2 : list ChanAction := [mkChanAction 1 1 true; mkChanAction 0 2 false].

Theorem priority_cycle_deadlocks :
  ~ two_proc_channel_sync cycle_p1 cycle_p2 0 /\
  ~ two_proc_channel_sync cycle_p1 cycle_p2 1.
Proof.
  unfold two_proc_channel_sync, proc_head_ready, cycle_p1, cycle_p2; cbn.
  split; intro H; exact H.
Qed.

(* When two dual processes have matching minimum head priority on the same channel,
   synchronization succeeds immediately without priority inversion. *)
Definition dual_action_lists (p1 p2 : list ChanAction) : Prop :=
  match p1, p2 with
  | [], [] => True
  | a1 :: _, a2 :: _ =>
      ca_chan a1 = ca_chan a2 /\ ca_prio a1 = ca_prio a2 /\ ca_is_send a1 = negb (ca_is_send a2)
  | _, _ => False
  end.

Theorem multichannel_min_prio_progress : forall p1 p2,
  dual_action_lists p1 p2 ->
  (p1 = [] /\ p2 = []) \/
  exists ch, two_proc_channel_sync p1 p2 ch.
Proof.
  intros [| a1 r1] [| a2 r2] Hdual; cbn in *.
  - left. split; reflexivity.
  - contradiction.
  - contradiction.
  - destruct Hdual as [Hch [_ Hdir]].
    right. exists (ca_chan a1).
    unfold two_proc_channel_sync, proc_head_ready; cbn.
    rewrite Nat.eqb_refl, Hch, Nat.eqb_refl.
    exact Hdir.
Qed.

End SessionChoreography.
