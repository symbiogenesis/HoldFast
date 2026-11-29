(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.

(* Step-indexed Interaction Trees in minimal CIC (strictly avoiding coinductive primitives) for [credits-reactive-layouts](../../docs/extensions/credits-reactive-layouts.md#guarded-interaction-trees). *)
Module GuardedITrees.

(* ================================================================= *)
(* Part 1: Parameterized Event Interface & Inductive Horizon ITrees  *)
(* ================================================================= *)

Inductive EchoEvent : Type -> Type :=
| EvRecvPacket : EchoEvent nat
| EvSendPacket (payload : nat) : EchoEvent unit.

Inductive ITree (E : Type -> Type) (R : Type) : Type :=
| ITFuelOut
| ITRet (r : R)
| ITTau (k : ITree E R)
| ITVis (A : Type) (e : E A) (k : A -> ITree E R).

Arguments ITFuelOut {E R}.
Arguments ITRet {E R}.
Arguments ITTau {E R}.
Arguments ITVis {E R A}.

Fixpoint bind {E : Type -> Type} {A B : Type} (t : ITree E A) (f : A -> ITree E B) : ITree E B :=
  match t with
  | ITFuelOut => ITFuelOut
  | ITRet x => f x
  | ITTau k => ITTau (bind k f)
  | ITVis e k => ITVis e (fun ans => bind (k ans) f)
  end.

Fixpoint approx {E : Type -> Type} {R : Type} (n : nat) (t : ITree E R) : ITree E R :=
  match n with
  | 0 => ITFuelOut
  | S m =>
      match t with
      | ITFuelOut => ITFuelOut
      | ITRet r => ITRet r
      | ITTau k => ITTau (approx m k)
      | ITVis e k => ITVis e (fun ans => approx m (k ans))
      end
  end.

(* Coherent family of finite approximations — models coinductive ITrees in minimal CIC *)
Record CoherentITree (E : Type -> Type) (R : Type) : Type := mkCoherentITree {
  it_at : nat -> ITree E R;
  it_coh : forall n, approx n (it_at (S n)) = it_at n;
}.

(* Productive guarded loop unrolling indexed by explicit fuel (no CoFixpoint). *)
Inductive StepF (E : Type -> Type) (S R : Type) : Type :=
| SRet (r : R)
| STau (next : S)
| SVis (A : Type) (e : E A) (cont : A -> S).

Arguments SRet {E S R}.
Arguments STau {E S R}.
Arguments SVis {E S R A}.

Fixpoint guarded_iter {E : Type -> Type} {S R : Type} (fuel : nat) (body : S -> StepF E S R) (st : S) : ITree E R :=
  match fuel with
  | 0 => ITFuelOut
  | S n =>
      match body st with
      | SRet r => ITRet r
      | STau st' => ITTau (guarded_iter n body st')
      | SVis e k => ITVis e (fun ans => guarded_iter n body (k ans))
      end
  end.

(* Pointwise approximation on non-branching `ITVis` continuations is proved via `eutt_n` below *)
Theorem guarded_iter_ret_approx : forall (E : Type -> Type) (St R : Type) n (body : St -> StepF E St R) st r,
  body st = SRet r ->
  approx (S n) (guarded_iter (S (S n)) body st) = guarded_iter (S n) body st.
Proof.
  intros E St R n body st r Hret. cbn. rewrite Hret. reflexivity.
Qed.

(* Note: `approx n (guarded_iter (S n) ...)` holds pointwise; full extensional equality on
   `ITVis` continuations uses `eutt_n` (avoiding `funext` in minimal CIC!). *)

(* ================================================================= *)
(* Part 2: Weak Horizon Equivalence Up To Finite Tau Steps           *)
(* ================================================================= *)

Fixpoint peel_tau {E : Type -> Type} {R : Type} (budget : nat) (t : ITree E R) : ITree E R :=
  match budget with
  | 0 => t
  | S m =>
      match t with
      | ITTau k => peel_tau m k
      | _ => t
      end
  end.

Definition echo_vis_match {R : Type} (n : nat)
  (rec : forall (t1 t2 : ITree EchoEvent R), Prop)
  (A1 : Type) (e1 : EchoEvent A1) (k1 : A1 -> ITree EchoEvent R)
  (A2 : Type) (e2 : EchoEvent A2) (k2 : A2 -> ITree EchoEvent R) : Prop :=
  match e1 in EchoEvent X1, e2 in EchoEvent X2
    return (X1 -> ITree EchoEvent R) -> (X2 -> ITree EchoEvent R) -> Prop
  with
  | EvRecvPacket, EvRecvPacket => fun f1 f2 => forall p : nat, rec (f1 p) (f2 p)
  | EvSendPacket x, EvSendPacket y => fun f1 f2 => x = y /\ rec (f1 tt) (f2 tt)
  | _, _ => fun _ _ => False
  end k1 k2.

Fixpoint eutt_n {R : Type} (n : nat) (t1 t2 : ITree EchoEvent R) : Prop :=
  match n with
  | 0 => True
  | S m =>
      match t1, t2 with
      | ITFuelOut, ITFuelOut => True
      | ITRet a, ITRet b => a = b
      | ITTau k1, ITTau k2 => eutt_n m k1 k2
      | ITTau k1, t2' => eutt_n m k1 t2'
      | t1', ITTau k2 => eutt_n m t1' k2
      | @ITVis _ _ A1 e1 k1, @ITVis _ _ A2 e2 k2 => echo_vis_match m (eutt_n m) A1 e1 k1 A2 e2 k2
      | _, _ => False
      end
  end.

Theorem eutt_n_refl : forall R n (t : ITree EchoEvent R), eutt_n n t t.
Proof.
  intros R n. induction n as [| n IH]; intros [| r | k | A e k]; cbn; trivial.
  destruct e; cbn; [intro p; apply IH | split; [reflexivity | apply IH]].
Qed.

Lemma eutt_n_mono : forall R n m (t1 t2 : ITree EchoEvent R),
  m <= n -> eutt_n n t1 t2 -> eutt_n m t1 t2.
Proof.
  intros R n. induction n as [| n IH]; intros m t1 t2 Hle Heq.
  - apply Nat.le_0_r in Hle as ->. exact I.
  - destruct m as [| m']; [exact I |].
    apply le_S_n in Hle.
    destruct t1 as [| r1 | k1 | A1 e1 k1]; destruct t2 as [| r2 | k2 | A2 e2 k2]; cbn in *;
      try contradiction; try trivial;
      try (apply IH; [exact Hle | exact Heq]).
    destruct e1, e2; cbn in *; try contradiction.
    + intro p. apply IH; [exact Hle | apply Heq].
    + destruct Heq as [-> Hk]. split; [reflexivity | apply IH; [exact Hle | exact Hk]].
Qed.

Theorem eutt_n_tau_l : forall R n (k t : ITree EchoEvent R),
  eutt_n (S n) k t -> eutt_n n (ITTau k) t.
Proof.
  intros R n. induction n as [| n IH]; intros k t H; [exact I |].
  destruct t as [| rk | kt | At et ft].
  - cbn [eutt_n]. exact (eutt_n_mono R (S (S n)) n k ITFuelOut (le_S _ _ (Nat.le_succ_diag_r n)) H).
  - cbn [eutt_n]. exact (eutt_n_mono R (S (S n)) n k (ITRet rk) (le_S _ _ (Nat.le_succ_diag_r n)) H).
  - cbn [eutt_n].
    destruct k as [| rk' | kk | Ak ek fk]; cbn in H.
    + exact (eutt_n_mono R (S n) n ITFuelOut kt (Nat.le_succ_diag_r n) H).
    + exact (eutt_n_mono R (S n) n (ITRet rk') kt (Nat.le_succ_diag_r n) H).
    + exact (IH kk kt H).
    + exact (eutt_n_mono R (S n) n (ITVis ek fk) kt (Nat.le_succ_diag_r n) H).
  - cbn [eutt_n]. exact (eutt_n_mono R (S (S n)) n k (ITVis et ft) (le_S _ _ (Nat.le_succ_diag_r n)) H).
Qed.

Theorem eutt_n_tau_r : forall R n (t k : ITree EchoEvent R),
  eutt_n (S n) t k -> eutt_n n t (ITTau k).
Proof.
  intros R n. induction n as [| n IH]; intros t k H; [exact I |].
  destruct t as [| rt | kt | At et ft].
  - cbn [eutt_n]. exact (eutt_n_mono R (S (S n)) n ITFuelOut k (le_S _ _ (Nat.le_succ_diag_r n)) H).
  - cbn [eutt_n]. exact (eutt_n_mono R (S (S n)) n (ITRet rt) k (le_S _ _ (Nat.le_succ_diag_r n)) H).
  - cbn [eutt_n].
    destruct k as [| rk | kk | Ak ek fk]; cbn in H.
    + exact (eutt_n_mono R (S n) n kt ITFuelOut (Nat.le_succ_diag_r n) H).
    + exact (eutt_n_mono R (S n) n kt (ITRet rk) (Nat.le_succ_diag_r n) H).
    + exact (IH kt kk H).
    + exact (eutt_n_mono R (S n) n kt (ITVis ek fk) (Nat.le_succ_diag_r n) H).
  - cbn [eutt_n]. exact (eutt_n_mono R (S (S n)) n (ITVis et ft) k (le_S _ _ (Nat.le_succ_diag_r n)) H).
Qed.

Theorem bind_ret_l : forall n A B (x : A) (f : A -> ITree EchoEvent B),
  eutt_n n (bind (ITRet x) f) (f x).
Proof.
  intros n A B x f. cbn. apply eutt_n_refl.
Qed.

Theorem bind_ret_r : forall n A (t : ITree EchoEvent A),
  eutt_n n (bind t ITRet) t.
Proof.
  intro n. induction n as [| n IH]; intros A [| r | k | A0 e k]; cbn; trivial.
  destruct e; cbn; [intro p; apply IH | split; [reflexivity | apply IH]].
Qed.

Theorem bind_assoc : forall n A B C (t : ITree EchoEvent A) (f : A -> ITree EchoEvent B) (g : B -> ITree EchoEvent C),
  eutt_n n (bind (bind t f) g) (bind t (fun x => bind (f x) g)).
Proof.
  intro n. induction n as [| n IH]; intros A B C [| r | k | A0 e k] f g; cbn [bind]; trivial.
  - cbn [eutt_n]. exact I.
  - cbn [eutt_n]. exact I.
  - cbn [eutt_n]. exact I.
  - cbn [eutt_n]. exact I.
  - cbn [eutt_n]. exact I.
  - apply eutt_n_refl.
  - cbn [eutt_n]. apply IH.
  - destruct e; cbn [eutt_n echo_vis_match]; [intro p; apply IH | split; [reflexivity | apply IH]].
Qed.

(* ================================================================= *)
(* Part 3: Event Handler Interpretation & Productive Echo Service    *)
(* ================================================================= *)

Record EchoHandler : Type := mkEchoHandler {
  recv_next : nat -> nat;
}.

Fixpoint interp (h : EchoHandler) {R : Type} (t : ITree EchoEvent R) : ITree EchoEvent R :=
  match t with
  | ITFuelOut => ITFuelOut
  | ITRet r => ITRet r
  | ITTau k => ITTau (interp h k)
  | ITVis e k =>
      match e in EchoEvent X return (X -> ITree EchoEvent R) -> ITree EchoEvent R with
      | EvRecvPacket => fun k' => ITTau (interp h (k' (recv_next h 0)))
      | EvSendPacket _ => fun k' => ITTau (interp h (k' tt))
      end k
  end.

Theorem interp_ret : forall h R (r : R),
  interp h (ITRet r) = ITRet r.
Proof.
  intros h R r. reflexivity.
Qed.

Theorem interp_bind : forall n h A B (t : ITree EchoEvent A) (f : A -> ITree EchoEvent B),
  eutt_n n (interp h (bind t f)) (bind (interp h t) (fun x => interp h (f x))).
Proof.
  intro n. induction n as [| n IH]; intros h A B t f.
  - cbn. trivial.
  - destruct t as [| r | k | A0 e k].
    + cbn. exact I.
    + cbn [bind interp]. apply eutt_n_refl.
    + cbn. apply IH.
    + destruct e; cbn; apply IH.
Qed.

Theorem guarded_iter_productive : forall St R n (body : St -> StepF EchoEvent St R) st,
  match body st with
  | SRet r => guarded_iter (S n) body st = ITRet r
  | STau st' => guarded_iter (S n) body st = ITTau (guarded_iter n body st')
  | @SVis _ _ _ A0 e k => guarded_iter (S n) body st = ITVis e (fun ans : A0 => guarded_iter n body (k ans))
  end.
Proof.
  intros St R n body st. cbn. destruct (body st); reflexivity.
Qed.

Record CoherentEutt (R : Type) : Type := mkCoherentEutt {
  ce_at : nat -> ITree EchoEvent R;
  ce_coh : forall n, eutt_n n (approx n (ce_at (S n))) (ce_at n);
}.

Theorem guarded_iter_coherent : forall St R (body : St -> StepF EchoEvent St R) st,
  forall n, eutt_n n (approx n (guarded_iter (S n) body st)) (guarded_iter n body st).
Proof.
  intros St R body st n.
  revert st. induction n as [| n IH]; intro st; cbn.
  - exact I.
  - destruct (body st); cbn.
    + reflexivity.
    + apply IH.
    + destruct e; cbn; [intro p; apply IH | split; [reflexivity | apply IH]].
Qed.

(* Concrete Echo Server: WaitRecv -> SendEcho pkt -> WaitRecv ... *)
Inductive EchoState : Type :=
| WaitRecv
| WaitSend (pkt : nat).

Definition echo_step (st : EchoState) : StepF EchoEvent EchoState unit :=
  match st with
  | WaitRecv => SVis EvRecvPacket (fun pkt => WaitSend pkt)
  | WaitSend pkt => SVis (EvSendPacket pkt) (fun _ => WaitRecv)
  end.

Definition echo_server (fuel : nat) : ITree EchoEvent unit :=
  guarded_iter fuel echo_step WaitRecv.

Theorem echo_server_responds : forall fuel pkt,
  exists k_recv k_send,
    echo_server (S (S fuel)) = ITVis EvRecvPacket k_recv /\
    k_recv pkt = ITVis (EvSendPacket pkt) k_send /\
    k_send tt = echo_server fuel.
Proof.
  intros fuel pkt.
  unfold echo_server; cbn.
  eexists _, _. repeat split; reflexivity.
Qed.

End GuardedITrees.
