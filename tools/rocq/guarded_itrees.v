(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.

(* Step-indexed Interaction Trees in minimal CIC (strictly avoiding coinductive primitives) for [credits-reactive-layouts](../../docs/extensions/credits-reactive-layouts.md#guarded-interaction-trees). *)
Module GuardedITrees.

(* ================================================================= *)
(* Part 1: Event Interface and Inductive Horizon-Bounded ITrees       *)
(* ================================================================= *)

Inductive Event : Type :=
| EvRecvPacket
| EvSendPacket (payload : nat).

Definition EventResp (e : Event) : Type :=
  match e with
  | EvRecvPacket => nat
  | EvSendPacket _ => unit
  end.

Inductive ITree (R : Type) : Type :=
| ITFuelOut
| ITRet (r : R)
| ITTau (k : ITree R)
| ITVis (e : Event) (k : EventResp e -> ITree R).

Arguments ITFuelOut {R}.
Arguments ITRet {R}.
Arguments ITTau {R}.
Arguments ITVis {R}.

Fixpoint bind {A B : Type} (t : ITree A) (f : A -> ITree B) : ITree B :=
  match t with
  | ITFuelOut => ITFuelOut
  | ITRet x => f x
  | ITTau k => ITTau (bind k f)
  | ITVis e k => ITVis e (fun ans => bind (k ans) f)
  end.

(* Productive guarded loop unrolling indexed by explicit fuel (no CoFixpoint). *)
Inductive StepF (S R : Type) : Type :=
| SRet (r : R)
| STau (next : S)
| SVis (e : Event) (cont : EventResp e -> S).

Arguments SRet {S R}.
Arguments STau {S R}.
Arguments SVis {S R}.

Fixpoint guarded_iter {S R : Type} (fuel : nat) (body : S -> StepF S R) (st : S) : ITree R :=
  match fuel with
  | 0 => ITFuelOut
  | S n =>
      match body st with
      | SRet r => ITRet r
      | STau st' => ITTau (guarded_iter n body st')
      | SVis e k => ITVis e (fun ans => guarded_iter n body (k ans))
      end
  end.

(* ================================================================= *)
(* Part 2: Step-Indexed Weak/Horizon Equivalence (Axiom-Free)        *)
(* ================================================================= *)

Fixpoint eutt_n {R : Type} (n : nat) (t1 t2 : ITree R) : Prop :=
  match n with
  | 0 => True
  | S m =>
      match t1, t2 with
      | ITFuelOut, ITFuelOut => True
      | ITRet a, ITRet b => a = b
      | ITTau k1, ITTau k2 => eutt_n m k1 k2
      | ITVis e1 k1, ITVis e2 k2 =>
          match e1, e2 return (EventResp e1 -> ITree R) -> (EventResp e2 -> ITree R) -> Prop with
          | EvRecvPacket, EvRecvPacket => fun f1 f2 => forall p : nat, eutt_n m (f1 p) (f2 p)
          | EvSendPacket x, EvSendPacket y => fun f1 f2 => x = y /\ eutt_n m (f1 tt) (f2 tt)
          | _, _ => fun _ _ => False
          end k1 k2
      | _, _ => False
      end
  end.

Theorem eutt_n_refl : forall R n (t : ITree R), eutt_n n t t.
Proof.
  intros R n. induction n as [| n IH]; intros [| r | k | e k]; cbn; trivial.
  - destruct e; [intro p; apply IH | split; [reflexivity | apply IH]].
Qed.

Theorem bind_ret_l : forall n A B (x : A) (f : A -> ITree B),
  eutt_n n (bind (ITRet x) f) (f x).
Proof.
  intros n A B x f. cbn. apply eutt_n_refl.
Qed.

Theorem bind_ret_r : forall n A (t : ITree A),
  eutt_n n (bind t ITRet) t.
Proof.
  intro n. induction n as [| n IH]; intros A [| r | k | e k]; cbn; trivial.
  - destruct e; [intro p; apply IH | split; [reflexivity | apply IH]].
Qed.

Theorem bind_assoc : forall n A B C (t : ITree A) (f : A -> ITree B) (g : B -> ITree C),
  eutt_n n (bind (bind t f) g) (bind t (fun x => bind (f x) g)).
Proof.
  intro n. induction n as [| n IH]; intros A B C [| r | k | e k] f g.
  - cbn. trivial.
  - cbn. trivial.
  - cbn. trivial.
  - cbn. trivial.
  - cbn. trivial.
  - cbn [bind]. apply eutt_n_refl.
  - cbn. apply IH.
  - destruct e; cbn; [intro p; apply IH | split; [reflexivity | apply IH]].
Qed.

(* ================================================================= *)
(* Part 3: Event Handler Interpretation & Productive Echo Service    *)
(* ================================================================= *)

Record EchoHandler : Type := mkEchoHandler {
  recv_next : nat -> nat;
}.

Fixpoint interp (h : EchoHandler) {R : Type} (t : ITree R) : ITree R :=
  match t with
  | ITFuelOut => ITFuelOut
  | ITRet r => ITRet r
  | ITTau k => ITTau (interp h k)
  | ITVis EvRecvPacket k => ITTau (interp h (k (recv_next h 0)))
  | ITVis (EvSendPacket _) k => ITTau (interp h (k tt))
  end.

Theorem interp_ret : forall h R (r : R),
  interp h (ITRet r) = ITRet r.
Proof.
  intros h R r. reflexivity.
Qed.

Theorem interp_bind : forall n h A B (t : ITree A) (f : A -> ITree B),
  eutt_n n (interp h (bind t f)) (bind (interp h t) (fun x => interp h (f x))).
Proof.
  intro n. induction n as [| n IH]; intros h A B t f.
  - cbn. trivial.
  - destruct t as [| r | k | e k].
    + cbn. exact I.
    + cbn [bind interp]. apply eutt_n_refl.
    + cbn. apply IH.
    + destruct e; cbn; apply IH.
Qed.

Theorem guarded_iter_productive : forall St R n (body : St -> StepF St R) st,
  match body st with
  | SRet r => guarded_iter (S n) body st = ITRet r
  | STau st' => guarded_iter (S n) body st = ITTau (guarded_iter n body st')
  | SVis e k => guarded_iter (S n) body st = ITVis e (fun ans => guarded_iter n body (k ans))
  end.
Proof.
  intros St R n body st. cbn. destruct (body st); reflexivity.
Qed.

(* Concrete Echo Server: WaitRecv -> SendEcho pkt -> WaitRecv ... *)
Inductive EchoState : Type :=
| WaitRecv
| WaitSend (pkt : nat).

Definition echo_step (st : EchoState) : StepF EchoState unit :=
  match st with
  | WaitRecv => SVis EvRecvPacket (fun pkt => WaitSend pkt)
  | WaitSend pkt => SVis (EvSendPacket pkt) (fun _ => WaitRecv)
  end.

Definition echo_server (fuel : nat) : ITree unit :=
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
