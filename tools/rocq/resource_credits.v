(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.

(* Unified linear resource credits and AARA amortized potential in Delta for [credits-reactive-layouts](../../docs/extensions/credits-reactive-layouts.md#unified-linear-resource-credits). *)
Module ResourceCredits.

(* ================================================================= *)
(* Part 1: Linear Credits and Cost-Instrumented Operations           *)
(* ================================================================= *)

Inductive CreditOp : Type :=
| OpNoop
| OpTick (cost : nat)
| OpSeq (op1 op2 : CreditOp)
| OpRepeat (bound : nat) (body : CreditOp).

Fixpoint op_steps (op : CreditOp) : nat :=
  match op with
  | OpNoop => 0
  | OpTick c => c
  | OpSeq a b => op_steps a + op_steps b
  | OpRepeat n body => n * op_steps body
  end.

Inductive CreditJudg : nat -> CreditOp -> nat -> Prop :=
| CJ_Noop : forall n, CreditJudg n OpNoop n
| CJ_Tick : forall c r, CreditJudg (c + r) (OpTick c) r
| CJ_Seq : forall n1 n2 n3 a b,
    CreditJudg n1 a n2 ->
    CreditJudg n2 b n3 ->
    CreditJudg n1 (OpSeq a b) n3
| CJ_Repeat : forall k rem body step_cost,
    CreditJudg step_cost body 0 ->
    CreditJudg (k * step_cost + rem) (OpRepeat k body) rem.

Theorem credit_soundness : forall pre op post,
  CreditJudg pre op post ->
  pre >= op_steps op + post.
Proof.
  intros pre op post HJ.
  induction HJ; cbn; try lia.
  assert (Hmul : k * op_steps body <= k * step_cost) by (apply Nat.mul_le_mono_l; lia).
  lia.
Qed.

Theorem credit_frame_rule : forall pre post frame op,
  CreditJudg pre op post ->
  CreditJudg (pre + frame) op (post + frame).
Proof.
  intros pre post frame op HJ.
  induction HJ; cbn in *.
  - constructor.
  - rewrite <- Nat.add_assoc. constructor.
  - econstructor; eassumption.
  - rewrite <- Nat.add_assoc. constructor. exact HJ.
Qed.

Theorem credit_conservation : forall pre op post,
  CreditJudg pre op post ->
  post <= pre.
Proof.
  intros pre op post HJ.
  pose proof (credit_soundness pre op post HJ) as H.
  lia.
Qed.

Theorem finite_credit_implies_termination : forall pre op,
  CreditJudg pre op 0 ->
  op_steps op <= pre.
Proof.
  intros pre op HJ.
  pose proof (credit_soundness pre op 0 HJ) as H.
  lia.
Qed.

(* ================================================================= *)
(* Part 2: Amortized Potential for Two-Stack Queue                   *)
(* ================================================================= *)

Record TwoStackQueue : Type := mkQueue {
  q_front : list nat;
  q_back : list nat;
}.

Definition queue_phi (q : TwoStackQueue) : nat :=
  length (q_front q).

Definition q_enqueue (x : nat) (q : TwoStackQueue) : TwoStackQueue :=
  mkQueue (x :: q_front q) (q_back q).

Definition q_dequeue_step (q : TwoStackQueue) : option (nat * TwoStackQueue) * nat :=
  match q_back q with
  | hd :: tl => (Some (hd, mkQueue (q_front q) tl), 1)
  | [] =>
      match rev (q_front q) with
      | [] => (None, 1)
      | hd :: tl => (Some (hd, mkQueue [] tl), S (length (q_front q)))
      end
  end.

Theorem two_stack_enqueue_amortized : forall x q,
  1 + queue_phi (q_enqueue x q) = 2 + queue_phi q.
Proof.
  intros x [front back].
  unfold queue_phi, q_enqueue; cbn. lia.
Qed.

Theorem two_stack_dequeue_amortized : forall q res cost,
  q_dequeue_step q = (res, cost) ->
  let phi_after :=
    match res with
    | None => queue_phi q
    | Some (_, q') => queue_phi q'
    end in
  cost + phi_after <= 1 + queue_phi q.
Proof.
  intros [front back] res cost Heq.
  unfold q_dequeue_step, queue_phi in *; cbn in *.
  destruct back as [| hb tb].
  - destruct (rev front) as [| hf tf] eqn:Hrev.
    + inversion Heq; subst. cbn. lia.
    + inversion Heq; subst. cbn. lia.
  - inversion Heq; subst. cbn. lia.
Qed.

End ResourceCredits.
