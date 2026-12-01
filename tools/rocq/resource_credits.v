(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Wf_nat Bool.Bool Lia.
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
  induction HJ; cbn.
  - apply Nat.le_refl.
  - rewrite Nat.add_comm. apply Nat.le_refl.
  - eapply Nat.le_trans; [| exact IHHJ1].
    rewrite <- Nat.add_assoc. apply -> Nat.add_le_mono_l. exact IHHJ2.
  - rewrite (Nat.add_comm (k * step_cost) rem), (Nat.add_comm (k * op_steps body) rem).
    apply -> Nat.add_le_mono_l. apply Nat.mul_le_mono_l.
    rewrite Nat.add_0_r in IHHJ. exact IHHJ.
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
  eapply Nat.le_trans; [apply Nat.le_add_l | exact H].
Qed.

Theorem credit_split : forall a b op1 op2 post1 post2,
  CreditJudg a op1 post1 ->
  CreditJudg b op2 post2 ->
  CreditJudg (a + b) (OpSeq op1 op2) (post1 + post2).
Proof.
  intros a b op1 op2 post1 post2 H1 H2.
  eapply CJ_Seq.
  - exact (credit_frame_rule a post1 b op1 H1).
  - rewrite Nat.add_comm with (n := post1) (m := b).
    rewrite Nat.add_comm with (n := post1) (m := post2).
    exact (credit_frame_rule b post2 post1 op2 H2).
Qed.

Definition loop_credit_step (step_cost next current : nat) : Prop :=
  0 < step_cost /\ step_cost <= current /\ next = current - step_cost.

Theorem finite_positive_credit_loop_terminates :
  well_founded (fun next current => exists step_cost, loop_credit_step step_cost next current).
Proof.
  intro current.
  induction current as [current IH] using lt_wf_ind.
  constructor. intros next [step_cost [Hpositive [Hfunded Hnext]]].
  apply IH. lia.
Qed.

Inductive LoopExec (step_cost : nat) : nat -> nat -> nat -> Prop :=
| LE_Stop : forall c, LoopExec step_cost 0 c c
| LE_Step : forall steps pre mid post,
    loop_credit_step step_cost mid pre ->
    LoopExec step_cost steps mid post ->
    LoopExec step_cost (S steps) pre post.

Theorem finite_credit_implies_termination : forall pre op,
  CreditJudg pre op 0 ->
  op_steps op <= pre.
Proof.
  intros pre op HJ.
  pose proof (credit_soundness pre op 0 HJ) as H.
  rewrite Nat.add_0_r in H. exact H.
Qed.

Theorem loop_exec_bounded_by_credits : forall step_cost steps pre post,
  LoopExec step_cost steps pre post ->
  steps * step_cost + post = pre /\ steps <= pre.
Proof.
  intros step_cost steps pre post Hexec.
  induction Hexec as [c | steps pre mid post Hstep Hexec IH].
  - cbn. lia.
  - destruct Hstep as [Hpositive [Hfunded Hmid]].
    cbn. lia.
Qed.

(* Unified Linear Credit + Amortized Potential Judgment: PotentialJudg pre phi op post phi' *)
Inductive PotentialJudg : nat -> nat -> CreditOp -> nat -> nat -> Prop :=
| PJ_Base : forall pre post phi op,
    CreditJudg pre op post ->
    PotentialJudg pre phi op post phi
| PJ_Deposit : forall pre phi amt,
    PotentialJudg (amt + pre) phi (OpTick 0) pre (phi + amt)
| PJ_Release : forall pre phi amt,
    PotentialJudg pre (amt + phi) (OpTick 0) (pre + amt) phi
| PJ_Seq : forall pre1 phi1 pre2 phi2 pre3 phi3 op1 op2,
    PotentialJudg pre1 phi1 op1 pre2 phi2 ->
    PotentialJudg pre2 phi2 op2 pre3 phi3 ->
    PotentialJudg pre1 phi1 (OpSeq op1 op2) pre3 phi3.

Theorem potential_judg_sound : forall pre phi op post phi',
  PotentialJudg pre phi op post phi' ->
  pre + phi >= op_steps op + post + phi'.
Proof.
  intros pre phi op post phi' HJ.
  induction HJ; cbn.
  - apply credit_soundness in H.
    apply -> Nat.add_le_mono_r. exact H.
  - rewrite (Nat.add_comm amt pre), <- !Nat.add_assoc, (Nat.add_comm phi amt), !Nat.add_assoc. apply Nat.le_refl.
  - rewrite Nat.add_assoc. apply Nat.le_refl.
  - eapply Nat.le_trans; [| exact IHHJ1].
    rewrite <- !Nat.add_assoc. apply -> Nat.add_le_mono_l.
    rewrite <- Nat.add_assoc in IHHJ2. exact IHHJ2.
Qed.

Record AffineCost : Type := mkAffineCost {
  affine_constant : nat;
  affine_slope : nat;
}.

Definition affine_at (a : AffineCost) (n : nat) : nat :=
  affine_constant a + affine_slope a * n.

Record PotentialTransition : Type := mkPotentialTransition {
  potential_before : AffineCost;
  potential_after : AffineCost;
  transition_cost : AffineCost;
  transition_budget : AffineCost;
}.

Definition potential_inequality (k : nat) (row : PotentialTransition) (n : nat) : Prop :=
  affine_at (transition_cost row) n + k * affine_at (potential_after row) n <=
  affine_at (transition_budget row) n + k * affine_at (potential_before row) n.

Definition potential_transition_valid (k : nat) (row : PotentialTransition) : bool :=
  let valid get :=
    Nat.leb (get (transition_cost row) + k * get (potential_after row))
            (get (transition_budget row) + k * get (potential_before row)) in
  valid affine_constant && valid affine_slope.

Theorem potential_transition_sound : forall k row,
  potential_transition_valid k row = true -> forall n, potential_inequality k row n.
Proof.
  intros k [before after cost budget] H n.
  apply andb_true_iff in H as [Hconstant Hslope].
  apply Nat.leb_le in Hconstant, Hslope.
  unfold potential_inequality, affine_at; cbn in *.
  apply (Nat.mul_le_mono_r _ _ n) in Hslope.
  rewrite !Nat.mul_add_distr_r in Hslope.
  rewrite !Nat.mul_add_distr_l, !Nat.mul_assoc.
  lia.
Qed.

Theorem potential_transitions_sound : forall k rows,
  forallb (potential_transition_valid k) rows = true ->
  forall row, In row rows -> forall n, potential_inequality k row n.
Proof.
  intros k rows H row Hin.
  apply potential_transition_sound.
  rewrite forallb_forall in H. exact (H row Hin).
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
  unfold queue_phi, q_enqueue; cbn. reflexivity.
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
    + inversion Heq; subst. cbn. apply Nat.le_refl.
    + inversion Heq; subst. cbn. rewrite Nat.add_0_r. apply Nat.le_refl.
  - inversion Heq; subst. cbn. apply Nat.le_refl.
Qed.

Theorem two_stack_enqueue_potential_judg : forall x q,
  PotentialJudg 2 (queue_phi q) (OpSeq (OpTick 1) (OpTick 0)) 0 (queue_phi (q_enqueue x q)).
Proof.
  intros x [front back].
  unfold queue_phi, q_enqueue; cbn.
  eapply PJ_Seq.
  - apply PJ_Base. exact (CJ_Tick 1 1).
  - rewrite <- (Nat.add_1_r (length front)). replace 1 with (1 + 0) by reflexivity. exact (PJ_Deposit 0 (length front) 1).
Qed.

Theorem two_stack_dequeue_potential_judg : forall q res cost,
  q_dequeue_step q = (res, cost) ->
  let phi_after :=
    match res with
    | None => queue_phi q
    | Some (_, q') => queue_phi q'
    end in
  exists extra op,
    op_steps op = cost /\
    PotentialJudg (1 + extra) (queue_phi q) op (1 + queue_phi q + extra - cost - phi_after) phi_after /\
    cost + phi_after <= 1 + queue_phi q.
Proof.
  intros q res cost Heq.
  pose proof (two_stack_dequeue_amortized q res cost Heq) as Hle.
  cbv zeta in Hle.
  set (phi_after := match res with None => queue_phi q | Some (_, q') => queue_phi q' end) in *.
  exists (queue_phi q), (OpSeq (OpTick 0) (OpSeq (OpTick cost) (OpTick 0))).
  split; [cbn; apply Nat.add_0_r |].
  split; [| exact Hle].
  eapply PJ_Seq.
  - assert (Hrel : PotentialJudg (1 + queue_phi q) (queue_phi q) (OpTick 0) (1 + queue_phi q + queue_phi q) 0).
    { replace (queue_phi q) with (queue_phi q + 0) at 2 by (apply Nat.add_0_r).
      exact (PJ_Release (1 + queue_phi q) 0 (queue_phi q)). }
    exact Hrel.
  - eapply PJ_Seq.
    + apply PJ_Base.
      set (avail := 1 + queue_phi q + queue_phi q).
      assert (Hcost_le : cost <= avail).
      { unfold avail. eapply Nat.le_trans; [eapply Nat.le_trans; [apply Nat.le_add_r | exact Hle] | apply Nat.le_add_r]. }
      assert (Havail : avail = cost + (avail - cost)).
      { rewrite Nat.add_comm. symmetry. apply Nat.sub_add. exact Hcost_le. }
      exact (eq_ind (cost + (avail - cost))
        (fun x => CreditJudg x (OpTick cost) (avail - cost))
        (CJ_Tick cost (avail - cost))
        avail (eq_sym Havail)).
    + set (avail := 1 + queue_phi q + queue_phi q - cost).
      assert (Hdep : PotentialJudg avail 0 (OpTick 0) (avail - phi_after) phi_after).
      { assert (Hge : avail >= phi_after).
        { unfold avail. apply Nat.le_add_le_sub_r.
          eapply Nat.le_trans; [rewrite Nat.add_comm; exact Hle | apply Nat.le_add_r]. }
        assert (Heq_sum : avail = phi_after + (avail - phi_after)).
        { rewrite Nat.add_comm. symmetry. apply Nat.sub_add. exact Hge. }
        exact (eq_ind (phi_after + (avail - phi_after))
          (fun x => PotentialJudg x 0 (OpTick 0) (avail - phi_after) phi_after)
          (PJ_Deposit (avail - phi_after) 0 phi_after)
          avail (eq_sym Heq_sum)). }
      exact Hdep.
Qed.

Definition queue_model (q : TwoStackQueue) : list nat :=
  q_back q ++ rev (q_front q).

Definition queue_transitions (move_cost : nat) : list PotentialTransition :=
  let depth := mkAffineCost 0 1 in
  let zero := mkAffineCost 0 0 in
  let tick := mkAffineCost 1 0 in
  [mkPotentialTransition depth (mkAffineCost 1 1) tick (mkAffineCost 3 0);
   mkPotentialTransition depth depth tick tick;
   mkPotentialTransition depth zero (mkAffineCost 1 move_cost) tick].

Definition queue_dequeue (move_cost : nat) (q : TwoStackQueue)
    : option nat * TwoStackQueue * nat :=
  match q_dequeue_step q with
  | (None, _) => (None, q, 1)
  | (Some (x, q'), cost) => (Some x, q', 1 + move_cost * (cost - 1))
  end.

Definition pop_model (xs : list nat) : option nat * list nat :=
  match xs with [] => (None, []) | x :: tail => (Some x, tail) end.

Theorem queue_enqueue_refines_fifo : forall x q,
  queue_model (q_enqueue x q) = queue_model q ++ [x].
Proof. intros x [front back]. cbn [queue_model q_enqueue q_front q_back rev]. apply app_assoc. Qed.

Theorem queue_dequeue_refines_fifo : forall rate q result q' cost,
  queue_dequeue rate q = (result, q', cost) ->
  (result, queue_model q') = pop_model (queue_model q).
Proof.
  intros rate [front [|head tail]] result q' cost H.
  - unfold queue_dequeue, q_dequeue_step in H. cbn in H.
    destruct (rev front) as [|x xs] eqn:Hrev; inversion H; subst;
      cbn [queue_model q_front q_back rev pop_model app]; now rewrite ?Hrev, ?app_nil_r.
  - inversion H; reflexivity.
Qed.

Theorem queue_inferred_enqueue_bound : forall rate k x q,
  forallb (potential_transition_valid k) (queue_transitions rate) = true ->
  1 + k * queue_phi (q_enqueue x q) <= 3 + k * queue_phi q.
Proof.
  intros rate k x [front back] H.
  pose proof (potential_transitions_sound k _ H _ (or_introl eq_refl) (length front)) as Bound.
  change (potential_inequality k (mkPotentialTransition (mkAffineCost 0 1)
    (mkAffineCost 1 1) (mkAffineCost 1 0) (mkAffineCost 3 0)) (length front)) in Bound.
  unfold potential_inequality, affine_at in Bound.
  cbn in Bound.
  rewrite ?Nat.mul_0_l, ?Nat.add_0_r in Bound.
  change (1 + k * S (length front) <= 3 + k * length front).
  exact Bound.
Qed.

Theorem queue_inferred_dequeue_bound : forall rate k q result q' cost,
  forallb (potential_transition_valid k) (queue_transitions rate) = true ->
  queue_dequeue rate q = (result, q', cost) ->
  cost + k * queue_phi q' <= 1 + k * queue_phi q.
Proof.
  intros rate k [front [|head tail]] result q' cost Hrows Hstep.
  - unfold queue_dequeue, q_dequeue_step in Hstep. cbn in Hstep.
    destruct (rev front) as [|x xs] eqn:Hrev; inversion Hstep; subst.
    + apply Nat.le_refl.
    + pose proof (potential_transitions_sound k _ Hrows _ (or_intror (or_intror (or_introl eq_refl)))
        (length front)) as Bound.
      change (potential_inequality k (mkPotentialTransition (mkAffineCost 0 1)
        (mkAffineCost 0 0) (mkAffineCost 1 rate) (mkAffineCost 1 0)) (length front)) in Bound.
      unfold potential_inequality, affine_at in Bound. cbn in Bound.
      rewrite ?Nat.mul_0_l, ?Nat.mul_0_r, ?Nat.add_0_r in Bound.
      change (1 + rate * (length front - 0) + k * 0 <= 1 + k * length front).
      now rewrite Nat.sub_0_r, Nat.mul_0_r, Nat.add_0_r.
  - inversion Hstep; subst.
    change (1 + rate * 0 + k * length front <= 1 + k * length front).
    now rewrite Nat.mul_0_r.
Qed.

Inductive QueueCommand : Type := Push (value : nat) | Pop.

Fixpoint queue_budget (commands : list QueueCommand) : nat :=
  match commands with
  | [] => 0
  | Push _ :: tail => 3 + queue_budget tail
  | Pop :: tail => 1 + queue_budget tail
  end.

Fixpoint fifo_run (commands : list QueueCommand) (xs : list nat) : list (option nat) * list nat :=
  match commands with
  | [] => ([], xs)
  | Push x :: tail => fifo_run tail (xs ++ [x])
  | Pop :: tail =>
      let '(x, xs') := pop_model xs in
      let '(results, remainder) := fifo_run tail xs' in
      (x :: results, remainder)
  end.

Fixpoint queue_run (rate : nat) (commands : list QueueCommand) (q : TwoStackQueue)
    : list (option nat) * TwoStackQueue * nat :=
  match commands with
  | [] => ([], q, 0)
  | Push x :: tail =>
      let '(results, q', cost) := queue_run rate tail (q_enqueue x q) in
      (results, q', 1 + cost)
  | Pop :: tail =>
      let '(x, q', cost) := queue_dequeue rate q in
      let '(results, q'', rest) := queue_run rate tail q' in
      (x :: results, q'', cost + rest)
  end.

Theorem queue_run_correct : forall rate k commands q results q' cost,
  forallb (potential_transition_valid k) (queue_transitions rate) = true ->
  queue_run rate commands q = (results, q', cost) ->
  (results, queue_model q') = fifo_run commands (queue_model q) /\
  cost + k * queue_phi q' <= queue_budget commands + k * queue_phi q.
Proof.
  intros rate k commands. induction commands as [|[x|] tail IH]; intros q results q' cost Hrows Hrun.
  - inversion Hrun; subst; split; [reflexivity | apply Nat.le_refl].
  - cbn [queue_run] in Hrun.
    destruct (queue_run rate tail (q_enqueue x q)) as [[out final] rest] eqn:Htail.
    inversion Hrun; subst.
    destruct (IH _ _ _ _ Hrows Htail) as [Hfifo Hcost].
    pose proof (queue_inferred_enqueue_bound rate k x q Hrows) as Hpush.
    cbn [fifo_run queue_budget]. rewrite <- queue_enqueue_refines_fifo.
    split; [exact Hfifo | lia].
  - cbn [queue_run] in Hrun.
    destruct (queue_dequeue rate q) as [[head next] spent] eqn:Hstep.
    destruct (queue_run rate tail next) as [[out final] rest] eqn:Htail.
    inversion Hrun; subst.
    destruct (IH _ _ _ _ Hrows Htail) as [Hfifo Hcost].
    pose proof (queue_dequeue_refines_fifo rate q head next spent Hstep) as Hpop.
    pose proof (queue_inferred_dequeue_bound rate k q head next spent Hrows Hstep) as Hspent.
    cbn [fifo_run queue_budget]. rewrite <- Hpop, <- Hfifo.
    split; [reflexivity | lia].
Qed.

End ResourceCredits.
