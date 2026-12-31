(* SPDX-License-Identifier: Apache-2.0 *)
(* Propagate scalar facts only from successful assignments. A mask can
   justify a [range test](../../examples/copy_service.hf#SlotIndex) but
   must not suppress a trap evaluating its operand. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import native_stage0_ir native_stage0_opt native_stage0_trace native_stage0_frames
               native_stage0_loops.
Import NativeStage0IR NativeStage0Opt StageTrace StageFrames StagePass ListNotations.
Local Open Scope nat_scope.

Module StageSpecialize.

Inductive fact := Unknown | Exact (v : N) | Upper (bound : N).
Definition Facts := nat -> fact.
Definition empty : Facts := fun _ => Unknown.
Definition holds f v :=
  match f with
  | Unknown => True
  | Exact n => v = VInt n
  | Upper b => exists n, v = VInt n /\ (n <= b)%N
  end.

Definition agrees (facts : Facts) (regs : nat -> IRVal) :=
  forall i, holds (facts i) (regs i).

Definition put (facts : Facts) i f : Facts :=
  fun j => if j =? i then f else facts j.

Lemma updated facts regs r f v :
  agrees facts regs -> holds f v -> agrees (put facts r f) (upd_reg regs r v).
Proof. intros H V i. unfold put, upd_reg. destruct (i =? r); auto. Qed.

(* The join keeps identical facts from the two paths. No facts cross
   an unexpanded loop back edge. *)
Definition meet a b :=
  match a,b with
  | Exact x, Exact y => if N.eqb x y then a else Unknown
  | Upper x, Upper y => Upper (N.max x y)
  | _, _ => Unknown
  end.

Lemma meet_sound a b v :
  holds a v \/ holds b v -> holds (meet a b) v.
Proof.
  destruct a,b; cbn [meet holds]; try tauto.
  - destruct (N.eqb _ _) eqn:E; [apply N.eqb_eq in E; subst; tauto|intro; exact I].
  - intros [[n [-> L]]|[n [-> L]]]; exists n; split; [reflexivity|lia|reflexivity|lia].
Qed.

Fixpoint subst (facts : Facts) e :=
  match e with
  | EVar r => match facts r with Exact n => EConst n | _ => e end
  | EUn op x => EUn op (subst facts x)
  | EBin op x y => EBin op (subst facts x) (subst facts y)
  | _ => e
  end.

Definition reduce facts e := opt_expr (subst facts e).

Lemma reduced facts regs e :
  agrees facts regs -> eval_expr regs (reduce facts e) = eval_expr regs e.
Proof.
  intro H. unfold reduce. rewrite opt_expr_preserves_eval.
  induction e; cbn [subst eval_expr]; try reflexivity.
  - specialize (H reg). destruct (facts reg); try reflexivity. now rewrite H.
  - now rewrite IHe.
  - now rewrite IHe1, IHe2.
Qed.

Definition observe (facts : Facts) e :=
  match e with
  | EConst n => Exact n
  | EVar r => facts r
  | EBin BAnd _ (EConst m) => Upper m
  | _ => Unknown
  end.

Lemma observed facts regs e n :
  agrees facts regs -> eval_expr regs e = Some n -> holds (observe facts e) (VInt n).
Proof.
  intros H E. destruct e; cbn [eval_expr] in E; try exact I.
  - injection E as <-. reflexivity.
  - specialize (H reg). destruct (regs reg); [now injection E as <-|discriminate].
  - destruct op; try exact I. destruct e2; try exact I.
    destruct (eval_expr _ _); [|discriminate]. injection E as <-.
    eexists. split; [reflexivity|apply N.land_le_r].
Qed.

Definition check (facts : Facts) e :=
  match e with
  | EBin BLt (EVar r) (EConst k) =>
    match facts r with
    | Upper b => if (b <? k)%N then EConst 1 else e
    | _ => e
    end
  | EBin BLe (EVar r) (EConst k) =>
    match facts r with
    | Upper b => if (b <=? k)%N then EConst 1 else e
    | _ => e
    end
  | _ => e
  end.

(* The [source-site rule](../../docs/extensions/proof-automation-kernel-diversity.md#opt-in-rewrite-lemmas)
   requires a fact about the current register contents. An earlier mask
   literal alone does not justify the replacement. *)
Lemma mask_lt regs r b k :
  holds (Upper b) (regs r) -> (b <? k)%N = true ->
  eval_expr regs (EBin BLt (EVar r) (EConst k)) = eval_expr regs (EConst 1).
Proof.
  intros [n [E L]] T. apply N.ltb_lt in T.
  cbn [eval_expr eval_binop]. rewrite E. now rewrite (proj2 (N.ltb_lt n k) ltac:(lia)).
Qed.

Lemma checked facts regs e :
  agrees facts regs -> eval_expr regs (check facts e) = eval_expr regs e.
Proof.
  intro H. destruct e; try reflexivity.
  destruct op; try reflexivity; destruct e1; try reflexivity; destruct e2; try reflexivity;
    specialize (H reg); cbn [check]; destruct (facts reg); try reflexivity.
  - destruct (bound <? v)%N eqn:T; [|reflexivity]. symmetry. exact (mask_lt regs reg bound v H T).
  - destruct (bound <=? v)%N eqn:T; [|reflexivity]. apply N.leb_le in T.
    destruct H as [n [E L]].
    cbn [eval_expr eval_binop]. rewrite E. now rewrite (proj2 (N.leb_le n v) ltac:(lia)).
Qed.

Fixpoint post (f : Facts) code : Facts :=
  match code with
  | IRValAssign r x => put f r (observe f (reduce f x))
  | IRRead r _ _ | IRCap r _ _ | IRReloadInt r _ | IRReloadCap r _ | IRCall _ _ r =>
    put f r Unknown
  | IRSeq a b => post (post f a) b
  | IRBranch _ a b => fun i => meet (post f a i) (post f b i)
  | IRFrame _ a => post f a
  | IRLoop _ _ _ => empty
  | _ => f
  end.

Lemma learned env depth f code st log t seen :
  agrees f (st_regs st) -> traced depth env code st log = Some (ResOk t, seen) ->
  agrees (post f code) (st_regs t).
Proof.
  revert code f st log t seen. induction depth as [|d IH]; intros code f st log t seen H E; [discriminate|].
  destruct code; cbn [traced eval_stage0] in E; cbn [post].
  all: try solve [
    repeat match type of E with
    | context [eval_expr ?r ?e] => destruct (eval_expr r e)
    | context [st_regs ?s ?i] => destruct (st_regs s i)
    | context [st_slots ?s ?i] => destruct (st_slots s i) as [[] []]
    | context [eval_cap_op ?op ?c] => destruct (eval_cap_op op c)
    | context [(_ && _)%bool] => destruct (_ && _)%bool
    end;
    try discriminate; injection E as <- <-; first [exact H|apply updated; [exact H|exact I]]].
  - destruct (eval_expr _ _) as [n|] eqn:A; [|discriminate]. injection E as <- <-.
    apply updated; [exact H|]. eapply observed; [exact H|]. now rewrite reduced.
  - destruct (traced d env code1 st log) as [[[] mid]|] eqn:A; try discriminate.
    eapply IH; [eapply IH; eassumption|exact E].
  - destruct (eval_expr _ _) as [v|]; [|discriminate].
    intro i. apply meet_sound. destruct (N.eqb v 0);
      [right; exact (IH _ _ _ _ _ _ H E i)|left; exact (IH _ _ _ _ _ _ H E i)].
  - intro i. exact I.
  - destruct (traced d env code _ log) as [[[] mid]|] eqn:A; try discriminate.
    injection E as <- <-. exact (IH _ f (with_slots st (init_frame_slots slot_kinds)) _ _ _ H A).
  - destruct (env callee) as [[kinds body] src].
    destruct (traced d env body _ log) as [[[] mid]|]; try discriminate;
      injection E as <- <-; apply updated; [exact H|exact I|exact H|exact I].
Qed.

Lemma apply_mask_lt env depth code st log t seen r b k :
  post empty code r = Upper b -> (b <? k)%N = true ->
  traced depth env code st log = Some (ResOk t, seen) ->
  eval_expr (st_regs t) (EBin BLt (EVar r) (EConst k)) = eval_expr (st_regs t) (EConst 1).
Proof.
  intros fact_at_site fits run.
  pose proof (learned env depth empty code st log t seen (fun _ => I) run r) as bound.
  rewrite fact_at_site in bound. exact (mask_lt (st_regs t) r b k bound fits).
Qed.

Fixpoint specialize (f : Facts) code :=
  match code with
  | IRSeq a b => IRSeq (specialize f a) (specialize (post f a) b)
  | IRFrame slots a => IRFrame slots (specialize f a)
  | IRLoop n e a => IRLoop n e (specialize empty a)
  | IRBranch e a b => IRBranch (check f (reduce f e)) (specialize f a) (specialize f b)
  | IRValAssign r x => IRValAssign r (reduce f x)
  | IRRead r c i => IRRead r c (reduce f i)
  | IRWrite c i x => IRWrite c (reduce f i) (reduce f x)
  | _ => code
  end.

Definition transform := specialize empty.

Theorem traces env depth code f st log :
  agrees f (st_regs st) ->
  traced depth (map_env transform env) (specialize f code) st log = traced depth env code st log.
Proof.
  revert code f st log. induction depth as [|d IH]; intros code f st log H; [reflexivity|].
  destruct code; cbn [specialize traced eval_stage0]; try reflexivity.
  - now rewrite reduced.
  - unfold leaf. now rewrite !reduced.
  - unfold leaf. now rewrite !reduced.
  - rewrite IH by exact H. destruct (traced d env code1 st log) as [[[] mid]|] eqn:A; try reflexivity.
    apply IH. eapply learned; eassumption.
  - rewrite checked, reduced by exact H.
    destruct (eval_expr _ _) as [v|]; [destruct (N.eqb v 0); now apply IH|reflexivity].
  - destruct bound as [|n]; [reflexivity|]. destruct (eval_expr _ _) as [v|]; [|reflexivity].
    destruct (N.eqb v 0); [reflexivity|]. rewrite IH by (intro i; exact I).
    destruct (traced d env code st log) as [[[] seen]|]; try reflexivity.
    apply (IH (IRLoop n cond code) empty). intro i. exact I.
  - now rewrite IH by exact H.
  - unfold map_env at 1. destruct (env callee) as [[slots body] src]. f_equal.
    apply (IH body empty). intro i. exact I.
Qed.

Lemma peak_unchanged env charge depth f code :
  peak (map_env transform env) charge depth (specialize f code) = peak env charge depth code.
Proof.
  revert f code. induction depth as [|d IH]; intros f code; [reflexivity|].
  destruct code; cbn [peak specialize]; try reflexivity; try solve [now rewrite !IH].
  unfold map_env at 1. destruct (env callee) as [[[] body] src]; [apply (IH empty)|reflexivity].
Qed.

Definition output env := opt_env (map_env transform env).
Definition emit code := opt_stmt (transform code).

Theorem verified env code : preserves env code (output env) (emit code).
Proof.
  eapply compose; [|apply clean]. split.
  - intros st log r. unfold transform at 2.
    assert (H : agrees empty (st_regs st)) by (intro i; exact I).
    now setoid_rewrite (fun d => traces env d code empty st log H).
  - intros charge b [d [n [E L]]]. exists d,n. split; [apply eq_trans with (peak env charge d code)|exact L].
    + apply peak_unchanged.
    + exact E.
Qed.
End StageSpecialize.
