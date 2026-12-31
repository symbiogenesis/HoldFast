(* SPDX-License-Identifier: Apache-2.0 *)
(* Join the [erased export](native_stage0_erasure.v#projection) to fresh
   static callees, budgets and the [history-backed entry](native_stage0_entry.v#invoke). *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_opt native_stage0_trace native_stage0_frames native_stage0_control
  native_stage0_guard native_stage0_depth native_stage0_entry native_stage0_authority
  native_stage0_export native_stage0_erasure native_stage0_loops native_stage0_specialize
  native_stage0_inline.
Import NativeStage0IR StageTrace StageFrames StagePass ListNotations.
Local Open Scope nat_scope.

Module StagePipeline.

Definition middle env := StageSpecialize.output (map_env StageLoops.transform env).
Definition prepare code := StageSpecialize.emit (StageLoops.transform code).
Definition dispatch env := StageInline.output (middle env).
Definition emit env code := StageInline.emit (middle env) (prepare code).

Theorem linked env id :
  dispatch env id = map_env (emit env) env id.
Proof.
  unfold dispatch, StageInline.output, middle, StageSpecialize.output,
    NativeStage0Opt.opt_env, map_env. destruct (env id) as [[slots body] src]. reflexivity.
Qed.

Theorem verified env code : preserves env code (dispatch env) (emit env code).
Proof.
  eapply compose; [apply StageLoops.verified|].
  eapply compose; [apply StageSpecialize.verified|]. apply StageInline.verified.
Qed.

(* The transfer law for completed traces allows depth to change. Once
   both depth checks pass, the actual results agree at the supplied
   limits. In particular neither side can hide denial as exhaustion. *)
Lemma at_limit env code fuel st r :
  StageDepth.within env code fuel = true ->
  (exists d, traced d env code st [] = Some r) ->
  traced fuel env code st [] = Some r.
Proof.
  unfold StageDepth.within. destruct (StageDepth.need _ _ _) as [n|] eqn:E; [|discriminate].
  intros H [d D]. apply Nat.leb_le in H.
  destruct (StageDepth.completes _ _ _ _ _ st [] E H) as [u [log run]].
  pose proof (StageControl.more _ _ _ _ _ _ _ (Nat.le_max_l fuel d) run) as A.
  pose proof (StageControl.more _ _ _ _ _ _ _ (Nat.le_max_r fuel d) D) as B.
  rewrite A in B. injection B as <-. exact run.
Qed.

Definition check env code fuel :=
  StageAuthority.framed code && no_proof_ghosts code && check_loan_exits code &&
  census_closed code && wf_purecap_frame [] code && StageDepth.within env code fuel.

Definition both env code before after :=
  check env code before && check (dispatch env) (emit env code) after.

Local Opaque StageDepth.need emit dispatch.

Theorem guarded_at env code before after p st :
  both env code before after = true ->
  StageGuard.run p before env code st [] =
  StageGuard.run p after (dispatch env) (emit env code) st [].
Proof.
  unfold both, check. rewrite !andb_true_iff. intros [[_ H] [_ T]].
  unfold StageDepth.within in H. destruct (StageDepth.need _ _ _) as [n|] eqn:B; [|discriminate].
  apply Nat.leb_le in H. destruct (StageDepth.completes _ _ _ _ _ st [] B H) as [r [log R]].
  pose proof (proj1 (verified env code) st [] (r,log)) as iff.
  pose proof (at_limit _ _ _ st _ T (proj1 iff (ex_intro _ before R))) as target.
  rewrite !StageGuard.simulation by reflexivity. now rewrite R,target.
Qed.

Theorem invoke env code before after origin history args ranges slots :
  both env code before after = true ->
  StageEntry.invoke origin history args ranges slots before env code =
  StageEntry.invoke origin history args ranges slots after (dispatch env) (emit env code).
Proof.
  intro checked. unfold StageEntry.invoke, StageGuard.execute.
  rewrite (guarded_at _ _ _ _ _ _ checked).
  unfold both, check in checked. rewrite !andb_true_iff in checked.
  destruct checked as [[[[[[A _] _] _] _] _] [[[[[B _] _] _] _] _]]. now rewrite A,B.
Qed.

Theorem publication env code before after origin history args ranges slots r log :
  both env code before after = true ->
  StageEntry.invoke origin history args ranges slots after (dispatch env) (emit env code) = Some (r,log) ->
  eval_stage0 before env code (StageEntry.initial origin history args ranges slots) = Some r /\
  exists writes,
    StageAuthority.record origin (fun a => a) (StageEntry.held ranges) history log = Some writes /\
    StageAuthority.represents (StageEntry.roots args) origin writes (st_mem (res_state r)) /\
    StageAuthority.preserved (StageEntry.roots args) origin history writes /\
    forall base len i, In (base,len) ranges -> base <= i < base + len ->
      StageAuthority.B.last_write writes (StageAuthority.address origin i) =
      StageAuthority.B.last_write history (StageAuthority.address origin i).
Proof.
  intros checked. rewrite <- (invoke _ _ _ _ _ _ _ _ _ checked).
  intro run. destruct (StageEntry.publication _ _ _ _ _ _ _ _ _ _ run)
    as [eval [_ [_ [_ [_ result]]]]]. now split.
Qed.

Definition table env before after (rows : list (string * IRStmt)) :=
  forallb (fun row => both env (snd row) before after) rows.

Definition optimized env (rows : list (string * IRStmt)) :=
  map (fun '(name, code) => (name, emit env code)) rows.

Lemma execution env rows before after name p st :
  table env before after rows = true ->
  StageErasure.observe (Some rows) name p before env st =
  StageErasure.observe (Some (optimized env rows)) name p after (dispatch env) st.
Proof.
  unfold StageErasure.observe, table, optimized.
  induction rows as [|[label code] rows IH]; [reflexivity|].
  cbn [find forallb map fst snd]. rewrite andb_true_iff. intros [this rest].
  destruct (String.eqb label name); [now apply guarded_at|now apply IH].
Qed.

Theorem exports env rows before after annotated erased sites client path digest capacity name p st :
  StageErasure.matches annotated erased sites ->
  StageExport.load erased client path digest capacity = Some rows ->
  table env before after rows = true ->
  StageErasure.observe (StageErasure.load_before annotated client path digest capacity)
    name p before env st =
  StageErasure.observe (Some (optimized env rows)) name p after (dispatch env) st.
Proof.
  intros E L. rewrite (StageErasure.projection _ _ _ _ _ _ _ E), L. apply execution.
Qed.

Local Transparent StageDepth.need emit dispatch.

Fixpoint collect_sites {A} (observe : IRStmt -> list A) code :=
  match code with
  | IRSeq a b | IRBranch _ a b => collect_sites observe a ++ collect_sites observe b
  | IRFrame _ a | IRLoop _ _ a => collect_sites observe a
  | _ => observe code
  end%list.

Definition reads := collect_sites (fun op => match op with IRRead _ _ i => [i] | _ => [] end).

Definition calls id := collect_sites (fun op => match op with
  | IRCall f args dst => if id =? f then [(args,dst)] else []
  | _ => []
  end).

Definition copies := collect_sites (fun op => match op with
  | IRValAssign dst (EBin BAnd (EVar r) (EConst 63)) => [([r],dst)]
  | _ => []
  end).

Fixpoint branches code :=
  match code with
  | IRSeq a b => branches a + branches b
  | IRBranch _ a b => S (branches a + branches b)
  | IRFrame _ a | IRLoop _ _ a => branches a
  | _ => 0
  end.

Definition mask m := EBin BAnd (EVar 0) (EConst m).
Definition slot m :=
  IRFrame [SlotInt;SlotInt] (IRSeq (IRValAssign 1 (mask m))
    (IRBranch (EBin BLt (EVar 1) (EConst 64)) (IRValAssign 6 (EVar 1)) (IRValAssign 6 (EConst 0)))).
Definition unchecked m :=
  IRFrame [SlotInt;SlotInt] (IRSeq (IRValAssign 1 (mask m)) (IRValAssign 6 (EVar 1))).

(* Interpret the [source fallback](../../examples/copy_service.hf#SlotIndex)
   with arbitrary caller registers, including an aliased input and output.
   A capability in place of the scalar must still trap before publication. *)
Definition slot_result m arg dst st :=
  match st_regs st arg with
  | VInt n =>
    let raw := N.land n m in
    let answer := if (raw <? 64)%N then raw else 0%N in
    Some (ResOk (mkState (st_mem st) (upd_reg (st_regs st) dst (VInt answer))
                         (st_slots st) (st_loans st)))
  | VCap _ => Some (ResTrap st 1)
  end.

Theorem slot_call env m arg dst st :
  env 5 = ([], slot m, 6) ->
  eval_stage0 5 env (IRCall 5 [arg] dst) st = slot_result m arg dst st.
Proof.
  destruct st as [mem regs slots loans]. intro provider.
  cbn [eval_stage0]. rewrite provider. unfold slot_result.
  cbv [slot mask eval_stage0 eval_expr eval_binop st_regs st_mem st_slots st_loans
       upd_reg init_callee_regs_list with_slots Nat.eqb].
  destruct (regs arg) as [n|c]; [|reflexivity].
  destruct (N.ltb (N.land n m) 64); reflexivity.
Qed.

Theorem slot_copy env arg dst st :
  eval_stage0 5 env (IRValAssign dst (EBin BAnd (EVar arg) (EConst 63))) st =
  slot_result 63 arg dst st.
Proof.
  destruct st as [mem regs slots loans].
  cbv [slot_result eval_stage0 eval_expr eval_binop st_regs st_mem st_slots st_loans].
  destruct (regs arg) as [n|c]; [|reflexivity].
  rewrite (proj2 (N.ltb_lt _ _) (N.le_lt_trans _ 63 64 (N.land_le_r n 63) ltac:(reflexivity))).
  reflexivity.
Qed.

Example controls :
  let env : FuncEnv := fun _ => ([],slot 63,6) in
  let arg := mkState (fun _ => 0%N) (fun _ => VInt 64) (init_frame_slots []) (fun _ => false) in
  let answer code := option_map (fun r => st_regs (res_state r) 6) (eval_stage0 8 env code arg) in
  let call := IRCall 0 [4] 2 in
  let changed := IRSeq (IRValAssign 1 (mask 63))
    (IRSeq (IRRead 1 3 (EConst 0)) (IRBranch (EBin BLt (EVar 1) (EConst 64)) IRNop (IRFailExit 9))) in
  let cap := VCap (mkCapVal true 0 1 0 true false) in
  let bad := mkState (fun _ => 0%N) (fun _ => cap) (init_frame_slots []) (fun _ => false) in
  emit env (slot 63) = unchecked 63 /\
  emit env (slot 127) = slot 127 /\
  answer (emit env (slot 127)) = Some (VInt 0) /\ answer (unchecked 127) = Some (VInt 64) /\
  emit env changed = changed /\
  emit env call = IRValAssign 2 (EBin BAnd (EVar 4) (EConst 63)) /\
  eval_stage0 8 (dispatch env) (emit env call) bad = Some (ResTrap bad 1) /\
  emit (fun _ => ([],slot 63,5)) call = call /\
  emit env (IRCall 0 [] 2) = IRCall 0 [] 2 /\
  emit (fun _ => ([],slot 127,6)) call = call /\
  both env (slot 63) 8 2 = false /\ both env (slot 63) 8 3 = true.
Proof. vm_compute. repeat split. Qed.
End StagePipeline.
