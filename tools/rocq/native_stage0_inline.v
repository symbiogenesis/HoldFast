(* SPDX-License-Identifier: Apache-2.0 *)
(* Inline scalar functions after [check elimination](native_stage0_specialize.v#verified).
   Match the actual dispatch entry. The temporary belongs to the callee
   and is never allocated in the caller's register bank. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_opt native_stage0_trace native_stage0_frames
               native_stage0_loops native_stage0_specialize.
Import NativeStage0IR NativeStage0Opt StageTrace StageFrames StagePass ListNotations.
Local Open Scope nat_scope.

Module StageInline.

Fixpoint arity e :=
  match e with
  | EConst _ => 0
  | EUn _ a => arity a
  | EBin _ a b => Nat.max (arity a) (arity b)
  | EVar r | ECapTag r | ECapBase r | ECapLen r | ECapReadPerm r | ECapWritePerm r => S r
  end.

Fixpoint rename args e :=
  let src r := nth r args 0 in
  match e with
  | EConst _ => e
  | EVar r => EVar (src r)
  | EUn op a => EUn op (rename args a)
  | EBin op a b => EBin op (rename args a) (rename args b)
  | ECapTag r => ECapTag (src r)
  | ECapBase r => ECapBase (src r)
  | ECapLen r => ECapLen (src r)
  | ECapReadPerm r => ECapReadPerm (src r)
  | ECapWritePerm r => ECapWritePerm (src r)
  end.

Lemma actual args regs base r :
  r < length args ->
  init_callee_regs_list args regs base (base+r) = regs (nth r args 0).
Proof.
  revert r base. induction args as [|x xs IH]; intros [|r] base H; cbn [length] in H; try lia.
  - cbn [init_callee_regs_list nth]. now rewrite Nat.add_0_r, Nat.eqb_refl.
  - cbn [init_callee_regs_list nth].
    rewrite (proj2 (Nat.eqb_neq (base+S r) base) ltac:(lia)), Nat.add_succ_r.
    apply (IH r (S base)). lia.
Qed.

Lemma arguments args regs e :
  arity e <= length args ->
  eval_expr (init_callee_regs_list args regs 0) e = eval_expr regs (rename args e).
Proof.
  induction e; cbn [arity rename eval_expr]; intro A; try reflexivity;
    try solve [pose proof (actual args regs 0 reg A) as E; cbn [Nat.add] in E; now rewrite E].
  - now rewrite IHe.
  - now rewrite IHe1, IHe2 by lia.
Qed.

(* The padding preserves the exact recursion depth until the proved
   control pass removes it. A trap occurs at the original assignment,
   before the scalar copy to the result register. *)
Definition padded dst e := IRSeq IRNop (IRSeq IRNop (IRSeq (IRValAssign dst e) IRNop)).

Definition recognize code :=
  match code with
  | IRFrame _ (IRSeq (IRValAssign tmp e) (IRValAssign ret (EVar from_reg))) =>
    if tmp =? from_reg then Some (ret,e) else None
  | _ => None
  end.

Lemma shape code ret e :
  recognize code = Some (ret,e) ->
  exists kinds tmp,
    code = IRFrame kinds (IRSeq (IRValAssign tmp e) (IRValAssign ret (EVar tmp))).
Proof.
  destruct code; try discriminate. destruct code; try discriminate.
  destruct code1; try discriminate. destruct code2; try discriminate.
  destruct e1; try discriminate. cbn [recognize]. destruct (dst =? reg) eqn:E; [|discriminate].
  apply Nat.eqb_eq in E. subst reg. intros H. injection H as <- <-. now exists slot_kinds,dst.
Qed.

Definition candidate (env : FuncEnv) id args dst :=
  let '(_,body,src) := env id in
  match recognize body with
  | Some (ret,e) =>
    if (ret =? src) && (arity e <=? length args) then Some (padded dst (rename args e)) else None
  | None => None
  end.

Lemma call env target depth id args dst inline st log :
  candidate env id args dst = Some inline ->
  traced depth target inline st log = traced depth env (IRCall id args dst) st log.
Proof.
  unfold candidate. destruct (env id) as [[slots body] src] eqn:C.
  destruct (recognize body) as [[ret e]|] eqn:R; [|discriminate].
  destruct (_ && _) eqn:test; [|discriminate]. injection 1 as <-.
  apply andb_true_iff in test as [same fits]. apply Nat.eqb_eq in same. subst ret.
  apply Nat.leb_le in fits. destruct (shape _ _ _ R) as [kinds [tmp ->]].
  destruct depth as [|[|[|[|d]]]]; [reflexivity| | | | ];
    cbn [traced padded]; rewrite C; try reflexivity.
  cbn [traced eval_stage0 with_slots st_regs]. rewrite (arguments _ _ _ fits).
  destruct (eval_expr (st_regs st) (rename args e)) as [n|] eqn:V;
    cbn [traced eval_stage0 eval_expr st_regs option_map]; rewrite V.
  - unfold upd_reg.
    rewrite Nat.eqb_refl. cbn [option_map resume leave st_regs with_slots].
    now rewrite Nat.eqb_refl.
  - now destruct st.
Qed.

Fixpoint transform env code :=
  match code with
  | IRCall id args dst =>
    match candidate env id args dst with Some c => c | None => code end
  | IRSeq a b => IRSeq (transform env a) (transform env b)
  | IRBranch e a b => IRBranch e (transform env a) (transform env b)
  | IRFrame slots a => IRFrame slots (transform env a)
  | IRLoop n e a => IRLoop n e (transform env a)
  | _ => code
  end.

Theorem traces env depth code st log :
  traced depth (map_env (transform env) env) (transform env code) st log =
  traced depth env code st log.
Proof.
  revert code st log. induction depth as [|d IH]; intros code st log; [reflexivity|].
  destruct code; cbn [transform traced eval_stage0]; try reflexivity.
  - rewrite IH. destruct (traced d env code1 st log) as [[[] seen]|]; auto.
  - destruct (eval_expr _ _) as [v|]; [destruct (N.eqb v 0); auto|reflexivity].
  - destruct bound as [|n]; [reflexivity|].
    destruct (eval_expr _ _) as [v|]; [|reflexivity].
    destruct (N.eqb v 0); [reflexivity|]. rewrite IH.
    destruct (traced d env code st log) as [[[] seen]|]; try reflexivity.
    apply (IH (IRLoop n cond code)).
  - now rewrite IH.
  - destruct (candidate env callee arg_regs ret_dst) as [c|] eqn:C.
    + exact (call _ _ (S d) _ _ _ _ st log C).
    + cbn [traced]. unfold map_env at 1. destruct (env callee) as [[slots body] src]. now rewrite IH.
Qed.

Lemma bound env charge depth code n :
  peak env charge depth code = Some n ->
  exists m, peak (map_env (transform env) env) charge (depth + 4) (transform env code) = Some m /\ m <= n.
Proof.
  revert code n. induction depth as [|d IH]; intros code n E; [discriminate|].
  destruct code; cbn [peak] in E; cbn [transform]; try discriminate;
    try solve [exists n; now split].
  1-2: destruct (peak _ _ d code1) as [x|] eqn:A, (peak _ _ d code2) as [y|] eqn:B; try discriminate;
    injection E as <-; destruct (IH _ _ A) as [m [M L]], (IH _ _ B) as [k [K H]];
    exists (Nat.max m k); split; [cbn [Nat.add peak]; now rewrite M,K|lia].
  - exact (IH _ _ E).
  - destruct (peak _ _ d code) as [m|] eqn:P; [|discriminate]. injection E as <-.
    destruct (IH _ _ P) as [k [F H]].
    exists (charge slot_kinds + k). split; [cbn [Nat.add peak]; now rewrite F|lia].
  - destruct (candidate env callee arg_regs ret_dst) as [c|] eqn:C.
    + unfold candidate in C. destruct (env callee) as [[slots body] src].
      destruct (recognize body) as [[ret e]|]; [|discriminate].
      destruct (_ && _); [|discriminate]. injection C as <-.
      exists 0. split; [eapply (more _ _ 4); [reflexivity|lia]|lia].
    + destruct (env callee) as [[[|k ks] body] src] eqn:A; [|discriminate].
      destruct (IH _ _ E) as [m [P H]]. exists m.
      split; [cbn [Nat.add peak]; unfold map_env at 1; now rewrite A|exact H].
Qed.

Definition output env := opt_env (map_env (transform env) env).
Definition emit env code := opt_stmt (transform env code).

Theorem verified env code : preserves env code (output env) (emit env code).
Proof.
  eapply compose; [|apply clean]. split.
  - intros st log r. now setoid_rewrite traces.
  - intros charge b [d [n [E L]]]. destruct (bound _ _ _ _ _ E) as [m [P H]].
    exists (d + 4),m. split; [exact P|lia].
Qed.
End StageInline.
