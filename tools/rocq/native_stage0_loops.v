(* SPDX-License-Identifier: Apache-2.0 *)
(* Expand short [bounded loops](native_stage0_ir.v#IRStmt). A successful
   iteration executes its successor at one less depth. The trailing nop
   accounts for the final zero-trip test, even under depth exhaustion. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import native_stage0_ir native_stage0_opt native_stage0_trace native_stage0_guard
               native_stage0_frames native_stage0_control.
Import NativeStage0IR NativeStage0Opt StageTrace StageFrames ListNotations.
Local Open Scope nat_scope.

Module StagePass.

Definition map_env (pass : IRStmt -> IRStmt) (env : FuncEnv) : FuncEnv :=
  fun id => let '(slots, code, dst) := env id in (slots, pass code, dst).

Definition safe env code charge budget :=
  exists depth n, peak env charge depth code = Some n /\ n <= budget.

Lemma more env charge depth code n :
  peak env charge depth code = Some n ->
  forall extra, depth <= extra -> peak env charge extra code = Some n.
Proof.
  intros E extra H. induction H; [exact E|now apply StageControl.deeper].
Qed.

Lemma sequence env a b charge bound :
  safe env a charge bound -> safe env b charge bound ->
  safe env (IRSeq a b) charge bound.
Proof.
  intros [x [m [A L]]] [y [n [B H]]].
  exists (S (Nat.max x y)), (Nat.max m n). split; [|lia].
  cbn [peak]. rewrite (more _ _ _ _ _ A _ (Nat.le_max_l _ _)),
                      (more _ _ _ _ _ B _ (Nat.le_max_r _ _)). reflexivity.
Qed.

Lemma branch env e a b charge bound :
  safe env a charge bound -> safe env b charge bound ->
  safe env (IRBranch e a b) charge bound.
Proof.
  intros A B. destruct (sequence _ _ _ _ _ A B) as [[|d] [n [E L]]]; [discriminate|].
  now exists (S d), n.
Qed.

Definition preserves env code target output :=
  (forall st log r,
    (exists d, traced d env code st log = Some r) <->
    (exists d, traced d target output st log = Some r)) /\
  (forall charge b, safe env code charge b -> safe target output charge b).

Theorem compose env a mid b target c :
  preserves env a mid b -> preserves mid b target c -> preserves env a target c.
Proof.
  intros [A X] [B Y]. split.
  - intros st log r. rewrite A. apply B.
  - intros charge n safe_a. now apply Y, X.
Qed.

Theorem guarded env a target b :
  preserves env a target b -> StageControl.equivalent env a target b.
Proof.
  intros [A _] policy st r seen. split; intros [d E]; apply StageGuard.exact_run in E as [E ok].
  - destruct (proj1 (A st [] (r,seen)) (ex_intro _ d E)) as [k K].
    exists k. now apply StageGuard.exact_run.
  - destruct (proj2 (A st [] (r,seen)) (ex_intro _ d E)) as [k K].
    exists k. now apply StageGuard.exact_run.
Qed.

Theorem budget env a target b :
  preserves env a target b -> forall charge depth n,
  peak env charge depth a = Some n -> forall fuel st, fits target charge fuel n b st = true.
Proof.
  intros [_ B] charge depth n E fuel st.
  destruct (B charge n (ex_intro _ depth (ex_intro _ n (conj E (Nat.le_refl _))))) as [d [m [P L]]].
  eapply sufficient; eassumption.
Qed.

Theorem clean env code : preserves env code (opt_env env) (opt_stmt code).
Proof.
  split.
  - intros st log [r seen]. apply StageControl.traces. reflexivity.
  - intros charge b [d [n [E L]]].
    destruct (StageControl.budget _ _ _ _ _ E) as [m [F H]].
    exists d,m. split; [exact F|lia].
Qed.
End StagePass.

Module StageLoops.
Import StagePass.

Fixpoint copies count body :=
  match count with
  | O => IRNop
  | S n => IRSeq body (copies n body)
  end.

Fixpoint weight code :=
  match code with
  | IRSeq a b | IRBranch _ a b => S (weight a + weight b)
  | IRFrame _ a | IRLoop _ _ a => S (weight a)
  | _ => 1
  end.

Definition expand n e body :=
  match e with
  | EConst v =>
    if (((n <=? 8) && (weight body <=? 32)) && negb (N.eqb v 0))%bool then copies n body else IRLoop n e body
  | _ => IRLoop n e body
  end.

Fixpoint transform code :=
  match code with
  | IRSeq a b => IRSeq (transform a) (transform b)
  | IRBranch e a b => IRBranch e (transform a) (transform b)
  | IRFrame kinds a => IRFrame kinds (transform a)
  | IRLoop n e a => expand n e (transform a)
  | _ => code
  end.

Lemma expansion depth env n e body st log :
  traced depth env (expand n e body) st log = traced depth env (IRLoop n e body) st log.
Proof.
  unfold expand. destruct e; try reflexivity.
  destruct (_ && _)%bool eqn:test; [|reflexivity].
  apply Bool.andb_true_iff in test as [_ H]. apply Bool.negb_true_iff in H.
  revert n st log. induction depth as [|d IH]; intros [|n] st log; try reflexivity.
  cbn [copies traced eval_expr]. rewrite H.
  destruct (traced d env body st log) as [[[] seen]|]; auto.
Qed.

Theorem traces env depth code st log :
  traced depth (map_env transform env) (transform code) st log = traced depth env code st log.
Proof.
  revert code st log. induction depth as [|d IH]; intros code st log; [reflexivity|].
  destruct code; cbn [transform]; try rewrite expansion; cbn [traced eval_stage0]; try reflexivity.
  - rewrite IH. destruct (traced d env code1 st log) as [[[] seen]|]; auto.
  - destruct (eval_expr _ _) as [v|]; [destruct (N.eqb v 0); auto|reflexivity].
  - destruct bound as [|n]; [reflexivity|].
    destruct (eval_expr _ _) as [v|]; [|reflexivity].
    destruct (N.eqb v 0); [reflexivity|]. rewrite IH.
    destruct (traced d env code st log) as [[[] seen]|]; try reflexivity.
    rewrite <- expansion. apply (IH (IRLoop n cond code)).
  - now rewrite IH.
  - unfold map_env at 1. destruct (env callee) as [[slots body] src]. now rewrite IH.
Qed.

Lemma expand_safe env charge n e code b :
  safe env code charge b -> safe env (expand n e code) charge b.
Proof.
  intros H. assert (L : safe env (IRLoop n e code) charge b).
  { destruct H as [d [m proof]]. now exists (S d),m. }
  unfold expand. destruct e; try exact L.
  destruct (_ && _)%bool; [|exact L]. clear L. induction n.
  - exists 1,0. split; [reflexivity|lia].
  - now apply sequence.
Qed.

Theorem verified env code : preserves env code (map_env transform env) (transform code).
Proof.
  split; [intros st log r; now setoid_rewrite traces|].
  intros charge b [d [n [E L]]]. revert code b n E L.
  induction d as [|d IH]; intros code b n E L; [discriminate|].
  destruct code; cbn [peak] in E; cbn [transform]; try discriminate;
    try solve [exists 1,n; now split].
  1-2: destruct (peak _ _ d code1) as [m|] eqn:A, (peak _ _ d code2) as [k|] eqn:B;
    try discriminate; injection E as <-; first [apply sequence | apply branch];
    eapply IH; [eassumption|lia|eassumption|lia].
  - apply expand_safe. eapply IH; eassumption.
  - destruct (peak _ _ d code) as [m|] eqn:P; [|discriminate]. injection E as <-.
    destruct (IH code m m P (Nat.le_refl _)) as [f [k [F H]]].
    exists (S f), (charge slot_kinds + k). split; [cbn [peak]; now rewrite F|lia].
  - destruct (env callee) as [[[|k ks] body] src] eqn:A; [|discriminate].
    destruct (IH _ _ _ E L) as [f [m [P H]]]. exists (S f),m.
    split; [cbn [peak]; unfold map_env at 1; now rewrite A|exact H].
Qed.

Example controls :
  let body := IRSeq (IRWrite 0 (EConst 1) (EVar 3)) (IRFailExit 4) in
  transform (IRLoop 2 (EConst 1) body) = IRSeq body (IRSeq body IRNop) /\
  transform (IRLoop 9 (EConst 1) body) = IRLoop 9 (EConst 1) body /\
  transform (IRLoop 2 (EVar 1) body) = IRLoop 2 (EVar 1) body.
Proof. repeat split. Qed.
End StageLoops.
