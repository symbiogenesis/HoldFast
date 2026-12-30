(* SPDX-License-Identifier: Apache-2.0 *)
(* Compare the [new interpreter](native_stage0_machine.v#run) against
   [guarded Stage 0](native_stage0_guard.v#run), including failure,
   private saves, caller restoration and all arena access events. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_frames
  native_stage0_layout native_stage0_stack native_stage0_bank native_stage0_machine.
Import NativeStage0IR StageTrace StageLayout StageBank StageMachine ListNotations.
Local Open Scope nat_scope.

Module StageRealization.
Section Allocation.
Context (compact : bool).

Definition agrees n (r : nat -> IRVal) f :=
  forall i, place compact i < n -> r i = fetch f (place compact i).

Definition same ks n a b :=
  st_mem a = memory b /\ st_loans a = loans b /\
  agrees n (st_regs a) (regs b) /\ slots ks (st_slots a) (private b).

Definition outcome ks n (x : option (StepRes * list event)) (y : answer) :=
  match x,y with
  | None,None => True
  | Some (r,l), Some (tag,b,seen) =>
    l = seen /\ same ks n (res_state r) b /\
    match r,tag with
    | ResOk _,Done => True
    | ResErrExit _ e,Failed j | ResTrap _ e,Fault j => e = j
    | _,_ => False
    end
  | _,_ => False
  end.

Lemma lookup n r s i :
  agrees n r (regs s) -> place compact i < n -> r i = read compact n s i.
Proof. intros R H. unfold read. rewrite (proj2 (Nat.ltb_lt _ _) H). auto. Qed.

Lemma expression_ok n r s e :
  agrees n r (regs s) -> expression compact e <= n ->
  eval_expr r e = eval_expr (read compact n s) e.
Proof.
  intro R. induction e; cbn [eval_expr expression]; intro H; try reflexivity;
    try solve [rewrite (lookup n r s) by (assumption || lia); reflexivity].
  - now rewrite IHe.
  - rewrite IHe1, IHe2 by lia. reflexivity.
Qed.

Lemma arguments_ok n r s args j :
  agrees n r (regs s) -> arguments compact args <= n ->
  forall i, init_callee_regs_list args r j i = init_callee_regs_list args (read compact n s) j i.
Proof.
  intro R. revert j. induction args; intros j H i; [reflexivity|].
  cbn [arguments] in H. cbn [init_callee_regs_list].
  rewrite (lookup n r s a R ltac:(lia)), IHargs by lia. reflexivity.
Qed.

Lemma updated n r f i v :
  agrees n r f -> agrees n (upd_reg r i v) (assign f (place compact i) v).
Proof.
  intros R j H. rewrite update. unfold upd_reg. rewrite different. destruct (j =? i); auto.
Qed.

Lemma restored n r f :
  agrees n r f -> agrees n r (restore (suspend f) (soft f)).
Proof. intros R j H. rewrite recovered. auto. Qed.

Lemma pop ks n inner x y s m :
  slots ks s m -> outcome inner n x y ->
  outcome ks n (option_map (fun '(r,log) => (leave s r,log)) x) (option_map (back m) y).
Proof.
  intros H. destruct x as [[[] l]|],y as [[[[] t] r]|]; cbn [outcome]; try tauto.
  all: intros [E [[M [L [R _]]] F]]; try contradiction; repeat split; assumption.
Qed.

Lemma returned ks n child a b dst src x y :
  same ks n a b -> place compact src < child -> outcome [] child x y ->
  outcome ks n (option_map (fun '(r,log) => (resume a dst src r,log)) x)
    (option_map (return_to compact child (suspend (regs b)) (soft (regs b)) (private b) (loans b) dst src) y).
Proof.
  intros [_ [L [R S]]] C. apply restored in R.
  destruct x as [[[] l]|],y as [[[[] t] r]|]; cbn [outcome]; try tauto.
  all: intros [E [[M [_ [U _]]] F]]; try contradiction; cbn [res_state] in U;
    cbn [option_map resume return_to outcome res_state]; unfold same;
    cbn [st_regs st_slots st_mem st_loans write regs memory loans private];
    try rewrite (lookup _ _ _ src U C); try subst; repeat split; try assumption; now apply updated.
Qed.

Lemma call_entry ks n child a b args :
  same ks n a b -> arguments compact args <= n ->
  same [] child
    (mkState (st_mem a) (init_callee_regs_list args (st_regs a) 0) (init_frame_slots []) (fun _ => false))
    (Machine (memory b) (encode (fun i => if i <? child then init_callee_regs_list args (read compact n b) 0 (place compact i) else VInt 0)) empty (fun _ => false)).
Proof.
  intros [M [_ [R _]]] H. repeat split; [exact M| |apply zero].
  intros i I. cbn [st_regs regs]. rewrite encoded, (proj2 (Nat.ltb_lt _ _) I), inverse. now apply (arguments_ok n).
Qed.

Lemma counted ks code : count compact (lower ks code) = count compact code.
Proof. revert ks. induction code; intro ks; cbn [count lower]; try reflexivity; now rewrite ?IHcode, ?IHcode1, ?IHcode2. Qed.

Theorem simulation depth search env p ks n code a b log room cost :
  StageStack.ready search env ks code = true ->
  count compact code <= n ->
  peak compact search (link env) n (lower ks code) = Some cost ->
  cost <= room -> same ks n a b ->
  outcome ks n (StageGuard.run p depth env code a log)
    (run compact p depth (link env) n room (lower ks code) b log).
Proof.
  revert search ks n code a b log room cost.
  induction depth as [|fuel IH]; intros [|d] ks n code a b log room cost ok C P B Q;
    try discriminate; try exact I.
  destruct Q as [M [L [R S]]].
  destruct code; cbn [StageStack.ready wf_purecap_frame] in ok;
    cbn [count] in C; cbn [lower peak] in P; try discriminate;
    cbn [lower StageGuard.run run StageGuard.gate traced eval_stage0].
  all: repeat match goal with
    | |- context [eval_expr (st_regs ?s) ?e] => rewrite (expression_ok n _ b e R ltac:(lia))
    | |- context [st_regs ?s ?i] => rewrite (lookup n _ b i R ltac:(lia))
    end.
  all: try solve [
    repeat match goal with
    | |- context [eval_expr _ ?e] => destruct (eval_expr (read compact n b) e)
    | |- context [read _ ?m ?s ?i] => destruct (read compact n b i)
    | |- context [eval_cap_op ?op ?c] => destruct (eval_cap_op op c)
    end;
    cbn [option_map leaf outcome res_state]; unfold same;
    cbn [st_mem st_regs st_slots st_loans regs loans private memory write];
    try rewrite L; repeat split; try assumption; now apply updated].
  - destruct (eval_expr _ idx) as [off|] eqn:E, (read compact n b cap_reg) as [|c] eqn:D;
      try solve [repeat split; assumption].
    unfold valid. destruct (_ && _)%bool; [|repeat split; assumption].
    destruct (p _ _); [|exact I].
    cbn [option_map leaf outcome res_state st_mem]. rewrite (lookup n _ b cap_reg R ltac:(lia)), D,
      (expression_ok n _ b idx R ltac:(lia)), E, M.
    repeat split; try assumption. now apply updated.
  - destruct (eval_expr _ val) as [v|] eqn:V, (eval_expr _ idx) as [off|] eqn:E,
      (read compact n b cap_reg) as [|c] eqn:D; try solve [repeat split; assumption].
    unfold valid. destruct (_ && _)%bool; [|repeat split; assumption].
    destruct (p _ _); [|exact I].
    cbn [option_map leaf outcome res_state st_mem]. rewrite (lookup n _ b cap_reg R ltac:(lia)), D,
      (expression_ok n _ b idx R ltac:(lia)), E, M.
    unfold upd_mem. rewrite Nat.eqb_refl. repeat split; assumption.
  - apply slot in ok. rewrite (S _ _ ok). destruct (read compact n b src);
      repeat split; try assumption; apply put; auto; exact I.
  - apply slot in ok. rewrite (S _ _ ok). repeat split; try assumption. now apply updated.
  - apply slot in ok. rewrite (S _ _ ok). destruct (read compact n b src);
      repeat split; try assumption; apply put; auto; exact I.
  - apply slot in ok. rewrite (S _ _ ok). unfold load at 1.
    repeat split; try assumption. now apply updated.
  - apply andb_true_iff in ok as [A G].
    destruct (peak compact d _ n (lower ks code1)) as [x|] eqn:X,
             (peak compact d _ n (lower ks code2)) as [y|] eqn:Y; try discriminate.
    injection P as <-.
    pose proof (IH d ks n code1 a b log room x A ltac:(lia) X ltac:(lia) ltac:(repeat split;assumption)) as H.
    destruct (StageGuard.run _ fuel _ code1 a log) as [[[] l]|],
      (run compact _ fuel _ _ _ (lower ks code1) b log) as [[[[] t] r]|]; cbn [outcome] in H;
      try contradiction; try tauto; try exact H.
    destruct H as [-> [next _]]. eapply IH; [exact G|lia|exact Y|lia|exact next].
  - apply andb_true_iff in ok as [A G].
    destruct (peak compact d _ n (lower ks code1)) as [x|] eqn:X,
             (peak compact d _ n (lower ks code2)) as [y|] eqn:Y; try discriminate.
    injection P as <-.
    destruct (eval_expr _ cond) as [v|]; [|repeat split;assumption].
    destruct (N.eqb v 0); eapply IH;
      [exact G|lia|exact Y|lia|repeat split;assumption|exact A|lia|exact X|lia|repeat split;assumption].
  - destruct bound as [|k]; [repeat split;assumption|].
    destruct (eval_expr _ cond) as [v|]; [|repeat split;assumption].
    destruct (N.eqb v 0); [repeat split;assumption|].
    pose proof (IH d ks n code a b log room cost ok ltac:(lia) P B ltac:(repeat split;assumption)) as H.
    destruct (StageGuard.run _ fuel _ code a log) as [[[] l]|],
      (run compact _ fuel _ _ _ (lower ks code) b log) as [[[[] t] r]|]; cbn [outcome] in H;
      try contradiction; try tauto; try exact H.
    destruct H as [-> [next _]]. eapply (IH (Datatypes.S d) ks n (IRLoop k cond code)); eassumption.
  - destruct (peak compact d _ n (lower slot_kinds code)) as [x|] eqn:X; [|discriminate].
    injection P as <-. rewrite (proj2 (Nat.leb_le (bytes (cells slot_kinds)) room) ltac:(lia)).
    eapply pop; [exact S|]. eapply IH; [exact ok|exact C|exact X|lia|].
    repeat split; try assumption. apply zero.
  - unfold link at 1 in P. unfold link at 1.
    destruct (env callee) as [[[|k ks'] body] src] eqn:F; [|discriminate].
    cbn [cells] in P |- *.
    set (child := span compact arg_regs (lower [] body) src) in *.
    destruct (peak compact d _ child (lower [] body)) as [x|] eqn:X; [|discriminate].
    injection P as <-. rewrite (proj2 (Nat.leb_le (bill n child) room) ltac:(lia)).
    eapply returned; [repeat split;assumption|unfold child,span;lia|].
    eapply IH; [exact ok| |exact X|lia|].
    + unfold child,span. rewrite counted. lia.
    + eapply (call_entry ks); [repeat split;assumption|lia].
Qed.

End Allocation.
End StageRealization.
