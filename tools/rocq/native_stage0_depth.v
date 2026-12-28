(* SPDX-License-Identifier: Apache-2.0 *)
(* Bound the recursion depth of the [guarded interpreter](native_stage0_guard.v#run).
   Sibling evaluations reuse depth, but each loop back edge consumes one. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_frames.
Import NativeStage0IR StageTrace StageGuard StageFrames ListNotations.
Local Open Scope nat_scope.

Module StageDepth.

Section Analysis.
Context (env : FuncEnv).

Fixpoint need search code : option nat :=
  match search with
  | O => None
  | S d =>
    let child := need d in
    match code with
    | IRBranch _ a b | IRSeq a b => option_map S (join (child a) (child b))
    | IRLoop count _ body => option_map (fun n => S (count + n)) (child body)
    | IRFrame _ body => option_map S (child body)
    | IRCall id _ _ => let '(_, body, _) := env id in option_map S (child body)
    | IRUnknownOp _ => None
    | _ => Some 1
    end
  end.

(* A static frame certificate also rules out an unresolved or recursive
   call in an unexecuted branch, even under a zero-trip loop. *)
Theorem finite charge search code b :
  peak env charge search code = Some b -> exists n, need search code = Some n.
Proof.
  revert code b. induction search as [|d IH]; intros code b E; [discriminate|].
  destruct code; cbn [peak] in E; cbn [need]; try discriminate; try solve [eexists; reflexivity].
  all: try solve [
    destruct (peak _ _ d code1) as [x|] eqn:A, (peak _ _ d code2) as [y|] eqn:B; try discriminate;
    destruct (IH _ _ A) as [m M], (IH _ _ B) as [n N]; rewrite M, N; eexists; reflexivity].
  - destruct (IH _ _ E) as [m M]. rewrite M. eexists. reflexivity.
  - destruct (peak _ _ d code) as [x|] eqn:A; [|discriminate].
    destruct (IH _ _ A) as [m M]. rewrite M. eexists. reflexivity.
  - destruct (env callee) as [[[|k ks] body] src]; [|discriminate].
    destruct (IH _ _ E) as [m M]. rewrite M. eexists. reflexivity.
Qed.

Theorem completes fuel search code bound st log :
  need search code = Some bound -> bound <= fuel ->
  exists r seen, traced fuel env code st log = Some (r, seen).
Proof.
  revert search code bound st log. induction fuel as [|n IH]; intros [|d] code b st log E room;
    try discriminate.
  - destruct code; cbn [need] in E;
      repeat match type of E with
      | context [env ?id] => destruct (env id) as [[kinds body] src]
      | context [option_map _ (join ?x ?y)] => destruct x, y; cbn [join] in E
      | context [option_map _ (need ?d ?c)] => destruct (need d c)
      end; try discriminate; injection E as <-; lia.
  - destruct code; cbn [need] in E; cbn [traced eval_stage0]; try discriminate.
    all: try solve [
      repeat match goal with
      | |- context [eval_expr ?regs ?e] => destruct (eval_expr regs e)
      | |- context [st_regs ?s ?i] => destruct (st_regs s i)
      | |- context [st_slots ?s ?i] => destruct (st_slots s i) as [[] []]
      | |- context [eval_cap_op ?op ?c] => destruct (eval_cap_op op c)
      | |- context [(_ && _)%bool] => destruct (_ && _)%bool
      end; eexists; eexists; reflexivity].
    + destruct (need d code1) as [x|] eqn:A, (need d code2) as [y|] eqn:B; try discriminate.
      injection E as <-. destruct (IH _ _ _ st log A ltac:(lia)) as [r [mid R]].
      rewrite R. destruct r; [eapply IH; [exact B|lia]|eauto|eauto].
    + destruct (need d code1) as [x|] eqn:A, (need d code2) as [y|] eqn:B; try discriminate.
      injection E as <-. destruct (eval_expr _ _) as [v|]; [|eauto].
      destruct (N.eqb v 0); [eapply IH; [exact B|lia]|eapply IH; [exact A|lia]].
    + destruct (need d code) as [x|] eqn:A; [|discriminate].
      injection E as <-. destruct bound as [|k]; [eauto|].
      destruct (eval_expr _ _) as [v|]; [|eauto]. destruct (N.eqb v 0); [eauto|].
      destruct (IH _ _ _ st log A ltac:(lia)) as [r [mid R]].
      rewrite R. destruct r; [|eauto|eauto].
      eapply (IH (S d) _ (S (k + x))); [cbn [need]; now rewrite A|lia].
    + destruct (need d code) as [x|] eqn:A; [|discriminate].
      injection E as <-.
      destruct (IH _ _ _ (with_slots st (init_frame_slots slot_kinds)) log A ltac:(lia))
        as [r [mid R]]. rewrite R. eexists; eexists; reflexivity.
    + destruct (env callee) as [[kinds body] src].
      destruct (need d body) as [x|] eqn:A; [|discriminate]. injection E as <-.
      match goal with
      | |- context [traced n env body ?t log] =>
        destruct (IH _ _ _ t log A ltac:(lia)) as [r [mid R]]; rewrite R
      end. eexists; eexists; reflexivity.
Qed.

Definition within code fuel :=
  match need 256 code with Some n => n <=? fuel | _ => false end.

Theorem refusal fuel code policy st :
  within code fuel = true ->
  (run policy fuel env code st [] = None <->
    exists r seen e, traced fuel env code st [] = Some (r, seen) /\
      In e seen /\ permits policy e = false).
Proof.
  unfold within. destruct (need _ _) as [b|] eqn:E; [|discriminate].
  intro bound. apply Nat.leb_le in bound.
  destruct (completes _ _ _ _ st [] E bound) as [r [seen R]].
  rewrite simulation by reflexivity. rewrite R. cbn [select]. unfold clean.
  destruct (forallb (permits policy) seen) eqn:P.
  - split; [discriminate|]. intros [u [events [e [same [member bad]]]]].
    injection same as <- <-. rewrite forallb_forall in P. specialize (P e member). congruence.
  - split; [|reflexivity]. intros _. exists r, seen.
    clear R. induction seen as [|e rest IH]; [discriminate|].
    cbn [forallb] in P. destruct (permits policy e) eqn:H.
    + destruct (IH P) as [x [_ [member bad]]]. exists x. repeat split; auto. now right.
    + exists e. repeat split; auto. now left.
Qed.
End Analysis.

Example controls :
  let body := IRSeq IRNop IRNop in
  let env : FuncEnv := fun _ => ([], body, 0) in
  let loop := IRLoop 5 (EConst 1) (IRCall 0 [] 0) in
  let recur : FuncEnv := fun _ => ([], IRCall 0 [] 0, 0) in
  within env loop 9 = true /\ within env loop 8 = false /\
  within recur (IRBranch (EConst 0) loop IRNop) 999 = false /\
  within env (IRLoop 0 (EConst 0) (IRUnknownOp 0)) 10 = false.
Proof. vm_compute. repeat split. Qed.

End StageDepth.
