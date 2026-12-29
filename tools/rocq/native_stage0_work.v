(* SPDX-License-Identifier: Apache-2.0 *)
(* Count every statement visited by the [policy interpreter](native_stage0_guard.v#run),
   including its denied or trapping prefix. Siblings add their visits,
   while they reuse the [recursion limit](native_stage0_depth.v#need). *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard.
Import NativeStage0IR StageTrace StageGuard ListNotations.
Local Open Scope N_scope.

Module StageWork.

Definition answer := option (StepRes * list event).
Definition finish (x : answer) := (x,1).
Definition charge (x : answer * N) := (fst x, 1 + snd x).

Definition chain (x : answer * N) (next : Stage0State -> list event -> answer * N) :=
  match x with
  | (Some (ResOk st,log), cost) =>
    let '(out,more) := next st log in (out, 1 + cost + more)
  | _ => charge x
  end.

Definition returning (f : StepRes -> StepRes) (x : answer * N) :=
  (option_map (fun '(r,seen) => (f r,seen)) (fst x), 1 + snd x).

Fixpoint meter p depth (env : FuncEnv) code st log : answer * N :=
  match depth with
  | O => (None,0)
  | S fuel =>
    let step := meter p fuel env in
    match code with
    | IRSeq a b => chain (step a st log) (step b)
    | IRBranch test yes no =>
      match eval_expr (st_regs st) test with
      | Some v => charge (step (if v =? 0 then no else yes) st log)
      | None => finish (Some (ResTrap st 7,log))
      end
    | IRLoop O _ _ => finish (Some (ResOk st,log))
    | IRLoop (S n) test body =>
      match eval_expr (st_regs st) test with
      | Some v => if v =? 0 then finish (Some (ResOk st,log))
                  else chain (step body st log) (step (IRLoop n test body))
      | None => finish (Some (ResTrap st 8,log))
      end
    | IRFrame kinds body =>
      returning (leave (st_slots st)) (step body (with_slots st (init_frame_slots kinds)) log)
    | IRCall f args dst =>
      let '(kinds, body, src) := env f in
      let initial := mkState (st_mem st) (init_callee_regs_list args (st_regs st) 0)
                             (init_frame_slots kinds) (fun _ => false) in
      returning (resume st dst src) (step body initial log)
    | _ => finish (if gate p st code then traced 1 env code st log else None)
    end
  end.

Lemma chain_result x next :
  fst (chain x next) =
  match fst x with
  | Some (ResOk st,log) => fst (next st log)
  | stopped => stopped
  end.
Proof.
  destruct x as [[[[] log]|] cost]; try reflexivity. cbn [chain fst]. now destruct (next _ _).
Qed.

Theorem exact p depth env code st log :
  fst (meter p depth env code st log) = run p depth env code st log.
Proof.
  revert code st log. induction depth as [|n IH]; intros code st log; [reflexivity|].
  destruct code; cbn [meter run]; try reflexivity.
  - rewrite chain_result, IH. destruct (run _ _ _ _ _ _) as [[[] seen]|]; auto.
  - destruct (eval_expr _ _); [apply IH|reflexivity].
  - destruct bound as [|k]; [reflexivity|].
    destruct (eval_expr _ _) as [v|]; [|reflexivity]. destruct (v =? 0); [reflexivity|].
    rewrite chain_result, IH. destruct (run _ _ _ _ _ _) as [[[] seen]|]; auto.
  - unfold returning. cbn [fst]. now rewrite IH.
  - destruct (env callee) as [[ks body] src]. unfold returning. cbn [fst]. now rewrite IH.
Qed.

Definition join (op : N -> N -> N) a b :=
  match a, b with
  | Some x, Some y => Some (1 + op x y)
  | _, _ => None
  end.

Fixpoint limit search (env : FuncEnv) code :=
  match search with
  | O => None
  | S n =>
    let child := limit n env in
    match code with
    | IRSeq a b => join N.add (child a) (child b)
    | IRBranch _ a b => join N.max (child a) (child b)
    | IRLoop count _ body => option_map (fun x => 1 + N.of_nat count * (1 + x)) (child body)
    | IRFrame _ body => option_map (N.add 1) (child body)
    | IRCall f _ _ => let '(_,body,_) := env f in option_map (N.add 1) (child body)
    | IRUnknownOp _ => None
    | _ => Some 1
    end
  end.

Lemma chain_cost x next a b :
  snd x <= a -> (forall st log, snd (next st log) <= b) ->
  snd (chain x next) <= 1 + (a+b).
Proof.
  destruct x as [[[[] log]|] cost]; intros H G; cbn [snd] in H; try (unfold chain,charge; cbn [snd]; lia).
  cbn [chain]. specialize (G st log). destruct (next st log). cbn [snd] in *. lia.
Qed.

Theorem bound p depth search env code st log ceiling :
  limit search env code = Some ceiling ->
  snd (meter p depth env code st log) <= ceiling.
Proof.
  revert search code st log ceiling.
  induction depth as [|n IH]; intros [|d] code st log b E; try discriminate; try apply N.le_0_l.
  destruct code; cbn [limit] in E; cbn [meter]; try discriminate;
    try solve [injection E as <-; reflexivity].
  - destruct (limit d env code1) as [x|] eqn:A, (limit d env code2) as [y|] eqn:B; try discriminate.
    injection E as <-. apply chain_cost; [now apply (IH d)|intros; now apply (IH d)].
  - destruct (limit d env code1) as [x|] eqn:A, (limit d env code2) as [y|] eqn:B; try discriminate.
    injection E as <-. match goal with |- ?a <= _ => change (a <= 1 + N.max x y) end.
    destruct (eval_expr _ _) as [v|]; [|unfold finish; cbn [snd]; lia].
    unfold charge. cbn [snd]. destruct (v =? 0).
    + pose proof (IH _ _ st log _ B). lia.
    + pose proof (IH _ _ st log _ A). lia.
  - destruct (limit d env code) as [x|] eqn:A; [|discriminate]. injection E as <-.
    match goal with |- ?a <= _ => change (a <= 1 + N.of_nat bound * (1 + x)) end.
    destruct bound as [|k]; [reflexivity|]. destruct (eval_expr _ _) as [v|]; [|unfold finish; cbn [snd]; lia].
    destruct (v =? 0); [unfold finish; cbn [snd]; lia|].
    rewrite Nat2N.inj_succ, N.mul_succ_l.
    replace (1 + (N.of_nat k * (1 + x) + (1 + x))) with (1 + (x + (1 + N.of_nat k * (1 + x)))) by lia.
    apply chain_cost; [now apply (IH d)|].
    intros. apply (IH (S d)). cbn [limit]. now rewrite A.
  - destruct (limit d env code) as [x|] eqn:A; [|discriminate]. injection E as <-.
    unfold returning. cbn [snd]. match goal with |- ?a <= _ => change (a <= 1 + x) end.
    apply N.add_le_mono; [reflexivity|now apply (IH d)].
  - destruct (env callee) as [[ks body] src].
    destruct (limit d env body) as [x|] eqn:A; [|discriminate]. injection E as <-.
    unfold returning. cbn [snd]. match goal with |- ?a <= _ => change (a <= 1 + x) end.
    apply N.add_le_mono; [reflexivity|now apply (IH d)].
Qed.

Example controls :
  let env : FuncEnv := fun _ => ([],IRWrite 0 (EConst 0) (EConst 7),0%nat) in
  let st := mkState (fun _ => 0) (fun _ => VCap (mkCapVal true 0 1 0 true true))
    (init_frame_slots []) (fun _ => false) in
  let op := IRCall 0 [0%nat] 1 in
  let code := IRLoop 9 (EConst 1) (IRSeq op op) in
  limit 4 env code = Some 55 /\ limit 3 env code = None /\
  snd (meter (fun _ _ => true) 13 env code st []) = 55 /\
  meter (fun _ _ => false) 13 env code st [] = (None,4) /\
  snd (meter (fun _ _ => true) 13 env (IRSeq (IRFailExit 4) code) st []) = 2.
Proof. vm_compute. repeat split. Qed.

End StageWork.
