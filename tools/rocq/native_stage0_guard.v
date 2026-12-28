(* SPDX-License-Identifier: Apache-2.0 *)
(* Enforce a caller policy before an access in the
   [traced interpreter](native_stage0_trace.v#traced). *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import native_stage0_ir native_stage0_trace.
Import NativeStage0IR StageTrace ListNotations.
Local Open Scope nat_scope.

Module StageGuard.

(* None denotes a read. Its value must not be needed to authorize it. *)
Definition Policy := nat -> option N -> bool.
Definition permits (policy : Policy) e :=
  match e with
  | Read i _ => policy i None
  | Write i v => policy i (Some v)
  end.

Definition gate (policy : Policy) st code :=
  let access cap idx value :=
    match eval_expr (st_regs st) idx, st_regs st cap with
    | Some off, VCap c =>
      let i := cap_addr c + N.to_nat off in
      let right := match value with None => cap_perm_read c | Some _ => cap_perm_write c end in
      if cap_tag c && right && (cap_base c <=? i) && (i <? cap_base c + cap_length c)
      then policy i value else true
    | _, _ => true
    end in
  match code with
  | IRRead _ cap idx => access cap idx None
  | IRWrite cap idx val =>
    match eval_expr (st_regs st) val with Some v => access cap idx (Some v) | None => true end
  | _ => true
  end.

(* A capability fault retains the original trap. A policy denial aborts
   the entire functional call without publishing any state. The caller's
   policy stays fixed even when a callee has a fresh local loan vector. *)
Fixpoint run (policy : Policy) depth env code st log : option (StepRes * list event) :=
  match depth with
  | O => None
  | S fuel =>
    let step := run policy fuel env in
    let both a b :=
      match step a st log with
      | Some (ResOk t, seen) => step b t seen
      | stopped => stopped
      end in
    match code with
    | IRSeq a b => both a b
    | IRBranch test yes no =>
      match eval_expr (st_regs st) test with
      | Some v => step (if N.eqb v 0 then no else yes) st log
      | None => Some (ResTrap st 7, log)
      end
    | IRLoop O _ _ => Some (ResOk st, log)
    | IRLoop (S n) test body =>
      match eval_expr (st_regs st) test with
      | Some v => if N.eqb v 0 then Some (ResOk st, log) else both body (IRLoop n test body)
      | None => Some (ResTrap st 8, log)
      end
    | IRFrame kinds body =>
      option_map (fun '(r, seen) => (leave (st_slots st) r, seen))
        (step body (with_slots st (init_frame_slots kinds)) log)
    | IRCall f args dst =>
      let '(kinds, body, src) := env f in
      let initial := mkState (st_mem st) (init_callee_regs_list args (st_regs st) 0)
                             (init_frame_slots kinds) (fun _ => false) in
      option_map (fun '(r, seen) => (resume st dst src r, seen)) (step body initial log)
    | _ => if gate policy st code then traced 1 env code st log else None
    end
  end.

Section Simulation.
Context (p : Policy) (env : FuncEnv).
Definition clean := forallb (permits p).

Lemma prefix depth code st log r seen :
  traced depth env code st log = Some (r, seen) ->
  clean seen = true -> clean log = true.
Proof.
  revert code st log r seen. induction depth as [|n IH]; intros code st log r seen E; [discriminate|].
  destruct code; cbn [traced] in E.
  all: try solve [
    destruct (eval_stage0 _ _ _ _) as [u|]; [|discriminate];
    injection E as <- <-; destruct u; cbn [leaf]; try trivial;
    destruct (st_regs st cap_reg), (eval_expr (st_regs st) idx); try trivial;
    unfold clean; cbn [forallb]; rewrite andb_true_iff; tauto].
  - destruct (traced n env code1 st log) as [[first mid]|] eqn:A; [|discriminate].
    intro H. apply (IH _ _ _ _ _ A). destruct first; [eapply IH; eassumption|injection E as <- <-; trivial|injection E as <- <-; trivial].
  - destruct (eval_expr _ _); [eapply IH; eassumption|injection E as <- <-; trivial].
  - destruct bound as [|bound]; [injection E as <- <-; trivial|].
    destruct (eval_expr _ _) as [v|]; [|injection E as <- <-; trivial].
    destruct (N.eqb v 0); [injection E as <- <-; trivial|].
    destruct (traced n env code st log) as [[first mid]|] eqn:A; [|discriminate].
    intro H. apply (IH _ _ _ _ _ A). destruct first; [eapply IH; eassumption|injection E as <- <-; trivial|injection E as <- <-; trivial].
  - destruct (traced n env code _ log) as [[first mid]|] eqn:A; [|discriminate].
    injection E as <- <-. eapply IH; eassumption.
  - destruct (env callee) as [[kinds body] src].
    destruct (traced n env body _ log) as [[first mid]|] eqn:A; [|discriminate].
    injection E as <- <-. eapply IH; eassumption.
Qed.

Definition select (answer : option (StepRes * list event)) :=
  match answer with
  | Some (_, seen) => if clean seen then answer else None
  | None => None
  end.

Lemma denied depth code st log :
  clean log = false -> select (traced depth env code st log) = None.
Proof.
  intro bad. destruct (traced depth env code st log) as [[r seen]|] eqn:E; [|reflexivity].
  cbn [select]. destruct (clean seen) eqn:H; [|reflexivity].
  rewrite (prefix _ _ _ _ _ _ E H) in bad. discriminate.
Qed.

Lemma simulation depth code st log :
  clean log = true ->
  run p depth env code st log = select (traced depth env code st log).
Proof.
  revert code st log. induction depth as [|n IH]; intros code st log prior; [reflexivity|].
  destruct code; cbn [run traced gate].
  all: try solve [destruct (eval_stage0 _ _ _ _) as [[]|]; cbn [option_map leaf select]; now rewrite ?prior].
  - cbn [eval_stage0]. destruct (eval_expr _ _) as [v|] eqn:E, (st_regs st cap_reg) as [|c] eqn:C;
      try solve [cbn [option_map leaf select]; now rewrite prior].
    destruct (_ && _)%bool; [|cbn [option_map leaf select]; now rewrite prior].
    cbn [option_map leaf select]. rewrite C, E. unfold clean in *. cbn [forallb permits].
    rewrite prior, andb_true_r. now destruct (p _ _).
  - cbn [eval_stage0]. destruct (eval_expr _ idx) as [i|] eqn:E, (eval_expr _ val) as [v|], (st_regs st cap_reg) as [|c] eqn:C;
      try solve [cbn [option_map leaf select]; now rewrite prior].
    destruct (_ && _)%bool; [|cbn [option_map leaf select]; now rewrite prior].
    cbn [option_map leaf select]. rewrite C, E. unfold clean in *. cbn [forallb permits st_mem].
    unfold upd_mem. rewrite Nat.eqb_refl, prior, andb_true_r. now destruct (p _ _).
  - rewrite (IH _ _ _ prior).
    destruct (traced n env code1 st log) as [[first mid]|]; [|reflexivity].
    destruct first; cbn [select]; destruct (clean mid) eqn:H; try reflexivity.
    + now apply IH.
    + symmetry. now apply denied.
  - destruct (eval_expr _ _); [now apply IH|cbn [select]; now rewrite prior].
  - destruct bound as [|bound]; [cbn [select]; now rewrite prior|].
    destruct (eval_expr _ _) as [v|]; [|cbn [select]; now rewrite prior].
    destruct (N.eqb v 0); [cbn [select]; now rewrite prior|].
    rewrite (IH _ _ _ prior).
    destruct (traced n env code st log) as [[first mid]|]; [|reflexivity].
    destruct first; cbn [select]; destruct (clean mid) eqn:H; try reflexivity.
    + now apply IH.
    + symmetry. now apply denied.
  - rewrite (IH _ _ _ prior).
    destruct (traced n env code _ log) as [[first mid]|]; [|reflexivity].
    cbn [option_map select]. now destruct (clean mid).
  - destruct (env callee) as [[kinds body] src]. rewrite (IH _ _ _ prior).
    destruct (traced n env body _ log) as [[first mid]|]; [|reflexivity].
    cbn [option_map select]. now destruct (clean mid).
Qed.

Theorem exact_run depth code st r seen :
  run p depth env code st [] = Some (r, seen) <->
  traced depth env code st [] = Some (r, seen) /\
  Forall (fun e => permits p e = true) seen.
Proof.
  rewrite simulation by reflexivity. rewrite Forall_forall, <- forallb_forall.
  destruct (traced depth env code st []) as [[u log]|]; [|intuition discriminate].
  cbn [select]. unfold clean. destruct (forallb (permits p) log) eqn:H.
  - split; [intro E; injection E as <- <-; auto|tauto].
  - split; [discriminate|intros [E bad]; injection E as <- <-; congruence].
Qed.
End Simulation.

Definition byte_policy (origin : N) (owner : nat -> nat) (loans : nat -> bool) : Policy :=
  fun i value =>
    (origin + N.of_nat i <? 68719476736)%N &&
    match value with
    | None => true
    | Some v => (v <? 256)%N && negb (loans (owner i))
    end.

Definition execute origin owner depth env code st :=
  run (byte_policy origin owner (st_loans st)) depth env code st [].

(* A nested callee cannot clear an incoming restriction by clearing its
   own flags. The rejected second write must not publish the first. *)
Example controls :
  let cap := VCap (mkCapVal true 0 2 0 true true) in
  let st := mkState (fun _ => 17%N) (fun _ => cap) (init_frame_slots [])
                    (fun i => Nat.eqb i 1) in
  let store i v := IRWrite 0 (EConst (N.of_nat i)) (EConst (N.of_nat v)) in
  let pair := IRSeq (store 0 23) (store 1 29) in
  let env : FuncEnv := fun _ => ([], pair, 0) in
  let call := IRCall 0 [0] 0 in
  let test origin c := execute origin (fun i => i) 6 env c st in
  option_map snd (traced 6 env call st []) = Some [Write 1 29; Write 0 23] /\
  test 0%N call = None /\
  option_map snd (test 0%N (IRRead 1 0 (EConst 1))) = Some [Read 1 17] /\
  test 68719476735%N (IRRead 1 0 (EConst 1)) = None /\
  test 0%N (store 0 256) = None /\
  option_map snd (test 68719476735%N (store 0 255)) = Some [Write 0 255] /\
  test 0%N (store 2 300) = Some (ResTrap st 3, []).
Proof. vm_compute. repeat split. Qed.
End StageGuard.
