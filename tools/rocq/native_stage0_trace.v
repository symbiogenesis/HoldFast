(* SPDX-License-Identifier: Apache-2.0 *)
(* Follow the [Stage 0 evaluator](native_stage0_ir.v#eval_stage0) with a
   reverse log of successful arena accesses, including prefixes of traps. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat.
Require Import native_stage0_ir.
Import NativeStage0IR ListNotations.

Module StageTrace.

Inductive event :=
| Read (address : nat) (value : N)
| Write (address : nat) (value : N).

Definition leaf code st result (log : list event) :=
  match result with
  | ResOk after =>
    let access cap off (constructor : nat -> N -> event) :=
      match st_regs st cap, eval_expr (st_regs st) off with
      | VCap c, Some i =>
        let a := (cap_addr c + N.to_nat i)%nat in
        constructor a (st_mem after a) :: log
      | _, _ => log
      end in
    match code with
    | IRRead _ cap off => access cap off Read
    | IRWrite cap off _ => access cap off Write
    | _ => log
    end
  | _ => log
  end.

Definition resume (st : Stage0State) dst src result :=
  let caller m regs := mkState m regs (st_slots st) (st_loans st) in
  match result with
  | ResOk t => ResOk (caller (st_mem t) (upd_reg (st_regs st) dst (st_regs t src)))
  | ResErrExit t err => ResOk (caller (st_mem t) (upd_reg (st_regs st) dst (VInt err)))
  | ResTrap t err => ResTrap (caller (st_mem t) (st_regs st)) err
  end.

Definition leave slots result :=
  match result with
  | ResOk t => ResOk (with_slots t slots)
  | ResErrExit t err => ResErrExit (with_slots t slots) err
  | ResTrap t err => ResTrap (with_slots t slots) err
  end.

Fixpoint traced depth env code st log : option (StepRes * list event) :=
  match depth with
  | O => None
  | S fuel =>
    let run := traced fuel env in
    let both a b :=
      match run a st log with
      | Some (ResOk t, seen) => run b t seen
      | stopped => stopped
      end in
    match code with
    | IRSeq a b => both a b
    | IRBranch test yes no =>
      match eval_expr (st_regs st) test with
      | Some v => run (if N.eqb v 0 then no else yes) st log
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
        (run body (with_slots st (init_frame_slots kinds)) log)
    | IRCall f args dst =>
      let '(kinds, body, src) := env f in
      let initial := mkState (st_mem st) (init_callee_regs_list args (st_regs st) 0)
                             (init_frame_slots kinds) (fun _ => false) in
      option_map (fun '(r, seen) => (resume st dst src r, seen)) (run body initial log)
    | _ => option_map (fun r => (r, leaf code st r log)) (eval_stage0 1 env code st)
    end
  end.

Lemma forget_leaf code st log r :
  option_map fst (option_map (fun x => (x, leaf code st x log)) r) = r.
Proof. now destruct r. Qed.

Theorem forget_events depth env code st log :
  option_map fst (traced depth env code st log) = eval_stage0 depth env code st.
Proof.
  revert code st log. induction depth as [|n IH]; intros code st log; [reflexivity|].
  destruct code; cbn [traced eval_stage0]; try reflexivity; try apply forget_leaf.
  - rewrite <- (IH code1 st log).
    destruct (traced n env code1 st log) as [[[] seen]|]; try reflexivity. apply IH.
  - destruct (eval_expr _ _) as [v|]; [destruct (N.eqb v 0); apply IH|reflexivity].
  - destruct bound as [|bound]; [reflexivity|].
    destruct (eval_expr _ _) as [v|]; [|reflexivity].
    destruct (N.eqb v 0); [reflexivity|]. rewrite <- (IH code st log).
    destruct (traced n env code st log) as [[[] seen]|]; try reflexivity. apply IH.
  - rewrite <- (IH code _ log). unfold with_slots.
    destruct (traced n env code _ log) as [[[] seen]|]; reflexivity.
  - destruct (env callee) as [[kinds body] src]. rewrite <- (IH body _ log).
    destruct (traced n env body _ log) as [[[] seen]|]; reflexivity.
Qed.

(* The replay starts from the same memory, checks every read against the
   preceding writes and reconstructs the entire memory at return. *)
Fixpoint replay (initial : nat -> N) (log : list event) :=
  match log with
  | [] => Some initial
  | e :: rest =>
    match replay initial rest with
    | None => None
    | Some m =>
      match e with
      | Read a v => if N.eqb (m a) v then Some m else None
      | Write a v => Some (upd_mem m a v)
      end
    end
  end.

Theorem trace_memory initial depth env code st log result seen :
  replay initial log = Some (st_mem st) ->
  traced depth env code st log = Some (result, seen) ->
  replay initial seen = Some (st_mem (res_state result)).
Proof.
  revert code st log result seen. induction depth as [|n IH];
    intros code st log result seen ready run; [discriminate|].
  destruct code; cbn [traced eval_stage0] in run.
  all: try solve [
    repeat match type of run with
    | context [eval_expr ?regs ?e] => destruct (eval_expr regs e)
    | context [st_regs ?s ?r] => destruct (st_regs s r)
    | context [st_slots ?s ?i] => destruct (st_slots s i) as [[] []]
    | context [eval_cap_op ?op ?c] => destruct (eval_cap_op op c)
    end;
    injection run as <- <-; exact ready].
  - destruct (eval_expr _ _) as [i|] eqn:E; [|injection run as <- <-; exact ready].
    destruct (st_regs st cap_reg) as [|cap] eqn:C; [injection run as <- <-; exact ready|].
    destruct (_ && _)%bool; [|injection run as <- <-; exact ready].
    cbn [option_map leaf] in run. rewrite C, E in run.
    injection run as <- <-. cbn [replay res_state st_mem]. now rewrite ready, N.eqb_refl.
  - destruct (eval_expr _ idx) as [i|] eqn:E; [|injection run as <- <-; exact ready].
    destruct (eval_expr _ val) as [v|]; [|injection run as <- <-; exact ready].
    destruct (st_regs st cap_reg) as [|cap] eqn:C; [injection run as <- <-; exact ready|].
    destruct (_ && _)%bool; [|injection run as <- <-; exact ready].
    cbn [option_map leaf] in run. rewrite C, E in run.
    injection run as <- <-. cbn [replay res_state st_mem]. rewrite ready.
    unfold upd_mem. now rewrite Nat.eqb_refl.
  - destruct (traced n env code1 st log) as [[r mid]|] eqn:A; [|discriminate].
    pose proof (IH _ _ _ _ _ ready A) as next.
    destruct r; [eapply IH; eassumption|injection run as <- <-; exact next|injection run as <- <-; exact next].
  - destruct (eval_expr _ _) as [v|]; [eapply IH; eassumption|injection run as <- <-; exact ready].
  - destruct bound as [|bound]; [injection run as <- <-; exact ready|].
    destruct (eval_expr _ _) as [v|]; [|injection run as <- <-; exact ready].
    destruct (N.eqb v 0); [injection run as <- <-; exact ready|].
    destruct (traced n env code st log) as [[r mid]|] eqn:A; [|discriminate].
    pose proof (IH _ _ _ _ _ ready A) as next.
    destruct r; [eapply IH; eassumption|injection run as <- <-; exact next|injection run as <- <-; exact next].
  - destruct (traced n env code _ log) as [[r mid]|] eqn:A; [|discriminate].
    injection run as <- <-. destruct r; (eapply IH in A; [exact A|exact ready]).
  - destruct (env callee) as [[kinds body] src].
    destruct (traced n env body _ log) as [[r mid]|] eqn:A; [|discriminate].
    injection run as <- <-. destruct r; (eapply IH in A; [exact A|exact ready]).
Qed.

End StageTrace.
