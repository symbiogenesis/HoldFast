(* SPDX-License-Identifier: Apache-2.0 *)
(* A more restrictive translation check for [scalar rewrites](native_stage0_opt.v#opt_expr).
   Keep the control tree intact, including calls, so evaluation depth, arena
   events and caller reservations are observable even on a trap. *)
From Stdlib Require Import Lists.List NArith.NArith.
Require Import native_stage0_ir native_stage0_opt native_stage0_trace native_stage0_frames.
Import NativeStage0IR NativeStage0Opt StageTrace StageFrames ListNotations.
Local Open Scope nat_scope.

Module StageOptTrace.

Fixpoint normal code :=
  match code with
  | IRValAssign r x => IRValAssign r (opt_expr x)
  | IRRead r c i => IRRead r c (opt_expr i)
  | IRWrite c i x => IRWrite c (opt_expr i) (opt_expr x)
  | IRSeq a b => IRSeq (normal a) (normal b)
  | IRBranch x a b => IRBranch (opt_expr x) (normal a) (normal b)
  | IRLoop n x a => IRLoop n (opt_expr x) (normal a)
  | IRFrame slots a => IRFrame slots (normal a)
  | _ => code
  end.

Definition calls (env : FuncEnv) : FuncEnv :=
  fun id => let '(slots, code, dst) := env id in (slots, normal code, dst).

Section Rewrite.
Context (env target : FuncEnv) (linked : forall id, target id = calls env id).

Lemma normal_trace depth code st log :
  traced depth target (normal code) st log = traced depth env code st log.
Proof.
  revert code st log. induction depth as [|d IH]; intros code st log; [reflexivity|].
  destruct code; cbn [normal traced eval_stage0]; try reflexivity.
  - now rewrite opt_expr_preserves_eval.
  - unfold leaf. now rewrite !opt_expr_preserves_eval.
  - unfold leaf. now rewrite !opt_expr_preserves_eval.
  - rewrite IH. destruct (traced d env code1 st log) as [[[] seen]|]; auto.
  - rewrite opt_expr_preserves_eval. destruct (eval_expr _ _) as [v|]; [|reflexivity].
    destruct (N.eqb v 0); auto.
  - destruct bound as [|n]; [reflexivity|].
    rewrite opt_expr_preserves_eval. destruct (eval_expr _ _) as [v|]; [|reflexivity].
    destruct (N.eqb v 0); [reflexivity|].
    rewrite IH. destruct (traced d env code st log) as [[[] seen]|]; try reflexivity.
    apply (IH (IRLoop n cond code)).
  - now rewrite IH.
  - rewrite linked. unfold calls. destruct (env callee) as [[slots body] src]. now rewrite IH.
Qed.

Lemma normal_eval depth code st :
  eval_stage0 depth target (normal code) st = eval_stage0 depth env code st.
Proof.
  rewrite <- (forget_events _ target _ _ []), <- (forget_events _ env _ _ []).
  now rewrite normal_trace.
Qed.

Lemma normal_peak charge depth code :
  peak target charge depth (normal code) = peak env charge depth code.
Proof.
  revert code. induction depth as [|d IH]; intro code; [reflexivity|].
  destruct code; cbn [peak normal]; try reflexivity; try solve [now rewrite !IH].
  rewrite linked. unfold calls. destruct (env callee) as [[[] body] src]; auto.
Qed.

Lemma normal_fits charge depth budget code st :
  fits target charge depth budget (normal code) st = fits env charge depth budget code st.
Proof.
  revert budget code st. induction depth as [|d IH]; intros budget code st; [reflexivity|].
  destruct code; cbn [fits normal]; try reflexivity.
  - rewrite IH, normal_eval. destruct (eval_stage0 _ _ _ _) as [[]|]; try reflexivity.
    now rewrite IH.
  - rewrite opt_expr_preserves_eval. destruct (eval_expr _ _) as [v|]; [|reflexivity].
    destruct (N.eqb v 0); auto.
  - destruct bound as [|n]; [reflexivity|].
    rewrite opt_expr_preserves_eval. destruct (eval_expr _ _) as [v|]; [|reflexivity].
    destruct (N.eqb v 0); [reflexivity|].
    rewrite IH, normal_eval. destruct (eval_stage0 _ _ _ _) as [[]|]; try reflexivity.
    now rewrite (IH budget (IRLoop n cond code)).
  - now rewrite IH.
  - rewrite linked. unfold calls. destruct (env callee) as [[[] body] src]; auto.
Qed.

End Rewrite.

Definition equivalent (before after : FuncEnv) a b :=
  (forall depth st log, traced depth before a st log = traced depth after b st log) /\
  (forall charge depth, peak before charge depth a = peak after charge depth b) /\
  (forall charge depth budget st, fits before charge depth budget a st = fits after charge depth budget b st).

Theorem validate before after a b :
  (forall id, calls before id = calls after id) ->
  normal a = normal b ->
  equivalent before after a b.
Proof.
  intros dispatch code.
  assert (identity : forall id, calls before id = calls before id) by reflexivity.
  split; [|split]; intros.
  - now rewrite <- (normal_trace _ _ identity), <- (normal_trace _ _ dispatch), code.
  - now rewrite <- (normal_peak _ _ identity), <- (normal_peak _ _ dispatch), code.
  - now rewrite <- (normal_fits _ _ identity), <- (normal_fits _ _ dispatch), code.
Qed.

(* Reordering two equal bytes can preserve every register on return.
   Even an empty extra frame changes the budget. *)
Definition empty : FuncEnv := fun id => ([], IRUnknownOp id, 0).
Definition input := mkState (fun _ => 71%N)
  (fun i => if Nat.eqb i 0 then VCap (mkCapVal true 0 2 0 true false) else VInt 0)
  (init_frame_slots []) (fun _ => false).
Definition load := IRRead 1 0 (EConst 0).

Theorem swapped_loads :
  let next := IRRead 1 0 (EConst 1) in
  eval_stage0 2 empty (IRSeq load next) input = eval_stage0 2 empty (IRSeq next load) input /\
  traced 2 empty (IRSeq load next) input [] <> traced 2 empty (IRSeq next load) input [].
Proof. vm_compute. split; [reflexivity|discriminate]. Qed.

Theorem extra_frame :
  traced 2 empty load input [] = traced 2 empty (IRFrame [] load) input [] /\
  fits empty frame 2 0 load input <> fits empty frame 2 0 (IRFrame [] load) input.
Proof. vm_compute. split; [reflexivity|discriminate]. Qed.

End StageOptTrace.
