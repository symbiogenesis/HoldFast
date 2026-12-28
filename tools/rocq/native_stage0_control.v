(* SPDX-License-Identifier: Apache-2.0 *)
(* Preserve ordered arena effects when the [optimizer](native_stage0_opt.v#opt_stmt)
   removes control nodes. Depth is a recursion limit, so it can decrease. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import native_stage0_ir native_stage0_opt native_stage0_trace native_stage0_guard native_stage0_frames.
Import NativeStage0IR NativeStage0Opt StageTrace StageFrames ListNotations.
Local Open Scope nat_scope.

Module StageControl.

Lemma more env depth extra code st log answer :
  depth <= extra ->
  traced depth env code st log = Some answer ->
  traced extra env code st log = Some answer.
Proof.
  revert extra code st log answer. induction depth as [|d IH]; intros [|n] code st log answer enough E;
    try discriminate; try lia.
  apply Nat.succ_le_mono in enough.
  destruct code; cbn [traced] in *; try exact E.
  - destruct (traced d env code1 st log) as [[r mid]|] eqn:A; [|discriminate].
    rewrite (IH _ _ _ _ _ enough A). destruct r; [eapply IH; eassumption|exact E|exact E].
  - destruct (eval_expr _ _); [eapply IH; eassumption|exact E].
  - destruct bound; [exact E|].
    destruct (eval_expr _ _) as [v|]; [|exact E]. destruct (N.eqb v 0); [exact E|].
    destruct (traced d env code st log) as [[r mid]|] eqn:A; [|discriminate].
    rewrite (IH _ _ _ _ _ enough A). destruct r; [eapply IH; eassumption|exact E|exact E].
  - destruct (traced d env code _ log) as [[r mid]|] eqn:A; [|discriminate].
    now rewrite (IH _ _ _ _ _ enough A).
  - destruct (env callee) as [[kinds body] src].
    destruct (traced d env body _ log) as [[r mid]|] eqn:A; [|discriminate].
    now rewrite (IH _ _ _ _ _ enough A).
Qed.

Section Linked.
Context (env target : FuncEnv) (linked : forall id, target id = opt_env env id).

Theorem forward depth code st log answer :
  traced depth env code st log = Some answer ->
  traced depth target (opt_stmt code) st log = Some answer.
Proof.
  revert code st log answer. induction depth as [|d IH]; intros code st log answer E; [discriminate|].
  destruct code; cbn [traced eval_stage0] in E; cbn [opt_stmt]; try exact E.
  1-4: cbn [traced eval_stage0].
  - now rewrite opt_expr_preserves_eval.
  - unfold leaf in *. now rewrite !opt_expr_preserves_eval.
  - unfold leaf in *. now rewrite !opt_expr_preserves_eval.
  - destruct (st_regs st src); [exact E|]. rewrite opt_cap_op_preserves_eval.
    destruct (eval_cap_op _ _); exact E.
  - destruct (traced d env code1 st log) as [[r mid]|] eqn:A; [|discriminate].
    pose proof (IH _ _ _ _ A) as B.
    destruct (opt_seq_node_cases (opt_stmt code1) (opt_stmt code2))
      as [[same node]|[[err [same node]]|[[same node]|node]]]; rewrite node.
    + rewrite same in B. destruct d; [discriminate|]. injection B as <- <-.
      apply (more _ (S d)); [lia|]. now apply IH.
    + rewrite same in B. destruct d; [discriminate|]. injection B as <- <-. exact E.
    + apply (more _ d); [lia|]. destruct r as [t| |].
      * specialize (IH _ _ _ _ E). rewrite same in IH. destruct d; [discriminate|].
        injection IH as <-. exact B.
      * now rewrite B.
      * now rewrite B.
    + cbn [traced]. rewrite B. destruct r; [now apply IH|exact E|exact E].
  - destruct (opt_branch_node_cases (opt_expr cond) (opt_stmt code1) (opt_stmt code2))
      as [[v [fold node]]|node]; rewrite node.
    + rewrite <- opt_expr_preserves_eval, fold in E. cbn [eval_expr] in E.
      apply (more _ d); [lia|]. destruct (N.eqb v 0); now apply IH.
    + cbn [traced]. rewrite opt_expr_preserves_eval.
      destruct (eval_expr _ _) as [v|]; [|exact E]. destruct (N.eqb v 0); now apply IH.
  - destruct (opt_loop_node_cases bound (opt_expr cond) (opt_stmt code))
      as [[-> node]|[[k [-> [fold node]]]|node]]; rewrite node.
    + exact E.
    + rewrite <- opt_expr_preserves_eval, fold in E. exact E.
    + destruct bound as [|k]; [exact E|]. cbn [traced]. rewrite opt_expr_preserves_eval.
      destruct (eval_expr _ _) as [v|] eqn:V; [|exact E]. destruct (N.eqb v 0) eqn:Z; [exact E|].
      destruct (traced d env code st log) as [[r mid]|] eqn:A; [|discriminate].
      rewrite (IH _ _ _ _ A). destruct r; [|exact E|exact E].
      specialize (IH _ _ _ _ E). cbn [opt_stmt] in IH.
      destruct (opt_loop_node_cases k (opt_expr cond) (opt_stmt code))
        as [[zero node']|[[k' [_ [fold node']]]|node']]; rewrite node' in IH.
      * subst k. destruct d; exact IH.
      * rewrite <- opt_expr_preserves_eval, fold in V. injection V as <-. discriminate.
      * exact IH.
  - cbn [traced]. destruct (traced d env code _ log) as [[r mid]|] eqn:A; [|discriminate].
    now rewrite (IH _ _ _ _ A).
  - cbn [traced]. rewrite linked. unfold opt_env. destruct (env callee) as [[kinds body] src].
    destruct (traced d env body _ log) as [[r mid]|] eqn:A; [|discriminate].
    now rewrite (IH _ _ _ _ A).
Qed.

(* Obtain termination from the ordinary backward simulation. Determinism
   at a common larger depth then recovers the exact log, even on traps. *)
Theorem traces code st log r seen :
  (exists d, traced d env code st log = Some (r, seen)) <->
  (exists d, traced d target (opt_stmt code) st log = Some (r, seen)).
Proof.
  split; intros [d E]; [exists d; now apply forward|].
  pose proof (forget_events d target (opt_stmt code) st log) as ordinary.
  rewrite E, (same_calls d _ _ linked) in ordinary.
  destruct (opt_stmt_preserves_semantics_backward d env code st r (eq_sym ordinary)) as [f F].
  rewrite <- (forget_events _ _ _ _ log) in F.
  destruct (traced f env code st log) as [[u events]|] eqn:A; [|discriminate].
  pose proof (forward _ _ _ _ _ A) as B.
  apply (more _ _ (Nat.max d f) _ _ _ _ (Nat.le_max_l _ _)) in E.
  apply (more _ _ (Nat.max d f) _ _ _ _ (Nat.le_max_r _ _)) in B.
  rewrite E in B. injection B as <- <-. now exists f.
Qed.
End Linked.

Definition equivalent left a right b :=
  forall policy st r seen,
    (exists d, StageGuard.run policy d left a st [] = Some (r, seen)) <->
    (exists d, StageGuard.run policy d right b st [] = Some (r, seen)).

Theorem validate left a right b :
  (forall id, opt_env left id = opt_env right id) ->
  opt_stmt a = opt_stmt b ->
  equivalent left a right b.
Proof.
  intros link code policy st r seen.
  pose proof (traces left (opt_env left) (fun _ => eq_refl) a st [] r seen) as A.
  pose proof (traces right (opt_env left) link b st [] r seen) as B.
  rewrite code in A. split; intros [d E]; apply StageGuard.exact_run in E as [run ok].
  - destruct (proj2 B (proj1 A (ex_intro _ d run))) as [f F].
    exists f. now apply StageGuard.exact_run.
  - destruct (proj2 A (proj1 B (ex_intro _ d run))) as [f F].
    exists f. now apply StageGuard.exact_run.
Qed.

(* The static estimate includes dead code. Eliminating it can strictly
   reduce the peak, so use a one-way bound for each independent charge. *)
Lemma deeper env charge depth code n :
  peak env charge depth code = Some n -> peak env charge (S depth) code = Some n.
Proof.
  revert code n. induction depth as [|d IH]; intros code n E; [discriminate|].
  destruct code; cbn [peak] in E; try exact E.
  all: try solve [
    destruct (peak _ _ d code1) as [x|] eqn:A,
             (peak _ _ d code2) as [y|] eqn:B; try discriminate;
    change (join (peak env charge (S d) code1) (peak env charge (S d) code2) = Some n);
    now rewrite (IH _ _ A), (IH _ _ B)].
  - apply (IH _ _ E).
  - destruct (peak _ _ d code) as [x|] eqn:A; [|discriminate].
    change (option_map (Nat.add (charge slot_kinds)) (peak env charge (S d) code) = Some n).
    now rewrite (IH _ _ A).
  - destruct (env callee) as [[[|k ks] body] src] eqn:A; [|discriminate].
    cbn [peak]. rewrite A. exact (IH _ _ E).
Qed.

Theorem budget env charge depth code bound :
  peak env charge depth code = Some bound ->
  exists n, peak (opt_env env) charge depth (opt_stmt code) = Some n /\ n <= bound.
Proof.
  revert code bound. induction depth as [|d IH]; intros code b E; [discriminate|].
  destruct code; cbn [peak] in E; cbn [opt_stmt]; try discriminate;
    try solve [injection E as <-; exists 0; split; [reflexivity|lia]].
  - destruct (peak _ _ d code1) as [x|] eqn:A, (peak _ _ d code2) as [y|] eqn:B; try discriminate.
    injection E as <-. destruct (IH _ _ A) as [m [M l]], (IH _ _ B) as [n [N h]].
    destruct (opt_seq_node_cases (opt_stmt code1) (opt_stmt code2))
      as [[_ node]|[[err [_ node]]|[[_ node]|node]]]; rewrite node.
    + exists n. split; [now apply deeper|lia].
    + exists 0. split; [reflexivity|lia].
    + exists m. split; [now apply deeper|lia].
    + cbn [peak]. rewrite M, N. exists (Nat.max m n). split; [reflexivity|lia].
  - destruct (peak _ _ d code1) as [x|] eqn:A, (peak _ _ d code2) as [y|] eqn:B; try discriminate.
    injection E as <-. destruct (IH _ _ A) as [m [M l]], (IH _ _ B) as [n [N h]].
    destruct (opt_branch_node_cases (opt_expr cond) (opt_stmt code1) (opt_stmt code2))
      as [[v [_ node]]|node]; rewrite node.
    + destruct (N.eqb v 0); [exists n|exists m]; split; try lia; now apply deeper.
    + cbn [peak]. rewrite M, N. exists (Nat.max m n). split; [reflexivity|lia].
  - destruct (opt_loop_node_cases bound (opt_expr cond) (opt_stmt code))
      as [[_ node]|[[k [_ [_ node]]]|node]]; rewrite node;
      [exists 0; split; [reflexivity|lia]|exists 0; split; [reflexivity|lia]|exact (IH _ _ E)].
  - destruct (peak _ _ d code) as [x|] eqn:A; [|discriminate].
    injection E as <-. destruct (IH _ _ A) as [m [M l]].
    cbn [peak]. rewrite M. exists (charge slot_kinds + m). split; [reflexivity|lia].
  - cbn [peak]. unfold opt_env at 1.
    destruct (env callee) as [[[|k ks] body] src]; [exact (IH _ _ E)|discriminate].
Qed.

Corollary fits_after env charge depth code b fuel st :
  peak env charge depth code = Some b ->
  fits (opt_env env) charge fuel b (opt_stmt code) st = true.
Proof.
  intro E. destruct (budget _ _ _ _ _ E) as [n [P limit]].
  eapply sufficient; eassumption.
Qed.

Example eliminated :
  let env : FuncEnv := fun _ => ([], IRUnknownOp 0, 0) in
  let heavy := IRFrame [SlotCap; SlotInt] (IRRead 1 0 (EConst 1)) in
  let body := IRBranch (EConst 0) heavy (IRFailExit 4) in
  let code := IRFrame [] (IRSeq body heavy) in
  peak env frame 6 code = Some 2 /\
  peak (opt_env env) frame 6 (opt_stmt code) = Some 1 /\
  opt_stmt code = IRFrame [] (IRFailExit 4) /\
  opt_stmt code <> opt_stmt (IRFrame [] (IRSeq heavy body)).
Proof. vm_compute. repeat split. discriminate. Qed.
End StageControl.
