(* SPDX-License-Identifier: Apache-2.0 *)
(* Reconstruct the [host allocation](../toolchain/native_stage0_pipeline.py#_placements)
   and check that the translated operations cannot address padding. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_layout native_stage0_pipeline.
Import NativeStage0IR StageLayout ListNotations.
Local Open Scope nat_scope.

Module StagePlacement.

Fixpoint locations ks rest i :=
  match rest with
  | [] => []
  | k :: more => (k,offset ks k i) :: locations ks more (S i)
  end.

Definition plan ks := (reserve ks, locations ks ks 0).
Definition placement code :=
  match code with
  | IRFrame ks _ => Some (plan ks)
  | _ => None
  end.

Definition manifest env (rows : list (string * IRStmt)) :=
  map (fun '(name,code) => (name,placement (StagePipeline.emit env code))) rows.

Lemma item ks rest start i k :
  nth_error rest i = Some k ->
  nth_error (locations ks rest start) i = Some (k,offset ks k (start+i)).
Proof.
  revert rest start. induction i as [|i IH]; intros [|x tail] start H; try discriminate.
  - injection H as ->. now rewrite Nat.add_0_r.
  - replace (start + S i) with (S start + i) by lia. now apply IH.
Qed.

Theorem assigned ks i k :
  nth_error ks i = Some k ->
  nth_error (snd (plan ks)) i = Some (k,offset ks k i).
Proof. apply (item ks ks 0 i k). Qed.

Definition placed ks k unit :=
  exists i, nth_error ks i = Some k /\ offset ks k i = 8 * unit.

Fixpoint physical ks code : Prop :=
  match code with
  | IRSpillCap i _ | IRReloadCap _ i => placed ks SlotCap i
  | IRSpillInt i _ | IRReloadInt _ i => placed ks SlotInt i
  | IRSeq a b | IRBranch _ a b => physical ks a /\ physical ks b
  | IRLoop _ _ a => physical ks a
  | IRFrame bank body =>
    exists slots, bank = cells slots /\ physical slots body
  | _ => True
  end.

Theorem no_padding code ks :
  wf_purecap_frame ks code = true -> physical ks (lower ks code).
Proof.
  revert ks. induction code; intros ks H; cbn [wf_purecap_frame] in H;
    cbn [lower physical]; try exact I.
  1-4: apply slot in H; eexists; split; [exact H|reflexivity].
  1-2: apply andb_true_iff in H as [A B]; split; auto.
  - auto.
  - exists slot_kinds. auto.
Qed.

Theorem reserved ks k unit :
  placed ks k unit ->
  8 * unit + 8 * width k <= reserve ks /\
  exists n, unit = width k * n.
Proof.
  intros [i [H E]]. destruct (geometry _ _ _ H) as [A [n L]].
  split; [lia|exists n; destruct k; cbn [width] in *; lia].
Qed.

Example controls :
  let ks := [SlotInt;SlotCap;SlotInt;SlotInt] in
  plan ks = (48,[(SlotInt,16);(SlotCap,0);(SlotInt,24);(SlotInt,32)]) /\
  wf_purecap_frame (cells ks) (IRReloadCap 0 1) = true /\
  ~ physical ks (IRReloadCap 0 1) /\
  wf_purecap_frame (cells ks) (IRSpillInt 5 0) = true /\
  ~ physical ks (IRSpillInt 5 0).
Proof.
  cbn zeta. repeat split.
  - intro H. apply reserved in H as [_ [n H]]. cbn [width] in H. lia.
  - intros [[|[|[|[|i]]]] [H E]]; try discriminate. now destruct i.
Qed.

End StagePlacement.
