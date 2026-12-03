(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.

(* Constant-time authentication-tag comparison and secret buffer zeroization. *)
(* Contract owners: [Secret-processing client](../../docs/language/systems-profile.md#secret-processing-client) *)
Module SecretTagVerify.

Definition ByteVal := nat.
Definition TagBuf := list ByteVal.

Inductive TraceEvent : Type :=
| EvLoopBranch (taken : bool)
| EvReadExpected (idx : nat)
| EvReadSubmitted (idx : nat)
| EvWriteScratch (idx : nat)
| EvEarlyExitBranch (mismatch : bool).

Definition Trace := list TraceEvent.

(* Constant-time bitwise-OR / XOR accumulator over equal-length tag buffers. *)
Fixpoint ct_accum (acc : nat) (expected submitted : TagBuf) : nat :=
  match expected, submitted with
  | e :: es, s :: ss => ct_accum (Nat.lor acc (Nat.lxor e s)) es ss
  | _, _ => acc
  end.

Definition ct_verify_tag (expected submitted : TagBuf) : bool :=
  Nat.eqb (length expected) (length submitted) &&
  Nat.eqb (ct_accum 0 expected submitted) 0.

Fixpoint ct_trace_from (idx : nat) (expected submitted : TagBuf) : Trace :=
  match expected, submitted with
  | _ :: es, _ :: ss =>
      EvLoopBranch true ::
      EvReadExpected idx ::
      EvReadSubmitted idx ::
      ct_trace_from (S idx) es ss
  | _, _ => [EvLoopBranch false]
  end.

Definition ct_trace (expected submitted : TagBuf) : Trace :=
  ct_trace_from 0 expected submitted.

(* Early-exit neighbor comparator returning the same Boolean verdict. *)
Fixpoint early_exit_loop (expected submitted : TagBuf) : bool :=
  match expected, submitted with
  | [], [] => true
  | e :: es, s :: ss =>
      if Nat.eqb e s then early_exit_loop es ss else false
  | _, _ => false
  end.

Definition early_exit_verify (expected submitted : TagBuf) : bool :=
  Nat.eqb (length expected) (length submitted) && early_exit_loop expected submitted.

Fixpoint early_exit_trace_from (idx : nat) (expected submitted : TagBuf) : Trace :=
  match expected, submitted with
  | e :: es, s :: ss =>
      EvLoopBranch true ::
      EvReadExpected idx ::
      EvReadSubmitted idx ::
      (if Nat.eqb e s
       then EvEarlyExitBranch false :: early_exit_trace_from (S idx) es ss
       else [EvEarlyExitBranch true])
  | _, _ => [EvLoopBranch false]
  end.

Definition early_exit_trace (expected submitted : TagBuf) : Trace :=
  early_exit_trace_from 0 expected submitted.

(* Buffer zeroization step and its execution trace. *)
Fixpoint zeroize_buf (buf : TagBuf) : TagBuf :=
  match buf with
  | [] => []
  | _ :: rest => 0 :: zeroize_buf rest
  end.

Fixpoint zeroize_trace_from (idx : nat) (buf : TagBuf) : Trace :=
  match buf with
  | [] => [EvLoopBranch false]
  | _ :: rest =>
      EvLoopBranch true :: EvWriteScratch idx :: zeroize_trace_from (S idx) rest
  end.

Definition zeroize_trace (buf : TagBuf) : Trace :=
  zeroize_trace_from 0 buf.

Lemma ct_accum_eq_0_iff :
  forall expected submitted : TagBuf,
    length expected = length submitted ->
    forall acc : nat,
      ct_accum acc expected submitted = 0 <-> acc = 0 /\ expected = submitted.
Proof.
  induction expected as [| e es IH]; intros [| s ss] Hlen acc; cbn in *.
  - split; intro H.
    + split; [exact H | reflexivity].
    + destruct H as [Hacc _]. exact Hacc.
  - discriminate Hlen.
  - discriminate Hlen.
  - inversion Hlen as [Htail].
    rewrite (IH ss Htail (Nat.lor acc (Nat.lxor e s))).
    rewrite Nat.lor_eq_0_iff.
    rewrite Nat.lxor_eq_0_iff.
    split; intro H.
    + destruct H as [[Hacc Hes] Htail_eq].
      subst. split; reflexivity.
    + destruct H as [Hacc Heq].
      inversion Heq; subst.
      split; [split; reflexivity | reflexivity].
Qed.

Theorem ct_verify_functional_exact :
  forall expected submitted : TagBuf,
    length expected = length submitted ->
    ct_verify_tag expected submitted = true <-> expected = submitted.
Proof.
  intros expected submitted Hlen.
  unfold ct_verify_tag.
  rewrite Hlen, Nat.eqb_refl. cbn.
  rewrite Nat.eqb_eq.
  rewrite (ct_accum_eq_0_iff expected submitted Hlen 0).
  split; intro H.
  - destruct H as [_ Heq]. exact Heq.
  - split; [reflexivity | exact H].
Qed.

Lemma ct_trace_from_secret_independent :
  forall idx : nat,
  forall s1 s2 submitted : TagBuf,
    length s1 = length s2 ->
    ct_trace_from idx s1 submitted = ct_trace_from idx s2 submitted.
Proof.
  intros idx s1.
  revert idx.
  induction s1 as [| a1 t1 IH]; intros idx [| a2 t2] submitted Hlen; cbn in *.
  - reflexivity.
  - discriminate Hlen.
  - discriminate Hlen.
  - inversion Hlen as [Htail].
    destruct submitted as [| b sb]; cbn.
    + reflexivity.
    + f_equal. f_equal. f_equal. apply IH. exact Htail.
Qed.

Theorem ct_verify_trace_secret_independent :
  forall s1 s2 submitted : TagBuf,
    length s1 = length s2 ->
    ct_trace s1 submitted = ct_trace s2 submitted.
Proof.
  intros s1 s2 submitted Hlen.
  unfold ct_trace.
  apply ct_trace_from_secret_independent.
  exact Hlen.
Qed.

Lemma ct_trace_from_length_only :
  forall idx : nat,
  forall e1 e2 s1 s2 : TagBuf,
    length e1 = length s1 ->
    length e2 = length s2 ->
    length e1 = length e2 ->
    ct_trace_from idx e1 s1 = ct_trace_from idx e2 s2.
Proof.
  intros idx e1.
  revert idx.
  induction e1 as [| x1 xs1 IH]; intros idx [| x2 xs2] [| y1 ys1] [| y2 ys2] H1 H2 H12; cbn in *;
  try discriminate H1; try discriminate H2; try discriminate H12.
  - reflexivity.
  - inversion H1 as [H1t].
    inversion H2 as [H2t].
    inversion H12 as [H12t].
    f_equal. f_equal. f_equal.
    apply IH; assumption.
Qed.

Theorem ct_verify_mismatch_positions_trace_equal :
  forall expected1 expected2 submitted1 submitted2 : TagBuf,
    length expected1 = length submitted1 ->
    length expected2 = length submitted2 ->
    length expected1 = length expected2 ->
    ct_verify_tag expected1 submitted1 = false ->
    ct_verify_tag expected2 submitted2 = false ->
    ct_trace expected1 submitted1 = ct_trace expected2 submitted2.
Proof.
  intros e1 e2 s1 s2 H1 H2 H12 _ _.
  unfold ct_trace.
  apply ct_trace_from_length_only; assumption.
Qed.

Lemma early_exit_loop_eq_iff :
  forall expected submitted : TagBuf,
    length expected = length submitted ->
    early_exit_loop expected submitted = true <-> expected = submitted.
Proof.
  induction expected as [| e es IH]; intros [| s ss] Hlen; cbn in *.
  - split; intro; reflexivity.
  - discriminate Hlen.
  - discriminate Hlen.
  - inversion Hlen as [Htail].
    destruct (Nat.eqb e s) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst s.
      rewrite (IH ss Htail).
      split; intro H; [subst; reflexivity | inversion H; reflexivity].
    + split; intro H; [discriminate H | inversion H; subst; rewrite Nat.eqb_refl in Heq; discriminate Heq].
Qed.

Theorem early_exit_functional_agrees :
  forall expected submitted : TagBuf,
    early_exit_verify expected submitted = ct_verify_tag expected submitted.
Proof.
  intros expected submitted.
  unfold early_exit_verify, ct_verify_tag.
  destruct (Nat.eqb (length expected) (length submitted)) eqn:Hlen; cbn.
  - apply Nat.eqb_eq in Hlen.
    destruct (early_exit_loop expected submitted) eqn:He.
    + apply (early_exit_loop_eq_iff expected submitted Hlen) in He.
      subst submitted.
      symmetry.
      rewrite Nat.eqb_eq.
      apply (proj2 (ct_accum_eq_0_iff expected expected Hlen 0)).
      split; reflexivity.
    + symmetry.
      destruct (Nat.eqb (ct_accum 0 expected submitted) 0) eqn:Hc.
      * rewrite Nat.eqb_eq in Hc.
        apply (proj1 (ct_accum_eq_0_iff expected submitted Hlen 0)) in Hc.
        destruct Hc as [_ Hsub].
        assert (Htrue : early_exit_loop expected submitted = true).
        { apply (proj2 (early_exit_loop_eq_iff expected submitted Hlen)). exact Hsub. }
        rewrite Htrue in He. discriminate He.
      * reflexivity.
  - reflexivity.
Qed.

Theorem early_exit_violates_trace_equivalence :
  exists s1 s2 submitted : TagBuf,
    length s1 = 16 /\
    length s2 = 16 /\
    length submitted = 16 /\
    early_exit_verify s1 submitted = false /\
    early_exit_verify s2 submitted = false /\
    early_exit_trace s1 submitted <> early_exit_trace s2 submitted.
Proof.
  exists [1; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0].
  exists [0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 1].
  exists [0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0].
  repeat split; try reflexivity.
  intro Hcon.
  cbv in Hcon.
  discriminate Hcon.
Qed.

Theorem zeroize_clears_all_secret_bytes :
  forall buf : TagBuf,
    length (zeroize_buf buf) = length buf /\
    Forall (fun b => b = 0) (zeroize_buf buf).
Proof.
  induction buf as [| b rest [IHlen IHforall]]; cbn.
  - split; [reflexivity | constructor].
  - split; [f_equal; exact IHlen | constructor; [reflexivity | exact IHforall]].
Qed.

Lemma zeroize_trace_from_secret_independent :
  forall idx : nat,
  forall b1 b2 : TagBuf,
    length b1 = length b2 ->
    zeroize_trace_from idx b1 = zeroize_trace_from idx b2.
Proof.
  intros idx b1.
  revert idx.
  induction b1 as [| a1 t1 IH]; intros idx [| a2 t2] Hlen; cbn in *.
  - reflexivity.
  - discriminate Hlen.
  - discriminate Hlen.
  - inversion Hlen as [Htail].
    f_equal. f_equal. apply IH. exact Htail.
Qed.

Theorem zeroize_trace_secret_independent :
  forall b1 b2 : TagBuf,
    length b1 = length b2 ->
    zeroize_trace b1 = zeroize_trace b2.
Proof.
  intros b1 b2 Hlen.
  unfold zeroize_trace.
  apply zeroize_trace_from_secret_independent.
  exact Hlen.
Qed.

End SecretTagVerify.
