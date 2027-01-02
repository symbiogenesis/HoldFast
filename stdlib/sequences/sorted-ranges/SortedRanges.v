(* SPDX-License-Identifier: Apache-2.0 *)
(* [Replay](../../../tools/tests/test_holdfast_cuts.py) binds these names to the
   locked package. The partition proof uses only the exported contracts. *)
From Stdlib Require Import ZArith Lia.

Module DuplicateRuns.
Module W := HoldFastWordReplay.
Local Open Scope Z_scope.
Local Opaque LowerBound UpperBound EqualRange CountEqual.
Local Abbreviation index := (W.unsigned 4).
Local Abbreviation octet := (W.unsigned 0).

Lemma width (lo hi : holdfast_int 4) :
  index lo <= index hi ->
  index (if holdfast_int_lt 4 lo hi then holdfast_int_sub 4 hi lo else holdfast_usize_zero)
  = index hi - index lo.
Proof.
  intro bound. destruct (holdfast_int_lt 4 lo hi) eqn:E.
  - unfold W.unsigned. rewrite holdfast_int_sub_bits.
    exact (proj2 (HoldFastMidpoint.subtract _ _ ltac:(now rewrite !holdfast_int_width) bound)).
  - apply holdfast_int_le_of_lt_false, (proj1 (W.le 4 _ _ eq_refl)) in E.
    change (0 = index hi - index lo). lia.
Qed.

Section Table.
Variable keys : holdfast_Span (holdfast_int 0).
Let len := holdfast_Span_Length _ keys.
Let read := holdfast_Span_Read _ keys.
Hypothesis readable : holdfast_Span_CanRead _ keys = true.
Hypothesis ordered : HoldFastSearch.sorted 0 (HoldFastSearch.bytes keys).

Lemma lower key :
  let cut := LowerBound keys key in
  index cut <= index len /\
  forall i, index i < index len -> (index i < index cut <-> octet (read i) < octet key).
Proof.
  intro cut. split.
  - apply (proj1 (W.le 4 _ _ eq_refl)). exact (LowerBound_ensures_0 keys key readable ordered).
  - intros i valid. split.
    + intro prior. apply (proj1 (W.lt 0 _ _ eq_refl)).
      apply (LowerBound_ensures_1 keys key readable ordered), holdfast_and_intro.
      * apply (proj2 (W.le 4 _ _ eq_refl)). exact (proj1 (W.range 4 i)).
      * apply (proj2 (W.lt 4 _ _ eq_refl)). exact prior.
    + intro less. destruct (Z_lt_ge_dec (index i) (index cut)) as [H|H]; [exact H|].
      assert (later : octet key <= octet (read i)).
      { apply (proj1 (W.le 0 _ _ eq_refl)).
        apply (LowerBound_ensures_2 keys key readable ordered), holdfast_and_intro.
        - apply (proj2 (W.le 4 _ _ eq_refl)). exact (Z.ge_le _ _ H).
        - apply (proj2 (W.lt 4 _ _ eq_refl)). exact valid. }
      lia.
Qed.

Definition top := holdfast_mk_int 0 (holdfast_nat_to_bits 8 255).
Definition one := holdfast_mk_int 0 (holdfast_nat_to_bits 8 1).

Theorem upper key :
  let cut := UpperBound keys key in
  index cut <= index len /\
  forall i, index i < index len -> (index i < index cut <-> octet (read i) <= octet key).
Proof.
  assert (equation : UpperBound keys key =
    if holdfast_int_lt 0 key top then LowerBound keys (holdfast_int_add 0 key one) else len)
    by exact (UpperBound_ensures_0 keys key readable ordered).
  cbv zeta. rewrite equation.
  destruct (holdfast_int_lt 0 key top) eqn:E.
  - apply (proj1 (W.lt 0 _ _ eq_refl)) in E. change (octet key < 255) in E.
    destruct (lower (holdfast_int_add 0 key one)) as [bound partition].
    split; [exact bound|]. intros i valid. rewrite (partition i valid).
    assert (unit : octet one = 1) by reflexivity.
    rewrite W.sum by (change (octet key + octet one < 256); lia). lia.
  - apply holdfast_int_le_of_lt_false, (proj1 (W.le 0 _ _ eq_refl)) in E.
    change (255 <= octet key) in E.
    split; [lia|]. intros i valid. pose proof (W.range 0 (read i)) as B.
    change (0 <= octet (read i) < 256) in B. lia.
Qed.

Theorem exact_run key :
  let run := EqualRange keys key in
  let lo := index (IndexRange_First run) in
  let hi := index (IndexRange_End run) in
  lo <= hi <= index len /\
  index (CountEqual keys key) = hi - lo /\
  forall i, index i < index len ->
    (index i < lo <-> octet (read i) < octet key) /\
    (lo <= index i < hi <-> octet (read i) = octet key) /\
    (hi <= index i <-> octet key < octet (read i)).
Proof.
  cbv zeta. rewrite (CountEqual_ensures_0 keys key readable ordered),
    (EqualRange_ensures_0 keys key readable ordered), (EqualRange_ensures_1 keys key readable ordered).
  destruct (lower key) as [L left]. destruct (upper key) as [U right].
  assert (order : index (LowerBound keys key) <= index (UpperBound keys key)).
  { destruct (Z_lt_ge_dec (index (UpperBound keys key)) (index len)) as [inside|endcut].
    - specialize (left _ inside). specialize (right _ inside). lia.
    - lia. }
  split; [lia|]. split; [exact (width _ _ order)|].
  intros i valid. specialize (left i valid). specialize (right i valid). lia.
Qed.
End Table.

(* Check the bound on active iterations against the represented loop. *)
Local Transparent LowerBound.
Module S := HoldFastSearch.
Section Cost.
Variable keys : holdfast_Span (holdfast_int 0).
Variable key : holdfast_int 0.
Let len := holdfast_Span_Length _ keys.
Let run := S.run 0 (S.bytes keys) key.
Let step := S.step 0 (S.bytes keys) key.
Definition distance (s : S.state) := Z.max 0 (index (fst (snd s)) - index (fst s)).
Definition active n := holdfast_int_lt 4 (fst (run n)) (fst (snd (run n))).

Lemma halves n s : 2 * distance (step n s) <= distance s.
Proof.
  destruct s as [lo [hi []]]. unfold step, S.step, distance. cbn [fst snd].
  destruct (holdfast_int_lt 4 lo hi) eqn:E.
  - destruct (HoldFastMidpoint.midpoint lo hi E) as [_ [mid [inside _]]].
    set (m := HoldFastMidpoint.middle lo hi) in *.
    pose proof (W.range 4 hi).
    assert (unit : index (holdfast_nat_to_usize 1) = 1) by reflexivity.
    pose proof (Z.div_mod (index hi - index lo) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (index hi - index lo) 2 ltac:(lia)).
    destruct (holdfast_int_lt 0 (holdfast_WordSpan_Read _ (S.bytes keys) m) key);
      cbn [fst snd]; [rewrite W.sum by lia |]; lia.
  - apply holdfast_int_le_of_lt_false, (proj1 (W.le 4 _ _ eq_refl)) in E. cbn [fst snd]. lia.
Qed.

Lemma done_by n : index len < 2 ^ Z.of_nat n -> active n = false.
Proof.
  assert (bound : 2 ^ Z.of_nat n * distance (run n) <= index len).
  { induction n as [|n IH].
    - change (1 * Z.max 0 (index len - 0) <= index len).
      pose proof (W.range 4 len). lia.
    - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      change (2 * 2 ^ Z.of_nat n * distance (step n (run n)) <= index len).
      pose proof (halves n (run n)). pose proof (Z.pow_pos_nonneg 2 (Z.of_nat n) ltac:(lia) ltac:(lia)). nia. }
  intro limit. unfold active. destruct (holdfast_int_lt 4 _ _) eqn:E; [|reflexivity].
  apply (proj1 (W.lt 4 _ _ eq_refl)) in E.
  pose proof (W.range 4 len). unfold distance in bound. nia.
Qed.

Lemma idle n m : active n = false -> run (n + m)%nat = run n.
Proof.
  intro stopped. induction m as [|m IH]; [now rewrite Nat.add_0_r|].
  rewrite Nat.add_succ_r. change (step (n + m)%nat (run (n + m)%nat) = run n).
  rewrite IH. unfold step, S.step. unfold active in stopped. now rewrite stopped.
Qed.

Theorem logarithmic n :
  index len < 2 ^ Z.of_nat n -> active n = false /\ LowerBound keys key = fst (run n).
Proof.
  intro limit. pose proof (done_by n limit) as stopped. split; [exact stopped|].
  set (fuel := holdfast_int_to_nat 4 (holdfast_int_sub 4 len holdfast_usize_zero)).
  change (fst (run fuel) = fst (run n)).
  assert (enough : index len < 2 ^ Z.of_nat fuel).
  { rewrite <- (S.count len) at 1. fold fuel.
    induction fuel as [|k IH]; [reflexivity|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
  rewrite <- (idle fuel n (done_by fuel enough)), Nat.add_comm, (idle n fuel stopped). reflexivity.
Qed.
End Cost.
End DuplicateRuns.
Print Assumptions DuplicateRuns.upper.
Print Assumptions DuplicateRuns.exact_run.
Print Assumptions DuplicateRuns.logarithmic.
