(* SPDX-License-Identifier: Apache-2.0 *)

(* Compare both [byte loops](../tests/fixtures/graded-fold-byte.hf) to the
   [authored fold](../tests/fixtures/graded-fold-source.hf) and the individual
   operand reads of its [strict evaluation](../rocq/graded_cbv_fold.v). *)
From Stdlib Require Import List ZArith Lia.
Require Import ByteEmission ByteWords graded_cbv graded_cbv_fold.
Require GradedFoldBinding.
Import HoldFast_GradedFoldByte GradedCbv GradedCbvFold.

Module GradedFoldByte.
Module F := GradedFoldBinding.GradedFoldBinding.
Module W := HoldFastWordReplay.
Module U := HoldFastUnsigned.
Local Abbreviation byte := (holdfast_int 0).
Local Abbreviation counter := (holdfast_int 1).
Local Abbreviation read := (holdfast_int_to_nat 0).
Local Abbreviation add := (holdfast_int_wrap_add 0).
Local Abbreviation next := (holdfast_int_wrap_add 1).
Local Abbreviation zero := (holdfast_mk_int 1 (holdfast_nat_to_bits 16 0)).
Local Abbreviation one := (holdfast_mk_int 1 (holdfast_nat_to_bits 16 1)).

Lemma decode bs acc :
  Z.of_nat (holdfast_bits_to_nat_acc bs acc) = U.big bs (Z.of_nat acc).
Proof.
  revert acc. induction bs as [|x bs IH]; intro acc; [reflexivity |].
  cbn [holdfast_bits_to_nat_acc U.big].
  rewrite IH, Nat2Z.inj_add, Nat2Z.inj_mul. destruct x; reflexivity.
Qed.

Lemma byte_value b : Z.of_nat (read b) = W.unsigned 0 b.
Proof. apply (decode (holdfast_int_bits 0 b) 0). Qed.

Lemma byte_bound b : read b < 256.
Proof.
  pose proof (byte_value b). pose proof (W.range 0 b) as R.
  change (0 <= W.unsigned 0 b < 256)%Z in R. lia.
Qed.

Lemma byte_sum a b : read (add a b) = (read a + read b) mod 256.
Proof.
  pose proof (byte_bound (add a b)) as R.
  pose proof (W.sum_cases 0 a b) as H. cbv zeta in H.
  change (2 * W.half 0)%Z with 256%Z in H.
  unfold holdfast_int_wrap_add in *. rewrite <- !byte_value in H.
  destruct H as [H|H].
  - rewrite Nat.mod_small; lia.
  - apply Nat.mod_unique with (q := 1); lia.
Qed.

Definition count (x : counter) := Z.to_nat (W.unsigned 1 x).

Lemma tick x : count x < 511 -> count (next x one) = S (count x).
Proof.
  unfold count, holdfast_int_wrap_add. intro B.
  pose proof (W.range 1 x).
  assert (O : W.unsigned 1 one = 1%Z) by reflexivity.
  rewrite W.sum; [lia |]. change (W.capacity (holdfast_tag_bits 1)) with 65536%Z. lia.
Qed.

Definition index i := holdfast_int_from 4 0 (holdfast_nat_to_usize i).

Lemma digits w n :
  holdfast_bits_len (holdfast_nat_to_bits_lsb w n) = w /\
  ((Z.of_nat n < W.capacity w)%Z -> U.little (holdfast_nat_to_bits_lsb w n) = Z.of_nat n).
Proof.
  revert n. induction w as [|k IH]; intro n; cbn [holdfast_nat_to_bits_lsb holdfast_bits_len W.capacity U.little].
  - split; [reflexivity | lia].
  - destruct (IH (Nat.div2 n)) as [width value].
    split; [now rewrite width |]. intro bound.
    pose proof (Nat.div2_odd n) as parity.
    rewrite value by lia. destruct (Nat.odd n); cbn [U.digit Nat.b2n] in *; lia.
Qed.

Lemma previous_value i : i < 256 -> read (index i) = i.
Proof.
  intro bound. apply Nat2Z.inj. rewrite byte_value.
  unfold index, holdfast_int_from, holdfast_nat_to_usize, holdfast_mk_int,
    holdfast_nat_to_bits, W.unsigned. cbn [holdfast_int_bits].
  rewrite holdfast_bits_word_exact by
    (unfold holdfast_bits_resize; rewrite holdfast_bits_rev_length; apply W.take_length).
  unfold holdfast_bits_resize. rewrite holdfast_bits_word_exact by
    (rewrite holdfast_bits_rev_length; apply digits).
  rewrite holdfast_bits_rev_rev.
  change (U.big (holdfast_bits_rev (holdfast_nat_to_bits_lsb 8 i)) (U.little holdfast_bnil) = Z.of_nat i).
  unfold holdfast_bits_rev. rewrite <- U.rev_value, holdfast_bits_rev_acc_rev.
  apply (proj2 (digits 8 i)). change (Z.of_nat i < 256)%Z. lia.
Qed.

Definition update seed i acc := add (add acc acc) (add seed (index i)).
Definition state := (counter * (counter * (counter * (byte * unit))))%type.
Definition advance seed i (s : state) : state :=
  (next (fst s) one, (next (fst (snd s)) one, (next (next (fst (snd (snd s))) one) one,
   (update seed i (fst (snd (snd (snd s)))), tt)))).
Definition measured seed := holdfast_NatFold state (advance seed) (one, (zero, (zero, (seed, tt)))).
Definition plain seed := holdfast_NatFold (byte * unit)%type
  (fun i s => (update seed i (fst s), tt)) (seed, tt).
Definition observation (s : state) :=
  (fst (snd (snd (snd s))), (fst s, (fst (snd s), fst (snd (snd s))))).

Lemma emitted_measured depth seed :
  holdfast_d8_MeasureFold depth seed = observation (measured seed (read depth)).
Proof.
  replace (read depth) with (read depth - 0) by lia. reflexivity.
Qed.

Lemma emitted_plain depth seed :
  holdfast_d9_FoldByte depth seed = fst (plain seed (read depth)).
Proof.
  replace (read depth) with (read depth - 0) by lia. reflexivity.
Qed.

Local Opaque holdfast_int_to_nat holdfast_int_wrap_add index.

Theorem instrumentation_preserves_value depth seed :
  holdfast_d2_Observation_Value (holdfast_d8_MeasureFold depth seed) =
  holdfast_d9_FoldByte depth seed.
Proof.
  rewrite emitted_measured, emitted_plain.
  generalize (read depth). intro n. induction n as [|i IH]; [reflexivity |].
  change (update seed i (fst (snd (snd (snd (measured seed i))))) =
          update seed i (fst (plain seed i))).
  now rewrite <- IH.
Qed.

Lemma value_at seed n : n < 256 ->
  read (fst (plain seed n)) = F.authored n (read seed) mod 256.
Proof.
  induction n as [|i IH]; intro B.
  - change (read seed = read seed mod 256). now rewrite Nat.mod_small by apply byte_bound.
  - change (read (update seed i (fst (plain seed i))) =
            ((F.authored i (read seed) + F.authored i (read seed)) + (read seed + i)) mod 256).
    unfold update. rewrite !byte_sum, previous_value, IH by lia.
    now rewrite <- (Nat.Div0.add_mod (F.authored i (read seed)) _ 256), <- Nat.Div0.add_mod.
Qed.

Theorem projected_result depth seed :
  read (holdfast_d9_FoldByte depth seed) = F.authored (read depth) (read seed) mod 256.
Proof. rewrite emitted_plain. apply value_at, byte_bound. Qed.

Corollary exact_result depth seed :
  F.authored (read depth) (read seed) < 256 ->
  read (holdfast_d9_FoldByte depth seed) = F.authored (read depth) (read seed).
Proof. intro B. now rewrite projected_result, Nat.mod_small. Qed.

Definition totals (o : holdfast_d0_Observation) :=
  (count (holdfast_d3_Observation_Seeds o), count (holdfast_d4_Observation_Previous o),
   count (holdfast_d5_Observation_Accumulators o)).

Lemma counters_at seed n : n < 256 ->
  totals (observation (measured seed n)) = (S n, n, n * 2).
Proof.
  induction n as [|i IH]; intro B.
  - unfold totals, observation, measured, count. reflexivity.
  - specialize (IH ltac:(lia)).
    change (totals (observation (advance seed i (measured seed i))) = (S (S i), S i, S i * 2)).
    destruct (measured seed i) as [s [p [a [value []]]]].
    change ((count s, count p, count a) = (S i, i, i * 2)) in IH. injection IH as C P A.
    change ((count (next s one), count (next p one), count (next (next a one) one)) =
            (S (S i), S i, S i * 2)).
    rewrite !tick by (try rewrite tick; lia). rewrite C, P, A. reflexivity.
Qed.

Definition reads n seed := snd (evaluate_fold trial_binders (fun _ => seed) F.base F.step n).
Definition uses n seed name := count_occ Nat.eq_dec (reads n seed) name.

Lemma observed_counts n seed : (uses n seed 4, uses n seed 1, uses n seed 2) = (S n, n, n * 2).
Proof.
  destruct (F.observed_demand n seed) as [capture steps].
  specialize (steps seed). unfold uses, reads. rewrite capture.
  unfold evaluate_fold. cbn [F.base evaluate_index].
  destruct (evaluate_steps trial_binders (fun _ => seed) F.step n seed) as [x rows].
  cbn [snd] in steps. destruct steps as [len cells].
  change ((S n, count_occ Nat.eq_dec (concat (rev rows)) 1, count_occ Nat.eq_dec (concat (rev rows)) 2) =
          (S n, n, n * 2)).
  rewrite (constant_iteration_count 1 1), (constant_iteration_count 2 2), len, Nat.mul_1_r;
    [reflexivity | |]; eapply Forall_impl; [|exact cells | |exact cells]; intros row [P A]; assumption.
Qed.

Theorem represented_demand depth seed :
  totals (holdfast_d8_MeasureFold depth seed) =
    (uses (read depth) (read seed) 4, uses (read depth) (read seed) 1, uses (read depth) (read seed) 2).
Proof. rewrite emitted_measured, counters_at, observed_counts by apply byte_bound. reflexivity. Qed.
End GradedFoldByte.
