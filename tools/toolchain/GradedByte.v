(* SPDX-License-Identifier: Apache-2.0 *)
(* Load after the [word laws](elaborate_types.py) of each emitted byte carrier. *)
From Stdlib Require Import ZArith Lia.

Module GradedByte.
Module W := HoldFastWordReplay.
Module U := HoldFastUnsigned.
Local Abbreviation read := (holdfast_int_to_nat 0).
Local Abbreviation add := (holdfast_int_wrap_add 0).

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

End GradedByte.
