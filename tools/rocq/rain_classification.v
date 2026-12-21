(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
Require Import Rain.
Import HoldFast_Rain.

(* Numeric order of the generated unsigned words. At each bit the
   accumulated prefixes decide the order unless they are still equal. *)
Local Lemma strict_bits xs : forall ys p q,
  holdfast_bits_len xs = holdfast_bits_len ys ->
  (p < q \/ (p = q /\ holdfast_bits_ult xs ys = true)) ->
  holdfast_bits_to_nat_acc xs p < holdfast_bits_to_nat_acc ys q.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] p q len H;
    cbn [holdfast_bits_len] in len; try discriminate.
  - destruct H as [lt | [_ impossible]]; [exact lt | discriminate].
  - injection len as len. destruct x, y;
      cbn [holdfast_bits_to_nat_acc holdfast_bits_ult holdfast_eq_bool] in *;
      apply IH; try exact len.
    all: destruct H as [lt | [same order]];
      first [discriminate | left; lia | right; split; [lia | exact order]].
Qed.

Local Abbreviation reading := (holdfast_int_to_nat 1).
Local Definition literal n := holdfast_mk_int 1 (holdfast_nat_to_bits 16 n).

Local Lemma reading_lt x y :
  holdfast_int_lt 1 x y = true -> reading x < reading y.
Proof.
  intro H. change (holdfast_bits_to_nat_acc (holdfast_int_bits 1 x) 0 <
                   holdfast_bits_to_nat_acc (holdfast_int_bits 1 y) 0).
  apply strict_bits; [now rewrite !holdfast_int_width | right; split; [reflexivity | exact H]].
Qed.

Local Lemma reading_le x y :
  holdfast_int_le 1 x y = true <-> reading x <= reading y.
Proof.
  split; intro H.
  - change (holdfast_bits_to_nat_acc (holdfast_int_bits 1 x) 0 <=
            holdfast_bits_to_nat_acc (holdfast_int_bits 1 y) 0).
    apply holdfast_bits_value_order; [now rewrite !holdfast_int_width | right; split; [reflexivity | exact H]].
  - destruct (holdfast_int_le 1 x y) eqn:E; [reflexivity |].
    apply holdfast_int_lt_of_le_false, reading_lt in E. lia.
Qed.

Local Lemma dry x :
  holdfast_int_eq 1 x (literal 0) = (reading x =? 0).
Proof.
  apply eq_true_iff_eq. rewrite Nat.eqb_eq. split.
  - intro E. apply holdfast_int_eq_true in E. now subst x.
  - intro E. apply holdfast_int_eq_of_eq, holdfast_int_le_antisym;
      apply reading_le; rewrite E; reflexivity.
Qed.

Local Lemma below_ten_mm x :
  holdfast_int_lt 1 x (literal 100) = (reading x <? 100).
Proof.
  apply eq_true_iff_eq. rewrite Nat.ltb_lt. split.
  - exact (reading_lt x (literal 100)).
  - intro H. destruct (holdfast_int_lt 1 x (literal 100)) eqn:E; [reflexivity |].
    apply holdfast_int_le_of_lt_false, reading_le in E. change (100 <= reading x) in E. lia.
Qed.

Theorem valid_rain_iff (x : holdfast_int 1) :
  holdfast_d3_ValidRain x = true <-> reading x <= 999.
Proof. exact (reading_le x (literal 999)). Qed.

Local Definition code n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).

Local Lemma band_value x :
  holdfast_int_to_nat 0 (holdfast_d5_RainBand x) =
    (if reading x =? 0 then 0 else if reading x <? 100 then 1 else 2).
Proof.
  change (holdfast_d5_RainBand x) with
    (if holdfast_int_eq 1 x (literal 0) then code 0
     else if holdfast_int_lt 1 x (literal 100) then code 1 else code 2).
  rewrite dry, below_ten_mm.
  destruct (reading x =? 0), (reading x <? 100); reflexivity.
Qed.

(* This is the returned byte of the [shared function](../tests/fixtures/rain.hf),
   decoded with the same unsigned interpretation as its input. *)
Theorem rain_band_classification (x : holdfast_int 1) :
  holdfast_d3_ValidRain x = true ->
  let n := reading x in
  let band := holdfast_int_to_nat 0 (holdfast_d5_RainBand x) in
  (band = 0 <-> n = 0) /\
  (band = 1 <-> 1 <= n <= 99) /\
  (band = 2 <-> 100 <= n <= 999).
Proof.
  intro H. apply valid_rain_iff in H.
  cbv zeta. rewrite band_value.
  destruct (Nat.eqb_spec (reading x) 0), (Nat.ltb_spec0 (reading x) 100); lia.
Qed.
