(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat.
Require Import graded_core_closure HoldFastDemandSubject.

Module DemandVectors.
Import GradedCoreClosure.

Fixpoint encode (u : list nat) : hfChain nat :=
  match u with
  | nil => hfEmpty nat tt
  | x :: xs => hfLink nat x (encode xs)
  end.

Lemma injective u v : encode u = encode v -> u = v.
Proof.
  revert v. induction u; destruct v; cbn [encode]; unfold hfEmpty, hfLink;
    intro E; inversion E; f_equal; auto.
Qed.

Lemma size u : hfSize (encode u) = length u.
Proof.
  induction u as [|x xs IH]. reflexivity.
  change (S (hfSize (encode xs)) = S (length xs)). now rewrite IH.
Qed.

Lemma zeros n : hfZeros n = encode (zero_vec n).
Proof.
  induction n as [|n IH]. reflexivity.
  change (hfLink nat 0 (hfZeros n) = hfLink nat 0 (encode (zero_vec n))). now rewrite IH.
Qed.

Lemma basis n i : hfBasis n i = encode (unit_vec n i).
Proof.
  revert i. induction n as [|n IH]; intros [|i]; try reflexivity.
  - change (hfLink nat 1 (hfZeros n) = hfLink nat 1 (encode (zero_vec n))). now rewrite zeros.
  - change (hfLink nat 0 (hfBasis n i) = hfLink nat 0 (encode (unit_vec n i))). now rewrite IH.
Qed.

Lemma scale k u : hfScale k (encode u) = encode (scale_vec k u).
Proof.
  induction u as [|x xs IH]. reflexivity.
  change (hfLink nat (k * x) (hfScale k (encode xs)) = hfLink nat (k * x) (encode (scale_vec k xs))).
  now rewrite IH.
Qed.

Lemma addition u v : hfSum (encode u) (encode v) = encode (add_vec u v).
Proof.
  revert v. induction u as [|x xs IH]; intros [|y ys]; try reflexivity.
  change (hfLink nat (x + y) (hfSum (encode xs) (encode ys)) = hfLink nat (x + y) (encode (add_vec xs ys))).
  now rewrite IH.
Qed.

Lemma point u i : hfCoordinate (encode u) i = nth i u 0.
Proof.
  revert i. induction u as [|x xs IH]; intros [|i]; try reflexivity.
  exact (IH i).
Qed.

(* Project each result onto its [original statement](../../rocq/graded_core_closure.v#zero_vec_length). *)

Definition from_zero_vec_length : ltac:(let t := type of zero_vec_length in exact t).
Proof.
  intros n. pose proof (hfZerosSize n) as law.
  rewrite zeros, size in law. exact law.
Qed.

Definition from_unit_vec_length : ltac:(let t := type of unit_vec_length in exact t).
Proof.
  intros n i. pose proof (hfBasisSize n i) as law.
  rewrite basis, size in law. exact law.
Qed.

Definition from_scale_vec_length : ltac:(let t := type of scale_vec_length in exact t).
Proof.
  intros k u. pose proof (hfScaleSize k (encode u)) as law.
  rewrite scale, !size in law. exact law.
Qed.

Definition from_add_vec_length : ltac:(let t := type of add_vec_length in exact t).
Proof.
  intros u v H. pose proof (hfSumSize (encode u) (encode v)) as law.
  rewrite addition, !size in law. exact (law H).
Qed.

Definition from_add_vec_0_l : ltac:(let t := type of add_vec_0_l in exact t).
Proof.
  intros u. apply injective. pose proof (hfZeroLeft (encode u)) as law.
  rewrite size, zeros, addition in law. exact law.
Qed.

Definition from_add_vec_0_r : ltac:(let t := type of add_vec_0_r in exact t).
Proof.
  intros u. apply injective. pose proof (hfZeroRight (encode u)) as law.
  rewrite size, zeros, addition in law. exact law.
Qed.

Definition from_scale_vec_0 : ltac:(let t := type of scale_vec_0 in exact t).
Proof.
  intros u. apply injective. pose proof (hfScaleZero (encode u)) as law.
  rewrite scale, size, zeros in law. exact law.
Qed.

Definition from_scale_vec_1 : ltac:(let t := type of scale_vec_1 in exact t).
Proof.
  intros u. apply injective. pose proof (hfScaleOne (encode u)) as law.
  rewrite scale in law. exact law.
Qed.

Definition from_scale_vec_add : ltac:(let t := type of scale_vec_add in exact t).
Proof.
  intros k u v. apply injective. pose proof (hfScaleSum k (encode u) (encode v)) as law.
  rewrite addition, !scale, addition in law. exact law.
Qed.

Definition from_scale_vec_mul : ltac:(let t := type of scale_vec_mul in exact t).
Proof.
  intros a b u. apply injective. pose proof (hfScaleProduct a b (encode u)) as law.
  rewrite !scale in law. exact law.
Qed.

Definition from_nth_add_vec : ltac:(let t := type of nth_add_vec in exact t).
Proof.
  intros u v i H. pose proof (hfSumAt (encode u) (encode v) i) as law.
  rewrite addition, !point, !size in law. exact (law H).
Qed.

Definition from_nth_unit_vec_eq : ltac:(let t := type of nth_unit_vec_eq in exact t).
Proof.
  intros n i H. pose proof (hfBasisAt n i) as law.
  rewrite basis, point in law. apply law, Nat.ltb_lt, H.
Qed.

Fixpoint expr (i : idx) : hfIndex :=
  match i with
  | IVar x => hfSlot x
  | INat n => hfLiteral n
  | IAdd x y => hfPlus (expr x) (expr y)
  | IMul x y => hfTimes (expr x) (expr y)
  end.

Lemma count n i : hfCount n (expr i) = encode (idx_demand n i).
Proof.
  induction i as [x | x | x IHx y IHy | x IHx y IHy].
  - exact (basis n x).
  - exact (zeros n).
  - change (hfSum (hfCount n (expr x)) (hfCount n (expr y)) =
            encode (add_vec (idx_demand n x) (idx_demand n y))).
    now rewrite IHx, IHy, addition.
  - change (hfSum (hfCount n (expr x)) (hfCount n (expr y)) =
            encode (add_vec (idx_demand n x) (idx_demand n y))).
    now rewrite IHx, IHy, addition.
Qed.

Definition from_idx_demand_length : ltac:(let t := type of idx_demand_length in exact t).
Proof.
  intros n i. pose proof (hfCountSize n (expr i)) as law.
  rewrite count, size in law. exact law.
Qed.

Lemma expr_injective x y : expr x = expr y -> x = y.
Proof.
  revert y. induction x; destruct y; cbn [expr]; unfold hfSlot, hfLiteral, hfPlus, hfTimes;
    intro E; inversion E; f_equal; auto.
Qed.

Lemma substitute k j i :
  hfSubstitute k (expr j) (expr i) = expr (subst_idx k j i).
Proof.
  induction i as [x | x | x IHx y IHy | x IHx y IHy].
  - change ((if Nat.eqb x k then expr j else hfSlot x) = expr (if Nat.eqb x k then j else IVar x)).
    now destruct (Nat.eqb x k).
  - reflexivity.
  - change (hfPlus (hfSubstitute k (expr j) (expr x)) (hfSubstitute k (expr j) (expr y)) =
            hfPlus (expr (subst_idx k j x)) (expr (subst_idx k j y))).
    now rewrite IHx, IHy.
  - change (hfTimes (hfSubstitute k (expr j) (expr x)) (hfSubstitute k (expr j) (expr y)) =
            hfTimes (expr (subst_idx k j x)) (expr (subst_idx k j y))).
    now rewrite IHx, IHy.
Qed.

Definition from_zero_idx_use_irrel : ltac:(let t := type of zero_idx_use_irrel in exact t).
Proof.
  intros n k i j Hk H. apply expr_injective.
  pose proof (hfSkipUnused n k (expr i) (expr j)) as law.
  rewrite count, point, substitute in law. apply law; [apply Nat.ltb_lt |]; assumption.
Qed.

Fixpoint shape (a : Ty) : hfShape :=
  match a with
  | TNat => hfNatural tt
  | TBool => hfBoolean tt
  | TVec e l => hfVector (shape e) (expr l)
  | TBox q e => hfBoxed q (shape e)
  | TFun q x y => hfArrow q (shape x) (shape y)
  end.

Lemma shape_injective a b : shape a = shape b -> a = b.
Proof.
  revert b. induction a; destruct b; cbn [shape]; unfold hfNatural, hfBoolean, hfVector, hfBoxed, hfArrow;
    intro E; inversion E; f_equal; auto using expr_injective.
Qed.

Lemma demand n a : hfDemand n (shape a) = encode (ty_demand n a).
Proof.
  induction a as [| |e IHe l|q e IHe|q x IHx y IHy].
  - exact (zeros n).
  - exact (zeros n).
  - change (hfSum (hfDemand n (shape e)) (hfCount n (expr l)) =
            encode (add_vec (ty_demand n e) (idx_demand n l))).
    now rewrite IHe, count, addition.
  - exact IHe.
  - change (hfSum (hfDemand n (shape x)) (hfDemand n (shape y)) =
            encode (add_vec (ty_demand n x) (ty_demand n y))).
    now rewrite IHx, IHy, addition.
Qed.

Lemma replace_shape k j a : hfReplace k (expr j) (shape a) = shape (subst_ty k j a).
Proof.
  induction a as [| |e IHe l|q e IHe|q x IHx y IHy]; try reflexivity.
  - change (hfVector (hfReplace k (expr j) (shape e)) (hfSubstitute k (expr j) (expr l)) =
            hfVector (shape (subst_ty k j e)) (expr (subst_idx k j l))).
    now rewrite IHe, substitute.
  - change (hfBoxed q (hfReplace k (expr j) (shape e)) = hfBoxed q (shape (subst_ty k j e))).
    now rewrite IHe.
  - change (hfArrow q (hfReplace k (expr j) (shape x)) (hfReplace k (expr j) (shape y)) =
            hfArrow q (shape (subst_ty k j x)) (shape (subst_ty k j y))).
    now rewrite IHx, IHy.
Qed.

Definition from_ty_demand_length : ltac:(let t := type of ty_demand_length in exact t).
Proof.
  intros n a. pose proof (hfDemandSize n (shape a)) as law.
  rewrite demand, size in law. exact law.
Qed.

Definition from_zero_type_use_irrelevance : ltac:(let t := type of zero_type_use_irrelevance in exact t).
Proof.
  intros n k a j Hk H. apply shape_injective.
  pose proof (hfSkipType n k (shape a) (expr j)) as law.
  rewrite demand, point, replace_shape in law. apply law; [apply Nat.ltb_lt |]; assumption.
Qed.

End DemandVectors.
