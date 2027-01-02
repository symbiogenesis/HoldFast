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

Definition from_ty_demand_0 : ltac:(let t := type of ty_demand_0 in exact t).
Proof.
  intro a. apply injective. pose proof (hfNoSlots (shape a)) as law.
  rewrite demand in law. exact law.
Qed.

Definition from_zero_type_use_irrelevance : ltac:(let t := type of zero_type_use_irrelevance in exact t).
Proof.
  intros n k a j Hk H. apply shape_injective.
  pose proof (hfSkipType n k (shape a) (expr j)) as law.
  rewrite demand, point, replace_shape in law. apply law; [apply Nat.ltb_lt |]; assumption.
Qed.

(* Interpret the context operations at every width, including truncation. *)

Lemma append u v : hfAppend nat (encode u) (encode v) = encode (u ++ v).
Proof.
  induction u as [|x xs IH]. reflexivity.
  change (hfLink nat x (hfAppend nat (encode xs) (encode v)) = hfLink nat x (encode (xs ++ v))).
  now rewrite IH.
Qed.

Lemma shift k i : hfShift k i = insert_ren k i.
Proof.
  revert i. induction k as [|k IH]; intros [|i]; try reflexivity.
  change (S (hfShift k i) = (if Nat.ltb i k then S i else S (S i))).
  rewrite IH. unfold insert_ren. now destruct (Nat.ltb i k).
Qed.

Lemma insert k u : hfInsert k (encode u) = encode (insert_at k 0 u).
Proof.
  revert u. induction k as [|k IH]; intros [|x xs]; try reflexivity.
  change (hfLink nat x (hfInsert k (encode xs)) = hfLink nat x (encode (insert_at k 0 xs))).
  now rewrite IH.
Qed.

Lemma splice k s u : hfSplice k (encode s) (encode u) = encode (subst_demand k s u).
Proof.
  revert u. induction k as [|k IH]; intros [|x xs]; try reflexivity.
  - change (hfSum (encode xs) (hfScale x (encode s)) = encode (add_vec xs (scale_vec x s))).
    now rewrite scale, addition.
  - change (hfLink nat x (hfSplice k (encode s) (encode xs)) = hfLink nat x (encode (subst_demand k s xs))).
    now rewrite IH.
Qed.

Definition from_insert_at_unit : ltac:(let t := type of insert_at_unit in exact t).
Proof.
  intros k n x. apply injective. pose proof (hfInsertBasis k n x) as law.
  rewrite shift, !basis, insert in law. exact law.
Qed.

Definition from_insert_at_zero : ltac:(let t := type of insert_at_zero in exact t).
Proof.
  intros k n. apply injective. pose proof (hfInsertZeros k n) as law.
  rewrite !zeros, insert in law. exact law.
Qed.

Definition from_insert_at_add : ltac:(let t := type of insert_at_add in exact t).
Proof.
  intros k u v H E. apply injective. pose proof (hfInsertSum k (encode u) (encode v)) as law.
  rewrite !size, !insert, !addition, insert in law. apply law; [exact H | now apply Nat.leb_le].
Qed.

Definition from_insert_at_scale : ltac:(let t := type of insert_at_scale in exact t).
Proof.
  intros k q u. apply injective. pose proof (hfInsertScale k q (encode u)) as law.
  rewrite insert, !scale, insert in law. exact law.
Qed.

Definition from_subst_demand_zero : ltac:(let t := type of subst_demand_zero in exact t).
Proof.
  intros k n s H. apply injective. pose proof (hfSpliceZeros k n (encode s)) as law.
  rewrite size, !zeros, splice in law. exact (law H).
Qed.

Definition from_subst_demand_add : ltac:(let t := type of subst_demand_add in exact t).
Proof.
  intros k s u v _ _. apply injective. pose proof (hfSpliceSum k (encode s) (encode u) (encode v)) as law.
  rewrite addition, !splice, addition in law. exact law.
Qed.

Definition from_subst_demand_scale : ltac:(let t := type of subst_demand_scale in exact t).
Proof.
  intros k q s u _. apply injective. pose proof (hfSpliceScale k q (encode s) (encode u)) as law.
  rewrite scale, !splice, scale in law. exact law.
Qed.

Definition from_subst_demand_unit_eq : ltac:(let t := type of subst_demand_unit_eq in exact t).
Proof.
  intros k n s H. apply injective. pose proof (hfSpliceHere k n (encode s)) as law.
  rewrite size, basis, splice, zeros, append in law. exact (law H).
Qed.

Definition from_subst_demand_unit_lt : ltac:(let t := type of subst_demand_unit_lt in exact t).
Proof.
  intros k n i s H E. apply injective. pose proof (hfSpliceBefore k n i (encode s)) as law.
  rewrite size, !basis, splice in law. apply law; [now apply Nat.ltb_lt | exact E].
Qed.

Definition from_subst_demand_unit_gt : ltac:(let t := type of subst_demand_unit_gt in exact t).
Proof.
  intros k n [|i] s H E. inversion H.
  apply injective. pose proof (hfSpliceAfter k n i (encode s)) as law.
  rewrite size, !basis, splice in law. apply law; [now apply Nat.ltb_lt | exact E].
Qed.

(* Project each typing constructor to the term-variable demand it carries. *)
Definition projects (width : nat) (u : list nat) :=
  exists c, hfCompute width c = encode u.

Lemma free_projection n : projects n (zero_vec n).
Proof. exists (hfFree tt). exact (zeros n). Qed.

Lemma read_projection n i : projects n (unit_vec n i).
Proof. exists (hfRead i). exact (basis n i). Qed.

Lemma sum_projection n u v : projects n u -> projects n v -> projects n (add_vec u v).
Proof.
  intros [x H] [y K]. exists (hfBoth x y).
  change (hfSum (hfCompute n x) (hfCompute n y) = encode (add_vec u v)).
  now rewrite H, K, addition.
Qed.

Lemma repeat_projection n q u : projects n u -> projects n (scale_vec q u).
Proof.
  intros [x H]. exists (hfRepeat q x).
  change (hfScale q (hfCompute n x) = encode (scale_vec q u)).
  now rewrite H, scale.
Qed.

Lemma abstract_projection n q u : projects (S n) (q :: u) -> projects n u.
Proof.
  intros [x H]. exists (hfAbstract x).
  change (hfOuter (hfCompute (S n) x) = encode u). now rewrite H.
Qed.

Lemma projection ic gamma u v t a :
  HasType ic gamma u v t a -> projects (length gamma) u.
Proof.
  induction 1; cbn [length] in *;
    eauto using free_projection, read_projection, sum_projection, repeat_projection, abstract_projection.
Qed.

Definition from_HasType_u_len : ltac:(let t := type of HasType_u_len in exact t).
Proof.
  intros ic gamma u v t a H. destruct (projection _ _ _ _ _ _ H) as [c Hc].
  rewrite <- size, <- Hc. exact (hfWidth (length gamma) c).
Qed.

Lemma cons_demand n item len :
  ty_demand n (TVec item (IAdd (INat 1) len)) = ty_demand n (TVec item len).
Proof.
  apply injective. rewrite <- !demand. exact (hfConsDemand n (shape item) (expr len)).
Qed.

Definition from_HasType_v_eq : ltac:(let t := type of HasType_v_eq in exact t).
Proof.
  induction 1; try reflexivity; auto.
  now rewrite cons_demand.
Qed.

Lemma equal_rows u v : hfEqualRows (encode u) (encode v) = nat_list_eqb u v.
Proof.
  revert v. induction u as [|x xs IH]; intros [|y ys]; try reflexivity.
  change (andb (Nat.eqb x y) (hfEqualRows (encode xs) (encode ys)) =
          andb (Nat.eqb x y) (nat_list_eqb xs ys)).
  now rewrite IH.
Qed.

Definition from_nat_list_eqb_eq : ltac:(let t := type of nat_list_eqb_eq in exact t).
Proof.
  intros u v. rewrite <- equal_rows. split.
  - intro H. now apply injective, hfEqualRowsSound.
  - intros ->. apply hfEqualRowsReflexive.
Qed.

Lemma check_rows ic u u' v v' a b :
  hfCheckRows ic (encode u) (encode u') (encode v) (encode v') (ty_convb a b) (shape b) =
  check_conv_demands ic u u' v v' a b.
Proof.
  unfold check_conv_demands. rewrite <- !equal_rows, <- demand. reflexivity.
Qed.

Definition from_demand_changing_conv_refused :
    ltac:(let t := type of demand_changing_conv_refused in exact t).
Proof.
  split.
  - intros ic u u' v v' a b changed. rewrite <- check_rows.
    destruct (hfCheckRows ic (encode u) (encode u') (encode v) (encode v') (ty_convb a b) (shape b))
      eqn:E; [|reflexivity].
    pose proof (hfPreserveRows ic (encode u) (encode u') (encode v) (encode v')
                 (ty_convb a b) (shape b) E) as law.
    injection law as Hu Hv _. apply injective in Hu. apply injective in Hv. destruct changed; contradiction.
  - intros ic gamma u u' v v' t a b H K E changed. apply changed.
    now rewrite (from_HasType_v_eq _ _ _ _ _ _ H), (from_HasType_v_eq _ _ _ _ _ _ K).
Qed.

End DemandVectors.
