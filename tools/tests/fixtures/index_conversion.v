(* SPDX-License-Identifier: Apache-2.0 *)

Require Import graded_core_closure HoldFastIndexSubject.

Module IndexConversion.
Import GradedCoreClosure.

Fixpoint encode (i : idx) : hfIndex :=
  match i with
  | IVar x => hfSlot x
  | INat n => hfLiteral n
  | IAdd x y => hfPlus (encode x) (encode y)
  | IMul x y => hfTimes (encode x) (encode y)
  end.

Lemma evaluation env i :
  hfEval env (encode i) = idx_eval env i.
Proof.
  induction i as [x | n | x IHx y IHy | x IHx y IHy]; try reflexivity.
  - change (hfEval env (encode x) + hfEval env (encode y) = idx_eval env x + idx_eval env y).
    now rewrite IHx, IHy.
  - change (hfEval env (encode x) * hfEval env (encode y) = idx_eval env x * idx_eval env y).
    now rewrite IHx, IHy.
Qed.

Lemma normalization i : hfNormalize (encode i) = encode (idx_norm i).
Proof.
  induction i as [x | n | x IHx y IHy | x IHx y IHy]; try reflexivity.
  - change (hfAdd (hfNormalize (encode x)) (hfNormalize (encode y)) = encode (idx_norm (IAdd x y))).
    rewrite IHx, IHy. cbn [idx_norm].
    destruct (idx_norm x) as [|[|a]| |], (idx_norm y) as [|[|b]| |]; reflexivity.
  - change (hfMultiply (hfNormalize (encode x)) (hfNormalize (encode y)) = encode (idx_norm (IMul x y))).
    rewrite IHx, IHy. cbn [idx_norm].
    destruct (idx_norm x) as [|[|[|a]]| |], (idx_norm y) as [|[|[|b]]| |]; reflexivity.
Qed.

Lemma comparison i j : hfSame (encode i) (encode j) = idx_eqb i j.
Proof.
  revert j. induction i as [x | n | x IHx y IHy | x IHx y IHy];
    intros [x' | n' | a b | a b]; try reflexivity;
    change (andb (hfSame (encode x) (encode a)) (hfSame (encode y) (encode b)) =
            andb (idx_eqb x a) (idx_eqb y b)); now rewrite IHx, IHy.
Qed.

Lemma normal_forms i j : hfSameNormalForm (encode i) (encode j) = idx_convb i j.
Proof.
  change (hfSame (hfNormalize (encode i)) (hfNormalize (encode j)) = idx_convb i j).
  now rewrite !normalization, comparison.
Qed.

Lemma injective i j : encode i = encode j -> i = j.
Proof.
  revert j. induction i; destruct j; cbn [encode]; unfold hfSlot, hfLiteral, hfPlus, hfTimes;
    intro E; inversion E; f_equal; auto.
Qed.

(* Use the [original statements](../../rocq/graded_core_closure.v#idx_norm_sound) as the goals. *)
Definition normalizer : ltac:(let t := type of idx_norm_sound in exact t).
Proof.
  intros i rho. rewrite <- !evaluation, <- normalization.
  exact (hfNormalizeSound (encode i) rho).
Qed.

Definition conversion : ltac:(let t := type of idx_conv_sound in exact t).
Proof.
  intros x y same env. rewrite <- !evaluation.
  apply hfEqualNormalFormsPreserveValue. now rewrite !normalization, same.
Qed.

Definition comparator : ltac:(let t := type of idx_eqb_sound in exact t).
Proof.
  intros i j same. apply injective, hfSameSound. now rewrite comparison.
Qed.

Definition checked_conversion : ltac:(let t := type of idx_convb_sound in exact t).
Proof.
  intros i j same env. rewrite <- !evaluation. apply hfSameNormalFormSound.
  now rewrite normal_forms.
Qed.

Fixpoint shape (a : Ty) : hfShape :=
  match a with
  | TNat => hfNatural tt
  | TBool => hfBoolean tt
  | TVec e l => hfVector (shape e) (encode l)
  | TBox q e => hfBoxed q (shape e)
  | TFun q x y => hfArrow q (shape x) (shape y)
  end.

Lemma compare_shapes a b : hfCompare (shape a) (shape b) = ty_convb a b.
Proof.
  revert b. induction a as [| |x IHx n|q x IHx|q x IHx y IHy];
    intros [| |a m|r a|r a b]; try reflexivity.
  - change (andb (hfCompare (shape x) (shape a))
              (hfSameNormalForm (encode n) (encode m)) =
            andb (ty_convb x a) (idx_convb n m)).
    now rewrite IHx, normal_forms.
  - change (andb (Nat.eqb q r) (hfCompare (shape x) (shape a)) =
            andb (Nat.eqb q r) (ty_convb x a)).
    now rewrite IHx.
  - change (andb (andb (Nat.eqb q r) (hfCompare (shape x) (shape a))) (hfCompare (shape y) (shape b)) =
            andb (andb (Nat.eqb q r) (ty_convb x a)) (ty_convb y b)).
    now rewrite IHx, IHy.
Qed.

(* Pointwise equality of interpreted shapes exactly characterizes the inductive relation. *)
Definition same a b := forall env, hfMeaning env (shape a) = hfMeaning env (shape b).

Lemma meanings a b : ty_conv a b -> same a b.
Proof.
  intro H. induction H as [| |x y n m H IH E|q x y H IH|q x a y b H IH H' IH']; intro env; try reflexivity.
  - change (hfVector (hfMeaning env (shape x)) (hfLiteral (hfEval env (encode n))) =
            hfVector (hfMeaning env (shape y)) (hfLiteral (hfEval env (encode m)))).
    now rewrite IH, !evaluation, E.
  - change (hfBoxed q (hfMeaning env (shape x)) = hfBoxed q (hfMeaning env (shape y))).
    now rewrite IH.
  - change (hfArrow q (hfMeaning env (shape x)) (hfMeaning env (shape y)) =
            hfArrow q (hfMeaning env (shape a)) (hfMeaning env (shape b))).
    now rewrite IH, IH'.
Qed.

Lemma reflect_shapes a b : same a b -> ty_conv a b.
Proof.
  revert b. induction a as [| |x IHx n|q x IHx|q x IHx y IHy];
    intros [| |a m|r a|r a b] H; pose proof (H (fun _ => 0)) as E;
    try discriminate; try constructor; try reflexivity.
  - apply IHx. intro env. specialize (H env). now injection H.
  - intro env. specialize (H env). rewrite <- !evaluation. now injection H.
  - assert (q = r) by now injection E. subst. constructor.
    apply IHx. intro env. specialize (H env). now injection H.
  - assert (q = r) by now injection E. subst. constructor.
    + apply IHx. intro env. specialize (H env). now injection H.
    + apply IHy. intro env. specialize (H env). now injection H.
Qed.

Definition checked_shapes : ltac:(let t := type of ty_convb_sound in exact t).
Proof.
  intros a b H. apply reflect_shapes. intro env. apply hfSound.
  now rewrite compare_shapes.
Qed.

Definition reflexive_shapes : ltac:(let t := type of ty_conv_refl in exact t).
Proof.
  intro a. apply reflect_shapes. intro env. apply hfReflexive. reflexivity.
Qed.

Definition symmetric_shapes : ltac:(let t := type of ty_conv_sym in exact t).
Proof.
  intros a b H. apply reflect_shapes. intro env. apply hfSymmetric. exact (meanings a b H env).
Qed.

Definition transitive_shapes : ltac:(let t := type of ty_conv_trans in exact t).
Proof.
  intros a b c H K. apply reflect_shapes. intro env.
  exact (hfTransitive (shape a) (shape b) (shape c) env (meanings a b H env) (meanings b c K env)).
Qed.

Definition equivalent_shapes : ltac:(let t := type of ty_conv_equiv in exact t).
Proof.
  exact (conj reflexive_shapes (conj symmetric_shapes transitive_shapes)).
Qed.

Definition vector_arithmetic : ltac:(let t := type of vec_index_arith_conv in exact t).
Proof. apply reflect_shapes. exact (hfTwoCells tt). Qed.

End IndexConversion.
