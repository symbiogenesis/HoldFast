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
  apply hfConvert. now rewrite !normalization, same.
Qed.

Definition comparator : ltac:(let t := type of idx_eqb_sound in exact t).
Proof.
  intros i j same. apply injective, hfSameSound. now rewrite comparison.
Qed.

Definition checked_conversion : ltac:(let t := type of idx_convb_sound in exact t).
Proof.
  intros i j same env. rewrite <- !evaluation. apply hfCheck.
  now rewrite !normalization, comparison.
Qed.

End IndexConversion.
