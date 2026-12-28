(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat.
Require Import graded_core_closure HoldFastRenamingSubject.

Module TermRenaming.
Import GradedCoreClosure.

(* Instantiate the HoldFast annotation parameter at the inventory's own types. *)
Fixpoint encode (t : Term) : hfTerm Ty :=
  match t with
  | TmVar slot => hfVar Ty slot
  | TmNat amount => hfNumber Ty amount
  | TmBool flag => hfTruth Ty flag
  | TmAdd x y => hfAdd Ty (encode x) (encode y)
  | TmIf test x y => hfBranch Ty (encode test) (encode x) (encode y)
  | TmVNil element => hfNil Ty element
  | TmVCons x y => hfCons Ty (encode x) (encode y)
  | TmVHead x => hfHead Ty (encode x)
  | TmLam q parameter body => hfLambda Ty q parameter (encode body)
  | TmApp x y => hfApply Ty (encode x) (encode y)
  | TmBox q x => hfWrap Ty q (encode x)
  | TmUnbox q x body => hfOpen Ty q (encode x) (encode body)
  | TmLet q x body => hfBind Ty q (encode x) (encode body)
  | TmFix q parameter resultType body => hfFix Ty q parameter resultType (encode body)
  end.

Lemma injective t u : encode t = encode u -> t = u.
Proof.
  revert u. induction t; destruct u; cbn [encode];
    unfold hfVar, hfNumber, hfTruth, hfAdd, hfBranch, hfNil, hfCons, hfHead,
      hfLambda, hfApply, hfWrap, hfOpen, hfBind, hfFix;
    intro E; inversion E; f_equal; auto.
Qed.

Lemma renaming r t : hfRename Ty r (encode t) = encode (ren_term r t).
Proof.
  revert r. induction t as
    [slot|amount|flag|x IHx y IHy|test IHtest x IHx y IHy|element|x IHx y IHy|
     x IHx|q parameter body IHbody|x IHx y IHy|q x IHx|q x IHx body IHbody|
     q x IHx body IHbody|q parameter resultType body IHbody]; intro r; try reflexivity.
  - change (hfAdd Ty (hfRename Ty r (encode x)) (hfRename Ty r (encode y)) =
            hfAdd Ty (encode (ren_term r x)) (encode (ren_term r y))).
    now rewrite IHx, IHy.
  - change (hfBranch Ty (hfRename Ty r (encode test)) (hfRename Ty r (encode x)) (hfRename Ty r (encode y)) =
            hfBranch Ty (encode (ren_term r test)) (encode (ren_term r x)) (encode (ren_term r y))).
    now rewrite IHtest, IHx, IHy.
  - change (hfCons Ty (hfRename Ty r (encode x)) (hfRename Ty r (encode y)) =
            hfCons Ty (encode (ren_term r x)) (encode (ren_term r y))).
    now rewrite IHx, IHy.
  - change (hfHead Ty (hfRename Ty r (encode x)) =
            hfHead Ty (encode (ren_term r x))).
    now rewrite IHx.
  - change (hfLambda Ty q parameter (hfRename Ty (up_ren r) (encode body)) =
            hfLambda Ty q parameter (encode (ren_term (up_ren r) body))).
    now rewrite IHbody.
  - change (hfApply Ty (hfRename Ty r (encode x)) (hfRename Ty r (encode y)) =
            hfApply Ty (encode (ren_term r x)) (encode (ren_term r y))).
    now rewrite IHx, IHy.
  - change (hfWrap Ty q (hfRename Ty r (encode x)) =
            hfWrap Ty q (encode (ren_term r x))).
    now rewrite IHx.
  - change (hfOpen Ty q (hfRename Ty r (encode x)) (hfRename Ty (up_ren r) (encode body)) =
            hfOpen Ty q (encode (ren_term r x)) (encode (ren_term (up_ren r) body))).
    now rewrite IHx, IHbody.
  - change (hfBind Ty q (hfRename Ty r (encode x)) (hfRename Ty (up_ren r) (encode body)) =
            hfBind Ty q (encode (ren_term r x)) (encode (ren_term (up_ren r) body))).
    now rewrite IHx, IHbody.
  - change (hfFix Ty q parameter resultType (hfRename Ty (up_ren (up_ren r)) (encode body)) =
            hfFix Ty q parameter resultType (encode (ren_term (up_ren (up_ren r)) body))).
    now rewrite IHbody.
Qed.

Definition from_ren_term_ext : ltac:(let t := type of ren_term_ext in exact t).
Proof.
  intros f g t H. apply injective.
  pose proof (hfPointwise Ty f g (encode t) H) as law.
  rewrite !renaming in law. exact law.
Qed.

Definition from_ren_term_id : ltac:(let t := type of ren_term_id in exact t).
Proof.
  intros t. apply injective.
  pose proof (hfIdentity Ty (fun x => x) (encode t) (fun _ => eq_refl)) as law.
  rewrite renaming in law. exact law.
Qed.

Definition from_ren_term_comp : ltac:(let t := type of ren_term_comp in exact t).
Proof.
  intros f g t. apply injective.
  pose proof (hfCompose Ty f g (fun x => f (g x)) (encode t) (fun _ => eq_refl)) as law.
  rewrite !renaming in law. exact law.
Qed.

Lemma shift k i : hfShift k i = insert_ren k i.
Proof.
  revert i. induction k as [|k IH]; intros [|i]; try reflexivity.
  change (S (hfShift k i) = (if Nat.ltb i k then S i else S (S i))).
  rewrite IH. unfold insert_ren. now destruct (Nat.ltb i k).
Qed.

Lemma under k i : hfUp (hfShift k) i = up_ren (insert_ren k) i.
Proof.
  destruct i. reflexivity.
  change (S (hfShift k i) = S (insert_ren k i)). now rewrite shift.
Qed.

Definition from_ren_insert_up : ltac:(let t := type of ren_insert_up in exact t).
Proof.
  intros k i. rewrite <- under, <- shift. exact (hfShiftUnder k i).
Qed.

Lemma locate k x :
  hfLocate k x = if Nat.eqb x k then hfHere tt else hfKeep (if Nat.ltb k x then pred x else x).
Proof.
  revert x. induction k as [|k IH]; intros [|x]; try reflexivity.
  change (hfAcross (hfLocate k x) =
          if Nat.eqb x k then hfHere tt else hfKeep (if Nat.ltb k x then x else S x)).
  rewrite IH. destruct (Nat.eqb x k). reflexivity.
  destruct x. reflexivity. now destruct (Nat.ltb k (S x)).
Qed.

Lemma substitution k s t : hfSubstitute Ty k (encode s) (encode t) = encode (subst_term k s t).
Proof.
  revert k s. induction t as
    [slot|amount|flag|x IHx y IHy|test IHtest x IHx y IHy|element|x IHx y IHy|
     x IHx|q parameter body IHbody|x IHx y IHy|q x IHx|q x IHx body IHbody|
     q x IHx body IHbody|q parameter resultType body IHbody]; intros k s; try reflexivity.
  - change (hfResolve Ty (encode s) (hfLocate k slot) = encode (subst_term k s (TmVar slot))).
    rewrite locate. cbn [subst_term]. destruct (Nat.eqb slot k). reflexivity.
    now destruct (Nat.ltb k slot).
  - change (hfAdd Ty (hfSubstitute Ty k (encode s) (encode x)) (hfSubstitute Ty k (encode s) (encode y)) =
            hfAdd Ty (encode (subst_term k s x)) (encode (subst_term k s y))).
    now rewrite IHx, IHy.
  - change (hfBranch Ty (hfSubstitute Ty k (encode s) (encode test)) (hfSubstitute Ty k (encode s) (encode x)) (hfSubstitute Ty k (encode s) (encode y)) =
            hfBranch Ty (encode (subst_term k s test)) (encode (subst_term k s x)) (encode (subst_term k s y))).
    now rewrite IHtest, IHx, IHy.
  - change (hfCons Ty (hfSubstitute Ty k (encode s) (encode x)) (hfSubstitute Ty k (encode s) (encode y)) =
            hfCons Ty (encode (subst_term k s x)) (encode (subst_term k s y))).
    now rewrite IHx, IHy.
  - change (hfHead Ty (hfSubstitute Ty k (encode s) (encode x)) =
            hfHead Ty (encode (subst_term k s x))).
    now rewrite IHx.
  - change (hfLambda Ty q parameter (hfSubstitute Ty (S k) (hfRename Ty S (encode s)) (encode body)) =
            hfLambda Ty q parameter (encode (subst_term (S k) (ren_term S s) body))).
    now rewrite !renaming, IHbody.
  - change (hfApply Ty (hfSubstitute Ty k (encode s) (encode x)) (hfSubstitute Ty k (encode s) (encode y)) =
            hfApply Ty (encode (subst_term k s x)) (encode (subst_term k s y))).
    now rewrite IHx, IHy.
  - change (hfWrap Ty q (hfSubstitute Ty k (encode s) (encode x)) =
            hfWrap Ty q (encode (subst_term k s x))).
    now rewrite IHx.
  - change (hfOpen Ty q (hfSubstitute Ty k (encode s) (encode x)) (hfSubstitute Ty (S k) (hfRename Ty S (encode s)) (encode body)) =
            hfOpen Ty q (encode (subst_term k s x)) (encode (subst_term (S k) (ren_term S s) body))).
    now rewrite !renaming, IHx, IHbody.
  - change (hfBind Ty q (hfSubstitute Ty k (encode s) (encode x)) (hfSubstitute Ty (S k) (hfRename Ty S (encode s)) (encode body)) =
            hfBind Ty q (encode (subst_term k s x)) (encode (subst_term (S k) (ren_term S s) body))).
    now rewrite !renaming, IHx, IHbody.
  - change (hfFix Ty q parameter resultType (hfSubstitute Ty (S (S k)) (hfRename Ty S (hfRename Ty S (encode s))) (encode body)) =
            hfFix Ty q parameter resultType (encode (subst_term (S (S k)) (ren_term S (ren_term S s)) body))).
    now rewrite !renaming, IHbody.
Qed.

(* Transport the new law through both operations at the original Term type. *)
Theorem cancel k s t : subst_term k s (ren_term (insert_ren k) t) = t.
Proof.
  apply injective. pose proof (hfCancel Ty k (encode s) (encode t)) as law.
  rewrite renaming, substitution in law.
  change (encode (subst_term k s (ren_term (hfShift k) t)) = encode t) in law.
  rewrite (from_ren_term_ext _ _ t (shift k)) in law.
  exact law.
Qed.

End TermRenaming.
