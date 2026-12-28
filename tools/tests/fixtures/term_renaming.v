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

End TermRenaming.
