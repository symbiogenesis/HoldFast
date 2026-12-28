(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Lists.List.
Import ListNotations.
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

(* Compare the recognizers on every constructor, including both local
   positions introduced by a recursive closure. *)
Lemma pure t : hfPure Ty (encode t) = is_pure_val t.
Proof.
  induction t; try reflexivity.
  - change (andb (hfPure Ty (encode t1)) (hfPure Ty (encode t2)) =
            andb (is_pure_val t1) (is_pure_val t2)).
    now rewrite IHt1, IHt2.
  - exact IHt.
Qed.

Lemma unused k t : hfUnused Ty k (encode t) = var_unused k t.
Proof.
  revert k. induction t as
    [slot|amount|flag|x IHx y IHy|test IHtest x IHx y IHy|element|x IHx y IHy|
     x IHx|q parameter body IHbody|x IHx y IHy|q x IHx|q x IHx body IHbody|
     q x IHx body IHbody|q parameter resultType body IHbody]; intro k; try reflexivity.
  - change (andb (hfUnused Ty k (encode x)) (hfUnused Ty k (encode y)) =
            andb (var_unused k x) (var_unused k y)).
    now rewrite IHx, IHy.
  - change (andb (andb (hfUnused Ty k (encode test)) (hfUnused Ty k (encode x)))
                 (hfUnused Ty k (encode y)) =
            andb (andb (var_unused k test) (var_unused k x)) (var_unused k y)).
    now rewrite IHtest, IHx, IHy.
  - change (andb (hfUnused Ty k (encode x)) (hfUnused Ty k (encode y)) =
            andb (var_unused k x) (var_unused k y)).
    now rewrite IHx, IHy.
  - exact (IHx k).
  - exact (IHbody (S k)).
  - change (andb (hfUnused Ty k (encode x)) (hfUnused Ty k (encode y)) =
            andb (var_unused k x) (var_unused k y)).
    now rewrite IHx, IHy.
  - exact (IHx k).
  - change (andb (hfUnused Ty k (encode x)) (hfUnused Ty (S k) (encode body)) =
            andb (var_unused k x) (var_unused (S k) body)).
    now rewrite IHx, IHbody.
  - change (andb (hfUnused Ty k (encode x)) (hfUnused Ty (S k) (encode body)) =
            andb (var_unused k x) (var_unused (S k) body)).
    now rewrite IHx, IHbody.
  - exact (IHbody (S (S k))).
Qed.

Fixpoint code (e : ETerm) : hfCode :=
  match e with
  | EUnit => hfSkip tt
  | EVar i => hfSlot i
  | ENat n => hfLiteral n
  | EBool b => hfFlag b
  | EAdd x y => hfPlus (code x) (code y)
  | EIf test x y => hfChoose (code test) (code x) (code y)
  | ENil => hfEmptyVector tt
  | ECons x y => hfCell (code x) (code y)
  | EHead x => hfFirst (code x)
  | ELam body => hfClosure (code body)
  | EApp x y => hfCall (code x) (code y)
  | ELet x body => hfLocal (code x) (code body)
  | EFix body => hfRecursiveClosure (code body)
  end.

Lemma code_injective t u : code t = code u -> t = u.
Proof.
  revert u. induction t; destruct u; cbn [code];
    unfold hfSkip, hfSlot, hfLiteral, hfFlag, hfPlus, hfChoose, hfEmptyVector,
      hfCell, hfFirst, hfClosure, hfCall, hfLocal, hfRecursiveClosure;
    intro E; inversion E; f_equal; auto.
Qed.

Lemma erasure t : hfErase Ty (encode t) = code (erase t).
Proof.
  induction t as
    [slot|amount|flag|x IHx y IHy|test IHtest x IHx y IHy|element|x IHx y IHy|
     x IHx|q parameter body IHbody|x IHx y IHy|q x IHx|q x IHx body IHbody|
     q x IHx body IHbody|q parameter resultType body IHbody]; try reflexivity.
  - exact (f_equal2 hfPlus IHx IHy).
  - change (hfChoose (hfErase Ty (encode test)) (hfErase Ty (encode x)) (hfErase Ty (encode y)) =
            hfChoose (code (erase test)) (code (erase x)) (code (erase y))).
    now rewrite IHtest, IHx, IHy.
  - exact (f_equal2 hfCell IHx IHy).
  - exact (f_equal hfFirst IHx).
  - exact (f_equal hfClosure IHbody).
  - exact (f_equal2 hfCall IHx IHy).
  - exact IHx.
  - exact (f_equal2 hfLocal IHx IHbody).
  - change ((if andb (andb (Nat.eqb q 0) (hfPure Ty (encode x))) (hfUnused Ty 0 (encode body))
             then hfLocal (hfSkip tt) (hfErase Ty (encode body))
             else hfLocal (hfErase Ty (encode x)) (hfErase Ty (encode body))) =
            code (erase (TmLet q x body))).
    cbn [erase].
    rewrite pure, unused, IHx, IHbody.
    now destruct (andb (andb (Nat.eqb q 0) (is_pure_val x)) (var_unused 0 body)).
  - exact (f_equal hfRecursiveClosure IHbody).
Qed.

Lemma masked m t :
  (forall x, nth x m false = true -> var_unused (S x) t = true) ->
  forall x, andb (nth x m false) (hfUnused Ty (S x) (encode t)) = nth x m false.
Proof.
  intros H x. rewrite unused. destruct (nth x m false) eqn:E; [exact (H x E) | reflexivity].
Qed.

Lemma marked b t i : andb b (hfUnused Ty i (encode t)) = b ->
  b = true -> var_unused i t = true.
Proof. intros H E. rewrite E, unused in H. exact H. Qed.

Definition from_unused_mask_bind : ltac:(let t := type of unused_mask_bind in exact t).
Proof.
  intros m t H i Hi.
  apply (marked _ t i (hfKeepSlot Ty (fun j => nth j m false) (encode t) (masked m t H) i)).
  destruct i; exact Hi.
Qed.

Definition from_unused_mask_bind_true : ltac:(let t := type of unused_mask_bind_true in exact t).
Proof.
  intros m t H0 H i Hi. rewrite <- unused in H0.
  apply (marked _ t i (hfDropSlot Ty (fun j => nth j m false) (encode t) H0 (masked m t H) i)).
  destruct i; exact Hi.
Qed.

Definition from_closed_unused_mask : ltac:(let t := type of closed_unused_mask in exact t).
Proof.
  intros t i Hi. apply (marked (hfInitial i) t i (hfEmptyMask Ty (encode t) i)).
  destruct i; exact Hi.
Qed.

(* Only the erasure equation and mask facts come from the authored package.
   The general typed simulation and evaluation safety still belong to Rocq. *)
Definition from_zero_demand_pure_binder_erased :
    ltac:(let t := type of zero_demand_pure_binder_erased in exact t).
Proof.
  intros k rhs body A B Hrhs Hpv Hun Hbd Hwf.
  assert (Heq : erase (TmLet 0 rhs body) = ELet EUnit (erase body)).
  { apply code_injective. rewrite <- erasure. cbn [code]. rewrite <- erasure.
    apply (hfEraseUnused Ty (encode rhs) (encode body)).
    change (andb (hfPure Ty (encode rhs)) (hfUnused Ty 0 (encode body)) = true).
    now rewrite pure, unused, Hpv, Hun. }
  split; [exact Heq |]. rewrite <- Heq.
  assert (Hlet : HasType 0 [] (add_vec (scale_vec 0 []) []) (ty_demand 0 B) (TmLet 0 rhs body) B)
    by (eapply HT_Let; eauto).
  cbn in Hlet. rewrite ty_demand_0 in Hlet.
  exact (erasure_simulates_typed k [] [] [] [] [] [] _ B Hlet EHT_Nil ER_Nil (from_closed_unused_mask _)).
Qed.

Definition from_zero_demand_pure_binder_accounting :
    ltac:(let t := type of zero_demand_pure_binder_accounting in exact t).
Proof.
  intros k rhs body A B Hrhs Hpv Hun Hbd Hwf.
  assert (Hbd' : HasType 0 [(0, 0, A)] [0] (ty_demand 0 B) body B) by now rewrite ty_demand_0.
  pose proof (from_zero_demand_pure_binder_erased (S k) rhs body A B Hrhs Hpv Hun Hbd' Hwf)
    as [Heq Hrel].
  split; [exact Heq |]. split; [| exact Hrel].
  pose proof (eval_safe (S k) [] [] [] [] rhs A Hrhs EHT_Nil) as Hs.
  pose proof (pure_val_no_timeout k [] rhs Hpv) as Hnot.
  destruct (eval (S k) [] rhs) as [vr | |] eqn:Er; [| contradiction | contradiction].
  exists vr. split; [reflexivity |]. cbn in Er |- *. now rewrite Er.
Qed.

End TermRenaming.
