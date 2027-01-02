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
  pose proof (hfRenameExtensional Ty f g (encode t) H) as law.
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

Lemma under k i : hfLiftRenaming (hfShift k) i = up_ren (insert_ren k) i.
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
  change (hfLiftReference (hfLocate k x) =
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
  apply injective. pose proof (hfSubstituteAfterShift Ty k (encode s) (encode t)) as law.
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

(* Encode every captured environment, including closures stored in vectors. *)
Definition chain := fold_right (hfPush Ty) (hfEnd Ty tt).

Fixpoint value (v : CVal) : hfValue Ty :=
  match v with
  | VNat n => hfScalar Ty n
  | VBool b => hfBit Ty b
  | VVec xs => chain (map value xs)
  | VBox x => hfPacked Ty (value x)
  | VLam env body => hfFunction Ty (chain (map value env)) (encode body)
  | VFix env body => hfSelf Ty (chain (map value env)) (encode body)
  end.

Definition stack (env : Env) := chain (map value env).

Definition outcome (o : EvalOutcome) :=
  match o with
  | EvalVal v => hfDone Ty (value v)
  | EvalOutOfFuel => hfTimeout Ty tt
  | EvalStuck => hfFault Ty tt
  end.

Lemma lookup i env :
  hfLookup Ty i (stack env) =
  outcome (match nth_error env i with Some v => EvalVal v | None => EvalStuck end).
Proof.
  revert env. induction i; intros [|x xs]; try reflexivity. exact (IHi xs).
Qed.

(* Open just the outer fuel step. The inventory evaluator uses a local
   structural traversal, so the equations for children need the same step. *)
Local Ltac observe k env t :=
  let E := fresh "observed" in
  destruct (eval (S k) env t) eqn:E; cbn [eval] in E; rewrite ?E.

Lemma evaluation k env t :
  hfRun Ty k (stack env) (encode t) = outcome (eval k env t).
Proof.
  revert env t. induction k as [|k smaller]; intros env t. reflexivity.
  induction t as
    [slot|amount|flag|x IHx y IHy|test IHtest x IHx y IHy|element|x IHx y IHy|
     x IHx|q parameter body IHbody|x IHx y IHy|q x IHx|q x IHx body IHbody|
     q x IHx body IHbody|q parameter resultType body IHbody]; try reflexivity.
  - exact (lookup slot env).
  - change (hfPlusValues Ty (hfRun Ty (S k) (stack env) (encode x))
              (hfRun Ty (S k) (stack env) (encode y)) = outcome (eval (S k) env (TmAdd x y))).
    rewrite IHx, IHy. cbn [eval].
    observe k env x; try reflexivity. observe k env y; try reflexivity.
    all: destruct v as [| |[|a xs]| | |]; try reflexivity;
      destruct v0 as [| |[|c ys]| | |]; reflexivity.
  - change (hfSelect Ty (hfRun Ty (S k) (stack env) (encode test))
              (hfRun Ty (S k) (stack env) (encode x)) (hfRun Ty (S k) (stack env) (encode y)) =
            outcome (eval (S k) env (TmIf test x y))).
    rewrite IHtest, IHx, IHy. cbn [eval].
    observe k env test; try reflexivity. destruct v as [|[]|[|a xs]| | |]; reflexivity.
  - change (hfPrepend Ty (hfRun Ty (S k) (stack env) (encode x))
              (hfRun Ty (S k) (stack env) (encode y)) = outcome (eval (S k) env (TmVCons x y))).
    rewrite IHx, IHy. cbn [eval].
    observe k env x; try reflexivity. observe k env y; try reflexivity.
    destruct v0 as [| |[|a xs]| | |]; reflexivity.
  - change (hfProject Ty (hfRun Ty (S k) (stack env) (encode x)) = outcome (eval (S k) env (TmVHead x))).
    rewrite IHx. cbn [eval].
    observe k env x; try reflexivity. destruct v as [| |[|a xs]| | |]; reflexivity.
  - change (hfInvoke Ty (hfRun Ty k) (hfRun Ty (S k) (stack env) (encode x))
              (hfRun Ty (S k) (stack env) (encode y)) = outcome (eval (S k) env (TmApp x y))).
    rewrite IHx, IHy. cbn [eval]. observe k env x; try reflexivity.
    destruct v as [| |[|a xs]| |fe body|fe body]; try reflexivity;
      observe k env y; try reflexivity.
    + exact (smaller (v :: fe) body).
    + exact (smaller (VFix fe body :: v :: fe) body).
  - change (hfPack Ty (hfRun Ty (S k) (stack env) (encode x)) = outcome (eval (S k) env (TmBox q x))).
    rewrite IHx. cbn [eval]. observe k env x; reflexivity.
  - change (hfUnpack Ty (hfRun Ty k) (stack env) (hfRun Ty (S k) (stack env) (encode x)) (encode body) =
            outcome (eval (S k) env (TmUnbox q x body))).
    rewrite IHx. cbn [eval]. observe k env x; try reflexivity.
    destruct v as [| |[|a xs]|v| |]; try reflexivity. exact (smaller (v :: env) body).
  - change (hfLocalValue Ty (hfRun Ty k) (stack env) (hfRun Ty (S k) (stack env) (encode x)) (encode body) =
            outcome (eval (S k) env (TmLet q x body))).
    rewrite IHx. cbn [eval]. observe k env x; try reflexivity. exact (smaller (v :: env) body).
Qed.

Definition from_pure_val_no_timeout : ltac:(let t := type of pure_val_no_timeout in exact t).
Proof.
  intros k env t H E. rewrite <- pure in H.
  pose proof (hfNoTimeout Ty k (stack env) (encode t) H) as law.
  rewrite evaluation, E in law. discriminate.
Qed.

Definition is_vector (a : Ty) : bool :=
  match a with TVec _ _ => true | _ => false end.

(* Project the only part of typing that a pure term needs to avoid faults.
   Conversion cannot turn a non-vector into a vector. *)
Lemma formed ic gamma u v t a (H : HasType ic gamma u v t a) :
  is_pure_val t = true -> forall vector, (vector = true -> is_vector a = true) ->
  hfFormed Ty vector (encode t) = true.
Proof.
  induction H; intro P; try discriminate; intros vector V.
  - destruct vector; [discriminate (V eq_refl) | reflexivity].
  - destruct vector; [discriminate (V eq_refl) | reflexivity].
  - reflexivity.
  - apply andb_prop in P as [Ph Pt].
    change (andb (hfFormed Ty false (encode hd)) (hfFormed Ty true (encode tl)) = true).
    rewrite (IHHasType1 Ph false), (IHHasType2 Pt true); auto; discriminate.
  - destruct vector; [discriminate (V eq_refl) | reflexivity].
  - destruct vector; [discriminate (V eq_refl) |]. apply (IHHasType P false). discriminate.
  - destruct vector; [discriminate (V eq_refl) | reflexivity].
  - apply (IHHasType P vector). intro E. specialize (V E).
    inversion H1; subst; exact V.
Qed.

Lemma pure_progress k gamma env u v t a :
  HasType 0 gamma u v t a -> is_pure_val t = true -> exists x, eval (S k) env t = EvalVal x.
Proof.
  intros H P.
  pose proof (hfProgress Ty (hfRun Ty k) (stack env) false (encode t)
               (formed _ _ _ _ _ _ H P false ltac:(discriminate))) as law.
  change (hfProduced Ty false (hfRun Ty (S k) (stack env) (encode t)) = true) in law.
  rewrite evaluation in law.
  destruct (eval (S k) env t); try discriminate. eauto.
Qed.

Definition from_seeded_fault_is_stuck_not_timeout :
    ltac:(let t := type of seeded_fault_is_stuck_not_timeout in exact t).
Proof.
  intros [|k] H. inversion H.
  pose proof (hfEmptyHead Ty k TNat) as law.
  change (hfRun Ty (S k) (stack []) (encode seeded_fault_term) = hfFault Ty tt) in law.
  rewrite evaluation in law.
  destruct (eval (S k) [] seeded_fault_term); try discriminate. split; discriminate || reflexivity.
Qed.

Section VectorWitness.
Variable checked_conversion : ltac:(let t := type of ty_convb_sound in exact t).

Definition from_vec_conv_head_witness : ltac:(let t := type of vec_conv_head_witness in exact t).
Proof.
  intro pair. split.
  - unfold pair. eapply HT_Conv with (A := TVec TNat (IAdd (INat 1) (IAdd (INat 1) (INat 0)))).
    + apply (HT_VCons 0 [] [] [] _ [] []); [constructor |].
      apply (HT_VCons 0 [] [] [] _ [] []); [constructor | exact (HT_VNil 0 [] TNat I)].
    + cbn. auto.
    + apply checked_conversion. reflexivity.
    + reflexivity.
  - pose proof (hfPairHead Ty TNat 10 20) as law.
    change (hfRun Ty 2 (stack []) (encode (TmVHead pair)) = hfDone Ty (hfScalar Ty 10)) in law.
    rewrite evaluation in law. destruct (eval 2 [] (TmVHead pair)) as [v | |]; try discriminate.
    destruct v as [n| |[|x xs]| | |]; try discriminate. now injection law as ->.
Qed.

End VectorWitness.

Definition from_divergent_loop_witness : ltac:(let t := type of divergent_loop_witness in exact t).
Proof.
  intros k loop. split.
  - unfold loop. apply (HT_App 0 [] [] [] _ [] [] _ 0 TNat TNat); [|constructor].
    apply (HT_Fix 0 [] 1 0 TNat TNat [] _ I I).
    apply (HT_App 0 _ [1; 0] [] _ [0; 0] [] _ 0 TNat TNat).
    + exact (HT_Var 0 [(1, 0, TFun 0 TNat TNat); (0, 0, TNat)] 0 1 0 (TFun 0 TNat TNat) eq_refl).
    + constructor.
  - pose proof (hfLoop Ty k TNat) as law.
    change (hfRun Ty k (stack []) (encode loop) = hfTimeout Ty tt) in law.
    rewrite evaluation in law. destruct (eval k [] loop); discriminate || reflexivity.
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

(* The [composed replay](../graded_replay.py) supplies the earlier laws.
   The general typed simulation still belongs to Rocq. *)
Section Binders.
Variable no_slots : ltac:(let t := type of ty_demand_0 in exact t).
Variable simulation : ltac:(let t := type of erasure_simulates_typed in exact t).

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
  cbn in Hlet. rewrite no_slots in Hlet.
  exact (simulation k [] [] [] [] [] [] _ B Hlet EHT_Nil ER_Nil (from_closed_unused_mask _)).
Qed.

Definition from_zero_demand_pure_binder_accounting :
    ltac:(let t := type of zero_demand_pure_binder_accounting in exact t).
Proof.
  intros k rhs body A B Hrhs Hpv Hun Hbd Hwf.
  assert (Hbd' : HasType 0 [(0, 0, A)] [0] (ty_demand 0 B) body B) by now rewrite no_slots.
  pose proof (from_zero_demand_pure_binder_erased (S k) rhs body A B Hrhs Hpv Hun Hbd' Hwf)
    as [Heq Hrel].
  split; [exact Heq |]. split; [| exact Hrel].
  destruct (pure_progress k [] [] [] [] rhs A Hrhs Hpv) as [vr Er].
  exists vr. split; [exact Er |]. cbn in Er |- *. now rewrite Er.
Qed.

End Binders.

End TermRenaming.
