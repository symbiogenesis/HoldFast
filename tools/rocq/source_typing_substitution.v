(* SPDX-License-Identifier: Apache-2.0 *)
(* Simultaneous substitution for [mixed terms](source_typing_mixed.v#expr).
   Natural substitutions enter annotations. Value substitutions never do.
   The synthesized type of a replacement may differ by conversion. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
Require Import source_typing_index source_typing source_typing_beta source_typing_mixed.
Import StableIndex SourceTyping SourceReduction Mixed ListNotations.

Module MixedReduction.

Lemma identity : forall A s, (forall i, s i = LocalVar i) -> subst s A = A.
Proof.
  assert (F : forall x s, (forall i, s i = LocalVar i) -> replace s x = x).
  { induction x; cbn; intros s H; try easy. rewrite (IHx1 _ H), (IHx2 _ H). reflexivity. }
  induction A; intros s H; cbn; try reflexivity.
  - rewrite (F _ _ H). reflexivity.
  - rewrite !(F _ _ H). reflexivity.
  - apply f_equal, IHA. intros [|i]; cbn; [|rewrite H]; reflexivity.
  - rewrite (IHA1 _ H), (IHA2 _ H). reflexivity.
  - apply f_equal, IHA. intros [|i]; cbn; [|rewrite H]; reflexivity.
Qed.

Lemma lift_exchange : forall A s, subst (up s) (lift A) = lift (subst s A).
Proof. intros. apply exchange. intro i. reflexivity. Qed.

Lemma after_exchange : forall A s, subst (up s) (after A) = after (subst (up s) A).
Proof.
  assert (F : forall x, replace next (replace shift x) = replace shift x).
  { induction x; cbn; try reflexivity. rewrite IHx1, IHx2. reflexivity. }
  intros. apply exchange. intros [|i]; [reflexivity|]. symmetry. apply F.
Qed.

Lemma scoped_sub : forall d e s, (forall i, i < d -> scoped e (s i)) ->
  forall x, scoped d x -> scoped e (replace s x).
Proof. intros. eapply replace_scoped; eassumption. Qed.

Lemma same_sub : forall env A B, same env A B -> forall s, same env (subst s A) (subst s B).
Proof.
  intros env A B E. induction E; intros s; cbn; constructor; eauto using replace_equiv.
Qed.

Lemma same_refl : forall env A, same env A A.
Proof. intros. apply same_exact. reflexivity. Qed.

Lemma same_trans : forall env A B C, same env A B -> same env B C -> same env A C.
Proof. intros. apply same_exact. rewrite same_exact in *. congruence. Qed.

Lemma same_sym : forall env A B, same env A B -> same env B A.
Proof. intros. apply same_exact. apply same_exact in H. easy. Qed.

Record action := {
  data : Type;
  lookup : data -> nat -> expr;
  under_index : data -> data;
  under_value : data -> data
}.

Fixpoint transform (a : action) (s : sub) (f : data a) (t : expr) : expr :=
  let here := transform a s f in
  let below := transform a (up s) (under_index a f) in
  let both := transform a (up s) (under_value a (under_index a f)) in
  match t with
  | Var i => lookup a f i
  | Fn A b => Fn (subst s A) (transform a s (under_value a f) b)
  | Call x y => Call (here x) (here y)
  | Bind b => Bind (below b)
  | Supply x n => Supply (here x) (replace s n)
  | Pair B x u => Pair (subst (up s) B) (replace s x) (here u)
  | Unpack C p b => Unpack (subst s C) (here p) (both b)
  | Rec x B z b => Rec (replace s x) (subst (up s) B) (here z) (both b)
  | Build x => Build (replace s x)
  | Extend u => Extend (here u)
  | Refl x => Refl (replace s x)
  | ZeroRight x => ZeroRight (replace s x)
  | Cast p u => Cast (here p) (here u)
  | Absurd p => Absurd (here p)
  | _ => t
  end.

Section Preservation.
Context (env : signature).

Definition has d g t A := exists B, derives env d g t B /\ same env B A.
Lemma exact_has : forall d g t A, derives env d g t A -> has d g t A.
Proof. intros. exists A. split; auto using same_refl. Qed.

Lemma convert : forall d g t A B, has d g t A -> same env A B -> has d g t B.
Proof.
  intros d g t A B [X [D E]] F. exists X. split; eauto using same_trans.
Qed.

Lemma general (a : action)
  (good : nat -> context -> sub -> data a -> context -> Prop)
  (variable : forall e g s f h i A, good e g s f h ->
    nth_error g i = Some A -> has e h (lookup a f i) (subst s A))
  (index_lift : forall e g s f h, good e g s f h ->
    good (S e) (raise g) (up s) (under_index a f) (raise h))
  (value_lift : forall e g s f h A B, good e g s f h ->
    same env B (subst s A) -> good e (A :: g) s (under_value a f) (B :: h)) :
  forall d g t A, derives env d g t A ->
  forall e h s f, (forall i, i < d -> scoped e (s i)) -> good e g s f h ->
  has e h (transform a s f t) (subst s A).
Proof.
  intros d g t A D. induction D; intros e h s f' Sx G; cbn [transform subst].
  - eapply variable; eassumption.
  - destruct (IHD _ _ _ _ Sx (value_lift _ _ _ _ _ A _ G (same_refl _ _))) as [X [D' E]].
    exists (Arrow (subst s A) X). split.
    + constructor; [eapply substitution; eassumption|assumption].
    + constructor; auto using same_refl.
  - destruct (IHD1 _ _ _ _ Sx G) as [X [D' E]].
    destruct (IHD2 _ _ _ _ Sx G) as [Y [D'' F]].
    inversion E; subst. eexists. split.
    + eapply DCall; [exact D'|exact D''|].
      eapply same_trans; [exact F|]. eapply same_trans; [apply same_sub; exact H|].
      apply same_sym. assumption.
    + assumption.
  - destruct (IHD _ _ _ _ (lift_scoped _ _ _ Sx) (index_lift _ _ _ _ _ G)) as [X [D' E]].
    exists (Pi X). split; constructor; assumption.
  - destruct (IHD _ _ _ _ Sx G) as [X [D' E]]. inversion E; subst.
    rewrite commute_inst. eexists. split.
    + eapply DSupply; [exact D'|eapply scoped_sub; eassumption].
    + apply same_sub. assumption.
  - destruct (IHD _ _ _ _ Sx G) as [X [D' E]].
    apply exact_has. eapply DPair.
    + eapply substitution; [eassumption|apply lift_scoped; exact Sx].
    + eapply scoped_sub; eassumption.
    + exact D'.
    + rewrite <- commute_inst. eapply same_trans; [exact E|apply same_sub; assumption].
  - destruct (IHD1 _ _ _ _ Sx G) as [X [D' E]]. inversion E; subst.
    match goal with EqB : same env _ (subst (up s) B) |- _ =>
      destruct (IHD2 _ _ _ _ (lift_scoped _ _ _ Sx)
         (value_lift _ _ _ _ _ B _ (index_lift _ _ _ _ _ G) EqB)) as [Y [D'' F]]
    end.
    apply exact_has. eapply DUnpack.
    + eapply substitution; eassumption.
    + exact D'.
    + exact D''.
    + rewrite <- lift_exchange. eapply same_trans; [exact F|apply same_sub; assumption].
  - destruct (IHD1 _ _ _ _ Sx G) as [X [D' E]].
    destruct (IHD2 _ _ _ _ (lift_scoped _ _ _ Sx)
      (value_lift _ _ _ _ _ B _ (index_lift _ _ _ _ _ G) (same_refl _ _))) as [Y [D'' F]].
    rewrite commute_inst. apply exact_has. eapply DRec.
    + eapply scoped_sub; eassumption.
    + eapply substitution; [eassumption|apply lift_scoped; exact Sx].
    + exact D'.
    + eapply same_trans; [exact E|]. pose proof (same_sub _ _ _ H1 s) as P.
      rewrite commute_inst in P. exact P.
    + exact D''.
    + rewrite <- after_exchange. eapply same_trans; [exact F|apply same_sub; assumption].
  - apply exact_has. constructor. eapply scoped_sub; eassumption.
  - destruct (IHD _ _ _ _ Sx G) as [X [D' E]]. inversion E; subst.
    eexists. split; [eapply DExtend; exact D'|]. constructor. apply conversion_exact.
    match goal with H : equivalent _ _ _ |- _ => apply conversion_exact in H end.
    cbn [norm replace succ]. congruence.
  - apply exact_has. constructor. eapply scoped_sub; eassumption.
  - apply exact_has. constructor. eapply scoped_sub; eassumption.
  - destruct (IHD1 _ _ _ _ Sx G) as [X [D' E]].
    destruct (IHD2 _ _ _ _ Sx G) as [Y [D'' F]]. inversion E; inversion F; subst.
    eexists. split; [eapply DCast; [exact D'|exact D''|]|constructor; assumption].
    pose proof (replace_equiv _ s _ _ H).
    repeat match goal with H : equivalent _ _ _ |- _ => apply conversion_exact in H end.
    apply conversion_exact. congruence.
  - destruct (IHD _ _ _ _ Sx G) as [X [D' E]]. inversion E; subst.
    pose proof (replace_equiv _ s _ _ H). pose proof (replace_equiv _ s _ _ H0).
    repeat match goal with H : equivalent _ _ _ |- _ => apply conversion_exact in H end.
    apply exact_has. eapply DAbsurd with (n := n); [exact D'| |];
      apply conversion_exact; cbn in *; congruence.
  - apply exact_has. constructor. assumption.
  - apply exact_has. constructor. assumption.
Qed.

Definition renaming : action :=
  {| data := nat -> nat;
     lookup := fun f i => Var (f i);
     under_index := fun f => f;
     under_value := fun f i => match i with 0 => 0 | S k => S (f k) end |}.

Definition aligned (_ : nat) (g : context) (s : sub) (f : nat -> nat) (h : context) :=
  forall i A, nth_error g i = Some A ->
  exists B, nth_error h (f i) = Some B /\ same env B (subst s A).

Theorem rename : forall d g t A, has d g t A ->
  forall e h s f, (forall i, i < d -> scoped e (s i)) -> aligned e g s f h ->
  has e h (transform renaming s f t) (subst s A).
Proof.
  intros d g t A [B [D E]] e h s f Sx G.
  eapply convert; [|apply same_sub; exact E].
  eapply (general renaming aligned); [| | |exact D|exact Sx|exact G].
  - intros e' g' s' f' h' i X R L. destruct (R _ _ L) as [Y [P Q]].
    exists Y. split; [apply DVar|]; assumption.
  - intros e' g' s' f' h' R i X L. unfold raise in *. rewrite nth_error_map in L.
    destruct (nth_error g' i) as [Y|] eqn:V; inversion L; subst.
    destruct (R _ _ V) as [Z [P Q]]. exists (lift Z). split.
    + rewrite nth_error_map. cbn. rewrite P. reflexivity.
    + rewrite lift_exchange. apply same_sub. assumption.
  - intros e' g' s' f' h' X Y R P [|i] Z L; cbn in *.
    + inversion L; subst. exists Y. easy.
    + eapply R. exact L.
Qed.

Definition replacement : action :=
  {| data := nat -> expr;
     lookup := fun f => f;
     under_index := fun f i => transform renaming shift (fun j => j) (f i);
     under_value := fun f i =>
       match i with 0 => Var 0 | S k => transform renaming LocalVar S (f k) end |}.

Definition matches e (g : context) (s : sub) (f : nat -> expr) h :=
  forall i A, nth_error g i = Some A -> has e h (f i) (subst s A).

Theorem substitution : forall d g t A, has d g t A ->
  forall e h s f, (forall i, i < d -> scoped e (s i)) -> matches e g s f h ->
  has e h (transform replacement s f t) (subst s A).
Proof.
  intros d g t A [B [D E]] e h s f Sx G.
  eapply convert; [|apply same_sub; exact E].
  eapply (general replacement matches); [| | |exact D|exact Sx|exact G].
  - intros e' g' s' f' h' i X R L. exact (R _ _ L).
  - intros e' g' s' f' h' R i X L. unfold raise in L. rewrite nth_error_map in L.
    destruct (nth_error g' i) as [Y|] eqn:V; inversion L; subst.
    rewrite lift_exchange. eapply rename; [exact (R _ _ V)|cbn; intros; lia|].
    intros j Z P. exists (lift Z). split; [|apply same_refl].
    unfold raise. rewrite nth_error_map, P. reflexivity.
  - intros e' g' s' f' h' X Y R P [|i] Z L.
    + inversion L; subst. exists Y. split; [apply DVar; reflexivity|exact P].
    + pose proof (rename _ _ _ _ (R i Z L) e' (Y :: h') LocalVar S) as W.
      rewrite identity in W by reflexivity. apply W.
      * cbn. auto.
      * intros j U J. exists U. rewrite identity by reflexivity. split; auto using same_refl.
Qed.

Definition open_value (u : expr) (i : nat) :=
  match i with 0 => u | S n => Var n end.

Lemma beta : forall d g t A B u, has d (A :: g) t B -> has d g u A ->
  has d g (transform replacement LocalVar (open_value u) t) B.
Proof.
  intros d g t A B u D U. pose proof (substitution _ _ _ _ D d g LocalVar (open_value u)) as F.
  rewrite identity in F by reflexivity. apply F; [cbn; auto|].
  intros [|i] C H; rewrite identity by reflexivity.
  - inversion H. subst. exact U.
  - apply exact_has, DVar. exact H.
Qed.

Lemma plug_lift : forall U x, inst (lift U) x = U.
Proof.
  intros. transitivity (subst LocalVar (subst LocalVar U)).
  - apply exchange. intro j. reflexivity.
  - rewrite !identity by reflexivity. reflexivity.
Qed.

Lemma open_index : forall d g t B x, scoped d x -> has (S d) (raise g) t B ->
  has d g (transform replacement (plug x) Var t) (inst B x).
Proof.
  intros d g t B x Sx D. eapply substitution; [exact D|intros [|i]; cbn; auto; lia|].
  intros i A H. unfold raise in H. rewrite nth_error_map in H.
  destruct (nth_error g i) as [U|] eqn:L; inversion H; subst.
  change (has d g (Var i) (inst (lift U) x)). rewrite plug_lift. apply exact_has, DVar. exact L.
Qed.

Definition unpack (x : ix) (u t : expr) := transform replacement (plug x) (open_value u) t.

Lemma open_both : forall d g t A B x u,
  scoped d x -> has d g u (inst A x) -> has (S d) (A :: raise g) t B ->
  has d g (unpack x u t) (inst B x).
Proof.
  intros d g t A B x u Sx U D. eapply substitution; [exact D|intros [|i]; cbn; auto; lia|].
  intros [|i] C H.
  - inversion H; subst. exact U.
  - change (nth_error (raise g) i = Some C) in H. unfold raise in H. rewrite nth_error_map in H.
    destruct (nth_error g i) as [Y|] eqn:L; inversion H; subst.
    change (has d g (Var i) (inst (lift Y) x)). rewrite plug_lift. apply exact_has, DVar. exact L.
Qed.

Lemma equivalent_inst : forall B x y, equivalent env x y -> same env (inst B x) (inst B y).
Proof.
  intros B a b E.
  assert (F : forall s f, (forall i, equivalent env (s i) (f i)) ->
          forall x, equivalent env (replace s x) (replace f x)).
  { intros s f H x. induction x; cbn [replace]; try apply H; apply conversion_exact; try reflexivity.
    apply conversion_exact in IHx1, IHx2. cbn [norm]. congruence. }
  assert (T : forall A s f, (forall i, equivalent env (s i) (f i)) -> same env (subst s A) (subst f A)).
  { induction A; intros s f H; cbn; constructor; eauto;
      first [apply F; assumption | apply IHA; intros [|i]; cbn [up]; [apply conversion_exact; reflexivity|apply replace_equiv, H]]. }
  apply T. intros [|i]; [exact E|apply conversion_exact; reflexivity].
Qed.

Lemma successor_motive : forall B n, same env (inst (after B) (K n)) (inst B (K (S n))).
Proof.
  intros B n.
  assert (P : inst (after B) (K n) = inst B (succ (K n))).
  { transitivity (subst (plug (succ (K n))) (subst LocalVar B)).
    - apply exchange. intros [|i]; reflexivity.
    - rewrite (identity B LocalVar) by reflexivity. reflexivity. }
  rewrite P. apply equivalent_inst, conversion_exact. reflexivity.
Qed.

Inductive redex : expr -> expr -> Prop :=
| ApplyFn : forall A b u, redex (Call (Fn A b) u) (transform replacement LocalVar (open_value u) b)
| ApplyIndex : forall b x, redex (Supply (Bind b) x) (transform replacement (plug x) Var b)
| OpenPack : forall C B x u b, redex (Unpack C (Pair B x u) b) (unpack x u b)
| Base : forall B z b, redex (Rec (K 0) B z b) z
| Step : forall B z b n, redex (Rec (K (S n)) B z b)
    (unpack (K n) (Rec (K n) B z b) b)
| CastRefl : forall x t, redex (Cast (Refl x) t) t.

Theorem preservation : forall d g t u A,
  redex t u -> typed env d g t A -> typed env d g u A.
Proof.
  intros d g t u A R [G [B [D E]]]. split; [assumption|]. eapply convert; [|exact E].
  destruct R; inversion D; subst.
  - match goal with H : derives _ _ _ (Fn _ _) _ |- _ => inversion H; subst end.
    eapply beta; [apply exact_has; eassumption|]. eexists. split; eassumption.
  - match goal with H : derives _ _ _ (Bind _) _ |- _ => inversion H; subst end.
    apply open_index; [assumption|apply exact_has; assumption].
  - match goal with H : derives _ _ _ (Pair _ _ _) _ |- _ => inversion H; subst end.
    rewrite <- (plug_lift B x). eapply open_both.
    + assumption.
    + eexists. split; eassumption.
    + eexists. split; eassumption.
  - eexists. split; eassumption.
  - eapply convert; [|apply successor_motive]. eapply open_both.
    + exact I.
    + apply exact_has. eapply DRec; [exact I| | | | |]; eassumption.
    + eexists. split; eassumption.
  - match goal with H : derives _ _ _ (Refl _) _ |- _ => inversion H; subst end.
    eexists. split; [eassumption|constructor; assumption].
Qed.

End Preservation.
End MixedReduction.
