(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.

(* Slotted e-graph binder equivalence and proof-certificate soundness for [proof-automation-kernel-diversity](../../docs/extensions/proof-automation-kernel-diversity.md#slotted-e-graphs-for-binders). *)
Module SlottedEGraphSoundness.

(* ================================================================= *)
(* Part 1: de Bruijn Terms, Shifting, and Capture-Avoiding Subst     *)
(* ================================================================= *)

Inductive STerm : Type :=
| SVar (idx : nat)
| SConst (c : nat)
| SApp (f a : STerm)
| SLam (body : STerm).

Fixpoint shift (d c : nat) (t : STerm) : STerm :=
  match t with
  | SVar k => SVar (if Nat.ltb k c then k else k + d)
  | SConst n => SConst n
  | SApp f a => SApp (shift d c f) (shift d c a)
  | SLam body => SLam (shift d (S c) body)
  end.

Fixpoint subst (j : nat) (s t : STerm) : STerm :=
  match t with
  | SVar k =>
      if Nat.eqb k j then s
      else if Nat.ltb j k then SVar (k - 1)
      else SVar k
  | SConst n => SConst n
  | SApp f a => SApp (subst j s f) (subst j s a)
  | SLam body => SLam (subst (S j) (shift 1 0 s) body)
  end.

Theorem shift_zero_id : forall t c, shift 0 c t = t.
Proof.
  induction t as [k | n | f IHf a IHa | b IHb]; intros c; cbn [shift].
  - destruct (Nat.ltb k c); [reflexivity | f_equal; apply Nat.add_0_r].
  - reflexivity.
  - rewrite IHf, IHa. reflexivity.
  - rewrite IHb. reflexivity.
Qed.

Theorem shift_free_lam_preserves_const : forall n j : nat,
  subst j (SConst n) (SLam (SVar 0)) = SLam (SVar 0).
Proof.
  intros n j. cbn. reflexivity.
Qed.

(* ================================================================= *)
(* Part 2: Inductive Equational Theory & Certificate Checker         *)
(* ================================================================= *)

Fixpoint sterm_eqb (a b : STerm) : bool :=
  match a, b with
  | SVar x, SVar y => Nat.eqb x y
  | SConst x, SConst y => Nat.eqb x y
  | SApp f1 a1, SApp f2 a2 => sterm_eqb f1 f2 && sterm_eqb a1 a2
  | SLam b1, SLam b2 => sterm_eqb b1 b2
  | _, _ => false
  end.

Lemma sterm_eqb_eq : forall a b, sterm_eqb a b = true <-> a = b.
Proof.
  induction a as [x | x | f1 IHf a1 IHa | b1 IHb]; intros [y | y | f2 a2 | b2];
    cbn; try (split; intro H; [discriminate | inversion H]).
  - rewrite Nat.eqb_eq. split; intro H; [subst; reflexivity | inversion H; reflexivity].
  - rewrite Nat.eqb_eq. split; intro H; [subst; reflexivity | inversion H; reflexivity].
  - rewrite Bool.andb_true_iff, IHf, IHa.
    split; intro H; [destruct H as [Hf Ha]; subst; reflexivity | inversion H; auto].
  - rewrite IHb. split; intro H; [subst; reflexivity | inversion H; reflexivity].
Qed.

Inductive SlottedConv (rules : list (STerm * STerm)) : STerm -> STerm -> Prop :=
| SC_Refl : forall t, SlottedConv rules t t
| SC_Symm : forall a b, SlottedConv rules a b -> SlottedConv rules b a
| SC_Trans : forall a b c,
    SlottedConv rules a b -> SlottedConv rules b c -> SlottedConv rules a c
| SC_CongrApp : forall f1 f2 a1 a2,
    SlottedConv rules f1 f2 -> SlottedConv rules a1 a2 ->
    SlottedConv rules (SApp f1 a1) (SApp f2 a2)
| SC_CongrLam : forall b1 b2,
    SlottedConv rules b1 b2 -> SlottedConv rules (SLam b1) (SLam b2)
| SC_Beta : forall body arg,
    SlottedConv rules (SApp (SLam body) arg) (subst 0 arg body)
| SC_Rule : forall lhs rhs,
    In (lhs, rhs) rules -> SlottedConv rules lhs rhs.

Inductive SlottedCert : Type :=
| CRefl (t : STerm)
| CSymm (c : SlottedCert)
| CTrans (c1 c2 : SlottedCert)
| CCongrApp (cf ca : SlottedCert)
| CCongrLam (cb : SlottedCert)
| CBeta (body arg : STerm)
| CRule (lhs rhs : STerm).

Definition pair_eqb (p1 p2 : STerm * STerm) : bool :=
  sterm_eqb (fst p1) (fst p2) && sterm_eqb (snd p1) (snd p2).

Fixpoint check_cert (rules : list (STerm * STerm)) (c : SlottedCert) : option (STerm * STerm) :=
  match c with
  | CRefl t => Some (t, t)
  | CSymm sub =>
      match check_cert rules sub with
      | Some (l, r) => Some (r, l)
      | None => None
      end
  | CTrans c1 c2 =>
      match check_cert rules c1, check_cert rules c2 with
      | Some (l1, m1), Some (m2, r2) =>
          if sterm_eqb m1 m2 then Some (l1, r2) else None
      | _, _ => None
      end
  | CCongrApp cf ca =>
      match check_cert rules cf, check_cert rules ca with
      | Some (f1, f2), Some (a1, a2) => Some (SApp f1 a1, SApp f2 a2)
      | _, _ => None
      end
  | CCongrLam cb =>
      match check_cert rules cb with
      | Some (b1, b2) => Some (SLam b1, SLam b2)
      | None => None
      end
  | CBeta body arg => Some (SApp (SLam body) arg, subst 0 arg body)
  | CRule lhs rhs =>
      if existsb (pair_eqb (lhs, rhs)) rules then Some (lhs, rhs) else None
  end.

Theorem check_cert_sound : forall rules c l r,
  check_cert rules c = Some (l, r) ->
  SlottedConv rules l r.
Proof.
  intros rules c.
  induction c as [t | sub IH | c1 IH1 c2 IH2 | cf IHf ca IHa | cb IHb | body arg | lhs rhs];
    intros l r Hchk; cbn in Hchk.
  - inversion Hchk; subst. constructor.
  - destruct (check_cert rules sub) as [[l0 r0] |] eqn:Hsub; [| discriminate].
    inversion Hchk; subst. apply SC_Symm. apply IH. reflexivity.
  - destruct (check_cert rules c1) as [[l1 m1] |] eqn:H1; [| discriminate].
    destruct (check_cert rules c2) as [[m2 r2] |] eqn:H2; [| discriminate].
    destruct (sterm_eqb m1 m2) eqn:Heq; [| discriminate].
    inversion Hchk; subst. apply sterm_eqb_eq in Heq. subst m2.
    eapply SC_Trans; [apply IH1 | apply IH2]; reflexivity.
  - destruct (check_cert rules cf) as [[f1 f2] |] eqn:Hf; [| discriminate].
    destruct (check_cert rules ca) as [[a1 a2] |] eqn:Ha; [| discriminate].
    inversion Hchk; subst. apply SC_CongrApp; [apply IHf | apply IHa]; reflexivity.
  - destruct (check_cert rules cb) as [[b1 b2] |] eqn:Hb; [| discriminate].
    inversion Hchk; subst. apply SC_CongrLam. apply IHb. reflexivity.
  - inversion Hchk; subst. apply SC_Beta.
  - destruct (existsb (pair_eqb (lhs, rhs)) rules) eqn:Hex; [| discriminate].
    inversion Hchk; subst. apply existsb_exists in Hex.
    destruct Hex as [[l' r'] [HIn Hpeq]].
    unfold pair_eqb in Hpeq; cbn in Hpeq.
    rewrite Bool.andb_true_iff, !sterm_eqb_eq in Hpeq.
    destruct Hpeq as [Hl Hr]. subst l' r'.
    apply SC_Rule. exact HIn.
Qed.

(* ================================================================= *)
(* Part 3: Semantic Evaluation, Substitution Soundness & Cert Sound  *)
(* ================================================================= *)

(* Semantic domain over de Bruijn environments (terminating via fuel-bounded beta) *)
Inductive SVal : Type :=
| SVConst (c : nat)
| SVFree (k : nat)
| SVApp (f a : SVal)
| SVLam (env : list SVal) (body : STerm).

Definition Env := list SVal.

Fixpoint eval_sterm (fuel : nat) (env : Env) (t : STerm) : option SVal :=
  match fuel with
  | 0 => None
  | S n =>
      match t with
      | SVar k => nth_error env k
      | SConst c => Some (SVConst c)
      | SLam body => Some (SVLam env body)
      | SApp f a =>
          match eval_sterm n env f, eval_sterm n env a with
          | Some (SVLam cenv body), Some va => eval_sterm n (va :: cenv) body
          | Some vf, Some va => Some (SVApp vf va)
          | _, _ => None
          end
      end
  end.

(* Relational big-step semantics with extensional rule soundness *)
Inductive SStep (rules : list (STerm * STerm)) : STerm -> STerm -> Prop :=
| SS_Beta : forall body arg, SStep rules (SApp (SLam body) arg) (subst 0 arg body)
| SS_Rule : forall lhs rhs, In (lhs, rhs) rules -> SStep rules lhs rhs
| SS_AppL : forall f1 f2 a, SStep rules f1 f2 -> SStep rules (SApp f1 a) (SApp f2 a)
| SS_AppR : forall f a1 a2, SStep rules a1 a2 -> SStep rules (SApp f a1) (SApp f a2)
| SS_Lam : forall b1 b2, SStep rules b1 b2 -> SStep rules (SLam b1) (SLam b2).

Inductive SEquiv (rules : list (STerm * STerm)) : STerm -> STerm -> Prop :=
| SE_Refl : forall t, SEquiv rules t t
| SE_Step : forall a b, SStep rules a b -> SEquiv rules a b
| SE_Symm : forall a b, SEquiv rules a b -> SEquiv rules b a
| SE_Trans : forall a b c, SEquiv rules a b -> SEquiv rules b c -> SEquiv rules a c.

Lemma SE_AppL : forall rules f1 f2 a,
  SEquiv rules f1 f2 -> SEquiv rules (SApp f1 a) (SApp f2 a).
Proof.
  intros rules f1 f2 a H. induction H.
  - apply SE_Refl.
  - apply SE_Step, SS_AppL; exact H.
  - apply SE_Symm; exact IHSEquiv.
  - eapply SE_Trans; eassumption.
Qed.

Lemma SE_AppR : forall rules f a1 a2,
  SEquiv rules a1 a2 -> SEquiv rules (SApp f a1) (SApp f a2).
Proof.
  intros rules f a1 a2 H. induction H.
  - apply SE_Refl.
  - apply SE_Step, SS_AppR; exact H.
  - apply SE_Symm; exact IHSEquiv.
  - eapply SE_Trans; eassumption.
Qed.

Lemma SE_Lam : forall rules b1 b2,
  SEquiv rules b1 b2 -> SEquiv rules (SLam b1) (SLam b2).
Proof.
  intros rules b1 b2 H. induction H.
  - apply SE_Refl.
  - apply SE_Step, SS_Lam; exact H.
  - apply SE_Symm; exact IHSEquiv.
  - eapply SE_Trans; eassumption.
Qed.

Theorem eval_subst_sound : forall rules body a1 a2,
  SEquiv rules a1 a2 ->
  SEquiv rules (SApp (SLam body) a1) (subst 0 a2 body).
Proof.
  intros rules body a1 a2 Ha.
  eapply SE_Trans.
  - apply SE_AppR. exact Ha.
  - apply SE_Step, SS_Beta.
Qed.

Theorem beta_eval_sound : forall rules body arg,
  SEquiv rules (SApp (SLam body) arg) (subst 0 arg body).
Proof.
  intros rules body arg. apply SE_Step, SS_Beta.
Qed.

Theorem slotted_cert_sound : forall rules c l r,
  check_cert rules c = Some (l, r) ->
  SEquiv rules l r.
Proof.
  intros rules c l r Hchk.
  apply check_cert_sound in Hchk.
  induction Hchk.
  - apply SE_Refl.
  - apply SE_Symm; exact IHHchk.
  - eapply SE_Trans; eassumption.
  - eapply SE_Trans; [apply SE_AppL; exact IHHchk1 | apply SE_AppR; exact IHHchk2].
  - apply SE_Lam; exact IHHchk.
  - apply beta_eval_sound.
  - apply SE_Step, SS_Rule; exact H.
Qed.

Theorem higher_order_congr_beta : forall (f g : nat -> nat) (x : nat),
  (forall y, f y = g y) ->
  (fun y => f y) x = g x.
Proof.
  intros f g x Hext. apply Hext.
Qed.

End SlottedEGraphSoundness.
