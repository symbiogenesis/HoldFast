(* SPDX-License-Identifier: Apache-2.0 *)
From Corelib Require Import Init.Datatypes.
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import graded_pure graded_domains.
Import ListNotations GradedDomains.

Module GradedDomainExprs.

(* Symbolic Grade Expressions and Normalization over Arbitrary Domains *)

Inductive GradeExpr (D : Domain) : Type :=
| GLit (q : grade D)
| GVar (x : nat)
| GAdd (e1 e2 : GradeExpr D)
| GMul (e1 e2 : GradeExpr D).

Arguments GLit {D} q.
Arguments GVar {D} x.
Arguments GAdd {D} e1 e2.
Arguments GMul {D} e1 e2.

Fixpoint eval_gexpr {D : Domain} (rho : nat -> grade D) (e : GradeExpr D) : grade D :=
  match e with
  | GLit q => q
  | GVar x => rho x
  | GAdd e1 e2 => add (eval_gexpr rho e1) (eval_gexpr rho e2)
  | GMul e1 e2 => mul (eval_gexpr rho e1) (eval_gexpr rho e2)
  end.

Definition gexpr_eq {D : Domain} (e1 e2 : GradeExpr D) : Prop :=
  forall rho, eval_gexpr rho e1 = eval_gexpr rho e2.

Definition gexpr_allows {D : Domain} (e1 e2 : GradeExpr D) : Prop :=
  forall rho, allows (eval_gexpr rho e1) (eval_gexpr rho e2).

Definition gvars := list nat.

Fixpoint eval_gvars {D : Domain} (rho : nat -> grade D) (vs : gvars) : grade D :=
  match vs with
  | [] => one
  | x :: rest => mul (rho x) (eval_gvars rho rest)
  end.

Fixpoint insert_gvar (x : nat) (xs : gvars) : gvars :=
  match xs with
  | [] => [x]
  | y :: rest => if Nat.leb x y then x :: xs else y :: insert_gvar x rest
  end.

Lemma eval_gvars_insert : forall (D : Domain) rho x xs,
  eval_gvars (D := D) rho (insert_gvar x xs) = mul (rho x) (eval_gvars rho xs).
Proof.
  intros D rho x xs. induction xs as [| y rest IH]; cbn.
  - reflexivity.
  - destruct (Nat.leb x y); cbn; [reflexivity |].
    rewrite IH, mul_assoc, (mul_comm D (rho y) (rho x)), <- mul_assoc. reflexivity.
Qed.

Fixpoint mul_gvars (xs ys : gvars) : gvars :=
  match xs with
  | [] => ys
  | x :: rest => insert_gvar x (mul_gvars rest ys)
  end.

Lemma eval_gvars_mul : forall (D : Domain) rho xs ys,
  eval_gvars (D := D) rho (mul_gvars xs ys) = mul (eval_gvars rho xs) (eval_gvars rho ys).
Proof.
  intros D rho xs ys. induction xs as [| x rest IH]; cbn.
  - symmetry. apply mul_one.
  - rewrite eval_gvars_insert, IH, <- mul_assoc. reflexivity.
Qed.

Fixpoint gvars_cmp (xs ys : gvars) : comparison :=
  match xs, ys with
  | [], [] => Eq
  | [], _ :: _ => Lt
  | _ :: _, [] => Gt
  | x :: xs', y :: ys' =>
      match Nat.compare x y with
      | Lt => Lt
      | Gt => Gt
      | Eq => gvars_cmp xs' ys'
      end
  end.

Lemma gvars_cmp_eq : forall xs ys,
  gvars_cmp xs ys = Eq -> xs = ys.
Proof.
  induction xs as [| x xs' IH]; destruct ys as [| y ys']; cbn; intro H; try discriminate.
  - reflexivity.
  - destruct (Nat.compare x y) eqn:Ec; try discriminate.
    apply Nat.compare_eq in Ec. subst y. f_equal. apply IH; exact H.
Qed.

Definition gpoly (D : Domain) := list (grade D * gvars).

Fixpoint eval_gpoly {D : Domain} (rho : nat -> grade D) (p : gpoly D) : grade D :=
  match p with
  | [] => zero
  | (c, vs) :: rest => add (mul c (eval_gvars rho vs)) (eval_gpoly rho rest)
  end.

Fixpoint insert_gterm {D : Domain} (c : grade D) (vs : gvars) (p : gpoly D) : gpoly D :=
  match p with
  | [] => [(c, vs)]
  | (c', vs') :: rest =>
      match gvars_cmp vs vs' with
      | Lt => (c, vs) :: p
      | Eq => (add c c', vs') :: rest
      | Gt => (c', vs') :: insert_gterm c vs rest
      end
  end.

Lemma eval_gpoly_insert_term : forall (D : Domain) rho c vs (p : gpoly D),
  eval_gpoly rho (insert_gterm c vs p) = add (mul c (eval_gvars rho vs)) (eval_gpoly rho p).
Proof.
  intros D rho c vs p. induction p as [| [c' vs'] rest IH]; cbn.
  - reflexivity.
  - destruct (gvars_cmp vs vs') eqn:Hcmp; cbn.
    + apply gvars_cmp_eq in Hcmp. subst vs'.
      rewrite mul_add_r, <- add_assoc. reflexivity.
    + reflexivity.
    + rewrite IH, add_assoc,
              (add_comm D (mul c' (eval_gvars rho vs')) (mul c (eval_gvars rho vs))),
              <- add_assoc.
      reflexivity.
Qed.

Fixpoint add_gpoly {D : Domain} (p1 p2 : gpoly D) : gpoly D :=
  match p1 with
  | [] => p2
  | (c, vs) :: rest => insert_gterm c vs (add_gpoly rest p2)
  end.

Lemma eval_gpoly_add : forall (D : Domain) rho (p1 p2 : gpoly D),
  eval_gpoly rho (add_gpoly p1 p2) = add (eval_gpoly rho p1) (eval_gpoly rho p2).
Proof.
  intros D rho p1 p2. induction p1 as [| [c vs] rest IH]; cbn.
  - symmetry. apply add_zero.
  - rewrite eval_gpoly_insert_term, IH, <- add_assoc. reflexivity.
Qed.

Fixpoint scale_gterm {D : Domain} (c : grade D) (vs : gvars) (p : gpoly D) : gpoly D :=
  match p with
  | [] => []
  | (c', vs') :: rest =>
      insert_gterm (mul c c') (mul_gvars vs vs') (scale_gterm c vs rest)
  end.

Lemma eval_gpoly_scale_term : forall (D : Domain) rho c vs (p : gpoly D),
  eval_gpoly rho (scale_gterm c vs p) = mul (mul c (eval_gvars rho vs)) (eval_gpoly rho p).
Proof.
  intros D rho c vs p. induction p as [| [c' vs'] rest IH]; cbn.
  - symmetry. apply mul_zero_r.
  - rewrite eval_gpoly_insert_term, eval_gvars_mul, IH, mul_add.
    f_equal.
    rewrite <- !mul_assoc. f_equal.
    rewrite !mul_assoc, (mul_comm D c' (eval_gvars rho vs)), <- !mul_assoc. reflexivity.
Qed.

Fixpoint mul_gpoly {D : Domain} (p1 p2 : gpoly D) : gpoly D :=
  match p1 with
  | [] => []
  | (c, vs) :: rest => add_gpoly (scale_gterm c vs p2) (mul_gpoly rest p2)
  end.

Lemma eval_gpoly_mul : forall (D : Domain) rho (p1 p2 : gpoly D),
  eval_gpoly rho (mul_gpoly p1 p2) = mul (eval_gpoly rho p1) (eval_gpoly rho p2).
Proof.
  intros D rho p1 p2. induction p1 as [| [c vs] rest IH]; cbn.
  - symmetry. apply mul_zero.
  - rewrite eval_gpoly_add, eval_gpoly_scale_term, IH, mul_add_r. reflexivity.
Qed.

Fixpoint normalize_gexpr {D : Domain} (e : GradeExpr D) : gpoly D :=
  match e with
  | GLit q => [(q, [])]
  | GVar x => [(one, [x])]
  | GAdd e1 e2 => add_gpoly (normalize_gexpr e1) (normalize_gexpr e2)
  | GMul e1 e2 => mul_gpoly (normalize_gexpr e1) (normalize_gexpr e2)
  end.

Theorem normalize_gexpr_sound : forall (D : Domain) rho (e : GradeExpr D),
  eval_gpoly rho (normalize_gexpr e) = eval_gexpr rho e.
Proof.
  intros D rho e. induction e; cbn.
  - rewrite mul_one_r, add_zero_r. reflexivity.
  - rewrite !mul_one_r, mul_one, add_zero_r. reflexivity.
  - rewrite eval_gpoly_add, IHe1, IHe2. reflexivity.
  - rewrite eval_gpoly_mul, IHe1, IHe2. reflexivity.
Qed.

Fixpoint gpoly_allowsb_empty {D : Domain} (p2 : gpoly D) : bool :=
  match p2 with
  | [] => true
  | (c2, _) :: r2 => allowsb zero c2 && gpoly_allowsb_empty r2
  end.

Fixpoint gpoly_allowsb {D : Domain} (p1 p2 : gpoly D) : bool :=
  match p1 with
  | [] => gpoly_allowsb_empty p2
  | (c1, vs1) :: r1 =>
      (fix step_right (p2 : gpoly D) : bool :=
        match p2 with
        | [] => allowsb c1 zero && gpoly_allowsb r1 []
        | (c2, vs2) :: r2 =>
            match gvars_cmp vs1 vs2 with
            | Eq => allowsb c1 c2 && gpoly_allowsb r1 r2
            | Lt => allowsb c1 zero && gpoly_allowsb r1 p2
            | Gt => allowsb zero c2 && step_right r2
            end
        end) p2
  end.

Lemma allows_zero_gpoly_right : forall (D : Domain) (p : gpoly D),
  gpoly_allowsb_empty p = true ->
  forall rho, allows zero (eval_gpoly rho p).
Proof.
  intros D p. induction p as [| [c vs] rest IH]; intros H rho; cbn in *.
  - apply allows_refl.
  - apply andb_true_iff in H as [Hc Hr].
    destruct (allows_reflect D zero c); [| discriminate].
    rewrite <- (add_zero D zero).
    apply add_monotone; [| apply IH; exact Hr].
    rewrite <- (mul_zero D (eval_gvars rho vs)).
    apply mul_monotone; [assumption | apply allows_refl].
Qed.

Lemma allows_gpoly_zero_left : forall (D : Domain) (p : gpoly D),
  gpoly_allowsb p [] = true ->
  forall rho, allows (eval_gpoly rho p) zero.
Proof.
  intros D p. induction p as [| [c vs] rest IH]; intros H rho; cbn in *.
  - apply allows_refl.
  - apply andb_true_iff in H as [Hc Hr].
    destruct (allows_reflect D c zero); [| discriminate].
    rewrite <- (add_zero D zero).
    apply add_monotone; [| apply IH; exact Hr].
    rewrite <- (mul_zero D (eval_gvars rho vs)).
    apply mul_monotone; [assumption | apply allows_refl].
Qed.

Lemma gpoly_allows_sound : forall (D : Domain) (p1 p2 : gpoly D),
  gpoly_allowsb p1 p2 = true ->
  forall rho, allows (eval_gpoly rho p1) (eval_gpoly rho p2).
Proof.
  intros D p1. induction p1 as [| [c1 vs1] r1 IH1]; intros p2 H rho.
  - apply allows_zero_gpoly_right; exact H.
  - revert H. induction p2 as [| [c2 vs2] r2 IH2]; intros H.
    + apply allows_gpoly_zero_left; exact H.
    + change (
        match gvars_cmp vs1 vs2 with
        | Eq => allowsb c1 c2 && gpoly_allowsb r1 r2
        | Lt => allowsb c1 zero && gpoly_allowsb r1 ((c2, vs2) :: r2)
        | Gt => allowsb zero c2 && gpoly_allowsb ((c1, vs1) :: r1) r2
        end = true) in H.
      destruct (gvars_cmp vs1 vs2) eqn:Hcmp.
      * apply gvars_cmp_eq in Hcmp. subst vs1.
        apply andb_true_iff in H as [Hc Hr].
        destruct (allows_reflect D c1 c2); [| discriminate].
        cbn. apply add_monotone; [| apply IH1; exact Hr].
        apply mul_monotone; [assumption | apply allows_refl].
      * apply andb_true_iff in H as [Hc Hr].
        destruct (allows_reflect D c1 zero); [| discriminate].
        cbn [eval_gpoly].
        rewrite <- (add_zero D (add (mul c2 (eval_gvars rho vs2)) (eval_gpoly rho r2))).
        apply add_monotone; [| exact (IH1 ((c2, vs2) :: r2) Hr rho)].
        rewrite <- (mul_zero D (eval_gvars rho vs1)).
        apply mul_monotone; [assumption | apply allows_refl].
      * apply andb_true_iff in H as [Hc Hr].
        destruct (allows_reflect D zero c2); [| discriminate].
        cbn [eval_gpoly].
        rewrite <- (add_zero D (add (mul c1 (eval_gvars rho vs1)) (eval_gpoly rho r1))).
        apply add_monotone; [| exact (IH2 Hr)].
        rewrite <- (mul_zero D (eval_gvars rho vs2)).
        apply mul_monotone; [assumption | apply allows_refl].
Qed.

Definition gexpr_allowsb {D : Domain} (e1 e2 : GradeExpr D) : bool :=
  gpoly_allowsb (normalize_gexpr e1) (normalize_gexpr e2).

Theorem gexpr_allows_sound : forall (D : Domain) (e1 e2 : GradeExpr D),
  gexpr_allowsb e1 e2 = true -> gexpr_allows e1 e2.
Proof.
  intros D e1 e2 H rho. unfold gexpr_allowsb in H.
  rewrite <- !normalize_gexpr_sound. apply gpoly_allows_sound; exact H.
Qed.

Inductive BoundExpr : Type :=
| BoundPoly (expr : GradeExpr NatBound)
| BoundAdd (left right : BoundExpr)
| BoundMul (left right : BoundExpr)
| BoundMax (left right : BoundExpr).

Fixpoint eval_bound_expr (rho : nat -> nat) (expr : BoundExpr) : nat :=
  match expr with
  | BoundPoly p => eval_gexpr (D := NatBound) rho p
  | BoundAdd l r => eval_bound_expr rho l + eval_bound_expr rho r
  | BoundMul l r => eval_bound_expr rho l * eval_bound_expr rho r
  | BoundMax l r => Nat.max (eval_bound_expr rho l) (eval_bound_expr rho r)
  end.

Lemma eval_nat_gexpr_monotone : forall (rho sigma : nat -> nat),
  (forall n, rho n <= sigma n) -> forall expr : GradeExpr NatBound,
  eval_gexpr (D := NatBound) rho expr <= eval_gexpr (D := NatBound) sigma expr.
Proof.
  intros rho sigma H expr. induction expr; cbn.
  - apply Nat.le_refl.
  - apply H.
  - apply Nat.add_le_mono; assumption.
  - apply Nat.mul_le_mono; assumption.
Qed.

Lemma eval_bound_expr_monotone : forall rho sigma,
  (forall n, rho n <= sigma n) -> forall expr,
  eval_bound_expr rho expr <= eval_bound_expr sigma expr.
Proof.
  intros rho sigma H expr. induction expr; cbn.
  - now apply eval_nat_gexpr_monotone.
  - apply Nat.add_le_mono; assumption.
  - apply Nat.mul_le_mono; assumption.
  - apply Nat.max_le_compat; assumption.
Qed.

Definition bound_expr_positiveb (expr : BoundExpr) : bool :=
  Nat.ltb 0 (eval_bound_expr (fun _ => 0) expr).

Theorem bound_expr_positive_sound : forall expr,
  bound_expr_positiveb expr = true -> forall rho, 0 < eval_bound_expr rho expr.
Proof.
  intros expr H rho. unfold bound_expr_positiveb in H. apply Nat.ltb_lt in H.
  eapply Nat.lt_le_trans; [exact H |].
  apply eval_bound_expr_monotone. intro n. apply Nat.le_0_l.
Qed.

Fixpoint bound_alternatives (expr : BoundExpr) : list (GradeExpr NatBound) :=
  match expr with
  | BoundPoly p => [p]
  | BoundAdd l r =>
      let rhs := bound_alternatives r in
      flat_map (fun p => map (GAdd p) rhs) (bound_alternatives l)
  | BoundMul l r =>
      let rhs := bound_alternatives r in
      flat_map (fun p => map (GMul p) rhs) (bound_alternatives l)
  | BoundMax l r => bound_alternatives l ++ bound_alternatives r
  end.

Lemma bound_alternative_le : forall rho expr p,
  In p (bound_alternatives expr) -> eval_gexpr (D := NatBound) rho p <= eval_bound_expr rho expr.
Proof.
  intros rho expr. induction expr as [poly | l IHl r IHr | l IHl r IHr | l IHl r IHr]; cbn.
  - intros p [<- | []]. apply Nat.le_refl.
  - intros p H. apply in_flat_map in H as [pl [Hl H]].
    apply in_map_iff in H as [pr [<- Hr]].
    change (eval_gexpr (D := NatBound) rho pl + eval_gexpr (D := NatBound) rho pr <=
            eval_bound_expr rho l + eval_bound_expr rho r).
    apply Nat.add_le_mono; eauto.
  - intros p H. apply in_flat_map in H as [pl [Hl H]].
    apply in_map_iff in H as [pr [<- Hr]].
    change (eval_gexpr (D := NatBound) rho pl * eval_gexpr (D := NatBound) rho pr <=
            eval_bound_expr rho l * eval_bound_expr rho r).
    apply Nat.mul_le_mono; eauto.
  - intros p H. apply in_app_iff in H as [Hl | Hr].
    + exact (Nat.le_trans _ _ _ (IHl p Hl) (Nat.le_max_l _ _)).
    + exact (Nat.le_trans _ _ _ (IHr p Hr) (Nat.le_max_r _ _)).
Qed.

Lemma bound_alternative_attained : forall rho expr,
  exists p, In p (bound_alternatives expr) /\ eval_gexpr (D := NatBound) rho p = eval_bound_expr rho expr.
Proof.
  intros rho expr. induction expr as [poly | l IHl r IHr | l IHl r IHr | l IHl r IHr]; cbn.
  - exists poly. auto.
  - destruct IHl as [pl [Hl El]], IHr as [pr [Hr Er]].
    exists (GAdd pl pr). split.
    + apply in_flat_map. exists pl. split; [exact Hl | now apply in_map].
    + change (eval_gexpr (D := NatBound) rho pl + eval_gexpr (D := NatBound) rho pr =
              eval_bound_expr rho l + eval_bound_expr rho r).
      now rewrite El, Er.
  - destruct IHl as [pl [Hl El]], IHr as [pr [Hr Er]].
    exists (GMul pl pr). split.
    + apply in_flat_map. exists pl. split; [exact Hl | now apply in_map].
    + change (eval_gexpr (D := NatBound) rho pl * eval_gexpr (D := NatBound) rho pr =
              eval_bound_expr rho l * eval_bound_expr rho r).
      now rewrite El, Er.
  - destruct (Nat.le_ge_cases (eval_bound_expr rho l) (eval_bound_expr rho r)) as [H | H].
    + destruct IHr as [p [Hp Ep]]. exists p. rewrite Nat.max_r by exact H.
      split; [apply in_app_iff; now right | exact Ep].
    + destruct IHl as [p [Hp Ep]]. exists p. rewrite Nat.max_l by exact H.
      split; [apply in_app_iff; now left | exact Ep].
Qed.

Definition bound_expr_allowsb (demand allowance : BoundExpr) : bool :=
  let allowances := bound_alternatives allowance in
  forallb (fun p => existsb (gexpr_allowsb p) allowances) (bound_alternatives demand).

Theorem bound_expr_allows_sound : forall demand allowance,
  bound_expr_allowsb demand allowance = true ->
  forall rho, eval_bound_expr rho demand <= eval_bound_expr rho allowance.
Proof.
  intros demand allowance H rho. unfold bound_expr_allowsb in H.
  destruct (bound_alternative_attained rho demand) as [p [Hp Ep]]. rewrite <- Ep.
  apply forallb_forall with (x := p) in H; [| exact Hp].
  apply existsb_exists in H as [q [Hq Hpq]].
  eapply Nat.le_trans; [exact (gexpr_allows_sound _ _ _ Hpq rho) | now apply bound_alternative_le].
Qed.

Fixpoint gvars_eqb (xs ys : gvars) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => Nat.eqb x y && gvars_eqb xs' ys'
  | _, _ => false
  end.

Lemma gvars_eqb_sound : forall xs ys, gvars_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [| x xs' IH]; destruct ys as [| y ys']; cbn; intro H; try discriminate.
  - reflexivity.
  - apply andb_true_iff in H as [Hxy Hrest]. apply Nat.eqb_eq in Hxy. subst y.
    f_equal. apply IH; exact Hrest.
Qed.

Fixpoint gpoly_eqb {D : JoinDomain} (p1 p2 : gpoly D) : bool :=
  match p1, p2 with
  | [], [] => true
  | (c1, vs1) :: r1, (c2, vs2) :: r2 =>
      grade_eqb c1 c2 && gvars_eqb vs1 vs2 && gpoly_eqb r1 r2
  | _, _ => false
  end.

Lemma gpoly_eqb_sound : forall (D : JoinDomain) (p1 p2 : gpoly D),
  gpoly_eqb p1 p2 = true -> p1 = p2.
Proof.
  intros D p1. induction p1 as [| [c1 vs1] r1 IH]; destruct p2 as [| [c2 vs2] r2];
    cbn; intro H; try discriminate.
  - reflexivity.
  - apply andb_true_iff in H as [Hhead Hrest].
    apply andb_true_iff in Hhead as [Hc Hvs].
    destruct (grade_eqb_spec D c1 c2); [| discriminate].
    apply gvars_eqb_sound in Hvs. subst.
    f_equal. apply IH; exact Hrest.
Qed.

Definition gexpr_eqb {D : JoinDomain} (e1 e2 : GradeExpr D) : bool :=
  gpoly_eqb (normalize_gexpr e1) (normalize_gexpr e2).

Theorem gexpr_eqb_sound : forall (D : JoinDomain) (e1 e2 : GradeExpr D),
  gexpr_eqb e1 e2 = true -> gexpr_eq e1 e2.
Proof.
  intros D e1 e2 H rho. unfold gexpr_eqb in H.
  apply gpoly_eqb_sound in H.
  rewrite <- !normalize_gexpr_sound, H. reflexivity.
Qed.

Theorem gexpr_semiring_laws :
  forall (D : Domain) (q r s : GradeExpr D),
    gexpr_eq (GAdd q r) (GAdd r q) /\
    gexpr_eq (GAdd (GAdd q r) s) (GAdd q (GAdd r s)) /\
    gexpr_eq (GMul (GAdd q r) s) (GMul s (GAdd q r)) /\
    gexpr_eq (GMul (GMul q r) s) (GMul q (GMul r s)) /\
    gexpr_eq (GMul q (GAdd r s)) (GAdd (GMul q r) (GMul q s)) /\
    gexpr_eq (GMul (GLit zero) q) (GLit zero) /\
    gexpr_eq (GMul (GLit one) q) q /\
    gexpr_eq (GAdd (GLit zero) q) q.
Proof.
  intros D q r s. repeat split; intro rho; cbn.
  - apply add_comm.
  - symmetry. apply add_assoc.
  - apply mul_comm.
  - symmetry. apply mul_assoc.
  - apply mul_add.
  - apply mul_zero.
  - apply mul_one.
  - apply add_zero.
Qed.

Lemma gexpr_allows_refl : forall (D : Domain) (e : GradeExpr D),
  gexpr_allows e e.
Proof. intros D e rho. apply allows_refl. Qed.

Lemma gexpr_allows_trans : forall (D : Domain) (e1 e2 e3 : GradeExpr D),
  gexpr_allows e1 e2 -> gexpr_allows e2 e3 -> gexpr_allows e1 e3.
Proof. intros D e1 e2 e3 H12 H23 rho. eapply allows_trans; [apply H12 | apply H23]. Qed.

Lemma gexpr_allows_add_compat : forall (D : Domain) (a1 a2 b1 b2 : GradeExpr D),
  gexpr_allows a1 a2 -> gexpr_allows b1 b2 -> gexpr_allows (GAdd a1 b1) (GAdd a2 b2).
Proof. intros D a1 a2 b1 b2 Ha Hb rho. cbn. apply add_monotone; [apply Ha | apply Hb]. Qed.

Lemma gexpr_allows_mul_compat : forall (D : Domain) (a1 a2 b1 b2 : GradeExpr D),
  gexpr_allows a1 a2 -> gexpr_allows b1 b2 -> gexpr_allows (GMul a1 b1) (GMul a2 b2).
Proof. intros D a1 a2 b1 b2 Ha Hb rho. cbn. apply mul_monotone; [apply Ha | apply Hb]. Qed.

(* Finite-carrier modal nonzero checkers and soundness theorems *)

Definition gexpr_nonzero_presenceb (e : GradeExpr Presence) : bool :=
  eval_gexpr (D := Presence) (fun _ => false) e.

Lemma presence_eval_monotone : forall rho (e : GradeExpr Presence),
  presence_le (eval_gexpr (D := Presence) (fun _ => false) e) (eval_gexpr (D := Presence) rho e).
Proof.
  intros rho e. induction e; cbn.
  - apply (allows_refl Presence).
  - intro H. discriminate.
  - apply (add_monotone Presence); assumption.
  - apply (mul_monotone Presence); assumption.
Qed.

Theorem gexpr_nonzero_presence_sound : forall e,
  gexpr_nonzero_presenceb e = true ->
  forall rho, eval_gexpr (D := Presence) rho e <> false.
Proof.
  intros e H rho Hz. unfold gexpr_nonzero_presenceb in H.
  pose proof (presence_eval_monotone rho e H) as Htrue.
  rewrite Hz in Htrue. discriminate.
Qed.

Definition gexpr_nonzero_affineb (e : GradeExpr AffineBase) : bool :=
  negb (lin_eqb (eval_gexpr (D := AffineBase) (fun _ => AZero) e) AZero).

Lemma affine_eval_monotone : forall rho (e : GradeExpr AffineBase),
  aff_le (eval_gexpr (D := AffineBase) (fun _ => AZero) e) (eval_gexpr (D := AffineBase) rho e).
Proof.
  intros rho e. induction e; cbn.
  - apply (allows_refl AffineBase).
  - exact I.
  - apply (add_monotone AffineBase); assumption.
  - apply (mul_monotone AffineBase); assumption.
Qed.

Theorem gexpr_nonzero_affine_sound : forall e,
  gexpr_nonzero_affineb e = true ->
  forall rho, eval_gexpr (D := AffineBase) rho e <> AZero.
Proof.
  intros e H rho Hz. unfold gexpr_nonzero_affineb in H.
  apply negb_true_iff in H.
  pose proof (affine_eval_monotone rho e) as Hle.
  rewrite Hz in Hle.
  destruct (eval_gexpr (D := AffineBase) (fun _ => AZero) e); cbn in *; try discriminate; contradiction.
Qed.

Definition gexpr_nonzero_linearb (e : GradeExpr LinearBase) : bool :=
  negb (lin_eqb (eval_gexpr (D := LinearBase) (fun _ => LZero) e) LZero).

Lemma linear_eval_monotone : forall rho (e : GradeExpr LinearBase),
  aff_le (eval_gexpr (D := LinearBase) (fun _ => LZero) e) (eval_gexpr (D := LinearBase) rho e).
Proof.
  intros rho e. induction e; cbn.
  - destruct q; exact I.
  - exact I.
  - apply (add_monotone AffineBase); assumption.
  - apply (mul_monotone AffineBase); assumption.
Qed.

Theorem gexpr_nonzero_linear_sound : forall e,
  gexpr_nonzero_linearb e = true ->
  forall rho, eval_gexpr (D := LinearBase) rho e <> LZero.
Proof.
  intros e H rho Hz. unfold gexpr_nonzero_linearb in H.
  apply negb_true_iff in H.
  pose proof (linear_eval_monotone rho e) as Hle.
  rewrite Hz in Hle.
  destruct (eval_gexpr (D := LinearBase) (fun _ => LZero) e); cbn in *; try discriminate; contradiction.
Qed.

Definition gexpr_nonzero_securityb (e : GradeExpr SecurityBase) : bool :=
  negb (sec_leb (eval_gexpr (D := SecurityBase) (fun _ => Lo) e) Lo).

Lemma security_eval_monotone : forall rho (e : GradeExpr SecurityBase),
  sec_le (eval_gexpr (D := SecurityBase) (fun _ => Lo) e) (eval_gexpr (D := SecurityBase) rho e).
Proof.
  intros rho e. induction e; cbn.
  - apply (allows_refl SecurityBase).
  - intro H. discriminate.
  - apply (add_monotone SecurityBase); assumption.
  - apply (mul_monotone SecurityBase); assumption.
Qed.

Theorem gexpr_nonzero_security_sound : forall e,
  gexpr_nonzero_securityb e = true ->
  forall rho, eval_gexpr (D := SecurityBase) rho e <> Lo.
Proof.
  intros e H rho Hz. unfold gexpr_nonzero_securityb in H.
  apply negb_true_iff in H.
  pose proof (security_eval_monotone rho e) as Hle.
  rewrite Hz in Hle.
  destruct (eval_gexpr (D := SecurityBase) (fun _ => Lo) e); cbn in *; try discriminate.
  discriminate (Hle eq_refl).
Qed.


End GradedDomainExprs.
