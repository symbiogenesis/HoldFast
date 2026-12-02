(* SPDX-License-Identifier: Apache-2.0 *)
From Corelib Require Import Init.Datatypes.
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import graded_pure.
Import ListNotations.

Module GradedDomains.

Record Domain := {
  grade : Type;
  zero : grade;
  one : grade;
  add : grade -> grade -> grade;
  mul : grade -> grade -> grade;
  allows : grade -> grade -> Prop;
  allowsb : grade -> grade -> bool;
  allows_reflect : forall demand allowance,
    reflect (allows demand allowance) (allowsb demand allowance);
  allows_refl : forall q, allows q q;
  allows_trans : forall a b c, allows a b -> allows b c -> allows a c;
  add_comm : forall a b, add a b = add b a;
  add_assoc : forall a b c, add a (add b c) = add (add a b) c;
  add_zero : forall a, add zero a = a;
  mul_comm : forall a b, mul a b = mul b a;
  mul_assoc : forall a b c, mul a (mul b c) = mul (mul a b) c;
  mul_one : forall a, mul one a = a;
  mul_zero : forall a, mul zero a = zero;
  mul_add : forall a b c, mul a (add b c) = add (mul a b) (mul a c);
  add_monotone : forall a b c d, allows a b -> allows c d -> allows (add a c) (add b d);
  mul_monotone : forall a b c d, allows a b -> allows c d -> allows (mul a c) (mul b d)
}.

Arguments grade _ : clear implicits.
Arguments zero {_}.
Arguments one {_}.
Arguments add {_} _ _.
Arguments mul {_} _ _.
Arguments allows {_} _ _.
Arguments allowsb {_} _ _.

Definition NatExact : Domain.
Proof.
  refine {| grade := nat; zero := 0; one := 1; add := Nat.add; mul := Nat.mul;
            allows := @eq nat; allowsb := Nat.eqb;
            add_comm := Nat.add_comm; add_assoc := Nat.add_assoc; add_zero := Nat.add_0_l;
            mul_comm := Nat.mul_comm; mul_assoc := Nat.mul_assoc; mul_one := Nat.mul_1_l;
            mul_zero := Nat.mul_0_l; mul_add := Nat.mul_add_distr_l |}.
  - exact Nat.eqb_spec.
  - intros. reflexivity.
  - intros a b c -> ->. reflexivity.
  - intros a b c d -> ->. reflexivity.
  - intros a b c d -> ->. reflexivity.
Defined.

Definition NatBound : Domain.
Proof.
  refine {| grade := nat; zero := 0; one := 1; add := Nat.add; mul := Nat.mul;
            allows := le; allowsb := Nat.leb;
            allows_refl := Nat.le_refl; allows_trans := Nat.le_trans;
            add_comm := Nat.add_comm; add_assoc := Nat.add_assoc; add_zero := Nat.add_0_l;
            mul_comm := Nat.mul_comm; mul_assoc := Nat.mul_assoc; mul_one := Nat.mul_1_l;
            mul_zero := Nat.mul_0_l; mul_add := Nat.mul_add_distr_l;
            add_monotone := Nat.add_le_mono; mul_monotone := Nat.mul_le_mono |}.
  intros a b. apply iff_reflect. symmetry. apply Nat.leb_le.
Defined.

Definition presence_le (demand allowance : bool) : Prop :=
  demand = true -> allowance = true.

Definition Presence : Domain.
Proof.
  refine {| grade := bool; zero := false; one := true; add := orb; mul := andb;
            allows := presence_le; allowsb := implb |};
    unfold presence_le; intros; repeat match goal with
    | b : bool |- _ => destruct b
    end; cbn in *; try (solve [intuition discriminate]);
    constructor; intuition discriminate.
Defined.

Record DomainMap (A B : Domain) := {
  translate : grade A -> grade B;
  translate_zero : translate zero = zero;
  translate_one : translate one = one;
  translate_add : forall a b, translate (add a b) = add (translate a) (translate b);
  translate_mul : forall a b, translate (mul a b) = mul (translate a) (translate b);
  translate_allows : forall a b, allows a b -> allows (translate a) (translate b)
}.

Arguments translate {_ _} _ _.

Definition exact_to_bound : DomainMap NatExact NatBound.
Proof.
  refine (@Build_DomainMap NatExact NatBound (fun q => q) _ _ _ _ _);
    cbn; try reflexivity.
  intros a b ->. apply Nat.le_refl.
Defined.

Definition bound_to_presence : DomainMap NatBound Presence.
Proof.
  refine (@Build_DomainMap NatBound Presence (fun q => negb (Nat.eqb q 0)) _ _ _ _ _);
    cbn; try reflexivity.
  - intros [|a] [|b]; reflexivity.
  - intros [|a] [|b]; cbn; try reflexivity.
    rewrite Nat.mul_0_r. reflexivity.
  - intros [|a] [|b] ordered present; try discriminate; try reflexivity.
    inversion ordered.
Defined.

Definition Row (D : Domain) := nat -> grade D.

Definition apply_row {D} (weight : grade D) (ambient argument : Row D) : Row D :=
  fun i => add (ambient i) (mul weight (argument i)).

Record Demands (D : Domain) := {
  computation : Row D;
  type_use : Row D;
  dependencies : list (Row D)
}.

Arguments computation {_} _ _.
Arguments type_use {_} _ _.
Arguments dependencies {_} _.

Definition substitute_row {D} (binder : nat) (argument row : Row D) : Row D :=
  fun i => if Nat.eqb binder i then zero else apply_row (row binder) row argument i.

(* Combines term, result-type, and later-dependency demand rows (caller keeps prior rows and drops the replaced one). [substitution and structural rules](../../docs/extensions/graded-foundation.md#substitution-and-structural-rules) *)
Definition substitute {D} (binder : nat) (argument : Row D) (used : Demands D) : Demands D :=
  {| computation := substitute_row binder argument (computation used);
     type_use := substitute_row binder argument (type_use used);
     dependencies := map (substitute_row binder argument) (dependencies used) |}.

Theorem substitution_commutes_with_translation :
  forall A B (m : DomainMap A B) binder argument row i,
    translate m (substitute_row binder argument row i) =
    substitute_row binder (fun j => translate m (argument j)) (fun j => translate m (row j)) i.
Proof.
  intros. unfold substitute_row, apply_row.
  destruct (Nat.eqb binder i).
  - apply translate_zero.
  - now rewrite translate_add, translate_mul.
Qed.

Theorem exact_substitution_agrees_with_pure :
  forall binder argument row i,
    GradedPure.uses argument binder = 0 ->
    substitute_row (D := NatExact) binder (GradedPure.uses argument) (GradedPure.uses row) i =
    GradedPure.uses (GradedPure.substitute_demand binder argument row) i.
Proof.
  intros binder argument row i fresh. unfold substitute_row, apply_row, GradedPure.substitute_demand.
  rewrite GradedPure.uses_append, GradedPure.uses_without, GradedPure.uses_scale, (Nat.eqb_sym i binder).
  destruct (Nat.eqb binder i) eqn:removed; cbn.
  - apply Nat.eqb_eq in removed. subst i. now rewrite fresh, Nat.mul_0_r.
  - reflexivity.
Qed.

Fixpoint check_row {D} (actual allowance : list (grade D)) : bool :=
  match actual, allowance with
  | [], [] => true
  | a :: actual', b :: allowance' => @allowsb D a b && check_row actual' allowance'
  | _, _ => false
  end.

Theorem check_row_spec : forall D actual allowance,
  check_row (D := D) actual allowance = true <-> Forall2 (@allows D) actual allowance.
Proof.
  intros D actual. induction actual as [|a actual IH]; intros [|b allowance]; cbn.
  - split; constructor.
  - split; discriminate || inversion 1.
  - split; discriminate || inversion 1.
  - rewrite andb_true_iff, IH.
    destruct (allows_reflect D a b); split; intros evidence; try discriminate.
    + constructor; tauto.
    + inversion evidence. tauto.
    + destruct evidence as [contradiction _]. discriminate.
    + inversion evidence. contradiction.
Qed.

Definition materialize {D} (width : nat) (row : Row D) : list (grade D) :=
  map row (seq 0 width).

Definition materialize_demands {D} (width : nat) (used : Demands D) : list (list (grade D)) :=
  map (materialize width) (computation used :: type_use used :: dependencies used).

Fixpoint check_rows {D} (actual allowance : list (list (grade D))) : bool :=
  match actual, allowance with
  | [], [] => true
  | a :: actual', b :: allowance' => check_row (D := D) a b && check_rows actual' allowance'
  | _, _ => false
  end.

Theorem check_rows_spec : forall D actual allowance,
  check_rows (D := D) actual allowance = true <->
  Forall2 (Forall2 (@allows D)) actual allowance.
Proof.
  intros D actual. induction actual as [|a actual IH]; intros [|b allowance]; cbn.
  - split; constructor.
  - split; discriminate || inversion 1.
  - split; discriminate || inversion 1.
  - rewrite andb_true_iff, check_row_spec, IH.
    split; intros evidence.
    + constructor; tauto.
    + inversion evidence. tauto.
Qed.

Definition client_demands {D} (count : grade D) : Demands D :=
  {| computation := fun _ => zero;
     type_use := fun i => if Nat.eqb i 1 then one else zero;
     dependencies := [fun i => if Nat.eqb i 1 then count else zero] |}.

Definition client_argument {D} : Row D :=
  fun i => if Nat.eqb i 0 then add one one else zero.

Definition client_rows {D} : list (list (grade D)) :=
  materialize_demands 2 (substitute 1 client_argument (client_demands (D := D) (add one one))).

Example exact_reconstructs_containing_telescope :
  check_rows (D := NatExact) client_rows [[0; 0]; [2; 0]; [4; 0]] = true.
Proof. reflexivity. Qed.

Example exact_rejects_relaxation :
  check_rows (D := NatExact) client_rows [[1; 0]; [2; 0]; [4; 0]] = false.
Proof. reflexivity. Qed.

Example bound_accepts_relaxation :
  check_rows (D := NatBound) client_rows [[1; 0]; [2; 0]; [4; 0]] = true.
Proof. reflexivity. Qed.

Example exact_rejects_stale_dependency :
  check_rows (D := NatExact) client_rows [[0; 0]; [2; 0]; [0; 2]] = false.
Proof. reflexivity. Qed.

Example bound_rejects_stale_dependency :
  check_rows (D := NatBound) client_rows [[0; 0]; [2; 0]; [0; 2]] = false.
Proof. reflexivity. Qed.

Example presence_reconstructs_dependency :
  check_rows (D := Presence) client_rows [[false; false]; [true; false]; [true; false]] = true.
Proof. reflexivity. Qed.

Theorem presence_cannot_recover_counts :
  forall recover : grade Presence -> grade NatExact,
    recover (translate bound_to_presence 1) <> 1 \/
    recover (translate bound_to_presence 2) <> 2.
Proof.
  intros recover. cbn. destruct (Nat.eq_dec (recover true) 1) as [-> | different].
  - right. discriminate.
  - now left.
Qed.

(* ================================================================= *)
(* JoinDomain Extension, Additional Domains, and Symbolic GradeExpr  *)
(* ================================================================= *)

Record JoinDomain := {
  base_domain :> Domain;
  grade_eq_dec : forall a b : grade base_domain, {a = b} + {a <> b};
  grade_join : option (grade base_domain -> grade base_domain -> grade base_domain);
  join_left : forall j, grade_join = Some j -> forall a b, allows a (j a b);
  join_right : forall j, grade_join = Some j -> forall a b, allows b (j a b);
  join_least : forall j, grade_join = Some j -> forall a b c,
    allows a c -> allows b c -> allows (j a b) c
}.

Definition grade_eqb {D : JoinDomain} (a b : grade D) : bool :=
  if grade_eq_dec D a b then true else false.

Lemma grade_eqb_spec : forall (D : JoinDomain) (a b : grade D),
  reflect (a = b) (grade_eqb a b).
Proof.
  intros D a b. unfold grade_eqb.
  destruct (grade_eq_dec D a b); constructor; assumption.
Qed.

Definition NatExactJoin : JoinDomain.
Proof.
  refine {| base_domain := NatExact;
            grade_eq_dec := Nat.eq_dec;
            grade_join := None |};
    intros j Hj; discriminate.
Defined.

Definition NatBoundJoin : JoinDomain.
Proof.
  refine {| base_domain := NatBound;
            grade_eq_dec := Nat.eq_dec;
            grade_join := Some Nat.max |};
    intros j Hj; inversion Hj; subst; intros; cbn in *.
  - apply Nat.le_max_l.
  - apply Nat.le_max_r.
  - apply Nat.max_lub; assumption.
Defined.

Definition PresenceJoin : JoinDomain.
Proof.
  refine {| base_domain := Presence;
            grade_eq_dec := bool_dec;
            grade_join := Some orb |};
    intros j Hj; inversion Hj; subst; unfold presence_le; cbn.
  - intros [] [] ?; try reflexivity; discriminate.
  - intros [] [] ?; try reflexivity; discriminate.
  - intros [] [] [] Ha Hb ?; try reflexivity; auto.
Defined.

(* Exact linear domain {LZero, LOne, LMany}:
   no contraction of 1 + 1 into 1, and no weakening 0 <= 1. *)
Inductive lin_grade : Type :=
| LZero
| LOne
| LMany.

Definition lin_grade_eq_dec : forall a b : lin_grade, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition lin_eqb (a b : lin_grade) : bool :=
  match a, b with
  | LZero, LZero | LOne, LOne | LMany, LMany => true
  | _, _ => false
  end.

Definition lin_add (a b : lin_grade) : lin_grade :=
  match a, b with
  | LZero, x | x, LZero => x
  | _, _ => LMany
  end.

Definition lin_mul (a b : lin_grade) : lin_grade :=
  match a, b with
  | LZero, _ | _, LZero => LZero
  | LOne, x | x, LOne => x
  | LMany, LMany => LMany
  end.

Definition LinearBase : Domain.
Proof.
  refine {| grade := lin_grade; zero := LZero; one := LOne;
            add := lin_add; mul := lin_mul;
            allows := @eq lin_grade; allowsb := lin_eqb |}.
  - intros [] []; constructor; congruence.
  - intros; reflexivity.
  - intros a b c -> ->; reflexivity.
  - intros [] []; reflexivity.
  - intros [] [] []; reflexivity.
  - intros []; reflexivity.
  - intros [] []; reflexivity.
  - intros [] [] []; reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - intros [] [] []; reflexivity.
  - intros ? ? ? ? -> ->; reflexivity.
  - intros ? ? ? ? -> ->; reflexivity.
Defined.

Definition LinearDomain : JoinDomain.
Proof.
  refine {| base_domain := LinearBase;
            grade_eq_dec := lin_grade_eq_dec;
            grade_join := None |};
    intros j Hj; discriminate.
Defined.

Lemma linear_no_contraction :
  @add LinearDomain one one = LMany /\
  ~ @allows LinearDomain (add one one) one.
Proof.
  split; [reflexivity | discriminate].
Qed.

Lemma linear_no_weakening :
  ~ @allows LinearDomain zero one.
Proof. discriminate. Qed.

(* Affine domain {AZero, AOne, AMany} sharing {LZero, LOne, LMany} carrier with 0 <= 1 <= many and join = max. *)
Definition aff_grade : Type := lin_grade.
Abbreviation AZero := LZero.
Abbreviation AOne := LOne.
Abbreviation AMany := LMany.
Definition aff_grade_eq_dec : forall a b : aff_grade, {a = b} + {a <> b} := lin_grade_eq_dec.
Definition aff_add : aff_grade -> aff_grade -> aff_grade := lin_add.
Definition aff_mul : aff_grade -> aff_grade -> aff_grade := lin_mul.

Definition aff_le (a b : aff_grade) : Prop :=
  match a, b with
  | AZero, _ => True
  | AOne, AOne | AOne, AMany => True
  | AMany, AMany => True
  | _, _ => False
  end.

Definition aff_leb (a b : aff_grade) : bool :=
  match a, b with
  | AZero, _ => true
  | AOne, AOne | AOne, AMany => true
  | AMany, AMany => true
  | _, _ => false
  end.

Definition aff_max (a b : aff_grade) : aff_grade :=
  match a, b with
  | AMany, _ | _, AMany => AMany
  | AOne, _ | _, AOne => AOne
  | AZero, AZero => AZero
  end.

Definition AffineBase : Domain.
Proof.
  refine {| grade := aff_grade; zero := AZero; one := AOne;
            add := aff_add; mul := aff_mul;
            allows := aff_le; allowsb := aff_leb |};
    intros; repeat match goal with x : aff_grade |- _ => destruct x end;
    cbn in *; try constructor; try contradiction; try discriminate; try reflexivity;
    auto.
Defined.

Definition AffineDomain : JoinDomain.
Proof.
  refine {| base_domain := AffineBase;
            grade_eq_dec := aff_grade_eq_dec;
            grade_join := Some aff_max |};
    intros j Hj; inversion Hj; subst; cbn.
  - intros [] []; exact I.
  - intros [] []; exact I.
  - intros [] [] [] Ha Hb; cbn in *; try exact I; assumption.
Defined.

Lemma affine_allows_weakening :
  @allows AffineDomain zero one /\
  ~ @allows AffineDomain (add one one) one /\
  @allows AffineDomain one AMany.
Proof.
  cbn. intuition.
Qed.

(* Security lattice {Lo, Hi} with Lo <= Hi, Lo + Hi = Hi, zero = Lo, one = Hi. *)
Inductive sec_grade : Type :=
| Lo
| Hi.

Definition sec_grade_eq_dec : forall a b : sec_grade, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition sec_add (a b : sec_grade) : sec_grade :=
  match a, b with
  | Lo, Lo => Lo
  | _, _ => Hi
  end.

Definition sec_mul (a b : sec_grade) : sec_grade :=
  match a, b with
  | Hi, Hi => Hi
  | _, _ => Lo
  end.

Definition sec_le (a b : sec_grade) : Prop :=
  a = Hi -> b = Hi.

Definition sec_leb (a b : sec_grade) : bool :=
  match a, b with
  | Hi, Lo => false
  | _, _ => true
  end.

Definition SecurityBase : Domain.
Proof.
  refine {| grade := sec_grade; zero := Lo; one := Hi;
            add := sec_add; mul := sec_mul;
            allows := sec_le; allowsb := sec_leb |};
    unfold sec_le; intros;
    repeat match goal with x : sec_grade |- _ => destruct x end;
    cbn in *; try constructor; try discriminate; try reflexivity;
    intuition discriminate.
Defined.

Definition SecurityLoHi : JoinDomain.
Proof.
  refine {| base_domain := SecurityBase;
            grade_eq_dec := sec_grade_eq_dec;
            grade_join := Some sec_add |};
    intros j Hj; inversion Hj; subst; unfold sec_le; cbn.
  - intros [] [] ?; try reflexivity; discriminate.
  - intros [] [] ?; try reflexivity; discriminate.
  - intros [] [] [] Ha Hb ?; try reflexivity; auto.
Defined.

Lemma security_lattice_laws :
  @allows SecurityLoHi Lo Hi /\
  ~ @allows SecurityLoHi Hi Lo /\
  @add SecurityLoHi Lo Hi = Hi.
Proof.
  cbn. unfold sec_le. split; [intros _; reflexivity | split; [intro H; discriminate (H eq_refl) | reflexivity]].
Qed.

Record JoinDomainMap (A B : JoinDomain) := {
  jmap_base :> DomainMap A B;
  jmap_join_compat : forall jA, grade_join A = Some jA ->
    exists jB, grade_join B = Some jB /\
      forall a b, translate jmap_base (jA a b) = jB (translate jmap_base a) (translate jmap_base b)
}.

Definition exact_to_bound_join : JoinDomainMap NatExactJoin NatBoundJoin.
Proof.
  refine (@Build_JoinDomainMap NatExactJoin NatBoundJoin exact_to_bound _).
  intros jA Hj. discriminate.
Defined.

Definition bound_to_presence_join : JoinDomainMap NatBoundJoin PresenceJoin.
Proof.
  refine (@Build_JoinDomainMap NatBoundJoin PresenceJoin bound_to_presence _).
  intros jA Hj. inversion Hj; subst.
  exists orb. split; [reflexivity |].
  intros [| a] [| b]; reflexivity.
Defined.

Definition linear_to_affine_fn (q : lin_grade) : aff_grade := q.

Definition linear_to_affine_base : DomainMap LinearBase AffineBase.
Proof.
  refine (@Build_DomainMap LinearBase AffineBase linear_to_affine_fn _ _ _ _ _);
    cbn; try reflexivity.
  intros a [] H; subst; cbn; exact I.
Defined.

Definition linear_to_affine_join : JoinDomainMap LinearDomain AffineDomain.
Proof.
  refine (@Build_JoinDomainMap LinearDomain AffineDomain linear_to_affine_base _).
  intros jA Hj. discriminate.
Defined.

Lemma mul_add_r : forall (D : Domain) (a b c : grade D),
  mul (add a b) c = add (mul a c) (mul b c).
Proof.
  intros D a b c. rewrite mul_comm, mul_add, (mul_comm D c a), (mul_comm D c b). reflexivity.
Qed.

Lemma add_zero_r : forall (D : Domain) (a : grade D),
  add a zero = a.
Proof.
  intros D a. rewrite add_comm. apply add_zero.
Qed.

Lemma mul_zero_r : forall (D : Domain) (a : grade D),
  mul a zero = zero.
Proof.
  intros D a. rewrite mul_comm. apply mul_zero.
Qed.

Lemma mul_one_r : forall (D : Domain) (a : grade D),
  mul a one = a.
Proof.
  intros D a. rewrite mul_comm. apply mul_one.
Qed.

End GradedDomains.
