(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.

(* Axiom-free Setoid PER quotients, AdapTT functorial casts, and Trocq parametricity transfer for [quotients-relational-sessions](../../docs/extensions/quotients-relational-sessions.md#surface-quotients-adaptt-and-trocq-transfer). *)
Module QuotientTransfer.

(* ================================================================= *)
(* Part 1: Axiom-Free PER Quotients and Respectfulness               *)
(* ================================================================= *)

Record PER (A : Type) : Type := mkPER {
  per_rel : A -> A -> Prop;
  per_sym : forall x y, per_rel x y -> per_rel y x;
  per_trans : forall x y z, per_rel x y -> per_rel y z -> per_rel x z;
}.

Arguments per_rel {A} p x y.
Arguments per_sym {A} p x y.
Arguments per_trans {A} p x y z.

Definition Respectful {A B : Type} (pa : PER A) (pb : PER B) (f : A -> B) : Prop :=
  forall x y, per_rel pa x y -> per_rel pb (f x) (f y).

Record QuotientMap (A B : Type) (pa : PER A) (pb : PER B) : Type := mkQMap {
  qm_fn : A -> B;
  qm_resp : Respectful pa pb qm_fn;
}.

Arguments qm_fn {A B pa pb} q.
Arguments qm_resp {A B pa pb} q.

Definition qmap_id (A : Type) (p : PER A) : QuotientMap A A p p :=
  mkQMap A A p p (fun x => x) (fun x y H => H).

Definition qmap_comp {A B C : Type} {pa : PER A} {pb : PER B} {pc : PER C}
  (g : QuotientMap B C pb pc) (f : QuotientMap A B pa pb) : QuotientMap A C pa pc :=
  mkQMap A C pa pc
    (fun x => qm_fn g (qm_fn f x))
    (fun x y Hxy => qm_resp g (qm_fn f x) (qm_fn f y) (qm_resp f x y Hxy)).

Theorem qmap_respects : forall A B pa pb (q : QuotientMap A B pa pb) x y,
  per_rel pa x y -> per_rel pb (qm_fn q x) (qm_fn q y).
Proof.
  intros A B pa pb q x y Hxy.
  exact (qm_resp q x y Hxy).
Qed.

Definition mod2_rel (a b : nat) : Prop := a mod 2 = b mod 2.
Definition eq_per (n m : nat) : Prop := n = m.

Definition Mod2PER : PER nat :=
  mkPER nat mod2_rel
    (fun x y H => eq_sym H)
    (fun x y z Hxy Hyz => eq_trans Hxy Hyz).

Definition NatEqPER : PER nat :=
  mkPER nat eq_per
    (fun x y H => eq_sym H)
    (fun x y z Hxy Hyz => eq_trans Hxy Hyz).

Theorem non_respectful_mod_refused :
  ~ Respectful Mod2PER NatEqPER (fun n => n).
Proof.
  intro Hresp.
  assert (Heqv : per_rel Mod2PER 0 2) by reflexivity.
  pose proof (Hresp 0 2 Heqv) as Heq.
  cbn in Heq. discriminate.
Qed.

(* ================================================================= *)
(* Part 2: AdapTT Functorial Representation Casts                    *)
(* ================================================================= *)

Record RepCast (A B : Type) : Type := mkRepCast {
  rc_fwd : A -> B;
  rc_invA : A -> Prop;
  rc_invB : B -> Prop;
  rc_pres : forall x, rc_invA x -> rc_invB (rc_fwd x);
}.

Arguments rc_fwd {A B}.
Arguments rc_invA {A B}.
Arguments rc_invB {A B}.
Arguments rc_pres {A B}.

Definition cast_id (A : Type) (P : A -> Prop) : RepCast A A :=
  mkRepCast A A (fun x => x) P P (fun x H => H).

Definition cast_comp {A B C : Type} (c2 : RepCast B C) (c1 : RepCast A B)
  (Hcompat : forall b, rc_invB c1 b -> rc_invA c2 b) : RepCast A C :=
  mkRepCast A C
    (fun x => rc_fwd c2 (rc_fwd c1 x))
    (rc_invA c1)
    (rc_invB c2)
    (fun x Hx => rc_pres c2 (rc_fwd c1 x) (Hcompat (rc_fwd c1 x) (rc_pres c1 x Hx))).

Theorem cast_id_left : forall A B (c : RepCast A B) Hcomp x,
  rc_fwd (cast_comp (cast_id B (rc_invB c)) c Hcomp) x = rc_fwd c x.
Proof.
  intros A B c Hcomp x. reflexivity.
Qed.

Theorem cast_comp_assoc : forall A B C D
  (c1 : RepCast A B) (c2 : RepCast B C) (c3 : RepCast C D)
  H12 H23 Ha Hb x,
  rc_fwd (cast_comp c3 (cast_comp c2 c1 H12) Ha) x =
  rc_fwd (cast_comp (cast_comp c3 c2 H23) c1 Hb) x.
Proof.
  intros A B C D c1 c2 c3 H12 H23 Ha Hb x. reflexivity.
Qed.

(* ================================================================= *)
(* Part 3: Axiom-Free Trocq Parametricity Witness Hierarchy          *)
(* ================================================================= *)

Inductive RelClass : Type :=
| R0
| R1
| R2a
| R2b
| R3
| R4.

Definition class_rank (c : RelClass) : nat :=
  match c with
  | R0 => 0
  | R1 => 1
  | R2a => 2
  | R2b => 3
  | R3 => 4
  | R4 => 5
  end.

Definition rel_le (a b : RelClass) : bool :=
  match a, b with
  | R0, _ => true
  | R1, R0 => false
  | R1, _ => true
  | R2a, (R2a | R3 | R4) => true
  | R2a, _ => false
  | R2b, (R2b | R3 | R4) => true
  | R2b, _ => false
  | R3, (R3 | R4) => true
  | R3, _ => false
  | R4, R4 => true
  | R4, _ => false
  end.

Definition flip_class (c : RelClass) : RelClass :=
  match c with
  | R0 => R0
  | R1 => R0
  | R2a => R2b
  | R2b => R2a
  | R3 => R3
  | R4 => R4
  end.

Theorem flip_involutive_sym : forall c,
  rel_le R2a c = true -> rel_le R2b (flip_class c) = true.
Proof.
  intros [] H; try discriminate; reflexivity.
Qed.

Record ParamRel (A B : Type) (c : RelClass) : Type := mkParamRel {
  pr_R : A -> B -> Prop;
  pr_map : A -> B;
  pr_left_total : if rel_le R1 c then (forall x, pr_R x (pr_map x)) else True;
  pr_univalent : if rel_le R2a c then (forall x y1 y2, pr_R x y1 -> pr_R x y2 -> y1 = y2) else True;
  pr_right_inv : B -> A;
  pr_right_total : if rel_le R2b c then (forall y, pr_R (pr_right_inv y) y) else True;
  pr_section : if rel_le R4 c then (forall x, pr_right_inv (pr_map x) = x) else True;
  pr_retract : if rel_le R4 c then (forall y, pr_map (pr_right_inv y) = y) else True;
}.

Arguments pr_R {A B c} p x y.
Arguments pr_map {A B c} p x.
Arguments pr_left_total {A B c} p.
Arguments pr_univalent {A B c} p.
Arguments pr_right_inv {A B c} p y.
Arguments pr_right_total {A B c} p.
Arguments pr_section {A B c} p.
Arguments pr_retract {A B c} p.

Theorem transfer_prop_r2a :
  forall (A B : Type) (P : A -> Prop) (Q : B -> Prop) (p : ParamRel A B R2a),
    (forall a b, pr_R p a b -> P a -> Q b) ->
    (forall a, P a) ->
    forall a, Q (pr_map p a).
Proof.
  intros A B P Q p Hcorr Ha a.
  apply (Hcorr a (pr_map p a)).
  - exact (pr_left_total p a).
  - exact (Ha a).
Qed.

Theorem transfer_prop_r2b :
  forall (A B : Type) (P : A -> Prop) (Q : B -> Prop) (p : ParamRel A B R2b),
    (forall a b, pr_R p a b -> P a -> Q b) ->
    (forall a, P a) ->
    forall b, Q b.
Proof.
  intros A B P Q p Hcorr Ha b.
  apply (Hcorr (pr_right_inv p b) b).
  - exact (pr_right_total p b).
  - exact (Ha (pr_right_inv p b)).
Qed.

Theorem transfer_equiv_r4 :
  forall (A B : Type) (P : A -> Prop) (Q : B -> Prop) (p : ParamRel A B R4),
    (forall a b, pr_R p a b -> (P a <-> Q b)) ->
    (forall a, P a) <-> (forall b, Q b).
Proof.
  intros A B P Q p Hcorr. split.
  - intros Ha b.
    destruct (Hcorr (pr_right_inv p b) b (pr_right_total p b)) as [HPQ _].
    apply HPQ. exact (Ha (pr_right_inv p b)).
  - intros Hb a.
    destruct (Hcorr a (pr_map p a) (pr_left_total p a)) as [_ HQP].
    apply HQP. exact (Hb (pr_map p a)).
Qed.

(* Concrete representation witness: nat <-> WrappedNat with exact R4 isomorphism *)
Inductive WrappedNat : Type :=
| WNat (n : nat).

Definition unwrap_nat (w : WrappedNat) : nat :=
  match w with
  | WNat n => n
  end.

Definition wrapped_rel (x : nat) (w : WrappedNat) : Prop :=
  w = WNat x.

Definition nat_wrapped_r4 : ParamRel nat WrappedNat R4 :=
  mkParamRel nat WrappedNat R4
    wrapped_rel
    WNat
    (fun x => eq_refl)
    (fun x y1 y2 H1 H2 => eq_trans H1 (eq_sym H2))
    unwrap_nat
    (fun y => match y with WNat _ => eq_refl end)
    (fun x => eq_refl)
    (fun y => match y with WNat _ => eq_refl end).

Theorem wrapped_nat_transfer_example :
  (forall n : nat, n + 0 = n) ->
  (forall w : WrappedNat, unwrap_nat w + 0 = unwrap_nat w).
Proof.
  intros Hnat.
  assert (Hcorr : forall a b, pr_R nat_wrapped_r4 a b -> (a + 0 = a <-> unwrap_nat b + 0 = unwrap_nat b)).
  { intros a b Hab. unfold pr_R, nat_wrapped_r4, wrapped_rel in Hab. subst b. reflexivity. }
  destruct (transfer_equiv_r4 nat WrappedNat
    (fun n => n + 0 = n)
    (fun w => unwrap_nat w + 0 = unwrap_nat w)
    nat_wrapped_r4 Hcorr) as [f _].
  exact (f Hnat).
Qed.

End QuotientTransfer.
