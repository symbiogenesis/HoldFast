(* SPDX-License-Identifier: Apache-2.0 *)
(* Closed support for the [finite map replay](../../docs/tooling/map-replay.md). *)

Inductive munit : Type := mt : munit.
Inductive mbool : Type := yes : mbool | no : mbool.
Inductive mnat : Type := mz : mnat | ms (n : mnat) : mnat.
Inductive mprod (A B : Type) : Type := mpair (a : A) (b : B) : mprod A B.

Definition mfst (A B : Type) (p : mprod A B) : A :=
  match p return A with | mpair _ _ a b => a end.
Definition msnd (A B : Type) (p : mprod A B) : B :=
  match p return B with | mpair _ _ a b => b end.
Definition choose (A : Type) (b : mbool) (x y : A) : A :=
  match b return A with | yes => x | no => y end.
Definition holdfast_and (a b : mbool) : mbool := choose mbool a b no.
Definition holdfast_not (b : mbool) : mbool := choose mbool b no yes.

Fixpoint madd (a b : mnat) {struct a} : mnat :=
  match a return mnat with | mz => b | ms j => ms (madd j b) end.
Fixpoint mleb (a b : mnat) {struct a} : mbool :=
  match a return mbool with
  | mz => yes
  | ms j => match b return mbool with | mz => no | ms k => mleb j k end
  end.
Definition mltb (a b : mnat) : mbool := mleb (ms a) b.
Fixpoint meqb (a b : mnat) {struct a} : mbool :=
  match a return mbool with
  | mz => match b return mbool with | mz => yes | ms k => no end
  | ms j => match b return mbool with | mz => no | ms k => meqb j k end
  end.
Definition holdfast_ne_nat (a b : mnat) : mbool := holdfast_not (meqb a b).

(* Leibniz equality. All proof arguments, including applications of the
   provider's frame theorem, remain explicit in the emitted client. *)
Definition same (A : Type) (x y : A) : Prop :=
  forall (P : A -> Prop), P x -> P y.
Definition same_refl (A : Type) (x : A) : same A x x :=
  fun (P : A -> Prop) (p : P x) => p.
Definition same_sym (A : Type) (x y : A) (h : same A x y) : same A y x :=
  h (fun (z : A) => same A z x) (same_refl A x).
Definition same_trans (A : Type) (x y z : A) (p : same A x y) (q : same A y z) : same A x z :=
  q (fun (v : A) => same A x v) p.
Definition holdfast_Congr (A B : Type) (x y : A) (f : A -> B) (p : same A x y) : same B (f x) (f y) :=
  p (fun (z : A) => same B (f x) (f z)) (same_refl B (f x)).

Definition holdfast_bool_contra (P : Prop) (a : mbool) (t : same mbool a yes) (f : same mbool a no) : P :=
  same_trans mbool yes a no (same_sym mbool a yes t) f
    (fun (b : mbool) => match b return Prop with | yes => same mbool yes yes | no => P end)
    (same_refl mbool yes).
Definition holdfast_not_true_to_false (a : mbool) : same mbool (holdfast_not a) yes -> same mbool a no :=
  match a as b return (same mbool (holdfast_not b) yes -> same mbool b no) with
  | yes => fun (p : same mbool no yes) => same_sym mbool no yes p
  | no => fun (p : same mbool yes yes) => same_refl mbool no
  end.
Definition holdfast_not_intro (a : mbool) (h : same mbool a no) : same mbool (holdfast_not a) yes :=
  holdfast_Congr mbool mbool a no holdfast_not h.
Definition holdfast_ne_nat_false (a b : mnat) : same mbool (holdfast_ne_nat a b) yes -> same mbool (meqb a b) no :=
  holdfast_not_true_to_false (meqb a b).
Definition holdfast_and_left (a b : mbool) : same mbool (holdfast_and a b) yes -> same mbool a yes :=
  match a as v return (same mbool (holdfast_and v b) yes -> same mbool v yes) with
  | yes => fun (p : same mbool b yes) => same_refl mbool yes
  | no => fun (p : same mbool no yes) => p
  end.
Definition holdfast_and_right (a b : mbool) : same mbool (holdfast_and a b) yes -> same mbool b yes :=
  match a as v return (same mbool (holdfast_and v b) yes -> same mbool b yes) with
  | yes => fun (p : same mbool b yes) => p
  | no => fun (p : same mbool no yes) => holdfast_bool_contra (same mbool b yes) no p (same_refl mbool no)
  end.
Fixpoint meqb_refl (x : mnat) : same mbool (meqb x x) yes :=
  match x as n return same mbool (meqb n n) yes with
  | mz => same_refl mbool yes
  | ms k => meqb_refl k
  end.
Definition holdfast_nat_eqb_of_eq (x y : mnat) (p : same mnat x y) : same mbool (meqb x y) yes :=
  p (fun (z : mnat) => same mbool (meqb x z) yes) (meqb_refl x).
