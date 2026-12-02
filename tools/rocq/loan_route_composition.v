(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool.

Module LoanRouteComposition.

Definition supports {A B : Type} (routes : (A -> B) -> Prop)
    (targets : B -> Prop) (selected : A -> Prop) : Prop :=
  exists route, routes route /\ forall handle, selected handle -> targets (route handle).

Definition compose_routes {A B C : Type} (first : (A -> B) -> Prop)
    (second : (B -> C) -> Prop) (routes : A -> C) : Prop :=
  exists first_route second_route,
    first first_route /\ second second_route /\
    forall handle, routes handle = second_route (first_route handle).

Theorem composed_support_exact {A B C : Type}
    (first : (A -> B) -> Prop) (second : (B -> C) -> Prop)
    (targets : C -> Prop) (selected : A -> Prop) :
  supports (compose_routes first second) targets selected <->
  exists intermediate : B -> Prop,
    supports first intermediate selected /\ supports second targets intermediate.
Proof.
  split.
  - intros (route & (prefix & suffix & Hprefix & Hsuffix & Hroute) & Htarget).
    exists (fun origin => targets (suffix origin)).
    split.
    + exists prefix. split; [exact Hprefix |].
      intros handle Hselected. rewrite <- Hroute. now apply Htarget.
    + exists suffix. split; [exact Hsuffix |].
      intros origin Hselected. exact Hselected.
  - intros (intermediate & (prefix & Hprefix & Hin) & (suffix & Hsuffix & Hout)).
    exists (fun handle => suffix (prefix handle)).
    split.
    + exists prefix, suffix. repeat split; assumption || reflexivity.
    + intros handle Hselected. apply Hout, Hin, Hselected.
Qed.

Definition may_swap (route : bool -> bool) : Prop :=
  exists choice, forall handle, route handle = xorb choice handle.

Definition shared_choice_routes (route : bool -> bool) : Prop :=
  exists choice, forall handle, route handle = xorb choice (xorb choice handle).

Example independence_matters :
  supports (compose_routes may_swap may_swap) (eq true) (eq false) /\
  ~ supports shared_choice_routes (eq true) (eq false).
Proof.
  split.
  - exists (xorb true). split.
    + exists (xorb false), (xorb true). repeat split.
      * exists false. reflexivity.
      * exists true. reflexivity.
    + intros handle <-. reflexivity.
  - intros (route & [choice Hroute] & Htarget).
    specialize (Htarget false eq_refl). rewrite Hroute in Htarget.
    destruct choice; discriminate.
Qed.

Inductive formal := A | B | C | D.

Definition crossed (choice handle : bool) : formal :=
  match choice, handle with
  | false, false => A | false, true => D
  | true, false => C | true, true => B
  end.

Definition grouped (choice handle : bool) : formal :=
  match choice, handle with
  | false, false => A | false, true => B
  | true, false => C | true, true => D
  end.

Definition indicator (p : bool) : nat := if p then 1 else 0.

Definition bound (route : bool -> bool -> formal) (target : formal -> bool)
    (left_weight right_weight : nat) : nat :=
  let count := fun choice =>
    indicator (target (route choice false)) * left_weight +
    indicator (target (route choice true)) * right_weight in
  Nat.max (count false) (count true).

Definition singleton (target value : formal) : bool :=
  match target, value with
  | A, A | B, B | C, C | D, D => true
  | _, _ => false
  end.

Theorem singleton_bounds_agree : forall origin left_weight right_weight,
  bound crossed (singleton origin) left_weight right_weight =
  bound grouped (singleton origin) left_weight right_weight.
Proof.
  intros [] left_weight right_weight; unfold bound, indicator, crossed, grouped;
    cbn [singleton]; rewrite ?Nat.mul_0_l, ?Nat.mul_1_l, ?Nat.add_0_l, ?Nat.add_0_r;
    now rewrite ?Nat.max_0_l, ?Nat.max_0_r.
Qed.

Definition merged_backing (origin : formal) : bool :=
  match origin with A | B => true | C | D => false end.

Example merged_backing_distinguishes :
  bound crossed merged_backing 1 1 = 1 /\ bound grouped merged_backing 1 1 = 2.
Proof. split; reflexivity. Qed.

End LoanRouteComposition.
