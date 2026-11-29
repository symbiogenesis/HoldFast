(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
Import ListNotations.

(* Predicative universe and positivity specification for minimal CIC in [proof-automation-kernel-diversity](../../docs/extensions/proof-automation-kernel-diversity.md#independent-minimal-cic-second-checker). *)
Module MiniCicSpec.

(* ================================================================= *)
(* Part 1: Minimal CIC Sorts (Prop and Predicative Type n, No SProp) *)
(* ================================================================= *)

Inductive MiniSort : Type :=
| SPropSort (* Prop, NOT SProp *)
| SType (lvl : nat).

Definition sort_of_sort (s : MiniSort) : MiniSort :=
  match s with
  | SPropSort => SType 0
  | SType i => SType (S i)
  end.

Definition prod_sort (dom cod : MiniSort) : MiniSort :=
  match cod with
  | SPropSort => SPropSort
  | SType j =>
      match dom with
      | SPropSort => SType j
      | SType i => SType (Nat.max i j)
      end
  end.

Theorem no_type_in_type : forall s, sort_of_sort s <> s.
Proof.
  intros [| i] Heq; inversion Heq. lia.
Qed.

Theorem prod_sort_predicative : forall i j,
  exists k, prod_sort (SType i) (SType j) = SType k /\ i <= k /\ j <= k.
Proof.
  intros i j. exists (Nat.max i j). cbn.
  split; [reflexivity | lia].
Qed.

Theorem prod_prop_impredicative : forall s,
  prod_sort s SPropSort = SPropSort.
Proof.
  intros []; reflexivity.
Qed.

(* ================================================================= *)
(* Part 2: Constructor Positivity Checking                           *)
(* ================================================================= *)

Inductive PosExpr : Type :=
| PTarget
| POther
| PArrow (dom cod : PosExpr).

Fixpoint occurs (e : PosExpr) : bool :=
  match e with
  | PTarget => true
  | POther => false
  | PArrow a b => occurs a || occurs b
  end.

Fixpoint strictly_positive_arg (e : PosExpr) : bool :=
  match e with
  | PTarget => true
  | POther => true
  | PArrow dom cod => negb (occurs dom) && strictly_positive_arg cod
  end.

Theorem positive_rec_arg_accepted :
  strictly_positive_arg (PArrow POther PTarget) = true.
Proof.
  reflexivity.
Qed.

Theorem strict_positivity_rejects_negative_rec :
  strictly_positive_arg (PArrow PTarget POther) = false.
Proof.
  reflexivity.
Qed.

Theorem strict_positivity_rejects_nested_negative :
  strictly_positive_arg (PArrow (PArrow POther PTarget) POther) = false.
Proof.
  reflexivity.
Qed.

End MiniCicSpec.
