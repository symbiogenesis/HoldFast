(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import List.
Import ListNotations.

Module GradedProxyMatch.

Inductive Samples : nat -> Type :=
| Empty : Samples 0
| Sample : forall {n}, nat -> Samples n -> Samples (S n).

Definition paired_result (n : nat) : Type :=
  match n with 0 => unit | S _ => option (nat * nat) end.

Definition motive_right {n} (first : nat) (right : Samples n) : paired_result n :=
  match right in Samples count return paired_result count with
  | Empty => tt
  | Sample second _ => Some (first, second)
  end.

Definition motive_heads {n} (left right : Samples n) : option (nat * nat) :=
  match left in Samples count return Samples count -> option (nat * nat) with
  | Empty => fun _ => None
  | Sample first _ => motive_right first
  end right.

(* Specialize the shape of the right operand at the index of the left.
   [Dependent elimination](../../docs/extensions/graded-foundation.md#dependent-data-and-elimination) *)
Definition sample_shape (n : nat) : Type :=
  match n with
  | 0 => unit
  | S count => nat * Samples count
  end.

Definition sample_view {n} (samples : Samples n) : sample_shape n :=
  match samples in Samples count return sample_shape count with
  | Empty => tt
  | Sample first tail => (first, tail)
  end.

Definition pair_view (n first : nat) : sample_shape n -> paired_result n :=
  match n as count return sample_shape count -> paired_result count with
  | 0 => fun _ => tt
  | S _ => fun '(second, _) => Some (first, second)
  end.

Definition proxy_heads {n} (left right : Samples n) : option (nat * nat) :=
  match left in Samples count return Samples count -> option (nat * nat) with
  | Empty => fun _ => None
  | Sample first _ => fun remaining =>
      let '(second, _) := sample_view remaining in Some (first, second)
  end right.

Lemma view_agrees_with_motive :
  forall n first (right : Samples n),
    pair_view n first (sample_view right) = motive_right first right.
Proof. intros n first right; destruct right; reflexivity. Qed.

Lemma proxy_specializes_shared_index :
  forall n first (tail : Samples n) (right : Samples (S n)),
  proxy_heads (Sample first tail) right = Some (first, fst (sample_view right)).
Proof. intros; cbn [proxy_heads]; destruct (sample_view right); reflexivity. Qed.

Theorem proxy_heads_agree :
  forall n (left right : Samples n), proxy_heads left right = motive_heads left right.
Proof.
  intros n left.
  destruct left as [| n first tail]; [reflexivity |].
  exact (view_agrees_with_motive (S n) first).
Qed.

Inductive Event :=
| ReadLeft
| ReadRight
| Apply (left right : nat).

Inductive Outcome (A : Type) :=
| LeftRefused
| RightRefused
| NoSamples
| Combined (result : A).

Arguments LeftRefused {A}.
Arguments RightRefused {A}.
Arguments NoSamples {A}.
Arguments Combined {A} _.

Definition observe {n A}
    (select : Samples n -> Samples n -> option (nat * nat))
    (combine : nat -> nat -> A)
    (left right : option (Samples n)) : Outcome A * list Event :=
  match left with
  | None => (LeftRefused, [ReadLeft])
  | Some values =>
      match right with
      | None => (RightRefused, [ReadLeft; ReadRight])
      | Some others =>
          match select values others with
          | None => (NoSamples, [ReadLeft; ReadRight])
          | Some (first, second) =>
              (Combined (combine first second), [ReadLeft; ReadRight; Apply first second])
          end
      end
  end.

Theorem proxy_observations_agree :
  forall n A (combine : nat -> nat -> A) (left right : option (Samples n)),
    observe proxy_heads combine left right = observe motive_heads combine left right.
Proof.
  intros n A combine [left |] [right |]; try reflexivity.
  unfold observe. now rewrite proxy_heads_agree.
Qed.

Theorem proxy_observations_count :
  forall n A (combine : nat -> nat -> A) first second (left right : Samples n),
    observe proxy_heads combine (Some (Sample first left)) (Some (Sample second right)) =
      (Combined (combine first second), [ReadLeft; ReadRight; Apply first second]) /\
    observe proxy_heads combine (Some Empty) (Some Empty) =
      (NoSamples, [ReadLeft; ReadRight]) /\
    observe proxy_heads combine None (Some right) = (LeftRefused, [ReadLeft]) /\
    observe proxy_heads combine (Some left) None = (RightRefused, [ReadLeft; ReadRight]).
Proof. intros; repeat split. Qed.

End GradedProxyMatch.
