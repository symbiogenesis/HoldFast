(* SPDX-License-Identifier: Apache-2.0 *)
(* Independent statement inventory and [distinguishing cases](../../PLAN.md#q25ta).
   The package is replayed together, without an assumed primitive interface. *)
From Stdlib Require Import Arith.PeanoNat.
Require Import source_typing_index source_typing source_typing_beta.
Import StableIndex SourceTyping SourceReduction.

Module TypingReview.

Definition strict_descent : forall env x,
  Acc (fun a b => step env b a) x := terminating.

Definition reaches_normal : forall env x, reduces env x (norm env x) := reaches.
Definition normal_result : forall env x, normal env (norm env x) := normalizes.
Definition unique_result : forall env x y,
  reduces env x y -> normal env y -> y = norm env x := unique.
Definition natural_canonical : forall env x, scoped 0 x -> transparent env x ->
  exists n, norm env x = K n := canonical.
Definition preserves_scope : forall env d x y, step env x y -> scoped d x -> scoped d y :=
  subject_reduction.
Definition exact_indices : forall env x y,
  conv env x y = true <-> equivalent env x y := conv_exact.
Definition exact_fuel : forall env fuel x,
  run env fuel x = if height x <=? fuel then Some (norm env x) else None := run_exact.
Definition exact_types : forall env A B,
  converts env A B = true <-> same env A B := converts_exact.
Definition injective_pi : forall env A B,
  same env (Pi A) B <-> exists C, B = Pi C /\ same env A C := inversion_pi.
Definition valid_types : forall A d, form d A = true <-> formed d A := formation_exact.
Definition substitution_scoped : forall A d e s, formed d A ->
  (forall i, i < d -> scoped e (s i)) -> formed e (subst s A) := substitution.
Definition exchange_law : forall B s x,
  subst s (inst B x) = inst (subst (up s) B) (replace s x) := commute_inst.
Definition substitution_typing : forall env d t A, derives env d t A ->
  forall e s, (forall i, i < d -> scoped e (s i)) ->
  derives env e (substitute s t) (subst s A) := substitutive.
Definition principal_preservation : forall env d t t' A,
  principal env t t' -> typed env d t A -> typed env d t' A := preservation.
Definition closed_evaluation : forall env, (forall i, exists n, env i = Some n) ->
  forall t A, derives env 0 t A ->
  exists v, evaluates env t v /\ size v <= size t /\ value_at env A v := canonicity.
Definition exact_synthesis : forall env d t A,
  infer env d t = Some A <-> derives env d t A := synth_exact.
Definition exact_checking : forall env d t A,
  check env d t A = true <-> typed env d t A := checker_exact.
Definition unique_typing : forall env d t A B,
  typed env d t A -> typed env d t B -> same env A B := coherent.
Definition model : forall env h d t A,
  check env d t A = true -> forall rho, realizes env h rho A := checked_sound.
Definition no_falsehood : forall env t, ~ typed env 0 t Void := consistent.
Definition exact_budget : forall env d t B fuel, bounded env d t B fuel =
  if needed env d t B <=? fuel then Some (check env d t B) else None := budget_exact.
Definition both_answers : forall env d t B fuel answer,
  bounded env d t B fuel = Some answer ->
  (answer = true <-> typed env d t B) /\ (answer = false <-> ~ typed env d t B) := definitive.
Definition finite_budget : forall env d t B, exists n, forall fuel, n <= fuel ->
  bounded env d t B fuel = Some (check env d t B) := sufficient.
Definition unique_recovery : forall env d w n A, typed env d (Lit w n) A ->
  recover None n A = Some (Lit w n) /\ check env d (Lit w n) A = true := recovery.

Definition checked_formed : forall env d t A,
  check env d t A = true -> formed d A := accepted_formed.
Definition deterministic_values : forall env t v, evaluates env t v ->
  forall w, evaluates env t w -> v = w := deterministic.
Definition canonical_data : forall env, (forall i, exists n, env i = Some n) -> forall t x,
  check env 0 t (Vec x) = true ->
  exists n, norm env x = K n /\ evaluates env t (Make (K n)) /\
            forall v, evaluates env t v -> v = Make (K n) := closed_data.
Definition literal_agreement : forall env d w n A, typed env d (Lit w n) A ->
  forall fuel, decide env d (Unsuffixed n) A fuel =
               decide env d (Explicit (Lit w n)) A fuel := recovery_agreement.

Definition visible : signature := fun h => Some h.
Definition hidden : signature := fun _ => None.
Definition next := succ (LocalVar 0).
Definition branch := Transport (RightZero next) (Make (Add next (K 0))).
Definition fill := Lambda (Match (LocalVar 0) (Make (K 0)) branch).
Definition client := Apply fill (Head 3).

Example accepts : check visible 0 client (Vec (K 3)) = true.
Proof. reflexivity. Qed.

Example evaluates_transport : evaluates visible client (Make (K 3)).
Proof.
  eapply EApply; [constructor|]. cbn. eapply ESuccCase with (n := 2); [reflexivity|].
  cbn. eapply ECast with (n := 3); constructor; reflexivity.
Qed.

Example needs_transport :
  check visible 1 (Make (Add next (K 0))) (Vec next) = false /\
  check visible 1 branch (Vec next) = true /\
  check visible 1 (Transport (Reflexive next) (Make (Add next (K 0)))) (Vec next) = false.
Proof. repeat split. Qed.

Example opacity :
  check hidden 0 client (Vec (K 3)) = false /\
  check hidden 0 client (Vec (Head 3)) = true /\
  check hidden 0 client (Vec (Head 4)) = false /\
  check visible 0 client (Vec (K 4)) = false.
Proof. repeat split. Qed.

Example scope :
  check visible 0 (Lambda (Make (LocalVar 1))) (Pi (Vec (LocalVar 1))) = false /\
  check visible 0 (Apply (Lambda (Lambda (Make (LocalVar 1)))) (K 4)) (Pi (Vec (K 4))) = true.
Proof. repeat split. Qed.

Example exact_level :
  check visible 0 (Universe 7) (Sort 8) = true /\
  check visible 0 (Universe 6) (Sort 8) = false /\
  check visible 0 (Universe 8) (Sort 9) = false.
Proof. repeat split. Qed.

Example width_conflict :
  recover None 7 (Word Byte) = Some (Lit Byte 7) /\
  recover None 7 (Vec (K 7)) = None /\
  check visible 0 (Lit Byte 7) (Word Short) = false /\
  check visible 0 (Lit Byte 256) (Word Byte) = false.
Proof. repeat split. Qed.

Definition three := Vec (Add (K 0) (Add (K 1) (K 2))).
Example reduction_budget :
  bounded visible 0 (Make (K 3)) three 2 = None /\
  bounded visible 0 (Make (K 3)) three 3 = Some true /\
  bounded visible 0 (Make (K 4)) three 3 = Some false.
Proof. repeat split. Qed.

Example distinct_answers :
  decide visible 0 (Explicit (Make (K 3))) three 2 = Exhausted /\
  decide visible 0 (Unsuffixed 4) three 2 = Ambiguous /\
  decide visible 0 OpenGoal three 2 = MissingProof /\
  decide visible 0 OtherLanguage three 2 = Unsupported /\
  decide visible 0 (Explicit (Make (K 4))) three 3 = Verdict false.
Proof. repeat split. Qed.

End TypingReview.
