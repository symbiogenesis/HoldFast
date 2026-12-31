(* SPDX-License-Identifier: Apache-2.0 *)
(* Independent statement inventory and [distinguishing cases](../../PLAN.md#q25ta).
   The package is replayed together, without an assumed primitive interface. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
Require Import source_typing_index source_typing source_typing_beta.
Require Import source_typing_mixed source_typing_substitution source_typing_closures.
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

Import Mixed MixedReduction Closures ListNotations.

Definition arrow_inversion : forall env A B X, same env (Arrow A B) X <->
  exists C D, X = Arrow C D /\ same env A C /\ same env B D.
Proof.
  split.
  - intro H. inversion H; subst. do 2 eexists. split; [reflexivity|easy].
  - intros [C [D [-> [H K]]]]. constructor; assumption.
Qed.
Definition sigma_inversion : forall env A X, same env (Sigma A) X <->
  exists B, X = Sigma B /\ same env A B.
Proof.
  split.
  - intro H. inversion H; subst. eexists. split; [reflexivity|assumption].
  - intros [B [-> H]]. constructor; assumption.
Qed.
Definition mixed_synthesis : forall env d g t A,
  Mixed.infer env d g t = Some A <-> Mixed.derives env d g t A := Mixed.exact_synthesis.
Definition mixed_checking : forall env d g t A,
  Mixed.check env d g t A = true <-> Mixed.typed env d g t A := Mixed.checker_exact.
Definition mixed_formation : forall env d g t A,
  Mixed.check env d g t A = true -> formed d A := Mixed.checked_formed.
Definition mixed_coherence : forall env d g t A B,
  Mixed.typed env d g t A -> Mixed.typed env d g t B -> same env A B := Mixed.coherent.
Definition original_fragment : forall env t d g,
  Mixed.infer env d g (embed t) = SourceTyping.infer env d t := conservative.
Definition mixed_substitution : forall env d g t A, has env d g t A ->
  forall e h s f, (forall i, i < d -> scoped e (s i)) ->
  (forall i B, nth_error g i = Some B -> has env e h (f i) (subst s B)) ->
  has env e h (transform replacement s f t) (subst s A) := MixedReduction.substitution.
Definition mixed_preservation : forall env d g t u A,
  redex t u -> Mixed.typed env d g t A -> Mixed.typed env d g u A := MixedReduction.preservation.
Definition logical_substitution : forall env h A s r q,
  (forall i, interp env h r (s i) = q i) ->
  forall v, member env h r (subst s A) v <-> member env h q A v := Closures.substitute.
Definition closing_evaluation : forall env h d g t A, Mixed.check env d g t A = true ->
  forall r vs, closing env h r g vs -> exists v k,
    member env h r A v /\ forall fuel, k <= fuel -> eval env h fuel r vs (Run t) = Some v := total.
Definition evaluation_preserves : forall env h d g t A, Mixed.check env d g t A = true ->
  forall r vs, closing env h r g vs -> forall v k,
    eval env h k r vs (Run t) = Some v -> member env h r A v := preserves.
Definition evaluation_unique : forall env h r vs j u v,
  Closures.finishes env h r vs j u -> Closures.finishes env h r vs j v -> u = v := Closures.unique.
Definition vector_canonical : forall env t x, Mixed.check env 0 [] t (Vec x) = true ->
  transparent env x -> exists n, norm env x = K n /\
  forall h, exists k, forall fuel, k <= fuel ->
    eval env h fuel empty [] (Run t) = Some (Data n) := Closures.canonical.
Definition mixed_consistency : forall env t, ~ Mixed.typed env 0 [] t Void := Closures.consistent.
Definition omission_exact : forall q A t,
  Mixed.recover A q = Some t <-> omission A q t := Mixed.recovery.
Definition omission_unique : forall A q t u, omission A q t -> omission A q u -> t = u.
Proof. intros A q t u E F. apply Mixed.recovery in E, F. congruence. Qed.
Definition mixed_answers : forall env d g q A fuel b, Mixed.decide env d g q A fuel = Verdict b ->
  exists t, omission A q t /\ (b = true <-> Mixed.typed env d g t A) /\
            (b = false <-> ~ Mixed.typed env d g t A) := Mixed.definitive.
Definition mixed_budget : forall env d g q A t, omission A q t ->
  forall fuel, Mixed.decide env d g q A fuel =
  if limit env d g t A <=? fuel then Verdict (Mixed.check env d g t A) else Exhausted :=
  Mixed.exact_budget.
Definition mixed_stable : forall env d g A q t, omission A q t ->
  exists k, forall fuel, k <= fuel ->
    Mixed.decide env d g q A fuel = Verdict (Mixed.check env d g t A) := Mixed.sufficient.

Definition family := Vec (LocalVar 0).
Definition repeat_unit := Bind (Rec (LocalVar 0) family (Build (K 0)) (Extend (Var 0))).
Definition packed := Pair family (Head 4) (Supply repeat_unit (Head 4)).
Definition rewrap := Unpack (Sigma family) packed
  (Pair family (LocalVar 0)
    (Call (Fn family (Var 0)) (Var 0))).
Definition transported := Call
  (Fn (Eq (Add (K 4) (K 0)) (K 4)) (Cast (Var 0) (Supply repeat_unit (K 4))))
  (Supply (Bind (ZeroRight (LocalVar 0))) (Head 4)).

Example guarded : Mixed.check hidden 0 [] repeat_unit (Pi family) = true /\
  Mixed.check visible 0 [] (Rec (K 3) family (Build (K 0)) (Var 0)) (Vec (K 3)) = false /\
  Mixed.check visible 0 [] (Rec (K 3) family (Build (K 0)) (Var 1)) (Vec (K 3)) = false /\
  Mixed.check visible 0 [] (Rec (K 3) family (Var 0) (Extend (Var 0))) (Vec (K 3)) = false.
Proof. repeat split. Qed.

Example mixed_scope : Mixed.check hidden 0 [] rewrap (Sigma family) = true /\
  eval visible empty 16 empty [] (Run rewrap) = Some (Packed 4 (Data 4)) /\
  Mixed.check visible 0 [] (Unpack family packed (Var 0)) family = false /\
  Mixed.check visible 0 [family] (Build (K 0)) (Vec (K 0)) = false /\
  Mixed.check visible 1 [family] (Bind (Var 0)) (Pi (Vec (LocalVar 1))) = true /\
  Mixed.check visible 1 [family] (Bind (Var 0)) (Pi family) = false.
Proof. repeat split. Qed.

Example mixed_transport : Mixed.check visible 0 [] transported (Vec (K 4)) = true /\
  Mixed.check hidden 0 [] transported (Vec (K 4)) = false /\
  eval visible empty 4 empty [] (Run transported) = None /\
  eval visible empty 16 empty [] (Run transported) = Some (Data 4).
Proof. repeat split. Qed.

Definition inferred := Indexed (Function (Pack (LocalVar 0) (Bare 7))).
Definition expected := Pi (Arrow family (Sigma (Word Byte))).
Example mixed_inference :
  Mixed.recover expected inferred = Some (Bind (Fn family (Pair (Word Byte) (LocalVar 0) (Literal Byte 7)))) /\
  Mixed.decide visible 0 [] inferred expected 3 = Exhausted /\
  Mixed.decide visible 0 [] inferred expected 4 = Verdict true /\
  Mixed.decide visible 0 [] (Function (Written (Literal Short 7))) (Arrow Void (Word Byte)) 4 = Verdict false /\
  Mixed.decide visible 0 [] (Function (Bare 7)) (Pi family) 4 = Ambiguous.
Proof. repeat split. Qed.

Definition call_previous := Supply (Var 0) (Add (LocalVar 0) (K 0)).
Definition callback := Bind (Fn (Pi family) (Cast (ZeroRight (LocalVar 0)) call_previous)).
Example higher_order :
  Mixed.check hidden 0 [] callback (Pi (Arrow (Pi family) family)) = true /\
  Mixed.check hidden 0 [] (Bind (Fn (Pi family) call_previous)) (Pi (Arrow (Pi family) family)) = false /\
  eval visible empty 16 empty [] (Run (Call (Supply callback (K 4)) repeat_unit)) = Some (Data 4).
Proof. repeat split. Qed.

Example no_capture :
  transform replacement (plug (LocalVar 0)) (open_value (Var 0))
    (Bind (Fn (Vec (LocalVar 1)) (Var 1))) = Bind (Fn (Vec (LocalVar 1)) (Var 1)) /\
  redex (Rec (K 2) family (Build (K 0)) (Extend (Var 0)))
        (Extend (Rec (K 1) family (Build (K 0)) (Extend (Var 0)))).
Proof. split; [reflexivity|apply Step]. Qed.

End TypingReview.
