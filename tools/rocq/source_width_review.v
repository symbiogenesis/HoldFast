(* SPDX-License-Identifier: Apache-2.0 *)
(* [Arithmetic checks](../../PLAN.md#q25tf). Independent statement types
   and controls bind the reference algorithm to its original propositions. *)
From Stdlib Require Import List ZArith Bool Lia.
Require Import source_width source_width_decide source_width_scope.
Import ListNotations Width WidthDecision.
Open Scope Z_scope.

Module WidthReview.

Definition range_sound : forall g t (e : expr g t) r x,
  valuation g r -> source e r = Some x -> fits t x = true := source_range.

Definition expressions : forall g t (a : expr g t) r,
  execute (lower_expr a) r = source a r := translation.

Theorem natural_subtraction : forall x y : nat,
  arithmetic SaturatingMinus (Z.of_nat x) (Z.of_nat y) = Z.of_nat (x - y).
Proof. intros x y. cbn [arithmetic]. lia. Qed.

Definition direct_semantics : forall g (p : formula g) r v,
  direct p r = Some v <-> means p r v := direct_exact.

Definition lowered_semantics : forall g (p : formula g) r v,
  compiled p r = Some v <-> means p r v := preserves_reflects.

Definition rounding : forall a b, b <> 0 ->
  let q := arithmetic Quotient a b in
  let r := arithmetic Remainder a b in
  a = b * q + r /\ Z.abs r < Z.abs b /\
  (0 <= a -> 0 <= r) /\ (a <= 0 -> r <= 0) := signed_rounding.

Definition signed_edge : forall g n,
  let t := Word true n in
  let lo := Literal g t (- (2 ^ Z.of_nat n)) in
  let neg := Literal g t (-1) in
  forall r, source (Apply g t Quotient lo neg) r = None /\
            source (Apply g t Remainder lo neg) r = Some 0 := signed_minimum.

Definition normalize_affine : forall g (a : linear g) r, valuation g r ->
  source (embed a) r = Some (intercept a + dot (coefficients a) r) := affine_exact.

Definition linear_semantics : forall g (p : condition g) r, valuation g r ->
  (means (render p) r true <-> interpreted p r) /\
  (means (render p) r false <-> ~ interpreted p r) /\
  (interpreted p r \/ ~ interpreted p r) := linear_exact.

Definition coverage : forall g r, In r (rows g) <-> Forall2 legal g r := exhaustive.

Definition witness_checked : forall g (p : formula g) r,
  replay p (Witness r) = true <-> valuation g r /\ ~ means p r true := witness_exact.

Definition arbitrary_replay : forall g (p : formula g) e,
  replay p e = true ->
  match e with
  | Cover _ => forall r, valuation g r -> means p r true
  | Witness r => valuation g r /\ ~ means p r true
  end := replay_sound.

Definition preprocessed : forall g (p : formula g) h (q : formula h),
  replay p (decide q) = true -> certifies p (decide q) := preprocessing.

Definition exact_cover : forall g (p : formula g),
  replay p (Cover (rows g)) = true <-> valid p := proof_exact.

Definition evidence : forall g (p : formula g), replay p (decide p) = true := checks.

Definition complete : forall g (p : formula g),
  decide p = Cover (rows g) <-> forall r, valuation g r -> means p r true := exact_decision.

Definition refutation : forall g (p : formula g),
  ~ valid p <-> exists r, decide p = Witness r /\ valuation g r /\ ~ means p r true := refutes.

Definition linear_complete : forall g (p : condition g),
  decide (render p) = Cover (rows g) <-> forall r, valuation g r -> interpreted p r := decide_linear.

Definition linear_replay : forall g (p : condition g) e,
  replay (render p) e = true ->
  match e with
  | Cover _ => forall r, valuation g r -> interpreted p r
  | Witness r => valuation g r /\ ~ interpreted p r
  end := replay_linear.

Definition fuel_sound : forall g (p : formula g) n e,
  answer p n = Some e -> e = decide p /\ replay p e = true := definitive.

Definition enough_fuel : forall g (p : formula g) n,
  (length (rows g) <= n)%nat -> answer p n = Some (decide p) := sufficient.

Definition i8 := Word true 7.
Definition u8 := Word false 7.
Definition i16 := Word true 15.
Definition add_one t := Defined (Apply [] t Plus (Literal [] t 127) (Literal [] t 1)).
Definition closed op a b := Apply [] i8 op (Literal [] i8 a) (Literal [] i8 b).

Example changed_width :
  decide (add_one i8) = Witness [] /\
  decide (add_one i16) = Cover [[]] /\
  replay (add_one i8) (decide (add_one i16)) = false.
Proof. vm_compute. repeat split. Qed.

Example changed_sign :
  decide (add_one u8) = Cover [[]] /\
  decide (Defined (Literal [] u8 (-1))) = Witness [].
Proof. vm_compute. split; reflexivity. Qed.

Example rounding_example :
  source (closed Quotient (-7) 3) [] = Some (-2) /\
  source (closed Remainder (-7) 3) [] = Some (-1).
Proof. vm_compute. split; reflexivity. Qed.

Example min_overflow :
  source (closed Quotient (-128) (-1)) [] = None /\
  source (closed Remainder (-128) (-1)) [] = Some 0.
Proof. vm_compute. split; reflexivity. Qed.

Example zero_divisor :
  compiled (Defined (closed Quotient 2 0)) [] = Some false /\
  compiled (Defined (closed Remainder 2 0)) [] = Some false.
Proof. vm_compute. split; reflexivity. Qed.

Example invalid_premise :
  let bad := Compare Equal (closed Quotient 2 0) (Literal [] i8 0) in
  compiled (When bad (add_one i16)) [] = None /\
  compiled (Neg bad) [] = None /\
  decide (When bad (add_one i16)) = Witness [].
Proof. vm_compute. repeat split. Qed.

Definition signed_domain := [full true 7].
Definition divisor := Slot signed_domain i8 O eq_refl.
Definition quotient := Apply signed_domain i8 Quotient (Literal signed_domain i8 1) divisor.
Definition guarded_query :=
  When (Neg (Compare Equal divisor (Literal signed_domain i8 0))) (Defined quotient).

Example guarded_division :
  decide guarded_query = Cover (rows signed_domain) /\
  decide (Defined quotient) = Witness [0].
Proof. vm_compute. split; reflexivity. Qed.

Example natural_cast :
  decide (Defined (Convert signed_domain i8 Natural divisor)) = Witness [-128] /\
  replay (Defined (Convert signed_domain i8 Natural divisor)) (Witness [0]) = false.
Proof. vm_compute. split; reflexivity. Qed.

Example nonlinear_guard :
  let product := Apply signed_domain i8 Times divisor divisor in
  direct (Defined product) [11] = Some true /\ direct (Defined product) [12] = Some false.
Proof. vm_compute. split; reflexivity. Qed.

Definition box := [Column Integer (-3) 3; Column Natural (-1) 1].
Definition x := Coordinate box Integer O eq_refl.
Definition y := Coordinate box Natural (S O) eq_refl.
Definition congruence := Atom (Congruent 4) (Sum (Scale (-4) x) y) y.
Definition zero := Constant box 0.
Definition implication :=
  Assuming (Atom AtMostValue zero x) (Conjunction congruence (Atom AtMostValue zero (Sum x y))).

Example static_alignment :
  decide (render implication) = Cover (rows box) /\
  replay (render implication) (decide (render implication)) = true.
Proof. vm_compute. split; reflexivity. Qed.

Example affine_failure :
  decide (render (Atom AtMostValue zero (Sum x y))) = Witness [-3; 0].
Proof. vm_compute. reflexivity. Qed.

Example clipped_bounds :
  rows [Column Natural (-1) 1; Column u8 254 256] =
    [[0; 254]; [0; 255]; [1; 254]; [1; 255]] /\
  rows [Column Integer 4 3] = [].
Proof. vm_compute. split; reflexivity. Qed.

Example truncated :
  replay (render implication) (Cover (tl (rows box))) = false.
Proof. vm_compute. reflexivity. Qed.

Example invalid_row :
  replay (Defined quotient) (Witness [0; 0]) = false /\
  replay (Defined (Convert signed_domain i8 Natural divisor)) (Witness [-129]) = false.
Proof. vm_compute. split; reflexivity. Qed.

Example forged_claim :
  replay (Defined quotient) (decide guarded_query) = false /\
  replay guarded_query (decide (Defined quotient)) = false.
Proof. vm_compute. split; reflexivity. Qed.

Example exhausted :
  answer (render implication) 13 = None /\
  answer (render implication) 14 = Some (Cover (rows box)) /\
  answer (Defined quotient) 128 = None /\
  answer (Defined quotient) 129 = Some (Witness [0]).
Proof. vm_compute. repeat split. Qed.

Definition scoped : forall g (ps tail : list (formula g)) q, Scope.bounds ps ->
  (decide (Scope.under (ps ++ tail) q) = Cover (rows g) <->
   forall r, @Scope.typed g r -> Scope.holds (ps ++ tail) q r) := @Scope.decision.

Definition checked_cover : forall g (ps tail : list (formula g)) q, Scope.bounds ps ->
  (Scope.cover (ps ++ tail) q = true <-> Scope.satisfied (ps ++ tail) q) := @Scope.coverage.

Definition checked_witness : forall g (ps : list (formula g)) q r,
  Scope.witness ps q r = true <->
  valuation g r /\ Forall (fun p => means p r true) ps /\ means q r false := @Scope.refutation.

Definition rejects : forall g (ps : list (formula g)) q r,
  Scope.witness ps q r = true -> ~ Scope.satisfied ps q := @Scope.rejects.

Definition short := [Column Natural 0 4].
Definition n := Slot short Natural O eq_refl.
Definition bound := Compare Less n (Literal short Natural 5).
Definition claim := Compare AtMostValue n (Literal short Natural 4).

Example outside : Scope.bounds [bound].
Proof.
  unfold Scope.bounds, bound, n, short. Scope.check_bounds.
Qed.

Example full_word : @Scope.bounds [full true 7; full false 63] [].
Proof. unfold Scope.bounds, full. Scope.check_bounds. Qed.

Example unjustified : ~ @Scope.bounds short [].
Proof.
  intros B. destruct (B [5]) as [S|V]; [repeat constructor|exact S|].
  inversion V. unfold legal in *. cbn [upper] in *. lia.
Qed.

Example checked_scope : Scope.satisfied [bound] claim.
Proof. apply (proj1 (Scope.coverage [bound] [] claim outside)). reflexivity. Qed.

Example undefined_is_not_false :
  let bad := Compare Equal (closed Quotient 2 0) (Literal [] i8 0) in
  Scope.witness [bad] (Neg (add_one i16)) [] = false /\
  Scope.witness [] bad [] = false /\ Scope.cover [bad] (add_one i16) = false.
Proof. vm_compute. repeat split. Qed.

End WidthReview.
