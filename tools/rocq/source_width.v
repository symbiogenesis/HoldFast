(* SPDX-License-Identifier: Apache-2.0 *)
(* [Bounded arithmetic](../../docs/language/core-design.md#refinement-effects-and-staging)
   on finite input boxes. Intermediate mathematical integers are unbounded.
   The fragment uses the [ordinary operations](../../docs/language/first-release.md#primitive-semantics),
   proved casts and explicit definedness atoms. A width parameter n means n+1
   bits. The two operands always have exactly the same representation. *)
From Stdlib Require Import List ZArith Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Module Width.

Inductive scalar := Integer | Natural | Word (signed : bool) (top : nat).

Definition minimum (signed : bool) (top : nat) :=
  if signed then -(2 ^ Z.of_nat top) else 0.
Definition maximum (signed : bool) (top : nat) :=
  2 ^ Z.of_nat (if signed then top else S top) - 1.

Record column := Column { kind : scalar; lower : Z; upper : Z }.
Definition full signed top :=
  Column (Word signed top) (minimum signed top) (maximum signed top).

Definition fits t x : bool :=
  match t with
  | Integer => true
  | Natural => 0 <=? x
  | Word s n => (minimum s n <=? x) && (x <=? maximum s n)
  end.

Definition legal (c : column) x :=
  lower c <= x <= upper c /\ fits (kind c) x = true.
Definition valuation g r := Forall2 legal g r.

Inductive operation := Plus | Minus | Times | Quotient | Remainder | SaturatingMinus.

Definition arithmetic op x y :=
  match op with
  | Plus => x + y | Minus => x - y | Times => x * y
  | Quotient => Z.quot x y | Remainder => Z.rem x y
  | SaturatingMinus => Z.max 0 (x - y)
  end.

Definition guarded op (y : Z) :=
  match op with
  | Quotient | Remainder => negb (y =? 0)
  | _ => true
  end.

Inductive expr (g : list column) : scalar -> Type :=
| Literal (t : scalar) (x : Z) : expr g t
| Slot (t : scalar) (i : nat)
    (in_scope : nth_error (map kind g) i = Some t) : expr g t
| Convert (from to : scalar) (a : expr g from) : expr g to
| Apply (t : scalar) (op : operation) (a b : expr g t) : expr g t.

Definition accept t x := if fits t x then Some x else None.

Fixpoint source {g t} (e : expr g t) (r : list Z) : option Z :=
  match e with
  | Literal _ s x => accept s x
  | Slot _ _ i _ => nth_error r i
  | Convert _ _ s a =>
      match source a r with Some x => accept s x | None => None end
  | Apply _ s op a b =>
      match source a r, source b r with
      | Some x, Some y =>
          if guarded op y then accept s (arithmetic op x y) else None
      | _, _ => None
      end
  end.

Lemma lookup_legal : forall g r, valuation g r -> forall i t x,
  nth_error (map kind g) i = Some t -> nth_error r i = Some x -> fits t x = true.
Proof.
  intros g r H. induction H; intros [|i] t v A B; simpl in *; try discriminate.
  - inversion A; inversion B; subst. apply H.
  - eapply IHForall2; eauto.
Qed.

Theorem source_range : forall g t (e : expr g t) r x,
  valuation g r -> source e r = Some x -> fits t x = true.
Proof.
  intros g t e r x V. destruct e; simpl.
  - unfold accept. destruct (fits t x0) eqn:E; congruence.
  - eapply lookup_legal; eauto.
  - destruct (source e r) as [a|]; [|discriminate].
    unfold accept. destruct (fits to a) eqn:E; congruence.
  - destruct (source e1 r), (source e2 r); try discriminate.
    destruct (guarded op z0); [|discriminate].
    unfold accept. destruct (fits t (arithmetic op z z0)) eqn:E; congruence.
Qed.

(* Erase sort indices to integer instructions. Both division instructions are
   total here. The explicit nonzero instruction supplies the missing check. *)
Inductive code :=
| Const (x : Z)
| Read (i : nat)
| AtLeast (lo : Z) (a : code)
| AtMost (hi : Z) (a : code)
| Nonzero (a : code)
| Compute (op : operation) (a b : code).

Fixpoint execute (a : code) (r : list Z) : option Z :=
  match a with
  | Const x => Some x
  | Read i => nth_error r i
  | AtLeast lo b =>
      match execute b r with Some x => if lo <=? x then Some x else None | _ => None end
  | AtMost hi b =>
      match execute b r with Some x => if x <=? hi then Some x else None | _ => None end
  | Nonzero b =>
      match execute b r with Some x => if x =? 0 then None else Some x | _ => None end
  | Compute op b c =>
      match execute b r, execute c r with
      | Some x, Some y => Some (arithmetic op x y)
      | _, _ => None
      end
  end.

Definition constrain s a :=
  match s with
  | Integer => a
  | Natural => AtLeast 0 a
  | Word sign top => AtMost (maximum sign top) (AtLeast (minimum sign top) a)
  end.

Fixpoint lower_expr {g t} (a : expr g t) : code :=
  match a with
  | Literal _ s x => constrain s (Const x)
  | Slot _ _ i _ => Read i
  | Convert _ _ s b => constrain s (lower_expr b)
  | Apply _ s op b c =>
      let divisor := match op with
                     | Quotient | Remainder => Nonzero (lower_expr c)
                     | _ => lower_expr c
                     end in
      constrain s (Compute op (lower_expr b) divisor)
  end.

Lemma constrain_exact : forall s a r,
  execute (constrain s a) r =
  match execute a r with Some x => accept s x | None => None end.
Proof.
  intros [| |b n] a r; cbn [constrain execute]; destruct (execute a r);
    unfold accept; cbn [fits]; try reflexivity.
  destruct (minimum b n <=? z); reflexivity.
Qed.

Theorem translation : forall g t (a : expr g t) r,
  execute (lower_expr a) r = source a r.
Proof.
  intros g t a. induction a; intro r; cbn [source lower_expr].
  - rewrite constrain_exact. reflexivity.
  - reflexivity.
  - rewrite constrain_exact, IHa. reflexivity.
  - rewrite constrain_exact. destruct op; cbn [execute guarded]; rewrite IHa1, IHa2;
      destruct (source a1 r), (source a2 r); try reflexivity;
      destruct (z0 =? 0); reflexivity.
Qed.

Inductive comparison := Equal | Less | AtMostValue | Congruent (modulus : positive).

Definition related c x y : Prop :=
  match c with
  | Equal => x = y | Less => x < y | AtMostValue => x <= y
  | Congruent m => (Z.pos m | x - y)
  end.

Definition test c x y :=
  match c with
  | Equal => x =? y | Less => x <? y | AtMostValue => x <=? y
  | Congruent m => ((x - y) mod Z.pos m =? 0)
  end.

Lemma test_exact : forall c x y, test c x y = true <-> related c x y.
Proof.
  intros [] x y; simpl.
  - apply Z.eqb_eq.
  - apply Z.ltb_lt.
  - apply Z.leb_le.
  - rewrite Z.eqb_eq. apply Z.mod_divide. discriminate.
Qed.

Inductive formula (g : list column) :=
| Defined (t : scalar) (a : expr g t)
| Compare (t : scalar) (c : comparison) (a b : expr g t)
| Neg (p : formula g)
| Both (p q : formula g)
| When (premise conclusion : formula g).

Arguments Defined {g t}.
Arguments Compare {g t}.
Arguments Neg {g}.
Arguments Both {g}.
Arguments When {g}.

(* Undefined comparisons have neither truth value. In particular an unsafe
   premise does not prove its conclusion. Only a false premise skips the
   conclusion. A definedness query itself always has an answer. *)
Fixpoint means {g} (p : formula g) (r : list Z) (v : bool) : Prop :=
  match p with
  | Defined a => if v then exists x, source a r = Some x else source a r = None
  | Compare c a b =>
      exists x y, source a r = Some x /\ source b r = Some y /\
                  (if v then related c x y else ~ related c x y)
  | Neg a => means a r (negb v)
  | Both a b =>
      (means a r false /\ v = false) \/ (means a r true /\ means b r v)
  | When a b =>
      (means a r false /\ v = true) \/ (means a r true /\ means b r v)
  end.

Fixpoint evaluate {g} (run : forall t, expr g t -> list Z -> option Z)
    (p : formula g) (r : list Z) : option bool :=
  match p with
  | Defined a =>
      Some (match run _ a r with Some _ => true | None => false end)
  | Compare c a b =>
      match run _ a r, run _ b r with
      | Some x, Some y => Some (test c x y)
      | _, _ => None
      end
  | Neg a => option_map negb (evaluate run a r)
  | Both a b =>
      match evaluate run a r with
      | Some true => evaluate run b r
      | other => other
      end
  | When a b =>
      match evaluate run a r with
      | Some true => evaluate run b r
      | Some false => Some true
      | None => None
      end
  end.

Definition direct {g} := @evaluate g (@source g).
Definition compiled {g} := @evaluate g (fun t e => execute (lower_expr e)).

Lemma direct_exact : forall g (p : formula g) r v,
  direct p r = Some v <-> means p r v.
Proof.
  intros g p. unfold direct. induction p; intros r v; cbn [evaluate means].
  - destruct (source a r), v; simpl; split; intro H; try congruence; eauto.
    destruct H as [x H]; discriminate.
  - destruct (source a r), (source b r); try
      (split; [discriminate|intros [? [? [A [B _]]]]; congruence]).
    destruct v; simpl.
    + split.
      * intro H; injection H as E. apply test_exact in E. eauto.
      * intros [x [y [A [B C]]]]. inversion A; inversion B; subst.
        rewrite (proj2 (test_exact _ _ _) C). reflexivity.
    + split.
      * intro H; injection H as E. exists z, z0. repeat split; auto.
        intro F. apply test_exact in F. congruence.
      * intros [x [y [A [B C]]]]. inversion A; inversion B; subst.
        destruct (test c x y) eqn:E; [apply test_exact in E; contradiction|reflexivity].
  - rewrite <- IHp. destruct (evaluate (@source g) p r) as [[]|], v; simpl; intuition congruence.
  - rewrite <- !IHp1, <- IHp2. destruct (evaluate (@source g) p1 r) as [[]|], v; intuition congruence.
  - rewrite <- !IHp1, <- IHp2. destruct (evaluate (@source g) p1 r) as [[]|], v; intuition congruence.
Qed.

Theorem compile_exact : forall g (p : formula g) r, compiled p r = direct p r.
Proof.
  intros g p r. unfold compiled, direct.
  induction p; cbn [evaluate]; rewrite ?translation, ?IHp, ?IHp1, ?IHp2; reflexivity.
Qed.

Theorem preserves_reflects : forall g (p : formula g) r v,
  compiled p r = Some v <-> means p r v.
Proof. intros. rewrite compile_exact. apply direct_exact. Qed.

Definition valid {g} (p : formula g) := forall r, valuation g r -> means p r true.
Definition counter {g} (p : formula g) r := valuation g r /\ ~ means p r true.

Theorem signed_rounding : forall a b, b <> 0 ->
  let q := arithmetic Quotient a b in
  let r := arithmetic Remainder a b in
  a = b * q + r /\ Z.abs r < Z.abs b /\
  (0 <= a -> 0 <= r) /\ (a <= 0 -> r <= 0).
Proof.
  intros a b H. cbn [arithmetic].
  repeat split; auto using Z.quot_rem, Z.rem_bound_abs, Z.rem_nonneg, Z.rem_nonpos.
Qed.

Local Ltac split_bounds :=
  repeat match goal with
  | |- context [ ?a <=? ?b ] => destruct (Z.leb_spec a b); try lia
  end.

Theorem signed_minimum : forall g top,
  let t := Word true top in
  let lo := Literal g t (minimum true top) in
  let neg := Literal g t (-1) in
  forall r, source (Apply g t Quotient lo neg) r = None /\
            source (Apply g t Remainder lo neg) r = Some 0.
Proof.
  intros g top t lo neg r.
  assert (H : 0 < 2 ^ Z.of_nat top) by (apply Z.pow_pos_nonneg; lia).
  unfold lo, neg, t. cbn [source].
  assert (A : accept (Word true top) (minimum true top) = Some (minimum true top)).
  { unfold accept. unfold fits, minimum, maximum.
    split_bounds.
    reflexivity. }
  assert (B : accept (Word true top) (-1) = Some (-1)).
  { unfold accept. unfold fits, minimum, maximum.
    split_bounds. reflexivity. }
  rewrite A, B. cbn [guarded arithmetic].
  change (-1) with (- (1:Z)).
  rewrite Z.quot_opp_r, Z.rem_opp_r, Z.quot_1_r, Z.rem_1_r by discriminate.
  unfold accept. unfold fits, minimum, maximum. rewrite Z.opp_involutive.
  split_bounds.
  split; reflexivity.
Qed.

(* The affine sublanguage has its own independent semantics as a constant
   and a vector of integer coefficients. A coordinate projects its exact
   mathematical value. Products use only static coefficients. Finite-box
   completeness for richer terms gives no automatic nonlinear rule. *)
Inductive linear (g : list column) :=
| Constant (z : Z)
| Coordinate (t : scalar) (i : nat) (scope : nth_error (map kind g) i = Some t)
| Sum (a b : linear g)
| Scale (k : Z) (a : linear g).

Arguments Sum {g}.
Arguments Scale {g}.

Fixpoint embed {g} (a : linear g) : expr g Integer :=
  match a with
  | Constant _ z => Literal g Integer z
  | Coordinate _ t i scope => Convert g t Integer (Slot g t i scope)
  | Sum b c => Apply g Integer Plus (embed b) (embed c)
  | Scale k b => Apply g Integer Times (Literal g Integer k) (embed b)
  end.

Fixpoint intercept {g} (a : linear g) :=
  match a with
  | Constant _ z => z
  | Coordinate _ _ _ _ => 0
  | Sum b c => intercept b + intercept c
  | Scale k b => k * intercept b
  end.

Fixpoint coefficients {g} (a : linear g) : nat -> Z :=
  match a with
  | Constant _ _ => fun _ => 0
  | Coordinate _ _ i _ => fun j => if Nat.eqb i j then 1 else 0
  | Sum b c => fun j => coefficients b j + coefficients c j
  | Scale k b => fun j => k * coefficients b j
  end.

Fixpoint dot (w : nat -> Z) (r : list Z) :=
  match r with
  | [] => 0
  | x :: rest => w O * x + dot (fun j => w (S j)) rest
  end.

Definition affine {g} (a : linear g) r := intercept a + dot (coefficients a) r.

Lemma dot_zero : forall r, dot (fun _ => 0) r = 0.
Proof. induction r; cbn [dot]; [reflexivity|rewrite IHr; ring]. Qed.

Lemma dot_add : forall r u v,
  dot (fun j => u j + v j) r = dot u r + dot v r.
Proof.
  induction r; intros; cbn [dot]; [ring|].
  rewrite (IHr (fun j => u (S j)) (fun j => v (S j))). ring.
Qed.

Lemma dot_scale : forall r k u, dot (fun j => k * u j) r = k * dot u r.
Proof.
  induction r; intros; cbn [dot]; [ring|].
  rewrite (IHr k (fun j => u (S j))). ring.
Qed.

Lemma dot_slot : forall g r, valuation g r -> forall i t,
  nth_error (map kind g) i = Some t ->
  nth_error r i = Some (dot (fun j => if Nat.eqb i j then 1 else 0) r).
Proof.
  intros g r V. induction V; intros [|i] t A; simpl in A; try discriminate.
  - cbn [nth_error dot Nat.eqb]. rewrite dot_zero. f_equal. ring.
  - cbn [nth_error dot Nat.eqb]. rewrite (IHV i t A). reflexivity.
Qed.

Theorem affine_exact : forall g (a : linear g) r,
  valuation g r -> source (embed a) r = Some (affine a r).
Proof.
  intros g a r V. unfold affine. induction a;
    cbn [source embed intercept coefficients].
  - rewrite dot_zero, Z.add_0_r. reflexivity.
  - rewrite (dot_slot g r V i t scope). reflexivity.
  - rewrite IHa1, IHa2, dot_add. cbn [guarded accept fits arithmetic]. f_equal. ring.
  - rewrite IHa, dot_scale. cbn [guarded accept fits arithmetic]. f_equal. ring.
Qed.

Inductive condition (g : list column) :=
| Atom (c : comparison) (a b : linear g)
| Complement (p : condition g)
| Conjunction (p q : condition g)
| Assuming (p q : condition g).

Arguments Atom {g}.
Arguments Complement {g}.
Arguments Conjunction {g}.
Arguments Assuming {g}.

Fixpoint interpreted {g} (p : condition g) r : Prop :=
  match p with
  | Atom c a b => related c (affine a r) (affine b r)
  | Complement a => ~ interpreted a r
  | Conjunction a b => interpreted a r /\ interpreted b r
  | Assuming a b => interpreted a r -> interpreted b r
  end.

Fixpoint render {g} (p : condition g) :=
  match p with
  | Atom c a b => Compare c (embed a) (embed b)
  | Complement a => Neg (render a)
  | Conjunction a b => Both (render a) (render b)
  | Assuming a b => When (render a) (render b)
  end.

Theorem linear_exact : forall g (p : condition g) r, valuation g r ->
  (means (render p) r true <-> interpreted p r) /\
  (means (render p) r false <-> ~ interpreted p r) /\
  (interpreted p r \/ ~ interpreted p r).
Proof.
  intros g p r V. assert (T : true = true) by reflexivity. assert (F : false = false) by reflexivity.
  assert (N : true <> false) by discriminate. assert (M : false <> true) by discriminate.
  induction p; cbn [render interpreted means]; try tauto.
  rewrite (affine_exact _ a _ V), (affine_exact _ b _ V).
  split.
  - split; [intros [x [y [A [B C]]]]; congruence|intro; eauto].
  - split.
    + split; [intros [x [y [A [B C]]]]; congruence|intro; eauto].
    + rewrite <- test_exact. destruct (test _ _ _); intuition congruence.
Qed.

End Width.
