(* SPDX-License-Identifier: Apache-2.0 *)
(* [Lifetime coverage contract](../../docs/assurance/arena-lifetimes.md) *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.

Module ArenaCoverage.

Inductive Grant := Free | Pending | Cancelled.

(* A release denotes matched completion with quiescence or proved abort and drain. *)
Definition step (g : Grant) (e : nat) : option Grant :=
  match g, e with
  | _, 0 => Some g
  | Free, 1 => Some Free
  | Free, 2 => Some Pending
  | Pending, 3 => Some Cancelled
  | Pending, 4 | Cancelled, 4 => Some Free
  | _, _ => None
  end.

Record Row := row {
  bytes : nat;
  alignment : nat;
  first : nat;
  stop : nat
}.

(* Idle ticks with an outstanding grant occupy the buffer too. *)
Fixpoint covered (event : nat -> nat) (r : Row) (g : Grant) (t n : nat) : Prop :=
  match n with
  | 0 => g = Free
  | S k =>
      exists next, step g (event t) = Some next /\
        ((g <> Free \/ event t <> 0) -> first r <= t < stop r) /\
        covered event r next (S t) k
  end.

Fixpoint check_path (event : nat -> nat) (r : Row) (g : Grant) (t n : nat) : bool :=
  match n with
  | 0 => match g with Free => true | _ => false end
  | S k =>
      let e := event t in
      match step g e with
      | None => false
      | Some next =>
          (match g with Free => e =? 0 | _ => false end ||
           ((first r <=? t) && (t <? stop r))) &&
          check_path event r next (S t) k
      end
  end.

Lemma path_sound event r n :
  forall g t, check_path event r g t n = true -> covered event r g t n.
Proof.
  induction n as [|n IH]; intros g t H.
  - destruct g; simpl in *; congruence.
  - cbn [check_path] in H.
    destruct (step g (event t)) as [next|] eqn:E; [|discriminate].
    apply andb_true_iff in H as [Hv Hr].
    exists next; split; [exact E|].
    split; [|exact (IH _ _ Hr)].
    intros Hlive. apply orb_true_iff in Hv as [Hidle|Hrange].
    + destruct g; try discriminate.
      apply Nat.eqb_eq in Hidle. destruct Hlive; congruence.
    + apply andb_true_iff in Hrange as [Hl Hu].
      split; [apply Nat.leb_le|apply Nat.ltb_lt]; assumption.
Qed.

(* A witness can point to an idle tick in a pending or cancelled transfer. *)
Inductive occupied (event : nat -> nat) : Grant -> nat -> nat -> nat -> Prop :=
  | at_tick g t k :
      g <> Free \/ event t <> 0 -> occupied event g t (S k) t
  | later g t k next tick :
      step g (event t) = Some next ->
      occupied event next (S t) k tick -> occupied event g t (S k) tick.

Lemma covered_tick event g t n tick r :
  occupied event g t n tick -> covered event r g t n ->
  first r <= tick < stop r.
Proof.
  intros H. induction H as [g t k Hlive|g t k next tick E _ IH].
  - intros [u [_ [Hrange _]]]. exact (Hrange Hlive).
  - intros [u [Estep [_ Htail]]]. rewrite E in Estep.
    injection Estep as Eq. subst u. exact (IH Htail).
Qed.

Section Contract.
Context (buffers scenarios ticks capacity : nat) (size align : nat -> nat)
        (event : nat -> nat -> nat -> nat) (pool : nat) (rows : list Row).

Definition represents : Prop :=
  capacity = pool /\ length rows = buffers /\
  forall i, i < buffers ->
    exists r, nth_error rows i = Some r /\
      size i = bytes r /\ align i = alignment r /\
      first r < stop r /\ stop r <= ticks /\
      forall p, p < scenarios -> covered (event i p) r Free 0 ticks.

Definition check_row (i : nat) : bool :=
  match nth_error rows i with
  | None => false
  | Some r =>
      (size i =? bytes r) && (align i =? alignment r) &&
      (first r <? stop r) && (stop r <=? ticks) &&
      forallb (fun p => check_path (event i p) r Free 0 ticks) (seq 0 scenarios)
  end.

Definition check : bool :=
  (capacity =? pool) && (length rows =? buffers) &&
  forallb check_row (seq 0 buffers).

Theorem check_sound : check = true -> represents.
Proof.
  unfold check, represents. rewrite !andb_true_iff, !Nat.eqb_eq.
  intros [[Hcap Hlen] Hall]. split; [exact Hcap|]. split; [exact Hlen|].
  intros i Hi. apply forallb_forall with (x := i) in Hall.
  2: { apply in_seq. split; [apply Nat.le_0_l|exact Hi]. }
  unfold check_row in Hall.
  destruct (nth_error rows i) as [r|] eqn:E; [|discriminate].
  rewrite !andb_true_iff, !Nat.eqb_eq, Nat.ltb_lt, Nat.leb_le in Hall.
  destruct Hall as [[[[Hsize Halign] Hfirst] Hstop] Hpaths].
  exists r. repeat split; try assumption; try reflexivity.
  intros p Hp. apply path_sound. apply forallb_forall with (x := p) in Hpaths.
  - exact Hpaths.
  - apply in_seq. split; [apply Nat.le_0_l|exact Hp].
Qed.
(* ArenaPlan's half-open interval test must see every simultaneous use. *)
Definition preserves_conflicts : Prop :=
  forall p i j t, p < scenarios -> i < buffers -> j < buffers ->
    occupied (event i p) Free 0 ticks t ->
    occupied (event j p) Free 0 ticks t ->
    exists a b, nth_error rows i = Some a /\ nth_error rows j = Some b /\
      first a < stop b /\ first b < stop a.

Theorem coverage_sound : check = true -> represents /\ preserves_conflicts.
Proof.
  intro H. apply check_sound in H. split; [exact H|].
  destruct H as [_ [_ Hrows]].
  intros p i j t Hp Hi Hj Oi Oj.
  destruct (Hrows i Hi) as [a [Ha [_ [_ [_ [_ Hleft]]]]]].
  destruct (Hrows j Hj) as [b [Hb [_ [_ [_ [_ Hright]]]]]].
  destruct (covered_tick _ _ _ _ _ _ Oi (Hleft p Hp)) as [La Ua].
  destruct (covered_tick _ _ _ _ _ _ Oj (Hright p Hp)) as [Lb Ub].
  exists a, b. split; [exact Ha|]. split; [exact Hb|].
  split; [exact (Nat.le_lt_trans _ _ _ La Ub)|exact (Nat.le_lt_trans _ _ _ Lb Ua)].
Qed.
End Contract.
End ArenaCoverage.
