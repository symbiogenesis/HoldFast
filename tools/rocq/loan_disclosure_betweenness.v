(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List ZArith Lia.
Import ListNotations.
Open Scope Z_scope.

Module LoanDisclosureBetweenness.

(* On a finite public inventory, sorting distinct ranks gives a complete close order. *)
Definition injective {A : Type} (rank : A -> Z) :=
  forall x y, rank x = rank y -> x = y.

Theorem one_edge_two_orders : forall A (rank : A -> Z), injective rank ->
  forall x y, x <> y -> rank x < rank y \/ - rank x < - rank y.
Proof.
  intros A rank Hinj x y Hne.
  assert (rank x <> rank y) by (intro Heq; apply Hne, Hinj, Heq).
  lia.
Qed.

Record triple := Triple { left_name : nat; middle_name : nat; right_name : nat }.

Definition between (rank : nat -> Z) (t : triple) :=
  let a := rank (left_name t) in let b := rank (middle_name t) in
  let c := rank (right_name t) in a < b < c \/ c < b < a.

Inductive handle := Original (name : nat) | Auxiliary (index : nat) (side : bool).
Definition route := ((handle * handle) * (handle * handle))%type.
Definition flip (r : route) : route :=
  let '((a,b),(p,q)) := r in ((b,a),(q,p)).
Definition permits (rank : handle -> Z) (r : route) :=
  let '((a,b),(p,q)) := r in rank a < rank b /\ rank p < rank q.

Definition gadget (i : nat) (t : triple) : list route :=
  let aux := (Auxiliary i false, Auxiliary i true) in
  let ab := ((Original (left_name t), Original (middle_name t)), aux) in
  let bc := ((Original (middle_name t), Original (right_name t)), aux) in
  [ab; flip ab; bc; flip bc].

Definition matching (r : route) :=
  let '((a,b),(p,q)) := r in
  a <> b /\ p <> q /\ a <> p /\ a <> q /\ b <> p /\ b <> q.

Theorem gadget_has_two_disjoint_edges : forall i t,
  left_name t <> middle_name t -> middle_name t <> right_name t ->
  forall r, In r (gadget i t) -> matching r.
Proof.
  intros i [a b c] Hab Hbc r Hr. cbn in Hab, Hbc.
  destruct Hr as [<-|[<-|[<-|[<-|[]]]]]; cbn; repeat split; congruence.
Qed.

Definition covers (ts : list triple) (first second : handle -> Z) :=
  forall i t, nth_error ts i = Some t ->
    forall r, In r (gadget i t) -> permits first r \/ permits second r.

(* Doubled original ranks leave odd ranks free. Each constraint gets its own
   two odd ranks, ordered by its first comparison in the source solution. *)
Definition ascending (ts : list triple) (rank : nat -> Z) (i : nat) : bool :=
  match nth_error ts i with
  | Some t => Z.ltb (rank (left_name t)) (rank (middle_name t))
  | None => false
  end.

Definition extend (ts : list triple) (rank : nat -> Z) (h : handle) : Z :=
  match h with
  | Original n => 2 * rank n
  | Auxiliary i side =>
    4 * Z.of_nat i + (if Bool.eqb side (ascending ts rank i) then 3 else 1)
  end.

Lemma extend_injective : forall ts rank, injective rank -> injective (extend ts rank).
Proof.
  intros ts rank Hinj [x|i s] [y|j t]; unfold extend.
  - intro H. f_equal. apply Hinj. lia.
  - destruct (Bool.eqb t (ascending ts rank j)); lia.
  - destruct (Bool.eqb s (ascending ts rank i)); lia.
  - intro H.
    assert (E : Z.of_nat i = Z.of_nat j).
    { destruct (Bool.eqb s (ascending ts rank i)), (Bool.eqb t (ascending ts rank j)); lia. }
    apply Nat2Z.inj in E. subst j.
    destruct (ascending ts rank i), s, t; cbn in H; try reflexivity; lia.
Qed.

Lemma rising_gadget_covered : forall ts rank i t,
  nth_error ts i = Some t -> between rank t ->
  forall r, In r (gadget i t) ->
    permits (extend ts rank) r \/ permits (fun h => - extend ts rank h) r.
Proof.
  intros ts rank i [a b c] Hindex Hbetween r Hr.
  change (rank a < rank b < rank c \/ rank c < rank b < rank a) in Hbetween.
  destruct Hr as [<-|[<-|[<-|[<-|[]]]]];
    unfold permits, flip, extend, ascending; rewrite Hindex;
    cbn [left_name middle_name right_name];
    destruct (Z.ltb_spec (rank a) (rank b)); cbn [Bool.eqb]; lia.
Qed.

(* Opposite routes cannot use the same schedule. In either schedule, the
   real comparison and the private pair therefore have the same orientation. *)
Lemma opposite_pair_forces_agreement : forall a b p q a' b' p' q' : Z,
  (a < b /\ p < q \/ a' < b' /\ p' < q') ->
  (b < a /\ q < p \/ b' < a' /\ q' < p') ->
  (a < b /\ p < q \/ b < a /\ q < p).
Proof. intros. lia. Qed.

Lemma extract_between : forall ts first second, covers ts first second ->
  forall i t, nth_error ts i = Some t -> between (fun n => first (Original n)) t.
Proof.
  intros ts first second Hcover i [a b c] Hindex.
  specialize (Hcover i _ Hindex).
  set (aux := (Auxiliary i false, Auxiliary i true)).
  set (ab := ((Original a, Original b), aux)).
  set (bc := ((Original b, Original c), aux)).
  change (forall r, In r [ab; flip ab; bc; flip bc] ->
    permits first r \/ permits second r) in Hcover.
  pose proof (Hcover ab (or_introl eq_refl)) as Hab.
  pose proof (Hcover (flip ab) (or_intror (or_introl eq_refl))) as Hba.
  pose proof (Hcover bc (or_intror (or_intror (or_introl eq_refl)))) as Hbc.
  pose proof (Hcover (flip bc) (or_intror (or_intror (or_intror (or_introl eq_refl))))) as Hcb.
  unfold ab, bc, aux, flip, permits in Hab, Hba, Hbc, Hcb.
  pose proof (opposite_pair_forces_agreement _ _ _ _ _ _ _ _ Hab Hba).
  pose proof (opposite_pair_forces_agreement _ _ _ _ _ _ _ _ Hbc Hcb).
  change (first (Original a) < first (Original b) < first (Original c) \/
          first (Original c) < first (Original b) < first (Original a)). lia.
Qed.

Theorem two_order_matching_reduction : forall ts,
  (exists rank, injective rank /\ forall t, In t ts -> between rank t) <->
  (exists first second, injective first /\ injective second /\ covers ts first second).
Proof.
  intros ts. split.
  - intros [rank [Hinj Hsatisfies]].
    pose proof (extend_injective ts rank Hinj) as Hext.
    exists (extend ts rank), (fun h => - extend ts rank h). repeat split.
    + exact Hext.
    + intros x y H. apply Hext. lia.
    + intros i t Hindex. apply rising_gadget_covered; [exact Hindex|].
      apply Hsatisfies. now apply nth_error_In in Hindex.
  - intros [first [second [Hinj [_ Hcover]]]].
    exists (fun n => first (Original n)). split.
    + intros x y Heq. apply Hinj in Heq. now inversion Heq.
    + intros t Hin. apply In_nth_error in Hin as [i Hi].
      exact (extract_between ts first second Hcover i t Hi).
Qed.

End LoanDisclosureBetweenness.
