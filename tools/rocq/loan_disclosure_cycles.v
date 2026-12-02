(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.

Module LoanDisclosureCycles.

(* For each hyperedge allocate a separate cycle of public handles. The
   private route named at a position contributes just the outgoing arc of
   that position. An arc orders the child close before the parent close. *)
Section Cycles.
Context {Edge Route : Type}.
Variable extra : Edge -> nat.
Variable label : Edge -> nat -> Route.

Definition width edge := 2 + extra edge.
Definition handle := (Edge * nat)%type.

Definition successor edge position :=
  if S position <? width edge then S position else 0.

Inductive requires (route : Route) : handle -> handle -> Prop :=
| arc edge position :
    position < width edge ->
    label edge position = route ->
    requires route (edge, position) (edge, successor edge position).

Variable selected : Route -> bool.

Definition common_rank (rank : handle -> nat) : Prop :=
  forall route child parent, selected route = true ->
    requires route child parent -> rank child < rank parent.

Definition whole edge : Prop :=
  forall position, position < width edge -> selected (label edge position) = true.

Lemma whole_edge_excludes_rank edge rank : whole edge -> ~ common_rank rank.
Proof.
  intros all_in ranked.
  assert (increasing : forall i, i < width edge -> rank (edge, 0) <= rank (edge, i)).
  { intros i. induction i as [|i IH]; intro bounded; [lia |].
    assert (previous : i < width edge) by lia.
    specialize (IH previous).
    pose proof (ranked _ _ _ (all_in _ previous) (arc _ edge i previous eq_refl)) as step.
    unfold successor in step. apply Nat.ltb_lt in bounded. rewrite bounded in step. lia. }
  assert (last : width edge - 1 < width edge) by (unfold width; lia).
  pose proof (ranked _ _ _ (all_in _ last)
    (arc _ edge _ last eq_refl)) as wrap.
  unfold successor in wrap.
  assert (at_end : (S (width edge - 1) <? width edge) = false)
    by (apply Nat.ltb_ge; unfold width; lia).
  rewrite at_end in wrap. specialize (increasing _ last). lia.
Qed.

Definition cut edge :=
  match find (fun i => negb (selected (label edge i))) (seq 0 (width edge)) with
  | Some i => i
  | None => 0
  end.

Lemma cut_missing edge : ~ whole edge ->
  cut edge < width edge /\ selected (label edge (cut edge)) = false.
Proof.
  intro missing. unfold cut.
  destruct (find _ _) as [i|] eqn:found.
  - apply find_some in found as [member absent].
    apply in_seq in member. apply negb_true_iff in absent. split; [lia | exact absent].
  - exfalso. apply missing. intros i bounded.
    assert (member : In i (seq 0 (width edge))) by (apply in_seq; lia).
    pose proof (find_none _ _ found _ member) as present.
    now apply negb_false_iff in present.
Qed.

Definition rotated_rank (h : handle) :=
  let '(edge, i) := h in
  if i <=? cut edge then width edge + i else i.

Lemma cut_breaks_cycle edge i :
  ~ whole edge -> i < width edge -> selected (label edge i) = true ->
  rotated_rank (edge, i) < rotated_rank (edge, successor edge i).
Proof.
  intros missing bounded active.
  destruct (cut_missing edge missing) as [cut_bound absent].
  assert (different : i <> cut edge) by (intro same; rewrite same, absent in active; discriminate).
  unfold rotated_rank, successor.
  destruct (S i <? width edge) eqn:wrap.
  - apply Nat.ltb_lt in wrap.
    destruct (i <=? cut edge) eqn:first, (S i <=? cut edge) eqn:second;
      apply Nat.leb_le in first || apply Nat.leb_gt in first;
      apply Nat.leb_le in second || apply Nat.leb_gt in second; lia.
  - apply Nat.ltb_ge in wrap.
    assert (after_cut : (i <=? cut edge) = false) by (apply Nat.leb_gt; lia).
    rewrite after_cut. change (i < width edge + 0). lia.
Qed.

Theorem pooled_schedule_iff_no_whole_edge :
  (exists rank, common_rank rank) <-> forall edge, ~ whole edge.
Proof.
  split.
  - intros [rank ranked] edge complete. exact (whole_edge_excludes_rank edge rank complete ranked).
  - intros missing. exists rotated_rank. intros route child parent active dependency.
    destruct dependency as [edge i bounded <-]. now apply cut_breaks_cycle.
Qed.

(* An injective listing of each edge's incident routes places at most one
   arc of any individual route in each gadget. Different gadgets have
   disjoint handle inventories. *)
Definition distinct_incidence := forall edge i j,
  i < width edge -> j < width edge -> label edge i = label edge j -> i = j.

Theorem single_route_arcs_form_matching : distinct_incidence ->
  forall route child parent other_child other_parent,
    requires route child parent -> requires route other_child other_parent ->
    child = other_child \/ child = other_parent \/ parent = other_child \/ parent = other_parent ->
    child = other_child /\ parent = other_parent.
Proof.
  intros distinct route child parent other_child other_parent first second touching.
  destruct first as [edge i hi iroute]. destruct second as [other j hj jroute].
  assert (shared_edge : edge = other).
  { destruct touching as [same|[same|[same|same]]]; inversion same; reflexivity. }
  subst other.
  assert (same : i = j) by (apply (distinct edge i j hi hj); congruence).
  now subst j.
Qed.

Theorem single_route_has_no_self_arc route child parent :
  requires route child parent -> child <> parent.
Proof.
  intros dependency same. destruct dependency as [edge i bounded _].
  inversion same as [index]. unfold successor in index.
  destruct (S i <? width edge) eqn:wrap; [lia |].
  apply Nat.ltb_ge in wrap. unfold width in wrap. lia.
Qed.

End Cycles.
End LoanDisclosureCycles.
