(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat micromega.Lia.
Import ListNotations.

Module LoanTraceInterface.

(* A mask records the public handle positions with a given backing owner.
   A summary lists possible masks for that owner. Missing positions are false.
   The weights count fixed named source events through each handle. See
   [Resource dimensions](../../docs/extensions/graded-foundation.md#dimensions-and-lawful-domains). *)
Definition mask := list bool.
Definition summary := list mask.

Definition included (smaller larger : mask) : Prop :=
  forall index, nth index smaller false = true -> nth index larger false = true.

Definition covers (routes : summary) (positions : mask) : Prop :=
  exists route, In route routes /\ included positions route.

Fixpoint charge (weights : list nat) (route : mask) : nat :=
  match weights with
  | [] => 0
  | weight :: rest =>
      (if hd false route then weight else 0) + charge rest (tl route)
  end.

Definition permits (routes : summary) (weights : list nat) (budget : nat) : Prop :=
  forall route, In route routes -> charge weights route <= budget.

Lemma nth_tail : forall index route,
    nth index (tl route) false = nth (S index) route false.
Proof.
  intros index [|present rest]; [destruct index |]; reflexivity.
Qed.

Lemma charge_monotone : forall weights smaller larger,
    included smaller larger -> charge weights smaller <= charge weights larger.
Proof.
  induction weights as [|weight rest IH]; intros smaller larger Hincluded.
  - reflexivity.
  - assert (Hhead : hd false smaller = true -> hd false larger = true).
    { destruct smaller, larger; exact (Hincluded 0). }
    assert (Htail : included (tl smaller) (tl larger)).
    { intros index. rewrite !nth_tail. apply Hincluded. }
    specialize (IH _ _ Htail).
    simpl. destruct (hd false smaller), (hd false larger); simpl in *; lia.
Qed.

Definition characteristic (positions : mask) : list nat :=
  map (fun present : bool => if present then 1 else 0) positions.

Lemma characteristic_upper : forall positions route,
    charge (characteristic positions) route <= charge (characteristic positions) positions.
Proof.
  induction positions as [|present rest IH]; intros route.
  - reflexivity.
  - specialize (IH (tl route)).
    simpl. destruct present, (hd false route); simpl; lia.
Qed.

Lemma characteristic_reaches_upper : forall positions route,
    charge (characteristic positions) positions <= charge (characteristic positions) route ->
    included positions route.
Proof.
  induction positions as [|present rest IH]; intros route Hcharge index Hindex.
  - destruct index; discriminate.
  - pose proof (characteristic_upper rest (tl route)) as Hupper.
    assert (Hhead : present = true -> hd false route = true).
    { intros ->. simpl in Hcharge.
      destruct (hd false route); [reflexivity | lia]. }
    assert (Htail : charge (characteristic rest) rest <= charge (characteristic rest) (tl route)).
    { simpl in Hcharge. destruct present, (hd false route); simpl in *; lia. }
    destruct index as [|index].
    + destruct route; exact (Hhead Hindex).
    + rewrite <- nth_tail. apply (IH _ Htail). exact Hindex.
Qed.

Fixpoint tight_budget (routes : summary) (weights : list nat) : nat :=
  match routes with
  | [] => 0
  | route :: rest => Nat.max (charge weights route) (tight_budget rest weights)
  end.

Theorem tight_budget_correct : forall routes weights budget,
    permits routes weights budget <-> tight_budget routes weights <= budget.
Proof.
  intros routes weights budget. induction routes as [|route rest IH].
  - unfold permits. simpl. intuition lia.
  - change (permits (route :: rest) weights budget <->
      Nat.max (charge weights route) (tight_budget rest weights) <= budget).
    rewrite Nat.max_lub_iff, <- IH. unfold permits. simpl. split.
    + intro Hpermit. split.
      * apply Hpermit. now left.
      * intros other Hin. apply Hpermit. now right.
    + intros [Hcharge Hrest] other [<- | Hin].
      * exact Hcharge.
      * now apply Hrest.
Qed.

Lemma tight_budget_attained : forall route rest weights,
    exists witness, In witness (route :: rest) /\
      charge weights witness = tight_budget (route :: rest) weights.
Proof.
  intros route rest. revert route.
  induction rest as [|next rest IH]; intros route weights.
  - exists route. simpl. rewrite Nat.max_0_r. auto.
  - change (exists witness, In witness (route :: next :: rest) /\
      charge weights witness = Nat.max (charge weights route) (tight_budget (next :: rest) weights)).
    destruct (Nat.le_ge_cases (charge weights route) (tight_budget (next :: rest) weights))
      as [Hrest | Hroute].
    + rewrite Nat.max_r by exact Hrest.
      destruct (IH next weights) as [witness [Hin Hcharge]].
      exists witness. split; [right |]; assumption.
    + rewrite Nat.max_l by exact Hroute.
      exists route. split; [left |]; reflexivity.
Qed.

Lemma permission_inclusion : forall left right,
    (forall positions, covers left positions -> covers right positions) ->
    forall weights budget, permits right weights budget -> permits left weights budget.
Proof.
  intros left right Hcover weights budget Hright route Hroute.
  assert (Hleft : covers left route).
  { exists route. split; [exact Hroute | intros index H; exact H]. }
  destruct (Hcover _ Hleft) as [witness [Hin Hsubset]].
  specialize (Hright _ Hin). pose proof (charge_monotone weights _ _ Hsubset). lia.
Qed.

Lemma budget_queries_recover_coverage : forall left right,
    right <> [] ->
    (forall weights budget, permits right weights budget -> permits left weights budget) ->
    forall positions, covers left positions -> covers right positions.
Proof.
  intros left right Hnonempty Hpermits positions [route [Hin Hsubset]].
  pose proof (charge_monotone (characteristic positions) _ _ Hsubset) as Hpart.
  assert (Hright : permits right (characteristic positions) (tight_budget right (characteristic positions))).
  { apply tight_budget_correct. reflexivity. }
  specialize (Hpermits _ _ Hright _ Hin).
  destruct right as [|head rest]; [contradiction |].
  destruct (tight_budget_attained head rest (characteristic positions)) as [witness [Hmember Hcharge]].
  exists witness. split; [exact Hmember |].
  apply characteristic_reaches_upper. lia.
Qed.

(* Infeasibility is tracked separately. A summary with no feasible execution
   and a feasible summary charging zero events both admit every natural budget. *)
Theorem budgets_characterize_downward_closure : forall left right,
    left <> [] -> right <> [] ->
    (forall weights budget, permits left weights budget <-> permits right weights budget) <->
    (forall positions, covers left positions <-> covers right positions).
Proof.
  intros left right Hleft Hright. split.
  - intros Hbudget positions. split.
    + apply budget_queries_recover_coverage; [exact Hright |].
      intros weights budget. apply Hbudget.
    + apply budget_queries_recover_coverage; [exact Hleft |].
      intros weights budget. apply Hbudget.
  - intros Hcover weights budget. split.
    + apply permission_inclusion. intros positions. apply Hcover.
    + apply permission_inclusion. intros positions. apply Hcover.
Qed.

Definition swapped : summary := [[true; false]; [false; true]].
Definition aliased : summary := [[true; true]; [false; false]].

Definition possible_origin (routes : summary) (handle : nat) : bool :=
  existsb (fun route => nth handle route false) routes.

Definition required_origin (routes : summary) (handle : nat) : bool :=
  forallb (fun route => nth handle route false) routes.

Theorem swaps_and_aliases_agree_on_marginals : forall handle,
    possible_origin swapped handle = possible_origin aliased handle /\
    required_origin swapped handle = required_origin aliased handle.
Proof.
  intros [|[|handle]]; try destruct handle; split; reflexivity.
Qed.

Theorem swaps_and_aliases_differ_on_joint_budget :
    permits swapped [1; 1] 1 /\ ~ permits aliased [1; 1] 1.
Proof.
  split.
  - apply tight_budget_correct. simpl. lia.
  - intros Hpermit. apply tight_budget_correct in Hpermit. simpl in Hpermit. lia.
Qed.

End LoanTraceInterface.
