(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
Require Import loan_disclosure_cycles.
Import ListNotations LoanDisclosureCycles.

Module LoanDisclosureBatch.

(* There are n disjoint rings, each of size h = 2 + extra. A private
   outcome chooses one arc per ring. A shared tag chooses one ranking of
   all public handles. Comparing ranks only within a ring allows arbitrary
   interleaving and ties between unrelated handles. *)
Section Rings.
Context (extra : nat).
Definition ring (_ : unit) := extra.
Definition label_at (_ : unit) (i : nat) := i.
Definition ring_size := width ring tt.
Definition next := successor ring tt.

Definition ranking := nat -> nat -> nat.
Definition valid_tuple n (route : nat -> nat) :=
  forall coordinate, coordinate < n -> route coordinate < ring_size.
Definition safe n (route : nat -> nat) (rank : ranking) :=
  forall coordinate, coordinate < n ->
    rank coordinate (route coordinate) < rank coordinate (next (route coordinate)).
Definition covers n k (table : nat -> ranking) :=
  forall route, valid_tuple n route -> exists tag, tag < k /\ safe n route (table tag).

Definition retain tag i := negb (i =? tag).
Definition diagonal (tag : nat) : ranking :=
  fun _ i => rotated_rank ring label_at (retain tag) (tt, i).

Lemma diagonal_safe n route tag :
  valid_tuple n route -> tag < ring_size ->
  (forall c, c < n -> route c <> tag) -> safe n route (diagonal tag).
Proof.
  intros valid bound avoids c hc. unfold diagonal, next.
  apply (cut_breaks_cycle ring label_at (retain tag) tt).
  - intro full. specialize (full tag bound).
    unfold label_at, retain in full. now rewrite Nat.eqb_refl in full.
  - now apply valid.
  - unfold label_at, retain. apply negb_true_iff, Nat.eqb_neq. now apply avoids.
Qed.

Definition absent_from (used : list nat) (i : nat) :=
  if in_dec Nat.eq_dec i used then false else true.

Definition encode n (route : nat -> nat) :=
  let used := map route (seq 0 n) in
  match find (absent_from used) (seq 0 (S n)) with Some tag => tag | None => 0 end.

Lemma encode_fresh n route :
  encode n route < S n /\ forall c, c < n -> route c <> encode n route.
Proof.
  unfold encode. set (used := map route (seq 0 n)).
  destruct (find _ _) as [tag|] eqn:found.
  - apply find_some in found as [member absent].
    apply in_seq in member. split; [lia |].
    intros c hc equal. unfold absent_from in absent.
    destruct (in_dec Nat.eq_dec tag used) as [_|missing]; [discriminate |].
    apply missing. unfold used. apply in_map_iff. exists c.
    split; [exact equal | apply in_seq; lia].
  - exfalso.
    assert (included : incl (seq 0 (S n)) used).
    { intros tag member. pose proof (find_none _ _ found _ member) as present.
      unfold absent_from in present. destruct (in_dec Nat.eq_dec tag used); congruence. }
    pose proof (NoDup_incl_length (seq_NoDup _ _) included) as impossible.
    unfold used in impossible. rewrite length_map, !length_seq in impossible. lia.
Qed.

Theorem diagonal_table_covers n : n < ring_size -> covers n (S n) diagonal.
Proof.
  intros small route valid. destruct (encode_fresh n route) as [bound avoids].
  exists (encode n route). split; [exact bound |].
  apply diagonal_safe; auto; lia.
Qed.

Definition fails (row : nat -> nat) (i : nat) := negb (row i <? row (next i)).
Definition failing_route (row : nat -> nat) :=
  match find (fails row) (seq 0 ring_size) with Some i => i | None => 0 end.

Lemma failing_route_spec row :
  failing_route row < ring_size /\ row (next (failing_route row)) <= row (failing_route row).
Proof.
  unfold failing_route. destruct (find _ _) as [i|] eqn:found.
  - apply find_some in found as [member failure]. apply in_seq in member.
    unfold fails in failure. apply negb_true_iff, Nat.ltb_ge in failure. split; [lia | exact failure].
  - exfalso.
    apply (whole_edge_excludes_rank ring label_at (fun _ => true) tt (fun h => row (snd h))).
    + intros i hi. reflexivity.
    + intros route child parent _ dependency. destruct dependency as [[] i hi _].
      assert (member : In i (seq 0 ring_size)) by (apply in_seq; change (i < ring_size) in hi; lia).
      pose proof (find_none _ _ found _ member) as success.
      unfold fails in success. now apply negb_false_iff, Nat.ltb_lt in success.
Qed.

(* Choose coordinate t to defeat row t. Independence makes these local
   choices a single feasible tuple before the producer chooses its tag. *)
Theorem small_table_fails n k table : k <= n -> ~ covers n k table.
Proof.
  intros few cover. set (route := fun c => failing_route (table c c)).
  assert (valid : valid_tuple n route).
  { intros c hc. exact (proj1 (failing_route_spec (table c c))). }
  destruct (cover route valid) as [tag [bound legal]].
  specialize (legal tag ltac:(lia)). unfold route in legal.
  pose proof (proj2 (failing_route_spec (table tag tag))) as fails_here. lia.
Qed.

Theorem joint_tag_alphabet_exact n k : n < ring_size ->
  (exists table, covers n k table) <-> S n <= k.
Proof.
  intro small. split.
  - intros [table cover]. destruct (Nat.lt_ge_cases n k); [lia |].
    exfalso. exact (small_table_fails n k table ltac:(lia) cover).
  - intros enough. exists diagonal. intros route valid.
    destruct (diagonal_table_covers n small route valid) as [tag [bound legal]].
    exists tag. split; [lia | exact legal].
Qed.

(* A public script may depend only on the local labels. Each feasible
   tuple needs one script that works for every tuple with those labels. *)
Definition covers_labels n (label : nat -> nat -> nat) (table : nat -> ranking) :=
  forall route, valid_tuple n route -> exists tag, tag < S n /\
    forall other, valid_tuple n other ->
      (forall c, c < n -> label c (other c) = label c (route c)) ->
      safe n other (table tag).

Theorem capped_labels_suffice n : n < ring_size ->
  covers_labels n (fun _ j => Nat.min j n) diagonal.
Proof.
  intros small route _. set (labels := fun c => Nat.min (route c) n).
  destruct (encode_fresh n labels) as [bound avoids].
  exists (encode n labels). split; [exact bound |].
  intros other valid same. apply diagonal_safe; [exact valid | lia |].
  intros c hc equal. apply (avoids c hc). unfold labels at 1.
  rewrite <- (same c hc), equal. apply Nat.min_l. lia.
Qed.

Definition exchange a b i :=
  if Nat.eq_dec i a then b else if Nat.eq_dec i b then a else i.

Lemma exchange_twice a b i : exchange a b (exchange a b i) = i.
Proof.
  unfold exchange. destruct (Nat.eq_dec i a), (Nat.eq_dec i b);
    repeat match goal with
      | |- context [Nat.eq_dec ?x ?y] => destruct (Nat.eq_dec x y)
      end; congruence.
Qed.

Lemma exchange_last n a i : a <= n -> i <= n -> i <> a -> exchange a n i < n.
Proof. unfold exchange. destruct (Nat.eq_dec i a), (Nat.eq_dec i n); lia. Qed.

(* If two rows fail on the same local label at c, assign the first to
   c and omit the second. Two swaps assign all other rows bijectively
   to the remaining coordinates. *)
Theorem optimal_table_needs_distinct_labels n label table :
  covers_labels n label table ->
  forall c, c < n -> exists child,
    (forall t, t <= n -> child t < ring_size) /\
    (forall a b, a <= n -> b <= n ->
      label c (child a) = label c (child b) -> a = b).
Proof.
  intros cover c hc. set (child := fun t => failing_route (table t c)).
  exists child. split; [intros t _; exact (proj1 (failing_route_spec (table t c))) |].
  intros a b ha hb same. destruct (Nat.eq_dec a b) as [equal|different]; [exact equal |].
  exfalso. set (j := exchange b n a).
  assert (hj : j < n) by (apply exchange_last; lia).
  set (row := fun i => exchange b n (exchange c j i)).
  assert (at_c : row c = a).
  { unfold row. replace (exchange c j c) with j by
      (unfold exchange; destruct (Nat.eq_dec c c); congruence).
    apply exchange_twice. }
  set (route := fun i => failing_route (table (row i) i)).
  assert (valid : valid_tuple n route).
  { intros i _. exact (proj1 (failing_route_spec (table (row i) i))). }
  destruct (cover route valid) as [t [ht fits]].
  destruct (Nat.eq_dec t b) as [->|other].
  - set (alt := fun i => if Nat.eq_dec i c then child b else route i).
    assert (bounded : valid_tuple n alt).
    { intros i hi. unfold alt. destruct (Nat.eq_dec i c);
        [exact (proj1 (failing_route_spec (table b c))) | now apply valid]. }
    assert (unchanged : forall i, i < n -> label i (alt i) = label i (route i)).
    { intros i _. unfold alt. destruct (Nat.eq_dec i c) as [->|]; [|reflexivity].
      unfold route. rewrite at_c. symmetry. exact same. }
    specialize (fits alt bounded unchanged c hc).
    replace (alt c) with (child b) in fits by
      (unfold alt; destruct (Nat.eq_dec c c); congruence).
    unfold child in fits. pose proof (proj2 (failing_route_spec (table b c))). lia.
  - set (i := exchange c j (exchange b n t)).
    assert (hi : i < n).
    { assert (bound : exchange b n t < n) by (apply exchange_last; lia).
      unfold i, exchange at 1.
      destruct (Nat.eq_dec (exchange b n t) c), (Nat.eq_dec (exchange b n t) j); lia. }
    assert (assigned : row i = t) by (unfold row, i; now rewrite !exchange_twice).
    specialize (fits route valid (fun _ _ => eq_refl) i hi).
    unfold route in fits. rewrite assigned in fits.
    pose proof (proj2 (failing_route_spec (table t i))). lia.
Qed.

End Rings.
End LoanDisclosureBatch.
