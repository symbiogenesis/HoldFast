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

End Rings.
End LoanDisclosureBatch.
