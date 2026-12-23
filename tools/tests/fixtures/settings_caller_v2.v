(* SPDX-License-Identifier: Apache-2.0 *)

(* The [caller](../../../examples/math-packages/settings-caller/v1/Resolve.hf)
   obtains the partition from the [public contracts](../../../docs/language/first-release.md#composing-sort-and-lookup).
   Filtering describes the observations in the proof only. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
Require Export LookupAPI.
Import ListNotations PairedSortModel HoldFastPairs.
Local Open Scope nat_scope.

Lemma no_matching_row (f : nat -> row) q n :
  (forall i, i < n -> fst (f i) <> q) ->
  filter (matches q) (map f (seq 0 n)) = [].
Proof.
  intro different.
  destruct (filter (matches q) (map f (seq 0 n))) as [|x rest] eqn:E; [reflexivity|].
  exfalso. assert (member : In x (filter (matches q) (map f (seq 0 n)))).
  { rewrite E. now left. }
  apply filter_In in member as [member test].
  apply in_map_iff in member as (i & <- & bound). apply in_seq in bound.
  apply (different i ltac:(lia)). now apply Nat.eqb_eq.
Qed.

Lemma first_matching_row (f : nat -> row) q n cut :
  cut < n -> (forall i, i < cut -> fst (f i) < q) -> fst (f cut) = q ->
  exists tail, filter (matches q) (map f (seq 0 n)) = f cut :: tail.
Proof.
  intros inside prefix equal.
  replace n with (cut + S (n - S cut)) by lia.
  rewrite seq_app, map_app, filter_app, no_matching_row by
    (intros i hi; specialize (prefix i hi); lia).
  assert (test : matches q (f cut) = true) by (apply Nat.eqb_eq; exact equal).
  cbn [seq map filter app Nat.add]. rewrite test. eexists. reflexivity.
Qed.

Lemma small_value i : i <= 3 -> value (ix i) = i.
Proof. destruct i as [|[|[|[|i]]]]; try reflexivity; lia. Qed.

Lemma matching_room (f : nat -> row) q n cut :
  cut <= n -> (forall i, i < cut -> fst (f i) < q) ->
  length (filter (matches q) (map f (seq 0 n))) <= n - cut.
Proof.
  intros bound prefix.
  replace n with (cut + (n - cut)) at 1 by lia.
  rewrite seq_app, map_app, filter_app, no_matching_row by
    (intros i hi; specialize (prefix i hi); lia).
  cbn [app].
  pose proof (filter_length_le (matches q) (map f (seq (0 + cut) (n - cut)))) as room.
  now rewrite length_map, length_seq in room.
Qed.

Lemma refusal_value : value (ix 4) = 4.
Proof. reflexivity. Qed.

Local Opaque holdfast_Span_Read holdfast_Span_Length octet value.

Section Retained.
Variable api : Contract.
Local Abbreviation Prepare := (provide_Prepare api).
Local Abbreviation Prepare_post_keys := (provide_Prepare_post_keys api).
Local Abbreviation Prepare_post_values := (provide_Prepare_post_values api).
Local Abbreviation Prepare_ensures_0 := (provide_Prepare_ensures_0 api).
Local Abbreviation Prepare_ensures_1 := (provide_Prepare_ensures_1 api).
Local Abbreviation Prepare_ensures_2 := (provide_Prepare_ensures_2 api).
Local Abbreviation Prepare_ensures_3 := (provide_Prepare_ensures_3 api).
Local Abbreviation Prepare_ensures_4 := (provide_Prepare_ensures_4 api).
Local Abbreviation Prepare_restores_0_Length := (provide_Prepare_restores_0_Length api).
Local Abbreviation Prepare_restores_1_Length := (provide_Prepare_restores_1_Length api).
Local Abbreviation Prepare_restores_0_PermRead := (provide_Prepare_restores_0_PermRead api).
Local Abbreviation Prepare_restores_0_Tag := (provide_Prepare_restores_0_Tag api).
Local Abbreviation Prepare_restores_1_PermRead := (provide_Prepare_restores_1_PermRead api).
Local Abbreviation Prepare_restores_1_Tag := (provide_Prepare_restores_1_Tag api).
Local Abbreviation Locate := (provide_Locate api).
Local Abbreviation Locate_ensures_0 := (provide_Locate_ensures_0 api).
Local Abbreviation Locate_ensures_1 := (provide_Locate_ensures_1 api).
Local Abbreviation Locate_ensures_2 := (provide_Locate_ensures_2 api).
Local Abbreviation LookupCut := (provide_LookupCut api).
Local Abbreviation LookupCut_post_keys := (provide_LookupCut_post_keys api).
Local Abbreviation LookupCut_post_values := (provide_LookupCut_post_values api).

Section Query.
Variables (k v : span) (q : byte).
Hypothesis permissions :
  holdfast_and (holdfast_and (holdfast_and (holdfast_Span_CanRead byte k)
    (holdfast_Span_CanWrite byte k)) (holdfast_Span_CanRead byte v))
    (holdfast_Span_CanWrite byte v) = true.
Hypothesis disjoint : holdfast_Span_Disjoint byte k v = true.
Let cut := LookupCut k v q.
Let keys := LookupCut_post_keys k v q.
Let payloads := LookupCut_post_values k v q.

Lemma lookup_cut_wiring :
  cut = (if Prepare k v then Locate (Prepare_post_keys k v) q else ix 4) /\
  keys = Prepare_post_keys k v /\ payloads = Prepare_post_values k v.
Proof. exact (provide_wiring api k v q). Qed.

Theorem lookup_cut_readable :
  holdfast_Span_CanRead byte keys = true /\ holdfast_Span_CanRead byte payloads = true.
Proof.
  destruct lookup_cut_wiring as [_ [out_keys out_values]].
  rewrite out_keys, out_values. unfold holdfast_Span_CanRead.
  rewrite (Prepare_restores_0_PermRead k v permissions disjoint),
    (Prepare_restores_0_Tag k v permissions disjoint),
    (Prepare_restores_1_PermRead k v permissions disjoint),
    (Prepare_restores_1_Tag k v permissions disjoint).
  pose proof (holdfast_and_left _ _ permissions) as access.
  split; [exact (holdfast_and_left _ _ (holdfast_and_left _ _ access))|].
  exact (holdfast_and_right _ _ access).
Qed.

Lemma prepared_partition :
  Prepare k v = true ->
  stable k v keys payloads /\ order keys /\
  value (len keys) <= 3 /\ value cut <= value (len keys) /\
  (forall i, i < value cut -> octet (read keys (ix i)) < octet q) /\
  (forall i, value cut <= i -> i < value (len keys) -> octet q <= octet (read keys (ix i))).
Proof.
  intro accepted.
  destruct lookup_cut_wiring as [result [out_keys out_values]].
  rewrite result, out_keys, out_values, accepted.
  pose proof (Prepare_ensures_3 k v permissions disjoint accepted) as kept.
  pose proof (Prepare_ensures_4 k v permissions disjoint accepted) as sorted.
  pose proof (proj1 lookup_cut_readable) as readable. rewrite out_keys in readable.
  pose proof (Locate_ensures_0 _ q readable sorted) as bound. apply value_le in bound.
  split; [exact kept|]. split; [exact sorted|].
  assert (limited : value (len (Prepare_post_keys k v)) <= 3).
  { rewrite (proj1 (proj2 kept)).
    rewrite (Prepare_ensures_0 k v permissions disjoint) in accepted.
    apply holdfast_and_right, value_le in accepted.
    change (value (len k) <= value (ix 3)) in accepted.
    now rewrite small_value in accepted by lia. }
  split; [exact limited|]. split; [exact bound|]. split.
  - intros i hi. apply byte_lt, (Locate_ensures_1 _ q readable sorted), holdfast_and_intro.
    + apply value_le. change (value (ix 0) <= value (ix i)).
      rewrite (small_value 0) by lia. apply Nat.le_0_l.
    + apply word_lt. now rewrite small_value by lia.
  - intros i lo hi. apply byte_le, (Locate_ensures_2 _ q readable sorted), holdfast_and_intro.
    + apply value_le. now rewrite small_value by lia.
    + apply word_lt. now rewrite small_value by lia.
Qed.

Lemma lookup_cut_status : cut = ix 4 <-> Prepare k v = false.
Proof.
  split.
  - intro refused. destruct (Prepare k v) eqn:accepted; [|reflexivity].
    destruct (prepared_partition accepted) as (_ & _ & limited & bound & _).
    rewrite refused, refusal_value in bound.
    lia.
  - intro refused. rewrite (proj1 lookup_cut_wiring), refused. reflexivity.
Qed.

Theorem lookup_cut_hit :
  cut <> ix 4 ->
  value cut < value (len keys) ->
  octet (read keys cut) = octet q ->
  value cut < value (len payloads) /\
  (forall i, i < value cut -> octet (read keys (ix i)) < octet q) /\
  exists tail, filter (matches (octet q)) (rows k v) =
    (octet q, octet (read payloads cut)) :: tail.
Proof.
  intros ready inside equal.
  destruct (Prepare k v) eqn:accepted; [|exact (False_rect _ (ready (proj2 lookup_cut_status accepted)))].
  destruct (prepared_partition accepted) as (kept & _ & limited & bound & prefix & _).
  destruct kept as (sizes & left_len & right_len & same).
  split; [now rewrite right_len, <- sizes, <- left_len|].
  split; [exact prefix|]. rewrite <- same.
  assert (index : ix (value cut) = cut) by (apply small_index; lia).
  destruct (first_matching_row (entry keys payloads) (octet q) _ _ inside prefix
    ltac:(unfold entry; rewrite index; exact equal)) as [tail hit].
  exists tail. refine (eq_trans hit _). unfold entry at 1. now rewrite index, equal.
Qed.

Theorem lookup_cut_miss :
  cut <> ix 4 ->
  (value cut = value (len keys) \/ octet (read keys cut) <> octet q) ->
  filter (matches (octet q)) (rows k v) = [].
Proof.
  intros ready miss.
  destruct (Prepare k v) eqn:accepted; [|exact (False_rect _ (ready (proj2 lookup_cut_status accepted)))].
  destruct (prepared_partition accepted) as (kept & sorted & limited & bound & prefix & suffix).
  destruct kept as (_ & _ & _ & same).
  rewrite <- same. apply no_matching_row.
  intros i inside. change (octet (read keys (ix i)) <> octet q).
  destruct (Nat.lt_ge_cases i (value cut)) as [before|after].
  - specialize (prefix i before). lia.
  - specialize (suffix (value cut) (Nat.le_refl _) ltac:(lia)).
    rewrite small_index in suffix by lia.
    assert (later : octet (read keys cut) <= octet (read keys (ix i))).
    { apply byte_le, sorted, holdfast_and_intro.
      - apply value_le. now rewrite small_value by lia.
      - apply word_lt. now rewrite small_value by lia. }
    lia.
Qed.

Theorem lookup_cut_refusal :
  cut = ix 4 ->
  len keys = len k /\ len payloads = len v /\
  (forall i, holdfast_int_lt 4 i (len k) = true -> read keys i = read k i) /\
  (forall i, holdfast_int_lt 4 i (len v) = true -> read payloads i = read v i).
Proof.
  intro failed. apply lookup_cut_status in failed.
  destruct lookup_cut_wiring as [_ [out_keys out_values]]. rewrite out_keys, out_values.
  pose proof (Prepare_restores_0_Length k v permissions disjoint) as left_len.
  pose proof (Prepare_restores_1_Length k v permissions disjoint) as right_len.
  split; [exact left_len|]. split; [exact right_len|]. split.
  - intros i range. apply (Prepare_ensures_1 k v permissions disjoint i), holdfast_and_intro.
    + now rewrite failed.
    + now rewrite left_len.
  - intros i range. apply (Prepare_ensures_2 k v permissions disjoint i), holdfast_and_intro.
    + now rewrite failed.
    + now rewrite right_len.
Qed.

(* In the [example table](../../../docs/language/first-release.md#settings-lookup)
   the smaller key excludes cut zero and the two matches exclude cuts above one. *)
Theorem lookup_cut_example :
  len k = ix 3 -> len v = ix 3 ->
  rows k v = [(8, 21); (3, 5); (8, 34)] -> octet q = 8 ->
  cut = ix 1 /\ octet (read keys cut) = 8 /\ octet (read payloads cut) = 21.
Proof.
  intros size capacity original query.
  assert (accepted : Prepare k v = true).
  { rewrite (Prepare_ensures_0 k v permissions disjoint), size, capacity. reflexivity. }
  assert (ready : cut <> ix 4).
  { intro rejected. apply lookup_cut_status in rejected. congruence. }
  destruct (prepared_partition accepted) as (kept & _ & limited & bound & prefix & suffix).
  destruct kept as (_ & extent & _ & same).
  assert (count : value (len keys) = 3).
  { rewrite extent, size. apply small_value. lia. }
  assert (nonzero : value cut <> 0).
  { intro zero.
    assert (absent : filter (matches 3) (rows keys payloads) = []).
    { apply no_matching_row. intros i inside.
      specialize (suffix i ltac:(lia) inside).
      change (octet (read keys (ix i)) <> 3). lia. }
    rewrite same, original in absent. discriminate. }
  pose proof (matching_room (entry keys payloads) (octet q) _ _ bound prefix) as room.
  change (length (filter (matches (octet q)) (rows keys payloads)) <=
    value (len keys) - value cut) in room.
  rewrite same, query, original in room.
  change (2 <= value (len keys) - value cut) in room.
  assert (position : value cut = 1) by lia.
  assert (hit : octet (read keys cut) = octet q).
  { destruct (Nat.eq_dec (octet (read keys cut)) (octet q)) as [equal|different]; [exact equal|].
    pose proof (lookup_cut_miss ready (or_intror different)) as absent.
    rewrite query, original in absent. discriminate. }
  destruct (lookup_cut_hit ready ltac:(lia) hit) as (_ & _ & tail & first).
  rewrite query, original in first.
  split; [exact (eq_trans (eq_sym (small_index cut ltac:(lia))) (f_equal ix position))|].
  split; [lia|]. now inversion first.
Qed.
End Query.
End Retained.
