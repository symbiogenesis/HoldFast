(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import ZArith Lia Lists.List Sorting.Sorted Bool.Bool.
Require Export paired_sort LookupAPI.
Import ListNotations PairedSortModel.

(* Interpret the generated spans in [the stable row model](../../rocq/paired_sort.v).
   The provider alone opens the locked implementation. *)
Module SettingsContract.
Module W := HoldFastWordReplay.
Abbreviation byte := (holdfast_int 0).
Abbreviation word := (holdfast_int 4).
Abbreviation span := (holdfast_Span byte).
Abbreviation read := (holdfast_Span_Read byte).
Abbreviation len := (holdfast_Span_Length byte).
Abbreviation ix := holdfast_nat_to_usize.

Definition value (x : word) := Z.to_nat (W.unsigned 4 x).
Definition octet (x : byte) := Z.to_nat (W.unsigned 0 x).
Definition entry k v i := (octet (read k (ix i)), octet (read v (ix i))).
Definition rows k v := map (entry k v) (seq 0 (value (len k))).
Definition cells k v := (entry k v 0, entry k v 1, entry k v 2).
Definition first (t : row * row * row) :=
  let '(a,b,c) := t in let '(x,y) := compare_exchange a b in (x,y,c).
Definition second (t : row * row * row) :=
  let '(a,b,c) := t in let '(x,y) := compare_exchange b c in (a,x,y).
Definition exchange k v i :=
  cells (CompareAdjacent_post_keys k v (ix i)) (CompareAdjacent_post_payloads k v (ix i)).

Lemma greater a b : holdfast_int_gt 0 a b = (octet b <? octet a).
Proof.
  change (holdfast_int_gt 0 a b) with (holdfast_int_lt 0 b a). apply eq_true_iff_eq. rewrite W.lt by reflexivity.
  rewrite Nat.ltb_lt. unfold octet. pose proof (W.range 0 a). pose proof (W.range 0 b). lia.
Qed.

Lemma adjacent_zero k v : exchange k v 0 = first (cells k v).
Proof.
  unfold exchange, CompareAdjacent_post_keys, CompareAdjacent_post_payloads, first, cells.
  unfold compare_exchange, entry. cbn [fst]. rewrite (greater _ _).
  match goal with |- context [if ?test then _ else _] =>
    change test with (octet (read k (ix 1)) <? octet (read k (ix 0)))
  end.
  destruct (octet (read k (ix 1)) <? octet (read k (ix 0))); reflexivity.
Qed.

Lemma adjacent_one k v : exchange k v 1 = second (cells k v).
Proof.
  unfold exchange, CompareAdjacent_post_keys, CompareAdjacent_post_payloads, second, cells.
  unfold compare_exchange, entry. cbn [fst]. rewrite (greater _ _).
  match goal with |- context [if ?test then _ else _] =>
    change test with (octet (read k (ix 2)) <? octet (read k (ix 1)))
  end.
  destruct (octet (read k (ix 2)) <? octet (read k (ix 1))); reflexivity.
Qed.

Lemma adjacent_len k v i :
  len (CompareAdjacent_post_keys k v i) = len k /\
  len (CompareAdjacent_post_payloads k v i) = len v /\
  holdfast_Span_CanRead byte (CompareAdjacent_post_keys k v i) = holdfast_Span_CanRead byte k.
Proof.
  unfold CompareAdjacent_post_keys, CompareAdjacent_post_payloads.
  match goal with |- context [if ?test then _ else _] => destruct test; repeat split end.
Qed.

Lemma value_le x y : holdfast_int_le 4 x y = true <-> value x <= value y.
Proof. rewrite W.le by reflexivity. unfold value. pose proof (W.range 4 x). pose proof (W.range 4 y). lia. Qed.

Lemma small_index x : value x <= 3 -> ix (value x) = x.
Proof.
  intro small. assert (round : value (ix (value x)) = value x).
  { destruct (value x) as [|[|[|[|n]]]]; try lia; reflexivity. }
  apply holdfast_int_le_antisym; apply value_le; rewrite round; reflexivity.
Qed.

Definition public_sort k v accepted post payload :=
  if accepted : bool then
    value (len post) = value (len k) /\ value (len k) <= 3 /\
    holdfast_Span_CanRead byte post = holdfast_Span_CanRead byte k /\
    StronglySorted key_le (rows post payload) /\
    (forall q, filter (matches q) (rows post payload) = filter (matches q) (rows k v))
  else post = k /\ payload = v.

Definition swap (pair : span * span) i :=
  let '(k,v) := pair in
  (CompareAdjacent_post_keys k v (ix i), CompareAdjacent_post_payloads k v (ix i)).
Definition triple (pair : span * span) := cells (fst pair) (snd pair).
Definition left_network pair := swap (swap (swap pair 0) 1) 0.
Definition right_network pair := swap (swap (swap pair 1) 0) 1.

Lemma pass_left pair : triple (swap pair 0) = first (triple pair).
Proof. destruct pair. apply adjacent_zero. Qed.
Lemma pass_right pair : triple (swap pair 1) = second (triple pair).
Proof. destruct pair. apply adjacent_one. Qed.

Lemma two k v :
  let '(k',v') := swap (k,v) 0 in
  sort_rows [entry k v 0; entry k v 1] = Some [entry k' v' 0; entry k' v' 1].
Proof.
  pose proof (pass_left (k,v)) as E.
  unfold first, triple, cells in E. cbn [fst snd] in E. cbn [sort_rows].
  destruct (compare_exchange (entry k v 0) (entry k v 1)) as [a b]. injection E as <- <- _. reflexivity.
Qed.

Lemma three k v result :
  (result = left_network (k,v) \/ result = right_network (k,v)) ->
  sort_rows [entry k v 0; entry k v 1; entry k v 2] =
    Some [entry (fst result) (snd result) 0; entry (fst result) (snd result) 1;
          entry (fst result) (snd result) 2].
Proof.
  intro network. change (sort_rows [entry k v 0; entry k v 1; entry k v 2] =
    Some (let '(a,b,c) := triple result in [a;b;c])).
  destruct network as [->| ->]; unfold left_network, right_network; rewrite ?pass_left, ?pass_right, ?pass_left, ?pass_right;
    cbn [sort_rows].
  - unfold first, second, triple, cells, sort_three. cbn [fst snd].
    repeat match goal with |- context [compare_exchange ?a ?b] => destruct (compare_exchange a b) end.
    reflexivity.
  - rewrite <- same_order. unfold first, second, triple, cells, from_right. cbn [fst snd].
    repeat match goal with |- context [compare_exchange ?a ?b] => destruct (compare_exchange a b) end.
    reflexivity.
Qed.

Lemma model k v post payload :
  len post = len k -> value (len k) <= 3 ->
  holdfast_Span_CanRead byte post = holdfast_Span_CanRead byte k ->
  sort_rows (rows k v) = Some (rows post payload) ->
  public_sort k v true post payload.
Proof.
  intros size bound tag sorted. split; [now rewrite size|].
  split; [exact bound|]. split; [exact tag|]. split.
  - exact (proj1 (sort_rows_contract _ _ sorted)).
  - intro q. symmetry. now apply sort_rows_stable.
Qed.

Local Transparent Sort Sort_post_keys Sort_post_payloads.
Ltac keep_lengths :=
  repeat first [rewrite (proj1 (adjacent_len _ _ _))
               |rewrite (proj1 (proj2 (adjacent_len _ _ _)))
               |rewrite (proj2 (proj2 (adjacent_len _ _ _)))].

Theorem sort_contract k v : public_sort k v (Sort k v) (Sort_post_keys k v) (Sort_post_payloads k v).
Proof.
  unfold Sort, Sort_post_keys, Sort_post_payloads.
  match goal with |- context [if ?test then _ else _] => destruct test eqn:valid end.
  2: { split; reflexivity. }
  pose proof (holdfast_int_eq_true _ _ _ (holdfast_and_left _ _ valid)) as same.
  pose proof (holdfast_and_right _ _ valid) as small.
  apply (proj1 (W.le 4 _ _ eq_refl)) in small.
  change (W.unsigned 4 (len k) <= 3)%Z in small.
  assert (limit : value (len k) <= 3) by (unfold value; lia).
  assert (l : len k = ix (value (len k))) by (symmetry; now apply small_index).
  keep_lengths. rewrite <- same.
  destruct (value (len k)) as [|[|[|[|n]]]] eqn:size; try lia;
    rewrite l.
  all: repeat match goal with |- context [if ?test then _ else _] =>
         let b := eval vm_compute in test in change test with b; cbn beta iota
       end.
  all: apply model; [keep_lengths; reflexivity|lia|keep_lengths; reflexivity|].
  all: unfold rows; keep_lengths; rewrite size.
  - reflexivity.
  - reflexivity.
  - exact (two k v).
  - apply (three k v (left_network (k,v))). now left.
Qed.

Local Opaque Sort Sort_post_keys Sort_post_payloads.
Theorem prepare_contract k v :
  public_sort k v (Prepare k v) (Prepare_post_keys k v) (Prepare_post_values k v).
Proof. exact (sort_contract k v). Qed.
End SettingsContract.
