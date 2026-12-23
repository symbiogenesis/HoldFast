(* SPDX-License-Identifier: Apache-2.0 *)

(* Replay [adjacent exchanges](../../examples/math-packages/settings/v2/PairedSort.hf)
   on the [stable row model](../rocq/paired_sort.v). The result and both post-states
   of the generated sort must convert to these projections in the kernel. *)
From Stdlib Require Import ZArith Bool.Bool.
Module HoldFastPairs.
Import ListNotations PairedSortModel.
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

Definition stable k v post payload :=
  len k = len v /\ len post = len k /\ len payload = len v /\
  (forall q, filter (matches q) (rows post payload) = filter (matches q) (rows k v)).

Definition order k := forall i j,
  holdfast_and (holdfast_int_le 4 i j) (holdfast_int_lt 4 j (len k)) = true ->
    holdfast_int_le 0 (read k i) (read k j) = true.

Definition reverse_pair a :=
  holdfast_Span_Write byte (holdfast_Span_Write byte a (ix 0) (read a (ix 1))) (ix 1) (read a (ix 0)).
Definition compare_adjacent k a i :=
  let keys := holdfast_Span_Slice byte k i (ix 2) in
  if holdfast_int_gt 0 (read keys (ix 0)) (read keys (ix 1)) then
    holdfast_Span_Restore byte a (reverse_pair (holdfast_Span_Slice byte a i (ix 2)))
  else a.
Definition keys_after k (_ : span) i := compare_adjacent k k i.
Definition values_after k v i := compare_adjacent k v i.

Definition cells k v := (entry k v 0, entry k v 1, entry k v 2).
Definition first (t : row * row * row) :=
  let '(a,b,c) := t in let '(x,y) := compare_exchange a b in (x,y,c).
Definition second (t : row * row * row) :=
  let '(a,b,c) := t in let '(x,y) := compare_exchange b c in (a,x,y).
Definition exchange k v i :=
  cells (keys_after k v (ix i)) (values_after k v (ix i)).

Lemma greater a b : holdfast_int_gt 0 a b = (octet b <? octet a).
Proof.
  change (holdfast_int_gt 0 a b) with (holdfast_int_lt 0 b a). apply eq_true_iff_eq. rewrite W.lt by reflexivity.
  rewrite Nat.ltb_lt. unfold octet. pose proof (W.range 0 a). pose proof (W.range 0 b). lia.
Qed.

Lemma adjacent_zero k v : exchange k v 0 = first (cells k v).
Proof.
  unfold exchange, keys_after, values_after, compare_adjacent, first, cells.
  unfold compare_exchange, entry. cbn [fst]. rewrite (greater _ _).
  match goal with |- context [if ?test then _ else _] =>
    change test with (octet (read k (ix 1)) <? octet (read k (ix 0)))
  end.
  destruct (octet (read k (ix 1)) <? octet (read k (ix 0))); reflexivity.
Qed.

Lemma adjacent_one k v : exchange k v 1 = second (cells k v).
Proof.
  unfold exchange, keys_after, values_after, compare_adjacent, second, cells.
  unfold compare_exchange, entry. cbn [fst]. rewrite (greater _ _).
  match goal with |- context [if ?test then _ else _] =>
    change test with (octet (read k (ix 2)) <? octet (read k (ix 1)))
  end.
  destruct (octet (read k (ix 2)) <? octet (read k (ix 1))); reflexivity.
Qed.

Lemma adjacent_len k v i :
  len (keys_after k v i) = len k /\
  len (values_after k v i) = len v /\
  holdfast_Span_CanRead byte (keys_after k v i) = holdfast_Span_CanRead byte k.
Proof.
  unfold keys_after, values_after, compare_adjacent.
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

Definition swap (pair : span * span) i :=
  let '(k,v) := pair in
  (keys_after k v (ix i), values_after k v (ix i)).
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

Lemma at_index k v i : i < value (len k) ->
  nth_error (rows k v) i = Some (entry k v i).
Proof.
  intro bound. unfold rows. rewrite nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) bound). reflexivity.
Qed.

Lemma ordered_at xs i j a b : StronglySorted key_le xs -> i <= j ->
  nth_error xs i = Some a -> nth_error xs j = Some b -> key_le a b.
Proof.
  revert i j. induction xs as [|x xs IH]; intros [|i] [|j] sorted le left right;
    try discriminate; try lia.
  - injection left as <-. injection right as <-. apply Nat.le_refl.
  - injection left as <-. inversion sorted; subst.
    eapply Forall_forall; [eassumption|]. eapply nth_error_In. exact right.
  - inversion sorted. apply (IH i j); try assumption; lia.
Qed.

Lemma word_lt x y : holdfast_int_lt 4 x y = true <-> value x < value y.
Proof. rewrite W.lt by reflexivity. unfold value. pose proof (W.range 4 x). pose proof (W.range 4 y). lia. Qed.
Lemma byte_le x y : holdfast_int_le 0 x y = true <-> octet x <= octet y.
Proof. rewrite W.le by reflexivity. unfold octet. pose proof (W.range 0 x). pose proof (W.range 0 y). lia. Qed.
Lemma byte_lt x y : holdfast_int_lt 0 x y = true <-> octet x < octet y.
Proof. rewrite W.lt by reflexivity. unfold octet. pose proof (W.range 0 x). pose proof (W.range 0 y). lia. Qed.

Lemma ordered k v : value (len k) <= 3 -> StronglySorted key_le (rows k v) ->
  forall i j, holdfast_and (holdfast_int_le 4 i j) (holdfast_int_lt 4 j (len k)) = true ->
    holdfast_int_le 0 (read k i) (read k j) = true.
Proof.
  intros small sorted i j indices.
  pose proof (holdfast_and_left _ _ indices) as ij. apply value_le in ij.
  pose proof (holdfast_and_right _ _ indices) as bound. apply word_lt in bound.
  pose proof (ordered_at _ _ _ _ _ sorted ij (at_index k v _ (Nat.le_lt_trans _ _ _ ij bound))
    (at_index k v _ bound)) as le.
  unfold key_le, entry in le. cbn [fst] in le.
  rewrite !small_index in le by lia. now apply byte_le.
Qed.


Definition short k v n :=
  holdfast_or (holdfast_int_lt 4 (len k) (ix n)) (holdfast_int_lt 4 (len v) (ix n)).
Definition run {T : Type} (rtl : bool) (k v : span) (on_ok : span * span -> T) (on_error : T) :=
  if holdfast_and (holdfast_int_eq 4 (len k) (len v)) (holdfast_int_le 4 (len k) (ix 3)) then
    if short k v 2 then on_ok (k,v) else
    let pair := swap (k,v) 0 in
    let check := if rtl then (k,v) else pair in
    if short (fst check) (snd check) 3 then on_ok pair else
    on_ok (if rtl then right_network (k,v) else left_network (k,v))
  else on_error.
Definition accepted rtl k v := run rtl k v (fun _ => true) false.
Definition post_keys rtl k v := run rtl k v (@fst _ _) k.
Definition post_values rtl k v := run rtl k v (@snd _ _) v.

Lemma model k v post payload :
  len k = len v -> len post = len k -> len payload = len v -> value (len k) <= 3 ->
  sort_rows (rows k v) = Some (rows post payload) ->
  stable k v post payload /\ order post.
Proof.
  intros same size other bound sorted. split.
  - split; [exact same|]. split; [exact size|]. split; [exact other|].
    intro q. symmetry. now apply sort_rows_stable.
  - exact (ordered post payload ltac:(now rewrite size) (proj1 (sort_rows_contract _ _ sorted))).
Qed.

Ltac keep_lengths :=
  repeat first [rewrite (proj1 (adjacent_len _ _ _))
               |rewrite (proj1 (proj2 (adjacent_len _ _ _)))].

Theorem correct rtl k v :
  accepted rtl k v = true ->
  stable k v (post_keys rtl k v) (post_values rtl k v) /\ order (post_keys rtl k v).
Proof.
  unfold accepted, post_keys, post_values, run, short.
  match goal with |- context [if ?test then _ else _] => destruct test eqn:valid end.
  2: discriminate.
  pose proof (holdfast_int_eq_true _ _ _ (holdfast_and_left _ _ valid)) as same.
  pose proof (holdfast_and_right _ _ valid) as small.
  apply (proj1 (W.le 4 _ _ eq_refl)) in small.
  change (W.unsigned 4 (len k) <= 3)%Z in small.
  assert (limit : value (len k) <= 3) by (unfold value; lia).
  assert (l : len k = ix (value (len k))) by (symmetry; now apply small_index).
  destruct rtl; cbn [fst snd swap left_network right_network]; keep_lengths; rewrite <- same;
    destruct (value (len k)) as [|[|[|[|n]]]] eqn:size; try lia; rewrite l.
  all: repeat match goal with |- context [if ?test then _ else _] =>
         let b := eval vm_compute in test in change test with b; cbn beta iota
       end.
  all: intro ok; apply model; [exact same|keep_lengths; reflexivity|keep_lengths; reflexivity|lia|].
  all: unfold rows; keep_lengths; rewrite size; try reflexivity; try exact (two k v).
  - apply (three k v (right_network (k,v))). now right.
  - apply (three k v (left_network (k,v))). now left.
Qed.
Definition stability rtl k v ok := proj1 (correct rtl k v ok).
Definition sortedness rtl k v ok := proj2 (correct rtl k v ok).
End HoldFastPairs.
