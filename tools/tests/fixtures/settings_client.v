(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import ZArith Lia Lists.List Sorting.Sorted.
Require Export settings_provider.
Import ListNotations PairedSortModel SettingsContract.

Module SettingsClient.
Local Opaque Prepare Prepare_post_keys Prepare_post_values Locate.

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

(* A single comparison at the cut identifies the first matching pair. *)
Definition inspect (xs : list row) cut q :=
  match nth_error xs cut with
  | Some r => if matches q r then Some (snd r) else None
  | None => None
  end.
Definition answer xs q := option_map (@snd nat nat) (hd_error (filter (matches q) xs)).

Lemma first_at xs cut q : StronglySorted key_le xs ->
  (forall i r, nth_error xs i = Some r -> i < cut -> fst r < q) ->
  (forall r, nth_error xs cut = Some r -> q <= fst r) ->
  inspect xs cut q = answer xs q.
Proof.
  revert cut. induction xs as [|x xs IH]; intros [|cut] sorted before after; try reflexivity.
  - specialize (after x eq_refl). unfold inspect, answer. cbn [nth_error filter].
    destruct (matches q x) eqn:e; [reflexivity|].
    unfold matches in e. apply Nat.eqb_neq in e.
    assert (none : filter (matches q) xs = []).
    { inversion sorted as [|? ? tail all]; subst. clear IH tail sorted before.
      induction all as [|r rest le _ IH]; [reflexivity|].
      cbn [filter]. unfold matches at 1. unfold key_le in le.
      rewrite (proj2 (Nat.eqb_neq (fst r) q) ltac:(lia)). exact IH. }
    now rewrite none.
  - inversion sorted; subst.
    pose proof (before 0 x eq_refl (Nat.lt_0_succ _)) as lt.
    assert (skip : matches q x = false) by (apply Nat.eqb_neq; lia).
    unfold answer. cbn [filter]. rewrite skip.
    apply IH; [assumption| |exact after].
    intros i r at_i bound. exact (before (S i) r at_i (proj1 (Nat.succ_lt_mono _ _) bound)).
Qed.

Lemma round i : i <= 3 -> value (ix i) = i.
Proof. destruct i as [|[|[|[|i]]]]; intro bound; try lia; reflexivity. Qed.

Lemma position (xs : list row) i r : nth_error xs i = Some r -> i < length xs.
Proof. intro found. apply nth_error_Some. rewrite found. discriminate. Qed.

Theorem lookup k v q :
  holdfast_Span_CanRead byte k = true ->
  let post := Prepare_post_keys k v in
  let data := Prepare_post_values k v in
  if Prepare k v then
    value (Locate post q) <= value (len k) /\
    (forall i, holdfast_and (holdfast_int_le 4 (ix 0) i) (holdfast_int_lt 4 i (Locate post q)) = true ->
       holdfast_int_lt 0 (read post i) q = true) /\
    (forall i, holdfast_and (holdfast_int_le 4 (Locate post q) i) (holdfast_int_lt 4 i (len post)) = true ->
       holdfast_int_le 0 q (read post i) = true) /\
    inspect (rows post data) (value (Locate post q)) (octet q) = answer (rows k v) (octet q)
  else post = k /\ data = v.
Proof.
  intros readable post data.
  pose proof (prepare_contract k v) as prepared. unfold public_sort in prepared. fold post data in prepared.
  destruct (Prepare k v); [|exact prepared].
  destruct prepared as (size & limit & rights & sorted & stable).
  assert (small : value (len post) <= 3) by lia.
  rewrite readable in rights.
  pose proof (ordered post data small sorted) as order.
  pose proof (Locate_ensures_0 post q rights order) as bound. apply value_le in bound.
  pose proof (Locate_ensures_1 post q rights order) as prefix.
  pose proof (Locate_ensures_2 post q rights order) as suffix.
  split; [lia|]. split; [exact prefix|]. split; [exact suffix|].
  unfold answer. rewrite <- stable. apply first_at; [exact sorted| |].
  - intros i r at_i lt. rewrite at_index in at_i by lia. injection at_i as <-.
    apply byte_lt. apply prefix. apply holdfast_and_intro.
    + apply value_le. change (0 <= value (ix i)). lia.
    + apply word_lt. rewrite round by lia. exact lt.
  - intros r at_cut.
    pose proof (position _ _ _ at_cut) as exists_cut.
    unfold rows in exists_cut. rewrite map_length, seq_length in exists_cut.
    rewrite at_index in at_cut by assumption. injection at_cut as <-.
    apply byte_le. apply suffix. apply holdfast_and_intro.
    + apply value_le. rewrite round by lia. reflexivity.
    + apply word_lt. rewrite round by lia. exact exists_cut.
Qed.

Example unstable : answer [(3,55); (8,21); (8,34)] 8 <> answer [(3,55); (8,34); (8,21)] 8.
Proof. discriminate. Qed.
Example weak_prefix : inspect [(3,55); (8,21); (8,34)] 2 8 <> answer [(3,55); (8,21); (8,34)] 8.
Proof. discriminate. Qed.
Example key_write : inspect [(9,21); (8,34)] 0 8 <> answer [(9,21); (8,34)] 8.
Proof. discriminate. Qed.
Example payload_write : inspect [(8,34)] 0 8 <> answer [(8,21)] 8.
Proof. discriminate. Qed.
End SettingsClient.
