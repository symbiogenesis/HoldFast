(* SPDX-License-Identifier: Apache-2.0 *)

(* Interpret [the search](lower_bound.v) over the read functions and word
   order exported by [ordinary elaboration](../toolchain/elaborate_types.py).
   The executable in this theorem is the fuel-bounded mathematical search. *)
Module LowerBoundWords.
Local Open Scope Z_scope.
Import LowerBound.
Module W := HoldFastWordReplay.

Fixpoint digits (n : nat) (z : Z) : holdfast_bits :=
  match n with
  | O => holdfast_bnil
  | S k => holdfast_bcons (z mod 2 =? 1) (digits k (z / 2))
  end.

Lemma digits_width n z : holdfast_bits_len (digits n z) = n.
Proof. revert z. induction n; intro z; cbn [digits holdfast_bits_len]; auto. Qed.

Lemma digits_value n z :
  0 <= z < W.capacity n -> HoldFastUnsigned.little (digits n z) = z.
Proof.
  revert z. induction n as [|n IH]; intros z H; cbn [W.capacity] in H.
  - cbn. lia.
  - cbn [digits HoldFastUnsigned.little].
    pose proof (Z.div_mod z 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound z 2 ltac:(lia)).
    rewrite IH by lia. unfold HoldFastUnsigned.digit.
    destruct (z mod 2 =? 1) eqn:E; [apply Z.eqb_eq in E | apply Z.eqb_neq in E]; lia.
Qed.

Definition index (z : Z) := holdfast_mk_int 4 (holdfast_bits_rev (digits 64 z)).
Definition value := W.unsigned 4.

Lemma index_value z : 0 <= z < limit -> value (index z) = z.
Proof.
  intro H. unfold value, W.unsigned, index, holdfast_mk_int. cbn [holdfast_int_bits].
  rewrite holdfast_bits_word_exact by (rewrite holdfast_bits_rev_length, digits_width; reflexivity).
  change 0 with (HoldFastUnsigned.little holdfast_bnil).
  unfold holdfast_bits_rev. rewrite <- HoldFastUnsigned.rev_value, holdfast_bits_rev_acc_rev.
  apply digits_value. exact H.
Qed.

Lemma value_range i : 0 <= value i < limit.
Proof. exact (W.range 4 i). Qed.

(* Apply the order and conversion lemmas without unfolding 64 digits or
   reducing the entire search in tactics attempting unification. *)
Local Opaque index W.unsigned holdfast_int_le holdfast_int_lt holdfast_and search.

Lemma value_index i : index (value i) = i.
Proof.
  pose proof (index_value _ (value_range i)) as H.
  apply holdfast_int_le_antisym; apply (proj2 (W.le 4 _ _ eq_refl)); unfold value in *; lia.
Qed.

Definition represented tag (decode : holdfast_int tag -> Z) :=
  forall (a : holdfast_WordSpan (holdfast_int tag)) key,
  let len := holdfast_WordSpan_Length _ a in
  let read := holdfast_WordSpan_Read _ a in
  holdfast_WordSpan_CanRead _ a = true ->
  (forall i j, holdfast_and (holdfast_int_le 4 i j) (holdfast_int_lt 4 j len) = true ->
     holdfast_int_le tag (read i) (read j) = true) ->
  exists r, search binary 64 (fun i => decode (read (index i))) (value len) (decode key)
      0 (value len) = Some (value r) /\
    holdfast_int_le 4 r len = true /\
    (forall i, holdfast_and (holdfast_int_le 4 holdfast_usize_zero i) (holdfast_int_lt 4 i r) = true ->
       holdfast_int_lt tag (read i) key = true) /\
    (forall i, holdfast_and (holdfast_int_le 4 r i) (holdfast_int_lt 4 i len) = true ->
       holdfast_int_le tag key (read i) = true).

Theorem represented_search tag decode
    (Le : forall a b, holdfast_int_le tag a b = true <-> decode a <= decode b)
    (Lt : forall a b, holdfast_int_lt tag a b = true <-> decode a < decode b) :
    represented tag decode.
Proof.
  intros a key len read _ S.
  pose proof (value_range len) as N.
  assert (Order : forall i j, 0 <= i -> i <= j < value len ->
          decode (read (index i)) <= decode (read (index j))).
  { intros i j I J. apply (proj1 (Le _ _)), S, holdfast_and_intro.
    - apply (proj2 (W.le 4 _ _ eq_refl)). change (value (index i) <= value (index j)).
      rewrite !index_value by lia. lia.
    - apply (proj2 (W.lt 4 _ _ eq_refl)). change (value (index j) < value len).
      rewrite index_value by lia. lia. }
  destruct (authored_cut (fun i => decode (read (index i))) _ (decode key) N Order)
    as [r [Run [Bounds [Left Right]]]].
  exists (index r). split; [rewrite index_value by lia; exact Run |].
  split.
  - apply (proj2 (W.le 4 _ _ eq_refl)). change (value (index r) <= value len).
    rewrite index_value by lia. lia.
  - split; intros i Guard.
    + apply holdfast_and_right, (proj1 (W.lt 4 _ _ eq_refl)) in Guard.
      change (value i < value (index r)) in Guard. rewrite index_value in Guard by lia.
      pose proof (value_range i). specialize (Left (value i) ltac:(lia)).
      cbn beta in Left. rewrite value_index in Left. apply Lt. exact Left.
    + pose proof (holdfast_and_left _ _ Guard) as L.
      apply (proj1 (W.le 4 _ _ eq_refl)) in L. change (value (index r) <= value i) in L.
      rewrite index_value in L by lia.
      apply holdfast_and_right, (proj1 (W.lt 4 _ _ eq_refl)) in Guard.
      change (value i < value len) in Guard.
      specialize (Right (value i) ltac:(lia)). cbn beta in Right.
      rewrite value_index in Right. apply Le. exact Right.
Qed.

Theorem i64_cut : represented 8 (W.signed 8).
Proof. exact (represented_search _ _ (W.signed_le 8) (W.signed_lt 8)). Qed.

Theorem usize_cut : represented 4 (W.unsigned 4).
Proof.
  apply represented_search; intros; [apply W.le | apply W.lt]; reflexivity.
Qed.
End LowerBoundWords.
