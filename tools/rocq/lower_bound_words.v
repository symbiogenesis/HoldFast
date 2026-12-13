(* SPDX-License-Identifier: Apache-2.0 *)

(* Interpret [the search](lower_bound.v) over the read functions and word
   order exported by [ordinary elaboration](../toolchain/elaborate_types.py).
   The simulation compares two fuel-bounded mathematical searches. *)
From Stdlib Require Import ZArith Lia.
Require Import lower_bound WordSearchPrelude.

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

Lemma zero_value : value holdfast_usize_zero = 0.
Proof. reflexivity. Qed.

Lemma one_value : W.unsigned 4 (holdfast_nat_to_usize 1) = 1.
Proof. reflexivity. Qed.

(* Apply the order and conversion lemmas without unfolding 64 digits or
   reducing the entire search in tactics attempting unification. *)
Local Opaque index W.unsigned holdfast_int_le holdfast_int_lt holdfast_and.

Lemma value_index i : index (value i) = i.
Proof.
  pose proof (index_value _ (value_range i)) as H.
  apply holdfast_int_le_antisym; apply (proj2 (W.le 4 _ _ eq_refl)); unfold value in *; lia.
Qed.

Module M := HoldFastMidpoint.
Definition next m := holdfast_int_add 4 m (holdfast_nat_to_usize 1).

Lemma word_step lo hi :
  holdfast_int_lt 4 lo hi = true ->
  let m := M.middle lo hi in
  value m = half (value lo) (value hi) /\
  value lo <= value m < value hi /\ value (next m) = value m + 1.
Proof.
  intro G. destruct (M.midpoint lo hi G) as [_ [E [B _]]].
  cbv zeta. split; [exact E |]. split; [exact B |].
  unfold next, value.
  pose proof one_value as One.
  pose proof (W.range 4 hi). rewrite W.sum by lia. now rewrite One.
Qed.

Section Simulation.
Fixpoint word_search (tag : nat) (read : holdfast_int 4 -> holdfast_int tag)
    (key : holdfast_int tag) (fuel : nat) (lo hi : holdfast_int 4) : option (holdfast_int 4) :=
  if holdfast_int_lt 4 lo hi then
    match fuel with
    | O => None
    | S k =>
        let mid := M.middle lo hi in
        if holdfast_int_lt tag (read mid) key
        then word_search tag read key k (next mid) hi
        else word_search tag read key k lo mid
    end
  else Some lo.

Lemma test {A : Type} (f : A -> Z) (op : A -> A -> bool)
    (order : forall x y, op x y = true <-> f x < f y) a b :
    op a b = (f a <? f b).
Proof.
  apply Bool.eq_true_iff_eq. rewrite Z.ltb_lt. apply order.
Qed.

Local Opaque M.middle next.
Theorem simulation tag (decode : holdfast_int tag -> Z)
    (Lt : forall a b, holdfast_int_lt tag a b = true <-> decode a < decode b)
    (read : holdfast_int 4 -> holdfast_int tag) (key : holdfast_int tag)
    (len : holdfast_int 4) fuel lo hi :
  value lo <= value hi <= value len ->
  option_map value (word_search tag read key fuel lo hi) =
    search binary fuel (fun i => decode (read (index i))) (value len) (decode key) (value lo) (value hi).
Proof.
  revert lo hi. induction fuel as [|fuel IH]; intros lo hi Bounds;
    cbn [word_search search];
    rewrite <- (test value _ (fun x y => W.lt 4 x y eq_refl) lo hi);
    destruct (holdfast_int_lt 4 lo hi) eqn:G; try reflexivity.
  destruct (word_step lo hi G) as [E [B Next]].
  cbn [binary midpoint advance retreat]. rewrite <- E.
  pose proof (value_range lo).
  rewrite (proj2 (Z.leb_le 0 (value (M.middle lo hi))) ltac:(lia)),
          (proj2 (Z.ltb_lt (value (M.middle lo hi)) (value len)) ltac:(lia)).
  cbn [andb]. rewrite value_index, <- (test decode _ Lt).
  destruct (holdfast_int_lt tag (read (M.middle lo hi)) key).
  - rewrite <- Next. apply IH. lia.
  - apply IH. lia.
Qed.
End Simulation.

Local Opaque search word_search.

Definition represented tag (decode : holdfast_int tag -> Z) :=
  forall (a : holdfast_WordSpan (holdfast_int tag)) key,
  let len := holdfast_WordSpan_Length _ a in
  let read := holdfast_WordSpan_Read _ a in
  holdfast_WordSpan_CanRead _ a = true ->
  (forall i j, holdfast_and (holdfast_int_le 4 i j) (holdfast_int_lt 4 j len) = true ->
     holdfast_int_le tag (read i) (read j) = true) ->
  exists r, word_search tag read key 64 holdfast_usize_zero len = Some r /\
    search binary 64 (fun i => decode (read (index i))) (value len) (decode key)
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
  pose proof zero_value as Zero.
  pose proof (simulation tag decode Lt read key len 64 holdfast_usize_zero len ltac:(lia)) as Sim.
  rewrite Zero, Run in Sim.
  destruct (word_search tag read key 64 holdfast_usize_zero len) as [result|] eqn:R; [|discriminate].
  cbn [option_map] in Sim. injection Sim as Result.
  exists result. split; [reflexivity |]. rewrite <- (value_index result), Result.
  split; [rewrite index_value by lia; exact Run |].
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

(* The fold bounded by the initial width and the 64-comparison search have different
   iteration bounds. Their half-open contracts determine the same cut. *)
Module F := HoldFastSearch.
Lemma cuts_ordered tag a key x y :
  holdfast_int_le 4 y (holdfast_WordSpan_Length _ a) = true ->
  F.right tag a key x -> F.left tag a key y -> holdfast_int_le 4 y x = true.
Proof.
  intros Y R L. destruct (holdfast_int_lt 4 x y) eqn:C.
  - assert (Zx : holdfast_int_le 4 holdfast_usize_zero x = true).
    { apply (proj2 (W.le 4 _ _ eq_refl)). change (value holdfast_usize_zero <= value x).
      rewrite zero_value. apply value_range. }
    specialize (L x (holdfast_and_intro _ _ Zx C)).
    specialize (R x (holdfast_and_intro _ _ (holdfast_int_le_refl 4 x)
                     (holdfast_int_lt_le_trans 4 _ _ _ C Y))).
    exact (holdfast_int_lt_le_contra _ tag _ _ L R).
  - exact (holdfast_int_le_of_lt_false 4 _ _ C).
Qed.

Theorem fold_agrees tag decode (Model : represented tag decode)
    (a : holdfast_WordSpan (holdfast_int tag)) key :
  holdfast_WordSpan_CanRead _ a = true -> F.sorted tag a ->
  let len := holdfast_WordSpan_Length _ a in
  let read := holdfast_WordSpan_Read _ a in
  let r := F.result tag a key in
  word_search tag read key 64 holdfast_usize_zero len = Some r /\
  search binary 64 (fun i => decode (read (index i))) (value len) (decode key)
    0 (value len) = Some (value r).
Proof.
  intros Read Sort len read r.
  destruct (Model a key Read Sort) as [x [Run [Sim [B [L R]]]]].
  destruct (F.correct tag a key Sort) as [Bound [Left Right]].
  assert (E : x = r).
  { apply holdfast_int_le_antisym.
    - exact (cuts_ordered tag a key r x B Right L).
    - exact (cuts_ordered tag a key x r Bound R Left). }
  now rewrite <- E.
Qed.
End LowerBoundWords.
