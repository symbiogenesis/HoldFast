(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import ZArith Lia Lists.List Bool.Bool.
Require Import bounded_bytes bounded_words owned_fifo.
Import HoldFast_Collections_Bytes.

(* Interpret the [byte ring](../../stdlib/collections/bounded-collections/Bytes.hf)
   directly over its generated words and byte store. A logical traversal
   takes one step per element, independently of the tail calculation. *)
Module BoundedFifo.
Module W := HoldFastWordReplay.
Local Abbreviation byte := (holdfast_int 0).
Local Abbreviation word := (holdfast_int 4).
Local Abbreviation span := (holdfast_Span byte).
Local Abbreviation read := (holdfast_Span_Read byte).
Local Abbreviation len := (holdfast_Span_Length byte).
Local Abbreviation write := (holdfast_Span_Write byte).
Local Abbreviation ltIndex := (holdfast_int_lt 4).
Local Abbreviation add := (holdfast_int_add 4).
Local Abbreviation sub := (holdfast_int_sub 4).
Local Abbreviation zero := (holdfast_nat_to_usize 0).
Local Abbreviation one := (holdfast_nat_to_usize 1).

Definition value (i : word) := Z.to_nat (W.unsigned 4 i).

Lemma value_zero : value zero = 0.
Proof. reflexivity. Qed.

Lemma value_one : value one = 1.
Proof. reflexivity. Qed.

Lemma value_inj a b : value a = value b -> a = b.
Proof.
  unfold value. intro same. apply holdfast_int_le_antisym;
    apply (proj2 (W.le 4 _ _ eq_refl)); pose proof (W.range 4 a); pose proof (W.range 4 b); lia.
Qed.

Lemma below a b : ltIndex a b = (value a <? value b).
Proof.
  apply eq_true_iff_eq. rewrite W.lt by reflexivity. rewrite Nat.ltb_lt.
  unfold value. pose proof (W.range 4 a). pose proof (W.range 4 b). lia.
Qed.

Lemma sum_bounded a b c :
  value a + value b <= value c -> value (add a b) = value a + value b.
Proof.
  unfold value. intro bound.
  pose proof (W.range 4 a). pose proof (W.range 4 b). pose proof (W.range 4 c).
  rewrite W.sum by lia. lia.
Qed.

Lemma difference a b :
  value b <= value a -> value (sub a b) = value a - value b.
Proof.
  unfold value. intro bound. pose proof (W.range 4 a). pose proof (W.range 4 b).
  pose proof (W.range 4 (sub a b)) as r. rewrite W.full_capacity in r.
  pose proof (W.sum_cases 4 b (sub a b)) as h.
  cbv zeta in h. rewrite holdfast_int_sub_add in h. lia.
Qed.

Local Opaque value holdfast_int_lt holdfast_int_add holdfast_int_sub holdfast_int_eq.

Definition valid (s : span) h n :=
  value n <= value (len s) /\ (value h < value (len s) \/ value h = 0).

Definition step c h := if holdfast_int_eq 4 (add h one) c then zero else add h one.

Lemma step_position c h : value h < value c ->
  value (step c h) = if S (value h) =? value c then 0 else S (value h).
Proof.
  intro inside. assert (next : value (add h one) = S (value h)).
  { rewrite (sum_bounded _ _ c); rewrite value_one; lia. }
  unfold step. destruct (holdfast_int_eq 4 (add h one) c) eqn:equal.
  - apply holdfast_int_eq_true in equal. rewrite equal in next.
    now rewrite next, Nat.eqb_refl, value_zero.
  - destruct (Nat.eqb_spec (S (value h)) (value c)); [|exact next].
    assert (add h one = c) as same by (apply value_inj; lia).
    rewrite same, holdfast_int_eq_refl in equal. discriminate.
Qed.

Lemma step_inside c h : value h < value c -> value (step c h) < value c.
Proof.
  intro inside. rewrite step_position by assumption.
  destruct (Nat.eqb_spec (S (value h)) (value c)); lia.
Qed.

Fixpoint slot c h i :=
  match i with
  | 0 => h
  | S k => slot c (step c h) k
  end.

Theorem slot_position c h i : value h < value c -> i < value c ->
  value (slot c h i) =
  if i <? value c - value h then value h + i else i - (value c - value h).
Proof.
  revert h. induction i as [|i IH]; intros h inside bound; cbn [slot].
  - destruct (Nat.ltb_spec0 0 (value c - value h)); lia.
  - rewrite IH by (try apply step_inside; lia).
    rewrite step_position by assumption.
    destruct (Nat.eqb_spec (S (value h)) (value c));
      [destruct (Nat.ltb_spec0 i (value c - 0)) |
       destruct (Nat.ltb_spec0 i (value c - S (value h)))];
      destruct (Nat.ltb_spec0 (S i) (value c - value h)); lia.
Qed.

Lemma slot_distinct c h i j :
  value h < value c -> i < j -> j < value c -> slot c h j <> slot c h i.
Proof.
  intros inside prior bound same.
  apply (f_equal value) in same. rewrite !slot_position in same by lia.
  destruct (Nat.ltb_spec0 j (value c - value h)),
    (Nat.ltb_spec0 i (value c - value h)); lia.
Qed.

Definition live_slot (s : span) h n p :=
  exists i, i < value n /\ p = slot (len s) h i.

Theorem live_slot_location s h n i : valid s h n -> i < value n ->
  let p := slot (len s) h i in
  value p = (value h + i) mod value (len s) /\ value p < value (len s).
Proof.
  intros [live head] bound. cbv zeta. rewrite slot_position by lia.
  destruct (Nat.ltb_spec0 i (value (len s) - value h)).
  - rewrite Nat.mod_small by lia. lia.
  - split; [apply Nat.mod_unique with (q := 1)|]; lia.
Qed.

Lemma write_frame s p q x : p <> q -> read (write s p x) q = read s q.
Proof.
  intro different. apply holdfast_Span_Read_write_other_ne.
  unfold holdfast_int_ne. destruct (holdfast_int_eq 4 p q) eqn:E.
  - now apply holdfast_int_eq_true in E.
  - reflexivity.
Qed.

Fixpoint contents (s : span) h n : list byte :=
  match n with
  | 0 => nil
  | S k => read s h :: contents s (step (len s) h) k
  end.

Theorem contents_length s h n : length (contents s h n) = n.
Proof. revert h. induction n; intro h; cbn [contents length]; auto. Qed.

Lemma contents_write_tail s h n x :
  value h < value (len s) -> n < value (len s) ->
  contents (write s (slot (len s) h n) x) h (S n) = contents s h n ++ (x :: nil).
Proof.
  revert h. induction n as [|n IH]; intros h inside bound.
  - cbn [slot contents]. now rewrite holdfast_Span_Read_write_same.
  - change (read (write s (slot (len s) h (S n)) x) h ::
      contents (write s (slot (len s) (step (len s) h) n) x) (step (len s) h) (S n) =
      read s h :: (contents s (step (len s) h) n ++ x :: nil)).
    rewrite write_frame by exact (slot_distinct _ h 0 (S n) inside (Nat.lt_0_succ _) bound).
    f_equal. apply IH; [now apply step_inside | lia].
Qed.

Lemma tail_write (s : span) h n x :
  value h < value (len s) -> value n < value (len s) ->
  holdfast_d23_Enqueue_post_items s h n x = write s (slot (len s) h (value n)) x.
Proof.
  intros inside room. unfold holdfast_d23_Enqueue_post_items, holdfast_int_wrap_add.
  rewrite (below n (len s)), (proj2 (Nat.ltb_lt _ _) room).
  rewrite (below n (sub _ _)), difference by lia.
  destruct (Nat.ltb_spec0 (value n) (value (len s) - value h)) as [free|wrap].
  - assert (sum : value (add h n) = value h + value n) by (apply (sum_bounded _ _ (len s)); lia).
    assert (target : add h n = slot (len s) h (value n)).
    { apply value_inj. rewrite slot_position by assumption.
      rewrite (proj2 (Nat.ltb_lt _ _) free). exact sum. }
    assert (guard : ltIndex (add h n) (len s) = true).
    { rewrite below, sum. apply Nat.ltb_lt. lia. }
    now rewrite guard, target.
  - assert (offset : value (sub n (sub (len s) h)) = value n - (value (len s) - value h)).
    { rewrite difference; rewrite difference; lia. }
    assert (target : sub n (sub (len s) h) = slot (len s) h (value n)).
    { apply value_inj. rewrite slot_position by assumption.
      apply Nat.nlt_ge in wrap. rewrite (proj2 (Nat.ltb_ge _ _) wrap). exact offset. }
    assert (guard : ltIndex (sub n (sub (len s) h)) (len s) = true).
    { rewrite below, offset. apply Nat.ltb_lt. lia. }
    now rewrite guard, target.
Qed.

Theorem enqueue_fifo (s : span) h n x :
  valid s h n ->
  let s' := holdfast_d23_Enqueue_post_items s h n x in
  let n' := holdfast_d23_Enqueue_post_count s h n x in
  let accepted := holdfast_d23_Enqueue s h n x in
  valid s' h n' /\ len s' = len s /\
  if value n <? value (len s) then
    accepted = true /\ value n' = S (value n) /\
    contents s' h (value n') = contents s h (value n) ++ (x :: nil)
  else accepted = false /\ s' = s /\ n' = n.
Proof.
  intros [live head]. cbv zeta.
  unfold holdfast_d23_Enqueue_post_count, holdfast_d23_Enqueue.
  rewrite below. destruct (Nat.ltb_spec0 (value n) (value (len s))) as [room|full].
  - assert (inside : value h < value (len s)) by lia.
    rewrite tail_write by assumption.
    match goal with |- context [add n ?unit] => change unit with one end.
    assert (more : value (add n one) = S (value n)).
    { rewrite (sum_bounded _ _ (len s)); rewrite value_one; lia. }
    split.
    + unfold valid. split; [change (value (add n one) <= value (len s)); lia|exact head].
    + rewrite more. repeat split. now apply contents_write_tail.
  - apply Nat.nlt_ge in full. unfold holdfast_d23_Enqueue_post_items.
    rewrite below, (proj2 (Nat.ltb_ge _ _) full).
    split; [now split|]. repeat split.
Qed.

Theorem dequeue_fifo (s : span) h n prior :
  valid s h n ->
  let accepted := holdfast_d40_Dequeue s h n prior in
  let x := holdfast_d40_Dequeue_post_value s h n prior in
  let h' := holdfast_d40_Dequeue_post_head s h n prior in
  let n' := holdfast_d40_Dequeue_post_count s h n prior in
  holdfast_d35_Front s h n prior = accepted /\
  holdfast_d35_Front_post_value s h n prior = x /\
  valid s h' n' /\
  if 0 <? value n then
    accepted = true /\ value n = S (value n') /\ h' = step (len s) h /\
    contents s h (value n) = x :: contents s h' (value n')
  else accepted = false /\ x = prior /\ h' = h /\ n' = n.
Proof.
  intro wf. cbv zeta. split; [reflexivity|]. split; [reflexivity|].
  unfold holdfast_d40_Dequeue, holdfast_d40_Dequeue_post_value,
    holdfast_d40_Dequeue_post_head, holdfast_d40_Dequeue_post_count.
  match goal with |- context [ltIndex ?z n] => change z with zero end.
  match goal with |- context [add h ?unit] => change unit with one end.
  rewrite !below, value_zero. destruct (Nat.ltb_spec0 0 (value n)) as [present|empty].
  - destruct wf as [live head]. assert (inside : value h < value (len s)) by lia.
    rewrite (proj2 (Nat.ltb_lt _ _) inside). cbn [holdfast_and]. fold (step (len s) h).
    assert (smaller : value n = S (value (sub n one))).
    { rewrite difference; rewrite value_one; lia. }
    split.
    + split; [lia |left; now apply step_inside].
    + split; [reflexivity|]. split; [assumption|]. split; [reflexivity|]. now rewrite smaller at 1.
  - cbn [holdfast_and]. split; [assumption|]. repeat split.
Qed.

Fixpoint drain (s : span) h n prior fuel : option (list byte) :=
  match fuel with
  | 0 => if holdfast_d40_Dequeue s h n prior then None else Some nil
  | S k =>
      if holdfast_d40_Dequeue s h n prior then
        let x := holdfast_d40_Dequeue_post_value s h n prior in
        let h' := holdfast_d40_Dequeue_post_head s h n prior in
        let n' := holdfast_d40_Dequeue_post_count s h n prior in
        option_map (cons x) (drain s h' n' x k)
      else None
  end.

Theorem drain_fifo s h n prior : valid s h n ->
  drain s h n prior (value n) = Some (contents s h (value n)).
Proof.
  remember (value n) as count eqn:E. revert h n prior E.
  induction count as [|k IH]; intros h n prior E wf;
    destruct (dequeue_fifo s h n prior wf) as (_ & _ & valid_after & outcome);
    rewrite <- E in outcome.
  - destruct outcome as (absent & _). cbn [drain]. now rewrite absent.
  - destruct outcome as (present & smaller & _ & front).
    cbn [drain]. rewrite present, front. injection smaller as smaller.
    rewrite IH by assumption. now rewrite smaller.
Qed.

Theorem enqueue_slot s h n x :
  valid s h n -> value n < value (len s) ->
  let s' := holdfast_d23_Enqueue_post_items s h n x in
  let n' := holdfast_d23_Enqueue_post_count s h n x in
  let tail := slot (len s) h (value n) in
  ~live_slot s h n tail /\ read s' tail = x /\
  (forall p, tail <> p -> read s' p = read s p) /\
  (forall p, live_slot s' h n' p <-> p = tail \/ live_slot s h n p).
Proof.
  intros wf room. cbv zeta.
  destruct (enqueue_fifo s h n x wf) as (_ & extent & effect).
  rewrite (proj2 (Nat.ltb_lt _ _) room) in effect.
  destruct effect as (_ & count & _). destruct wf as [live head].
  split.
  - intros (i & earlier & same).
    exact (slot_distinct (len s) h i (value n) ltac:(lia) earlier room same).
  - split; [rewrite tail_write by lia; apply holdfast_Span_Read_write_same|].
    split; [intros; rewrite tail_write by lia; now apply write_frame|].
    intro p. unfold live_slot. rewrite extent, count. split.
    + intros (i & bound & same). destruct (Nat.eq_dec i (value n)) as [->|other]; auto.
      right. exists i. split; [lia|assumption].
    + intros [->|(i & bound & same)].
      * exists (value n). split; [lia|reflexivity].
      * exists i. split; [lia|assumption].
Qed.

Theorem dequeue_slot s h n prior :
  valid s h n -> 0 < value n ->
  let h' := holdfast_d40_Dequeue_post_head s h n prior in
  let n' := holdfast_d40_Dequeue_post_count s h n prior in
  ~live_slot s h' n' h /\
  (forall p, live_slot s h n p <-> p = h \/ live_slot s h' n' p).
Proof.
  intros wf present. cbv zeta.
  destruct (dequeue_fifo s h n prior wf) as (_ & _ & _ & effect).
  rewrite (proj2 (Nat.ltb_lt _ _) present) in effect.
  destruct effect as (_ & count & advance & _).
  destruct wf as [live head]. unfold live_slot. rewrite advance. split.
  - intros (i & bound & same).
    apply (slot_distinct (len s) h 0 (S i)); try lia. symmetry. exact same.
  - intro p. split.
    + intros ([|i] & bound & same).
      * left. exact same.
      * right. exists i. split; [lia|exact same].
    + intros [->|(i & bound & same)].
      * exists 0. split; [lia|reflexivity].
      * exists (S i). split; [lia|exact same].
Qed.

Theorem contents_index s h n i : i < n ->
  nth_error (contents s h n) i = Some (read s (slot (len s) h i)).
Proof.
  revert h n. induction i as [|i IH]; intros h [|n] bound; try lia.
  - reflexivity.
  - cbn [contents slot nth_error]. apply IH. lia.
Qed.

Theorem enqueue_drain s h n x prior :
  valid s h n ->
  let s' := holdfast_d23_Enqueue_post_items s h n x in
  let n' := holdfast_d23_Enqueue_post_count s h n x in
  drain s' h n' prior (value n') =
    Some (contents s h (value n) ++ (if value n <? value (len s) then x :: nil else nil)).
Proof.
  intro wf. cbv zeta. destruct (enqueue_fifo s h n x wf) as (after & _ & effect).
  rewrite drain_fifo by exact after.
  destruct (value n <? value (len s)).
  - destruct effect as (_ & _ & appended). now rewrite appended.
  - destruct effect as (_ & unchanged & same_count). now rewrite unchanged, same_count, app_nil_r.
Qed.

Local Abbreviation copy := (holdfast_Span_CopyPrefix byte).
Local Abbreviation slice := (holdfast_Span_Slice byte).
Local Abbreviation restore := (holdfast_Span_Restore byte).
Local Abbreviation leIndex := (holdfast_int_le 4).

Local Transparent value.

Lemma at_most a b : leIndex a b = (value a <=? value b).
Proof.
  apply eq_true_iff_eq. rewrite W.le by reflexivity. rewrite Nat.leb_le.
  unfold value. pose proof (W.range 4 a). pose proof (W.range 4 b). lia.
Qed.

Local Opaque value.

Lemma first_range s d h n p :
  read (copy d (slice s h n) n) p =
    if value p <? value n then read s (add h p) else read d p.
Proof.
  change (read (copy d (slice s h n) n) p) with
    (if holdfast_in_extent p zero n
           then read s (add h (add zero (sub p zero))) else read d p).
  rewrite holdfast_int_sub_add. unfold holdfast_in_extent.
  change (holdfast_extent_end zero n) with n.
  now rewrite at_most, value_zero, below.
Qed.

Lemma second_range s d k n p :
  let r := sub n k in
  read (restore d (copy (slice d k r) s r)) p =
    if (value k <=? value p) && (value p <? value n) then read s (sub p k) else read d p.
Proof.
  cbv zeta.
  change (read (restore d (copy (slice d k (sub n k)) s (sub n k))) p) with
    (if holdfast_in_extent p (add k zero) (sub n k)
           then read s (add zero (sub p (add k zero))) else read d p).
  assert (same : add k zero = k).
  { apply value_inj. rewrite (sum_bounded _ _ k); rewrite value_zero; lia. }
  rewrite same. change zero with holdfast_usize_zero. rewrite holdfast_int_usize_zero_left.
  unfold holdfast_in_extent, holdfast_extent_end.
  assert (end_at : (if holdfast_int_eq 4 k holdfast_usize_zero then sub n k else add k (sub n k)) = n).
  { destruct (holdfast_int_eq 4 k holdfast_usize_zero) eqn:E; [|apply holdfast_int_sub_add].
    apply holdfast_int_eq_true in E. subst k.
    now rewrite <- (holdfast_int_usize_zero_left (sub n holdfast_usize_zero)), holdfast_int_sub_add. }
  now rewrite end_at, at_most, below.
Qed.

Definition moved := holdfast_d124_MoveFifo_post_dst.

Lemma tail_index s h p :
  value h <= value (len s) -> value p < value (len s) - value h ->
  add h p = slot (len s) h (value p).
Proof.
  intros bound inside. apply value_inj.
  rewrite slot_position by lia. rewrite (proj2 (Nat.ltb_lt _ _) inside).
  apply (sum_bounded _ _ (len s)). lia.
Qed.

Theorem move_fifo_byte s h n d dh p :
  valid s h n -> value n <= value (len d) ->
  read (moved s h n d dh zero) p =
    if value p <? value n then read s (slot (len s) h (value p)) else read d p.
Proof.
  intros [live head] fits. unfold moved, holdfast_d124_MoveFifo_post_dst, holdfast_d117_CopyFifoRun_post_dst.
  set (k := sub (len s) h).
  assert (room : value k = value (len s) - value h) by (unfold k; apply difference; lia).
  rewrite at_most. destruct (Nat.leb_spec0 (value n) (value k)) as [one_run|wrapped].
  - rewrite first_range. destruct (Nat.ltb_spec0 (value p) (value n)); [|reflexivity].
    now rewrite (tail_index s h p) by lia.
  - assert (guard : leIndex (sub n k) (sub (len d) k) = true).
    { rewrite at_most, !difference by lia. apply Nat.leb_le. lia. }
    assert (bound : leIndex k (len d) = true) by (rewrite at_most; apply Nat.leb_le; lia).
    rewrite bound, guard.
    set (first := copy d (slice s h k) k).
    change (read (restore first (copy (slice first k (sub n k)) s (sub n k))) p =
      if value p <? value n then read s (slot (len s) h (value p)) else read d p).
    unfold first.
    rewrite second_range, first_range.
    destruct (Nat.leb_spec0 (value k) (value p)), (Nat.ltb_spec0 (value p) (value n)),
      (Nat.ltb_spec0 (value p) (value k)); try lia; cbn [andb]; try reflexivity.
    + f_equal. apply value_inj. rewrite difference, slot_position by lia.
      rewrite (proj2 (Nat.ltb_ge (value p) (value (len s) - value h)) ltac:(lia)). lia.
    + now rewrite (tail_index s h p) by lia.
Qed.

Lemma contents_ext (xs ys : list byte) : length xs = length ys ->
  (forall i, i < length xs -> nth_error xs i = nth_error ys i) -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] same entries; try discriminate; [reflexivity|].
  cbn [length] in same, entries.
  pose proof (entries 0 (Nat.lt_0_succ _)) as first. cbn [nth_error] in first.
  injection first as equal. subst y. f_equal. apply IH; [lia|].
  intros i bound. exact (entries (S i) ltac:(lia)).
Qed.

Theorem move_fifo s h n d dh :
  valid s h n -> value n <= value (len d) ->
  let out := moved s h n d dh zero in
  let count := holdfast_d124_MoveFifo_post_dstCount s h n d dh zero in
  let head := holdfast_d124_MoveFifo_post_dstHead s h n d dh zero in
  holdfast_d124_MoveFifo s h n d dh zero = true /\
  holdfast_d124_MoveFifo_post_src s h n d dh zero = s /\
  holdfast_d124_MoveFifo_post_srcHead s h n d dh zero = zero /\
  holdfast_d124_MoveFifo_post_srcCount s h n d dh zero = zero /\
  head = zero /\ count = n /\ len out = len d /\ valid out head count /\
  contents out head (value count) = contents s h (value n) /\
  (forall p, ~live_slot s zero zero p) /\
  (forall p, live_slot out head count p <-> value p < value n).
Proof.
  intros wf fits out count head.
  assert (size : len out = len d).
  { unfold out, moved, holdfast_d124_MoveFifo_post_dst. repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity. }
  change head with zero. change count with n.
  do 7 (split; [reflexivity || exact size|]).
  split; [split; [now rewrite size | right; apply value_zero]|].
  assert (at_zero : forall i, i < value n -> value (slot (len out) zero i) = i).
  { intros i live. rewrite size, slot_position, value_zero by (rewrite ?value_zero; lia).
    destruct (Nat.ltb_spec0 i (value (len d) - 0)); lia. }
  split.
  - apply contents_ext; rewrite !contents_length; [reflexivity|].
    intros i live. rewrite !contents_index by assumption.
    unfold out at 1. rewrite move_fifo_byte by assumption.
    rewrite at_zero by assumption. now rewrite (proj2 (Nat.ltb_lt _ _) live).
  - split.
    + intros p (i & bound & _). rewrite value_zero in bound. lia.
    + intro p. split.
      * intros (i & bound & ->). now rewrite at_zero.
      * intro bound. exists (value p). split; [assumption|].
        apply value_inj. now rewrite at_zero.
Qed.

(* The physical source indices of the two contiguous copies. *)
Definition move_reads s h n :=
  OwnedFifo.runs (value (len s)) (value h) (value n).

Theorem move_read_order s h n i :
  valid s h n -> i < value n ->
  nth_error (move_reads s h n) i = Some (value (slot (len s) h i)).
Proof.
  intros wf inside. rewrite (proj1 (live_slot_location s h n i wf inside)).
  destruct wf. unfold move_reads. apply OwnedFifo.runs_index; lia.
Qed.

Theorem move_fifo_reads s h n :
  valid s h n ->
  length (move_reads s h n) = value n /\
  forall p, In (value p) (move_reads s h n) <-> live_slot s h n p.
Proof.
  intro wf. assert (size : length (move_reads s h n) = value n) by apply OwnedFifo.runs_length.
  split; [assumption|]. intro p. split.
  - intro found. apply In_nth_error in found as [i loc].
    assert (inside : i < value n) by (rewrite <- size; apply nth_error_Some; congruence).
    exists i. split; [assumption|]. apply value_inj. rewrite move_read_order in loc by assumption.
    congruence.
  - intros (i & bound & ->). now apply nth_error_In with (n := i), move_read_order.
Qed.

End BoundedFifo.
