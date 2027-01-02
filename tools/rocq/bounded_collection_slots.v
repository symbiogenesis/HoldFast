(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import ZArith NArith Lia Lists.List.
Require Import bounded_bytes bounded_words bounded_fifo runtime_ownership.
Import HoldFast_Collections_Bytes BoundedFifo RuntimeOwnership ListNotations.

(* Relate the [collection provider](../../stdlib/collections/bounded-collections/Bytes.hf)
   to [slot ownership](runtime_ownership.v). All bytes in the span are
   initialized. The collection's logical length can be strictly smaller. *)
Module CollectionSlots.
Module U := HoldFastUnsigned.
Local Open Scope nat_scope.
Local Abbreviation byte := (holdfast_int 0).
Local Abbreviation word := (holdfast_int 4).
Local Abbreviation span := (holdfast_Span byte).
Local Abbreviation len := (holdfast_Span_Length byte).
Local Abbreviation read := (holdfast_Span_Read byte).
Local Abbreviation model := (holdfast_Span_Model byte).
Local Abbreviation zero := (holdfast_nat_to_usize 0).
Local Abbreviation count := (holdfast_Seq_Count byte).

Lemma accumulator bits n :
  Z.of_nat (holdfast_bits_to_nat_acc bits n) = U.big bits (Z.of_nat n).
Proof.
  revert n. induction bits as [|b rest IH]; intro n; [reflexivity|].
  cbn [holdfast_bits_to_nat_acc U.big]. rewrite IH. f_equal. destruct b; cbn [U.digit]; lia.
Qed.

Lemma index_nat (p : word) : holdfast_int_to_nat 4 p = value p.
Proof.
  change (holdfast_bits_to_nat_acc (holdfast_int_bits 4 p) 0 =
    Z.to_nat (U.big (holdfast_int_bits 4 p) (Z.of_nat 0))).
  now rewrite <- accumulator, Nat2Z.id.
Qed.

(* The [packet literal argument](packet_resources.v) instantiated for
   words in the independently generated collection module. *)
Lemma digits w i :
  holdfast_bits_len (holdfast_nat_to_bits_lsb w i) = w /\
  ((Z.of_nat i < W.capacity w)%Z -> U.little (holdfast_nat_to_bits_lsb w i) = Z.of_nat i).
Proof.
  revert i. induction w as [|k IH]; intro i; cbn [holdfast_nat_to_bits_lsb holdfast_bits_len W.capacity U.little].
  - split; [reflexivity|lia].
  - destruct (IH (Nat.div2 i)) as [width decoded].
    split; [now rewrite width|]. intro bound. pose proof (Nat.div2_odd i).
    rewrite decoded by lia. destruct (Nat.odd i); cbn [U.digit Nat.b2n] in *; lia.
Qed.

Lemma index_roundtrip (p : word) : holdfast_nat_to_usize (value p) = p.
Proof.
  apply value_inj. generalize (W.range 4 p).
  change ((0 <= W.unsigned 4 p < W.capacity 64)%Z -> value (holdfast_nat_to_usize (value p)) = value p).
  intro bound. assert (fit : (Z.of_nat (value p) < W.capacity 64)%Z) by (unfold value; lia).
  destruct (digits 64 (value p)) as [width decoded].
  unfold value at 1. unfold W.unsigned, holdfast_nat_to_usize, holdfast_mk_int, holdfast_nat_to_bits.
  cbn [holdfast_int_bits]. rewrite holdfast_bits_word_exact by now rewrite holdfast_bits_rev_length.
  change 0%Z with (U.little holdfast_bnil). rewrite <- U.rev_value.
  unfold holdfast_bits_rev. rewrite holdfast_bits_rev_acc_rev. cbn [holdfast_bits_rev_acc].
  now rewrite decoded, Nat2Z.id.
Qed.

Local Opaque value.
Definition encode (b : byte) := Z.to_N (W.unsigned 0 b).
Fixpoint unpack (xs : holdfast_Seq byte) : list N :=
  match xs with
  | holdfast_Seq_Empty _ => []
  | holdfast_Seq_Cons _ b rest => encode b :: unpack rest
  end.

Lemma unpack_length xs : length (unpack xs) = count xs.
Proof. induction xs; cbn [unpack length holdfast_Seq_Count]; auto. Qed.

Lemma unpack_index xs i d : i < count xs ->
  nth_error (unpack xs) i = Some (encode (holdfast_Seq_At byte d xs i)).
Proof.
  revert i. induction xs as [|x xs IH]; intros [|i] valid;
    cbn [holdfast_Seq_Count] in valid; try lia; [reflexivity|].
  cbn [unpack nth_error holdfast_Seq_At]. apply IH. lia.
Qed.

Definition extent (s : span) := N.of_nat (value (len s)).
Definition represents st (s : span) :=
  slots_wf st /\ sl_live st = extent s /\ sl_model st = unpack (model s) /\
  slots_can_read st = true /\ slots_can_write st = true.

Lemma model_count s : count (model s) = value (len s).
Proof. unfold holdfast_Span_Model. now rewrite holdfast_Seq_Count_Tabulate, index_nat. Qed.

Theorem physical_byte st s p : represents st s -> value p < value (len s) ->
  slots_read st (N.of_nat (value p)) = Some (encode (read s p)).
Proof.
  intros (wf & live & same & readable & _) inside.
  apply slots_read_live_prefix; try assumption.
  - rewrite live. unfold extent. lia.
  - unfold seq_at. rewrite Nat2N.id, same, (unpack_index _ _ (read s p)) by now rewrite model_count.
    unfold holdfast_Span_Model. rewrite holdfast_Seq_At_Tabulate, index_nat.
    now rewrite (proj2 (Nat.ltb_lt _ _) inside), index_roundtrip.
Qed.

Definition sequence (s : span) h n := map encode (contents s h (value n)).

Theorem iteration_step st s h n i :
  represents st s -> valid s h n -> i < value n ->
  let p := slot (len s) h i in
  let x := encode (read s p) in
  let xs := sequence s h n in
  let k := N.of_nat i in
  slots_read st (N.of_nat (value p)) = Some x /\
  seq_at xs k = Some x /\
  seq_take xs (k + 1) = seq_take xs k ++ [x] /\
  seq_skip xs k = x :: seq_skip xs (k + 1) /\
  seq_take xs k ++ seq_skip xs k = xs.
Proof.
  intros owner wf inside p x xs k.
  assert (at_index : seq_at xs k = Some x).
  { unfold seq_at, xs, k, sequence. now rewrite Nat2N.id, nth_error_map, contents_index by assumption. }
  split.
  - apply physical_byte; [assumption|exact (proj2 (live_slot_location s h n i wf inside))].
  - destruct (seq_take_succ_at N xs k x at_index) as [prefix suffix].
    repeat split; try assumption. apply seq_take_skip_reconstruct.
Qed.

(* Stop after the requested number of elements. A vacancy, an invalid
   descriptor or a missing permission interrupts the traversal. *)
Fixpoint walk st c h fuel : option (list N) :=
  match fuel with
  | 0 => Some []
  | S k =>
      match slots_read st (N.of_nat (value h)) with
      | None => None
      | Some b => option_map (cons b) (walk st c (step c h) k)
      end
  end.

Lemma walk_contents st s h k : represents st s ->
  (0 < k -> value h < value (len s)) ->
  walk st (len s) h k = Some (map encode (contents s h k)).
Proof.
  intro owner. revert h. induction k as [|k IH]; intros h inside; [reflexivity|].
  specialize (inside (Nat.lt_0_succ _)).
  cbn [walk contents map]. rewrite (physical_byte st s h owner inside).
  rewrite (IH (step (len s) h)) by (intro; now apply step_inside). reflexivity.
Qed.

Theorem walk_prefix st s h n k :
  represents st s -> valid s h n -> k <= value n ->
  walk st (len s) h k = Some (seq_take (sequence s h n) (N.of_nat k)).
Proof.
  intros owner [live head] bound. rewrite (walk_contents st s h k owner) by lia.
  unfold sequence, seq_take. rewrite Nat2N.id.
  f_equal. clear head live. revert bound. generalize (value n) as m. revert h.
  induction k as [|k IH]; intros h [|m] bound; try lia; try reflexivity.
  cbn [contents firstn map]. f_equal. apply IH. lia.
Qed.

Definition owner_at (base capacity : N) (s : span) :=
  mkSlots base capacity (extent s) true true true (unpack (model s)) (unpack (model s)) None 0.

Lemma owns_backing base capacity s :
  (extent s <= capacity)%N -> represents (owner_at base capacity s) s.
Proof.
  intro fits. unfold represents, slots_wf, owner_at. cbn [sl_model sl_rep sl_live sl_cap].
  rewrite unpack_length, model_count. repeat split; try reflexivity; assumption.
Qed.

(* The copy has no live destination elements. Only transfer can make the
   copied representation observable. All old reads then fail. *)
Theorem relocate_backing src dst cap s :
  let before := owner_at src cap s in
  let empty := slots_alloc_vacant dst cap in
  let after := owner_at dst cap s in
  (extent s <= cap)%N -> slots_disjoint before empty ->
  exists mid,
    slots_disjoint_test before empty = true /\
    slots_copy_representation before empty (extent s) = Some mid /\
    slots_rep_equal before mid (extent s) /\
    (forall i, slots_read mid i = None) /\
    slots_transfer_type before mid (extent s) = TransferOk (slots_alloc_vacant src cap) after /\
    (forall i, slots_read (slots_alloc_vacant src cap) i = None) /\
    represents after s.
Proof.
  intros before empty after fits apart.
  destruct (owns_backing src cap s fits) as (wf & live & same & rd & wr).
  assert (fits' : (extent s <=? cap)%N = true) by now apply N.leb_le.
  assert (all : seq_take (unpack (model s)) (extent s) = unpack (model s)).
  { unfold seq_take, extent. rewrite Nat2N.id, <- model_count, <- unpack_length. apply firstn_all. }
  set (mid := mkSlots dst cap 0 true true true (unpack (model s)) [] (Some src) (extent s)).
  assert (copy : slots_copy_representation before empty (extent s) = Some mid).
  { unfold slots_copy_representation, before, empty, owner_at, slots_alloc_vacant.
    cbn [slots_can_read slots_can_write sl_tag sl_read sl_write sl_cap sl_rep sl_live N.add andb app].
    now rewrite N.leb_refl, fits', all. }
  exists mid. split; [now apply slots_disjoint_test_exact|]. split; [exact copy|].
  split.
  - exact (proj2 (proj2 (copy_representation_preserves_vacant_and_establishes_rep_eq
      before empty (extent s) mid wf (slots_alloc_vacant_wf dst cap) rd eq_refl
      (N.le_refl _) fits copy))).
  - split.
    { intro i. unfold slots_read, mid. cbn [sl_live].
      rewrite (proj2 (N.ltb_ge i 0) (N.le_0_l _)). reflexivity. }
    split.
    + unfold slots_transfer_type, before, mid, owner_at.
      cbn [slots_can_write sl_tag sl_write sl_cap sl_rep sl_live sl_base sl_model
          sl_rep_copied_from sl_rep_copied_count N.add andb app].
      now rewrite !N.eqb_refl, fits', all.
    + split.
      * intro i. unfold slots_read, slots_alloc_vacant. cbn [sl_live].
        rewrite (proj2 (N.ltb_ge i 0) (N.le_0_l _)). reflexivity.
      * now apply owns_backing.
Qed.

Definition project cap (st : holdfast_Slots byte cap) :=
  mkSlots (N.of_nat (value (holdfast_Slots_Base byte cap st))) (N.of_nat cap)
    (N.of_nat (value (holdfast_Slots_LiveCount byte cap st)))
    (holdfast_Slots_Tag byte cap st) (holdfast_Slots_PermRead byte cap st)
    (holdfast_Slots_PermWrite byte cap st) (unpack (holdfast_Slots_RepModel byte cap st))
    (unpack (holdfast_Slots_Model byte cap st)) None 0.

Lemma take_all xs : holdfast_Seq_Take byte xs (count xs) = xs.
Proof. induction xs; cbn [holdfast_Seq_Take holdfast_Seq_Count]; now f_equal. Qed.

(* Compare both ends of the generated two-step operation with the represented
   transition above, including the exact source and destination bases. *)
Theorem generated_transfer cap from_base to_base (s : span) :
  let src := holdfast_Slots_Mk byte cap from_base (len s) true true true (model s) (model s) in
  let dst := holdfast_Slots_AllocVacant byte cap to_base in
  let mid := holdfast_Slots_CopyRepresentation byte cap cap src dst (len s) in
  let old := holdfast_Slots_TransferSource byte cap src (len s) in
  let new := holdfast_Slots_TransferDest byte cap mid (len s) in
  value (len s) <= cap ->
  slots_disjoint (project cap src) (project cap dst) ->
  exists staged,
    slots_copy_representation (project cap src) (project cap dst) (extent s) = Some staged /\
    slots_transfer_type (project cap src) staged (extent s) =
      TransferOk (project cap old) (project cap new) /\
    (forall i, slots_read (project cap old) i = None) /\ represents (project cap new) s.
Proof.
  intros src dst mid old new fits apart.
  set (a := N.of_nat (value from_base)). set (b := N.of_nat (value to_base)).
  assert (vacant : project cap dst = slots_alloc_vacant b (N.of_nat cap)).
  { unfold project, dst, holdfast_Slots_AllocVacant. cbn [holdfast_Slots_LiveCount]. now rewrite value_zero. }
  assert (moved : project cap old = slots_alloc_vacant a (N.of_nat cap)).
  { unfold project, old, holdfast_Slots_TransferSource. cbn [holdfast_Slots_LiveCount]. now rewrite value_zero. }
  assert (filled : project cap new = owner_at b (N.of_nat cap) s).
  { unfold new, mid, src, holdfast_Slots_TransferDest, holdfast_Slots_CopyRepresentation.
    cbn [holdfast_Slots_RepModel holdfast_Slots_Model]. now rewrite index_nat, <- model_count, take_all. }
  rewrite vacant in apart. rewrite vacant, moved, filled.
  destruct (relocate_backing a b (N.of_nat cap) s ltac:(unfold extent; lia) apart)
    as (staged & _ & copied & _ & _ & transfer & vacant_reads & owner).
  exists staged. exact (conj copied (conj transfer (conj vacant_reads owner))).
Qed.

(* A zero head visits the vector or set prefix in index order. The map
   traverses two such prefixes at the same indices. *)
Theorem prefix_byte st s n i :
  represents st s -> value n <= value (len s) -> i < value n ->
  seq_at (sequence s zero n) (N.of_nat i) = slots_read st (N.of_nat i).
Proof.
  intros owner bound inside.
  assert (wf : valid s zero n) by (split; [assumption|right; apply value_zero]).
  destruct (iteration_step st s zero n i owner wf inside) as (stored & entry & _).
  rewrite slot_position, value_zero in stored by (rewrite ?value_zero; lia).
  destruct (Nat.ltb_spec0 i (value (len s) - 0)); [|lia]. exact (eq_trans entry (eq_sym stored)).
Qed.

Theorem paired_walk a b keys values n :
  represents a keys -> represents b values -> len keys = len values -> value n <= value (len keys) ->
  match walk a (len keys) zero (value n), walk b (len values) zero (value n) with
  | Some ks, Some vs =>
      length (combine ks vs) = value n /\
      combine ks vs = combine (sequence keys zero n) (sequence values zero n)
  | _, _ => False
  end.
Proof.
  intros left right same bound.
  pose proof (f_equal value same).
  rewrite (walk_contents a keys zero _ left), (walk_contents b values zero _ right)
    by (rewrite value_zero; lia).
  split; [rewrite length_combine, !length_map, !contents_length; lia|reflexivity].
Qed.

End CollectionSlots.
