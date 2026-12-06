(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool.
Require Import FirstSlice.
Import HoldFast_HoldFast_FirstSlice.

(* Independent consumer of the [validator](../../examples/first_slice.hf)
   at its [source proof endpoint](../../docs/language/first-release.md#qualification-and-receipt-binding). *)
Module PacketSourceCorrespondence.

Local Abbreviation byte := (holdfast_int 0).
Local Abbreviation usize := (holdfast_int 4).
Local Abbreviation span := (holdfast_Span byte).
Local Abbreviation size := holdfast_nat_to_usize.
Local Abbreviation length := (holdfast_Span_Length byte).
Local Abbreviation read := (holdfast_Span_Read byte).
Local Abbreviation can_read := (holdfast_Span_CanRead byte).
Local Abbreviation can_write := (holdfast_Span_CanWrite byte).
Local Abbreviation validate := holdfast_d54_PrepareAndValidatePacket.
Local Abbreviation destination_after := holdfast_d54_PrepareAndValidatePacket_post_dst.
Local Opaque holdfast_d54_PrepareAndValidatePacket holdfast_d54_PrepareAndValidatePacket_post_dst.

Inductive packet_exit :=
| FramingShort | BadMagicOrFlags | LengthOutOfBounds | ChecksumRejected
| Accepted (copied : usize).

Definition byte_literal (n : nat) : byte := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Definition read_byte (pkt : span) (offset : nat) := read pkt (size offset).
Definition prefix_model (s : span) (count : nat) :=
  holdfast_Span_Model byte (holdfast_Span_Slice byte s (size 0) (size count)).
Definition payload_length (pkt : span) := holdfast_int_from 0 4 (read_byte pkt 1).

Definition bad_framing (dst pkt : span) :=
  (holdfast_int_lt 4 (length dst) (size 8) || holdfast_int_lt 4 (length pkt) (size 4))
  || negb (holdfast_Span_Disjoint byte dst pkt).
Definition bad_header (pkt : span) :=
  holdfast_int_ne 0 (read_byte pkt 0) (byte_literal 86)
  || holdfast_int_ne 0 (read_byte pkt 3) (byte_literal 1).
Definition bad_length (dst pkt : span) :=
  let count := payload_length pkt in
  let last := holdfast_int_add 4 (size 4) count in
  (holdfast_int_gt 4 count (size 4) || holdfast_int_gt 4 last (length pkt))
  || holdfast_int_gt 4 last (length dst).

(* Accumulate the seed and the declared prefix of the four payload bytes. *)
Fixpoint prefix_checksum (pkt : span) (count : usize) (slots : nat) : byte :=
  match slots with
  | O => holdfast_int_xor 0 (byte_literal 90) (read_byte pkt 1)
  | S i =>
      let acc := prefix_checksum pkt count i in
      if holdfast_int_lt 4 (size i) count
      then holdfast_int_xor 0 acc (read_byte pkt (4 + i))
      else acc
  end.

Lemma checksum_helper_matches_prefix (pkt : span) :
  holdfast_d53_ComputePacketChecksum pkt (read_byte pkt 1) (payload_length pkt) =
  prefix_checksum pkt (payload_length pkt) 4.
Proof. reflexivity. Qed.

Definition bad_checksum (pkt : span) :=
  holdfast_int_ne 0 (prefix_checksum pkt (payload_length pkt) 4) (read_byte pkt 2).

Definition classify (dst pkt : span) : packet_exit :=
  if bad_framing dst pkt then FramingShort else
  if bad_header pkt then BadMagicOrFlags else
  if bad_length dst pkt then LengthOutOfBounds else
  if bad_checksum pkt then ChecksumRejected else Accepted (payload_length pkt).

Definition decode_error (error : holdfast_d0_ValidationError) : packet_exit :=
  match error with
  | inl _ => FramingShort
  | inr (inl _) => BadMagicOrFlags
  | inr (inr (inl _)) => LengthOutOfBounds
  | inr (inr (inr _)) => ChecksumRejected
  end.

Definition observe (result : holdfast_Result holdfast_d5_ValidatedPacket holdfast_d0_ValidationError) :=
  match result with
  | inl error => decode_error error
  | inr (copied, _) => Accepted copied
  end.
Definition observe_count (result : holdfast_Result usize holdfast_d0_ValidationError) :=
  match result with inl error => decode_error error | inr copied => Accepted copied end.

Definition protocol_rejection (exit : packet_exit) : bool :=
  match exit with
  | BadMagicOrFlags | LengthOutOfBounds | ChecksumRejected => true
  | FramingShort | Accepted _ => false
  end.

Section Contract.
  Context (dst pkt : span)
          (dst_read : can_read dst = true) (dst_write : can_write dst = true)
          (pkt_read : can_read pkt = true).

  Theorem validator_exit_matches_classifier : observe (validate dst pkt) = classify dst pkt.
  Proof.
    transitivity (observe_count (holdfast_d45_PacketOutcome (validate dst pkt))).
    { destruct (validate dst pkt) as [error | [count view]]; reflexivity. }
    rewrite (holdfast_d54_PrepareAndValidatePacket_ensures_9 dst pkt dst_read dst_write pkt_read).
    change (observe_count (
      if bad_framing dst pkt then inl (holdfast_d1_ValidationError_FramingShort tt) else
      if bad_header pkt then inl (holdfast_d2_ValidationError_BadMagicOrFlags tt) else
      if bad_length dst pkt then inl (holdfast_d3_ValidationError_LengthOutOfBounds tt) else
      if bad_checksum pkt then inl (holdfast_d4_ValidationError_ChecksumRejected tt)
      else inr (payload_length pkt)) = classify dst pkt).
    unfold classify.
    destruct (bad_framing dst pkt); [reflexivity |].
    destruct (bad_header pkt); [reflexivity |].
    destruct (bad_length dst pkt); [reflexivity |].
    destruct (bad_checksum pkt); reflexivity.
  Qed.

  Theorem framing_refusal_preserves_destination :
    bad_framing dst pkt = true -> destination_after dst pkt = dst.
  Proof.
    intro framing.
    apply (holdfast_d54_PrepareAndValidatePacket_ensures_2 dst pkt dst_read dst_write pkt_read).
    pose proof validator_exit_matches_classifier as verdict.
    unfold classify in verdict. rewrite framing in verdict.
    destruct (validate dst pkt) as [[[] | [[] | [[] | []]]] | [count view]];
      cbn in verdict; try discriminate; reflexivity.
  Qed.

  Theorem protocol_rejection_zeroes_work_area :
    protocol_rejection (classify dst pkt) = true ->
    holdfast_Seq_All byte (prefix_model (destination_after dst pkt) 8)
      (fun value => holdfast_int_eq 0 value (byte_literal 0)) = true.
  Proof.
    intro rejected.
    assert (extent : holdfast_int_ge 4 (length dst) (size 8) = true).
    { unfold classify in rejected.
      destruct (bad_framing dst pkt) eqn:framing; [discriminate rejected |].
      unfold bad_framing in framing.
      apply orb_false_iff in framing as [short _].
      apply orb_false_iff in short as [short_dst _].
      exact (holdfast_int_le_of_lt_false 4 _ _ short_dst). }
    pose proof validator_exit_matches_classifier as verdict.
    rewrite <- verdict in rejected.
    pose proof (holdfast_d54_PrepareAndValidatePacket_ensures_0 dst pkt dst_read dst_write pkt_read) as metadata.
    apply (holdfast_d54_PrepareAndValidatePacket_ensures_3 dst pkt dst_read dst_write pkt_read).
    destruct (validate dst pkt) as [[[] | [[] | [[] | []]]] | [count view]];
      cbn [observe decode_error protocol_rejection] in rejected; try discriminate rejected;
      change ((holdfast_int_eq 4 (length (destination_after dst pkt)) (length dst)
               && can_read (destination_after dst pkt)) && can_write (destination_after dst pkt) = true) in metadata;
      apply andb_true_iff in metadata as [readable _];
      apply andb_true_iff in readable as [same_length _];
      apply holdfast_int_eq_true in same_length;
      change ((if holdfast_int_ge 4 (length (destination_after dst pkt)) (size 8)
               then true else false) = true);
      now rewrite same_length, extent.
  Qed.

  Theorem destination_suffix_is_preserved (index : usize) :
    holdfast_int_ge 4 index (size 8) = true ->
    holdfast_int_lt 4 index (length dst) = true ->
    holdfast_int_lt 4 index (length (destination_after dst pkt)) = true ->
    read (destination_after dst pkt) index = read dst index.
  Proof.
    intros past_work_area in_original in_destination.
    apply (holdfast_d54_PrepareAndValidatePacket_ensures_8 dst pkt dst_read dst_write pkt_read index).
    change ((holdfast_int_ge 4 index (size 8)
             && holdfast_int_lt 4 index (length (destination_after dst pkt)))
             && holdfast_int_lt 4 index (length dst) = true).
    now rewrite past_work_area, in_original, in_destination.
  Qed.

  Theorem accepted_view_has_read_only_extent (count : usize) :
    classify dst pkt = Accepted count ->
    exists view, validate dst pkt = inr (count, view) /\
      holdfast_int_le 4 count (size 4) = true /\
      holdfast_int_eq 4 (length view) count = true /\ can_read view = true /\ can_write view = false.
  Proof.
    intro accepted.
    pose proof validator_exit_matches_classifier as verdict.
    rewrite accepted in verdict.
    destruct (validate dst pkt) as [[[] | [[] | [[] | []]]] | [copied view]] eqn:success;
      cbn in verdict; try discriminate.
    injection verdict as same_count. subst copied. exists view. split; [reflexivity |].
    pose proof (holdfast_d54_PrepareAndValidatePacket_ensures_0 dst pkt dst_read dst_write pkt_read) as bound.
    rewrite success in bound.
    change (((holdfast_int_le 4 count (size 4) && holdfast_int_eq 4 (length view) count)
             && can_read view) && negb (can_write view) = true) in bound.
    apply andb_true_iff in bound as [access readonly].
    apply andb_true_iff in access as [extent readable].
    apply andb_true_iff in extent as [limited exact].
    apply negb_true_iff in readonly.
    repeat split; assumption.
  Qed.

  Theorem accepted_destination_bytes (count : usize) :
    classify dst pkt = Accepted count ->
    let after := destination_after dst pkt in
    let payload_end := holdfast_int_add 4 (size 4) count in
    prefix_model after 4 = prefix_model pkt 4 /\
    (forall index,
      holdfast_int_ge 4 index (size 4) = true ->
      holdfast_int_lt 4 index payload_end = true ->
      holdfast_int_lt 4 index (length after) = true ->
      holdfast_int_lt 4 index (length pkt) = true ->
      read after index = read pkt index) /\
    (forall index,
      holdfast_int_ge 4 index payload_end = true ->
      holdfast_int_ge 4 index (size 4) = true ->
      holdfast_int_lt 4 index (size 8) = true ->
      holdfast_int_lt 4 index (length after) = true ->
      read after index = byte_literal 0).
  Proof.
    intro accepted.
    destruct (accepted_view_has_read_only_extent count accepted) as [view [result [limit _]]].
    cbv beta zeta.
    split.
    { apply (holdfast_d54_PrepareAndValidatePacket_ensures_4 dst pkt dst_read dst_write pkt_read).
      now rewrite result. }
    split.
    { intros index after_header before_end in_destination in_packet.
      pose proof (holdfast_d54_PrepareAndValidatePacket_ensures_6 dst pkt dst_read dst_write pkt_read index) as payload.
      rewrite result in payload.
      change ((if holdfast_int_le 4 count (size 4) then
                 if holdfast_int_ge 4 index (size 4) then
                   if holdfast_int_lt 4 index (holdfast_int_add 4 (size 4) count) then
                     if holdfast_int_lt 4 index (length (destination_after dst pkt)) then
                       if holdfast_int_lt 4 index (length pkt) then
                         holdfast_int_eq 0 (read (destination_after dst pkt) index) (read pkt index)
                       else true
                     else true
                   else true
                 else true
               else true) = true) in payload.
      rewrite limit, after_header, before_end, in_destination, in_packet in payload.
      now apply holdfast_int_eq_true in payload. }
    { intros index after_payload after_header before_suffix in_destination.
      pose proof (holdfast_d54_PrepareAndValidatePacket_ensures_7 dst pkt dst_read dst_write pkt_read index) as padding.
      rewrite result in padding.
      change ((if holdfast_int_le 4 count (size 4) then
                 if holdfast_int_ge 4 index (holdfast_int_add 4 (size 4) count) then
                   if holdfast_int_ge 4 index (size 4) then
                     if holdfast_int_lt 4 index (size 8) then
                       if holdfast_int_lt 4 index (length (destination_after dst pkt)) then
                         holdfast_int_eq 0 (read (destination_after dst pkt) index) (byte_literal 0)
                       else true
                     else true
                   else true
                 else true
               else true) = true) in padding.
      rewrite limit, after_payload, after_header, before_suffix, in_destination in padding.
      now apply holdfast_int_eq_true in padding. }
  Qed.
End Contract.

(* Inspect the elaborated post-state to establish the destination's extent and
   authority on every exit. The byte law above can then use the caller's bounds. *)
Local Transparent holdfast_d54_PrepareAndValidatePacket_post_dst.

Definition descriptor_metadata (s : span) :=
  (holdfast_Span_Base byte s, length s, holdfast_Span_Tag byte s,
   holdfast_Span_PermRead byte s, holdfast_Span_PermWrite byte s).

Theorem destination_metadata_preserved (dst pkt : span) :
  descriptor_metadata (destination_after dst pkt) = descriptor_metadata dst.
Proof.
  unfold destination_after.
  repeat match goal with |- context [if ?guard then _ else _] => destruct guard end;
    reflexivity.
Qed.

Theorem original_destination_suffix_is_preserved (dst pkt : span) (index : usize) :
  can_read dst = true -> can_write dst = true -> can_read pkt = true ->
  holdfast_int_ge 4 index (size 8) = true ->
  holdfast_int_lt 4 index (length dst) = true ->
  read (destination_after dst pkt) index = read dst index.
Proof.
  intros dst_read dst_write pkt_read past_work_area in_original.
  apply (destination_suffix_is_preserved dst pkt dst_read dst_write pkt_read index);
    try assumption.
  pose proof (destination_metadata_preserved dst pkt) as metadata.
  unfold descriptor_metadata in metadata. injection metadata as _ same_length _ _ _.
  now rewrite same_length.
Qed.

End PacketSourceCorrespondence.
