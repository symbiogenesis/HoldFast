(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool.
From HoldFastFirstSlice Require Import FirstSlice.
Import HoldFast_HoldFast_FirstSlice.

(* Independent consumer of the [validator](../../examples/first_slice.hf)
   at its [source proof endpoint](../../docs/language/first-release.md#qualification-and-receipt-binding). *)
Module PacketSourceCorrespondence.

Local Abbreviation byte := (holdfast_int 0).
Local Abbreviation usize := (holdfast_int 4).
Local Abbreviation span := (holdfast_Span byte).
Local Abbreviation size := holdfast_nat_to_usize.
Local Abbreviation length := (holdfast_Span_Length byte).
Local Abbreviation can_read := (holdfast_Span_CanRead byte).
Local Abbreviation can_write := (holdfast_Span_CanWrite byte).
Local Abbreviation validate := holdfast_d54_PrepareAndValidatePacket.
Local Abbreviation destination_after := holdfast_d54_PrepareAndValidatePacket_post_dst.
Local Opaque holdfast_d54_PrepareAndValidatePacket holdfast_d54_PrepareAndValidatePacket_post_dst.

Inductive packet_exit :=
| FramingShort | BadMagicOrFlags | LengthOutOfBounds | ChecksumRejected
| Accepted (copied : usize).

Definition byte_literal (n : nat) : byte := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Definition read_byte (pkt : span) (offset : nat) := holdfast_Span_Read byte pkt (size offset).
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
End Contract.
End PacketSourceCorrespondence.
