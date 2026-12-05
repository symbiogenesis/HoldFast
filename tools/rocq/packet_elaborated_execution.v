(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool.
Require Import packet_authored_core packet_source_correspondence.
Import PacketAuthoredCore FirstSlice.HoldFast_HoldFast_FirstSlice.

(* Interpret the [authored packet steps](packet_authored_core.v) in the
   [elaborated validator's](../../examples/first_slice.hf) fixed-width Span model. *)
Module PacketElaboratedExecution.

Definition byte := holdfast_int 0.
Definition span := holdfast_Span byte.
Definition result := holdfast_Result holdfast_d5_ValidatedPacket holdfast_d0_ValidationError.
Local Abbreviation size := holdfast_nat_to_usize.
Local Abbreviation len := (holdfast_Span_Length byte).
Local Abbreviation read := PacketSourceCorrespondence.read_byte.
Local Abbreviation literal := PacketSourceCorrespondence.byte_literal.

Definition short_frame (p : AuthoredFraming) (dst pkt : span) :=
  ((holdfast_int_lt 4 (len dst) (size (framing_destination_minimum p))) ||
   (holdfast_int_lt 4 (len pkt) (size (framing_packet_minimum p)))) ||
  negb (holdfast_Span_Disjoint byte dst pkt).

Definition bad_header (p : AuthoredHeader) (pkt : span) :=
  holdfast_int_ne 0 (read pkt (header_magic_offset p)) (literal (header_magic_byte p)) ||
  holdfast_int_ne 0 (read pkt (header_flags_offset p)) (literal (header_flags_byte p)).

Definition bad_length (p : AuthoredLength) (dst pkt : span) (count : holdfast_int 4) :=
  (holdfast_int_gt 4 count (size (length_payload_limit p)) ||
   holdfast_int_gt 4 (holdfast_int_add 4 (size (length_packet_offset p)) count) (len pkt)) ||
  holdfast_int_gt 4 (holdfast_int_add 4 (size (length_destination_offset p)) count) (len dst).

Fixpoint checksum_prefix (p : AuthoredChecksum) (pkt : span) (raw : byte) (slots : nat) : byte :=
  match slots with
  | O => holdfast_int_xor 0 (literal (checksum_seed p)) raw
  | S previous =>
      let acc := checksum_prefix p pkt raw previous in
      let i := checksum_start p + previous in
      if holdfast_int_lt 4 (size i) (holdfast_int_from 0 4 raw)
      then holdfast_int_xor 0 acc (read pkt (checksum_payload_offset p + i))
      else acc
  end.

Definition bad_checksum (p : AuthoredChecksum) (pkt : span) (raw : byte) (expected_offset : nat) :=
  holdfast_int_ne 0 (checksum_prefix p pkt raw (checksum_limit p - checksum_start p))
    (read pkt expected_offset).

Definition scrub (p : AuthoredScrub) (dst : span) :=
  holdfast_Span_Fill byte dst (size (scrub_offset p)) (size (scrub_length p)) (literal (scrub_value p)).

Definition copy_bytes (p : AuthoredCopy) (dst pkt : span) (count : holdfast_int 4) :=
  let header := fold_left
    (fun d write => holdfast_Span_Write byte d (size (fst write)) (read pkt (snd write)))
    (copy_header_writes p) dst in
  let dest_slice := holdfast_Span_Slice byte header (size (copy_destination_offset p)) count in
  let src_slice := holdfast_Span_Slice byte pkt (size (copy_packet_offset p)) count in
  holdfast_Span_Restore byte header (holdfast_Span_CopyPrefix byte dest_slice src_slice count).

Definition return_view (p : AuthoredView) (dst pkt : span) (count : holdfast_int 4) : result :=
  let owner := if view_from_dst p then dst else pkt in
  let view := holdfast_Span_Slice byte owner (size (view_offset p)) count in
  inr (count, if view_read_only p then holdfast_Span_ReadOnly byte view else view).

Fixpoint run (steps : list AuthoredStep) (dst pkt : span) (raw : byte) (expected_offset : nat)
    : option (result * span) :=
  match steps with
  | nil => None
  | step :: rest =>
    match step with
    | StepCheckFraming p =>
        if short_frame p dst pkt then Some (inl (holdfast_d1_ValidationError_FramingShort tt), dst)
        else run rest dst pkt raw expected_offset
    | StepScrubWorkArea p => run rest (scrub p dst) pkt raw expected_offset
    | StepCheckHeader p =>
        if bad_header p pkt then Some (inl (holdfast_d2_ValidationError_BadMagicOrFlags tt), dst)
        else run rest dst pkt raw expected_offset
    | StepCheckLength p =>
        let length_byte := read pkt (length_byte_offset p) in
        if bad_length p dst pkt (holdfast_int_from 0 4 length_byte)
        then Some (inl (holdfast_d3_ValidationError_LengthOutOfBounds tt), dst)
        else run rest dst pkt length_byte expected_offset
    | StepCheckChecksum p =>
        if bad_checksum p pkt raw expected_offset
        then Some (inl (holdfast_d4_ValidationError_ChecksumRejected tt), dst)
        else run rest dst pkt raw expected_offset
    | StepCopyPayload p => run rest (copy_bytes p dst pkt (holdfast_int_from 0 4 raw)) pkt raw expected_offset
    | StepReturnReadOnlyView p => Some (return_view p dst pkt (holdfast_int_from 0 4 raw), dst)
    | InlineAssert _ | InlineProofBlock _ => run rest dst pkt raw expected_offset
    end
  end.

Lemma erase_steps_run steps : forall dst pkt raw expected_offset,
  run (erase_proof_steps steps) dst pkt raw expected_offset = run steps dst pkt raw expected_offset.
Proof.
  induction steps as [|s rest IH]; intros; [reflexivity |].
  destruct s; cbn [erase_proof_steps is_proof_step run];
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    try reflexivity; apply IH.
Qed.

Definition source_result := holdfast_d54_PrepareAndValidatePacket.
Definition source_destination := holdfast_d54_PrepareAndValidatePacket_post_dst.

Theorem canonical_execution dst pkt :
  run canonical_runtime_steps dst pkt (literal 0) 2 =
    Some (source_result dst pkt, source_destination dst pkt).
Proof.
  let framing := constr:(short_frame canonical_framing dst pkt) in
  let header := constr:(bad_header canonical_header pkt) in
  let cleared := constr:(scrub canonical_scrub dst) in
  let raw := constr:(read pkt 1) in
  let count := constr:(holdfast_int_from 0 4 raw) in
  let length := constr:(bad_length canonical_length cleared pkt count) in
  let checksum := constr:(bad_checksum canonical_checksum pkt raw 2) in
  let copied := constr:(copy_bytes canonical_copy cleared pkt count) in
  let accepted := constr:(return_view canonical_view copied pkt count) in
  change (run canonical_runtime_steps dst pkt (literal 0) 2 = Some (
    (if framing then inl (holdfast_d1_ValidationError_FramingShort tt)
     else if header then inl (holdfast_d2_ValidationError_BadMagicOrFlags tt)
     else if length then inl (holdfast_d3_ValidationError_LengthOutOfBounds tt)
     else if checksum then inl (holdfast_d4_ValidationError_ChecksumRejected tt) else accepted),
    (if framing then dst else if header then cleared else if length then cleared
     else if checksum then cleared else copied)));
  cbn [canonical_runtime_steps run];
  change (length_byte_offset canonical_length) with 1;
  destruct framing; [reflexivity |]; destruct header; [reflexivity |];
  destruct length; [reflexivity |]; destruct checksum; reflexivity.
Qed.

End PacketElaboratedExecution.
