(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Strings.Ascii Strings.String Arith.PeanoNat Bool.Bool Lists.List NArith.NArith.
Require Import packet_authored_core.
Import ListNotations PacketAuthoredCore.

(* The four [packet definitions](../../examples/first_slice.hf) form a closed,
   bounded language. Each production fixes its binders, types, calls and modes.
   Numeric holes supply the operands of the interpreted specification. *)
Module PacketOutcomeSyntax.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Fixpoint operands (pattern actual : list string) : option (list nat) :=
  match pattern, actual with
  | [], [] => Some []
  | "#" :: rest, literal :: tail =>
    if String.length literal <=? 4 then
      match GuardSyntax.atom literal, operands rest tail with
      | Some (GuardSyntax.Literal n), Some ns => Some (n :: ns)
      | _, _ => None
      end
    else None
  | token :: rest, word :: tail =>
    if String.eqb token word then operands rest tail else None
  | _, _ => None
  end.

Definition read_definition (production : list string) (row : GuardSyntax.source_fragment) :=
  let '(start, stop, bytes) := row in
  let expected := flat_map (fun s => GuardSyntax.tokens (list_ascii_of_string s) []) production in
  match GuardSyntax.statement_tokens start stop bytes with
  | Some actual => if forallb (fun b => b <? 128) bytes then operands expected actual else None
  | None => None
  end.

Definition checksum_definition := read_definition [
  "public definition u8 SpecPacketChecksum(in Span<byte> pkt, u8 rawLen, usize payloadLen)";
  "requires pkt.CanRead requires payloadLen <= 4 requires 4 + payloadLen <= pkt.Length =>";
  "let c0 = # ^ rawLen in";
  "let c1 = if (# < payloadLen) c0 ^ pkt[#] else c0 in";
  "let c2 = if (# < payloadLen) c1 ^ pkt[#] else c1 in";
  "let c3 = if (# < payloadLen) c2 ^ pkt[#] else c2 in";
  "if (# < payloadLen) c3 ^ pkt[#] else c3;"
].

Definition outcome_definition := read_definition [
  "public definition Result<usize, ValidationError> SpecPacketOutcome(in Span<byte> dst, in Span<byte> pkt)";
  "requires dst.CanRead && dst.CanWrite && pkt.CanRead =>";
  "if (dst.Length < # || pkt.Length < # || !dst.Disjoint(pkt)) Err(FramingShort)";
  "else if (pkt[#] != # || pkt[#] != #) Err(BadMagicOrFlags)";
  "else if (usize.From(pkt[1]) > # || # + usize.From(pkt[1]) > pkt.Length";
  "|| # + usize.From(pkt[1]) > dst.Length) Err(LengthOutOfBounds)";
  "else if (SpecPacketChecksum(in pkt, pkt[1], usize.From(pkt[1])) != pkt[#]) Err(ChecksumRejected)";
  "else Ok(usize.From(pkt[1]));"
].

Definition valid_definition := read_definition [
  "public definition bool SpecPacketValid(in Span<byte> dst, in Span<byte> pkt)";
  "requires dst.CanRead && dst.CanWrite && pkt.CanRead => SpecPacketOutcome(in dst, in pkt) is Ok(_);"
].

Definition projection_definition := read_definition [
  "public definition Result<usize, ValidationError> PacketOutcome<region 'dst>(";
  "Result<ValidatedPacket<'dst>, ValidationError> actual) => match (actual) {";
  "Ok(ValidatedPacket(copied, _)) => Ok(copied), Err(reason) => Err(reason) };"
].

Record specification := spec {
  framing : AuthoredFraming;
  header : AuthoredHeader;
  bounds : AuthoredLength;
  seed : nat;
  updates : list (nat * nat);
  expected_index : nat
}.

Definition before (left right : GuardSyntax.source_fragment) :=
  (snd (fst left) <=? fst (fst right))%N.

Definition parse (rows : list GuardSyntax.source_fragment) : option specification :=
  match rows with
  | [checksum; outcome; valid; projection] =>
    if before checksum outcome && before outcome valid && before valid projection then
      match checksum_definition checksum, outcome_definition outcome,
        valid_definition valid, projection_definition projection with
      | Some [s; i0; o0; i1; o1; i2; o2; i3; o3],
        Some [dst; pkt; magic; m; flags; f; limit; src; dest; expected], Some [], Some [] =>
        Some (spec (mkAuthoredFraming dst pkt) (mkAuthoredHeader magic m flags f)
          (mkAuthoredLength 1 limit src dest) s [(i0, o0); (i1, o1); (i2, o2); (i3, o3)] expected)
      | _, _, _, _ => None
      end
    else None
  | _ => None
  end.

Definition canonical :=
  spec canonical_framing canonical_header canonical_length 90 [(0, 4); (1, 5); (2, 6); (3, 7)] 2.

Definition spec_eq_dec (s t : specification) : {s = t} + {s <> t}.
Proof. repeat decide equality. Defined.

Definition check (rows : list GuardSyntax.source_fragment) : bool :=
  match parse rows with
  | Some parsed => if spec_eq_dec parsed canonical then true else false
  | None => false
  end.

Definition checksum (s : specification) (inp : PacketInput) :=
  fold_left (fun acc update =>
    if fst update <? pi_raw_len inp then Nat.lxor acc (packet_byte inp (snd update)) else acc)
    (updates s) (Nat.lxor (seed s) (pi_raw_len inp)).

Definition evaluate (s : specification) (inp : PacketInput) :=
  if negb (evaluate_framing (framing s) inp) then ExitFramingShort
  else if negb (evaluate_header (header s) inp) then ExitBadMagicOrFlags
  else if negb (evaluate_length (bounds s) inp) then ExitLengthOutOfBounds
  else if negb (checksum s inp =? packet_byte inp (expected_index s)) then ExitChecksumRejected
  else ExitAccepted (pi_raw_len inp).

Definition spec_packet_outcome rows inp := option_map (fun s => evaluate s inp) (parse rows).

Definition is_success (exit : AuthoredExit) :=
  match exit with ExitAccepted _ => true | _ => false end.

Definition spec_packet_valid rows inp := option_map is_success (spec_packet_outcome rows inp).

(* The projection drops the payload view only for a well-shaped success.
   An absent result or a mismatch between the exit and view has no projection. *)
Definition packet_outcome rows (st : ExecState) : option AuthoredExit :=
  match parse rows, es_exited st, es_returned_view st with
  | Some _, Some (ExitAccepted copied), Some _ => Some (ExitAccepted copied)
  | Some _, Some (ExitAccepted _), None => None
  | Some _, Some reason, None => Some reason
  | _, _, _ => None
  end.

Lemma checked_parse rows : check rows = true -> parse rows = Some canonical.
Proof.
  unfold check. destruct (parse rows) as [s|]; [|discriminate].
  destruct (spec_eq_dec s canonical) as [->|]; [reflexivity | discriminate].
Qed.

Theorem checked_outcome_classifier : forall rows inp,
  check rows = true -> spec_packet_outcome rows inp = Some (classifier_exit inp).
Proof.
  intros rows inp accepted. unfold spec_packet_outcome. rewrite (checked_parse rows accepted).
  cbn [option_map]. unfold evaluate. cbn [canonical framing header bounds].
  rewrite authored_framing_matches_reference, authored_header_matches_reference,
    authored_length_matches_reference. reflexivity.
Qed.

Theorem checked_outcome_equality : forall rows m inp,
  check rows = true ->
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  packet_outcome rows (eval_authored_core m inp) = spec_packet_outcome rows inp /\
  spec_packet_outcome rows inp = Some (classifier_exit inp) /\
  spec_packet_valid rows inp = Some (is_success (classifier_exit inp)).
Proof.
  intros rows m inp checked erased.
  unfold spec_packet_valid. rewrite (checked_outcome_classifier rows inp checked).
  split; [|split; reflexivity].
  unfold packet_outcome. rewrite (checked_parse rows checked).
  rewrite <- authored_core_proof_erasure_preserves_semantics, erased, eval_canonical_cases.
  unfold classifier_exit.
  destruct (framing_ok inp); [|reflexivity].
  destruct (header_ok inp); [|reflexivity].
  destruct (length_ok inp); [|reflexivity].
  destruct (checksum_ok inp); reflexivity.
Qed.

Theorem changed_outcome_refused : forall rows,
  parse rows <> Some canonical -> check rows = false.
Proof.
  intros rows changed. destruct (check rows) eqn:verdict; [|reflexivity].
  now apply checked_parse in verdict.
Qed.

Definition reduced_limit :=
  spec canonical_framing canonical_header (mkAuthoredLength 1 3 4 4)
    (seed canonical) (updates canonical) (expected_index canonical).

Theorem reduced_limit_breaks_equality : forall rows m,
  parse rows = Some reduced_limit ->
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  let inp := disjoint_packet_case 8 8 [86; 4; 94; 1; 0; 0; 0; 0] in
  check rows = false /\
  packet_outcome rows (eval_authored_core m inp) = Some (ExitAccepted 4) /\
  spec_packet_outcome rows inp = Some ExitLengthOutOfBounds.
Proof.
  intros rows m parsed erased inp.
  split; [apply changed_outcome_refused; rewrite parsed; discriminate|].
  unfold packet_outcome, spec_packet_outcome.
  rewrite parsed, <- authored_core_proof_erasure_preserves_semantics, erased.
  split; reflexivity.
Qed.

End PacketOutcomeSyntax.
