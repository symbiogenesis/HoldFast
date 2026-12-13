(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Strings.String Bool.Bool Lists.List.
Require Import packet_authored_core packet_source_correspondence packet_elaborated_execution.
Import ListNotations PacketAuthoredCore.GuardSyntax FirstSlice.HoldFast_HoldFast_FirstSlice.

(* Interpret the [ordered clauses](packet_authored_core.v) on the result and
   post-state of the [resolved steps](packet_elaborated_execution.v). The
   generated witnesses must inhabit the independently written propositions,
   including the short-circuit guards that introduce pattern bindings. *)
Module PacketContract.
Module E := PacketElaboratedExecution.
Module C := PacketSourceCorrespondence.
Local Abbreviation size := holdfast_nat_to_usize.
Local Abbreviation len := (holdfast_Span_Length E.byte).
Local Abbreviation read := (holdfast_Span_Read E.byte).
Local Abbreviation readable := (holdfast_Span_CanRead E.byte).
Local Abbreviation writable := (holdfast_Span_CanWrite E.byte).
Local Abbreviation le := (holdfast_int_le 4).
Local Abbreviation lt := (holdfast_int_lt 4).
Local Abbreviation ge := (holdfast_int_ge 4).
Local Abbreviation add := (holdfast_int_add 4).

Definition framing (r : E.result) :=
  match r with
  | inl (inl _) => true
  | inl (inr (inl _)) | inl (inr (inr (inl _))) | inl (inr (inr (inr _))) | inr _ => false
  end.

Definition success (r : E.result) := match r with inl _ => false | inr _ => true end.

Definition holds (before pkt : E.span) (result : E.result) (dst : E.span) (g : guarantee) : Prop :=
  match g with
  | ResultRights =>
      match result with
      | inl _ => holdfast_int_eq 4 (len dst) (len before) && readable dst && writable dst
      | inr (n, view) => le n (size 4) && holdfast_int_eq 4 (len view) n &&
                         readable view && negb (writable view)
      end = true
  | ValidIffSuccess => holdfast_eq_bool (holdfast_d44_SpecPacketValid before pkt) (success result) = true
  | FramingUnchanged => framing result = true -> dst = before
  | ProtocolScrub =>
      match result with
      | inl err => if negb (framing (inl err)) then
                     if ge (len dst) (size 8) then true else false
                   else false
      | inr _ => false
      end = true ->
      holdfast_Seq_All E.byte (C.prefix_model dst 8) (fun b => holdfast_int_eq 0 b (C.byte_literal 0)) = true
  | HeaderCopied => success result = true -> C.prefix_model dst 4 = C.prefix_model pkt 4
  | ExactView =>
      let n := C.payload_length pkt in
      match result with
      | inl _ => false
      | inr _ => if ge (len dst) (size 8) then
                   if ge (len pkt) (size 4) then
                     if le n (size 4) then
                       if le (add (size 4) n) (len dst) then true else false
                     else false
                   else false
                 else false
      end = true ->
      result = inr (n, holdfast_Span_ReadOnly E.byte (holdfast_Span_Slice E.byte dst (size 4) n))
  | PayloadCopied => forall i,
      match result with
      | inl _ => true
      | inr (n, _) =>
          if le n (size 4) then
            if ge i (size 4) then
              if lt i (add (size 4) n) then
                if lt i (len dst) then
                  if lt i (len pkt) then holdfast_int_eq 0 (read dst i) (read pkt i) else true
                else true
              else true
            else true
          else true
      end = true
  | PaddingCleared => forall i,
      match result with
      | inl _ => true
      | inr (n, _) =>
          if le n (size 4) then
            if ge i (add (size 4) n) then
              if ge i (size 4) then
                if lt i (size 8) then
                  if lt i (len dst) then holdfast_int_eq 0 (read dst i) (C.byte_literal 0) else true
                else true
              else true
            else true
          else true
      end = true
  | SuffixUnchanged => forall i,
      ge i (size 8) && lt i (len dst) && lt i (len before) = true -> read dst i = read before i
  | OutcomeAgrees => holdfast_d45_PacketOutcome result = holdfast_d43_SpecPacketOutcome before pkt
  end.

Definition statement (g : guarantee) : Prop :=
  forall dst pkt, readable dst = true -> writable dst = true -> readable pkt = true ->
    holds dst pkt (E.source_result dst pkt) (E.source_destination dst pkt) g.

Theorem elaborated_guarantees : forall g, statement g.
Proof.
  intros []; [exact holdfast_d54_PrepareAndValidatePacket_ensures_0
             |exact holdfast_d54_PrepareAndValidatePacket_ensures_1
             |exact holdfast_d54_PrepareAndValidatePacket_ensures_2
             |exact holdfast_d54_PrepareAndValidatePacket_ensures_3
             |exact holdfast_d54_PrepareAndValidatePacket_ensures_4
             |exact holdfast_d54_PrepareAndValidatePacket_ensures_5
             |exact holdfast_d54_PrepareAndValidatePacket_ensures_6
             |exact holdfast_d54_PrepareAndValidatePacket_ensures_7
             |exact holdfast_d54_PrepareAndValidatePacket_ensures_8
             |exact holdfast_d54_PrepareAndValidatePacket_ensures_9].
Qed.

Definition satisfies (contract : option (list requirement * list string))
    (execute : E.span -> E.span -> option (E.result * E.span)) : Prop :=
  contract = Some (entry_requirements, validator_guarantees) /\
  forall dst pkt, readable dst = true -> writable dst = true -> readable pkt = true ->
    match execute dst pkt with
    | None => False
    | Some (result, after) => Forall (holds dst pkt result after) validator_clauses
    end.

Theorem execution_contract contract execute :
  contract = Some (entry_requirements, validator_guarantees) ->
  (forall dst pkt, execute dst pkt = Some (E.source_result dst pkt, E.source_destination dst pkt)) ->
  satisfies contract execute.
Proof.
  intros parsed run. split; [exact parsed |].
  intros dst pkt rd wr rp. rewrite run. apply Forall_forall.
  intros g _. exact (elaborated_guarantees g dst pkt rd wr rp).
Qed.
End PacketContract.
