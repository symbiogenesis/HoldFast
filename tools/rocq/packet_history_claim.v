(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith.
Require Import packet_authored_core packet_guarded_resources sync_core.
Import PacketAuthoredCore FirstSlice.HoldFast_HoldFast_FirstSlice SyncCore.

(* Compile the expected conclusion before the history proof, the result
   publisher and the generated bindings. Keep the ABI and loan obligations
   explicit here so changing a shared predicate cannot silently drop them. *)
Module PacketHistoryClaim.
Module H := PacketGuardedResources.
Module G := H.G.
Module B := H.B.
Module R := H.R.

Definition payload dst n :=
  Layout.span (Layout.cursor dst + 4) (Layout.logical_base dst + 4) (N.of_nat n).

Definition value dst exit field : N :=
  let ok := match exit with ExitAccepted _ => 1%N | _ => 0%N end in
  let view := match exit with ExitAccepted n => payload dst n | _ => dst end in
  match field with
  | Layout.ResultOkFlag => ok
  | Layout.ResultErrorCode =>
      match exit with
      | ExitFramingShort => 1
      | ExitBadMagicOrFlags => 2
      | ExitLengthOutOfBounds => 3
      | ExitChecksumRejected => 4
      | ExitAccepted _ => 0
      end
  | Layout.ResultCopiedBytes => match exit with ExitAccepted n => N.of_nat n | _ => 0 end
  | Layout.ResultViewField f =>
      match f with
      | Layout.CursorField => Layout.cursor view
      | Layout.LogicalBaseField => Layout.logical_base view
      | Layout.LengthField => Layout.length view
      | Layout.TagField | Layout.ReadPermissionField => ok
      | Layout.WritePermissionField => 0
      end
  end.

Definition fields args dst exit after :=
  let base := G.arg_addr (G.ea_result args) in
  (forall f, B.little_endian after (base + Layout.result_field_offset f)
     (N.to_nat (Layout.result_field_width f)) = Some (value dst exit f)) /\
  (forall q, (base <= q < base + 52)%N -> B.written after q).

Definition authority args dst pkt (result : H.E.result) :=
  match result with
  | inl _ => True
  | inr (n, view) =>
      let layout := payload dst (R.decode n) in
      let call := B.decoded_call args in
      let arena := H.origin args in
      holdfast_Span_CanRead H.E.byte view = true /\
      ~ (holdfast_Span_CanWrite H.E.byte view = true) /\
      Layout.represents (Layout.arena_length call) layout /\
      Layout.backing_access_in_bounds call layout /\
      (forall q, Layout.backing_byte arena layout q ->
        Layout.backing_byte arena dst q /\ (arena + Layout.cursor dst + 4 <= q)%N) /\
      (forall q, Layout.backing_byte arena layout q -> ~ Layout.backing_byte arena pkt q)
  end.

Definition loans (mem : R.Bank) (after : R.memory mem) arena inp (result : H.E.result) :=
  let dst := pi_destination inp in
  let base := R.start arena dst in
  match result with
  | inl _ => R.reuse after arena inp R.Caller.restored
  | inr (n, view) =>
      let count := R.decode (holdfast_Span_Length H.E.byte view) in
      R.backed after arena G.ARENA_SIZE (payload dst (R.decode n)) view /\
      holdfast_Span_CanWrite H.E.byte view = false /\
      (forall sig i,
        R.read_view after base sig R.Caller.returned (VReturnedView 2 1) count i =
          (if i <? count then Some (R.decode (H.C.read_byte view i)) else None) /\
        R.read_view after base sig R.Caller.restored (VReturnedView 2 1) count i = None) /\
      (forall sig i v, R.owner_write after base (pi_dst_len inp) sig R.Caller.returned i v = None) /\
      (forall sig slot,
        eval_cmd sig slot R.Caller.returned (CCloseLoan 2) =
          Some (VUnit, ExitNormal, slot, R.Caller.restored, eff_empty) /\
        eval_cmd sig slot R.Caller.restored (CCloseLoan 2) = None) /\
      R.reuse after arena inp R.Caller.restored
  end.

(* Interpret the same caller observations on a private run and on the
   actual final memory of an interleaving with unrelated writes. *)
Definition postcondition (execute : H.E.span -> H.E.span -> option (H.E.result * H.E.span))
    args stores dst pkt after :=
  let inp := H.snapshot args stores dst pkt in
  let mem := H.bank args dst in
  let d := H.span args stores dst true in
  let p := H.span args stores pkt (H.packet_writable args stores) in
  H.describe args after = Some (dst, pkt) /\
  match execute d p with
  | None => False
  | Some (result, post) =>
      let exit := R.observe (H.C.observe result) in
      exit = classifier_exit inp /\
      fields args dst exit after /\
      B.decode_descriptor after (G.arg_addr (G.ea_result args) + 16) false =
        match exit with ExitAccepted n => Some (payload dst n) | _ => None end /\
      @R.backed mem after (H.origin args) G.ARENA_SIZE dst post /\
      @R.backed mem after (H.origin args) G.ARENA_SIZE pkt p /\
      loans mem after (H.origin args) inp result /\
      authority args dst pkt result
  end.

(* The producer supplies the ordered and atomic write models. Require
   agreement with both and check the result against the erased function. *)
Definition expected execute args stores writes (ordered atomic : Layout.Span -> Layout.Span -> B.Stores) :=
  exists dst pkt,
  H.prepare args stores = Some (dst, pkt) /\
  Layout.protected_entry_inputs (B.decoded_call args) (B.written stores) dst pkt /\
  let after := writes ++ stores in
  after = ordered dst pkt /\
  (forall q, B.last_write after q = B.last_write (atomic dst pkt) q) /\
  postcondition execute args stores dst pkt after.
End PacketHistoryClaim.
