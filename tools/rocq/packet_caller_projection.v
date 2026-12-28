(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith Lia.
Require Import packet_caller_words packet_guarded_resources packet_result_storage packet_history_review
  packet_publication packet_publication_review packet_context packet_context_review packet_footprint.
Import ListNotations.

Module PacketCallerProjection.
Module C := PacketCallerWords.
Module F := C.F.
Module E := C.E.
Module B := C.B.
Module L := B.L.
Module H := PacketGuardedResources.
Local Open Scope N_scope.

(* The full stack and initial data root survive in the trusted harness.
   Even a copy of just one of these six values in an external context
   would violate the [publication premise](packet_publication.v#separated).
   A live register does not by itself imply a transfer to such a context. *)
Definition registers args :=
  [(2, E.mkCapArg 1 0 C.stack C.frame 16384 254);
   (4, E.mkCapArg 1 0 0 0 (2^36) 255);
   (10, E.ea_arena args); (11, E.ea_result args);
   (12, E.ea_dst args); (13, E.ea_pkt args)].

Definition overlaps args cap :=
  let lo := E.arg_base cap in
  let hi := lo + E.arg_len cap in
  let hit := fun base extent => (base <? hi) && (lo <? base + extent) in
  hit (H.origin args) E.ARENA_SIZE ||
  hit (PacketResultStorage.output args) E.RESULT_SIZE ||
  hit (H.destination args) E.DST_DESC_SIZE ||
  hit (H.packet args) E.PKT_DESC_SIZE.

(* The [independent execution](../toolchain/packet_machine.py) compares
   the tagged register writes with Sail. Check the raw words against the
   projected fields, including the packet mask on the early refusal. *)
Definition encoded cap :=
  let permission := match E.arg_perm cap with
    | 255 => 25 | 254 => 9 | 6 => 2 | 2 => 1 | _ => 32 end in
  let exponent := N.log2 (E.arg_len cap) - 5 in
  let granule := 2^(exponent - 1) in
  let lo := E.arg_base cap / granule mod 256 in
  let hi := (E.arg_base cap + E.arg_len cap) / granule mod 64 in
  permission * 2^59 + (31 - exponent) * 2^50 + lo * 2^42 + hi * 2^36 + E.arg_addr cap.

Definition census i args words :=
  option_map snd (C.evaluate i) = Some (registers args) /\
  map (fun pair => encoded (snd pair)) (registers args) = words /\
  forall reg cap, In (reg, cap) (registers args) ->
    ~ PacketPublication.separated args [cap] /\
    forall w, In cap (PacketContext.roots w) -> ~ PacketContext.clean args w.

Theorem retained_alias i args words :
  option_map snd (C.evaluate i) = Some (registers args) ->
  map (fun pair => encoded (snd pair)) (registers args) = words ->
  forallb (fun pair => (0 <? E.arg_len (snd pair)) && overlaps args (snd pair)) (registers args) = true ->
  census i args words.
Proof.
  intros exact_values raw all. split; [exact exact_values |]. split; [exact raw |].
  intros reg cap register.
  apply forallb_forall with (x := (reg, cap)) in all; [|exact register].
  cbn [snd] in all. apply andb_true_iff in all as [nonempty hit].
  apply N.ltb_lt in nonempty.
  assert (conflict : ~ PacketPublication.separated args [cap]).
  { intro apart. specialize (apart _ (or_introl eq_refl)). unfold overlaps in hit.
    rewrite !orb_true_iff, !andb_true_iff, !N.ltb_lt in hit.
    unfold PacketPublication.away in apart. cbv zeta in apart. lia. }
  split; [exact conflict |]. intros w member safe.
  exact (conflict (PacketContext.clean_root args w cap safe member nonempty)).
Qed.

(* No observation after entry supplies any of these premises. Even the
   backing bytes must come from the [caller's stores](packet_caller_words.v#store). *)
Definition ready i args stores :=
  F.accepts i = true /\
  C.run i = Some (args, stores) /\
  B.call_address_bounded args /\
  (forall scratch, C.G.run C.G.program args scratch = true) /\
  (exists ret, F.reachable i [(F.raw i, Some args); (F.resume i, None); (ret, None)]) /\
  exists dst pkt,
    H.prepare args stores = Some (dst, pkt) /\
    H.protected args stores dst pkt /\
    (forall field,
       L.descriptor_field_readable (L.argument_capability (B.decoded_argument (E.ea_dst args)))
         (B.written stores) field /\
       L.descriptor_field_readable (L.argument_capability (B.decoded_argument (E.ea_pkt args)))
         (B.written stores) field) /\
    L.backing_access_in_bounds (B.decoded_call args) dst /\
    L.backing_access_in_bounds (B.decoded_call args) pkt /\
    @H.R.initialized (H.bank args dst) stores (H.origin args) E.ARENA_SIZE
      (H.snapshot args stores dst pkt) (H.octet args stores dst) /\
    (forall field, L.result_field_writable (B.decoded_call args) field).

Theorem before_first_read i text guard resume raw args stores dst pkt :
  F.certified i text guard resume raw ->
  C.run i = Some (args, stores) ->
  H.prepare args stores = Some (dst, pkt) ->
  ready i args stores.
Proof.
  intros [_ [_ [_ [_ [accepted _]]]]] execution prepared.
  destruct (H.resource_inputs _ _ _ _ prepared) as [entry [_ [_ [initialized _]]]].
  destruct (L.protected_entry_metadata_and_backing _ _ _ _ entry) as [fields [dest packet]].
  assert (bounds : B.call_address_bounded args /\ E.run_entry_guard args = E.ReachRaw).
  { unfold H.prepare, H.describe in prepared.
    destruct (E.run_entry_guard args) eqn:guarded; [|discriminate].
    destruct (N.leb _ _) eqn:fits; [|discriminate].
    split; [apply H.call_bound; [exact guarded |now apply N.leb_le] |reflexivity]. }
  destruct bounds as [bounded pass].
  destruct (C.caller_enters _ _ _ execution bounded pass) as [tested reached].
  split; [exact accepted |]. split; [exact execution |]. split; [exact bounded |].
  split; [exact tested |]. split; [exact reached |].
  exists dst, pkt. split; [exact prepared |]. split; [exact entry |].
  split; [exact fields |]. split; [exact dest |]. split; [exact packet |].
  split; [exact initialized |]. exact (proj1 (L.result_fields_writable_and_disjoint _ _ _ _ entry)).
Qed.

(* The reviewed postconditions now refer to the arguments and write history
   computed from executable words, including repeated writes to aliased spans. *)
Definition delivered model execute i events :=
  match C.run i with
  | None => False
  | Some (args, stores) =>
    ready i args stores /\
    PacketHistoryReview.conclusion model execute args stores events /\
    PacketPublicationReview.expected model execute args stores events /\
    PacketContextReview.expected_call model execute args stores events /\
    PacketFootprint.guarantee args stores events
  end.

Theorem join_history model execute i args stores events :
  ready i args stores ->
  PacketHistoryReview.conclusion model execute args stores events ->
  PacketPublicationReview.expected model execute args stores events ->
  PacketContextReview.expected_call model execute args stores events ->
  PacketFootprint.guarantee args stores events ->
  delivered model execute i events.
Proof.
  intros supply result isolation callbacks footprint. unfold delivered.
  rewrite (proj1 (proj2 supply)).
  exact (conj supply (conj result (conj isolation (conj callbacks footprint)))).
Qed.

Definition refused i args stores :=
  F.accepts i = true /\
  C.run i = Some (args, stores) /\
  E.arg_len (E.ea_pkt args) = 32 /\
  (forall scratch, C.G.run C.G.program args scratch = false) /\
  (exists ret, F.reachable i [(F.resume i, None); (ret, None)]) /\
  forall init, ~ L.descriptor_field_readable
    (L.argument_capability (B.decoded_argument (E.ea_pkt args))) init L.WritePermissionField.

Theorem truncation i text guard resume raw args stores :
  F.certified i text guard resume raw ->
  C.run i = Some (args, stores) ->
  B.call_address_bounded args ->
  E.arg_len (E.ea_pkt args) = 32 ->
  E.arg_addr (E.ea_pkt args) = E.arg_base (E.ea_pkt args) ->
  E.run_entry_guard args = E.ExitRefuse 1 ->
  refused i args stores.
Proof.
  intros [_ [_ [_ [_ [accepted _]]]]] execution bounded short aligned rejection.
  destruct (C.caller_refused _ _ _ execution bounded rejection) as [tested reached].
  split; [exact accepted |]. split; [exact execution |]. split; [exact short |].
  split; [exact tested |]. split; [exact reached |].
  intros init [_ [_ [_ [[_ [finish _]] _]]]].
  change (E.arg_addr (E.ea_pkt args) + 32 + 4 <=
          E.arg_base (E.ea_pkt args) + E.arg_len (E.ea_pkt args)) in finish.
  lia.
Qed.
End PacketCallerProjection.
