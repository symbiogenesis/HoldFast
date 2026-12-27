(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
Require Import packet_authored_core packet_history_claim packet_history packet_history_review
  packet_publication.
Import ListNotations PacketAuthoredCore PacketHistory PacketPublication.

Module PacketPublicationReview.

(* Choose the full ABI extents independently. Check the observation type
   at symbolic inputs before instantiating any development trace. *)
Definition reserved args q :=
  inside (G.arg_addr (G.ea_arena args)) 136 q ||
  inside (G.arg_addr (G.ea_result args)) 56 q ||
  inside (G.arg_addr (G.ea_dst args)) 40 q ||
  inside (G.arg_addr (G.ea_pkt args)) 40 q.

Definition expected model run args stores events :=
  Forall (fun e => reserved args (address e) = true) events /\
  forall context both, Shuffle events context both ->
    Forall (fun e => reserved args (address e) = false) context ->
    (consistent stores both <-> consistent stores context) /\
    exists dst pkt,
      H.prepare args stores = Some (dst, pkt) /\
      let final := effects stores both in
      (forall q, B.last_write final q =
        if reserved args q then
          B.last_write (P.publish args (destination_writes model args stores dst pkt) dst
            (classifier_exit (H.snapshot args stores dst pkt))) q
        else B.last_write (effects stores context) q) /\
      PacketHistoryClaim.postcondition run args stores dst pkt final.

Definition reviewed_isolation :
  forall model run args stores events,
    erase_proof_steps (core_steps model) = canonical_runtime_steps ->
    PacketHistoryReview.conclusion model run args stores events ->
    expected model run args stores events
  := PacketPublication.isolation.

End PacketPublicationReview.
