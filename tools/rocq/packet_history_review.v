(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith.
Require Import packet_authored_core packet_history_claim packet_history.
Import ListNotations PacketAuthoredCore PacketHistory.

Module PacketHistoryReview.

(* Check conversion with symbolic arguments, before any particular exit or
   capability can reduce away an obligation. No proof search or weakening. *)
Definition conclusion model run args stores events :=
  PacketHistoryClaim.expected run args stores (effects [] events)
    (ordered model args stores)
    (fun dst pkt => P.publish args (destination_writes model args stores dst pkt) dst
      (classifier_exit (H.snapshot args stores dst pkt))) /\
  exists dst pkt,
    H.prepare args stores = Some (dst, pkt) /\
    Valid args (H.snapshot args stores dst pkt)
      (flat_map (fun base => map (fun i => (base + N.of_nat i)%N) (seq 8 16))
        [H.destination args; H.packet args]) stores events.

Definition reviewed_history :
  forall model run, P.stored_execution model run ->
  forall args stores events,
    replay model args stores = Some (effects stores events) ->
    checked args stores events = true ->
    conclusion model run args stores events
  := PacketHistory.observed_sound.

End PacketHistoryReview.
