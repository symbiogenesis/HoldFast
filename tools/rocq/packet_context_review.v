(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith.
Require Import packet_authored_core packet_history_claim packet_history packet_history_review
  packet_publication packet_publication_review packet_context packet_reentry.
Import ListNotations PacketAuthoredCore PacketHistory PacketPublication
  PacketPublicationReview PacketContext.

Module PacketContextReview.

(* Spell out which capabilities must be checked and which obligations
   survive the call. In particular the statement cannot be weakened
   by omitting the suspended frames or the dormant capabilities. *)
Definition disjoint args w := forall q,
  (exists cap, In cap (active w ++ concat (saved w) ++ latent w) /\
    (G.arg_base cap <= q < G.arg_base cap + G.arg_len cap)%N) ->
  reserved args q = false.

Definition expected_call model run args stores es :=
  forall w ctx w' mixed, disjoint args w -> Path w ctx w' -> Shuffle es ctx mixed ->
    disjoint args w' /\ (consistent stores mixed <-> consistent stores ctx) /\
    exists dst pkt,
      H.prepare args stores = Some (dst, pkt) /\
      (forall q, B.last_write (effects stores mixed) q =
        if reserved args q then
          B.last_write (P.publish args (destination_writes model args stores dst pkt) dst
            (classifier_exit (H.snapshot args stores dst pkt))) q
        else B.last_write (effects stores ctx) q) /\
      PacketHistoryClaim.postcondition run args stores dst pkt (effects stores mixed).

Definition reviewed_callbacks :
  forall model run args stores es,
    PacketPublicationReview.expected model run args stores es ->
    expected_call model run args stores es
  := PacketContext.callbacks.

Definition reviewed_reentry :
  forall model run a b x y outer inner mixed,
    erase_proof_steps (core_steps model) = canonical_runtime_steps ->
    PacketHistoryReview.conclusion model run a x outer ->
    PacketHistoryReview.conclusion model run b y inner ->
    (forall q, reserved b q = true -> reserved a q = false) ->
    Shuffle outer inner mixed ->
    let start := PacketReentry.overlay a x y in
    let final := effects start mixed in
    consistent start mixed /\
    (forall q, B.last_write final q =
       if reserved a q then B.last_write (effects x outer) q else B.last_write (effects y inner) q) /\
    (exists d p, H.prepare a x = Some (d, p) /\ PacketHistoryClaim.postcondition run a x d p final) /\
    (exists d p, H.prepare b y = Some (d, p) /\ PacketHistoryClaim.postcondition run b y d p final)
  := PacketReentry.both_calls.

End PacketContextReview.
