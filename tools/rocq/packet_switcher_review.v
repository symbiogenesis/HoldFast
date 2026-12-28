(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith.
Require Import packet_authored_core packet_history_claim packet_history packet_history_review
  packet_publication packet_publication_review packet_context packet_context_roots packet_reentry
  packet_switcher.
Import PacketAuthoredCore PacketHistory PacketPublication PacketPublicationReview
  PacketContext PacketContextRoots.

Module PacketSwitcherReview.

(* Check the decision against the inductive reachability relation. The
   producer must cover suspended banks, the full stack and dormant tags. *)
Definition reviewed_decision :
  forall stack s, permit stack s = true <->
    forall cap, Reach (running s ++ concat (waiting s)) (tags s) cap ->
    forall q, (G.arg_base cap <= q < G.arg_base cap + G.arg_len cap)%N ->
      inside (G.arg_base stack) (G.arg_len stack) q = false
  := PacketContextRoots.decision.

Definition expected_from stack run args stores events initial :=
  forall s extra raw ctx w mixed,
    permit stack s = true -> Path (expose s) ctx w ->
    Forall (fun e => owns stack (address e) = true /\ reserved args (address e) = false) extra ->
    Shuffle events extra raw -> consistent initial raw -> Shuffle raw ctx mixed ->
    (forall q, covers (active w ++ concat (saved w) ++ latent w) q -> owns stack q = false) /\
    (consistent initial mixed <-> consistent initial ctx) /\
    (forall q, B.last_write (effects initial mixed) q =
      if owns stack q then B.last_write (effects initial raw) q else B.last_write (effects initial ctx) q) /\
    exists d p, H.prepare args stores = Some (d, p) /\
      PacketHistoryClaim.postcondition run args stores d p (effects initial mixed).

Definition expected stack run args stores events := expected_from stack run args stores events stores.

Definition reviewed_external :
  forall stack model run args stores events initial,
    (forall q, reserved args q = true -> owns stack q = true) ->
    erase_proof_steps (core_steps model) = canonical_runtime_steps ->
    PacketHistoryReview.conclusion model run args stores events ->
    (forall q, reserved args q = true -> B.last_write initial q = B.last_write stores q) ->
    expected_from stack run args stores events initial
  := PacketSwitcher.deliver_from.

Definition reviewed_switch :
  forall stack model run args stores events,
    (forall q, reserved args q = true -> owns stack q = true) ->
    erase_proof_steps (core_steps model) = canonical_runtime_steps ->
    PacketHistoryReview.conclusion model run args stores events ->
    expected stack run args stores events
  := PacketSwitcher.deliver.

Definition reviewed_paths :
  forall stack s t x y left right ctx w first second,
    permit stack s = true ->
    (running s = running t /\ waiting s = waiting t /\
      forall q c, owns stack q = false -> (In (q, c) (tags s) <-> In (q, c) (tags t))) ->
    (forall q, owns stack q = false -> B.last_write x q = B.last_write y q) ->
    Forall (fun e => owns stack (address e) = true) left ->
    Forall (fun e => owns stack (address e) = true) right ->
    consistent x left -> consistent y right ->
    Path (expose s) ctx w -> Shuffle left ctx first -> Shuffle right ctx second ->
    permit stack t = true /\
    (exists other, Path (expose t) ctx other /\
      active w = active other /\ saved w = saved other /\
      forall c, In c (latent w) <-> In c (latent other)) /\
    (consistent x first <-> consistent y second) /\
    (forall q, owns stack q = false ->
      B.last_write (effects x first) q = B.last_write (effects y second) q)
  := PacketSwitcher.indistinguishable.

Definition reviewed_nested :
  forall stack model run a b x y outer inner s ctx w mixed,
    (forall q, reserved a q = true -> owns stack q = true) ->
    permit stack s = true -> Path (expose s) ctx w ->
    bounded_by (arguments b) (active w) ->
    erase_proof_steps (core_steps model) = canonical_runtime_steps ->
    PacketHistoryReview.conclusion model run a x outer ->
    PacketHistoryReview.conclusion model run b y inner ->
    Shuffle outer inner mixed ->
    let start := PacketReentry.overlay a x y in
    let final := effects start mixed in
    (forall q, reserved b q = true -> owns stack q = false) /\
    consistent start mixed /\
    (forall q, B.last_write final q =
      if reserved a q then B.last_write (effects x outer) q else B.last_write (effects y inner) q) /\
    (exists d p, H.prepare a x = Some (d, p) /\ PacketHistoryClaim.postcondition run a x d p final) /\
    (exists d p, H.prepare b y = Some (d, p) /\ PacketHistoryClaim.postcondition run b y d p final)
  := PacketSwitcher.nested.

End PacketSwitcherReview.
