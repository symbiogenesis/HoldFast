(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List.
Require Import sync_core source_safety_resources source_safety source_safety_ranges
  source_safety_ranges_review source_safety_exclusive.
Import ListNotations SyncCore SourceResources SourceSafety ExclusiveChild.

Module ExclusiveReview.

Theorem decision : forall d p id token, resources d ->
  (permits d p id token = true <->
    lookup_init (d_init d) p = Some Init /\
    In (mkLoan id p false true true token) (d_loans d)).
Proof. exact policy. Qed.

Theorem writeback : forall sig st d p id token value,
  represented st d -> lookup_init (d_init d) p = Some Init ->
  In (mkLoan id p false true true token) (d_loans d) ->
  exists old after,
    get st d p id token = Some old /\ store_get p st = Some old /\
    put st d p id token value = Some after /\
    represented after d /\ get after d p id token = Some value /\
    (forall q, q <> p -> store_get q after = store_get q st) /\
    eval_cmd sig after d (CRead p) = None /\
    eval_cmd sig after d (CWrite p (VNat value)) = None /\
    (forall x, In x (d_loans d) -> ln_parent x = p ->
      x = mkLoan id p false true true token).
Proof. exact access. Qed.

(* Two exclusive children are live among older readers. Neither the
   neighbour's identity nor a shared loan can grant this access. *)
Theorem controls :
  let d := RangeLoans.held RangeReview.initial RangeReview.mixed in
  let st := RangeReview.memory in
  get st d 4 14 24 = Some 24 /\
  put st d 5 15 25 99 = Some [(1,21);(2,22);(3,23);(4,24);(5,99);(6,26);(7,27)] /\
  put st d 5 14 24 99 = None /\
  put st d 4 14 25 99 = None /\
  put st d 2 11 21 99 = None /\
  put st d 7 9 19 99 = None /\
  put st RangeReview.initial 4 14 24 99 = None /\
  get st (mkDelta (d_init d) (d_owners d) (d_loans d) []) 4 14 24 = None /\
  get st (mkDelta [] (d_owners d) (d_loans d) (d_duties d)) 4 14 24 = None.
Proof. repeat split; reflexivity. Qed.

End ExclusiveReview.
