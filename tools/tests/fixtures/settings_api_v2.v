(* SPDX-License-Identifier: Apache-2.0 *)

(* Public obligations of [settings v2](../../../examples/library-clients/settings/v2/Lookup.hf).
   A value of this record binds the actual caller to the provider and its public proofs. *)
Require Export PairSupport.
From Stdlib Require Import Lists.List Sorting.Permutation Sorting.Sorted Lia.
Import HoldFastPairs.

Definition writable k v :=
  holdfast_and (holdfast_and (holdfast_and (holdfast_Span_CanRead byte k)
    (holdfast_Span_CanWrite byte k)) (holdfast_Span_CanRead byte v))
    (holdfast_Span_CanWrite byte v) = true.
Definition separate k v := holdfast_Span_Disjoint byte k v = true.

Record Contract := bind {
  provide_Prepare : span -> span -> bool;
  provide_Prepare_post_keys : span -> span -> span;
  provide_Prepare_post_values : span -> span -> span;
  provide_Locate : span -> byte -> word;
  provide_LookupCut : span -> span -> byte -> word;
  provide_LookupCut_post_keys : span -> span -> byte -> span;
  provide_LookupCut_post_values : span -> span -> byte -> span;
  provide_Prepare_ensures_0 : forall k v, writable k v -> separate k v ->
    provide_Prepare k v =
      holdfast_and (holdfast_int_eq 4 (len k) (len v)) (holdfast_int_le 4 (len k) (ix 3));
  provide_Prepare_ensures_1 : forall k v, writable k v -> separate k v ->
    forall i, holdfast_and (holdfast_not (provide_Prepare k v))
      (holdfast_int_lt 4 i (len (provide_Prepare_post_keys k v))) = true ->
      read (provide_Prepare_post_keys k v) i = read k i;
  provide_Prepare_ensures_2 : forall k v, writable k v -> separate k v ->
    forall i, holdfast_and (holdfast_not (provide_Prepare k v))
      (holdfast_int_lt 4 i (len (provide_Prepare_post_values k v))) = true ->
      read (provide_Prepare_post_values k v) i = read v i;
  provide_Prepare_ensures_3 : forall k v, writable k v -> separate k v ->
    provide_Prepare k v = true ->
    stable k v (provide_Prepare_post_keys k v) (provide_Prepare_post_values k v);
  provide_Prepare_ensures_4 : forall k v, writable k v -> separate k v ->
    provide_Prepare k v = true -> order (provide_Prepare_post_keys k v);
  provide_Locate_ensures_0 : forall k q, holdfast_Span_CanRead byte k = true -> order k ->
    holdfast_int_le 4 (provide_Locate k q) (len k) = true;
  provide_Locate_ensures_1 : forall k q, holdfast_Span_CanRead byte k = true -> order k ->
    forall i, holdfast_and (holdfast_int_le 4 (ix 0) i) (holdfast_int_lt 4 i (provide_Locate k q)) = true ->
      holdfast_int_lt 0 (read k i) q = true;
  provide_Locate_ensures_2 : forall k q, holdfast_Span_CanRead byte k = true -> order k ->
    forall i, holdfast_and (holdfast_int_le 4 (provide_Locate k q) i) (holdfast_int_lt 4 i (len k)) = true ->
      holdfast_int_le 0 q (read k i) = true;
  provide_Prepare_restores_0_Length : forall k v, writable k v -> separate k v ->
    len (provide_Prepare_post_keys k v) = len k;
  provide_Prepare_restores_0_Tag : forall k v, writable k v -> separate k v ->
    holdfast_Span_Tag byte (provide_Prepare_post_keys k v) = holdfast_Span_Tag byte k;
  provide_Prepare_restores_0_PermRead : forall k v, writable k v -> separate k v ->
    holdfast_Span_PermRead byte (provide_Prepare_post_keys k v) = holdfast_Span_PermRead byte k;
  provide_Prepare_restores_1_Length : forall k v, writable k v -> separate k v ->
    len (provide_Prepare_post_values k v) = len v;
  provide_Prepare_restores_1_Tag : forall k v, writable k v -> separate k v ->
    holdfast_Span_Tag byte (provide_Prepare_post_values k v) = holdfast_Span_Tag byte v;
  provide_Prepare_restores_1_PermRead : forall k v, writable k v -> separate k v ->
    holdfast_Span_PermRead byte (provide_Prepare_post_values k v) = holdfast_Span_PermRead byte v;
  provide_Prepare_restores_0_Base : forall k v, writable k v -> separate k v ->
    holdfast_Span_Base byte (provide_Prepare_post_keys k v) = holdfast_Span_Base byte k;
  provide_Prepare_restores_0_PermWrite : forall k v, writable k v -> separate k v ->
    holdfast_Span_PermWrite byte (provide_Prepare_post_keys k v) = holdfast_Span_PermWrite byte k;
  provide_Prepare_restores_1_Base : forall k v, writable k v -> separate k v ->
    holdfast_Span_Base byte (provide_Prepare_post_values k v) = holdfast_Span_Base byte v;
  provide_Prepare_restores_1_PermWrite : forall k v, writable k v -> separate k v ->
    holdfast_Span_PermWrite byte (provide_Prepare_post_values k v) = holdfast_Span_PermWrite byte v;
  provide_wiring : forall k v q, provide_LookupCut k v q =
    (if provide_Prepare k v then provide_Locate (provide_Prepare_post_keys k v) q else ix 4) /\
    provide_LookupCut_post_keys k v q = provide_Prepare_post_keys k v /\
    provide_LookupCut_post_values k v q = provide_Prepare_post_values k v
}.

Import ListNotations PairedSortModel.

Example unstable_tie :
  let old := [(8,21); (3,5); (8,34)] in
  let bad := [(3,5); (8,34); (8,21)] in
  Permutation old bad /\ StronglySorted key_le bad /\
  hd_error (filter (matches 8) bad) <> hd_error (filter (matches 8) old).
Proof.
  cbv zeta. split.
  - transitivity [(3,5); (8,21); (8,34)].
    + apply perm_swap.
    + apply perm_skip. apply perm_swap.
  - split; [repeat constructor; unfold key_le; cbn; lia | discriminate].
Qed.

Example weak_prefix :
  let sorted := [(3,5); (8,21); (8,34)] in
  Forall (fun x : row => fst x <= 8) (firstn 2 sorted) /\
  Forall (fun x : row => 8 <= fst x) (skipn 2 sorted) /\
  nth_error sorted 2 <> hd_error (filter (matches 8) sorted).
Proof. cbv zeta. split; [repeat constructor | split; [repeat constructor | discriminate]]. Qed.
