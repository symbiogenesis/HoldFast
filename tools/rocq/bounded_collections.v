(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lia Lists.List Arith.PeanoNat.
Require Import bounded_bytes proof_transfer_trial.
Import HoldFast_Collections_Bytes ProofTransferTrial.

(* The symbols below are the post-state functions emitted for
   [the public byte collections](../../stdlib/collections/bounded-collections/Bytes.hf).
   The [ring transfer](proof_transfer_trial.v) supplies the list interpretation. *)
Module BoundedCollections.

Local Abbreviation byte := (holdfast_int 0).
Local Abbreviation span := (holdfast_Span byte).
Local Abbreviation read := (holdfast_Span_Read byte).
Local Abbreviation len := (holdfast_Span_Length byte).
Local Abbreviation write := (holdfast_Span_Write byte).
Local Abbreviation ltIndex := (holdfast_int_lt 4).
Local Abbreviation asIndex := holdfast_nat_to_usize.
Local Abbreviation number := (holdfast_int_to_nat 0).
Local Abbreviation size := (holdfast_int_to_nat 4).
Local Abbreviation locate := holdfast_d47_Position.

Theorem append_frame (s : span) n x :
  ltIndex n (len s) = true ->
  let s' := holdfast_d5_Append_post_items s n x in
  read s' n = x /\
  forall i, holdfast_int_ne 4 n i = true -> read s' i = read s i.
Proof.
  intro free. unfold holdfast_d5_Append_post_items. rewrite free. split.
  - apply holdfast_Span_Read_write_same.
  - intros. now apply holdfast_Span_Read_write_other_ne.
Qed.

Definition observe (s : span) := mkArray
  (number (read s (asIndex 0))) (number (read s (asIndex 1)))
  (number (read s (asIndex 2))) (number (read s (asIndex 3))).

Definition offer (s : span) h n x :=
  (holdfast_d23_Enqueue s (asIndex h) (asIndex n) x,
   mkCircRing h (size (holdfast_d23_Enqueue_post_count s (asIndex h) (asIndex n) x))
     (observe (holdfast_d23_Enqueue_post_items s (asIndex h) (asIndex n) x))).

Definition take (s : span) h n x :=
  (if holdfast_d40_Dequeue s (asIndex h) (asIndex n) x
   then Some (number (holdfast_d40_Dequeue_post_value s (asIndex h) (asIndex n) x))
   else None,
   mkCircRing (size (holdfast_d40_Dequeue_post_head s (asIndex h) (asIndex n) x))
     (size (holdfast_d40_Dequeue_post_count s (asIndex h) (asIndex n) x)) (observe s)).

Theorem enqueue_transfer (s : span) h n x :
  len s = asIndex 4 -> h < 4 -> n <= 4 ->
  offer s h n x = cr_push (mkCircRing h n (observe s)) (number x).
Proof.
  intros extent head live. unfold offer, holdfast_d23_Enqueue,
    holdfast_d23_Enqueue_post_count, holdfast_d23_Enqueue_post_items. rewrite extent.
  destruct h as [|[|[|[|h]]]], n as [|[|[|[|[|n]]]]]; try lia; reflexivity.
Qed.

Theorem dequeue_transfer (s : span) h n x :
  len s = asIndex 4 -> h < 4 -> n <= 4 ->
  take s h n x = cr_pop (mkCircRing h n (observe s)).
Proof.
  intros extent head live. unfold take, holdfast_d40_Dequeue, holdfast_d40_Dequeue_post_value,
    holdfast_d40_Dequeue_post_head, holdfast_d40_Dequeue_post_count. rewrite extent.
  destruct h as [|[|[|[|h]]]], n as [|[|[|[|[|n]]]]]; try lia; reflexivity.
Qed.

Theorem enqueue_order (s : span) h n x :
  len s = asIndex 4 -> h < 4 -> n <= 4 ->
  let before := cr_to_list (mkCircRing h n (observe s)) in
  fst (offer s h n x) = Nat.ltb n 4 /\
  cr_to_list (snd (offer s h n x)) =
    if Nat.ltb n 4 then before ++ (number x :: nil) else before.
Proof.
  intros extent head live. rewrite enqueue_transfer by assumption.
  pose proof (cr_to_list_push (mkCircRing h n (observe s)) (number x)) as H.
  assert (wf : cr_wf (mkCircRing h n (observe s)) = true).
  { unfold cr_wf, RING_CAP. cbn [cr_head cr_count].
    apply Bool.andb_true_iff. split. now apply Nat.ltb_lt. now apply Nat.leb_le. }
  specialize (H wf). unfold cr_to_list in H. rewrite cr_to_list_aux_length in H. exact H.
Qed.

Theorem dequeue_order (s : span) h n x :
  len s = asIndex 4 -> h < 4 -> n <= 4 ->
  let before := cr_to_list (mkCircRing h n (observe s)) in
  match take s h n x with
  | (None, q) => before = nil /\ cr_to_list q = nil
  | (Some v, q) => before = v :: cr_to_list q
  end.
Proof.
  intros. rewrite dequeue_transfer by assumption. apply cr_to_list_pop.
Qed.

Definition scan (s : span) (k : byte) :=
  holdfast_NatFold (unit + holdfast_int 4)
    (fun i prior =>
       match prior with
       | inl _ => if holdfast_int_eq 0 (read s (asIndex i)) k
                  then inr (asIndex i) else inl tt
       | inr _ => prior
       end) (inl tt).

Definition miss_before (s : span) k n := forall i, i < n -> read s (asIndex i) <> k.
Definition first_hit (s : span) k n p :=
  exists i, i < n /\ p = asIndex i /\ read s p = k /\ miss_before s k i.

Lemma scan_prefix s k n :
  match scan s k n with
  | inl _ => miss_before s k n
  | inr p => first_hit s k n p
  end.
Proof.
  induction n as [|n IH].
  - cbn [scan holdfast_NatFold]. intros i bound. lia.
  - unfold scan in *. cbn [holdfast_NatFold].
    destruct (holdfast_NatFold _ _ _ n) as [u | p].
    + destruct (holdfast_int_eq 0 (read s (asIndex n)) k) eqn:E.
      * exists n. apply holdfast_int_eq_true in E. repeat split; auto.
      * intros i bound. destruct (Nat.eq_dec i n) as [-> | different].
        -- intro eq. rewrite eq, holdfast_int_eq_refl in E. discriminate.
        -- apply IH. lia.
    + destruct IH as (i & below & same & value & prefix).
      exists i. repeat split; auto.
Qed.

Theorem position_first s n k :
  (locate s n k = n /\ miss_before s k (size n)) \/
  first_hit s k (size n) (locate s n k).
Proof.
  assert (implementation :
    locate s n k = match scan s k (size n - 0) with
                   | inl _ => n | inr p => p end) by reflexivity.
  rewrite implementation, Nat.sub_0_r.
  pose proof (scan_prefix s k (size n)) as prefix.
  destruct (scan s k (size n)); auto.
Qed.

Theorem map_replace (keys values : span) n k v previous :
  let p := locate keys n k in
  ltIndex p n = true ->
  holdfast_d53_Put keys values n k v previous = true /\
  holdfast_d53_Put_post_count keys values n k v previous = n /\
  holdfast_d53_Put_post_prior keys values n k v previous = read values p /\
  holdfast_d53_Put_post_keys keys values n k v previous = keys /\
  holdfast_d53_Put_post_values keys values n k v previous = write values p v.
Proof.
  cbv zeta. intro hit. unfold holdfast_d53_Put, holdfast_d53_Put_post_count,
    holdfast_d53_Put_post_prior, holdfast_d53_Put_post_keys, holdfast_d53_Put_post_values.
  rewrite hit. repeat split.
Qed.

Theorem set_reinsert (keys : span) n k :
  ltIndex (locate keys n k) n = true ->
  holdfast_d94_Insert keys n k = true /\
  holdfast_d94_Insert_post_keys keys n k = keys /\
  holdfast_d94_Insert_post_count keys n k = n.
Proof.
  intro hit. unfold holdfast_d94_Insert, holdfast_d94_Insert_post_keys,
    holdfast_d94_Insert_post_count. rewrite hit. repeat split.
Qed.

Theorem insert_binding (keys values : span) n k v previous :
  ltIndex (locate keys n k) n = false -> ltIndex n (len keys) = true ->
  holdfast_d94_Insert_post_keys keys n k = write keys n k /\
  holdfast_d53_Put_post_keys keys values n k v previous = write keys n k /\
  holdfast_d53_Put_post_values keys values n k v previous = write values n v /\
  holdfast_d53_Put_post_prior keys values n k v previous = previous.
Proof.
  intros miss room. unfold holdfast_d94_Insert_post_keys, holdfast_d53_Put_post_keys,
    holdfast_d53_Put_post_values, holdfast_d53_Put_post_prior.
  rewrite miss, room. repeat split.
Qed.

Theorem remove_pair (keys values : span) n k previous :
  let p := locate keys n k in
  let last := holdfast_int_sub 4 n (asIndex 1) in
  ltIndex (asIndex 0) n = true -> ltIndex p n = true ->
  holdfast_d105_Erase_post_keys keys n k = write keys p (read keys last) /\
  holdfast_d72_Remove_post_keys keys values n k previous = write keys p (read keys last) /\
  holdfast_d72_Remove_post_values keys values n k previous = write values p (read values last) /\
  holdfast_d72_Remove_post_prior keys values n k previous = read values p.
Proof.
  cbv zeta. intros live hit.
  unfold holdfast_d105_Erase_post_keys, holdfast_d72_Remove_post_keys,
    holdfast_d72_Remove_post_values, holdfast_d72_Remove_post_prior.
  rewrite hit.
  repeat match goal with
    | |- context [holdfast_and ?b true] =>
      assert (E : b = true) by exact live; rewrite E
  end. repeat split.
Qed.

Theorem map_set_membership (keys values : span) n k v previous query :
  holdfast_d92_Contains (holdfast_d53_Put_post_keys keys values n k v previous)
    (holdfast_d53_Put_post_count keys values n k v previous) query =
  holdfast_d92_Contains (holdfast_d94_Insert_post_keys keys n k)
    (holdfast_d94_Insert_post_count keys n k) query /\
  holdfast_d92_Contains (holdfast_d72_Remove_post_keys keys values n k previous)
    (holdfast_d72_Remove_post_count keys values n k previous) query =
  holdfast_d92_Contains (holdfast_d105_Erase_post_keys keys n k)
    (holdfast_d105_Erase_post_count keys n k) query.
Proof. split; reflexivity. Qed.

Theorem full_refusal (keys values : span) n k v previous :
  ltIndex (locate keys n k) n = false -> ltIndex n (len keys) = false ->
  holdfast_d94_Insert keys n k = false /\
  holdfast_d94_Insert_post_keys keys n k = keys /\
  holdfast_d94_Insert_post_count keys n k = n /\
  holdfast_d53_Put keys values n k v previous = false /\
  holdfast_d53_Put_post_prior keys values n k v previous = previous /\
  holdfast_d53_Put_post_keys keys values n k v previous = keys /\
  holdfast_d53_Put_post_values keys values n k v previous = values /\
  holdfast_d53_Put_post_count keys values n k v previous = n.
Proof.
  intros miss full. unfold holdfast_d94_Insert, holdfast_d94_Insert_post_keys,
    holdfast_d94_Insert_post_count, holdfast_d53_Put, holdfast_d53_Put_post_keys,
    holdfast_d53_Put_post_values, holdfast_d53_Put_post_prior, holdfast_d53_Put_post_count.
  rewrite miss, full. repeat split.
Qed.

End BoundedCollections.
