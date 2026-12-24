(* SPDX-License-Identifier: Apache-2.0 *)

(* Project the [retained caller](settings_caller_v2.v) onto one byte bank.
   The two cursors denote the logical bases. Addresses are natural numbers. *)
From Stdlib Require Import Arith.PeanoNat Lists.List ZArith Lia.
Require Export settings_caller_v2.
Import HoldFastPairs PairedSortModel ListNotations.
Local Open Scope nat_scope.

Definition base s := value (holdfast_Span_Base byte s).
Definition inside s p := base s <= p < base s + value (len s).
Definition backed (bank : nat -> byte) s := forall i, value i < value (len s) ->
  bank (base s + value i) = read s i.

Lemma unsigned_difference a b :
  value b <= value a -> value (holdfast_int_sub 4 a b) = value a - value b.
Proof.
  unfold value. pose proof (W.range 4 a). pose proof (W.range 4 b). intro le.
  assert (diff : W.unsigned 4 (holdfast_int_sub 4 a b) = (W.unsigned 4 a - W.unsigned 4 b)%Z).
  { unfold W.unsigned in *. rewrite holdfast_int_sub_bits.
    apply (proj2 (HoldFastMidpoint.subtract (holdfast_int_bits 4 a) (holdfast_int_bits 4 b)
      ltac:(now rewrite !holdfast_int_width) ltac:(lia))). }
  rewrite diff. lia.
Qed.

Lemma separate_bytes k v : separate k v -> forall p, inside k p -> ~ inside v p.
Proof.
  unfold separate, holdfast_Span_Disjoint, holdfast_extents_disjoint, inside, base.
  destruct (holdfast_int_eq 4 (len k) holdfast_usize_zero) eqn:empty_k.
  { apply holdfast_int_eq_true in empty_k. rewrite empty_k.
    change (value holdfast_usize_zero) with 0. lia. }
  destruct (holdfast_int_eq 4 (len v) holdfast_usize_zero) eqn:empty_v.
  { apply holdfast_int_eq_true in empty_v. rewrite empty_v.
    change (value holdfast_usize_zero) with 0. lia. }
  destruct (holdfast_int_le 4 (holdfast_Span_Base byte k) (holdfast_Span_Base byte v)) eqn:le.
  - apply value_le in le. rewrite value_le, unsigned_difference by assumption. lia.
  - apply Bool.not_true_iff_false in le. rewrite value_le in le.
    rewrite value_le, unsigned_difference by lia. lia.
Qed.

Definition install s (bank : nat -> byte) p :=
  if ((base s <=? p) && (p <? base s + value (len s)))%bool
  then read s (ix (p - base s)) else bank p.

Lemma install_frame s bank p : ~ inside s p -> install s bank p = bank p.
Proof.
  unfold install, inside. intro outside.
  destruct ((base s <=? p) && (p <? base s + value (len s)))%bool eqn:hit; [|reflexivity].
  apply Bool.andb_true_iff in hit as [lo hi]. apply Nat.leb_le in lo. apply Nat.ltb_lt in hi. lia.
Qed.

Lemma install_backed s bank : value (len s) <= 3 -> backed (install s bank) s.
Proof.
  intros small i bound. unfold install.
  rewrite (proj2 (Nat.leb_le (base s) (base s + value i)) ltac:(lia)),
    (proj2 (Nat.ltb_lt (base s + value i) (base s + value (len s))) ltac:(lia)).
  replace (base s + value i - base s) with (value i) by lia.
  now rewrite small_index by lia.
Qed.

Section WithProvider.
Variable api : Contract.
Variables (k v : span) (q : byte).
Hypothesis access : writable k v.
Hypothesis disjoint : separate k v.
Let keys := provide_LookupCut_post_keys api k v q.
Let payloads := provide_LookupCut_post_values api k v q.
Let cut := provide_LookupCut api k v q.

Theorem lookup_cut_access :
  writable keys payloads /\ separate keys payloads /\
  base keys = base k /\ len keys = len k /\ base payloads = base v /\ len payloads = len v.
Proof.
  destruct (provide_wiring api k v q) as [_ [left right]].
  unfold keys, payloads, writable, holdfast_Span_CanRead, holdfast_Span_CanWrite,
    separate, holdfast_Span_Disjoint, base.
  rewrite left, right,
    (provide_Prepare_restores_0_Base api k v access disjoint),
    (provide_Prepare_restores_1_Base api k v access disjoint),
    (provide_Prepare_restores_0_Length api k v access disjoint),
    (provide_Prepare_restores_1_Length api k v access disjoint),
    (provide_Prepare_restores_0_Tag api k v access disjoint),
    (provide_Prepare_restores_1_Tag api k v access disjoint),
    (provide_Prepare_restores_0_PermRead api k v access disjoint),
    (provide_Prepare_restores_1_PermRead api k v access disjoint),
    (provide_Prepare_restores_0_PermWrite api k v access disjoint),
    (provide_Prepare_restores_1_PermWrite api k v access disjoint).
  exact (conj access (conj disjoint (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))).
Qed.

Definition returned (bank : nat -> byte) :=
  if provide_Prepare api k v then install keys (install payloads bank) else bank.

Theorem lookup_cut_backing bank :
  backed bank k -> backed bank v ->
  backed (returned bank) keys /\ backed (returned bank) payloads /\
  (forall p, ~ inside k p -> ~ inside v p -> returned bank p = bank p) /\
  (cut = ix 4 -> returned bank = bank).
Proof.
  intros kin vin.
  destruct lookup_cut_access as (_ & distinct & kb & kl & vb & vl).
  pose proof (lookup_cut_status api k v q access disjoint) as status.
  fold cut in status. unfold returned.
  destruct (provide_Prepare api k v) eqn:ok.
  - destruct (prepared_partition api k v q access disjoint ok)
      as ((same & _ & _) & _ & small & _).
    fold keys in small. split; [now apply install_backed|].
    split.
    + intros i bound. rewrite install_frame.
      * apply install_backed; [now rewrite vl, <- same, <- kl|exact bound].
      * intro overlap. apply (separate_bytes _ _ distinct _ overlap). unfold inside. lia.
    + split; [|intro refused; apply status in refused; discriminate].
      intros p outside_k outside_v. rewrite !install_frame; try reflexivity;
        unfold inside; now rewrite ?kb, ?kl, ?vb, ?vl.
  - destruct (lookup_cut_refusal api k v q access disjoint (proj2 status eq_refl))
      as (_ & _ & old_k & old_v).
    split.
    + intros i bound. rewrite kl in bound. rewrite kb, kin by assumption.
      symmetry. apply old_k, word_lt, bound.
    + split; [|split; reflexivity].
      intros i bound. rewrite vl in bound. rewrite vb, vin by assumption.
      symmetry. apply old_v, word_lt, bound.
Qed.

Theorem lookup_cut_backed_hit bank :
  backed bank k -> backed bank v -> cut <> ix 4 -> value cut < value (len k) ->
  octet (returned bank (base k + value cut)) = octet q ->
  value cut < value (len v) /\
  exists tail, filter (matches (octet q)) (rows k v) =
    (octet q, octet (returned bank (base v + value cut))) :: tail.
Proof.
  intros kin vin ready within hit.
  destruct lookup_cut_access as (_ & _ & kb & kl & vb & vl).
  destruct (lookup_cut_backing bank kin vin) as (left & right & _).
  rewrite <- kb, left in hit by now rewrite kl.
  rewrite <- kl in within.
  destruct (lookup_cut_hit api k v q access disjoint ready within hit)
    as (room & _ & first).
  fold payloads in room. rewrite <- vl, <- vb, right by exact room. now split.
Qed.

Theorem lookup_cut_backed_miss bank :
  backed bank k -> backed bank v -> cut <> ix 4 ->
  (value cut = value (len k) \/
   (value cut < value (len k) /\ octet (returned bank (base k + value cut)) <> octet q)) ->
  filter (matches (octet q)) (rows k v) = [].
Proof.
  intros kin vin ready miss.
  destruct lookup_cut_access as (_ & _ & kb & kl & _).
  destruct (lookup_cut_backing bank kin vin) as (left & _).
  apply (lookup_cut_miss api k v q access disjoint ready).
  destruct miss as [past|[within different]].
  - left. now rewrite <- kl in past.
  - right. now rewrite <- kb, left in different by now rewrite kl.
Qed.
End WithProvider.
