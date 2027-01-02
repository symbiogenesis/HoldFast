(* SPDX-License-Identifier: Apache-2.0 *)
(* Replay the actual [node operations](../../examples/memory/PoolLinks.hf) against
   the [allocator](../rocq/bounded_pool.v) and [replacement law](../rocq/pool_lifetime.v). *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import bounded_pool pool_links pool_lifetime PoolSource PoolWords.
Import ListNotations BoundedPool PoolLinks PoolLifetime HoldFast_Examples_PoolLinks GradedByte.

Local Abbreviation read := (holdfast_int_to_nat 0).
Local Abbreviation zero := (holdfast_mk_int 0 (holdfast_x0 (holdfast_x0 holdfast_bnil))).
Local Abbreviation one := (holdfast_mk_int 0 (holdfast_x0 (holdfast_x1 holdfast_bnil))).
Local Abbreviation key := (holdfast_d0_Link holdfast_d5_Node).
Local Abbreviation live := holdfast_d13_Slot_Live.
Local Abbreviation pinned := holdfast_d15_Slot_Pinned.
Local Abbreviation resolves := holdfast_d18_Resolves.

Lemma byte_eq a b : holdfast_int_eq 0 a b = (read a =? read b).
Proof.
  destruct (holdfast_int_eq 0 a b) eqn:H.
  - apply holdfast_int_eq_true in H. subst. symmetry. apply Nat.eqb_refl.
  - symmetry. apply Nat.eqb_neq. intro same. apply (W.ne 0 a b).
    + unfold holdfast_int_ne. now rewrite H.
    + now rewrite <- !byte_value, same.
Qed.

Lemma increment b : read b <> 255 -> read (holdfast_int_wrap_add 0 b one) = S (read b).
Proof.
  intro H. pose proof (byte_bound b). rewrite byte_sum. change (read one) with 1.
  rewrite Nat.mod_small; lia.
Qed.

Lemma decrement b : read b <> 0 -> S (read (holdfast_int_wrap_sub 0 b one)) = read b.
Proof.
  intro H. pose proof (byte_bound (holdfast_int_sub 0 b one)).
  pose proof (byte_sum one (holdfast_int_sub 0 b one)) as E.
  unfold holdfast_int_wrap_add in E. rewrite holdfast_int_sub_add in E.
  change (read one) with 1 in E. unfold holdfast_int_wrap_sub.
  destruct (Nat.eq_dec (read (holdfast_int_sub 0 b one)) 255) as [K|K].
  - rewrite K in E. change (read b = 0) in E. contradiction.
  - rewrite Nat.mod_small in E; lia.
Qed.

Definition pid s := read (holdfast_d10_Slot_Pool s).
Definition idx s := read (holdfast_d11_Slot_Index s).
Definition gen s := read (holdfast_d12_Slot_Generation s).
Definition readers s := read (holdfast_d14_Slot_Readers s).
Definition identity s := mkHandle (pid s) (idx s) (gen s).
Definition unpack (k : key) := mkHandle
  (read (holdfast_d2_Link_Pool holdfast_d5_Node k))
  (read (holdfast_d3_Link_Index holdfast_d5_Node k))
  (read (holdfast_d4_Link_Generation holdfast_d5_Node k)).
Definition item s := node (read (holdfast_d7_Node_Value (holdfast_d16_Slot_Item s)))
                         (unpack (holdfast_d17_Slot_Child s)).
Definition bytes s := encode node_layout (item s).

Theorem identity_test s k :
  resolves s k = true <-> live s = true /\ identity s = unpack k.
Proof.
  rewrite holdfast_d18_Resolves_ensures_0.
  unfold identity, unpack, pid, idx, gen. rewrite !byte_eq.
  change (holdfast_and) with andb. rewrite !andb_true_iff, !Nat.eqb_eq.
  split; [intuition congruence|]. intros [A B]. inversion B. auto.
Qed.

Definition active p s ep :=
  pid s = p_id p /\ live s = true /\
  nth_error (p_slots p) (idx s) = Some (SlotLive (gen s) (bytes s) (readers s) ep) /\
  pinned s = has_surviving_ref_for_slot (p_id p) (idx s) (p_refs p).

Definition free p s :=
  pid s = p_id p /\ live s = false /\ readers s = 0 /\ pinned s = false /\
  nth_error (p_slots p) (idx s) = Some (SlotFree (gen s)) /\
  has_surviving_ref_for_slot (p_id p) (idx s) (p_refs p) = false.

Lemma node_fits s : fits node_layout (bytes s) = true.
Proof.
  change ((true && ((value (item s) <=? 255) && ((h_pool (child (item s)) <=? 255) &&
    ((h_idx (child (item s)) <=? 255) && ((h_gen (child (item s)) <=? 255) && true))))) = true).
  rewrite !andb_true_iff. repeat split; apply Nat.leb_le; apply Nat.lt_succ_r; apply byte_bound.
Qed.

Lemma active_read p s ep : active p s ep ->
  resolve node_layout p (link (identity s)) = Some (item s).
Proof.
  intros [P [_ [N _]]]. unfold resolve, read_slot, identity.
  cbn [handle h_pool h_idx h_gen]. rewrite P, Nat.eqb_refl, N, Nat.eqb_refl, node_fits.
  apply round_trip.
Qed.

Theorem borrow_guard s k :
  holdfast_d40_Borrow s k = true <->
  (live s = true /\ identity s = unpack k) /\ readers s <> 255.
Proof.
  rewrite holdfast_d40_Borrow_ensures_0, byte_eq.
  change (negb (negb (resolves s k) || (readers s =? 255)) = true <->
          (live s = true /\ identity s = unpack k) /\ readers s <> 255).
  rewrite negb_true_iff, orb_false_iff, negb_false_iff, Nat.eqb_neq, identity_test. reflexivity.
Qed.

Theorem close_guard s k :
  holdfast_d45_Close s k = true <->
  (live s = true /\ identity s = unpack k) /\ readers s <> 0.
Proof.
  rewrite holdfast_d45_Close_ensures_0, byte_eq.
  change (negb (negb (resolves s k) || (readers s =? 0)) = true <->
          (live s = true /\ identity s = unpack k) /\ readers s <> 0).
  rewrite negb_true_iff, orb_false_iff, negb_false_iff, Nat.eqb_neq, identity_test. reflexivity.
Qed.

Theorem borrow_step p s ep k :
  active p s ep -> holdfast_d40_Borrow s k = true ->
  exists q, borrow_reader p (unpack k) = Some q /\
            active q (holdfast_d40_Borrow_post_slot s k) ep.
Proof.
  intros [P [L [N R]]] ok. rewrite (holdfast_d40_Borrow_ensures_2 _ _ ok).
  apply borrow_guard in ok as [[_ <-] limit].
  unfold borrow_reader, identity. cbn [h_pool h_idx h_gen].
  rewrite P, Nat.eqb_refl, N, Nat.eqb_refl. eexists. split; [reflexivity|].
  unfold active. split; [exact P|]. split; [exact L|]. split; [|exact R].
  change (nth_error (update_nth (idx s)
    (fun _ => SlotLive (gen s) (bytes s) (S (readers s)) ep) (p_slots p)) (idx s) =
    Some (SlotLive (gen s) (bytes s) (read (holdfast_int_wrap_add 0 (holdfast_d14_Slot_Readers s) one)) ep)).
  rewrite increment by exact limit. now rewrite (nth_error_update_nth_same _ _ _ _ _ N).
Qed.

Theorem close_step p s ep k :
  active p s ep -> holdfast_d45_Close s k = true ->
  exists q, end_reader p (unpack k) = Some q /\
            active q (holdfast_d45_Close_post_slot s k) ep.
Proof.
  intros [P [L [N R]]] ok. rewrite (holdfast_d45_Close_ensures_2 _ _ ok).
  apply close_guard in ok as [[_ <-] positive].
  pose proof (decrement (holdfast_d14_Slot_Readers s) positive) as prev.
  unfold end_reader, identity. cbn [h_pool h_idx h_gen].
  rewrite P, Nat.eqb_refl, N. fold (readers s) in prev.
  rewrite <- prev, Nat.eqb_refl. eexists. split; [reflexivity|].
  unfold active. split; [exact P|]. split; [exact L|]. split; [|exact R].
  cbn [p_slots]. now rewrite (nth_error_update_nth_same _ _ _ _ _ N).
Qed.

Theorem recycle_guard s k :
  holdfast_d35_Recycle s k = true <->
  ((live s = true /\ identity s = unpack k) /\ readers s = 0) /\
  pinned s = false /\ gen s <> 255.
Proof.
  rewrite holdfast_d35_Recycle_ensures_0. unfold holdfast_int_ne. rewrite !byte_eq.
  change (negb (negb (resolves s k) || negb (readers s =? 0) || pinned s || (gen s =? 255)) = true <->
    ((live s = true /\ identity s = unpack k) /\ readers s = 0) /\ pinned s = false /\ gen s <> 255).
  rewrite negb_true_iff, !orb_false_iff, !negb_false_iff, Nat.eqb_neq, Nat.eqb_eq, identity_test.
  tauto.
Qed.

Theorem recycle_step p s ep k :
  active p s ep -> holdfast_d35_Recycle s k = true ->
  exists r q, release_slot p (unpack k) = Some r /\ reclaim_slot r (idx s) = Some q /\
    free q (holdfast_d35_Recycle_post_slot s k) /\ expired (unpack k) q /\ (pool_wf p -> pool_wf q).
Proof.
  intros [P [L [N R]]] ok. rewrite (holdfast_d35_Recycle_ensures_2 _ _ ok).
  apply recycle_guard in ok as [[[_ <-] count] [pin limit]].
  unfold release_slot, identity. cbn [h_pool h_idx h_gen].
  rewrite P, Nat.eqb_refl, N, Nat.eqb_refl. do 2 eexists. split; [reflexivity|].
  unfold reclaim_slot. cbn [p_slots]. rewrite (nth_error_update_nth_same _ _ _ _ _ N).
  unfold slot_quiescent. cbn [p_id p_refs]. rewrite <- R, pin, count. cbn [Nat.eqb andb negb].
  split; [reflexivity|].
  assert (nth_error (update_nth (idx s) (fun _ => SlotFree (S (gen s)))
       (update_nth (idx s) (fun _ => SlotQuarantined (gen s) 0) (p_slots p))) (idx s)
       = Some (SlotFree (S (gen s)))) as F.
  { rewrite (nth_error_update_nth_same _ _ _ _ _ (nth_error_update_nth_same _ _ _ _ _ N)). reflexivity. }
  split.
  - unfold free. split; [exact P|]. split; [reflexivity|]. split; [exact count|]. split; [reflexivity|].
    split; [|exact (eq_trans (eq_sym R) pin)].
    assert (read (holdfast_int_wrap_add 0 (holdfast_d12_Slot_Generation s) one) = S (gen s))
      as G by (apply increment; exact limit).
    etransitivity; [exact F|]. rewrite <- G. reflexivity.
  - split.
    + right. split; [reflexivity|]. exists (SlotFree (S (gen s))). split; [exact F|apply Nat.lt_succ_diag_r].
    + unfold pool_wf. cbn [p_slots p_cap]. now rewrite !update_nth_length.
Qed.

Theorem allocation_step p s v :
  free p s -> find_free_slot_aux 0 (p_slots p) = Some (idx s, gen s) ->
  holdfast_d20_Initialize s v = true /\
  exists q, add_node p (read v) = Added (link (identity s)) q /\
            active q (holdfast_d20_Initialize_post_slot s v) (p_epoch p).
Proof.
  intros [P [L [count [pin [N R]]]]] first.
  assert (holdfast_d20_Initialize s v = true) as ok.
  { rewrite holdfast_d20_Initialize_ensures_0. unfold holdfast_int_ne. rewrite byte_eq.
    change (negb (live s || negb (readers s =? 0) || pinned s) = true).
    now rewrite L, count, pin. }
  split; [exact ok|]. pose proof (node_fits (holdfast_d20_Initialize_post_slot s v)) as fit.
  rewrite (holdfast_d20_Initialize_ensures_2 _ _ ok) in *.
  change (fits node_layout (encode node_layout (node (read v) (identity s))) = true) in fit.
  unfold add_node, add_with. rewrite first, <- P. cbn [handle]. fold (identity s). rewrite fit.
  eexists. split; [reflexivity|]. unfold active.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - cbn [p_slots]. change (idx (holdfast_d9_Slot_ctor _ _ _ _ _ _ _ _)) with (idx s).
    rewrite (nth_error_update_nth_same _ _ _ _ _ N). f_equal. f_equal. symmetry. exact count.
  - cbn [p_refs p_id]. rewrite <- P in R. exact (eq_trans pin (eq_sym R)).
Qed.

Theorem follow_step p s t ep et k output :
  active p s ep -> active p t et -> holdfast_d30_Follow s k t output = true ->
  follow p (link (unpack k)) = Some (item t) /\
  read (holdfast_d30_Follow_post_value s k t output) = value (item t).
Proof.
  intros A B ok. split; [|rewrite (holdfast_d30_Follow_ensures_2 _ _ _ _ ok); reflexivity].
  rewrite holdfast_d30_Follow_ensures_0 in ok.
  change holdfast_not with negb in ok. change holdfast_or with orb in ok.
  rewrite negb_true_iff, !orb_false_iff, !negb_false_iff, !identity_test in ok.
  destruct ok as [[[_ <-] _] [_ eq]].
  unfold follow. rewrite (active_read _ _ _ A). unfold child_link.
  change (resolve node_layout p (link (unpack (holdfast_d17_Slot_Child s))) = Some (item t)).
  rewrite <- eq. exact (active_read _ _ _ B).
Qed.

(* The compact client uses two fixed positions and a pin bit per slot.
   In this projection each bit stands for one outstanding reference. *)
Definition state s :=
  if live s then SlotLive (gen s) (bytes s) (readers s) 0 else SlotFree (gen s).
Definition pins s :=
  if pinned s then [mkSurvivingRef (pid s) (idx s) (gen s) 0] else [].
Definition arena a b := mkPool (pid a) 2 0 [state a; state b] (pins a ++ pins b).
Definition shape a b := pid a = pid b /\ idx a = 0 /\ idx b = 1.
Definition quiet s := readers s = 0 /\ pinned s = false.

Theorem reset_guard a b :
  holdfast_d50_Reset a b = true <->
  shape a b /\ pid a < 255 /\ quiet a /\ quiet b.
Proof.
  rewrite holdfast_d50_Reset_ensures_0. unfold holdfast_int_ne. rewrite !byte_eq.
  change (negb (negb (pid a =? pid b) || negb (idx a =? 0) || negb (idx b =? 1)
    || (pid a =? 255) || negb (readers a =? 0) || negb (readers b =? 0)
    || pinned a || pinned b) = true <-> shape a b /\ pid a < 255 /\ quiet a /\ quiet b).
  rewrite negb_true_iff, !orb_false_iff, !negb_false_iff, !Nat.eqb_eq, Nat.eqb_neq.
  assert (pid a < 256) by apply byte_bound. unfold shape, quiet. intuition lia.
Qed.

Definition fresh s :=
  holdfast_d9_Slot_ctor (holdfast_int_wrap_add 0 (holdfast_d10_Slot_Pool s) one)
    (holdfast_d11_Slot_Index s) zero false (holdfast_d14_Slot_Readers s)
    (pinned s) (holdfast_d16_Slot_Item s) (holdfast_d17_Slot_Child s).

Lemma fresh_fields s :
  pid s < 255 -> quiet s -> pid (fresh s) = S (pid s) /\
  idx (fresh s) = idx s /\ state (fresh s) = SlotFree 0 /\ pins (fresh s) = [].
Proof.
  intros limit [_ pin]. split.
  - apply increment. unfold pid in limit. lia.
  - split; [reflexivity|]. split; [reflexivity|]. unfold pins, fresh. rewrite pin. reflexivity.
Qed.

Lemma quiet_idle s : quiet s -> pins s = [] /\ idle (state s) = true.
Proof.
  intros [count pin]. unfold pins, state. rewrite pin, count. destruct (live s); auto.
Qed.

Theorem reset_step a b :
  holdfast_d50_Reset a b = true ->
  let x := holdfast_d50_Reset_post_first a b in
  let y := holdfast_d50_Reset_post_second a b in
  reset (arena a b) 2 = Some (arena x y) /\ shape x y /\
  free (arena x y) x /\ free (arena x y) y.
Proof.
  intro ok. cbv zeta.
  rewrite (holdfast_d50_Reset_ensures_3 _ _ ok), (holdfast_d50_Reset_ensures_4 _ _ ok).
  change (reset (arena a b) 2 = Some (arena (fresh a) (fresh b)) /\ shape (fresh a) (fresh b) /\
    free (arena (fresh a) (fresh b)) (fresh a) /\ free (arena (fresh a) (fresh b)) (fresh b)).
  apply reset_guard in ok as [[same [left right]] [limit [A B]]].
  destruct (fresh_fields _ limit A) as [P [I [S1 R]]].
  destruct (fresh_fields b ltac:(lia) B) as [Q [J [S2 T]]].
  assert (arena (fresh a) (fresh b) = init_pool (S (pid a)) 2) as next.
  { unfold arena. rewrite P, S1, S2, R, T. reflexivity. }
  rewrite next. split.
  - apply reset_exact. destruct (quiet_idle _ A) as [u v], (quiet_idle _ B) as [w z].
    cbn [arena p_slots p_refs p_id]. rewrite u, w. repeat split; try assumption.
    intros s [<-|[<-|[]]]; assumption.
  - split; [unfold shape; lia|].
    destruct A as [ca pa], B as [cb pb].
    unfold free. rewrite P, Q, I, J, left, right, same.
    repeat split; auto.
Qed.

Theorem redirect_step p s t ep et root target :
  active p s ep -> active p t et -> holdfast_d25_SetChild s root t target = true ->
  exists q, set_child p (link (unpack root)) (link (unpack target)) = Some q /\
    active q (holdfast_d25_SetChild_post_slot s root t target) ep /\ active q t et.
Proof.
  intros A B ok. rewrite (holdfast_d25_SetChild_ensures_2 _ _ _ _ ok).
  rewrite holdfast_d25_SetChild_ensures_0 in ok. unfold holdfast_int_ne in ok.
  rewrite !byte_eq in ok.
  change (negb (negb (resolves s root) || negb (readers s =? 0) || pinned s ||
    negb (pid s =? pid t) || (idx s =? idx t) || negb (resolves t target)) = true) in ok.
  rewrite negb_true_iff, !orb_false_iff, !negb_false_iff, !identity_test,
    !Nat.eqb_eq, Nat.eqb_neq in ok.
  destruct ok as [[[[[[_ <-] count] pin] _] different] [_ child_id]].
  rewrite <- child_id. unfold set_child. rewrite (active_read _ _ _ A), (active_read _ _ _ B).
  destruct A as [P [L [N R]]], B as [Q [M [O T]]].
  set (after := holdfast_d9_Slot_ctor _ _ _ _ _ _ _ target).
  assert (bytes after = encode node_layout (node (value (item s)) (identity t))) as E.
  { unfold bytes, item, after. change (encode node_layout (node (value (item s)) (unpack target)) =
      encode node_layout (node (value (item s)) (identity t))).
    now rewrite child_id. }
  unfold replace. cbn [handle]. rewrite <- E, node_fits.
  unfold step_pool, check_live_handle, identity. cbn [h_pool h_idx h_gen].
  rewrite P, Nat.eqb_refl, N, Nat.eqb_refl.
  assert (slot_quiescent p (idx s) (readers s) = true) as quiet_s.
  { unfold slot_quiescent. now rewrite count, <- R, pin. }
  cbn [negb]. rewrite quiet_s. eexists. split; [reflexivity|].
  split.
  - split; [exact P|]. split; [exact L|]. split; [|exact R].
    cbn [p_slots]. change (idx after) with (idx s).
    now rewrite (nth_error_update_nth_same _ _ _ _ _ N).
  - split; [exact Q|]. split; [exact M|]. split; [|exact T].
    cbn [p_slots]. now rewrite nth_error_update_nth_other.
Qed.

Theorem stale_close p q s ep k :
  pool_wf p -> expired (unpack k) p -> history p q -> active q s ep ->
  resolves s k = false /\ holdfast_d45_Close s k = false /\
  holdfast_d45_Close_post_slot s k = s.
Proof.
  intros wf old H A.
  pose proof (no_resurrection node_layout (link (unpack k)) p q H wf old) as [read_none _].
  assert (resolves s k = false) as invalid.
  { destruct (resolves s k) eqn:test; [|reflexivity].
    apply identity_test in test as [_ eq]. rewrite <- eq, (active_read _ _ _ A) in read_none.
    discriminate. }
  split; [exact invalid|].
  assert (holdfast_d45_Close s k = false) as refuse.
  { rewrite holdfast_d45_Close_ensures_0, invalid. reflexivity. }
  split; [exact refuse|]. apply holdfast_d45_Close_ensures_1. rewrite refuse. reflexivity.
Qed.
