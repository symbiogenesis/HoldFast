(* SPDX-License-Identifier: Apache-2.0 *)
(* Maintain every row of the [service](native_service_queue.v) between calls. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import native_stage0_ir emitted_service native_service native_service_guards
               native_service_copy native_service_execution native_service_queue.
Import NativeStage0IR ListNotations NativeService NativeGuards ServiceCopy
       ServiceExecution ServiceQueue.
Local Open Scope nat_scope.

Module ServiceHistory.

Definition rows (m : nat -> N) b := map m (seq b 1024).

Lemma row_byte m b i : (i < 1024)%N ->
  C.scan_meta_byte (rows m b) i = m (b + N.to_nat i).
Proof.
  intro bound. unfold C.scan_meta_byte, rows.
  rewrite (nth_indep _ _ (m b)) by (rewrite length_map, length_seq; lia).
  now rewrite map_nth, seq_nth by lia.
Qed.

Lemma metadata st b : represents st b (rows (st_mem st) b).
Proof. intros i lt. symmetry. now apply row_byte. Qed.

Definition field (m : nat -> N) b off :=
  (m (b + N.to_nat off), m (b + N.to_nat (off + 1)),
   m (b + N.to_nat (off + 2)), m (b + N.to_nat (off + 3))).

Definition little v :=
  (v mod 256, N.shiftr v 8 mod 256, N.shiftr v 16 mod 256, N.shiftr v 24 mod 256)%N.

Lemma four (a b c d e f g h : N) :
  (a,b,c,d) = (e,f,g,h) -> a=e /\ b=f /\ c=g /\ d=h.
Proof. intros E. injection E as A B C0 D. auto. Qed.

Lemma unpack m b off v :
  (off <= 1020)%N -> (v < 2^32)%N -> field m b off = little v ->
  C.scan_read_u32 (rows m b) off = v.
Proof.
  intros H V. unfold field, little. intros E. apply four in E as [A [B [D F]]].
  unfold C.scan_read_u32. rewrite !row_byte by lia.
  rewrite A,B,D,F. apply packed_word. assumption.
Qed.

Definition at_slot (m : nat -> N) b s idx item :=
  let off := (idx * 16)%N in
  let code := m (b + N.to_nat (off + 12)) in
  match item with
  | None => code = 0%N
  | Some x =>
    code = 3%N /\ m (b + N.to_nat (off + 13)) = 0%N /\
    field m b off = little (C.it_id x) /\
    field m b (off+4)%N = little (C.it_op x) /\
    field m b (off+8)%N = little (N.of_nat (length (C.it_bytes x))) /\
    (C.it_id x < 2^32)%N /\ (C.it_op x < C.OPERATION_COUNT)%N /\
    (N.of_nat (length (C.it_bytes x)) <= C.payload_limit (C.it_op x))%N /\
    contents m (s + N.to_nat (idx * 4096)) (C.it_bytes x)
  end.

Definition index c i := C.slot_index (c + N.of_nat i).

Definition invariant m b s r :=
  C.ring_wf r /\
  (forall i, i < 64 ->
    at_slot m b s (index (C.rg_cons r) i) (nth_error (C.rg_queue r) i)).

Lemma live m b s pos item :
  at_slot m b s (C.slot_index pos) (Some item) ->
  C.live_row_represents (rows m b) pos item.
Proof.
  intros [tag [_ [id [_ [_ [bounded _]]]]]].
  unfold C.live_row_represents. cbv zeta. fold (C.slot_index pos). fold (slot pos).
  pose proof (slot_bound pos).
  unfold field, little in id. apply four in id as [A [B [D F]]].
  rewrite !row_byte by lia. unfold slot. rewrite tag, A, B, D, F.
  assert (byte : forall x, (x mod 256 < 256)%N) by (intro; apply N.mod_lt; discriminate).
  split; [split; discriminate|]. do 4 (split; [apply byte|]).
  pose proof (packed_word _ bounded) as P. unfold packed in P.
  rewrite N.lor_assoc in P.
  rewrite (C.lor_shifted_byte _ _ 8) in P by apply byte.
  pose proof (byte (C.it_id item)). pose proof (byte (N.shiftr (C.it_id item) 8)).
  pose proof (byte (N.shiftr (C.it_id item) 16)).
  rewrite (C.lor_shifted_byte _ _ 16) in P by
    (change (2^8)%N with 256%N; change (2^16)%N with 65536%N; lia).
  rewrite (C.lor_shifted_byte _ _ 24) in P by
    (change (2^8)%N with 256%N; change (2^16)%N with 65536%N; change (2^24)%N with 16777216%N; lia).
  change (2^8)%N with 256%N in P. change (2^16)%N with 65536%N in P.
  change (2^24)%N with 16777216%N in P. lia.
Qed.

Lemma live_rows m b s c q :
  (forall i, i < length q -> at_slot m b s (index c i) (nth_error q i)) ->
  C.live_rows_represent (rows m b) c q.
Proof.
  revert c. induction q as [|x xs IH]; intros c all; [exact I|].
  split.
  - specialize (all 0 ltac:(cbn; lia)). unfold index in all.
    rewrite N.add_0_r in all. exact (live _ _ _ _ _ all).
  - apply IH. intros i lt. specialize (all (S i) ltac:(cbn; lia)).
    unfold index in *. replace (c + 1 + N.of_nat i)%N with (c + N.of_nat (S i))%N by lia.
    exact all.
Qed.

Lemma produce p c k :
  (p < C.INDEX_SPAN)%N -> (c < C.INDEX_SPAN)%N ->
  k = C.ring_occupancy p c -> p = ((c+k) mod C.INDEX_SPAN)%N.
Proof.
  intros P D ->. unfold C.ring_occupancy.
  rewrite N.Div0.add_mod_idemp_r.
  replace (c + (p + C.INDEX_SPAN - c))%N with (p + 1 * C.INDEX_SPAN)%N by lia.
  rewrite N.Div0.mod_add. symmetry. now apply N.mod_small.
Qed.

Lemma producer_index r : C.ring_wf r ->
  C.slot_index (C.rg_prod r) = index (C.rg_cons r) (length (C.rg_queue r)).
Proof.
  intros [P [D [K _]]]. rewrite (produce _ _ _ P D K).
  unfold index, C.slot_index. change C.INDEX_SPAN with (4*C.CAPACITY)%N.
  apply C.mod_multiple_low. discriminate.
Qed.

Theorem reconstruct m b s r : invariant m b s r ->
  let meta := rows m b in
  C.live_id_metadata_represents r meta /\ tail_free meta r /\
  head_ready meta r /\ idle_head meta r.
Proof.
  intros [wf all]. cbv zeta.
  pose proof wf as [P [D [K [cap unique]]]].
  unfold C.CAPACITY in cap. split.
  - split; [unfold rows; rewrite length_map,length_seq; lia|].
    apply live_rows with (s:=s). intros i lt. apply all. lia.
  - split.
    + intro room. unfold C.CAPACITY in room.
      specialize (all (length (C.rg_queue r)) ltac:(lia)).
      rewrite (proj2 (nth_error_None _ _) (Nat.le_refl _)) in all.
      unfold state_at. rewrite row_byte by (pose proof (slot_bound (C.rg_prod r)); lia).
      unfold slot. rewrite (producer_index r wf), all. reflexivity.
    + specialize (all 0 ltac:(lia)). unfold index in all. rewrite N.add_0_r in all.
      unfold head_ready, idle_head. destruct (C.rg_queue r) as [|x rest]; [auto|].
      destruct all as [tag [readers [id [op [len [limit [_ [sz _]]]]]]]].
      pose proof (limit_bound (C.it_op x)). pose proof (slot_bound (C.rg_cons r)).
      unfold state_at, length_at. rewrite !row_byte by lia. unfold slot.
      split; [|exact readers]. split; [exact tag|]. split; [|unfold C.MAX_PAYLOAD; lia].
      eapply unpack; [unfold slot in *; lia|change (2^32)%N with 4294967296%N; lia|exact len].
Qed.

Lemma slot_distinct c i j : i < 64 -> j < 64 -> i <> j -> index c i <> index c j.
Proof.
  unfold index, C.slot_index, C.CAPACITY. intros I J diff eq.
  pose proof (N.div_mod (c+N.of_nat i) 64 ltac:(discriminate)).
  pose proof (N.div_mod (c+N.of_nat j) 64 ltac:(discriminate)). lia.
Qed.

Lemma next_index c i :
  index ((c+1) mod C.INDEX_SPAN) i = index c (S i).
Proof.
  unfold index, C.slot_index. change C.INDEX_SPAN with (4*C.CAPACITY)%N.
  rewrite <- (N.Div0.add_mod_idemp_l ((c+1) mod (4*C.CAPACITY))).
  rewrite C.mod_multiple_low by discriminate. rewrite N.Div0.add_mod_idemp_l.
  replace (c + 1 + N.of_nat i)%N with (c + N.of_nat (S i))%N by lia. reflexivity.
Qed.

Lemma advance c k :
  (((c+k) mod C.INDEX_SPAN + 1) mod C.INDEX_SPAN =
   (c+(k+1)) mod C.INDEX_SPAN)%N.
Proof. now rewrite N.Div0.add_mod_idemp_l, N.add_assoc. Qed.

Lemma append_unique (xs : list N) x :
  NoDup xs -> ~ In x xs -> NoDup (xs ++ [x]).
Proof.
  induction 1 as [|y ys fresh _ IH]; intro no.
  - repeat constructor. auto.
  - constructor.
    + rewrite in_app_iff. cbn in *. intuition.
    + apply IH. cbn in no. intuition.
Qed.

Definition enqueue r x := C.mkRing (C.rg_gen r) ((C.rg_prod r + 1) mod C.INDEX_SPAN)
  (C.rg_cons r) (C.rg_queue r ++ [x]).
Definition dequeue r xs := C.mkRing (C.rg_gen r) (C.rg_prod r)
  ((C.rg_cons r + 1) mod C.INDEX_SPAN) xs.

Lemma enqueue_wf r x :
  C.ring_wf r -> length (C.rg_queue r) < 64 ->
  ~In (C.it_id x) (map C.it_id (C.rg_queue r)) -> C.ring_wf (enqueue r x).
Proof.
  intros [P [D [K [cap unique]]]] room fresh.
  unfold C.ring_wf, enqueue. cbn [C.rg_prod C.rg_cons C.rg_queue].
  split; [apply N.mod_lt; discriminate|]. split; [exact D|].
  rewrite length_app, map_app. cbn [length map].
  rewrite (produce _ _ _ P D K), advance, C.occupancy_wrap_exact by (unfold C.CAPACITY; lia).
  split; [lia|]. split; [unfold C.CAPACITY; lia|]. now apply append_unique.
Qed.

Lemma dequeue_wf r x xs :
  C.ring_wf r -> C.rg_queue r = x::xs -> C.ring_wf (dequeue r xs).
Proof.
  intros [P [D [K [cap unique]]]] q.
  rewrite q in K, unique. cbn [length map] in K, unique.
  unfold C.ring_wf, dequeue. cbn [C.rg_prod C.rg_cons C.rg_queue].
  assert (next : ((C.rg_cons r + 1) mod C.INDEX_SPAN < C.INDEX_SPAN)%N)
    by (apply N.mod_lt; discriminate).
  split; [exact P|]. split; [exact next|].
  assert (pos : C.rg_prod r =
    (((C.rg_cons r+1) mod C.INDEX_SPAN + N.of_nat (length xs)) mod C.INDEX_SPAN)%N).
  { rewrite N.Div0.add_mod_idemp_l, (produce _ _ _ P D K).
    replace (C.rg_cons r + 1 + N.of_nat (length xs))%N
      with (C.rg_cons r + N.of_nat (S (length xs)))%N by lia. reflexivity. }
  rewrite pos, C.occupancy_wrap_exact by lia.
  split; [reflexivity|]. split; [lia|]. now inversion unique.
Qed.

Definition untouched (m t : nat -> N) b s idx :=
  (forall k, b + N.to_nat (idx*16) <= k < b + N.to_nat (idx*16) + 14 -> t k = m k) /\
  (forall k, s + N.to_nat (idx*4096) <= k < s + N.to_nat (idx*4096) + 4096 -> t k = m k).

Lemma framed m t b s idx item :
  untouched m t b s idx -> at_slot m b s idx item -> at_slot t b s idx item.
Proof.
  intros [meta payload]. destruct item as [x|]; unfold at_slot, field; cbv zeta.
  - repeat rewrite meta by lia.
    intros [tag [readers [id [op [len [limit [valid [sz data]]]]]]]].
    repeat split; try assumption.
    intros i lt. rewrite payload by (pose proof (limit_bound (C.it_op x)); lia).
    now apply data.
  - now rewrite meta by lia.
Qed.

Lemma enqueue_preserves m t b s r x :
  invariant m b s r -> length (C.rg_queue r) < 64 ->
  ~In (C.it_id x) (map C.it_id (C.rg_queue r)) ->
  at_slot t b s (C.slot_index (C.rg_prod r)) (Some x) ->
  (forall idx, (idx < 64)%N -> idx <> C.slot_index (C.rg_prod r) -> untouched m t b s idx) ->
  invariant t b s (enqueue r x).
Proof.
  intros [wf all] room fresh inserted other. split; [now apply enqueue_wf|].
  cbn [enqueue C.rg_cons C.rg_queue]. intros i lt.
  rewrite (producer_index r wf) in inserted, other.
  destruct (Nat.eq_dec i (length (C.rg_queue r))) as [->|ne].
  - rewrite nth_error_app2, Nat.sub_diag by lia. exact inserted.
  - apply (framed m).
    + apply other; [apply N.mod_lt; discriminate|now apply slot_distinct].
    + specialize (all i lt). destruct (Nat.lt_ge_cases i (length (C.rg_queue r))).
      * now rewrite nth_error_app1 by lia.
      * rewrite (proj2 (nth_error_None (C.rg_queue r ++ [x]) i) ltac:(rewrite length_app; cbn; lia)).
        now rewrite (proj2 (nth_error_None (C.rg_queue r) i) ltac:(lia)) in all.
Qed.

Lemma dequeue_preserves m t b s r x xs :
  invariant m b s r -> C.rg_queue r = x :: xs ->
  at_slot t b s (C.slot_index (C.rg_cons r)) None ->
  (forall idx, (idx < 64)%N -> idx <> C.slot_index (C.rg_cons r) -> untouched m t b s idx) ->
  invariant t b s (dequeue r xs).
Proof.
  intros [wf all] q cleared other. split; [now apply dequeue_wf with (x:=x)|].
  cbn [dequeue C.rg_cons C.rg_queue]. intros i lt. rewrite next_index.
  destruct (Nat.eq_dec i 63) as [->|ne].
  - pose proof wf as [_ [_ [K [cap _]]]]. unfold C.CAPACITY in cap.
    rewrite q in K. cbn [length] in K.
    rewrite (proj2 (nth_error_None xs 63) ltac:(lia)).
    unfold index, C.slot_index. change (N.of_nat 64) with (1*C.CAPACITY)%N.
    now rewrite N.Div0.mod_add.
  - apply (framed m).
    + apply other; [apply N.mod_lt; discriminate|].
      pose proof (slot_distinct (C.rg_cons r) (S i) 0 ltac:(lia) ltac:(lia) ltac:(lia)) as distinct.
      unfold index in *. now rewrite N.add_0_r in distinct.
    + specialize (all (S i) ltac:(lia)). rewrite q in all. exact all.
Qed.

Lemma put_field m b off v : field (put m b off v) b off = little v.
Proof.
  unfold field, put, upd_mem.
  rewrite !N.add_0_r.
  repeat match goal with
  | |- context [Nat.eqb ?x ?x] => rewrite (Nat.eqb_refl x)
  | |- context [Nat.eqb ?x ?y] => rewrite (proj2 (Nat.eqb_neq x y) ltac:(lia))
  end. reflexivity.
Qed.

Lemma put_outside m b off v k :
  k < b + N.to_nat off \/ b + N.to_nat off + 4 <= k -> put m b off v k = m k.
Proof.
  intro H. unfold put, upd_mem.
  repeat match goal with |- context [Nat.eqb k ?a] => rewrite (proj2 (Nat.eqb_neq k a) ltac:(lia)) end.
  reflexivity.
Qed.

Lemma mark_outside m b off state k :
  k < b + N.to_nat off + 12 \/ b + N.to_nat off + 14 <= k -> mark m b off state k = m k.
Proof.
  intro H. unfold mark, upd_mem.
  repeat match goal with |- context [Nat.eqb k ?a] => rewrite (proj2 (Nat.eqb_neq k a) ltac:(lia)) end.
  reflexivity.
Qed.

Lemma record_outside m b off id op n state k :
  k < b + N.to_nat off \/ b + N.to_nat off + 14 <= k ->
  record_bytes m b off id op n state k = m k.
Proof. intro H. unfold record_bytes. rewrite mark_outside, !put_outside by lia. reflexivity. Qed.

Lemma mark_values m b off tag :
  mark m b off tag (b + N.to_nat (off + 12)) = tag /\
  mark m b off tag (b + N.to_nat (off + 13)) = 0%N.
Proof.
  unfold mark, upd_mem. rewrite !Nat.eqb_refl.
  rewrite (proj2 (Nat.eqb_neq (b + N.to_nat (off+12)) (b + N.to_nat (off+13))) ltac:(lia)).
  auto.
Qed.

Lemma record_fields m b off id op n state :
  let t := record_bytes m b off id op n state in
  field t b off = little id /\ field t b (off+4)%N = little op /\ field t b (off+8)%N = little n.
Proof.
  unfold record_bytes, field. cbv zeta.
  rewrite !mark_outside by lia.
  split.
  - rewrite !(put_outside _ _ (off+8)%N), !(put_outside _ _ (off+4)%N) by lia.
    apply put_field.
  - split; [rewrite !(put_outside _ _ (off+8)%N) by lia|]; apply put_field.
Qed.

Local Opaque service_out.

Theorem submit_preserves st r meta stage src gen req op ext n sig bytes :
  invariant (st_mem st) (base meta) (base stage) r ->
  layout meta stage src -> wr stage = true -> (req < 2^32)%N ->
  size src = length bytes -> contents (st_mem st) (base src) bytes ->
  let '(ok, r', signal) := C.submit_step r gen req op (model src bytes) ext n sig in
  exists t,
    service_out (160 + if ok then N.to_nat n else 0) service_Submit st
      (sender (C.rg_gen r) (C.rg_prod r) (C.rg_cons r) meta stage src gen req op ext n sig) [11] =
    verdict ok r' [signal] t st /\ invariant t (base meta) (base stage) r' /\
    contents t (base src) bytes.
Proof.
  intros inv area writable0 id len source.
  pose proof (proj1 inv) as wf.
  destruct (reconstruct _ _ _ _ inv) as [repr [free _]].
  pose proof (submit_agrees r _ meta stage src gen req op ext n bytes wf repr free area writable0) as same.
  unfold C.submit_step, C.submit_with_limit.
  destruct (C.can_submit_with_limit _ _ _ _ _ _ _ _) eqn:permit.
  2: { exists (st_mem st). split; [|auto]. cbn [Nat.add].
       exact (submit_refused st _ _ _ _ meta stage src gen req op ext n sig
         (fun _ => metadata _ _) same). }
  destruct (submit_success st _ _ _ _ meta stage src gen req op ext n sig (metadata _ _) same)
    as [m [[copy frame] run]].
  exists (record_bytes m (base meta) (slot (C.rg_prod r)) req op n 3).
  split; [exact run|].
  destruct area as [_ [_ [M [_ [S0 [SM [CM CS]]]]]]].
  apply separated_buffers in SM,CM,CS. unfold width in S0.
  unfold C.can_submit_with_limit in permit. rewrite !Bool.andb_true_iff in permit.
  destruct permit as [[[[[[[_ valid] _] limit] _] bound] room] fresh].
  apply N.ltb_lt in valid,room. apply N.leb_le in limit,bound.
  apply Bool.negb_true_iff in fresh.
  cbn [model C.vw_len] in bound. unfold width in bound.
  pose proof (limit_bound op). pose proof (stage_bound (C.rg_prod r)).
  pose proof (slot_bound (C.rg_prod r)).
  pose proof wf as [_ [_ [count _]]]. unfold C.CAPACITY in room.
  split.
  - apply (enqueue_preserves (st_mem st) _ _ _ r _ inv); [lia| | |].
    + intro duplicate. apply C.has_live_id_spec in duplicate. cbn [C.it_id] in duplicate. congruence.
    + cbn [at_slot C.it_bytes C.it_id C.it_op]. fold (slot (C.rg_prod r)).
      cbn [C.vw_bytes model]. rewrite length_firstn. rewrite Nat.min_l by lia. rewrite N2Nat.id.
      destruct (record_fields m (base meta) (slot (C.rg_prod r)) req op n 3) as [A [B D]].
      split; [unfold record_bytes; apply mark_values|].
      split; [unfold record_bytes; apply mark_values|].
      repeat split; try assumption. intros i lt. rewrite length_firstn in lt.
      rewrite record_frame by lia. unfold stage_at in copy.
      rewrite copy by lia. rewrite mark_frame by lia.
      rewrite prefix_at by lia. apply source. lia.
    + intros idx small diff. unfold stage_at in frame. unfold slot in *.
      split; intros k K; rewrite record_outside, frame, mark_outside by lia; reflexivity.
  - intros i lt. unfold stage_at in frame.
    rewrite record_frame, frame, mark_frame by lia. now apply source.
Qed.

Theorem take_preserves st r meta stage dst cap n req bytes :
  invariant (st_mem st) (base meta) (base stage) r ->
  layout meta stage dst ->
  size dst = length bytes -> contents (st_mem st) (base dst) bytes ->
  let '(ok, r', dst', len', req') := C.take_step r (model dst bytes) cap n req in
  exists t,
    service_out (160 + if ok then N.to_nat len' else 0) service_Take st
      (receiver (C.rg_gen r) (C.rg_prod r) (C.rg_cons r) meta stage dst cap n req) [7;8] =
    verdict ok r' [len';req'] t st /\ invariant t (base meta) (base stage) r' /\
    contents t (base dst) (C.vw_bytes dst').
Proof.
  intros inv area extent old.
  pose proof (proj1 inv) as wf.
  destruct (reconstruct _ _ _ _ inv) as [_ [_ [ready idle]]].
  pose proof (take_agrees _ r cap dst stage meta bytes n req wf ready idle area) as same.
  unfold C.take_step, head_ready in *.
  destruct (C.rg_queue r) as [|x rest] eqn:q.
  - exists (st_mem st). split; [|auto]. cbn [Nat.add].
    exact (take_refused st _ _ _ _ meta stage dst cap n req (fun _ => metadata _ _) same).
  - destruct (_ && _ && _ && _)%bool eqn:valid.
    2: { exists (st_mem st). split; [|auto]. cbn [Nat.add].
         exact (take_refused st _ _ _ _ meta stage dst cap n req (fun _ => metadata _ _) same). }
    pose proof (proj2 inv 0 ltac:(lia)) as head.
    unfold index in head. rewrite N.add_0_r, q in head.
    destruct head as [_ [_ [id [_ [_ [bounded [_ [_ input]]]]]]]].
    assert (identity : C.scan_read_u32 (rows (st_mem st) (base meta)) (slot (C.rg_cons r)) = C.it_id x).
    { apply unpack; [pose proof (slot_bound (C.rg_cons r)); lia|exact bounded|exact id]. }
    destruct (take_success st _ (C.rg_gen r) _ _ meta stage dst cap n req (metadata _ _) same)
      as [m [[copy frame] run]].
    destruct ready as [_ [len limit]]. rewrite len, identity in run. rewrite len, Nat2N.id in copy, frame.
    exists (record_bytes m (base meta) (slot (C.rg_cons r)) 0 0 0 0).
    split; [exact run|].
    apply Bool.andb_true_iff in valid as [_ fits]. apply N.leb_le in fits.
    cbn [model C.vw_len] in fits. unfold width in fits.
    destruct area as [_ [_ [M [_ [S0 [SM [DM DS]]]]]]].
    apply separated_buffers in SM,DM,DS. unfold width in S0.
    pose proof (slot_bound (C.rg_cons r)).
    split.
    + apply (dequeue_preserves (st_mem st) _ _ _ r x _ inv q).
      * unfold at_slot, record_bytes. apply mark_values.
      * intros idx small diff. unfold slot in *.
        split; intros k K; rewrite record_outside, frame by lia; reflexivity.
    + cbn [C.vw_bytes model]. intros i lt. rewrite length_app, length_skipn in lt.
      rewrite record_frame by lia.
      destruct (Nat.lt_ge_cases i (length (C.it_bytes x))) as [inside|after].
      * rewrite app_nth1, copy by lia. apply input. lia.
      * rewrite app_nth2, frame by lia. rewrite suffix_at.
        replace (length (C.it_bytes x) + (i - length (C.it_bytes x))) with i by lia.
        apply old. lia.
Qed.

Theorem empty_ring m b s gen c :
  (c < C.INDEX_SPAN)%N ->
  (forall idx, (idx < 64)%N -> m (b + N.to_nat (idx*16+12)) = 0%N) ->
  invariant m b s (C.mkRing gen c c []).
Proof.
  intros bound cleared. split.
  - assert (empty : C.ring_occupancy c c = 0%N).
    { pose proof (C.occupancy_wrap_exact c 0 bound ltac:(discriminate)) as empty.
      rewrite N.add_0_r, N.mod_small in empty by exact bound. exact empty. }
    unfold C.ring_wf. cbn [C.rg_prod C.rg_cons C.rg_queue]. rewrite empty.
    repeat split; try assumption; try discriminate. constructor.
  - intros i lt. cbn [C.rg_queue C.rg_cons]. rewrite (proj2 (nth_error_None (@nil C.StagedItem) i) ltac:(cbn; lia)).
    apply cleared. apply N.mod_lt. discriminate.
Qed.

(* The caller can replace an entire input or destination between calls.
   No layout condition relates the client buffers of different calls. *)
Definition fill (m : nat -> N) a bytes k :=
  if (Nat.leb (base a) k && Nat.ltb k (base a + size a))%bool
  then nth (k - base a) bytes 0%N else m k.

Lemma prepare m meta stage a bytes r :
  invariant m (base meta) (base stage) r -> layout meta stage a -> size a = length bytes ->
  invariant (fill m a bytes) (base meta) (base stage) r /\
  contents (fill m a bytes) (base a) bytes.
Proof.
  intros [wf all] [_ [_ [M [_ [S0 [_ [AM AS]]]]]]] len.
  apply separated_buffers in AM, AS. unfold width in S0.
  split.
  - split; [exact wf|]. intros i lt.
    apply (framed m); [|now apply all].
    assert (bound : (index (C.rg_cons r) i < 64)%N) by (apply N.mod_lt; discriminate).
    split; intros k K; unfold fill;
      destruct (_ && _)%bool eqn:inside; try reflexivity;
      apply Bool.andb_true_iff in inside as [lower upper];
      apply Nat.leb_le in lower; apply Nat.ltb_lt in upper; lia.
  - intros i lt. unfold fill.
    rewrite (proj2 (Nat.leb_le _ _) (Nat.le_add_r _ _)).
    rewrite (proj2 (Nat.ltb_lt (base a + i) (base a + size a)) ltac:(lia)).
    now replace (base a + i - base a) with i by lia.
Qed.

Inductive request :=
| Init (gen : N)
| Submit (src : Buffer) (bytes : list N) (gen id op extent n signal : N)
| Take (dst : Buffer) (bytes : list N) (capacity n id : N).

Definition valid meta stage call :=
  match call with
  | Init _ => True
  | Submit src bytes _ id _ _ _ _ =>
    layout meta stage src /\ size src = length bytes /\ wr stage = true /\ (id < 2^32)%N
  | Take dst bytes _ _ _ => layout meta stage dst /\ size dst = length bytes
  end.

Record reply := result {
  accepted : bool;
  updated : C.RingState;
  outputs : list N;
  returned_bytes : list N
}.

Definition step r call :=
  match call with
  | Init gen =>
    let '(ok, next) := C.init_generation r gen in result ok next [] []
  | Submit src bytes gen id op extent n signal =>
    let '(ok, next, out) := C.submit_step r gen id op (model src bytes) extent n signal in
    result ok next [out] bytes
  | Take dst bytes cap n id =>
    let '(ok, next, changed, len, req) := C.take_step r (model dst bytes) cap n id in
    result ok next [len;req] (C.vw_bytes changed)
  end.

Definition load st m := mkState m (st_regs st) (st_slots st) (st_loans st).

Definition observed meta stage st r call answer t :=
  let expected := verdict (accepted answer) (updated answer) (outputs answer) t st in
  let depth n := 160 + if accepted answer then N.to_nat n else 0 in
  match call with
  | Init gen => generation_run st r gen = expected /\ returned_bytes answer = []
  | Submit src bytes gen id op ext n sig =>
    service_out (depth n) service_Submit (load st (fill (st_mem st) src bytes))
      (sender (C.rg_gen r) (C.rg_prod r) (C.rg_cons r) meta stage src gen id op ext n sig) [11] =
    expected /\ contents t (base src) (returned_bytes answer)
  | Take dst bytes cap n id =>
    service_out (depth (hd 0%N (outputs answer))) service_Take (load st (fill (st_mem st) dst bytes))
      (receiver (C.rg_gen r) (C.rg_prod r) (C.rg_cons r) meta stage dst cap n id) [7;8] =
    expected /\ contents t (base dst) (returned_bytes answer)
  end.

Lemma service_step meta stage st r call :
  invariant (st_mem st) (base meta) (base stage) r -> valid meta stage call ->
  exists t, observed meta stage st r call (step r call) t /\
    invariant t (base meta) (base stage) (updated (step r call)).
Proof.
  intros inv. destruct call as [gen|src bytes gen id op ext n sig|dst bytes cap n id].
  - intros _. exists (st_mem st).
    pose proof (generation_execution st r gen (proj1 (proj2 (proj1 inv)))) as run.
    unfold step, C.init_generation in *. destruct (_ || _)%bool;
      split; [split; [exact run|reflexivity]|exact inv|split; [exact run|reflexivity]|exact inv].
  - intros [area [len [writable0 bound]]].
    destruct (prepare _ _ _ _ _ _ inv area len) as [kept supplied].
    pose proof (submit_preserves (load st (fill (st_mem st) src bytes))
      r meta stage src gen id op ext n sig bytes kept area writable0 bound len supplied) as call.
    unfold step. destruct (C.submit_step _ _ _ _ _ _ _ _) as [[ok next] signal].
    destruct call as [t [run [after data]]].
    exists t. split; [split; [exact run|exact data]|exact after].
  - intros [area len]. destruct (prepare _ _ _ _ _ _ inv area len) as [kept supplied].
    pose proof (take_preserves (load st (fill (st_mem st) dst bytes))
      r meta stage dst cap n id bytes kept area len supplied) as call.
    unfold step. destruct (C.take_step _ _ _ _ _) as [[[[ok next] out] count] request_id].
    destruct call as [t [run [after data]]].
    exists t. split; [split; [exact run|exact data]|exact after].
Qed.

(* Read the logical queue from memory, using only the three ring registers. *)
Definition read_item (m : nat -> N) b s idx :=
  let off := (idx * 16)%N in
  let field_at := C.scan_read_u32 (rows m b) in
  C.mkItem (field_at off) (field_at (off + 4)%N)
    (map m (seq (s + N.to_nat (idx * 4096)) (N.to_nat (field_at (off + 8)%N)))).

Definition project_ring (m : nat -> N) b s g p c :=
  C.mkRing g p c
    (map (fun i => read_item m b s (index c i)) (seq 0 (N.to_nat (C.ring_occupancy p c)))).

Lemma read_staged m a bytes :
  contents m a bytes -> map m (seq a (length bytes)) = bytes.
Proof.
  revert a. induction bytes as [|x xs IH]; intros a stored; [reflexivity|].
  cbn [length seq map]. f_equal.
  - specialize (stored 0 ltac:(cbn; lia)). now rewrite Nat.add_0_r in stored.
  - apply IH. intros i lt. specialize (stored (S i) ltac:(cbn; lia)).
    replace (S a + i) with (a + S i) by lia. exact stored.
Qed.

Lemma read_slot m b s idx x :
  (idx < 64)%N -> at_slot m b s idx (Some x) -> read_item m b s idx = x.
Proof.
  intros bound [_ [_ [id [op [len [limit [valid [sz input]]]]]]]].
  pose proof (limit_bound (C.it_op x)).
  unfold C.OPERATION_COUNT in valid. unfold read_item.
  rewrite (unpack m b (idx*16)%N _ ltac:(lia) limit id).
  rewrite (unpack m b (idx*16+4)%N (C.it_op x) ltac:(lia) ltac:(change (2^32)%N with 4294967296%N; lia) op).
  rewrite (unpack m b (idx*16+8)%N (N.of_nat (length (C.it_bytes x))) ltac:(lia) ltac:(change (2^32)%N with 4294967296%N; lia) len).
  rewrite Nat2N.id, (read_staged _ _ _ input). now destruct x.
Qed.

Theorem projection_exact m b s r :
  invariant m b s r ->
  project_ring m b s (C.rg_gen r) (C.rg_prod r) (C.rg_cons r) = r.
Proof.
  destruct r as [g p c q]. intros [[_ [_ [K [bound _]]]] all].
  cbn [C.rg_queue C.rg_cons C.rg_gen C.rg_prod] in *. unfold C.CAPACITY in bound.
  unfold project_ring. rewrite <- K, Nat2N.id. f_equal.
  apply nth_error_ext. intro i.
  destruct (Nat.lt_ge_cases i (length q)) as [lt|ge].
  - rewrite nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) lt). cbn [Nat.add].
    specialize (all i ltac:(lia)). destruct (nth_error q i) eqn:E.
    + cbn [option_map]. f_equal. apply read_slot; [apply N.mod_lt; discriminate|exact all].
    + apply nth_error_None in E. lia.
  - rewrite (proj2 (nth_error_None q i) ge). apply nth_error_None. now rewrite length_map, length_seq.
Qed.

Fixpoint replies r calls :=
  match calls with
  | [] => ([], r)
  | call :: rest =>
    let answer := step r call in
    let '(answers, final) := replies (updated answer) rest in
    (answer :: answers, final)
  end.

Inductive execution meta stage : Stage0State -> C.RingState ->
  list request -> list reply -> (nat -> N) -> Prop :=
| done st r : execution meta stage st r [] [] (st_mem st)
| returned st r call answer m calls answers final :
  observed meta stage st r call answer m ->
  project_ring m (base meta) (base stage) (C.rg_gen (updated answer))
    (C.rg_prod (updated answer)) (C.rg_cons (updated answer)) = updated answer ->
  execution meta stage (load st m) (updated answer) calls answers final ->
  execution meta stage st r (call :: calls) (answer :: answers) final.

Theorem successive_calls meta stage st r calls :
  invariant (st_mem st) (base meta) (base stage) r -> Forall (valid meta stage) calls ->
  let '(answers, final) := replies r calls in
  exists t, execution meta stage st r calls answers t /\ invariant t (base meta) (base stage) final.
Proof.
  intros inv admissible. revert st r inv.
  induction admissible as [|call calls allowed _ IH]; intros st r inv.
  - exists (st_mem st). split; [constructor|exact inv].
  - destruct (service_step _ _ _ _ _ inv allowed) as [m [run after]].
    specialize (IH (load st m) (updated (step r call)) after).
    cbn [replies]. destruct (replies _ _) as [answers final].
    destruct IH as [t [rest exact_final]]. exists t.
    split; [econstructor; [exact run|now apply projection_exact|exact rest]|exact exact_final].
Qed.

Definition scratch := buf 1024 3 true true.
Definition ring0 := C.mkRing 0 255 255 [].
Definition started := C.mkRing 7 255 255 [].
Definition first := C.mkItem 4294967295 1 [21;22]%N.
Definition second := C.mkItem 8 3 [37]%N.
Definition pending := C.mkRing 7 0 255 [first].
Definition both := C.mkRing 7 1 255 [first;second].
Definition remaining := C.mkRing 7 1 0 [second].
Definition drained := C.mkRing 7 1 1 [].

Definition calls_across_wrap :=
  [Init 7;
   Submit scratch [21;22;23]%N 7 4294967295 1 3 2 44;
   Submit scratch [37;38;39]%N 7 8 3 3 1 45;
   Submit scratch [61;62;63]%N 7 8 1 3 3 46;
   Init 8;
   Take scratch [51;52;53]%N 1 44 45;
   Take scratch [71;72;73]%N 3 51 52;
   Take scratch [81;82;83]%N 3 61 62;
   Take scratch [91;92;93]%N 3 71 72].

Definition expected_across_wrap :=
  [result true started [] [];
   result true pending [0]%N [21;22;23]%N;
   result true both [0]%N [37;38;39]%N;
   result false both [46]%N [61;62;63]%N;
   result false both [] [];
   result false both [44;45]%N [51;52;53]%N;
   result true remaining [2;4294967295]%N [21;22;73]%N;
   result true drained [1;8]%N [37;82;83]%N;
   result false drained [71;72]%N [91;92;93]%N].

Theorem wrapped_history :
  exists t, execution header staging_span blank ring0 calls_across_wrap expected_across_wrap t /\
    invariant t (base header) (base staging_span) drained.
Proof.
  assert (empty : invariant (st_mem blank) (base header) (base staging_span) ring0).
  { apply empty_ring; intros; reflexivity. }
  assert (area : layout header staging_span scratch).
  { unfold layout, clear_of, width. cbn [base size header staging_span scratch rd wr].
    rewrite !N2Nat.id. repeat split; try discriminate; reflexivity. }
  assert (admissible : Forall (valid header staging_span) calls_across_wrap).
  { unfold calls_across_wrap. repeat (constructor; [cbn [valid]; intuition reflexivity|]).
    constructor. }
  pose proof (successive_calls _ _ _ _ _ empty admissible) as run.
  assert (expected : replies ring0 calls_across_wrap = (expected_across_wrap, drained))
    by (vm_compute; reflexivity).
  now rewrite expected in run.
Qed.

End ServiceHistory.
