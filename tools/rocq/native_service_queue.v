(* SPDX-License-Identifier: Apache-2.0 *)
(* Compare the [complete frames](native_service_execution.v) to the
   [abstract queue steps](copy_service_laws.v#submit_step). *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import native_stage0_ir emitted_service native_service native_service_guards
               native_service_copy native_service_execution.
Import NativeStage0IR ListNotations NativeService NativeGuards ServiceCopy ServiceExecution.
Local Open Scope nat_scope.

Module ServiceQueue.

Definition model a bytes := C.mkView (N.of_nat (base a)) (width a) (rd a) (wr a) bytes.
Definition contents (m : nat -> N) at_base bytes :=
  forall i, i < length bytes -> m (at_base + i) = nth i bytes 0%N.

Definition layout meta stage client :=
  rd meta = true /\ wr meta = true /\ 1024 <= size meta /\
  rd stage = true /\ (262144 <= width stage)%N /\
  clear_of stage meta = true /\ clear_of client meta = true /\ clear_of client stage = true.

Definition idle_head rows r :=
  match C.rg_queue r with
  | [] => True
  | _ :: _ => C.scan_meta_byte rows (slot (C.rg_cons r) + 13) = 0%N
  end.

Definition staged_head st rows r stage :=
  match C.rg_queue r with
  | [] => True
  | item :: _ =>
    C.scan_read_u32 rows (slot (C.rg_cons r)) = C.it_id item /\
    contents (st_mem st) (base stage + N.to_nat (stage_at (C.rg_cons r))) (C.it_bytes item)
  end.

Lemma limit_bound op : (C.payload_limit op <= 4096)%N.
Proof. destruct op as [|[[[]|[]|]|[[]|[]|]|]]; discriminate. Qed.

Lemma submit_agrees r rows meta stage src gen req op ext n bytes :
  C.ring_wf r -> C.live_id_metadata_represents r rows -> tail_free rows r ->
  layout meta stage src -> wr stage = true ->
  submit_allowed rows (C.rg_gen r) (C.rg_prod r) (C.rg_cons r) meta stage src gen req op ext n =
  C.can_submit_with_limit C.payload_limit r gen req op (model src bytes) ext n.
Proof.
  intros wf repr free [A [B [M [D [S0 [SM [CM CS]]]]]]] W.
  rewrite <- (submission_law _ _ _ _ _ _ _ _ wf repr free).
  unfold submit_allowed, model. cbn [C.vw_read C.vw_len].
  rewrite A,B,D,W,SM,CM,CS,(proj2 (N.ltb_ge _ _) S0).
  assert (size_ok : (1024 <= width meta)%N) by (unfold width; lia).
  rewrite (proj2 (N.ltb_ge _ _) size_ok).
  cbn [andb negb]. apply Bool.eq_true_iff_eq.
  rewrite !Bool.andb_true_iff, !Bool.negb_true_iff, !N.ltb_ge, !N.leb_le.
  unfold C.MAX_PAYLOAD.
  split.
  - intuition.
  - intros [[guard rd0] room]. pose proof guard as rest.
    unfold permits_submit in rest.
    rewrite !Bool.andb_true_iff, !Bool.negb_true_iff, !N.ltb_ge in rest.
    pose proof (limit_bound op). intuition lia.
Qed.

Lemma mark_frame m b pos wire k :
  k < b \/ b + 1024 <= k -> mark m b (slot pos) wire k = m k.
Proof.
  intro H. pose proof (slot_bound pos). unfold mark, upd_mem.
  repeat match goal with |- context [Nat.eqb k ?a] => rewrite (proj2 (Nat.eqb_neq k a) ltac:(lia)) end. reflexivity.
Qed.

Lemma put_frame m b off v k :
  (off <= 1020)%N -> k < b \/ b + 1024 <= k -> put m b off v k = m k.
Proof.
  intros bound H. unfold put, upd_mem.
  repeat match goal with |- context [Nat.eqb k ?a] =>
      rewrite (proj2 (Nat.eqb_neq k a) ltac:(lia)) end. reflexivity.
Qed.

Lemma record_frame m b pos req op n state k :
  k < b \/ b + 1024 <= k ->
  record_bytes m b (slot pos) req op n state k = m k.
Proof.
  intro H. pose proof (slot_bound pos).
  unfold record_bytes. rewrite mark_frame by exact H. now rewrite !put_frame by lia.
Qed.

Lemma prefix_at (xs : list N) n i : i < n -> nth i (firstn n xs) 0%N = nth i xs 0%N.
Proof.
  revert xs i. induction n; intros xs i lt; [lia|].
  destruct xs, i; try reflexivity. cbn. apply IHn. lia.
Qed.

Lemma suffix_at (xs : list N) n i : nth i (skipn n xs) 0%N = nth (n + i) xs 0%N.
Proof.
  revert xs. induction n; intro xs; [reflexivity|].
  destruct xs; [destruct i; reflexivity|]. cbn. apply IHn.
Qed.

Definition verdict ok r out (mem : nat -> N) st :=
  Some (map VInt ([bool_to_N ok; C.rg_gen r; C.rg_prod r; C.rg_cons r] ++ out),
        mem, st_slots st, st_loans st).

Local Opaque service_out.

Theorem submit_queue st r rows meta stage src gen req op ext n sig bytes :
  represents st (base meta) rows -> C.ring_wf r -> C.live_id_metadata_represents r rows ->
  tail_free rows r -> layout meta stage src -> wr stage = true ->
  size src = length bytes -> contents (st_mem st) (base src) bytes ->
  let '(ok, r', signal) := C.submit_step r gen req op (model src bytes) ext n sig in
  exists m,
    service_out (160 + if ok then N.to_nat n else 0) service_Submit st
      (sender (C.rg_gen r) (C.rg_prod r) (C.rg_cons r) meta stage src gen req op ext n sig) [11] =
    verdict ok r' [signal] m st /\
    if ok then contents m (base stage + N.to_nat (stage_at (C.rg_prod r))) (firstn (N.to_nat n) bytes)
    else m = st_mem st.
Proof.
  intros metadata wf repr free area writable0 len source.
  pose proof (submit_agrees r rows meta stage src gen req op ext n bytes wf repr free area writable0) as same.
  unfold C.submit_step, C.submit_with_limit.
  destruct (C.can_submit_with_limit _ _ _ _ _ _ _ _) eqn:admit_request.
  - destruct (submit_success st rows _ _ _ meta stage src gen req op ext n sig metadata same)
      as [m [[copy frame] run]].
    eexists. split; [exact run|].
    intros i lt. rewrite length_firstn in lt.
    destruct area as [_ [_ [metalen [_ [stagelen [SM [CM CS]]]]]]].
    apply separated_buffers in SM, CM.
    unfold C.can_submit_with_limit in admit_request.
    rewrite !Bool.andb_true_iff in admit_request.
    destruct admit_request as [[[[[_ fits] _] _] _] _].
    apply N.leb_le in fits. pose proof (limit_bound op).
    pose proof (stage_bound (C.rg_prod r)). unfold width in stagelen.
    rewrite record_frame by (unfold stage_at; lia).
    rewrite copy by lia. rewrite mark_frame by lia.
    rewrite prefix_at by lia. apply source. lia.
  - exists (st_mem st). split; [|reflexivity].
    cbn [Nat.add]. exact (submit_refused st rows _ _ _ meta stage src gen req op ext n sig (fun _ => metadata) same).
Qed.

Lemma take_agrees rows r cap dst stage meta bytes n req :
  C.ring_wf r -> head_ready rows r -> idle_head rows r -> layout meta stage dst ->
  let '(ok, _, _, _, _) := C.take_step r (model dst bytes) cap n req in
  take_allowed rows (C.rg_prod r) (C.rg_cons r) meta stage dst cap = ok.
Proof.
  intros wf ready idle [A [B [M [D [S0 [SM [CM CS]]]]]]].
  pose proof (retrieval_law _ _ cap (model dst bytes) n req wf ready) as law.
  unfold take_allowed.
  rewrite A,B,D,SM,CM,CS,(proj2 (N.ltb_ge _ _) S0).
  assert (size_ok : (1024 <= width meta)%N) by (unfold width; lia).
  rewrite (proj2 (N.ltb_ge _ _) size_ok).
  cbn [negb andb]. rewrite !Bool.andb_true_r.
  destruct (C.take_step _ _ _ _ _) as [[[[ok r'] dst'] len'] id'].
  cbn [model C.vw_read C.vw_write C.vw_len] in law.
  rewrite <- law.
  apply Bool.eq_true_iff_eq. rewrite !Bool.andb_true_iff, Bool.negb_true_iff, N.ltb_ge, N.leb_le.
  split; [intuition|]. intros H.
  destruct H as [[X guard] len].
  unfold idle_head in idle. destruct (C.rg_queue r) eqn:q.
  - destruct wf as [_ [bound [count _]]]. rewrite q in count.
    unfold permits_take in guard.
    rewrite C.scan_occupancy_exact, <- count in guard by assumption. discriminate.
  - rewrite idle. intuition.
Qed.

Theorem take_queue st r rows meta stage dst cap n req bytes :
  represents st (base meta) rows -> C.ring_wf r -> head_ready rows r ->
  idle_head rows r -> staged_head st rows r stage -> layout meta stage dst ->
  size dst = length bytes -> contents (st_mem st) (base dst) bytes ->
  let '(ok, r', dst', len', req') := C.take_step r (model dst bytes) cap n req in
  exists m,
    service_out (160 + if ok then N.to_nat len' else 0) service_Take st
      (receiver (C.rg_gen r) (C.rg_prod r) (C.rg_cons r) meta stage dst cap n req) [7;8] =
    verdict ok r' [len';req'] m st /\ contents m (base dst) (C.vw_bytes dst').
Proof.
  intros metadata wf ready idle staged area extent old.
  pose proof (take_agrees rows r cap dst stage meta bytes n req wf ready idle area) as same.
  unfold C.take_step, head_ready, staged_head in *.
  destruct (C.rg_queue r) as [|item rest].
  - exists (st_mem st). split; [|exact old]. cbn [Nat.add].
    exact (take_refused st rows _ _ _ meta stage dst cap n req (fun _ => metadata) same).
  - destruct (_ && _ && _ && _)%bool eqn:valid.
    + destruct (take_success st rows (C.rg_gen r) _ _ meta stage dst cap n req metadata same)
        as [m [[copy frame] run]].
      destruct staged as [id input]. destruct ready as [_ [len limit]].
      rewrite len, id in run. rewrite len, Nat2N.id in copy, frame.
      eexists. split; [exact run|].
      cbn [C.vw_bytes model].
      intros i lt. rewrite length_app, length_skipn in lt.
      apply Bool.andb_true_iff in valid as [_ fits]. apply N.leb_le in fits.
      cbn [model C.vw_len] in fits. unfold width in fits.
      destruct area as [_ [_ [M [_ [_ [_ [DM _]]]]]]]. apply separated_buffers in DM.
      rewrite record_frame by lia.
      destruct (Nat.lt_ge_cases i (length (C.it_bytes item))) as [inside|after].
      * rewrite app_nth1, copy by lia. apply input. lia.
      * rewrite app_nth2, frame by lia. rewrite suffix_at.
        replace (length (C.it_bytes item) + (i - length (C.it_bytes item))) with i by lia.
        apply old. lia.
    + exists (st_mem st). split; [|exact old]. cbn [Nat.add].
      exact (take_refused st rows _ _ _ meta stage dst cap n req (fun _ => metadata) same).
Qed.

Definition packed v :=
  N.lor (N.lor (v mod 256) (N.shiftl (N.shiftr v 8 mod 256) 8))
        (N.lor (N.shiftl (N.shiftr v 16 mod 256) 16) (N.shiftl (N.shiftr v 24 mod 256) 24)).

Lemma packed_word v : (v < 2^32)%N -> packed v = v.
Proof.
  intro bound. unfold packed.
  assert (byte : forall x, (x mod 256 < 256)%N) by (intro; apply N.mod_lt; discriminate).
  pose proof (byte v). pose proof (byte (N.shiftr v 8)). pose proof (byte (N.shiftr v 16)).
  rewrite N.lor_assoc.
  rewrite (C.lor_shifted_byte _ _ 8) by assumption.
  rewrite (C.lor_shifted_byte _ _ 16) by (change (2^8)%N with 256%N; change (2^16)%N with 65536%N; lia).
  rewrite (C.lor_shifted_byte _ _ 24) by
    (change (2^8)%N with 256%N; change (2^16)%N with 65536%N; change (2^24)%N with 16777216%N; lia).
  rewrite !N.shiftr_div_pow2.
  pose proof (N.div_mod v 256 ltac:(discriminate)) as D0.
  pose proof (N.div_mod (v / 256) 256 ltac:(discriminate)) as D1.
  pose proof (N.div_mod (v / 65536) 256 ltac:(discriminate)) as D2.
  rewrite N.Div0.div_div in D1, D2.
  change (256 * 256)%N with 65536%N in D1. change (65536 * 256)%N with 16777216%N in D2.
  change (2^8)%N with 256%N. change (2^16)%N with 65536%N. change (2^24)%N with 16777216%N.
  rewrite (N.mod_small (v / 16777216) 256) by (apply N.Div0.div_lt_upper_bound; exact bound).
  lia.
Qed.

Lemma metadata_exists st : exists rows, represents st 0 rows.
Proof.
  exists (map (st_mem st) (seq 0 1024)). intros i lt. unfold C.scan_meta_byte.
  rewrite (nth_indep _ _ (st_mem st 0)) by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

Definition header := buf 0 (N.to_nat 1024) true true.
Definition source := buf (N.to_nat 1024) (N.to_nat 4096) true false.
Definition target := buf (N.to_nat 5120) (N.to_nat 4096) true true.
Definition staging_span := buf (N.to_nat 9216) (N.to_nat 262144) true true.
Definition overwrite (sent change : nat -> N) k :=
  if (Nat.leb 1024 k && Nat.ltb k (N.to_nat 5120))%bool then change (k - 1024) else sent k.

Definition revised st sent change :=
  mkState (overwrite sent change) (st_regs st) (st_slots st) (st_loans st).

Ltac layout_ok :=
  unfold clear_of, width;
  cbn [rd wr header target source staging_span base size];
  rewrite !N2Nat.id; reflexivity.

Lemma after_submit st m change rows n req :
  (n <= 4096)%N -> (req < 2^32)%N ->
  represents (revised st (record_bytes m 0 (slot 0) req 1 n 3) change) 0 rows ->
  take_allowed rows 1 0 header staging_span target 4096 = true /\
  length_at rows 0 = n /\ C.scan_read_u32 rows (slot 0) = req.
Proof.
  intros len id bytes.
  assert (read : C.scan_read_u32 rows (slot 0) = req).
  { unfold C.scan_read_u32. rewrite <- !bytes by reflexivity.
    change (packed req = req). apply packed_word. exact id. }
  assert (size_ok : length_at rows 0 = n).
  { unfold length_at, C.scan_read_u32. rewrite <- !bytes by reflexivity.
    change (packed n = n). apply packed_word. change (2^32)%N with 4294967296%N. lia. }
  split; [|auto]. unfold take_allowed, permits_take, state_at. rewrite size_ok.
  rewrite <- (bytes (slot 0 + 12)%N eq_refl), <- (bytes (slot 0 + 13)%N eq_refl).
  unfold C.MAX_PAYLOAD. unfold clear_of, width.
  cbn [rd wr header target source staging_span base size]. rewrite !N2Nat.id.
  rewrite (proj2 (N.ltb_ge _ _) len). reflexivity.
Qed.

Theorem staged_round_trip st rows req n change :
  represents st 0 rows -> state_at rows 0 = 0%N ->
  (req < 2^32)%N -> (n <= 4096)%N ->
  exists sent received,
    service_out (160 + N.to_nat n) service_Submit st
      (sender 7 0 0 header staging_span source 7 req 1 4096 n 99) [11] =
      Some (map VInt [1;7;1;0;0]%N, sent, st_slots st, st_loans st) /\
    service_out (160 + N.to_nat n) service_Take (revised st sent change)
      (receiver 7 1 0 header staging_span target 4096 111 222) [7;8] =
      Some (map VInt [1;7;1;1;n;req]%N, received, st_slots st, st_loans st) /\
    (forall i, i < N.to_nat n -> received (N.to_nat 5120 + i) = st_mem st (1024 + i)) /\
    (forall i, N.to_nat n <= i < 4096 -> received (N.to_nat 5120 + i) = st_mem st (N.to_nat 5120 + i)) /\
    (forall i, i < 4096 -> received (1024 + i) = change i) /\ received 12 = 0%N.
Proof.
  intros metadata empty id len.
  assert (permit : submit_allowed rows 7 0 0 header staging_span source 7 req 1 4096 n = true).
  { unfold submit_allowed, permits_submit, C.MAX_PAYLOAD.
    change (C.payload_limit 1) with 4096%N. change (width source) with 4096%N.
    rewrite empty, (proj2 (N.ltb_ge _ _) len). layout_ok. }
  destruct (submit_success st rows 7 0 0 header staging_span source 7 req 1 4096 n 99 metadata permit)
    as [m [[copied_in frame_in] submit_run]].
  set (sent := record_bytes m 0 (slot 0) req 1 n 3).
  destruct (metadata_exists (revised st sent change)) as [updated repr].
  destruct (after_submit st m change updated n req len id repr) as [ok [count identity]].
  destruct (take_success (revised st sent change) updated 7 1 0 header staging_span target 4096 111 222 repr ok)
    as [out [[copied_out frame_out] take_run]].
  rewrite count, identity in take_run. rewrite count in copied_out, frame_out.
  exists sent, (record_bytes out 0 (slot 0) 0 0 0 0).
  split; [exact submit_run|]. split; [exact take_run|].
  change (base target) with (N.to_nat 5120) in copied_out, frame_out.
  change (base staging_span + N.to_nat (stage_at 0)) with (N.to_nat 9216) in copied_in, copied_out, frame_in.
  change (base source) with 1024 in copied_in.
  split.
  - intros i small. rewrite record_frame by lia. rewrite copied_out by exact small.
    change (overwrite sent change (N.to_nat 9216 + i) = st_mem st (1024 + i)).
    unfold overwrite. rewrite (proj2 (Nat.ltb_ge (N.to_nat 9216 + i) (N.to_nat 5120)) ltac:(lia)), Bool.andb_false_r.
    unfold sent. rewrite record_frame by lia. rewrite copied_in by exact small.
    rewrite mark_frame by (cbn [header base]; lia). reflexivity.
  - split.
    + intros i large. rewrite record_frame by lia. rewrite frame_out by lia.
      change (overwrite sent change (N.to_nat 5120 + i) = st_mem st (N.to_nat 5120 + i)).
      unfold overwrite. rewrite (proj2 (Nat.ltb_ge (N.to_nat 5120 + i) (N.to_nat 5120)) ltac:(lia)), Bool.andb_false_r.
      unfold sent. rewrite record_frame by lia. rewrite frame_in by lia.
      rewrite mark_frame by (cbn [header base]; lia). reflexivity.
    + split; [|reflexivity]. intros i bound. rewrite record_frame, frame_out by lia.
      change (overwrite sent change (1024 + i) = change i).
      unfold overwrite. rewrite (proj2 (Nat.leb_le 1024 (1024 + i)) ltac:(lia)),
        (proj2 (Nat.ltb_lt (1024 + i) (N.to_nat 5120)) ltac:(lia)).
      now replace (1024 + i - 1024) with i by lia.
Qed.

End ServiceQueue.
