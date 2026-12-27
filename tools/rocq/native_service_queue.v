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

End ServiceQueue.
