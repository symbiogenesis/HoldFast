(* SPDX-License-Identifier: Apache-2.0 *)
(* Successful [Stage 0 service](../../docs/extensions/unified-source-contract.md#stage-0-service-control-flow)
   executions through the copy, the metadata writes and the caller results. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import native_stage0_ir emitted_service native_service native_service_guards native_service_copy.
Import NativeStage0IR ListNotations NativeService NativeGuards ServiceCopy.
Local Open Scope nat_scope.

Module ServiceExecution.

Definition stage_at pos := (C.slot_index pos * 4096)%N.

Lemma wire_advance x :
  N.land (N.land (x + 1) 4294967295) 255 = ((x + 1) mod C.INDEX_SPAN)%N.
Proof.
  change 4294967295%N with (N.ones 32). change 255%N with (N.ones 8).
  rewrite !N.land_ones. change (2^32)%N with (16777216 * 256)%N.
  apply C.mod_multiple_low. discriminate.
Qed.

Lemma separated_buffers a b :
  clear_of a b = true ->
  base a + size a <= base b \/ base b + size b <= base a.
Proof. unfold clear_of, width. rewrite Bool.orb_true_iff, !N.leb_le. lia. Qed.

Ltac ensure_flag e :=
  let H := fresh "valid" in entry_branch; destruct e eqn:H; [|discriminate].

Ltac ensure_apart a b H :=
  entry_branch; fold (width a); fold (width b); fold (clear_of a b);
  destruct (clear_of a b) eqn:H; [|discriminate].

Ltac ensure_room a limit H :=
  entry_branch; fold (width a); destruct (width a <? limit)%N eqn:H; [discriminate|].

Ltac next_op :=
  erewrite seq_exec; [|eapply eval_stage0_fuel_mono with (fuel1 := 12);
    [lia|cbn [emitted_StepSlotTransition emitted_CanTransitionSlot emitted_SlotStateCode
      service_calls eval_stage0 eval_expr eval_unop eval_binop bool_to_N N.eqb N.leb N.ltb
      init_callee_regs_list reg store with_slots st_regs st_mem st_slots st_loans upd_reg Nat.eqb nth];
    reflexivity]].

Ltac load_word meta off rows :=
  invoke (read_exec _ (base meta) (size meta) true off rows) using (first [reflexivity|assumption|lia]).

Ltac put_word meta off val :=
  invoke (write_word _ (base meta) (size meta) off val) using (first [reflexivity|assumption|lia]).

Ltac put_tag meta off val :=
  invoke (write_tag _ (base meta) (size meta) off val) using (first [reflexivity|assumption|lia]).

Theorem take_success st rows g p c meta stage dst cap len id :
  represents st (base meta) rows ->
  take_allowed rows p c meta stage dst cap = true ->
  let n := length_at rows c in
  exists m,
    copied (st_mem st) m (base dst) (base stage + N.to_nat (stage_at c)) (N.to_nat n) /\
    service_out (160 + N.to_nat n) service_Take st (receiver g p c meta stage dst cap len id) [7;8] =
      Some (map VInt [1;g;p;(c+1) mod C.INDEX_SPAN;n;C.scan_read_u32 rows (slot c)]%N,
            record_bytes m (base meta) (slot c) 0 0 0 0, st_slots st, st_loans st).
Proof.
  intros bytes allowed. unfold take_allowed in allowed.
  cbv zeta. unfold service_out, receiver, service_Take. cbn [Nat.add]. rewrite enter_frame.
  ensure_flag (rd meta). ensure_flag (wr meta). ensure_room meta 1024%N M.
  ensure_flag (rd stage). ensure_room stage 262144%N SS.
  ensure_apart stage meta SM. ensure_flag (rd dst). ensure_flag (wr dst).
  ensure_apart dst meta DM. ensure_apart dst stage DS.
  assert (room : 1024 <= size meta) by (unfold width in M; apply N.ltb_ge in M; lia).
  assert (meta_span : view meta = span (base meta) (size meta) true).
  { unfold view, span. congruence. }
  assert (stage_span : view stage = span (base stage) (size stage) (wr stage)).
  { unfold view, span. congruence. }
  assert (dst_span : view dst = span (base dst) (size dst) true).
  { unfold view, span. congruence. }
  invoke (retrieval_call _ (base meta) (size meta) p c cap rows)
    using (first [reflexivity|assumption]).
  test_branch. destruct (permits_take rows p c cap) eqn:ok; [|discriminate].
  unfold permits_take, C.MAX_PAYLOAD in ok.
  rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in ok.
  destruct ok as [[[_ tag] limit] fit]. apply N.eqb_eq in tag.
  invoke (slot_exec _ _ _ c) using reflexivity.
  advance. advance. test_branch. fold (slot c).
  pose proof (slot_bound c) as bound. rewrite (proj2 (N.ltb_ge _ _) bound).
  test_branch. rewrite (proj2 (N.ltb_ge _ _) (stage_bound c)).
  reduce_test. advance.
  load_word meta (slot c + 8)%N rows.
  advance. test_branch. fold (length_at rows c). rewrite limit.
  ensure_room dst (length_at rows c) roomy.
  test_branch. rewrite fit.
  load_word meta (slot c) rows.
  load_byte (base meta) (size meta) room bytes meta_span.
  advance.
  load_byte (base meta) (size meta) room bytes meta_span.
  advance. invoke (tag_exec _ _ _ (state_at rows c)) using reflexivity.
  rewrite tag. cbn [andb negb] in allowed. apply N.eqb_eq in allowed. rewrite allowed.
  do 5 next_op. test_branch. reduce_test.
  apply N.ltb_ge in limit, SS, roomy. apply separated_buffers in DS.
  unfold width in SS, roomy.
  pose proof (stage_bound c) as upper.
  cbn [Pos.eqb bool_to_N N.eqb].
  lazymatch goal with
  | |- context [eval_stage0 _ _ (IRSeq (IRCall 15 _ _) _) ?t] =>
    destruct (retrieve t (base dst) (base stage) (size dst) (size stage) (stage_at c) (length_at rows c)
      (wr stage) dst_span stage_span eq_refl eq_refl roomy ltac:(unfold stage_at; lia) DS limit)
      as [m [run copy]]
  end.
  exists m. split; [exact copy|].
  erewrite seq_exec; [|eapply eval_stage0_fuel_mono; [|exact run]; lia].
  do 3 next_op.
  put_word meta (slot c) 0%N.
  next_op. next_op. put_word meta (slot c + 4)%N 0%N.
  next_op. next_op. put_word meta (slot c + 8)%N 0%N.
  do 3 next_op. put_tag meta (slot c) 0%N.
  do 3 next_op.
  step. cbn [store with_slots reg st_regs st_mem st_slots st_loans upd_reg Nat.eqb nth map app eval_binop].
  rewrite wire_advance. reflexivity.
Qed.

Lemma convert st n :
  st_regs st 10 = VInt n -> (n <= 4096)%N ->
  eval_stage0 12 service_calls (IRCall 8 [10] 35) st = Some (ResOk (reg st 35 n)).
Proof.
  intros H limit. unfold service_calls, emitted_UsizeToU32. step. rewrite H. step.
  rewrite (proj2 (N.ltb_lt n 4294967296) ltac:(lia)). reflexivity.
Qed.

Lemma publish_transition st :
  st_regs st 17 = VInt 1 -> st_regs st 36 = VInt 2 -> st_regs st 37 = VInt 0 ->
  eval_stage0 12 service_calls (IRCall 1 [17;36;37] 20) st = Some (ResOk (reg st 20 2)).
Proof.
  intros A B C0. unfold service_calls, emitted_StepSlotTransition, emitted_CanTransitionSlot.
  step. rewrite A, B, C0. reflexivity.
Qed.

Lemma writable n : C.scan_state_live n = false -> tag_code n = 0%N.
Proof. unfold tag_code. now intros ->. Qed.

Ltac initial_reg kept :=
  cbn [reg store st_regs upd_reg Nat.eqb];
  try (rewrite kept by lia); first [reflexivity|assumption|lia].

Ltac retained_op kept :=
  erewrite seq_exec; [| eapply eval_stage0_fuel_mono with (fuel1:=12);
    [lia|step; cbn [reg store st_regs upd_reg Nat.eqb]; try (rewrite kept by lia); reflexivity]].

Theorem submit_success st rows g p c meta stage src gen req op extent n signal :
  represents st (base meta) rows ->
  submit_allowed rows g p c meta stage src gen req op extent n = true ->
  let prior := mark (st_mem st) (base meta) (slot p) 1 in
  exists m,
    copied prior m (base stage + N.to_nat (stage_at p)) (base src) (N.to_nat n) /\
    service_out (160 + N.to_nat n) service_Submit st
        (sender g p c meta stage src gen req op extent n signal) [11] =
      Some (map VInt [1;g;(p+1) mod C.INDEX_SPAN;c;0]%N,
            record_bytes m (base meta) (slot p) req op n 3, st_slots st, st_loans st).
Proof.
  intros bytes allowed. unfold submit_allowed, C.MAX_PAYLOAD in allowed.
  cbv zeta. unfold service_out, sender, service_Submit. cbn [Nat.add]. rewrite enter_frame.
  ensure_flag (rd meta). ensure_flag (wr meta). ensure_room meta 1024%N M.
  ensure_flag (rd stage). ensure_flag (wr stage). ensure_room stage 262144%N SS.
  ensure_apart stage meta SM. ensure_flag (rd src).
  ensure_apart src meta DM. ensure_apart src stage DS.
  entry_branch. destruct (4096 <? n)%N eqn:limit; [discriminate|].
  entry_branch. destruct (extent <? n)%N eqn:extent_ok; [discriminate|].
  ensure_room src n roomy.
  assert (room : 1024 <= size meta) by (unfold width in M; apply N.ltb_ge in M; lia).
  assert (meta_span : view meta = span (base meta) (size meta) true).
  { unfold view, span. congruence. }
  assert (stage_span : view stage = span (base stage) (size stage) true).
  { unfold view, span. congruence. }
  assert (src_span : view src = span (base src) (size src) (wr src)).
  { unfold view, span. congruence. }
  invoke (submission_call _ (base meta) (size meta) g p c gen req op extent n rows)
    using (first [reflexivity|assumption]).
  test_branch. cbn [andb negb] in allowed. rewrite allowed.
  unfold permits_submit in allowed. apply Bool.andb_true_iff in allowed as [_ free].
  apply Bool.negb_true_iff in free.
  invoke (slot_exec _ _ _ p) using reflexivity.
  advance. advance. test_branch. fold (slot p).
  pose proof (slot_bound p) as bound. rewrite (proj2 (N.ltb_ge _ _) bound).
  test_branch. rewrite (proj2 (N.ltb_ge _ _) (stage_bound p)).
  load_byte (base meta) (size meta) room bytes meta_span.
  advance. invoke (tag_exec _ _ _ (state_at rows p)) using reflexivity.
  rewrite (writable _ free).
  do 4 next_op. test_branch. cbn [Pos.eqb bool_to_N N.eqb].
  do 3 next_op. put_tag meta (slot p) 1%N.
  apply N.ltb_ge in limit, SS, roomy. apply separated_buffers in DS.
  unfold width in SS, roomy. pose proof (stage_bound p) as upper.
  lazymatch goal with
  | |- context [eval_stage0 _ _ (IRSeq (copy_prefix _ _ _ _ _) _) ?t] =>
    destruct (transfer t 4 (EVar 14) 8 (EConst 0) (EVar 10)
       (base stage) (base src) (stage_at p) 0%N (size stage) (size src) (wr src) n
       ltac:(lia) ltac:(lia) stage_span src_span ltac:(fixed_reg) ltac:(fixed_reg)
       ltac:(fixed_reg) ltac:(unfold stage_at; lia) ltac:(lia) ltac:(lia) limit)
       as [mid [run [kept [copy [loans locals]]]]]
  end.
  change (N.to_nat 0) with 0 in copy. rewrite Nat.add_0_r in copy.
  exists (st_mem mid). split; [exact copy|].
  erewrite seq_exec; [|eapply eval_stage0_fuel_mono; [|exact run]; lia].
  unfold preserved in kept.
  invoke (write_word _ (base meta) (size meta) (slot p) req) using (initial_reg kept).
  retained_op kept.
  invoke (write_word _ (base meta) (size meta) (slot p + 4)%N op) using (initial_reg kept).
  retained_op kept.
  invoke (convert _ n) using (initial_reg kept).
  next_op.
  invoke (write_word _ (base meta) (size meta) (slot p + 8)%N n) using (initial_reg kept).
  next_op. next_op. invoke publish_transition using (initial_reg kept).
  do 6 next_op.
  invoke (write_tag _ (base meta) (size meta) (slot p) 3%N) using (initial_reg kept).
  retained_op kept. next_op.
  step. cbn [store with_slots reg st_regs st_mem st_slots st_loans upd_reg Nat.eqb nth map app eval_binop].
  rewrite wire_advance, loans. repeat rewrite kept by lia. reflexivity.
Qed.

End ServiceExecution.
