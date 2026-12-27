(* SPDX-License-Identifier: Apache-2.0 *)
(* Loop invariant for the parent-relative [copy projection](../toolchain/native_service_replay.py#project). *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import native_stage0_ir emitted_service native_service native_service_guards.
Import NativeStage0IR ListNotations NativeService NativeGuards.
Local Open Scope nat_scope.

Module ServiceCopy.

Definition preserved (st t : Stage0State) := forall r, r < 80 -> st_regs t r = st_regs st r.

Definition fixed st e value :=
  forall regs, (forall r, r < 80 -> regs r = st_regs st r) -> eval_expr regs e = Some value.

Definition copied (m after : nat -> N) d s n :=
  (forall j, j < n -> after (d + j) = m (s + j)) /\
  (forall k, k < d \/ d + n <= k -> after k = m k).

Definition iter dst off src start :=
  IRSeq (IRRead 81 src (EBin BAdd start (EVar 80)))
    (IRSeq (IRWrite dst (EBin BAdd off (EVar 80)) (EVar 81))
      (IRValAssign 80 (EBin BAdd (EVar 80) (EConst 1)))).

Lemma access base size off :
  (off < N.of_nat size)%N ->
  (Nat.leb base (base + N.to_nat off) && Nat.ltb (base + N.to_nat off) (base + size))%bool = true.
Proof. intro. apply Bool.andb_true_iff. split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia. Qed.

Lemma copy_one st dst off src start d s a z dl sl wr n i t :
  dst < 80 -> src < 80 ->
  st_regs st dst = span d dl true -> st_regs st src = span s sl wr ->
  fixed st off a -> fixed st start z ->
  (a + n <= N.of_nat dl)%N -> (z + n <= N.of_nat sl)%N -> i < N.to_nat n ->
  preserved st t -> st_regs t 80 = VInt (N.of_nat i) ->
  exists mid,
    eval_stage0 5 service_calls (iter dst off src start) t = Some (ResOk mid) /\
    preserved st mid /\ st_regs mid 80 = VInt (N.of_nat (S i)) /\
    st_mem mid = upd_mem (st_mem t) (d + N.to_nat a + i) (st_mem t (s + N.to_nat z + i)) /\
    st_loans mid = st_loans t /\ st_slots mid = st_slots t.
Proof.
  intros D S0 W R O Z size room bound regs count.
  unfold iter.
  erewrite seq_exec; [|step; rewrite (Z _ regs), count, (regs src S0), R; step;
                        rewrite (access s sl _) by lia; reflexivity].
  erewrite seq_exec; [|step; unfold upd_reg;
    rewrite (proj2 (Nat.eqb_neq dst 81) ltac:(lia)), (regs dst D), W, count;
    erewrite O; [|intros r lt; rewrite (proj2 (Nat.eqb_neq r 81) ltac:(lia)); apply regs; lia];
    step; cbn [cap_perm_write andb]; rewrite (access d dl _) by lia; reflexivity].
  step. rewrite count. eexists. split; [reflexivity|].
  unfold preserved, upd_reg. cbn [st_regs st_mem st_loans st_slots Nat.eqb].
  rewrite Nat2N.inj_succ, N.add_1_r, !N2Nat.inj_add, Nat2N.id, !Nat.add_assoc.
  repeat split. intros r lt.
  rewrite (proj2 (Nat.eqb_neq r 80) ltac:(lia)), (proj2 (Nat.eqb_neq r 81) ltac:(lia)).
  auto.
Qed.

Lemma unroll fuel bound st cond body n : eval_expr (st_regs st) cond = Some n ->
  eval_stage0 (S fuel) service_calls (IRLoop (S bound) cond body) st =
    if N.eqb n 0 then Some (ResOk st)
    else match eval_stage0 fuel service_calls body st with
         | Some (ResOk t) => eval_stage0 fuel service_calls (IRLoop bound cond body) t
         | other => other end.
Proof. intro H. cbn [eval_stage0]. rewrite H. destruct (eval_stage0 _ _ _ _) as [[]|]; reflexivity. Qed.

Lemma next_byte (m after : nat -> N) d s n i :
  (d + n <= s \/ s + n <= d) -> i < n -> copied m after d s i ->
  copied m (upd_mem after (d + i) (after (s + i))) d s (S i).
Proof.
  unfold copied, upd_mem.
  intros disjoint lt [prefix frame]. split; intros.
  - destruct (Nat.eqb_spec (d+j) (d+i)).
    + replace j with i by lia. apply frame; lia.
    + apply prefix; lia.
  - destruct (Nat.eqb_spec k (d+i)); [lia|]. apply frame; lia.
Qed.

Lemma copy_loop st dst off src start count d s a z dl sl wr n :
  dst < 80 -> src < 80 ->
  st_regs st dst = span d dl true -> st_regs st src = span s sl wr ->
  fixed st off a -> fixed st start z -> fixed st count n ->
  (a + n <= N.of_nat dl)%N -> (z + n <= N.of_nat sl)%N -> (d + dl <= s \/ s + sl <= d) ->
  forall rem bound i t, rem <= bound -> i + rem = N.to_nat n ->
  preserved st t -> st_regs t 80 = VInt (N.of_nat i) ->
  copied (st_mem st) (st_mem t) (d + N.to_nat a) (s + N.to_nat z) i ->
  exists final,
    eval_stage0 (6 + rem) service_calls
      (IRLoop bound (EBin BLt (EVar 80) count) (iter dst off src start)) t = Some (ResOk final) /\
    preserved st final /\
    copied (st_mem st) (st_mem final) (d + N.to_nat a) (s + N.to_nat z) (N.to_nat n) /\
    st_loans final = st_loans t /\ st_slots final = st_slots t.
Proof.
  intros D S0 W R O Z N0 size room apart rem.
  induction rem as [|rem IH]; intros bound i t fits endpt regs at_i partial.
  - exists t. split.
    + destruct bound; [reflexivity|].
      cbn [Nat.add]. erewrite unroll; [|cbn [eval_expr]; rewrite at_i, (N0 _ regs); reflexivity].
      cbn [eval_binop]. rewrite (proj2 (N.ltb_ge (N.of_nat i) n) ltac:(lia)). reflexivity.
    + replace (N.to_nat n) with i by lia. auto.
  - destruct bound as [|bound]; [lia|].
    destruct (copy_one st dst off src start d s a z dl sl wr n i t D S0 W R O Z size room
             ltac:(lia) regs at_i) as [mid [one [kept [index [write [loans slots]]]]]].
    assert (more : copied (st_mem st) (st_mem mid) (d + N.to_nat a) (s + N.to_nat z) (S i)).
    { rewrite write. eapply (next_byte _ _ _ _ (N.to_nat n)); [lia|lia|exact partial]. }
    destruct (IH bound (S i) mid ltac:(lia) ltac:(lia) kept index more)
      as [final [done [ok [bytes [saved locals]]]]].
    exists final. split; [|rewrite saved, locals, loans, slots; auto].
    cbn [Nat.add]. erewrite unroll; [|cbn [eval_expr]; rewrite at_i, (N0 _ regs); reflexivity]. cbn [eval_binop].
    rewrite (proj2 (N.ltb_lt (N.of_nat i) n) ltac:(lia)).
    pose proof (eval_stage0_fuel_mono 5 (6 + rem) _ _ _ _ ltac:(lia) one) as enough.
    cbn [Nat.add] in enough. rewrite enough. exact done.
Qed.

Theorem transfer st dst off src start count d s a z dl sl wr n :
  dst < 80 -> src < 80 ->
  st_regs st dst = span d dl true -> st_regs st src = span s sl wr ->
  fixed st off a -> fixed st start z -> fixed st count n ->
  (a + n <= N.of_nat dl)%N -> (z + n <= N.of_nat sl)%N -> (d + dl <= s \/ s + sl <= d) ->
  (n <= 4096)%N ->
  exists final,
    eval_stage0 (7 + N.to_nat n) service_calls (copy_prefix dst off src start count) st =
       Some (ResOk final) /\ preserved st final /\
    copied (st_mem st) (st_mem final) (d + N.to_nat a) (s + N.to_nat z) (N.to_nat n) /\
    st_loans final = st_loans st /\ st_slots final = st_slots st.
Proof.
  intros D S0 W R O Z N0 size room apart limit.
  unfold copy_prefix.
  set (init := reg st 80 0).
  assert (kept : preserved st init).
  { intros r lt. unfold init, reg. cbn [st_regs]. unfold upd_reg.
    now rewrite (proj2 (Nat.eqb_neq r 80) ltac:(lia)). }
  cbn [Nat.add]. erewrite seq_exec with (t:=init); [|reflexivity].
  eapply (copy_loop st dst off src start count d s a z dl sl wr n D S0 W R O Z N0
    size room apart (N.to_nat n) 4096 0 init); [lia|reflexivity|exact kept|reflexivity|].
  split; intros; [lia|reflexivity].
Qed.

Ltac fixed_reg :=
  let regs := fresh "regs" in let eq := fresh "agree" in
  intros regs eq; cbn [eval_expr]; try rewrite eq by lia; reflexivity.

Definition store st mem :=
  mkState mem (upd_reg (st_regs st) 23 (VInt 0)) (st_slots st) (st_loans st).

Lemma call_exec fuel f args body st mem :
  service_calls f = ([], body, 22) ->
  (exists t, eval_stage0 fuel service_calls body (args_state st args) = Some (ResOk t) /\
     st_mem t = mem /\ st_regs t 22 = VInt 0) ->
  eval_stage0 (S fuel) service_calls (IRCall f args 23) st = Some (ResOk (store st mem)).
Proof.
  intros env [t [run [bytes code]]]. cbn [eval_stage0]. rewrite env.
  unfold args_state in run. rewrite run, bytes, code. reflexivity.
Qed.

Lemma retrieve st d s dl sl a n wr :
  st_regs st 5 = span d dl true -> st_regs st 4 = span s sl wr ->
  st_regs st 11 = VInt a -> st_regs st 12 = VInt n ->
  (n <= N.of_nat dl)%N -> (a + n <= N.of_nat sl)%N -> (d + dl <= s \/ s + sl <= d) ->
  (n <= 4096)%N ->
  exists m,
    eval_stage0 (10 + N.to_nat n) service_calls (IRCall 15 [5;4;11;12] 23) st =
      Some (ResOk (store st m)) /\
    copied (st_mem st) m d (s + N.to_nat a) (N.to_nat n).
Proof.
  intros D W A L fit room apart limit.
  set (start := with_slots (args_state st [5;4;11;12])
    (init_frame_slots [SlotCap;SlotCap;SlotInt;SlotInt;SlotCap;SlotCap])).
  destruct (transfer start 0 (EConst 0) 1 (EVar 2) (EVar 3) d s 0%N a dl sl wr n
    ltac:(lia) ltac:(lia) D W ltac:(fixed_reg)
    ltac:(intros regs eq; cbn [eval_expr]; rewrite eq by lia; change (st_regs start 2) with (st_regs st 11);
          rewrite A; reflexivity)
    ltac:(intros regs eq; cbn [eval_expr]; rewrite eq by lia; change (st_regs start 3) with (st_regs st 12);
          rewrite L; reflexivity)
    ltac:(lia) room apart limit) as [final [done [_ [copy _]]]].
  exists (st_mem final). split.
  - apply (call_exec (9 + N.to_nat n) 15 _ service_CopyStagedPrefix _ _ eq_refl).
    unfold service_CopyStagedPrefix. cbn [Nat.add]. rewrite enter_frame.
    erewrite seq_exec; [|exact done]. eexists. repeat split.
  - change (N.to_nat 0) with 0 in copy. rewrite Nat.add_0_r in copy. exact copy.
Qed.

Definition put m b off v :=
  upd_mem (upd_mem (upd_mem (upd_mem m
    (b + N.to_nat (off + 0)) (v mod 256)%N)
    (b + N.to_nat (off + 1)) (N.shiftr v 8 mod 256)%N)
    (b + N.to_nat (off + 2)) (N.shiftr v 16 mod 256)%N)
    (b + N.to_nat (off + 3)) (N.shiftr v 24 mod 256)%N.

Definition mark m b off state :=
  upd_mem (upd_mem m (b + N.to_nat (off + 12)) state) (b + N.to_nat (off + 13)) 0.

Definition record_bytes m b off req op n state :=
  mark (put (put (put m b off req) b (off+4)%N op) b (off+8)%N n) b off state.

Lemma write_tag st b len off state pos code readers :
  1024 <= len -> (off <= 1008)%N ->
  st_regs st 3 = span b len true -> st_regs st pos = VInt off ->
  st_regs st code = VInt state -> st_regs st readers = VInt 0 ->
  eval_stage0 20 service_calls (IRCall 11 [3;pos;code;readers] 23) st =
    Some (ResOk (store st (mark (st_mem st) b off state))).
Proof.
  intros room bound B P C R. unfold service_calls, service_WriteSlotStateBytes.
  step. rewrite B, P, C, R. step. cbn [cap_perm_write andb].
  rewrite (readable b len _ room) by lia. step. cbn [cap_perm_write andb].
  rewrite (readable b len _ room) by lia. reflexivity.
Qed.

Lemma mask_byte v : (N.land v 255 <? 256)%N = true.
Proof. change 255%N with (N.ones 8). rewrite N.land_ones. apply N.ltb_lt, N.mod_lt. discriminate. Qed.

Lemma write_word st b len off v pos src :
  1024 <= len -> (off <= 1020)%N ->
  st_regs st 3 = span b len true -> st_regs st pos = VInt off -> st_regs st src = VInt v ->
  eval_stage0 32 service_calls (IRCall 10 [3;pos;src] 23) st =
    Some (ResOk (store st (put (st_mem st) b off v))).
Proof.
  intros room bound B P V.
  unfold service_calls, service_WriteU32, emitted_LowByte.
  step. rewrite V, B, P.
  do 4 (step; rewrite mask_byte; reduce_test; step; cbn [cap_perm_write andb];
        rewrite (readable b len _ room) by lia).
  step. change 255%N with (N.ones 8). rewrite !N.land_ones. reflexivity.
Qed.

End ServiceCopy.
