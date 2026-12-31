(* SPDX-License-Identifier: Apache-2.0 *)
(* Check the entire optimized WriteU32 body, including the source shift
   and address expressions omitted by the [call directory](native_stage0_relocations.v#directory). *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_low_byte
  native_slot_check packet_steps native_stage0_link.
Import NativeStage0IR ListNotations PacketBlock.
Local Open Scope N_scope.

Module StageWord.
Import StageLink.
Module L := StageLowByte.
Module S := NativeSlots.

Definition caller :=
  let call src dst rest := IRSeq (IRCall 4 [src] dst) rest in
  let shift dst k rest := IRSeq (IRValAssign dst (EBin BShiftRight (EVar 2) (EConst k))) rest in
  let store i src rest :=
    let index := if i =? 0 then EVar 1 else EBin BAdd (EVar 1) (EConst i) in
    IRSeq (IRWrite 0 index (EVar src)) rest in
  (IRFrame [SlotCap;SlotCap;SlotCap;SlotCap;SlotInt;SlotInt]
    (call 2 24 (store 0%N 24
      (shift 26 8%N (call 26 25 (store 1%N 25
        (shift 28 16%N (call 28 27 (store 2%N 27
          (shift 30 24%N (call 30 29 (store 3%N 29 (IRValAssign 22 (EConst 0%N))))))))))))))%nat.

Definition value x j := N.shiftr x (8*N.of_nat j).
Definition byte x j := value x j mod 256.
Definition events p x := map (fun j => StageTrace.Write (p+j) (byte x j)) [3%nat;2%nat;1%nat;0%nat].

Lemma gate base len off j :
  (off + 4 <= len)%nat -> j < 4 ->
  (Nat.leb base (base + N.to_nat (N.of_nat off + j)) &&
   Nat.ltb (base + N.to_nat (N.of_nat off + j)) (base+len)) = true.
Proof. intros. apply andb_true_iff. split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia. Qed.

Import StageTrace.
Definition allow : StageGuard.Policy := fun _ _ => true.

Lemma frame n env kinds body st log :
  StageGuard.run allow (Datatypes.S n) env (IRFrame kinds body) st log =
  option_map (fun '(r,seen) => (leave (st_slots st) r,seen))
    (StageGuard.run allow n env body (with_slots st (init_frame_slots kinds)) log).
Proof. reflexivity. Qed.

Lemma follow n env a b st log t seen :
  StageGuard.run allow n env a st log = Some (ResOk t,seen) ->
  StageGuard.run allow (Datatypes.S n) env (IRSeq a b) st log =
    StageGuard.run allow n env b t seen.
Proof. intro first. cbn [StageGuard.run]. now rewrite first. Qed.

Lemma call n (env : FuncEnv) st src dst rest log x :
  env 4%nat = ([],L.body,6%nat) -> st_regs st src = VInt x ->
  StageGuard.run allow (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S n)))))) env (IRSeq (IRCall 4 [src] dst) rest) st log =
    StageGuard.run allow (5+n) env rest
      (mkState (st_mem st) (upd_reg (st_regs st) dst (VInt (x mod 256))) (st_slots st) (st_loans st)) log.
Proof.
  intros entry arg.
  pose (start := mkState (st_mem st) (init_callee_regs_list [src] (st_regs st) 0)
    (init_frame_slots []) (fun _ => false)).
  assert (step : StageGuard.run allow (5+n) env (IRCall 4 [src] dst) st log =
    Some (ResOk (mkState (st_mem st) (upd_reg (st_regs st) dst (VInt (x mod 256))) (st_slots st) (st_loans st)),log)).
  { cbn [Nat.add StageGuard.run]. rewrite entry.
    change (option_map (fun '(r,seen) => (resume st dst 6 r,seen))
      (StageGuard.run allow (4+n) env L.body start log) = Some (ResOk (mkState (st_mem st) (upd_reg (st_regs st) dst (VInt (x mod 256))) (st_slots st) (st_loans st)),log)).
    rewrite (L.source allow n env start log x arg). reflexivity. }
  exact (follow _ _ _ _ _ _ _ _ step).
Qed.

Lemma shift n env st dst k rest log x :
  st_regs st 2%nat = VInt x ->
  StageGuard.run allow (Datatypes.S (Datatypes.S n)) env
    (IRSeq (IRValAssign dst (EBin BShiftRight (EVar 2) (EConst k))) rest) st log =
    StageGuard.run allow (Datatypes.S n) env rest
      (mkState (st_mem st) (upd_reg (st_regs st) dst (VInt (N.shiftr x k))) (st_slots st) (st_loans st)) log.
Proof. intro v. apply follow. cbn [StageGuard.run StageGuard.gate StageTrace.traced eval_stage0 eval_expr allow]. now rewrite v. Qed.

Lemma put n env st src idx rest log base len off v :
  st_regs st 0%nat = VCap (mkCapVal true base len base true true) ->
  st_regs st src = VInt v -> eval_expr (st_regs st) idx = Some off ->
  (Nat.leb base (base + N.to_nat off) && Nat.ltb (base + N.to_nat off) (base+len)) = true ->
  StageGuard.run allow (Datatypes.S (Datatypes.S n)) env (IRSeq (IRWrite 0 idx (EVar src)) rest) st log =
  let q := (base + N.to_nat off)%nat in
  StageGuard.run allow (Datatypes.S n) env rest (mkState (upd_mem (st_mem st) q v)
    (st_regs st) (st_slots st) (st_loans st)) (Write q v :: log).
Proof.
  intros cap val i ok. apply follow. cbn [StageGuard.run StageGuard.gate StageTrace.traced eval_stage0 eval_expr allow]. rewrite cap,val,i.
  cbn [cap_addr cap_tag cap_perm_write cap_base cap_length andb]. rewrite ok.
  cbn [leaf option_map]. rewrite cap,i. cbn [cap_addr st_mem]. unfold upd_mem. now rewrite Nat.eqb_refl.
Qed.

Theorem source env st base len off x :
  env 4%nat = ([],L.body,6%nat) -> (off + 4 <= len)%nat ->
  exists final,
    StageGuard.run allow 24 env caller (S.word_entry st base len off x true true) [] =
      Some (ResOk final,events (base+off) x) /\
    st_mem final = S.stored (st_mem st) (base+off) x /\
    st_slots final = st_slots st /\ st_loans final = st_loans st /\ st_regs final 22%nat = VInt 0.
Proof.
  intros lookup extent.
  pose proof (gate base len off 0 extent ltac:(reflexivity)) as first.
  rewrite N.add_0_r in first.
  unfold caller. rewrite frame.
  Ltac next_call x := rewrite (call _ _ _ _ _ _ _ x) by (assumption || reflexivity); cbn [Nat.add].
  Ltac next_store base len off v :=
    rewrite (put _ _ _ _ _ _ _ base len off v) by first [assumption | reflexivity | now apply gate];
    cbn beta iota zeta delta [st_mem st_regs st_slots st_loans Nat.add].
  next_call x. next_store base len (N.of_nat off) (x mod 256).
  rewrite (shift _ _ _ _ _ _ _ x) by reflexivity.
  next_call (N.shiftr x 8). next_store base len (N.of_nat off+1) (N.shiftr x 8 mod 256).
  rewrite (shift _ _ _ _ _ _ _ x) by reflexivity.
  next_call (N.shiftr x 16). next_store base len (N.of_nat off+2) (N.shiftr x 16 mod 256).
  rewrite (shift _ _ _ _ _ _ _ x) by reflexivity.
  next_call (N.shiftr x 24). next_store base len (N.of_nat off+3) (N.shiftr x 24 mod 256).
  unfold events, byte, value. cbn [map].
  change (8 * N.of_nat 0) with 0. change (8 * N.of_nat 1) with 8.
  change (8 * N.of_nat 2) with 16. change (8 * N.of_nat 3) with 24.
  rewrite N.shiftr_0_r,!N2Nat.inj_add,Nat2N.id.
  change (N.to_nat 1) with 1%nat. change (N.to_nat 2) with 2%nat. change (N.to_nat 3) with 3%nat.
  unfold S.stored. rewrite !Nat.add_assoc,!Nat.add_0_r.
  eexists. split; [reflexivity|now repeat split].
Qed.

Theorem guarded env st base len off x policy :
  env 4%nat = ([],L.body,6%nat) -> (off + 4 <= len)%nat ->
  let input := S.word_entry st base len off x true true in
  let log := events (base+off) x in
  exists final,
    st_mem final = S.stored (st_mem st) (base+off) x /\
    st_slots final = st_slots st /\ st_loans final = st_loans st /\ st_regs final 22%nat = VInt 0 /\
    StageGuard.run policy 24 env caller input [] =
      (if StageGuard.clean policy log then Some (ResOk final,log) else None).
Proof.
  intros entry extent input log.
  destruct (source env st base len off x entry extent) as [final [run [memory [slots [loans result]]]]].
  apply StageGuard.exact_run in run as [seen _].
  exists final. split; [exact memory|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  rewrite StageGuard.simulation by reflexivity.
  unfold input. rewrite seen. reflexivity.
Qed.

Lemma stored m p x j : (j < 4)%nat -> S.stored m p x (p+j)%nat = byte x j.
Proof.
  intro bound. unfold S.stored,upd_mem,byte,value.
  destruct j as [|[|[|[|j]]]]; [| | | |lia];
  repeat match goal with
  | |- context [Nat.eqb ?a ?b] =>
    first [rewrite Nat.eqb_refl | rewrite (proj2 (Nat.eqb_neq a b) ltac:(lia))]
  end; try reflexivity.
Qed.

End StageWord.
