(* SPDX-License-Identifier: Apache-2.0 *)
(* Select the complete specialized LowByte leaf of the [copy service](../../examples/copy_service.hf).
   No frame slot is read or written, so its local frame requires no backing traffic. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_bank
  native_stage0_machine native_stage0_realization native_stage0_window native_stage0_return
  native_stage0_overflow native_stage0_arguments native_stage0_destination native_stage0_activation
  native_stage0_link native_stage0_cursors native_stage0_invoke packet_steps.
Import NativeStage0IR StageBank StageMachine ListNotations PacketBlock.
Local Open Scope N_scope.

Module StageLowByte.
Import StageActivation StageLink.
Module R := StageRealization.
Module K := StageCursors.

Definition body :=
  IRFrame [SlotInt;SlotInt]
    (IRSeq (IRValAssign 5 (EBin BAnd (EVar 0) (EConst 255)))
      (IRSeq (IRValAssign 1 (EVar 5)) (IRValAssign 6 (EVar 1)))).
Definition value x := VInt (x mod 256).
Definition update a x :=
  mkState (st_mem a) (upd_reg (upd_reg (upd_reg (st_regs a) 5 (value x)) 1 (value x)) 6 (value x))
    (st_slots a) (st_loans a).
Definition final compact b x :=
  StageMachine.write compact (StageMachine.write compact
    (StageMachine.write compact b 5 (value x)) 1 (value x)) 6 (value x).

Lemma mask x : N.land x 255 = x mod 256.
Proof. change 255 with (N.ones 8). rewrite N.land_ones. reflexivity. Qed.

Theorem source p d env a log x :
  st_regs a 0%nat = VInt x ->
  StageGuard.run p (4+d) env body a log = Some (ResOk (update a x),log).
Proof.
  intros input. cbn [Nat.add body StageGuard.run StageGuard.gate StageTrace.traced
    eval_stage0 eval_expr with_slots st_regs]. rewrite input. unfold eval_binop. rewrite mask.
  reflexivity.
Qed.

Theorem registers compact a b x log :
  R.same compact [] 7 a b ->
  R.outcome compact [] 7 (Some (ResOk (update a x),log)) (Some (Done,final compact b x,log)).
Proof.
  intros [m [l [regs' slots]]]. split; [reflexivity|]. split; [|exact I].
  split; [exact m|]. split; [exact l|]. split; [|exact slots].
  unfold final,update. cbn [st_regs StageMachine.write regs].
  repeat apply R.updated. exact regs'.
Qed.

Definition code := [0x0ff47693;0x68493;0x48713].
Definition routine := code ++ [ret].
Definition exit s y := assign (assign (assign s 13 (C.Scalar y)) 9 (C.Scalar y)) 14 (C.Scalar y).

Lemma moves s x :
  P.stopped s = false -> P.bank s 8 = C.Scalar x ->
  Block code s (exit s (x mod 256)).
Proof.
  intros running input. pose (y := x mod 256).
  assert (small : y < 2^64) by (unfold y; pose proof (N.mod_lt x 256 ltac:(discriminate)); lia).
  assert (copy : C.advance y 0 = y) by (unfold C.advance; rewrite N.add_0_r; now apply N.mod_small).
  assert (ok : P.valid (C.Scalar y) = true) by (apply N.ltb_lt; assumption).
  pose (a := assign s 13 (C.Scalar y)).
  pose (b := assign a 9 (C.Scalar y)).
  apply (Next s _ [P.Register 13 0 y] a); [assumption| |reflexivity|].
  - change (P.write s (P.pc s+4) (P.returns s) 13
        (P.compute 0x0ff47693 (P.bank s 8) (P.bank s 31)) = Some ([P.Register 13 0 y],a)).
    rewrite input.
    change (P.write s (P.pc s+4) (P.returns s) 13 (C.Scalar (N.land x 255)) =
      Some ([P.Register 13 0 y],a)).
    unfold P.write. rewrite mask. fold y. rewrite ok. reflexivity.
  - apply (Next a _ [P.Register 9 0 y] b); [reflexivity| |reflexivity|].
    + change (P.write a (P.pc a+4) (P.returns a) 9 (C.Scalar (C.advance y 0)) =
        Some ([P.Register 9 0 y],b)). unfold P.write. rewrite copy,ok. reflexivity.
    + apply (Next b _ [P.Register 14 0 y] (assign b 14 (C.Scalar y))); [reflexivity| |reflexivity|constructor].
      change (P.write b (P.pc b+4) (P.returns b) 14 (C.Scalar (C.advance y 0)) =
        Some ([P.Register 14 0 y],assign b 14 (C.Scalar y))). unfold P.write. rewrite copy,ok. reflexivity.
Qed.

Theorem represents compact n pos b s x :
  StageReturn.represents 7 (regs b) s ->
  O.fits n 7 pos Done (final compact b x) (exit s (x mod 256)).
Proof.
  intro active. split.
  - assert (ok : P.valid (C.Scalar (x mod 256)) = true).
    { apply N.ltb_lt. pose proof (N.mod_lt x 256 ltac:(discriminate)). lia. }
    intros r hit. pose proof (active r hit) as initial.
    do 7 (destruct hit as [<-|hit]; [destruct compact; solve [exact initial|split; [reflexivity|exact ok]]|]).
    contradiction.
  - unfold O.represents,window. intros i range. lia.
Qed.

Lemma loaded text dest :
  located text dest routine -> located text dest code /\ P.fetch text (dest + 12) = Some ret.
Proof.
  intros [pre [post [-> ->]]]. split.
  - exists pre,(ret::post). now split.
  - replace (P.F.base + P.F.extent pre + 12) with (P.F.base + P.F.extent (pre ++ code))
      by (unfold P.F.extent; rewrite length_app; change (length code) with 3%nat; lia).
    rewrite <- (fetch_next (pre ++ code) ret post), <- app_assoc.
    reflexivity.
Qed.

End StageLowByte.
