(* SPDX-License-Identifier: Apache-2.0 *)
(* Interpret the [projected slot frames](../toolchain/native_slot_replay.py)
   under the [Stage 0 semantics](native_stage0_ir.v). *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import native_stage0_ir emitted_slots copy_service_laws.
Import NativeStage0IR ListNotations.
Open Scope nat_scope.

Module NativeSlots.

Inductive State := Free | Writing | Submitted | Accepted | Terminal | Reclaimed.

Definition wire (s : State) : N :=
  match s with
  | Free => 0 | Writing => 1 | Submitted => 2 | Accepted => 3 | Terminal => 4 | Reclaimed => 5
  end.

Definition allowed (s next : State) (readers : N) : bool :=
  match s, next with
  | Free, Writing | Writing, Submitted | Submitted, Accepted
  | Accepted, Terminal | Reclaimed, Free => true
  | Terminal, Reclaimed => N.eqb readers 0
  | _, _ => false
  end.

Definition calls : FuncEnv := fun id =>
  ([], match id with
       | 0 => emitted_CanTransitionSlot
       | 1 => emitted_StepSlotTransition
       | 2 => emitted_DecodeSlotState
       | 3 => emitted_RingOccupancy
       | 4 => emitted_LowByte
       | _ => IRUnknownOp id
       end, 6).
Definition input (st : Stage0State) (s next : State) (readers : N) :=
  mkState (st_mem st)
    (fun r => match r with
              | 0 => VInt (wire s) | 1 => VInt (wire next)
              | 2 => VInt readers | _ => st_regs st r
              end)
    (st_slots st) (st_loans st).

(* Equality of this observation preserves arbitrary caller slots, loans and
   memory. Traps, errors and fuel exhaustion cannot equal a successful result. *)
Definition result (s : Stage0State) :=
  (st_regs s 6, st_mem s, st_slots s, st_loans s).
Definition run (code : IRStmt) (st : Stage0State) :=
  match eval_stage0 12 calls code st with
  | Some (ResOk final) => Some (result final)
  | _ => None
  end.
Definition returned (st : Stage0State) (v : N) :=
  Some (VInt v, st_mem st, st_slots st, st_loans st).

Module C := CopyServiceLaws.

Definition scalar (st : Stage0State) (x y : N) :=
  mkState (st_mem st)
    (fun r => match r with 0 => VInt x | 1 => VInt y | _ => st_regs st r end)
    (st_slots st) (st_loans st).

(* Evaluate the projected expressions without unfolding the arithmetic
   until it can be compared with the [copy service laws](copy_service_laws.v). *)
Ltac evaluate_scalar :=
  cbv [run result scalar returned calls eval_stage0 eval_expr eval_binop st_regs st_mem st_slots st_loans
       upd_reg init_callee_regs_list with_slots Nat.eqb emitted_RingOccupancy emitted_ViewValid
       emitted_SlotIndex emitted_UsizeToU32 emitted_LowByte].

Local Open Scope N_scope.

Theorem occupancy_total st produced consumed :
  run emitted_RingOccupancy (scalar st produced consumed) =
  returned st (C.scan_occupancy produced consumed).
Proof.
  evaluate_scalar. change 4294967295 with (N.ones 32). rewrite N.land_ones.
  unfold C.scan_occupancy. change 4294967296 with (2^32).
  destruct (N.leb _ 255); reflexivity.
Qed.

Theorem wire_occupancy st produced consumed :
  consumed < C.INDEX_SPAN ->
  run emitted_RingOccupancy (scalar st produced consumed) =
  returned st (C.ring_occupancy produced consumed).
Proof. intro bound. now rewrite occupancy_total, C.scan_occupancy_exact. Qed.

Theorem counter_occupancy st produced consumed :
  consumed < 2^32 ->
  run emitted_RingOccupancy (scalar st produced consumed) =
  returned st (C.ring_occupancy produced (consumed mod 256)).
Proof.
  intro bound. rewrite occupancy_total.
  unfold C.scan_occupancy, C.ring_occupancy, C.INDEX_SPAN.
  change 255 with (N.ones 8). rewrite N.land_ones. change (N.ones 8) with 255.
  change (2^32) with (16777216 * 256) in *. change (2^8) with 256.
  rewrite C.mod_multiple_low by discriminate.
  pose proof (N.div_mod consumed 256 ltac:(discriminate)).
  pose proof (N.mod_lt consumed 256 ltac:(discriminate)).
  assert (consumed / 256 < 16777216) by (apply N.Div0.div_lt_upper_bound; exact bound).
  replace (produced + 16777216 * 256 - consumed)
    with (produced + 256 - consumed mod 256 + (16777215 - consumed / 256) * 256) by nia.
  rewrite N.Div0.mod_add.
  pose proof (N.mod_lt (produced + 256 - consumed mod 256) 256 ltac:(discriminate)).
  assert (fits : ((produced + 256 - consumed mod 256) mod 256 <=? 255) = true) by (apply N.leb_le; lia).
  now rewrite fits.
Qed.

Theorem wraparound_distance st consumed distance :
  consumed < C.INDEX_SPAN -> distance <= C.CAPACITY ->
  run emitted_RingOccupancy (scalar st ((consumed + distance) mod C.INDEX_SPAN) consumed) =
  returned st distance.
Proof. intros. now rewrite wire_occupancy, C.occupancy_wrap_exact. Qed.

Theorem view_valid_total st produced consumed :
  run emitted_ViewValid (scalar st produced consumed) =
  returned st (bool_to_N (C.scan_occupancy produced consumed <=? C.CAPACITY)).
Proof.
  evaluate_scalar. change 4294967295 with (N.ones 32). rewrite N.land_ones.
  unfold C.scan_occupancy. change 4294967296 with (2^32).
  destruct (N.leb _ 255); reflexivity.
Qed.

Theorem slot_index_total st index :
  run emitted_SlotIndex (scalar st index 0) = returned st (C.slot_index index).
Proof.
  evaluate_scalar. unfold C.slot_index, C.CAPACITY.
  change 63 with (N.ones 6). rewrite N.land_ones. change (2^6) with 64.
  rewrite (proj2 (N.ltb_lt _ _) (N.mod_lt index 64 ltac:(discriminate))). reflexivity.
Qed.

Theorem payload_limit_total st op :
  run emitted_PayloadLimit (scalar st op 0) = returned st (C.payload_limit op).
Proof. destruct op as [|[[[]|[]|]|[[]|[]|]|]]; reflexivity. Qed.

Theorem low_byte_total st value :
  run emitted_LowByte (scalar st value 0) = returned st (value mod 256).
Proof.
  evaluate_scalar. change 255 with (N.ones 8). rewrite N.land_ones. change (2^8) with 256.
  rewrite (proj2 (N.ltb_lt _ _) (N.mod_lt value 256 ltac:(discriminate))). reflexivity.
Qed.

Theorem usize_conversion_total st value :
  run emitted_UsizeToU32 (scalar st value 0) =
  returned st (if value <? 2^32 then value else 0).
Proof. evaluate_scalar. change 4294967296 with (2^32). destruct (value <? 2^32); reflexivity. Qed.

Local Close Scope N_scope.

Theorem slot_guard_terminates : forall st s next readers,
  run emitted_CanTransitionSlot (input st s next readers) =
  returned st (bool_to_N (allowed s next readers)).
Proof. intros st [] [] []; reflexivity. Qed.

Theorem slot_step_terminates : forall st s next readers,
  run emitted_StepSlotTransition (input st s next readers) =
  returned st (wire (if allowed s next readers then next else s)).
Proof. intros st [] [] []; reflexivity. Qed.

Theorem live_readers_prevent_reclamation : forall st readers next,
  readers <> 0%N ->
  run emitted_StepSlotTransition (input st Terminal next readers) =
  returned st (wire Terminal).
Proof. intros st [] [] H; rewrite slot_step_terminates; congruence || reflexivity. Qed.

Theorem slot_encoding : forall st s,
  run emitted_SlotStateCode (input st s Free 0) = returned st (wire s).
Proof. intros st []; reflexivity. Qed.

Theorem slot_decode_roundtrip : forall st s,
  run emitted_DecodeSlotState (input st s Free 0) = returned st (wire s).
Proof. intros st []; reflexivity. Qed.

Definition decode (n : N) :=
  match n with
  | 1%N => Writing | 2%N => Submitted | 3%N => Accepted
  | 4%N => Terminal | 5%N => Reclaimed | _ => Free
  end.

Theorem slot_decode_total : forall st n,
  run emitted_DecodeSlotState
    (mkState (st_mem st) (upd_reg (st_regs st) 0 (VInt n)) (st_slots st) (st_loans st)) =
  returned st (wire (decode n)).
Proof.
  intros st [|p]; [reflexivity |].
  destruct p as [p|p|]; try reflexivity.
  all: destruct p as [q|q|]; try reflexivity.
  all: destruct q; reflexivity.
Qed.

Definition meta_entry (st : Stage0State) base len off code readers :=
  mkState (st_mem st)
    (fun r => match r with
              | 0 => VCap (mkCapVal true base len base true true)
              | 1 => VInt (N.of_nat off) | 2 => VInt code | 3 => VInt readers
              | _ => st_regs st r
              end)
    (st_slots st) (st_loans st).

Definition meta_mem (st : Stage0State) base off code readers :=
  upd_mem (upd_mem (st_mem st) (base + off + 12) code) (base + off + 13) readers.

Definition meta_run st base len off code readers :=
  match eval_stage0 12 calls (emitted_WriteSlotStateBytes off) (meta_entry st base len off code readers) with
  | Some (ResOk final) => Some (st_mem final, st_slots final, st_loans final)
  | _ => None
  end.

Theorem metadata_execution : forall st base len off code readers,
  off + 16 <= len ->
  meta_run st base len off code readers =
    Some (meta_mem st base off code readers, st_slots st, st_loans st).
Proof.
  intros st base len off code readers Hlen.
  apply Nat.leb_le in Hlen.
  assert (H12 : Nat.leb (base + off) (base + off + 12) = true) by (apply Nat.leb_le; lia).
  assert (H13 : Nat.leb (base + off) (base + off + 13) = true) by (apply Nat.leb_le; lia).
  assert (B12 : Nat.ltb (base + off + 12) (base + off + 16) = true) by (apply Nat.ltb_lt; lia).
  assert (B13 : Nat.ltb (base + off + 13) (base + off + 16) = true) by (apply Nat.ltb_lt; lia).
  cbn in B12, B13.
  unfold meta_run. cbn. rewrite Hlen. cbn.
  change (PosDef.Pos.to_nat 12) with 12. rewrite H12, B12. cbn.
  change (PosDef.Pos.to_nat 13) with 13. rewrite H13, B13. reflexivity.
Qed.

Theorem metadata_writes_and_frame : forall st base len off code readers,
  off + 16 <= len ->
  exists m, meta_run st base len off code readers = Some (m, st_slots st, st_loans st) /\
    m (base + off + 12) = code /\ m (base + off + 13) = readers /\
    (forall k, k <> base + off + 12 -> k <> base + off + 13 -> m k = st_mem st k).
Proof.
  intros st base len off code readers Hlen. rewrite metadata_execution by assumption.
  eexists. split; [reflexivity |]. unfold meta_mem, upd_mem.
  assert (H : Nat.eqb (base + off + 12) (base + off + 13) = false) by (apply Nat.eqb_neq; lia).
  rewrite H, !Nat.eqb_refl. repeat split.
  intros k A B. apply Nat.eqb_neq in A. apply Nat.eqb_neq in B. now rewrite A, B.
Qed.

Theorem short_metadata_refused : forall st base len off code readers,
  len < off + 16 ->
  eval_stage0 12 calls (emitted_WriteSlotStateBytes off) (meta_entry st base len off code readers) =
  Some (ResTrap (meta_entry st base len off code readers) 4).
Proof.
  intros st base len off code readers H. apply Nat.leb_gt in H.
  cbn. rewrite H. reflexivity.
Qed.

(* At the start of the reader load the checked metadata view has already
   been narrowed. The two scratch registers are above the 17 caller slots. *)
Definition take_entry (st : Stage0State) base readable :=
  mkState (st_mem st)
    (upd_reg (st_regs st) 12 (VCap (mkCapVal true base 16 base readable false)))
    (st_slots st) (st_loans st).

Theorem take_requires_read_permission : forall st base,
  eval_stage0 24 calls emitted_take_guard (take_entry st base false) =
    Some (ResTrap (take_entry st base false) 2).
Proof. reflexivity. Qed.

Definition take_result (st : Stage0State) (proceed : bool) :=
  Some (proceed, st_mem st, st_slots st, st_loans st).

Definition take_run st base :=
  match eval_stage0 24 calls emitted_take_guard (take_entry st base true) with
  | Some (ResErrExit final 0%N) => take_result final false
  | Some (ResOk final) => take_result final true
  | _ => None
  end.

Theorem take_reclaim_guard : forall st base,
  st_mem st (base + 12) = wire Accepted ->
  take_run st base = take_result st (N.eqb (st_mem st (base + 13)) 0).
Proof.
  intros st base Hstate.
  assert (H12 : Nat.leb base (base + 12) = true) by (apply Nat.leb_le; lia).
  assert (H13 : Nat.leb base (base + 13) = true) by (apply Nat.leb_le; lia).
  assert (B12 : Nat.ltb (base + 12) (base + 16) = true) by (apply Nat.ltb_lt; lia).
  assert (B13 : Nat.ltb (base + 13) (base + 16) = true) by (apply Nat.ltb_lt; lia).
  cbn in B12, B13. unfold take_run. cbn.
  change (PosDef.Pos.to_nat 13) with 13. change (PosDef.Pos.to_nat 12) with 12.
  first [rewrite H13, B13 | rewrite H12, B12]. cbn.
  first [rewrite H13, B13 | rewrite H12, B12].
  cbn [st_mem]. rewrite Hstate. destruct (st_mem st (base + 13)); reflexivity.
Qed.

End NativeSlots.
