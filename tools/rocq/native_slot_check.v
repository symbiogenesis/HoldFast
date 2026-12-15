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

Definition word_entry (st : Stage0State) base len off v rd wr :=
  mkState (st_mem st)
    (fun r => match r with
              | 0 => VCap (mkCapVal true base len base rd wr)
              | 1 => VInt (N.of_nat off) | 2 => VInt v
              | _ => st_regs st r
              end)
    (st_slots st) (st_loans st).

Definition packed (m : nat -> N) p :=
  N.lor (N.lor (m (p + 0)) (N.shiftl (m (p + 1)) 8))
        (N.lor (N.shiftl (m (p + 2)) 16) (N.shiftl (m (p + 3)) 24)).

Definition stored m p v :=
  upd_mem (upd_mem (upd_mem (upd_mem m
    (p + 0) (v mod 256)%N)
    (p + 1) (N.shiftr v 8 mod 256)%N)
    (p + 2) (N.shiftr v 16 mod 256)%N)
    (p + 3) (N.shiftr v 24 mod 256)%N.

Definition read_word st base len off :=
  match eval_stage0 24 calls (emitted_ReadU32 off) (word_entry st base len off 0 true false) with
  | Some (ResOk final) => Some (result final)
  | _ => None
  end.

Lemma word_access p i : i < 4 ->
  (Nat.leb p (p + i) && Nat.ltb (p + i) (p + 4))%bool = true.
Proof. intro L. apply Bool.andb_true_iff. split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia. Qed.

Ltac access_byte p i :=
  let good := fresh "good" in
  pose proof (word_access p i ltac:(lia)) as good;
  let idx := eval compute in (Pos.of_nat i) in
  try (change (Pos.to_nat idx) with i);
  cbn in good; rewrite good; cbn.

Theorem read_word_execution st base len off :
  off + 4 <= len ->
  read_word st base len off = returned st (packed (st_mem st) (base + off)).
Proof.
  intro H. apply Nat.leb_le in H. unfold read_word. cbn. rewrite H. cbn.
  access_byte (base + off) 0.
  access_byte (base + off) 1.
  access_byte (base + off) 2.
  access_byte (base + off) 3. reflexivity.
Qed.

Theorem scan_read_agrees st base len off rows :
  off + 4 <= len ->
  (forall i, i < 4 ->
    st_mem st (base + off + i) = C.scan_meta_byte rows (N.of_nat off + N.of_nat i)) ->
  read_word st base len off = returned st (C.scan_read_u32 rows (N.of_nat off)).
Proof.
  intros extent same. rewrite read_word_execution by assumption. unfold packed.
  rewrite (same 0), (same 1), (same 2), (same 3) by lia.
  change (N.of_nat 0) with 0%N. now rewrite N.add_0_r.
Qed.

Lemma mask_byte v : (N.land v 255 <? 256)%N = true.
Proof. change 255%N with (N.ones 8). rewrite N.land_ones. apply N.ltb_lt, N.mod_lt. discriminate. Qed.

Theorem write_word_execution st base len off v :
  off + 4 <= len ->
  exists final,
    eval_stage0 24 calls (emitted_WriteU32 off) (word_entry st base len off v true true) = Some (ResOk final) /\
    st_mem final = stored (st_mem st) (base + off) v /\
    st_slots final = st_slots st /\ st_loans final = st_loans st.
Proof.
  intro H. apply Nat.leb_le in H. cbn. rewrite H. cbn.
  rewrite mask_byte. cbn. access_byte (base + off) 0.
  rewrite mask_byte. cbn. access_byte (base + off) 1.
  rewrite mask_byte. cbn. access_byte (base + off) 2.
  rewrite mask_byte. cbn. access_byte (base + off) 3.
  eexists. split; [reflexivity |]. cbn [st_mem st_slots st_loans].
  change 255%N with (N.ones 8). rewrite !N.land_ones. split; [reflexivity | split; reflexivity].
Qed.

Lemma packed_little_endian (m : nat -> N) (p : nat) :
  (forall i, i < 4 -> (m (p + i)%nat < 256)%N) ->
  packed m p =
  (m (p + 0)%nat + 256 * m (p + 1)%nat + 65536 * m (p + 2)%nat + 16777216 * m (p + 3)%nat)%N.
Proof.
  intro bytes.
  pose proof (bytes 0 ltac:(lia)). pose proof (bytes 1 ltac:(lia)). pose proof (bytes 2 ltac:(lia)).
  unfold packed. rewrite N.lor_assoc.
  rewrite (C.lor_shifted_byte _ _ 8) by assumption.
  rewrite (C.lor_shifted_byte _ _ 16) by (change (2^8)%N with 256%N; change (2^16)%N with 65536%N; lia).
  rewrite (C.lor_shifted_byte _ _ 24) by
    (change (2^8)%N with 256%N; change (2^16)%N with 65536%N; change (2^24)%N with 16777216%N; lia).
  change (2^8)%N with 256%N. change (2^16)%N with 65536%N. change (2^24)%N with 16777216%N. lia.
Qed.

Lemma stored_bytes m p v :
  (forall i, i < 4 -> (stored m p v (p + i) < 256)%N) /\
  (forall k, k < p \/ p + 4 <= k -> stored m p v k = m k).
Proof.
  unfold stored, upd_mem. split.
  - intros i B. destruct i as [|[|[|[|i]]]]; try lia;
      repeat match goal with
      | |- context[Nat.eqb ?a ?b] => first [rewrite Nat.eqb_refl | rewrite (proj2 (Nat.eqb_neq a b) ltac:(lia))]
      end;
      apply N.mod_lt; discriminate.
  - intros k outside. repeat match goal with
    | |- context[Nat.eqb k ?addr] => rewrite (proj2 (Nat.eqb_neq k addr) ltac:(lia))
    end. reflexivity.
Qed.

Lemma word_roundtrip m p v : (v < 2^32)%N -> packed (stored m p v) p = v.
Proof.
  intro bound. rewrite packed_little_endian by apply stored_bytes.
  unfold stored, upd_mem. repeat match goal with
    | |- context[Nat.eqb ?a ?b] => first [rewrite Nat.eqb_refl | rewrite (proj2 (Nat.eqb_neq a b) ltac:(lia))]
    end.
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

Theorem metadata_word_roundtrip st base len off v :
  off + 4 <= len -> (v < 2^32)%N ->
  exists final,
    eval_stage0 24 calls (emitted_WriteU32 off) (word_entry st base len off v true true) = Some (ResOk final) /\
    read_word final base len off = returned final v /\
    st_slots final = st_slots st /\ st_loans final = st_loans st /\
    (forall k, k < base + off \/ base + off + 4 <= k -> st_mem final k = st_mem st k).
Proof.
  intros extent bound.
  destruct (write_word_execution st base len off v extent) as [final [run [memory [slots loans]]]].
  exists final. split; [exact run |]. split.
  - now rewrite read_word_execution, memory, word_roundtrip.
  - split; [exact slots |]. split; [exact loans |]. rewrite memory. apply stored_bytes.
Qed.

Theorem short_word_refused st base len off v :
  len < off + 4 ->
  eval_stage0 24 calls (emitted_WriteU32 off) (word_entry st base len off v true true) =
    Some (ResTrap (word_entry st base len off v true true) 4) /\
  eval_stage0 24 calls (emitted_ReadU32 off) (word_entry st base len off 0 true false) =
    Some (ResTrap (word_entry st base len off 0 true false) 4).
Proof. intro H. apply Nat.leb_gt in H. cbn. rewrite H. split; reflexivity. Qed.

Definition refused (st : Stage0State) (execution : option StepRes) (code : N) :=
  match execution with
  | Some (ResTrap final reason) =>
      reason = code /\ st_mem final = st_mem st /\
      st_slots final = st_slots st /\ st_loans final = st_loans st
  | _ => False
  end.

Theorem denied_word_access st base len off v :
  off + 4 <= len ->
  refused st (eval_stage0 24 calls (emitted_ReadU32 off) (word_entry st base len off 0 false false)) 2 /\
  refused st (eval_stage0 24 calls (emitted_WriteU32 off) (word_entry st base len off v true false)) 3.
Proof.
  intro H. apply Nat.leb_le in H. cbn. rewrite H. cbn. rewrite mask_byte. repeat split.
Qed.

(* Each writer in the contiguous client fragment has the slice offset
   specialized from that call site's argument. The caller still executes
   the offset addition, argument moves, transitions and four static calls. *)
Definition client_calls (writers : list IRStmt) : FuncEnv := fun id =>
  match id with
  | 5 => ([], emitted_UsizeToU32, 6)
  | 6 => ([], emitted_SlotStateCode, 6)
  | S (S (S (S (S (S (S i)))))) => ([], nth i writers (IRUnknownOp id), 6)
  | _ => calls id
  end.

Definition observe fuel env fragment (st : Stage0State) :=
  match eval_stage0 fuel env fragment st with
  | Some (ResOk final) => Some (st_mem final, st_slots final, st_loans final)
  | _ => None
  end.

Definition commit_run (st : Stage0State) writers fragment :=
  observe 48 (client_calls writers) fragment st.

Lemma observe_next fuel env first rest st mid expected :
  eval_stage0 fuel env first st = Some (ResOk mid) ->
  observe fuel env rest mid = expected ->
  observe (S fuel) env (IRSeq first rest) st = expected.
Proof.
  intros step finish. unfold observe. cbn [eval_stage0]. now rewrite step.
Qed.

Ltac pure_steps :=
  repeat match goal with
  | |- observe (S _) _ (IRSeq (IRValAssign _ _) _) _ = _ =>
    eapply observe_next; [cbn; reflexivity |]
  | |- observe (S _) _ (IRSeq (IRCall 1 _ _) _) _ = _ =>
    eapply observe_next; [cbn; reflexivity |]
  | |- observe (S _) _ (IRSeq (IRCall 6 _ _) _) _ = _ =>
    eapply observe_next; [cbn; reflexivity |]
  end.

Definition publish st base len off request op size :=
  let regs := fun r => match r with
    | 1 => VCap (mkCapVal true base len base true true)
    | 4 => VInt request | 5 => VInt op | 8 => VInt size
    | 11 => VInt (N.of_nat off) | 15 => VInt (wire Writing)
    | _ => st_regs st r end in
  commit_run (mkState (st_mem st) regs (st_slots st) (st_loans st))
    (emitted_Submit_writers off) emitted_Submit_commit.

Definition clear_slot st base len off :=
  let regs := fun r => match r with
    | 1 => VCap (mkCapVal true base len base true true)
    | 8 => VInt (N.of_nat off) | 13 => VInt 0 | 15 => VInt (wire Reclaimed)
    | _ => st_regs st r end in
  commit_run (mkState (st_mem st) regs (st_slots st) (st_loans st))
    (emitted_Take_writers off) emitted_Take_commit.

Definition record_mem m p request op size state :=
  let words := stored (stored (stored m p request) (p + 4) op) (p + 8) size in
  upd_mem (upd_mem words (p + 12) (wire state)) (p + 13) 0.

Ltac write_four base len off :=
  let H := fresh "extent" in
  assert (H : Nat.leb (off + 4) len = true) by (apply Nat.leb_le; lia);
  cbn; rewrite H; cbn;
  try (rewrite mask_byte; cbn); access_byte (base + off) 0;
  try (rewrite mask_byte; cbn); access_byte (base + off) 1;
  try (rewrite mask_byte; cbn); access_byte (base + off) 2;
  try (rewrite mask_byte; cbn); access_byte (base + off) 3; reflexivity.

Ltac write_status base off Hlen :=
  apply Nat.leb_le in Hlen;
  assert (H12 : Nat.leb (base + off) (base + off + 12) = true) by (apply Nat.leb_le; lia);
  assert (H13 : Nat.leb (base + off) (base + off + 13) = true) by (apply Nat.leb_le; lia);
  assert (B12 : Nat.ltb (base + off + 12) (base + off + 16) = true) by (apply Nat.ltb_lt; lia);
  assert (B13 : Nat.ltb (base + off + 13) (base + off + 16) = true) by (apply Nat.ltb_lt; lia);
  cbn in B12, B13; cbn; rewrite Hlen; cbn;
  change (PosDef.Pos.to_nat 12) with 12; rewrite H12, B12; cbn;
  change (PosDef.Pos.to_nat 13) with 13; rewrite H13, B13; cbn; reflexivity.

Theorem publish_execution st base len off request op size :
  off + 16 <= len -> (size < 2^32)%N ->
  publish st base len off request op size =
  Some (record_mem (st_mem st) (base + off) request op size Accepted, st_slots st, st_loans st).
Proof.
  intros extent fits. apply N.ltb_lt in fits. change (2^32)%N with 4294967296%N in fits.
  unfold publish, commit_run, emitted_Submit_commit.
  pure_steps. eapply observe_next; [write_four base len off |].
  pure_steps. eapply observe_next; [write_four base len (off + 4) |].
  pure_steps. eapply observe_next; [cbn; rewrite fits; cbn; reflexivity |].
  eapply observe_next; [write_four base len (off + 8) |].
  pure_steps. eapply observe_next; [write_status base off extent |].
  unfold observe. cbn. rewrite (Nat.add_assoc base off 4), (Nat.add_assoc base off 8).
  change 255%N with (N.ones 8). rewrite !N.land_ones. reflexivity.
Qed.

Theorem clear_execution st base len off :
  off + 16 <= len ->
  clear_slot st base len off =
  Some (record_mem (st_mem st) (base + off) 0 0 0 Free, st_slots st, st_loans st).
Proof.
  intro extent. unfold clear_slot, commit_run, emitted_Take_commit.
  pure_steps. eapply observe_next; [write_four base len off |].
  pure_steps. eapply observe_next; [write_four base len (off + 4) |].
  pure_steps. eapply observe_next; [write_four base len (off + 8) |].
  pure_steps. eapply observe_next; [write_status base off extent |].
  unfold observe. cbn. rewrite (Nat.add_assoc base off 4), (Nat.add_assoc base off 8). reflexivity.
Qed.

Lemma packed_agrees m n p :
  (forall k, p <= k < p + 4 -> m k = n k) -> packed m p = packed n p.
Proof.
  intro same. unfold packed.
  rewrite (same (p + 0)), (same (p + 1)), (same (p + 2)), (same (p + 3)) by lia.
  reflexivity.
Qed.

Theorem record_layout m p request op size state :
  (request < 2^32)%N -> (op < 2^32)%N -> (size < 2^32)%N ->
  let final := record_mem m p request op size state in
  packed final p = request /\ packed final (p + 4) = op /\ packed final (p + 8) = size /\
  final (p + 12) = wire state /\ final (p + 13) = 0%N /\
  (forall k, k < p \/ p + 14 <= k -> final k = m k).
Proof.
  intros rid opcode count. unfold record_mem. cbv zeta.
  repeat split.
  - rewrite <- (word_roundtrip m p request rid) at 2.
    apply packed_agrees. intros k range. unfold upd_mem at 1 2.
    rewrite (proj2 (Nat.eqb_neq k (p + 13)) ltac:(lia)).
    rewrite (proj2 (Nat.eqb_neq k (p + 12)) ltac:(lia)).
    rewrite (proj2 (stored_bytes _ (p + 8) _) k) by lia.
    apply stored_bytes. lia.
  - etransitivity; [|apply word_roundtrip; exact opcode].
    apply packed_agrees. intros k range. unfold upd_mem at 1 2.
    rewrite (proj2 (Nat.eqb_neq k (p + 13)) ltac:(lia)).
    rewrite (proj2 (Nat.eqb_neq k (p + 12)) ltac:(lia)).
    apply stored_bytes. lia.
  - etransitivity; [|apply word_roundtrip; exact count].
    apply packed_agrees. intros k range. unfold upd_mem at 1 2.
    rewrite (proj2 (Nat.eqb_neq k (p + 13)) ltac:(lia)).
    rewrite (proj2 (Nat.eqb_neq k (p + 12)) ltac:(lia)). reflexivity.
  - unfold upd_mem at 1 2. rewrite (proj2 (Nat.eqb_neq (p + 12) (p + 13)) ltac:(lia)).
    now rewrite Nat.eqb_refl.
  - unfold upd_mem at 1. now rewrite Nat.eqb_refl.
  - intros k outside. unfold upd_mem at 1 2.
    rewrite (proj2 (Nat.eqb_neq k (p + 13)) ltac:(lia)).
    rewrite (proj2 (Nat.eqb_neq k (p + 12)) ltac:(lia)).
    rewrite (proj2 (stored_bytes _ (p + 8) _) k) by lia.
    rewrite (proj2 (stored_bytes _ (p + 4) _) k) by lia.
    apply stored_bytes. lia.
Qed.

Theorem record_readback st m base len off request op size state :
  off + 16 <= len ->
  (request < 2^32)%N -> (op < 2^32)%N -> (size < 2^32)%N ->
  st_mem st = record_mem m (base + off) request op size state ->
  read_word st base len off = returned st request /\
  read_word st base len (off + 4) = returned st op /\
  read_word st base len (off + 8) = returned st size.
Proof.
  intros extent rid opcode count memory.
  destruct (record_layout m (base + off) request op size state rid opcode count)
    as [request_read [op_read [size_read _]]].
  rewrite !read_word_execution by lia.
  rewrite memory, (Nat.add_assoc base off 4), (Nat.add_assoc base off 8).
  now rewrite request_read, op_read, size_read.
Qed.

Theorem disjoint_records m base index other i request op size state :
  (request < 2^32)%N -> (op < 2^32)%N -> (size < 2^32)%N ->
  index <> other -> i < 16 ->
  record_mem m (base + index * 16) request op size state (base + other * 16 + i) =
  m (base + other * 16 + i).
Proof.
  intros rid opcode count different byte.
  destruct (record_layout m (base + index * 16) request op size state rid opcode count)
    as [_ [_ [_ [_ [_ outside]]]]].
  apply outside. lia.
Qed.

End NativeSlots.
