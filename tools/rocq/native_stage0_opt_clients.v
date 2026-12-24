(* SPDX-License-Identifier: Apache-2.0 *)
(* Compare [independently projected clients](../toolchain/native_stage0_opt_replay.py)
   including their static callees. Input and output units use the same labels. *)
From Stdlib Require Import Lists.List NArith.NArith.
Require Import native_stage0_ir native_stage0_opt.
Require Import native_packet native_slot_check.
Require packet_probe slots_probe.
Import ListNotations NativeStage0IR NativeStage0Opt.
Open Scope nat_scope.

Module NativeOptClients.

Definition packet_calls : FuncEnv := fun id =>
  match id with
  | 0 => ([], packet_probe.emitted_ComputePacketChecksum, 5)
  | 1 => ([], packet_probe.emitted_CopyPacketToDst, 5)
  | _ => ([], IRUnknownOp id, 0)
  end.

Theorem packet_translation :
  same_results packet_calls packet_probe.emitted_PrepareAndValidatePacket
    NativePacket.calls emitted_packet.emitted_PrepareAndValidatePacket.
Proof.
  apply validate_translation; [intros [|[|id]] | ]; reflexivity.
Qed.

Module P := NativePacket.
Module C := NativePacket.C.

Local Opaque eval_stage0.

Lemma transfer_observation before after st fuel observed :
  same_results packet_calls before P.calls after ->
  P.observe (eval_stage0 fuel P.calls after st) = Some observed ->
  exists depth, P.observe (eval_stage0 depth packet_calls before st) = Some observed.
Proof.
  intros same ok.
  destruct (eval_stage0 fuel P.calls after st) as [r|] eqn:Ev; [|discriminate].
  destruct (proj2 (same st r) (ex_intro _ _ Ev)) as [depth replay].
  exists depth. now rewrite replay.
Qed.

Definition probe_entry st inp :=
  P.entry st (P.base (C.pi_destination inp)) (C.pi_dst_len inp)
    (P.base (C.pi_packet inp)) (C.pi_pkt_len inp).

Theorem packet_execution model st inp :
  C.erase_proof_steps (C.core_steps model) = C.canonical_runtime_steps ->
  P.linked (st_mem st) inp ->
  exists exit fuel,
    C.es_exited (C.eval_authored_core model inp) = Some exit /\
    P.invoke st inp = Some (P.wire (P.base (C.pi_destination inp)) exit,
      P.after (st_mem st) inp, st_slots st, st_loans st) /\
    P.observe (eval_stage0 fuel packet_calls packet_probe.emitted_PrepareAndValidatePacket
      (probe_entry st inp)) = P.invoke st inp.
Proof.
  intros canonical bytes.
  destruct (P.authored_execution model st inp canonical bytes) as [exit [source run]].
  destruct (transfer_observation _ _ (probe_entry st inp) 48 _ packet_translation run)
    as [fuel replay].
  exists exit, fuel. split; [exact source|]. split; [exact run|].
  now rewrite run.
Qed.

Definition before_calls : FuncEnv := fun id =>
  ([], match id with
       | 0 => slots_probe.emitted_CanTransitionSlot
       | 1 => slots_probe.emitted_StepSlotTransition
       | 2 => slots_probe.emitted_DecodeSlotState
       | 3 => slots_probe.emitted_RingOccupancy
       | 4 => slots_probe.emitted_LowByte
       | _ => IRUnknownOp id
       end, 6).

Theorem view_translation :
  same_results before_calls slots_probe.emitted_ViewValid NativeSlots.calls emitted_slots.emitted_ViewValid.
Proof.
  apply validate_translation; [intros [|[|[|[|[|id]]]]] | ]; reflexivity.
Qed.

Theorem slot_translation :
  checked_translation slots_probe.emitted_SlotIndex emitted_slots.emitted_SlotIndex.
Proof. apply validate_statement; reflexivity. Qed.

Theorem occupancy_translation :
  checked_translation slots_probe.emitted_RingOccupancy emitted_slots.emitted_RingOccupancy.
Proof. apply validate_statement; reflexivity. Qed.

Theorem checksum_translation :
  checked_translation packet_probe.emitted_ComputePacketChecksum emitted_packet.emitted_ComputePacketChecksum.
Proof. apply validate_statement; reflexivity. Qed.

Theorem validator_translation :
  checked_translation packet_probe.emitted_PrepareAndValidatePacket emitted_packet.emitted_PrepareAndValidatePacket.
Proof. apply validate_statement; reflexivity. Qed.

Module S := NativeSlots.

Definition probe_returns code initial value :=
  exists fuel final,
    eval_stage0 fuel before_calls code initial = Some (ResOk final) /\
    Some (S.result final) = S.returned initial value.

Lemma transfer_return before after initial value :
  same_results before_calls before S.calls after ->
  S.run after initial = S.returned initial value ->
  probe_returns before initial value.
Proof.
  intros same ok. unfold S.run in ok.
  destruct (eval_stage0 12 S.calls after initial) as [[final| |]|] eqn:Ev; try discriminate.
  destruct (proj2 (same initial (ResOk final)) (ex_intro _ _ Ev)) as [fuel run].
  exists fuel, final. now split.
Qed.

Theorem view_execution st produced consumed :
  probe_returns slots_probe.emitted_ViewValid (S.scalar st produced consumed)
    (bool_to_N (S.C.scan_occupancy produced consumed <=? S.C.CAPACITY)%N).
Proof.
  eapply transfer_return; [exact view_translation | exact (S.view_valid_total st produced consumed)].
Qed.

Theorem slot_execution st index :
  probe_returns slots_probe.emitted_SlotIndex (S.scalar st index 0) (S.C.slot_index index).
Proof.
  apply (transfer_return _ emitted_slots.emitted_SlotIndex).
  - apply validate_translation; [intros [|[|[|[|[|id]]]]] | ]; reflexivity.
  - exact (S.slot_index_total st index).
Qed.

End NativeOptClients.
