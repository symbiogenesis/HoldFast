(* SPDX-License-Identifier: Apache-2.0 *)

(* Independent execution checks for the two [packet functions](../../examples/first_slice.hf)
   that are outside the validator's call graph. *)
From Stdlib Require Import Lists.List NArith.NArith.
Require Import native_stage0_ir native_stage0_trace emitted_packet native_packet.
Import ListNotations NativeStage0IR StageTrace.

Module PacketHelpers.

Definition input capacity :=
  mkState (fun _ => 255%N)
    (fun i => if Nat.eqb i 0 then VCap (NativePacket.span 2 capacity true) else VInt (N.of_nat i))
    (init_frame_slots [SlotCap]) (fun _ => true).

Definition observe code st :=
  match traced 48 NativePacket.calls code st [] with
  | Some (ResOk after, log) =>
    Some (0%N, st_regs after 2, rev log, st_slots after 0, st_loans after 0)
  | Some (ResTrap after err, log) =>
    Some (err, st_regs after 2, rev log, st_slots after 0, st_loans after 0)
  | _ => None
  end.

Definition original := st_slots (input 8) 0.

Theorem eight_writes :
  observe emitted_WritePacket8 (input 8) =
    Some (0%N, VInt 2, [Write 2 1; Write 3 2; Write 4 3; Write 5 4;
      Write 6 5; Write 7 6; Write 8 7; Write 9 8], original, true) /\
  observe emitted_WritePacket8 (input 7) =
    Some (3%N, VInt 2, [Write 2 1; Write 3 2; Write 4 3; Write 5 4;
      Write 6 5; Write 7 6; Write 8 7], original, true).
Proof. vm_compute. split; reflexivity. Qed.

Definition header capacity :=
  observe (emitted_PrepareSliceHeader capacity) (input capacity).

Theorem clear_and_narrow :
  header 9 =
    Some (0%N, VCap (NativePacket.span 2 4 false),
      [Write 2 0; Write 3 0; Write 4 0; Write 5 0; Write 6 0;
       Write 7 0; Write 8 0; Write 9 0; Write 10 0; Write 2 86; Write 5 1], original, true) /\
  header 3 =
    Some (3%N, VInt 2, [Write 2 0; Write 3 0; Write 4 0; Write 2 86], original, true).
Proof. vm_compute. split; reflexivity. Qed.

End PacketHelpers.
