(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith Lia.
Require Import packet_entry_exclusion packet_entry_bridge packet_span_layout.
Import ListNotations.

(* A memory-free fragment for the [linked guard](../toolchain/packet_protected.py#assembly).
   Argument fields are supplied by the capability interpretation. The only
   writable temporaries are t0, t1, t2 and t3. A taken conditional branch
   always executes the same two-word refusal and returns to the caller. *)
Module PacketGuardWords.
Module E := PacketEntryExclusion.
Module B := PacketEntryBridge.
Module L := PacketSpanLayout.
Local Open Scope N_scope.

Inductive Argument := Arena | Result | Destination | Packet.
Inductive Field := Tag | Sealed | Base | Cursor | Bound | Permission.
Inductive Register := T0 | T1 | T2 | T3.
Inductive Op :=
  | Inspect (a : Argument) (field : Field) (rd : Register)
  | Literal (n : N)
  | LowBits
  | Advance (n : N)
  | BranchZero | BranchNonzero | BranchDifferent (rs : Register) | BranchBelow.

Definition argument a args :=
  match a with
  | Arena => E.ea_arena args | Result => E.ea_result args
  | Destination => E.ea_dst args | Packet => E.ea_pkt args
  end.

Definition projection field :=
  match field with
  | Tag => E.arg_tag | Sealed => E.arg_sealed | Base => E.arg_base
  | Cursor => E.arg_addr | Bound => E.arg_len | Permission => E.arg_perm
  end.

Record Registers := regs { t0 : N; t1 : N; t2 : N; t3 : N }.

Definition fetch reg r :=
  match reg with T0 => t0 r | T1 => t1 r | T2 => t2 r | T3 => t3 r end.

Definition put reg x r :=
  match reg with
  | T0 => regs x (t1 r) (t2 r) (t3 r)
  | T1 => regs (t0 r) x (t2 r) (t3 r)
  | T2 => regs (t0 r) (t1 r) x (t3 r)
  | T3 => regs (t0 r) (t1 r) (t2 r) x
  end.

Fixpoint run (ops : list Op) args r : bool :=
  match ops with
  | [] => true
  | op :: rest =>
    match op with
    | Inspect a f rd => run rest args (put rd (projection f (argument a args)) r)
    | Literal n => run rest args (put T2 n r)
    | LowBits => run rest args (put T0 (t1 r mod 8) r)
    | Advance n => run rest args (put T3 ((t1 r + n) mod 2^64) r)
    | BranchZero => negb (t0 r =? 0) && run rest args r
    | BranchNonzero => (t0 r =? 0) && run rest args r
    | BranchDifferent rs => (t0 r =? fetch rs r) && run rest args r
    | BranchBelow => (t3 r <=? t1 r) && run rest args r
    end
  end.

Definition block a size mask compare_previous :=
  [Inspect a Tag T0; BranchZero; Inspect a Sealed T0; BranchNonzero;
   Inspect a Base T1; Inspect a Cursor T0; BranchDifferent T1; LowBits; BranchNonzero;
   Inspect a Bound T0; Literal size; BranchDifferent T2;
   Inspect a Permission T0; Literal mask; BranchDifferent T2] ++
  (if compare_previous : bool then [BranchBelow] else []) ++ [Advance size].

Definition program :=
  block Arena 136 6 false ++ block Result 56 6 true ++
  block Destination 40 6 true ++ block Packet 40 2 true.

(* Independent encoding for the four argument registers and scratch registers.
   All conditional displacements are positive and below 2,048. The component
   can start before the raw wrapper, so its final jump needs the J format. *)
Definition regno reg : N :=
  match reg with T0 => 5 | T1 => 6 | T2 => 7 | T3 => 28 end.

Definition argno a : N :=
  match a with Arena => 10 | Result => 11 | Destination => 12 | Packet => 13 end.

Definition selector f : N :=
  match f with
  | Tag => 0xfe4 | Sealed => 0xfe5 | Base => 0xfe2
  | Cursor => 0xfef | Bound => 0xfe3 | Permission => 0xfe0
  end.

Definition branch funct x y delta :=
  0x63 + (delta mod 32) * 128 + funct * 4096 + x * 32768 +
  y * 2^20 + (delta / 32) * 2^25.

Definition encode op delta :=
  match op with
  | Inspect a f rd => 0x5b + regno rd * 128 + argno a * 32768 + selector f * 2^20
  | Literal n => 0x39b + n * 2^20
  | LowBits => 0x00737293
  | Advance n => 0x30e13 + n * 2^20
  | BranchZero => branch 0 5 0 delta
  | BranchNonzero => branch 1 5 0 delta
  | BranchDifferent rs => branch 1 5 (regno rs) delta
  | BranchBelow => branch 6 6 28 delta
  end.

Definition jump delta :=
  0x6f + (delta mod 2048) * 2^20 + ((delta / 2048) mod 2) * 2^20 +
  (delta / 4096) * 4096.

Fixpoint encode_ops (ops : list Op) delta :=
  match ops with
  | [] => []
  | op :: more => encode op delta :: encode_ops more (delta - 4)
  end.

Definition jump_offset := 4 * N.of_nat (length program).
Definition words guard raw :=
  encode_ops program (jump_offset + 4) ++
  [jump (raw - (guard + jump_offset)); 0x0010051b; 0x00008067].

Lemma end_exact c size :
  B.address_bounded c -> size <= 136 ->
  (E.arg_base c + size) mod 2^64 = E.arg_base c + size.
Proof.
  unfold B.address_bounded. intros bound small. apply N.mod_small.
  assert (2^36 + 136 < 2^64) by (vm_compute; reflexivity). lia.
Qed.

Theorem guard_decision args initial :
  B.call_address_bounded args ->
  (if run program args initial then E.ReachRaw else E.ExitRefuse 1) =
  E.run_entry_guard args.
Proof.
  intros [ha [hr [hd hp]]].
  unfold program, block, E.run_entry_guard, E.guard_args_nonoverlapping, E.guard_arg_ok,
    E.ARENA_SIZE, E.RESULT_SIZE, E.DST_DESC_SIZE, E.PKT_DESC_SIZE, E.PERM_LOAD_STORE, E.PERM_LOAD.
  cbn [app run fetch put argument projection t0 t1 t2 t3].
  rewrite (end_exact _ 136 ha), (end_exact _ 56 hr), (end_exact _ 40 hd) by lia.
  match goal with
  | |- (if ?a then _ else _) = (if ?b then _ else _) =>
    assert (a = true <-> b = true) as same by (rewrite !andb_true_iff; tauto);
    destruct a, b; intuition discriminate
  end.
Qed.

Theorem metadata_before_entry args initial stores dst pkt :
  B.call_address_bounded args ->
  run program args initial = true ->
  B.decode_descriptor stores (E.arg_addr (E.ea_dst args)) true = Some dst ->
  B.decode_descriptor stores (E.arg_addr (E.ea_pkt args)) false = Some pkt ->
  L.protected_entry_inputs (B.decoded_call args) (B.written stores) dst pkt /\
  B.descriptor_values stores (E.arg_addr (E.ea_dst args)) true dst /\
  B.descriptor_values stores (E.arg_addr (E.ea_pkt args)) false pkt.
Proof.
  intros bounds success. apply B.caller_stores_establish_entry; [|exact bounds].
  rewrite <- (guard_decision args initial bounds), success. reflexivity.
Qed.

End PacketGuardWords.
