(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import packet_authored_core sync_core.
Import ListNotations PacketAuthoredCore SyncCore.

Module PacketCaller.

(* The [exit models](../toolchain/core_soundness.py#packet_validator_core_programs)
   supply the resource states. For an in-bounds view read, location 1 denotes
   the selected destination byte of the [authored run](packet_authored_core.v).
   The location abstraction describes permission to reuse a slot. It gives
   no byte access outside the actual span, including a zero-length span. *)
Definition restored :=
  mkDelta [(1, Init); (2, Init); (3, Init)]
    [(1, OwnerOwned); (2, OwnerShared); (3, OwnerOwned)] [] [].

Definition lending := add_loan_entry (mkLoan 2 1 true true true 20) restored.
Definition returned := add_loan_entry (mkLoan 2 1 true false true 20) restored.

Definition outcome (exit : AuthoredExit) : PacketExitModel.Outcome :=
  match exit with
  | ExitFramingShort => PacketExitModel.FramingShort
  | ExitBadMagicOrFlags => PacketExitModel.BadMagicOrFlags
  | ExitLengthOutOfBounds => PacketExitModel.LengthOutOfBounds
  | ExitChecksumRejected => PacketExitModel.ChecksumRejected
  | ExitAccepted _ => PacketExitModel.ValidatedPacket
  end.

Definition resources (exit : AuthoredExit) : Val * ExitKind * Delta :=
  match PacketExitModel.error_code (outcome exit) with
  | Some code => (VNat code, ExitResultErr, restored)
  | None => (VReturnedView 2 1, ExitReturnedLoan, returned)
  end.

Definition project sig st d c :=
  match eval_cmd sig st d c with
  | Some (res, ex, _, post, _) => Some (res, ex, post)
  | None => None
  end.

Definition reusable (d : Delta) : Prop :=
  d_loans d = [] /\ d_duties d = [] /\
  lookup_owner (d_owners d) 1 = Some OwnerOwned /\
  lookup_owner (d_owners d) 2 = Some OwnerShared /\
  forall sig st next,
    eval_cmd sig st d (CWrite 1 (VNat next)) =
      Some (VUnit, ExitNormal, store_set 1 next st, d, eff_write 1) /\
    eval_cmd sig st d (CWrite 2 (VNat next)) = None /\
    (forall q, q <> 1 -> store_get q (store_set 1 next st) = store_get q st).

Lemma restored_reusable : reusable restored.
Proof. repeat split; intros; try reflexivity. now apply store_get_set_neq. Qed.

Definition read_payload (state : ExecState) (inp : PacketInput) (before : nat -> nat)
    (view : Val) (d : Delta) (n i : nat) : Prop :=
  if i <? n then
    let byte := packet_byte inp (4 + i) in
    read_returned_view state inp before i = Some byte /\
    forall sig frame next,
      let st := store_set 1 (destination_byte_after_execution state inp before (4 + i)) frame in
      let read := CReadView view in
      let write := CWrite 1 (VNat next) in
      eval_cmd sig st d read = Some (VNat byte, ExitNormal, st, d, eff_read 1) /\
      eval_cmd sig st d (CSeq read write) = None /\
      eval_cmd sig st d (CSeq read (CSeq (CCloseLoan 2) write)) =
        Some (VUnit, ExitNormal, store_set 1 next st, restored, eff_union (eff_read 1) (eff_write 1))
  else read_returned_view state inp before i = None.

Definition caller_actions (state : ExecState) (inp : PacketInput) (before : nat -> nat)
    (result : Val * ExitKind * Delta) : Prop :=
  let '(res, ex, d) := result in
  match classifier_exit inp with
  | ExitAccepted n =>
      ex = ExitReturnedLoan /\
      es_returned_view state = Some (mkViewCap true true false 4 n) /\
      4 + n <= pi_dst_len inp /\ 4 + n <= pi_pkt_len inp /\
      (forall i, read_payload state inp before res d n i) /\
      (forall sig st next,
        eval_cmd sig st d (CWrite 1 (VNat next)) = None /\
        eval_cmd sig st d (CWrite 2 (VNat next)) = None /\
        eval_cmd sig st d (CCloseLoan 2) = Some (VUnit, ExitNormal, st, restored, eff_empty) /\
        eval_cmd sig st restored (CCloseLoan 2) = None /\
        eval_cmd sig st restored (CReadView res) = None) /\
      reusable restored
  | _ =>
      ex = ExitResultErr /\ es_returned_view state = None /\ reusable d
  end.

Definition continuation state inp before :=
  es_exited state = Some (classifier_exit inp) /\
  loans_restored_on_exit state = true /\
  caller_actions state inp before (resources (classifier_exit inp)).

Theorem authored_caller_restoration : forall m inp before,
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  continuation (eval_authored_core m inp) inp before.
Proof.
  intros m inp before canonical. unfold continuation.
  split; [now apply authored_core_matches_five_exits |].
  split; [now apply authored_core_loans_restored_every_exit |].
  unfold caller_actions. destruct (classifier_exit inp) as [| | | |n] eqn:exit.
  1-4: split; [reflexivity |]; split; [apply authored_core_rejected_returns_no_view;
        [exact canonical | intros k; rewrite exit; discriminate] | exact restored_reusable].
  destruct (authored_core_accepted_returns_readonly_view _ _ _ canonical exit) as [view _].
  destruct (authored_core_returned_view_reads_payload _ _ _ before canonical exit)
    as [dst [pkt reads]].
  split; [reflexivity |]. split; [exact view |].
  split; [exact dst |]. split; [exact pkt |]. split.
  - intro i. unfold read_payload. specialize (reads i).
    destruct (i <? n); [|exact reads]. split; [exact reads |].
    intros sig frame next.
    pose (st := store_set 1 (destination_byte_after_execution (eval_authored_core m inp) inp before (4 + i)) frame).
    assert (Hbyte : store_get 1 st = Some (packet_byte inp (4 + i))).
    { unfold st. rewrite store_get_set_eq.
      unfold read_returned_view in reads. rewrite view in reads.
      cbn [vc_from_dst vc_readable vc_length vc_offset andb] in reads.
      destruct (i <? n); [exact reads | discriminate]. }
    destruct (transferred_view_caller_sequence 2 lending 1 returned sig st _ next
                eq_refl eq_refl Hbyte) as [Hread [Hlive [caller [Hclose [_ Hresume]]]]].
    split; [exact Hread |]. split; [exact Hlive |].
    change (Some restored = Some caller) in Hclose. inversion Hclose; subst caller.
    exact Hresume.
  - split; [intros; repeat split; reflexivity | exact restored_reusable].
Qed.

End PacketCaller.
