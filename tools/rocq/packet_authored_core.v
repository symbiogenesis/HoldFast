(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
Import ListNotations.

(* Extracted authored packet validator core representation for
   [examples/first_slice.hf](../../examples/first_slice.hf) under
   [Q25at](../../PLAN.md#q25at), keeping target refinement
   ([Q25ao](../../PLAN.md#q25ao)) explicitly open. *)
Module PacketAuthoredCore.

Inductive AuthoredExit : Type :=
| ExitFramingShort
| ExitBadMagicOrFlags
| ExitLengthOutOfBounds
| ExitChecksumRejected
| ExitAccepted (copied : nat).

Inductive AuthoredStep : Type :=
| StepCheckFraming
| StepScrubWorkArea
| StepCheckHeader
| StepCheckLength
| StepCheckChecksum
| StepCopyPayload
| StepReturnReadOnlyView
| InlineAssert (assert_id : nat)
| InlineProofBlock (proof_id : nat).

Record AuthoredGuardSite : Type := mkAuthoredGuardSite {
  site_index : nat;
  source_start : nat;
  source_end : nat;
  operand_width_bits : nat;
  guard_discharged : bool;
  lowered_c_tag : nat;
}.

Inductive LoanKind : Type :=
| LoanRefMutDst
| LoanInPkt
| LoanSliceReadOnlyView.

Inductive LoanTransition : Type :=
| LoanAcquire (kind : LoanKind) (loc : nat)
| LoanRestore (kind : LoanKind) (loc : nat)
| LoanReturnReadOnlyView (kind : LoanKind) (loc : nat).

Record AuthoredCoreModel : Type := mkAuthoredCoreModel {
  core_steps : list AuthoredStep;
  core_proof_steps : list AuthoredStep;
  core_declared_reads : list nat;
  core_declared_writes : list nat;
  core_loan_transitions : list LoanTransition;
  core_guard_sites : list AuthoredGuardSite;
}.

Record PacketInput : Type := mkPacketInput {
  pi_dst_len : nat;
  pi_pkt_len : nat;
  pi_disjoint : bool;
  pi_magic_ok : bool;
  pi_flags_ok : bool;
  pi_raw_len : nat;
  pi_checksum_ok : bool;
}.

Record ViewCap : Type := mkViewCap {
  vc_from_dst : bool;
  vc_readable : bool;
  vc_writable : bool;
}.

Record ExecState : Type := mkExecState {
  es_exited : option AuthoredExit;
  es_dst_untouched : bool;
  es_work_scrubbed : bool;
  es_header_written : bool;
  es_payload_copied : bool;
  es_returned_view : option ViewCap;
  es_dst_loan_active : bool;
  es_pkt_loan_active : bool;
  es_view_borrowed_from_dst : bool;
}.

Definition framing_ok (inp : PacketInput) : bool :=
  (8 <=? pi_dst_len inp) && (4 <=? pi_pkt_len inp) && pi_disjoint inp.

Definition header_ok (inp : PacketInput) : bool :=
  pi_magic_ok inp && pi_flags_ok inp.

Definition length_ok (inp : PacketInput) : bool :=
  (pi_raw_len inp <=? 4)
  && (4 + pi_raw_len inp <=? pi_pkt_len inp)
  && (4 + pi_raw_len inp <=? pi_dst_len inp).

Definition checksum_ok (inp : PacketInput) : bool :=
  pi_checksum_ok inp.

Definition classifier_exit (inp : PacketInput) : AuthoredExit :=
  if negb (framing_ok inp) then ExitFramingShort
  else if negb (header_ok inp) then ExitBadMagicOrFlags
  else if negb (length_ok inp) then ExitLengthOutOfBounds
  else if negb (checksum_ok inp) then ExitChecksumRejected
  else ExitAccepted (pi_raw_len inp).

Definition is_protocol_error (exit : AuthoredExit) : bool :=
  match exit with
  | ExitBadMagicOrFlags
  | ExitLengthOutOfBounds
  | ExitChecksumRejected => true
  | ExitFramingShort
  | ExitAccepted _ => false
  end.

Definition is_proof_step (step : AuthoredStep) : bool :=
  match step with
  | InlineAssert _
  | InlineProofBlock _ => true
  | _ => false
  end.

Fixpoint erase_proof_steps (steps : list AuthoredStep) : list AuthoredStep :=
  match steps with
  | [] => []
  | s :: rest =>
      if is_proof_step s then erase_proof_steps rest
      else s :: erase_proof_steps rest
  end.

Definition canonical_runtime_steps : list AuthoredStep := [
  StepCheckFraming;
  StepScrubWorkArea;
  StepCheckHeader;
  StepCheckLength;
  StepCheckChecksum;
  StepCopyPayload;
  StepReturnReadOnlyView
].

Definition swapped_header_length_steps : list AuthoredStep := [
  StepCheckFraming;
  StepScrubWorkArea;
  StepCheckLength;
  StepCheckHeader;
  StepCheckChecksum;
  StepCopyPayload;
  StepReturnReadOnlyView
].

Definition init_exec_state : ExecState := {|
  es_exited := None;
  es_dst_untouched := true;
  es_work_scrubbed := false;
  es_header_written := false;
  es_payload_copied := false;
  es_returned_view := None;
  es_dst_loan_active := true;
  es_pkt_loan_active := true;
  es_view_borrowed_from_dst := false;
|}.

Definition eval_step (inp : PacketInput) (st : ExecState) (step : AuthoredStep) : ExecState :=
  match es_exited st with
  | Some _ => st
  | None =>
      match step with
      | StepCheckFraming =>
          if negb (framing_ok inp) then
            {| es_exited := Some ExitFramingShort;
               es_dst_untouched := es_dst_untouched st;
               es_work_scrubbed := es_work_scrubbed st;
               es_header_written := es_header_written st;
               es_payload_copied := es_payload_copied st;
               es_returned_view := None;
               es_dst_loan_active := false;
               es_pkt_loan_active := false;
               es_view_borrowed_from_dst := false |}
          else st
      | StepScrubWorkArea =>
          {| es_exited := None;
             es_dst_untouched := false;
             es_work_scrubbed := true;
             es_header_written := false;
             es_payload_copied := false;
             es_returned_view := None;
             es_dst_loan_active := es_dst_loan_active st;
             es_pkt_loan_active := es_pkt_loan_active st;
             es_view_borrowed_from_dst := false |}
      | StepCheckHeader =>
          if negb (header_ok inp) then
            {| es_exited := Some ExitBadMagicOrFlags;
               es_dst_untouched := es_dst_untouched st;
               es_work_scrubbed := es_work_scrubbed st;
               es_header_written := es_header_written st;
               es_payload_copied := es_payload_copied st;
               es_returned_view := None;
               es_dst_loan_active := false;
               es_pkt_loan_active := false;
               es_view_borrowed_from_dst := false |}
          else st
      | StepCheckLength =>
          if negb (length_ok inp) then
            {| es_exited := Some ExitLengthOutOfBounds;
               es_dst_untouched := es_dst_untouched st;
               es_work_scrubbed := es_work_scrubbed st;
               es_header_written := es_header_written st;
               es_payload_copied := es_payload_copied st;
               es_returned_view := None;
               es_dst_loan_active := false;
               es_pkt_loan_active := false;
               es_view_borrowed_from_dst := false |}
          else st
      | StepCheckChecksum =>
          if negb (checksum_ok inp) then
            {| es_exited := Some ExitChecksumRejected;
               es_dst_untouched := es_dst_untouched st;
               es_work_scrubbed := es_work_scrubbed st;
               es_header_written := es_header_written st;
               es_payload_copied := es_payload_copied st;
               es_returned_view := None;
               es_dst_loan_active := false;
               es_pkt_loan_active := false;
               es_view_borrowed_from_dst := false |}
          else st
      | StepCopyPayload =>
          {| es_exited := None;
             es_dst_untouched := false;
             es_work_scrubbed := es_work_scrubbed st;
             es_header_written := true;
             es_payload_copied := true;
             es_returned_view := None;
             es_dst_loan_active := es_dst_loan_active st;
             es_pkt_loan_active := es_pkt_loan_active st;
             es_view_borrowed_from_dst := false |}
      | StepReturnReadOnlyView =>
          {| es_exited := Some (ExitAccepted (pi_raw_len inp));
             es_dst_untouched := es_dst_untouched st;
             es_work_scrubbed := es_work_scrubbed st;
             es_header_written := es_header_written st;
             es_payload_copied := es_payload_copied st;
             es_returned_view := Some (mkViewCap true true false);
             es_dst_loan_active := false;
             es_pkt_loan_active := false;
             es_view_borrowed_from_dst := true |}
      | InlineAssert _
      | InlineProofBlock _ => st
      end
  end.

Fixpoint eval_steps (inp : PacketInput) (st : ExecState) (steps : list AuthoredStep) : ExecState :=
  match steps with
  | [] => st
  | s :: rest => eval_steps inp (eval_step inp st s) rest
  end.

Definition eval_authored_core (m : AuthoredCoreModel) (inp : PacketInput) : ExecState :=
  eval_steps inp init_exec_state (core_steps m).

Definition view_authority_ok (v : ViewCap) : bool :=
  vc_from_dst v && vc_readable v && negb (vc_writable v).

Definition loans_restored_on_exit (st : ExecState) : bool :=
  match es_exited st with
  | None => false
  | Some (ExitAccepted _) =>
      negb (es_dst_loan_active st)
      && negb (es_pkt_loan_active st)
      && es_view_borrowed_from_dst st
  | Some _ =>
      negb (es_dst_loan_active st)
      && negb (es_pkt_loan_active st)
      && negb (es_view_borrowed_from_dst st)
  end.

Definition guard_site_bound (g : AuthoredGuardSite) : bool :=
  (source_start g <? source_end g)
  && (operand_width_bits g =? 64)
  && guard_discharged g
  && (0 <? lowered_c_tag g).

Definition guards_all_bound (gs : list AuthoredGuardSite) : bool :=
  forallb guard_site_bound gs.

Lemma eval_steps_proof_erasure : forall steps inp st,
  eval_steps inp st (erase_proof_steps steps) = eval_steps inp st steps.
Proof.
  induction steps as [| s rest IH]; intros inp st.
  - reflexivity.
  - destruct s; simpl; try apply IH;
      unfold eval_step; destruct (es_exited st); apply IH.
Qed.

Theorem authored_core_proof_erasure_preserves_semantics : forall m inp,
  eval_steps inp init_exec_state (erase_proof_steps (core_steps m)) =
  eval_authored_core m inp.
Proof.
  intros m inp.
  unfold eval_authored_core.
  apply eval_steps_proof_erasure.
Qed.

Lemma eval_canonical_cases : forall inp,
  eval_steps inp init_exec_state canonical_runtime_steps =
  if negb (framing_ok inp) then
    mkExecState (Some ExitFramingShort) true false false false None false false false
  else if negb (header_ok inp) then
    mkExecState (Some ExitBadMagicOrFlags) false true false false None false false false
  else if negb (length_ok inp) then
    mkExecState (Some ExitLengthOutOfBounds) false true false false None false false false
  else if negb (checksum_ok inp) then
    mkExecState (Some ExitChecksumRejected) false true false false None false false false
  else
    mkExecState (Some (ExitAccepted (pi_raw_len inp))) false true true true
      (Some (mkViewCap true true false)) false false true.
Proof.
  intro inp.
  unfold canonical_runtime_steps.
  destruct (framing_ok inp) eqn:Hf;
  destruct (header_ok inp) eqn:Hh;
  destruct (length_ok inp) eqn:Hl;
  destruct (checksum_ok inp) eqn:Hc;
  cbn [eval_steps init_exec_state];
  unfold eval_step;
  rewrite ?Hf, ?Hh, ?Hl, ?Hc;
  reflexivity.
Qed.

Theorem authored_core_matches_five_exits : forall m inp,
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  es_exited (eval_authored_core m inp) = Some (classifier_exit inp).
Proof.
  intros m inp Hcanon.
  rewrite <- authored_core_proof_erasure_preserves_semantics.
  rewrite Hcanon, eval_canonical_cases.
  unfold classifier_exit.
  destruct (framing_ok inp); [| reflexivity].
  destruct (header_ok inp); [| reflexivity].
  destruct (length_ok inp); [| reflexivity].
  destruct (checksum_ok inp); reflexivity.
Qed.

Theorem authored_core_framing_preserves_dst : forall m inp,
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  classifier_exit inp = ExitFramingShort ->
  es_dst_untouched (eval_authored_core m inp) = true /\
  es_work_scrubbed (eval_authored_core m inp) = false.
Proof.
  intros m inp Hcanon Hexit.
  rewrite <- authored_core_proof_erasure_preserves_semantics.
  rewrite Hcanon, eval_canonical_cases.
  unfold classifier_exit in Hexit.
  destruct (framing_ok inp); [| split; reflexivity].
  destruct (header_ok inp); [| discriminate].
  destruct (length_ok inp); [| discriminate].
  destruct (checksum_ok inp); discriminate.
Qed.

Theorem authored_core_protocol_error_scrubs_work_area : forall m inp,
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  is_protocol_error (classifier_exit inp) = true ->
  es_work_scrubbed (eval_authored_core m inp) = true /\
  es_payload_copied (eval_authored_core m inp) = false.
Proof.
  intros m inp Hcanon Hproto.
  rewrite <- authored_core_proof_erasure_preserves_semantics.
  rewrite Hcanon, eval_canonical_cases.
  unfold classifier_exit in Hproto.
  destruct (framing_ok inp); [| discriminate].
  destruct (header_ok inp); [| split; reflexivity].
  destruct (length_ok inp); [| split; reflexivity].
  destruct (checksum_ok inp); [discriminate | split; reflexivity].
Qed.

Theorem authored_core_accepted_returns_readonly_view : forall m inp n,
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  classifier_exit inp = ExitAccepted n ->
  es_returned_view (eval_authored_core m inp) = Some (mkViewCap true true false) /\
  view_authority_ok (mkViewCap true true false) = true.
Proof.
  intros m inp n Hcanon Hacc.
  rewrite <- authored_core_proof_erasure_preserves_semantics.
  rewrite Hcanon, eval_canonical_cases.
  unfold classifier_exit in Hacc.
  destruct (framing_ok inp); [| discriminate].
  destruct (header_ok inp); [| discriminate].
  destruct (length_ok inp); [| discriminate].
  destruct (checksum_ok inp); [split; reflexivity | discriminate].
Qed.

Theorem authored_core_loans_restored_every_exit : forall m inp,
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  loans_restored_on_exit (eval_authored_core m inp) = true.
Proof.
  intros m inp Hcanon.
  rewrite <- authored_core_proof_erasure_preserves_semantics.
  rewrite Hcanon, eval_canonical_cases.
  destruct (framing_ok inp); [| reflexivity].
  destruct (header_ok inp); [| reflexivity].
  destruct (length_ok inp); [| reflexivity].
  destruct (checksum_ok inp); reflexivity.
Qed.

Theorem authored_core_guard_provenance_complete : forall gs,
  guards_all_bound gs = true <->
  Forall (fun g =>
    source_start g < source_end g /\
    operand_width_bits g = 64 /\
    guard_discharged g = true /\
    0 < lowered_c_tag g) gs.
Proof.
  intro gs.
  unfold guards_all_bound.
  rewrite forallb_forall, Forall_forall.
  split; intros H g Hin.
  - specialize (H g Hin).
    unfold guard_site_bound in H.
    rewrite !andb_true_iff in H.
    destruct H as [[[Hspan Hwidth] Hdisch] Htag].
    apply Nat.ltb_lt in Hspan.
    apply Nat.eqb_eq in Hwidth.
    apply Nat.ltb_lt in Htag.
    repeat split; assumption.
  - specialize (H g Hin).
    destruct H as [Hspan [Hwidth [Hdisch Htag]]].
    unfold guard_site_bound.
    apply Nat.ltb_lt in Hspan.
    apply Nat.eqb_eq in Hwidth.
    apply Nat.ltb_lt in Htag.
    rewrite !andb_true_iff.
    repeat split; assumption.
Qed.

Theorem swapped_precedence_breaks_correspondence :
  exists inp : PacketInput,
    es_exited (eval_steps inp init_exec_state swapped_header_length_steps) <>
    Some (classifier_exit inp).
Proof.
  exists (mkPacketInput 8 8 true false true 5 true).
  simpl. discriminate.
Qed.

Theorem writable_view_breaks_authority : forall v : ViewCap,
  vc_writable v = true ->
  view_authority_ok v = false /\ Some v <> Some (mkViewCap true true false).
Proof.
  intros v Hw.
  unfold view_authority_ok.
  rewrite Hw.
  rewrite andb_false_r.
  split.
  - reflexivity.
  - intro Heq.
    injection Heq as Heq'.
    rewrite Heq' in Hw.
    discriminate.
Qed.

End PacketAuthoredCore.
