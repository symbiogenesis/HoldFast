(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Strings.Ascii Strings.String Arith.PeanoNat Bool.Bool Lists.List NArith.NArith Lia.
Require Import packet_span_layout.
Import ListNotations.
Open Scope nat_scope.

(* Extracted authored packet validator core representation for
   [examples/first_slice.hf](../../examples/first_slice.hf) under
   [Q25at](../../PLAN.md#q25at), keeping target refinement
   ([Q25ao](../../PLAN.md#q25ao)) explicitly open. *)
Module PacketAuthoredCore.

Module Layout := PacketSpanLayout.

Inductive AuthoredExit : Type :=
| ExitFramingShort
| ExitBadMagicOrFlags
| ExitLengthOutOfBounds
| ExitChecksumRejected
| ExitAccepted (copied : nat).

Record AuthoredFraming : Type := mkAuthoredFraming {
  framing_destination_minimum : nat;
  framing_packet_minimum : nat;
}.

Definition canonical_framing : AuthoredFraming := mkAuthoredFraming 8 4.

Record AuthoredScrub : Type := mkAuthoredScrub {
  scrub_offset : nat;
  scrub_length : nat;
  scrub_value : nat;
}.

Definition canonical_scrub : AuthoredScrub := mkAuthoredScrub 0 8 0.

Record AuthoredHeader : Type := mkAuthoredHeader {
  header_magic_offset : nat;
  header_magic_byte : nat;
  header_flags_offset : nat;
  header_flags_byte : nat;
}.

Definition canonical_header : AuthoredHeader := mkAuthoredHeader 0 86 3 1.

Record AuthoredLength : Type := mkAuthoredLength {
  length_byte_offset : nat;
  length_payload_limit : nat;
  length_packet_offset : nat;
  length_destination_offset : nat;
}.

Definition canonical_length : AuthoredLength := mkAuthoredLength 1 4 4 4.

Record AuthoredChecksum : Type := mkAuthoredChecksum {
  checksum_seed : nat;
  checksum_start : nat;
  checksum_limit : nat;
  checksum_payload_offset : nat;
}.

Definition canonical_checksum : AuthoredChecksum := mkAuthoredChecksum 90 0 4 4.

Record AuthoredCopy : Type := mkAuthoredCopy {
  copy_header_writes : list (nat * nat);
  copy_destination_offset : nat;
  copy_packet_offset : nat;
}.

Definition canonical_copy : AuthoredCopy :=
  mkAuthoredCopy [(0, 0); (1, 1); (2, 2); (3, 3)] 4 4.

Record AuthoredView : Type := mkAuthoredView {
  view_from_dst : bool;
  view_read_only : bool;
  view_offset : nat;
}.

Definition canonical_view : AuthoredView := mkAuthoredView true true 4.

Inductive AuthoredStep : Type :=
| StepCheckFraming (program : AuthoredFraming)
| StepScrubWorkArea (program : AuthoredScrub)
| StepCheckHeader (program : AuthoredHeader)
| StepCheckLength (program : AuthoredLength)
| StepCheckChecksum (program : AuthoredChecksum)
| StepCopyPayload (program : AuthoredCopy)
| StepReturnReadOnlyView (program : AuthoredView)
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
  pi_destination : Layout.Span;
  pi_packet : Layout.Span;
  pi_packet_bytes : list nat;
}.

Definition pi_dst_len (inp : PacketInput) : nat := N.to_nat (Layout.length (pi_destination inp)).
Definition pi_pkt_len (inp : PacketInput) : nat := N.to_nat (Layout.length (pi_packet inp)).

Definition packet_byte (inp : PacketInput) (offset : nat) : nat :=
  nth offset (pi_packet_bytes inp) 0.

Definition pi_raw_len (inp : PacketInput) : nat := packet_byte inp 1.
Definition pi_expected_checksum (inp : PacketInput) : nat := packet_byte inp 2.

Record ViewCap : Type := mkViewCap {
  vc_from_dst : bool;
  vc_readable : bool;
  vc_writable : bool;
  vc_offset : nat;
  vc_length : nat;
}.

Record ExecState : Type := mkExecState {
  es_exited : option AuthoredExit;
  es_dst_untouched : bool;
  es_work_scrub : option AuthoredScrub;
  es_copy : option AuthoredCopy;
  es_returned_view : option ViewCap;
  es_dst_loan_active : bool;
  es_pkt_loan_active : bool;
  es_view_borrowed_from_dst : bool;
}.

Definition es_work_scrubbed (st : ExecState) : bool :=
  match es_work_scrub st with Some _ => true | None => false end.

Definition es_payload_copied (st : ExecState) : bool :=
  match es_copy st with Some _ => true | None => false end.

Definition destination_byte_after_scrub (st : ExecState) (before : nat -> nat) (i : nat) : nat :=
  match es_work_scrub st with
  | None => before i
  | Some program =>
      if (scrub_offset program <=? i) && (i <? scrub_offset program + scrub_length program)
      then scrub_value program
      else before i
  end.

Definition destination_byte_after_execution (st : ExecState) (inp : PacketInput)
    (before : nat -> nat) (i : nat) : nat :=
  let scrubbed := destination_byte_after_scrub st before i in
  match es_copy st with
  | None => scrubbed
  | Some program =>
      let start := copy_destination_offset program in
      if (start <=? i) && (i <? start + pi_raw_len inp) then
        packet_byte inp (copy_packet_offset program + (i - start))
      else
        match find (fun write => fst write =? i) (copy_header_writes program) with
        | Some (_, offset) => packet_byte inp offset
        | None => scrubbed
        end
  end.

Definition reference_accepted_destination_byte (inp : PacketInput) (n : nat)
    (before : nat -> nat) (i : nat) : nat :=
  if i <? 4 + n then packet_byte inp i
  else if i <? 8 then 0 else before i.

Definition read_returned_view (st : ExecState) (inp : PacketInput)
    (before : nat -> nat) (i : nat) : option nat :=
  match es_returned_view st with
  | None => None
  | Some view =>
      if vc_from_dst view && vc_readable view && (i <? vc_length view)
      then Some (destination_byte_after_execution st inp before (vc_offset view + i))
      else None
  end.

Definition evaluate_framing (program : AuthoredFraming) (inp : PacketInput) : bool :=
  negb (((pi_dst_len inp <? framing_destination_minimum program)
    || (pi_pkt_len inp <? framing_packet_minimum program))
    || negb (Layout.disjoint_test (pi_destination inp) (pi_packet inp))).

Definition framing_ok (inp : PacketInput) : bool :=
  (8 <=? pi_dst_len inp) && (4 <=? pi_pkt_len inp)
  && Layout.disjoint_test (pi_destination inp) (pi_packet inp).

Theorem authored_framing_matches_reference : forall inp,
  evaluate_framing canonical_framing inp = framing_ok inp.
Proof.
  intro inp.
  unfold evaluate_framing, framing_ok.
  cbn [canonical_framing framing_destination_minimum framing_packet_minimum].
  assert (bound : forall len minimum, (len <? minimum) = negb (minimum <=? len)).
  { intros len minimum. destruct (minimum <=? len) eqn:order; cbn [negb].
    - apply Nat.leb_le in order. now apply Nat.ltb_ge.
    - apply Nat.leb_gt in order. now apply Nat.ltb_lt. }
  rewrite !bound.
  destruct (8 <=? pi_dst_len inp), (4 <=? pi_pkt_len inp),
    (Layout.disjoint_test (pi_destination inp) (pi_packet inp)); reflexivity.
Qed.

Theorem authored_framing_accepts_disjoint_backing : forall arena arena_length inp,
  Layout.represents arena_length (pi_destination inp) ->
  Layout.represents arena_length (pi_packet inp) ->
  evaluate_framing canonical_framing inp = true ->
  (8 <= Layout.length (pi_destination inp))%N /\
  (4 <= Layout.length (pi_packet inp))%N /\
  forall address, Layout.backing_byte arena (pi_destination inp) address ->
    ~ Layout.backing_byte arena (pi_packet inp) address.
Proof.
  intros arena arena_length inp destination_representation packet_representation accepted.
  rewrite authored_framing_matches_reference in accepted.
  eapply Layout.framing_accepts_disjoint_backing; [exact destination_representation | exact packet_representation |].
  assert (length_comparison : forall minimum size,
    (N.to_nat minimum <=? N.to_nat size) = (minimum <=? size)%N).
  { intros minimum size. apply eq_true_iff_eq.
    rewrite Nat.leb_le, N.leb_le, <- Nat.compare_le_iff, <- N2Nat.inj_compare, N.compare_le_iff.
    reflexivity. }
  unfold framing_ok, pi_dst_len, pi_pkt_len in accepted.
  change ((N.to_nat 8%N <=? N.to_nat (Layout.length (pi_destination inp)))
    && (N.to_nat 4%N <=? N.to_nat (Layout.length (pi_packet inp)))
    && Layout.disjoint_test (pi_destination inp) (pi_packet inp) = true) in accepted.
  rewrite !length_comparison in accepted.
  exact accepted.
Qed.

Definition evaluate_header (program : AuthoredHeader) (inp : PacketInput) : bool :=
  (packet_byte inp (header_magic_offset program) =? header_magic_byte program)
  && (packet_byte inp (header_flags_offset program) =? header_flags_byte program).

Definition header_ok (inp : PacketInput) : bool :=
  negb (negb (packet_byte inp 0 =? 86) || negb (packet_byte inp 3 =? 1)).

Theorem authored_header_matches_reference : forall inp,
  evaluate_header canonical_header inp = header_ok inp.
Proof.
  intro inp.
  change ((packet_byte inp 0 =? 86) && (packet_byte inp 3 =? 1) =
    negb (negb (packet_byte inp 0 =? 86) || negb (packet_byte inp 3 =? 1))).
  destruct (packet_byte inp 0 =? 86), (packet_byte inp 3 =? 1); reflexivity.
Qed.

Theorem authored_header_reads_present_bytes : forall inp offset,
  framing_ok inp = true ->
  pi_pkt_len inp <= length (pi_packet_bytes inp) ->
  In offset [header_magic_offset canonical_header; header_flags_offset canonical_header] ->
  offset < pi_pkt_len inp /\ offset < length (pi_packet_bytes inp).
Proof.
  intros inp offset framed available selected.
  unfold framing_ok in framed.
  apply andb_true_iff in framed as [extents _].
  apply andb_true_iff in extents as [_ packet_extent].
  apply Nat.leb_le in packet_extent.
  cbn [canonical_header header_magic_offset header_flags_offset In] in selected.
  destruct selected as [<- | [<- | impossible]]; [lia | lia | contradiction].
Qed.

Definition length_ok (inp : PacketInput) : bool :=
  (pi_raw_len inp <=? 4)
  && (4 + pi_raw_len inp <=? pi_pkt_len inp)
  && (4 + pi_raw_len inp <=? pi_dst_len inp).

Definition evaluate_length (program : AuthoredLength) (inp : PacketInput) : bool :=
  let count := packet_byte inp (length_byte_offset program) in
  negb (((length_payload_limit program <? count)
    || (pi_pkt_len inp <? length_packet_offset program + count))
    || (pi_dst_len inp <? length_destination_offset program + count)).

Theorem authored_length_matches_reference : forall inp,
  evaluate_length canonical_length inp = length_ok inp.
Proof.
  intro inp.
  change (negb (((4 <? pi_raw_len inp) || (pi_pkt_len inp <? 4 + pi_raw_len inp))
    || (pi_dst_len inp <? 4 + pi_raw_len inp)) = length_ok inp).
  assert (dual : forall a b, negb (a <? b) = (b <=? a)).
  { intros a b.
    destruct (a <? b) eqn:comparison; simpl; symmetry.
    - apply Nat.leb_gt. now apply Nat.ltb_lt in comparison.
    - apply Nat.leb_le. now apply Nat.ltb_ge in comparison. }
  unfold length_ok.
  now rewrite !negb_orb, !dual.
Qed.

Theorem authored_length_read_present : forall inp,
  framing_ok inp = true ->
  pi_pkt_len inp <= length (pi_packet_bytes inp) ->
  length_byte_offset canonical_length < pi_pkt_len inp /\
  length_byte_offset canonical_length < length (pi_packet_bytes inp).
Proof.
  intros inp framed available.
  unfold framing_ok in framed.
  apply andb_true_iff in framed as [extents _].
  apply andb_true_iff in extents as [_ packet_extent].
  apply Nat.leb_le in packet_extent.
  cbn [canonical_length length_byte_offset].
  lia.
Qed.

Theorem authored_length_guards_payload_extents : forall inp,
  evaluate_length canonical_length inp = true ->
  pi_raw_len inp <= length_payload_limit canonical_length /\
  length_packet_offset canonical_length + pi_raw_len inp <= pi_pkt_len inp /\
  length_destination_offset canonical_length + pi_raw_len inp <= pi_dst_len inp.
Proof.
  intros inp allowed.
  rewrite authored_length_matches_reference in allowed.
  unfold length_ok in allowed.
  apply andb_true_iff in allowed as [prefix dst].
  apply andb_true_iff in prefix as [limit pkt].
  repeat split; apply Nat.leb_le; assumption.
Qed.

Definition checksum_read_offsets (program : AuthoredChecksum) (payload_length : nat) : list nat :=
  map (Nat.add (checksum_payload_offset program))
    (filter (fun i => i <? payload_length)
      (seq (checksum_start program) (checksum_limit program - checksum_start program))).

Definition evaluate_checksum (program : AuthoredChecksum) (inp : PacketInput) : nat :=
  fold_left (fun acc offset => Nat.lxor acc (packet_byte inp offset))
    (checksum_read_offsets program (pi_raw_len inp))
    (Nat.lxor (checksum_seed program) (pi_raw_len inp)).

Definition reference_checksum (inp : PacketInput) : nat :=
  let update := fun acc i =>
    if i <? pi_raw_len inp then Nat.lxor acc (packet_byte inp (4 + i)) else acc in
  update (update (update (update (Nat.lxor 90 (pi_raw_len inp)) 0) 1) 2) 3.

Definition checksum_ok (inp : PacketInput) : bool :=
  reference_checksum inp =? pi_expected_checksum inp.

Theorem authored_checksum_matches_reference : forall inp,
  evaluate_checksum canonical_checksum inp = reference_checksum inp.
Proof.
  intro inp.
  unfold evaluate_checksum, checksum_read_offsets, canonical_checksum, reference_checksum.
  cbn [checksum_seed checksum_start checksum_limit checksum_payload_offset Nat.sub seq filter].
  destruct (0 <? pi_raw_len inp), (1 <? pi_raw_len inp),
    (2 <? pi_raw_len inp), (3 <? pi_raw_len inp); reflexivity.
Qed.

Theorem authored_checksum_reads_payload_prefix : forall payload_length,
  payload_length <= 4 ->
  checksum_read_offsets canonical_checksum payload_length = seq 4 payload_length.
Proof.
  intros [| [| [| [| [| extra]]]]] limit; try reflexivity; lia.
Qed.

Theorem authored_checksum_reads_present_bytes : forall inp offset,
  length_ok inp = true ->
  pi_pkt_len inp <= length (pi_packet_bytes inp) ->
  In offset (checksum_read_offsets canonical_checksum (pi_raw_len inp)) ->
  offset < length (pi_packet_bytes inp).
Proof.
  intros inp offset valid_length available selected.
  unfold length_ok in valid_length.
  apply andb_true_iff in valid_length as [packet_extent _].
  apply andb_true_iff in packet_extent as [limit in_packet].
  apply Nat.leb_le in limit, in_packet.
  rewrite authored_checksum_reads_payload_prefix in selected by exact limit.
  apply in_seq in selected.
  lia.
Qed.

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
  StepCheckFraming canonical_framing;
  StepScrubWorkArea canonical_scrub;
  StepCheckHeader canonical_header;
  StepCheckLength canonical_length;
  StepCheckChecksum canonical_checksum;
  StepCopyPayload canonical_copy;
  StepReturnReadOnlyView canonical_view
].

Definition swapped_header_length_steps : list AuthoredStep := [
  StepCheckFraming canonical_framing;
  StepScrubWorkArea canonical_scrub;
  StepCheckLength canonical_length;
  StepCheckHeader canonical_header;
  StepCheckChecksum canonical_checksum;
  StepCopyPayload canonical_copy;
  StepReturnReadOnlyView canonical_view
].

Definition init_exec_state : ExecState := {|
  es_exited := None;
  es_dst_untouched := true;
  es_work_scrub := None;
  es_copy := None;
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
      | StepCheckFraming program =>
          if negb (evaluate_framing program inp) then
            {| es_exited := Some ExitFramingShort;
               es_dst_untouched := es_dst_untouched st;
               es_work_scrub := es_work_scrub st;
               es_copy := es_copy st;
               es_returned_view := None;
               es_dst_loan_active := false;
               es_pkt_loan_active := false;
               es_view_borrowed_from_dst := false |}
          else st
      | StepScrubWorkArea program =>
          {| es_exited := None;
             es_dst_untouched := false;
             es_work_scrub := Some program;
             es_copy := None;
             es_returned_view := None;
             es_dst_loan_active := es_dst_loan_active st;
             es_pkt_loan_active := es_pkt_loan_active st;
             es_view_borrowed_from_dst := false |}
      | StepCheckHeader program =>
          if negb (evaluate_header program inp) then
            {| es_exited := Some ExitBadMagicOrFlags;
               es_dst_untouched := es_dst_untouched st;
               es_work_scrub := es_work_scrub st;
               es_copy := es_copy st;
               es_returned_view := None;
               es_dst_loan_active := false;
               es_pkt_loan_active := false;
               es_view_borrowed_from_dst := false |}
          else st
      | StepCheckLength program =>
          if negb (evaluate_length program inp) then
            {| es_exited := Some ExitLengthOutOfBounds;
               es_dst_untouched := es_dst_untouched st;
               es_work_scrub := es_work_scrub st;
               es_copy := es_copy st;
               es_returned_view := None;
               es_dst_loan_active := false;
               es_pkt_loan_active := false;
               es_view_borrowed_from_dst := false |}
          else st
      | StepCheckChecksum program =>
          if negb (evaluate_checksum program inp =? pi_expected_checksum inp) then
            {| es_exited := Some ExitChecksumRejected;
               es_dst_untouched := es_dst_untouched st;
               es_work_scrub := es_work_scrub st;
               es_copy := es_copy st;
               es_returned_view := None;
               es_dst_loan_active := false;
               es_pkt_loan_active := false;
               es_view_borrowed_from_dst := false |}
          else st
      | StepCopyPayload program =>
          {| es_exited := None;
             es_dst_untouched := false;
             es_work_scrub := es_work_scrub st;
             es_copy := Some program;
             es_returned_view := None;
             es_dst_loan_active := es_dst_loan_active st;
             es_pkt_loan_active := es_pkt_loan_active st;
             es_view_borrowed_from_dst := false |}
      | StepReturnReadOnlyView program =>
          {| es_exited := Some (ExitAccepted (pi_raw_len inp));
             es_dst_untouched := es_dst_untouched st;
             es_work_scrub := es_work_scrub st;
             es_copy := es_copy st;
             es_returned_view := Some (mkViewCap (view_from_dst program) true
               (negb (view_read_only program)) (view_offset program) (pi_raw_len inp));
             es_dst_loan_active := false;
             es_pkt_loan_active := false;
             es_view_borrowed_from_dst := view_from_dst program |}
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
    mkExecState (Some ExitFramingShort) true None None None false false false
  else if negb (header_ok inp) then
    mkExecState (Some ExitBadMagicOrFlags) false (Some canonical_scrub) None None false false false
  else if negb (length_ok inp) then
    mkExecState (Some ExitLengthOutOfBounds) false (Some canonical_scrub) None None false false false
  else if negb (checksum_ok inp) then
    mkExecState (Some ExitChecksumRejected) false (Some canonical_scrub) None None false false false
  else
    mkExecState (Some (ExitAccepted (pi_raw_len inp))) false (Some canonical_scrub) (Some canonical_copy)
      (Some (mkViewCap true true false 4 (pi_raw_len inp))) false false true.
Proof.
  intro inp.
  unfold canonical_runtime_steps.
  cbn [eval_steps eval_step init_exec_state es_exited].
  rewrite authored_framing_matches_reference.
  destruct (framing_ok inp); cbn [eval_step init_exec_state negb es_exited]; [| reflexivity].
  rewrite authored_header_matches_reference.
  destruct (header_ok inp); cbn [eval_step negb es_exited]; [| reflexivity].
  rewrite authored_length_matches_reference.
  destruct (length_ok inp); cbn [eval_step negb es_exited]; [| reflexivity].
  rewrite authored_checksum_matches_reference.
  fold (checksum_ok inp).
  destruct (checksum_ok inp); reflexivity.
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

Theorem authored_core_protocol_error_scrub_extent : forall m inp before,
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  is_protocol_error (classifier_exit inp) = true ->
  8 <= pi_dst_len inp /\
  forall i, destination_byte_after_scrub (eval_authored_core m inp) before i =
    if i <? 8 then 0 else before i.
Proof.
  intros m inp before canonical rejected.
  rewrite <- authored_core_proof_erasure_preserves_semantics, canonical, eval_canonical_cases.
  unfold classifier_exit in rejected.
  destruct (framing_ok inp) eqn:framed; [| discriminate].
  split.
  - unfold framing_ok in framed.
    apply andb_true_iff in framed as [extents _].
    apply andb_true_iff in extents as [destination _].
    now apply Nat.leb_le in destination.
  - intro i.
    destruct (header_ok inp), (length_ok inp), (checksum_ok inp);
      try discriminate rejected; reflexivity.
Qed.

Theorem authored_core_accepted_destination_matches_reference : forall m inp n before,
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  classifier_exit inp = ExitAccepted n ->
  8 <= pi_dst_len inp /\ n <= 4 /\
  4 + n <= pi_pkt_len inp /\ 4 + n <= pi_dst_len inp /\
  forall i, destination_byte_after_execution (eval_authored_core m inp) inp before i =
    reference_accepted_destination_byte inp n before i.
Proof.
  intros m inp n before canonical accepted.
  rewrite <- authored_core_proof_erasure_preserves_semantics, canonical, eval_canonical_cases.
  unfold classifier_exit in accepted.
  destruct (framing_ok inp) eqn:framed; [| discriminate].
  destruct (header_ok inp); [| discriminate].
  destruct (length_ok inp) eqn:bounded; [| discriminate].
  destruct (checksum_ok inp); [| discriminate].
  inversion accepted; subst n.
  unfold framing_ok in framed.
  apply andb_true_iff in framed as [extents _].
  apply andb_true_iff in extents as [destination _].
  apply Nat.leb_le in destination.
  rewrite <- authored_length_matches_reference in bounded.
  apply authored_length_guards_payload_extents in bounded as [limit [packet work]].
  cbn [canonical_length length_payload_limit length_packet_offset length_destination_offset] in limit, packet, work.
  repeat split; try assumption.
  intros [| [| [| [| i]]]]; [reflexivity | reflexivity | reflexivity | reflexivity | ].
  change ((if 4 + i <? 4 + pi_raw_len inp then packet_byte inp (4 + (4 + i - 4))
    else if 4 + i <? 8 then 0 else before (4 + i)) =
    reference_accepted_destination_byte inp (pi_raw_len inp) before (4 + i)).
  replace (4 + i - 4) with i by lia.
  reflexivity.
Qed.

Theorem authored_core_accepted_returns_readonly_view : forall m inp n,
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  classifier_exit inp = ExitAccepted n ->
  es_returned_view (eval_authored_core m inp) = Some (mkViewCap true true false 4 n) /\
  view_authority_ok (mkViewCap true true false 4 n) = true.
Proof.
  intros m inp n Hcanon Hacc.
  rewrite <- authored_core_proof_erasure_preserves_semantics.
  rewrite Hcanon, eval_canonical_cases.
  unfold classifier_exit in Hacc.
  destruct (framing_ok inp); [| discriminate].
  destruct (header_ok inp); [| discriminate].
  destruct (length_ok inp); [| discriminate].
  destruct (checksum_ok inp); [| discriminate].
  inversion Hacc. split; reflexivity.
Qed.

Theorem authored_core_returned_view_reads_payload : forall m inp n before,
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  classifier_exit inp = ExitAccepted n ->
  4 + n <= pi_dst_len inp /\ 4 + n <= pi_pkt_len inp /\
  forall i, read_returned_view (eval_authored_core m inp) inp before i =
    if i <? n then Some (packet_byte inp (4 + i)) else None.
Proof.
  intros m inp n before canonical accepted.
  destruct (authored_core_accepted_returns_readonly_view m inp n canonical accepted) as [view _].
  destruct (authored_core_accepted_destination_matches_reference m inp n before canonical accepted)
    as [_ [_ [packet [destination bytes]]]].
  split; [exact destination | split; [exact packet |]].
  intro i.
  unfold read_returned_view. rewrite view.
  cbn [vc_from_dst vc_readable vc_length vc_offset andb].
  destruct (i <? n) eqn:in_view; [| reflexivity].
  rewrite bytes. unfold reference_accepted_destination_byte.
  assert (in_payload : (4 + i <? 4 + n) = true).
  { apply Nat.ltb_lt. apply Nat.ltb_lt in in_view. lia. }
  now rewrite in_payload.
Qed.

Theorem authored_core_rejected_returns_no_view : forall m inp,
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  (forall n, classifier_exit inp <> ExitAccepted n) ->
  es_returned_view (eval_authored_core m inp) = None.
Proof.
  intros m inp canonical rejected.
  rewrite <- authored_core_proof_erasure_preserves_semantics, canonical, eval_canonical_cases.
  unfold classifier_exit in rejected.
  destruct (framing_ok inp), (header_ok inp), (length_ok inp), (checksum_ok inp);
    try reflexivity.
  now destruct (rejected _ eq_refl).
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
  exists (mkPacketInput (Layout.span 0 0 8)%N (Layout.span 8 8 8)%N [0; 5; 0; 1; 0; 0; 0; 0]).
  simpl. discriminate.
Qed.

Theorem writable_view_breaks_authority : forall (v : ViewCap) offset len,
  vc_writable v = true ->
  view_authority_ok v = false /\ Some v <> Some (mkViewCap true true false offset len).
Proof.
  intros v offset len Hw.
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

Definition disjoint_packet_case (destination_length packet_length : nat) (bytes : list nat) : PacketInput :=
  mkPacketInput (Layout.span 0%N 0%N (N.of_nat destination_length))
    (Layout.span 16%N 16%N (N.of_nat packet_length)) bytes.

Theorem authored_framing_case_controls :
  let bytes := [86; 0; 90; 1] in
  let adjacent := mkPacketInput (Layout.span 0 0 8)%N (Layout.span 8 8 4)%N bytes in
  let short_destination := disjoint_packet_case 7 4 bytes in
  let short_packet := disjoint_packet_case 8 3 [86; 0; 90] in
  let overlapping := mkPacketInput (Layout.span 0 0 8)%N (Layout.span 7 7 4)%N bytes in
  es_exited (eval_steps adjacent init_exec_state canonical_runtime_steps) = Some (ExitAccepted 0) /\
  es_exited (eval_steps short_destination init_exec_state canonical_runtime_steps) = Some ExitFramingShort /\
  es_exited (eval_steps short_packet init_exec_state canonical_runtime_steps) = Some ExitFramingShort /\
  es_exited (eval_steps overlapping init_exec_state canonical_runtime_steps) = Some ExitFramingShort.
Proof. repeat split; reflexivity. Qed.

Theorem authored_header_case_controls :
  let matching := disjoint_packet_case 8 4 [86; 0; 90; 1] in
  let changed_magic := disjoint_packet_case 8 4 [87; 0; 90; 1] in
  let changed_flags := disjoint_packet_case 8 4 [86; 0; 90; 0] in
  let short := disjoint_packet_case 8 3 [86; 0; 90] in
  es_exited (eval_steps matching init_exec_state canonical_runtime_steps) = Some (ExitAccepted 0) /\
  es_exited (eval_steps changed_magic init_exec_state canonical_runtime_steps) = Some ExitBadMagicOrFlags /\
  es_exited (eval_steps changed_flags init_exec_state canonical_runtime_steps) = Some ExitBadMagicOrFlags /\
  es_exited (eval_steps short init_exec_state canonical_runtime_steps) = Some ExitFramingShort.
Proof. repeat split; reflexivity. Qed.

Theorem authored_checksum_case_controls :
  let matching := disjoint_packet_case 8 8 [86; 2; 107; 1; 120; 75; 91; 5] in
  let changed_checksum := disjoint_packet_case 8 8 [86; 2; 106; 1; 120; 75; 91; 5] in
  let changed_payload := disjoint_packet_case 8 8 [86; 2; 107; 1; 120; 74; 91; 5] in
  let changed_suffix := disjoint_packet_case 8 8 [86; 2; 107; 1; 120; 75; 0; 255] in
  es_exited (eval_steps matching init_exec_state canonical_runtime_steps) = Some (ExitAccepted 2) /\
  es_exited (eval_steps changed_checksum init_exec_state canonical_runtime_steps) = Some ExitChecksumRejected /\
  es_exited (eval_steps changed_payload init_exec_state canonical_runtime_steps) = Some ExitChecksumRejected /\
  es_exited (eval_steps changed_suffix init_exec_state canonical_runtime_steps) = Some (ExitAccepted 2).
Proof. repeat split; reflexivity. Qed.

Theorem authored_length_case_controls :
  let maximum := disjoint_packet_case 8 8 [86; 4; 94; 1; 0; 0; 0; 0] in
  let over_limit := disjoint_packet_case 9 9 [86; 5; 95; 1; 0; 0; 0; 0; 0] in
  let short_packet := disjoint_packet_case 8 7 [86; 4; 94; 1; 0; 0; 0] in
  let short_dst := disjoint_packet_case 7 8 [86; 4; 94; 1; 0; 0; 0; 0] in
  es_exited (eval_steps maximum init_exec_state canonical_runtime_steps) = Some (ExitAccepted 4) /\
  es_exited (eval_steps over_limit init_exec_state canonical_runtime_steps) = Some ExitLengthOutOfBounds /\
  es_exited (eval_steps short_packet init_exec_state canonical_runtime_steps) = Some ExitLengthOutOfBounds /\
  evaluate_length canonical_length short_dst = false.
Proof. repeat split; reflexivity. Qed.

Theorem authored_copy_case_controls :
  let observe := fun inp =>
    let state := eval_steps inp init_exec_state canonical_runtime_steps in
    (es_exited state, map (destination_byte_after_execution state inp (Nat.add 200)) (seq 0 9)) in
  observe (disjoint_packet_case 9 4 [86; 0; 90; 1]) =
    (Some (ExitAccepted 0), [86; 0; 90; 1; 0; 0; 0; 0; 208]) /\
  observe (disjoint_packet_case 9 6 [86; 2; 107; 1; 120; 75]) =
    (Some (ExitAccepted 2), [86; 2; 107; 1; 120; 75; 0; 0; 208]) /\
  observe (disjoint_packet_case 9 8 [86; 4; 78; 1; 11; 22; 33; 44]) =
    (Some (ExitAccepted 4), [86; 4; 78; 1; 11; 22; 33; 44; 208]).
Proof. repeat split; reflexivity. Qed.

Theorem authored_returned_view_case_controls :
  let observe := fun inp =>
    let state := eval_steps inp init_exec_state canonical_runtime_steps in
    map (read_returned_view state inp (Nat.add 200)) (seq 0 5) in
  observe (disjoint_packet_case 9 4 [86; 0; 90; 1]) =
    [None; None; None; None; None] /\
  observe (disjoint_packet_case 9 6 [86; 2; 107; 1; 120; 75]) =
    [Some 120; Some 75; None; None; None] /\
  observe (disjoint_packet_case 9 8 [86; 4; 78; 1; 11; 22; 33; 44]) =
    [Some 11; Some 22; Some 33; Some 44; None] /\
  observe (disjoint_packet_case 9 6 [86; 2; 106; 1; 120; 75]) =
    [None; None; None; None; None].
Proof. repeat split; reflexivity. Qed.

(* Independent byte reader for the four [validator predicates](../../examples/first_slice.hf).
   Limit atoms and postfix forms to the vocabulary of these guards. *)
Module GuardSyntax.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Inductive expr :=
| NameRef (name : string)
| Literal (value : nat)
| Member (receiver : expr) (name : string)
| Index (receiver offset : expr)
| Call (callee argument : expr)
| Negate (arg : expr)
| Binary (op : string) (lhs rhs : expr).

Definition word_char (c : ascii) : bool :=
  let n := nat_of_ascii c in
  (48 <=? n) && (n <=? 57) || (65 <=? n) && (n <=? 90) ||
  (97 <=? n) && (n <=? 122) || (n =? 95).

Definition flush (word : list ascii) (tail : list string) : list string :=
  match word with [] => tail | _ => string_of_list_ascii (rev word) :: tail end.

Fixpoint tokens (bytes : list ascii) (word : list ascii) : list string :=
  match bytes with
  | [] => flush word []
  | c :: rest =>
    if word_char c then tokens rest (c :: word) else
    flush word
      (match nat_of_ascii c, rest with
       | 9, _ | 10, _ | 13, _ | 32, _ => tokens rest []
       | 33, "="%char :: tail => "!=" :: tokens tail []
       | 38, "&"%char :: tail => "&&" :: tokens tail []
       | 39, _ => tokens rest [c]
       | 46, "."%char :: tail => ".." :: tokens tail []
       | 60, "="%char :: "="%char :: ">"%char :: tail => "<==>" :: tokens tail []
       | 60, "="%char :: tail => "<=" :: tokens tail []
       | 61, "="%char :: ">"%char :: tail => "==>" :: tokens tail []
       | 61, "="%char :: tail => "==" :: tokens tail []
       | 61, ">"%char :: tail => "=>" :: tokens tail []
       | 62, "="%char :: tail => ">=" :: tokens tail []
       | 124, "|"%char :: tail => "||" :: tokens tail []
       | 126, ">"%char :: tail => "~>" :: tokens tail []
       | _, _ => String c EmptyString :: tokens rest []
       end)
  end.

Definition digit (c : ascii) : option nat :=
  let n := nat_of_ascii c in
  if (48 <=? n) && (n <=? 57) then Some (n - 48) else
  if (65 <=? n) && (n <=? 70) then Some (10 + n - 65) else
  if (97 <=? n) && (n <=? 102) then Some (10 + n - 97) else None.

Fixpoint digits (base total : nat) (s : string) : option nat :=
  match s with
  | EmptyString => Some total
  | String c rest =>
    match digit c with
    | Some n => if n <? base then digits base (total * base + n) rest else None
    | None => None
    end
  end.

Definition atom (word : string) : option expr :=
  match word with
  | "dst" | "pkt" | "magic" | "flags" | "rawLen" | "usize"
  | "payloadLen" | "actualChecksum" | "expectedChecksum" =>
    Some (NameRef word)
  | EmptyString | "0x" => None
  | String "0"%char (String "x"%char rest) => option_map Literal (digits 16 0 rest)
  | _ => option_map Literal (digits 10 0 word)
  end.

Definition postfix (base : expr) (ts : list string) : option (expr * list string) :=
  match ts with
  | "." :: "Length" :: rest => Some (Member base "Length", rest)
  | "." :: member :: "(" :: arg :: ")" :: rest =>
    match member, atom arg with
    | "From", Some (NameRef name) | "Disjoint", Some (NameRef name) =>
      Some (Call (Member base member) (NameRef name), rest)
    | _, _ => None
    end
  | "[" :: index :: "]" :: rest =>
    match atom index with
    | Some (Literal n) => Some (Index base (Literal n), rest)
    | _ => None
    end
  | _ => Some (base, ts)
  end.

Definition precedence (op : string) : option nat :=
  match op with "||" => Some 1 | "<" | ">" | "!=" => Some 2 | "+" => Some 3 | _ => None end.

Fixpoint expression (fuel min_prec : nat) (ts : list string) {struct fuel}
    : option (expr * list string) :=
  match fuel, ts with
  | S available, first :: rest =>
    let primary :=
      match first with
      | "!" => match expression available 4 rest with
               | Some (arg, tail) => Some (Negate arg, tail) | None => None end
      | "(" => match expression available 0 rest with
               | Some (arg, ")" :: tail) => Some (arg, tail) | _ => None end
      | _ => match atom first with Some arg => postfix arg rest | None => None end
      end in
    let fix infix (steps : nat) (lhs : expr) (remaining : list string) :=
      match remaining with
      | [] => Some (lhs, [])
      | op :: rhs_tokens =>
        match precedence op with
        | None => Some (lhs, remaining)
        | Some p =>
          if p <? min_prec then Some (lhs, remaining) else
          match steps with
          | 0 => None
          | S n =>
            match expression available (S p) rhs_tokens with
            | Some (rhs, tail) => infix n (Binary op lhs rhs) tail
            | None => None
            end
          end
        end
      end in
    match primary with Some (arg, tail) => infix available arg tail | None => None end
  | _, _ => None
  end.

(* Check the source intervals on both sides of the projected expression. *)
Definition source_expression (origin start stop limit : N) (bytes : list nat)
    : option (list string * expr * list string) :=
  if (origin <? start)%N && (start <? stop)%N && (stop <? limit)%N &&
     N.eqb (limit - origin) (N.of_nat (List.length bytes)) then
  let chars := map ascii_of_nat bytes in
  let prefix := tokens (firstn (N.to_nat (start - origin)) chars) [] in
  let predicate := tokens (firstn (N.to_nat (stop - start)) (skipn (N.to_nat (start - origin)) chars)) [] in
  let suffix := tokens (skipn (N.to_nat (stop - origin)) chars) [] in
  match expression (S (List.length predicate)) 0 predicate with
  | Some (parsed, []) => Some (prefix, parsed, suffix)
  | _ => None
  end else None.

Definition header (origin start stop limit : N) (bytes : list nat) : option expr :=
  match source_expression origin start stop limit bytes with
  | Some (["if"; "("], parsed, [")"]) => Some parsed
  | _ => None
  end.

Definition local_binding (origin start stop limit : N) (bytes : list nat) : option (string * expr) :=
  match source_expression origin start stop limit bytes with
  | Some (["let"; name; "="], parsed, [";"]) => Some (name, parsed)
  | _ => None
  end.

Definition statement_tokens (origin limit : N) (bytes : list nat) : option (list string) :=
  if (origin <? limit)%N && N.eqb (limit - origin) (N.of_nat (List.length bytes))
  then Some (tokens (map ascii_of_nat bytes) [])
  else None.

(* Read the [packet interface](../../docs/language/first-release.md#first-slice-qualification)
   up to the first obligation on each function, retaining region names, borrow
   modes, ordered parameters and the explicit effect bound. *)
Inductive packet_type :=
| UnitType | ByteType | SizeType
| BorrowedBytes (mode : string) (region : option string)
| PacketResult (region : string).

Inductive declaration_header :=
| ErrorUnion (visibility name : string) (cases : list string)
| PacketRecord (visibility name : string) (region : option string) (fields : list (string * packet_type))
| PacketFunction (visibility name : string) (region : option string) (result : packet_type)
    (parameters : list (string * packet_type)) (effects : list (string * string)).

Definition read_type (ts : list string) : option (packet_type * list string) :=
  match ts with
  | "usize" :: rest => Some (SizeType, rest)
  | "byte" :: rest | "u8" :: rest => Some (ByteType, rest)
  | "Unit" :: rest => Some (UnitType, rest)
  | "Result" :: "<" :: "ValidatedPacket" :: "<" :: region :: ">" :: "," ::
    "ValidationError" :: ">" :: rest => Some (PacketResult region, rest)
  | mode :: "<" :: region :: ">" :: "Span" :: "<" :: "byte" :: ">" :: rest =>
    Some (BorrowedBytes mode (Some region), rest)
  | mode :: "Span" :: "<" :: "byte" :: ">" :: rest => Some (BorrowedBytes mode None, rest)
  | _ => None
  end.

Fixpoint read_parameters (fuel : nat) (ts : list string)
    : option (list (string * packet_type) * list string) :=
  match fuel with
  | O => None
  | S available =>
    match read_type ts with
    | Some (t, name :: ")" :: tail) => Some ([(name, t)], tail)
    | Some (t, name :: "," :: rest) =>
      match read_parameters available rest with
      | Some (parameters, tail) => Some ((name, t) :: parameters, tail)
      | None => None
      end
    | _ => None
    end
  end.

Definition read_signature (ts : list string) :=
  let '(region, parameters) :=
    match ts with
    | "<" :: "region" :: r :: ">" :: rest => (Some r, rest)
    | _ => (None, ts)
    end in
  match parameters with
  | "(" :: rest =>
    match read_parameters 3 rest with
    | Some (fields, tail) => Some (region, fields, tail)
    | None => None
    end
  | _ => None
  end.

Definition parse_declaration (origin limit : N) (bytes : list nat) : option declaration_header :=
  match statement_tokens origin limit bytes with
  | Some [vis; "union"; name; "{"; a; ";"; b; ";"; c; ";"; d; ";"; "}"] =>
    Some (ErrorUnion vis name [a; b; c; d])
  | Some (vis :: "record" :: name :: rest) =>
    match read_signature rest with
    | Some (region, fields, [";"]) => Some (PacketRecord vis name region fields)
    | _ => None
    end
  | Some (vis :: rest) =>
    match read_type rest with
    | Some (t, name :: signature) =>
      match read_signature signature with
      | Some (region, parameters, []) => Some (PacketFunction vis name region t parameters [])
      | Some (region, parameters, ["~>"; op1; "("; p1; ")"; ","; op2; "("; p2; ")"]) =>
        Some (PacketFunction vis name region t parameters [(op1, p1); (op2, p2)])
      | _ => None
      end
    | _ => None
    end
  | _ => None
  end.

Definition packet_interface : list declaration_header :=
  let region := Some "'dst" in
  let input := ("pkt", BorrowedBytes "in" None) in
  let count := ("payloadLen", SizeType) in
  [ErrorUnion "public" "ValidationError"
     ["FramingShort"; "BadMagicOrFlags"; "LengthOutOfBounds"; "ChecksumRejected"];
   PacketRecord "public" "ValidatedPacket" region
     [("CopiedBytes", SizeType); ("PayloadView", BorrowedBytes "in" region)];
   PacketFunction "private" "CopyPacketToDst" None UnitType
     [("dst", BorrowedBytes "ref" None); input; count] [];
   PacketFunction "private" "ComputePacketChecksum" None ByteType
     [input; ("rawLen", ByteType); count] [];
   PacketFunction "public" "PrepareAndValidatePacket" region (PacketResult "'dst")
     [("dst", BorrowedBytes "ref" region); input] [("writes", "dst"); ("reads", "pkt")]].

Fixpoint declaration_headers_after (previous : N) (rows : list (N * N * list nat))
    : option (list declaration_header) :=
  match rows with
  | [] => Some []
  | (origin, limit, bytes) :: rest =>
    if (previous <=? origin)%N then
      match parse_declaration origin limit bytes, declaration_headers_after limit rest with
      | Some parsed, Some tail => Some (parsed :: tail)
      | _, _ => None
      end
    else None
  end.

(* The loop's upper bound has an explicit [usize representation](../../docs/language/first-release.md).
   Do not accept an unsuffixed literal or strip arbitrary trailing tokens. *)
Definition usize_literal (word : string) : option nat :=
  let n := String.length word - 5 in
  if String.eqb (String.substring n 5 word) "usize" then
    match atom (String.substring 0 n word) with
    | Some (Literal value) => Some value
    | _ => None
    end
  else None.

Definition checksum_body (origin limit : N) (bytes : list nat) : option AuthoredChecksum :=
  match statement_tokens origin limit bytes with
  | Some ["{"; "var"; "u8"; "acc"; "="; seed; "^"; "rawLen"; ";";
          "foreach"; "("; "let"; "i"; "in"; start; ".."; bound; ")"; "{";
          "if"; "("; "i"; "<"; "payloadLen"; ")"; "{";
          "acc"; "="; "acc"; "^"; "pkt"; "["; offset; "+"; "i"; "]"; ";"; "}"; "}";
          "return"; "acc"; ";"; "}"] =>
    match atom seed, atom start, usize_literal bound, atom offset with
    | Some (Literal s), Some (Literal i), Some n, Some (Literal o) =>
      Some (mkAuthoredChecksum s i n o)
    | _, _, _, _ => None
    end
  | _ => None
  end.

Definition copy_local_name (name : string) : bool :=
  match atom name with
  | Some _ => false
  | None => match name with
            | EmptyString | "var" | "let" | "return" | "in" | "ref" => false
            | String first rest =>
              let n := nat_of_ascii first in
              ((65 <=? n) && (n <=? 90) || (97 <=? n) && (n <=? 122) || (n =? 95)) &&
              forallb word_char (list_ascii_of_string rest)
            end
  end.

Definition copy_body (origin limit : N) (bytes : list nat) : option (nat * nat) :=
  match statement_tokens origin limit bytes with
  | Some ["{"; "var"; target; "="; "dst"; "."; "Slice"; "("; dst_offset; ","; "payloadLen"; ")"; ";";
          "let"; source; "="; "pkt"; "."; "Slice"; "("; pkt_offset; ","; "payloadLen"; ")"; ";";
          receiver; "."; "CopyPrefix"; "("; argument; ","; "payloadLen"; ")"; ";"; "}"] =>
    if copy_local_name target && copy_local_name source && negb (String.eqb target source) &&
       String.eqb target receiver && String.eqb source argument then
      match atom dst_offset, atom pkt_offset with
      | Some (Literal d), Some (Literal p) => Some (d, p)
      | _, _ => None
      end
    else None
  | _ => None
  end.

Definition checksum_call (origin limit : N) (bytes : list nat) : bool :=
  match statement_tokens origin limit bytes with
  | Some ["let"; "actualChecksum"; "="; "ComputePacketChecksum"; "(";
          "in"; "pkt"; ","; "rawLen"; ","; "payloadLen"; ")"; ";"] => true
  | _ => false
  end.

Definition copy_call (origin limit : N) (bytes : list nat) : bool :=
  match statement_tokens origin limit bytes with
  | Some ["CopyPacketToDst"; "("; "ref"; "dst"; ","; "in"; "pkt"; ","; "payloadLen"; ")"; ";"] => true
  | _ => false
  end.

Definition scrub_statement (origin limit : N) (bytes : list nat) : option AuthoredScrub :=
  match statement_tokens origin limit bytes with
  | Some ["dst"; "."; "Fill"; "("; offset; ","; count; ","; value; ")"; ";"] =>
    match atom offset, atom count, atom value with
    | Some (Literal o), Some (Literal n), Some (Literal v) => Some (mkAuthoredScrub o n v)
    | _, _, _ => None
    end
  | _ => None
  end.

Definition header_write (magic raw_len checksum flags : nat)
    (origin limit : N) (bytes : list nat) : option (nat * nat) :=
  match statement_tokens origin limit bytes with
  | Some ["dst"; "["; index; "]"; "="; name; ";"] =>
    let offset :=
      match name with
      | "magic" => Some magic
      | "rawLen" => Some raw_len
      | "expectedChecksum" => Some checksum
      | "flags" => Some flags
      | _ => None
      end in
    match atom index, offset with
    | Some (Literal i), Some source => Some (i, source)
    | _, _ => None
    end
  | _ => None
  end.

Inductive parsed_return :=
| ReturnError (reason : AuthoredExit)
| ReturnPacket (copied extent : string) (view : AuthoredView).

Definition return_statement (origin limit : N) (bytes : list nat)
    : option parsed_return :=
  match statement_tokens origin limit bytes with
  | Some ["return"; "Err"; "("; reason; ")"; ";"] =>
    match reason with
    | "FramingShort" => Some (ReturnError ExitFramingShort)
    | "BadMagicOrFlags" => Some (ReturnError ExitBadMagicOrFlags)
    | "LengthOutOfBounds" => Some (ReturnError ExitLengthOutOfBounds)
    | "ChecksumRejected" => Some (ReturnError ExitChecksumRejected)
    | _ => None
    end
  | Some ["return"; "Ok"; "("; "ValidatedPacket"; "("; copied; ",";
          "in"; owner; "."; "Slice"; "("; offset; ","; extent; ")";
          "."; "ReadOnly"; "("; ")"; ")"; ")"; ";"] =>
    match atom copied, atom owner, atom offset, atom extent with
    | Some (NameRef c), Some (NameRef o), Some (Literal n), Some (NameRef e) =>
      if String.eqb o "dst" || String.eqb o "pkt"
      then Some (ReturnPacket c e (mkAuthoredView (String.eqb o "dst") true n))
      else None
    | _, _, _, _ => None
    end
  | _ => None
  end.

Fixpoint return_statements_after (previous : N) (rows : list (N * N * list nat))
    : option (list parsed_return) :=
  match rows with
  | [] => Some []
  | (origin, limit, bytes) :: rest =>
    if (previous <=? origin)%N then
      match return_statement origin limit bytes, return_statements_after limit rest with
      | Some parsed, Some tail => Some (parsed :: tail)
      | _, _ => None
      end
    else None
  end.

(* Every fragment must occur at its claimed interval of the same body.
   The intervening tokens account for all braces, without permitting extra
   statements or unexamined conditional arms. *)
Definition source_fragment := (N * N * list nat)%type.

Fixpoint same_list {A : Type} (eqb : A -> A -> bool) (xs ys : list A) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: rest, y :: tail => eqb x y && same_list eqb rest tail
  | _, _ => false
  end.

Definition gap_tokens (bytes : list nat) (expected : list string) : bool :=
  same_list String.eqb (tokens (map ascii_of_nat bytes) []) expected.

Fixpoint cover_fragments (cursor limit : N) (remaining : list nat)
    (parts : list (list string * source_fragment)) : bool :=
  match parts with
  | [] => gap_tokens remaining ["}"]
  | (gap, (start, stop, bytes)) :: rest =>
    if (cursor <=? start)%N && (start <? stop)%N && (stop <=? limit)%N &&
       N.eqb (stop - start) (N.of_nat (List.length bytes)) then
    let prefix := N.to_nat (start - cursor) in
    let width := N.to_nat (stop - start) in
    let tail := skipn prefix remaining in
    gap_tokens (firstn prefix remaining) gap &&
    same_list Nat.eqb (firstn width tail) bytes &&
    cover_fragments stop limit (skipn width tail) rest
    else false
  end.

Definition validator_body (origin limit : N) (bytes : list nat)
    (parts : list source_fragment) : bool :=
  if (origin <? limit)%N && N.eqb (limit - origin) (N.of_nat (List.length bytes)) then
    match parts with
    | [frame; frame_return; scrub; magic; raw_len; expected; flags; payload_len;
       header; header_return; length_guard; length_return; checksum_call;
       checksum_guard; checksum_return; write_magic; write_length; write_checksum;
       write_flags; copy_call; success_return] =>
      cover_fragments origin limit bytes
        [(["{"], frame); (["{"], frame_return); (["}"], scrub);
         ([], magic); ([], raw_len); ([], expected); ([], flags); ([], payload_len);
         ([], header); (["{"], header_return);
         (["}"], length_guard); (["{"], length_return);
         (["}"], checksum_call); ([], checksum_guard); (["{"], checksum_return);
         (["}"], write_magic); ([], write_length); ([], write_checksum); ([], write_flags);
         ([], copy_call); ([], success_return)]
    | _ => false
    end
  else false.

(* Read the [packet contracts](../../examples/first_slice.hf) between the
   previously bound function signature and opening brace. *)
Inductive span_role := Destination | Packet.
Inductive access_right := Read | Write.
Inductive requirement :=
| Access (role : span_role) (right : access_right)
| MinimumLength (role : span_role) (limit : nat)
| DisjointSpans
| PayloadLimit (limit : nat)
| PayloadFits (offset : nat) (role : span_role).

Definition read_role (name : string) : option span_role :=
  match name with "dst" => Some Destination | "pkt" => Some Packet | _ => None end.

Definition read_bound (literal : string) (build : nat -> requirement)
    (rest : list string) : option (requirement * list string) :=
  match atom literal with Some (Literal n) => Some (build n, rest) | _ => None end.

Definition read_requirement (ts : list string) : option (requirement * list string) :=
  match ts with
  | name :: "." :: "CanRead" :: rest =>
    option_map (fun r => (Access r Read, rest)) (read_role name)
  | name :: "." :: "CanWrite" :: rest =>
    option_map (fun r => (Access r Write, rest)) (read_role name)
  | name :: "." :: "Length" :: ">=" :: n :: rest =>
    match read_role name with Some r => read_bound n (MinimumLength r) rest | None => None end
  | "dst" :: "." :: "Disjoint" :: "(" :: "pkt" :: ")" :: rest =>
    Some (DisjointSpans, rest)
  | "payloadLen" :: "<=" :: n :: rest => read_bound n PayloadLimit rest
  | n :: "+" :: "payloadLen" :: "<=" :: name :: "." :: "Length" :: rest =>
    match read_role name with Some r => read_bound n (fun k => PayloadFits k r) rest | None => None end
  | _ => None
  end.

Fixpoint read_contract (fuel : nat) (ts : list string)
    : option (list requirement * list string) :=
  match ts with
  | "requires" :: more =>
    match fuel, read_requirement more with
    | S n, Some (clause, rest) =>
      option_map (fun result => (clause :: fst result, snd result)) (read_contract n rest)
    | _, _ => None
    end
  | _ => Some ([], ts)
  end.

Definition contract_block (header_stop origin limit body_start : N) (bytes : list nat) :=
  if N.eqb header_stop origin && N.eqb limit body_start then
    match statement_tokens origin limit bytes with Some ts => read_contract 9 ts | None => None end
  else None.

Definition entry_requirements := [Access Destination Read; Access Destination Write; Access Packet Read].
Definition checksum_requirements := [Access Packet Read; PayloadLimit 4; PayloadFits 4 Packet].
Definition copy_requirements := (entry_requirements ++
  [MinimumLength Destination 8; MinimumLength Packet 4; DisjointSpans;
   PayloadLimit 4; PayloadFits 4 Packet; PayloadFits 4 Destination])%list.

(* The bounded [validator contract](packet_contract.v) interprets each
   constructor at the corresponding source clause. *)
Inductive guarantee :=
| ResultRights | ValidIffSuccess | FramingUnchanged | ProtocolScrub | HeaderCopied
| ExactView | PayloadCopied | PaddingCleared | SuffixUnchanged | OutcomeAgrees.

Definition validator_clauses :=
  [ResultRights; ValidIffSuccess; FramingUnchanged; ProtocolScrub; HeaderCopied;
   ExactView; PayloadCopied; PaddingCleared; SuffixUnchanged; OutcomeAgrees].

Definition guarantee_text (clause : guarantee) : string :=
  match clause with
  | ResultRights => "ensures (if (result is Ok(ValidatedPacket(copied, payloadView))) copied <= 4 && payloadView.Length == copied && payloadView.CanRead && !payloadView.CanWrite else dst.Length == old(dst.Length) && dst.CanRead && dst.CanWrite)"
  | ValidIffSuccess => "ensures SpecPacketValid(in old(dst), in pkt) <==> (result is Ok(_))"
  | FramingUnchanged => "ensures (result is Err(FramingShort)) ==> dst == old(dst)"
  | ProtocolScrub => "ensures ((result is Err(_)) && !(result is Err(FramingShort)) && dst.Length >= 8) ==> dst.Slice(0, 8).Model.All(b => b == 0x00)"
  | HeaderCopied => "ensures (result is Ok(_)) ==> dst.Slice(0, 4).Model == pkt.Slice(0, 4).Model"
  | ExactView => "ensures ((result is Ok(_)) && dst.Length >= 8 && pkt.Length >= 4 && usize.From(pkt[1]) <= 4 && 4 + usize.From(pkt[1]) <= dst.Length) ==> result == Ok(ValidatedPacket(usize.From(pkt[1]), in dst.Slice(4, usize.From(pkt[1])).ReadOnly()))"
  | PayloadCopied => "ensures (forall (usize i) when result is Ok(ValidatedPacket(copied, _)) && copied <= 4 && i >= 4 && i < 4 + copied && i < dst.Length && i < pkt.Length => dst[i] == pkt[i])"
  | PaddingCleared => "ensures (forall (usize i) when result is Ok(ValidatedPacket(copied, _)) && copied <= 4 && i >= 4 + copied && i >= 4 && i < 8 && i < dst.Length => dst[i] == 0x00)"
  | SuffixUnchanged => "ensures (forall (usize i) when i >= 8 && i < dst.Length && i < old(dst.Length) => dst[i] == old(dst)[i])"
  | OutcomeAgrees => "ensures PacketOutcome(result) == SpecPacketOutcome(in old(dst), in pkt)"
  end.

Definition validator_guarantees : list string :=
  flat_map (fun clause => tokens (list_ascii_of_string (guarantee_text clause)) []) validator_clauses.

Definition meets (inp : PacketInput) (rights : span_role -> access_right -> Prop)
    (clause : requirement) : Prop :=
  let extent r := match r with Destination => pi_dst_len inp | Packet => pi_pkt_len inp end in
  match clause with
  | Access r a => rights r a
  | MinimumLength r n => n <= extent r
  | DisjointSpans => Layout.disjoint_test (pi_destination inp) (pi_packet inp) = true
  | PayloadLimit n => pi_raw_len inp <= n
  | PayloadFits offset r => offset + pi_raw_len inp <= extent r
  end.

Definition meets_contract (contract : option (list requirement * list string)) inp rights :=
  match contract with Some (clauses, _) => Forall (meets inp rights) clauses | None => False end.

Lemma helper_requirements_after_guards inp rights :
  Forall (meets inp rights) entry_requirements ->
  evaluate_framing canonical_framing inp = true -> evaluate_length canonical_length inp = true ->
  Forall (meets inp rights) copy_requirements /\ Forall (meets inp rights) checksum_requirements.
Proof.
  intros perms framed bounded.
  rewrite authored_framing_matches_reference in framed. unfold framing_ok in framed.
  apply andb_true_iff in framed as [lengths disjoint].
  apply andb_true_iff in lengths as [dst pkt]. apply Nat.leb_le in dst, pkt.
  apply authored_length_guards_payload_extents in bounded as [count [pkt_fit dst_fit]].
  cbn [canonical_length length_payload_limit length_packet_offset length_destination_offset] in count, pkt_fit, dst_fit.
  unfold entry_requirements in perms. repeat match goal with
  | h : Forall _ (_ :: _) |- _ => inversion h; subst; clear h
  end.
  split; apply Forall_forall; intros clause member;
    cbn [copy_requirements checksum_requirements entry_requirements app In] in member;
    repeat destruct member as [<- | member]; try contradiction; assumption.
Qed.

End GuardSyntax.

Module PacketWords.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The two length additions have identical operands. Distinguish their
   occurrences in both the [validator](../../examples/first_slice.hf) and
   the [lowering](../toolchain/first_slice.py) by ordered, disjoint spans. *)
Record locations := locate {
  lhs_start : nat; lhs_end : nat;
  rhs_start : nat; rhs_end : nat;
  c_start : nat; c_end : nat
}.

Definition fragment (source : list nat) (start stop : nat) :=
  map ascii_of_nat (firstn (stop - start) (skipn start source)).

Definition matches (source lowered : list nat) (index : nat) (operand : string)
    (site : AuthoredGuardSite) (pos : locations) : bool :=
  (site_index site =? index) && (lowered_c_tag site =? S index) &&
  (source_start site =? lhs_start pos) && (source_end site =? rhs_end pos) &&
  (lhs_end pos <? rhs_start pos) && (rhs_end pos <=? List.length source) &&
  String.eqb (string_of_list_ascii (fragment source (lhs_start pos) (lhs_end pos))) "4" &&
  (match GuardSyntax.tokens (fragment source (lhs_end pos) (rhs_start pos)) [] with
   | ["+"] => true | _ => false end) &&
  String.eqb (string_of_list_ascii (fragment source (rhs_start pos) (rhs_end pos))) operand &&
  (c_end pos <=? List.length lowered) &&
  String.eqb (string_of_list_ascii (fragment lowered (c_start pos) (c_end pos)))
    ("(4UL + " ++ operand ++ ")")%string.

Definition check (source lowered : list nat) (sites : list AuthoredGuardSite)
    (positions : list locations) (loop_start loop_stop guard_start guard_stop : nat) :=
  match sites, positions with
  | [loop; packet; destination], [i; pkt; dst] =>
      (loop_start <=? source_start loop) && (source_end loop <=? loop_stop) &&
      (loop_stop <=? guard_start) && (guard_start <=? source_start packet) &&
      (source_end packet <=? source_start destination) && (source_end destination <=? guard_stop) &&
      (c_end i <=? c_start pkt) && (c_end pkt <=? c_start dst) &&
      matches source lowered 0 "i" loop i &&
      matches source lowered 1 "payloadLen" packet pkt &&
      matches source lowered 2 "payloadLen" destination dst
  | _, _ => false
  end.

Definition fits (offset count : nat) := (N.of_nat offset + N.of_nat count < 2 ^ 64)%N.

(* Both length additions can run before the full length test succeeds.
   The first disjunct alone must suffice, even on a length refusal. *)
Theorem guard_nonoverflow inp :
  ((length_payload_limit canonical_length <? pi_raw_len inp) = false ->
    fits (length_packet_offset canonical_length) (pi_raw_len inp) /\
    fits (length_destination_offset canonical_length) (pi_raw_len inp)) /\
  (forall i, evaluate_length canonical_length inp = true ->
    (i <? pi_raw_len inp) = true ->
    fits (checksum_payload_offset canonical_checksum) i /\
    checksum_payload_offset canonical_checksum + i < pi_pkt_len inp).
Proof.
  assert (safe : forall n, n <= 4 -> fits 4 n).
  { intros n bound. apply Layout.packet_usize_add_no_overflow. lia. }
  split.
  - intro allowed. apply Nat.ltb_ge in allowed. split; apply safe; exact allowed.
  - intros i allowed selected. apply Nat.ltb_lt in selected.
    apply authored_length_guards_payload_extents in allowed as [limit [packet _]].
    cbn [canonical_length length_payload_limit length_packet_offset] in limit, packet.
    cbn [canonical_checksum checksum_payload_offset]. split; [apply safe |]; lia.
Qed.

End PacketWords.

End PacketAuthoredCore.
