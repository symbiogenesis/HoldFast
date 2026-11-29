(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.

(* Composed synchronous qualification fixture PrepareAndInspect for [core-design](../../docs/language/core-design.md#composed-qualification-fixture). *)
Module PrepareAndInspect.

(* ================================================================= *)
(* Part 1: Domain Types, Tokens, Outcomes, and Trace Events          *)
(* ================================================================= *)

Record Workspace : Type := mkWorkspace {
  ws_bytes : list nat;
  ws_audit : nat;
}.

Inductive PrepToken : Type :=
| PreparationOpen
| PreparationClosed.

Inductive RejectReason : Type :=
| SourceTooShort
| TooLarge
| InvalidHeader
| ViewNotRequested.

Inductive PrepOutcome : Type :=
| Ready (len : nat) (prefix : list nat) (tok : PrepToken)
| Rejected (reason : RejectReason) (ws : Workspace) (tok : PrepToken).

Inductive TraceEvent : Type :=
| ReadInput (idx : nat) (byte : nat)
| WriteDestination (idx : nat) (byte : nat)
| FillCallback (idx : nat)
| CopyCallback (idx : nat).

Inductive InspectAction : Type :=
| VisitContinue
| VisitBreak
| VisitNext.

Record RunResult : Type := mkRunResult {
  rr_outcome : PrepOutcome;
  rr_workspace : Workspace;
  rr_input : list nat;
  rr_frame : list nat;
  rr_trace : list TraceEvent;
}.

(* ================================================================= *)
(* Part 2: Total Operations, Header Check, and Inspection Model      *)
(* ================================================================= *)

Fixpoint set_nth (xs : list nat) (idx val : nat) : list nat :=
  match xs, idx with
  | [], _ => []
  | _ :: tl, 0 => val :: tl
  | hd :: tl, S k => hd :: set_nth tl k val
  end.

Fixpoint fill_zero_from (start count : nat) (buf : list nat) : list nat * list TraceEvent :=
  match count with
  | 0 => (buf, [])
  | S rem =>
      let buf1 := set_nth buf start 0 in
      let '(buf2, tr) := fill_zero_from (S start) rem buf1 in
      (buf2, FillCallback start :: WriteDestination start 0 :: tr)
  end.

Fixpoint copy_prefix_from
  (start count : nat) (input buf : list nat) : list nat * list TraceEvent :=
  match count with
  | 0 => (buf, [])
  | S rem =>
      let b := nth start input 0 in
      let buf1 := set_nth buf start b in
      let '(buf2, tr) := copy_prefix_from (S start) rem input buf1 in
      (buf2, ReadInput start b :: CopyCallback start :: WriteDestination start b :: tr)
  end.

Definition descriptor_check (prefix : list nat) (n : nat) : bool :=
  match prefix with
  | tag :: len_field :: _ =>
      (2 <=? n) && (Nat.eqb tag 1 || Nat.eqb tag 2) && (len_field <=? n)
  | _ => false
  end.

Fixpoint visited_count_from (i count : nat) (controls : list InspectAction) : nat :=
  match count with
  | 0 => 0
  | S rem =>
      match nth i controls VisitNext with
      | VisitBreak => 1
      | VisitContinue | VisitNext => S (visited_count_from (S i) rem controls)
      end
  end.

Definition visited_count (n : nat) (controls : list InspectAction) : nat :=
  visited_count_from 0 n controls.

Fixpoint inspect_prefix_from
  (i count : nat) (controls : list InspectAction) (ws : Workspace) : Workspace :=
  match count with
  | 0 => ws
  | S rem =>
      let ws_step := mkWorkspace (ws_bytes ws) (S (ws_audit ws)) in
      match nth i controls VisitNext with
      | VisitBreak => ws_step
      | VisitContinue | VisitNext => inspect_prefix_from (S i) rem controls ws_step
      end
  end.

Definition finish_token (tok : PrepToken) : PrepToken :=
  match tok with
  | PreparationOpen => PreparationClosed
  | PreparationClosed => PreparationClosed
  end.

Definition run_prepare_and_inspect
  (N : nat)
  (ws0 : Workspace)
  (input : list nat)
  (n : nat)
  (controls : list InspectAction)
  (keep_view : bool)
  (secret : nat)
  (frame : list nat)
  (tok : PrepToken) : RunResult :=
  let s := length input in
  let '(filled_bytes, fill_trace) := fill_zero_from 0 N (ws_bytes ws0) in
  let ws_init := mkWorkspace filled_bytes 0 in
  if negb (n <=? s) then
    let tok' := finish_token tok in
    mkRunResult (Rejected SourceTooShort ws_init tok') ws_init input frame fill_trace
  else if negb (n <=? N) then
    let tok' := finish_token tok in
    mkRunResult (Rejected TooLarge ws_init tok') ws_init input frame fill_trace
  else
    let '(copied_bytes, copy_trace) := copy_prefix_from 0 n input filled_bytes in
    let ws_copied := mkWorkspace copied_bytes 0 in
    let tr := fill_trace ++ copy_trace in
    let prefix := firstn n copied_bytes in
    if negb (descriptor_check prefix n) then
      let tok' := finish_token tok in
      mkRunResult (Rejected InvalidHeader ws_copied tok') ws_copied input frame tr
    else
      let ws_inspected := inspect_prefix_from 0 n controls ws_copied in
      let tok' := finish_token tok in
      let out :=
        if keep_view
        then Ready n (firstn n (ws_bytes ws_inspected)) tok'
        else Rejected ViewNotRequested ws_inspected tok' in
      mkRunResult out ws_inspected input frame tr.

Inductive HeaderCheckResult : Type :=
| HdrOk
| HdrErr (reason : RejectReason).

Definition check_header_result (prefix : list nat) (n : nat) : HeaderCheckResult :=
  if descriptor_check prefix n then HdrOk else HdrErr InvalidHeader.

Definition run_prepare_and_inspect_propagated
  (N : nat)
  (ws0 : Workspace)
  (input : list nat)
  (n : nat)
  (controls : list InspectAction)
  (keep_view : bool)
  (secret : nat)
  (frame : list nat)
  (tok : PrepToken) : RunResult :=
  let s := length input in
  let '(filled_bytes, fill_trace) := fill_zero_from 0 N (ws_bytes ws0) in
  let ws_init := mkWorkspace filled_bytes 0 in
  if negb (n <=? s) then
    let tok' := finish_token tok in
    mkRunResult (Rejected SourceTooShort ws_init tok') ws_init input frame fill_trace
  else if negb (n <=? N) then
    let tok' := finish_token tok in
    mkRunResult (Rejected TooLarge ws_init tok') ws_init input frame fill_trace
  else
    let '(copied_bytes, copy_trace) := copy_prefix_from 0 n input filled_bytes in
    let ws_copied := mkWorkspace copied_bytes 0 in
    let tr := fill_trace ++ copy_trace in
    let prefix := firstn n copied_bytes in
    match check_header_result prefix n with
    | HdrErr reason =>
        let tok' := finish_token tok in
        mkRunResult (Rejected reason ws_copied tok') ws_copied input frame tr
    | HdrOk =>
        let ws_inspected := inspect_prefix_from 0 n controls ws_copied in
        let tok' := finish_token tok in
        let out :=
          if keep_view
          then Ready n (firstn n (ws_bytes ws_inspected)) tok'
          else Rejected ViewNotRequested ws_inspected tok' in
        mkRunResult out ws_inspected input frame tr
    end.

Definition run_secret_branch_probe
  (N : nat)
  (ws0 : Workspace)
  (input : list nat)
  (n : nat)
  (controls : list InspectAction)
  (keep_view : bool)
  (secret : nat)
  (frame : list nat)
  (tok : PrepToken) : RunResult :=
  let effective_keep := if Nat.eqb secret 0 then keep_view else negb keep_view in
  run_prepare_and_inspect N ws0 input n controls effective_keep secret frame tok.

(* ================================================================= *)
(* Part 3: Structural and Trace Helper Lemmas                        *)
(* ================================================================= *)

Definition outcome_token (o : PrepOutcome) : PrepToken :=
  match o with
  | Ready _ _ tok => tok
  | Rejected _ _ tok => tok
  end.

Definition no_input_reads (tr : list TraceEvent) : Prop :=
  Forall (fun ev => match ev with ReadInput _ _ => False | _ => True end) tr.

Definition is_fill_cb (ev : TraceEvent) : bool :=
  match ev with FillCallback _ => true | _ => false end.

Definition is_copy_cb (ev : TraceEvent) : bool :=
  match ev with CopyCallback _ => true | _ => false end.

Definition count_events (p : TraceEvent -> bool) (tr : list TraceEvent) : nat :=
  length (filter p tr).

Lemma finish_token_closed : forall tok,
  finish_token tok = PreparationClosed.
Proof.
  intros []; reflexivity.
Qed.

Lemma set_nth_length : forall xs i v,
  length (set_nth xs i v) = length xs.
Proof.
  induction xs as [| x xs' IH]; intros [| i'] v; cbn; auto.
Qed.

Lemma set_nth_app_right : forall pre suf v,
  set_nth (pre ++ suf) (length pre) v = pre ++ set_nth suf 0 v.
Proof.
  induction pre as [| p pre' IH]; intros suf v; cbn.
  - reflexivity.
  - f_equal. apply IH.
Qed.

Lemma set_nth_app_right_len : forall pre suf idx v,
  idx = length pre ->
  set_nth (pre ++ suf) idx v = pre ++ set_nth suf 0 v.
Proof.
  intros pre suf idx v ->. apply set_nth_app_right.
Qed.

Lemma firstn_exact_len : forall (A : Type) (xs : list A),
  firstn (length xs) xs = xs.
Proof.
  induction xs as [| x xs' IH]; cbn; [reflexivity | f_equal; exact IH].
Qed.

Lemma firstn_app_exact : forall (A : Type) (xs ys : list A),
  firstn (length xs) (xs ++ ys) = xs.
Proof.
  induction xs as [| x xs' IH]; intros ys; cbn; [reflexivity | f_equal; apply IH].
Qed.

Lemma skipn_app_exact : forall (A : Type) (xs ys : list A),
  skipn (length xs) (xs ++ ys) = ys.
Proof.
  induction xs as [| x xs' IH]; intros ys; cbn; [reflexivity | apply IH].
Qed.

Lemma firstn_nth_extend : forall xs i,
  i < length xs ->
  firstn (S i) xs = firstn i xs ++ [nth i xs 0].
Proof.
  induction xs as [| x xs' IH]; intros [| i'] Hlt; cbn in *.
  - inversion Hlt.
  - inversion Hlt.
  - reflexivity.
  - f_equal. apply IH. apply Nat.succ_lt_mono. exact Hlt.
Qed.

Lemma firstn_set_nth_prefix : forall xs i v,
  i < length xs ->
  firstn (S i) (set_nth xs i v) = firstn i xs ++ [v].
Proof.
  induction xs as [| x xs' IH]; intros [| i'] v Hlt; cbn in *.
  - inversion Hlt.
  - inversion Hlt.
  - reflexivity.
  - f_equal. apply IH. apply Nat.succ_lt_mono. exact Hlt.
Qed.

Lemma fill_zero_from_spec : forall count start buf,
  start + count = length buf ->
  fst (fill_zero_from start count buf) = firstn start buf ++ repeat 0 count.
Proof.
  induction count as [| count' IH]; intros start buf Hlen; cbn.
  - rewrite app_nil_r.
    replace start with (length buf) by (rewrite <- Hlen, Nat.add_0_r; reflexivity).
    symmetry. apply firstn_exact_len.
  - destruct (fill_zero_from (S start) count' (set_nth buf start 0)) as [buf2 tr2] eqn:Hrec.
    cbn.
    assert (Hrec_fst : fst (fill_zero_from (S start) count' (set_nth buf start 0)) = buf2).
    { rewrite Hrec. reflexivity. }
    rewrite <- Hrec_fst.
    rewrite IH.
    + rewrite firstn_set_nth_prefix by (rewrite <- Hlen; apply Nat.lt_add_pos_r, Nat.lt_0_succ).
      rewrite <- app_assoc. reflexivity.
    + rewrite set_nth_length, <- Hlen, Nat.add_succ_r, Nat.add_succ_l. reflexivity.
Qed.

Lemma fill_zero_from_trace_counts : forall count start buf,
  let tr := snd (fill_zero_from start count buf) in
  no_input_reads tr /\
  count_events is_copy_cb tr = 0 /\
  count_events is_fill_cb tr = count.
Proof.
  induction count as [| count' IH]; intros start buf; cbn.
  - split; [constructor | split; reflexivity].
  - destruct (fill_zero_from (S start) count' (set_nth buf start 0)) as [buf2 tr2] eqn:Hrec.
    specialize (IH (S start) (set_nth buf start 0)).
    rewrite Hrec in IH. cbn in IH.
    destruct IH as [Hno [Hcopy Hfill]].
    unfold no_input_reads, count_events in *; cbn in *.
    repeat split.
    + constructor; [exact I | constructor; [exact I | exact Hno]].
    + exact Hcopy.
    + f_equal. exact Hfill.
Qed.

Lemma copy_prefix_from_spec : forall count start N input,
  start + count <= length input ->
  start + count <= N ->
  fst (copy_prefix_from start count input (firstn start input ++ repeat 0 (N - start))) =
  firstn (start + count) input ++ repeat 0 (N - (start + count)).
Proof.
  induction count as [| count' IH]; intros start N input Hsin HN; cbn.
  - rewrite Nat.add_0_r. reflexivity.
  - assert (Hlen_pre : length (firstn start input) = start).
    { rewrite length_firstn. apply Nat.min_l.
      eapply Nat.le_trans; [apply Nat.le_add_r | exact Hsin]. }
    assert (HltN : start < N).
    { eapply Nat.lt_le_trans; [apply Nat.lt_add_pos_r, Nat.lt_0_succ | exact HN]. }
    assert (HN_sub : N - start = S (N - S start)).
    { rewrite Nat.sub_succ_r. destruct (N - start) eqn:Hd;
        [apply Nat.sub_0_le in Hd; exfalso; eapply Nat.lt_irrefl; eapply Nat.lt_le_trans; [exact HltN | exact Hd] | reflexivity]. }
    rewrite HN_sub. cbn [repeat].
    assert (Hset :
      set_nth (firstn start input ++ 0 :: repeat 0 (N - S start)) start (nth start input 0) =
      firstn start input ++ set_nth (0 :: repeat 0 (N - S start)) 0 (nth start input 0)).
    { apply set_nth_app_right_len. symmetry. exact Hlen_pre. }
    rewrite Hset. cbn [set_nth].
    replace (firstn start input ++ nth start input 0 :: repeat 0 (N - S start))
      with ((firstn start input ++ [nth start input 0]) ++ repeat 0 (N - S start))
      by (rewrite <- app_assoc; reflexivity).
    rewrite <- firstn_nth_extend by
      (eapply Nat.lt_le_trans; [apply Nat.lt_add_pos_r, Nat.lt_0_succ | exact Hsin]).
    destruct (copy_prefix_from (S start) count' input (firstn (S start) input ++ repeat 0 (N - S start)))
      as [buf2 tr2] eqn:Hrec.
    cbn.
    assert (Hfst : fst (copy_prefix_from (S start) count' input (firstn (S start) input ++ repeat 0 (N - S start))) = buf2).
    { rewrite Hrec. reflexivity. }
    rewrite <- Hfst.
    rewrite IH by (rewrite Nat.add_succ_l, <- Nat.add_succ_r; assumption).
    rewrite Nat.add_succ_l, <- Nat.add_succ_r. reflexivity.
Qed.

Lemma copy_prefix_from_trace_counts : forall count start input buf,
  let tr := snd (copy_prefix_from start count input buf) in
  count_events is_fill_cb tr = 0 /\
  count_events is_copy_cb tr = count.
Proof.
  induction count as [| count' IH]; intros start input buf; cbn.
  - split; reflexivity.
  - destruct (copy_prefix_from (S start) count' input (set_nth buf start (nth start input 0)))
      as [buf2 tr2] eqn:Hrec.
    specialize (IH (S start) input (set_nth buf start (nth start input 0))).
    rewrite Hrec in IH. cbn in IH.
    destruct IH as [Hfill Hcopy].
    unfold count_events in *; cbn in *.
    split; [exact Hfill | f_equal; exact Hcopy].
Qed.

Lemma inspect_prefix_from_spec : forall count i controls ws,
  inspect_prefix_from i count controls ws =
  mkWorkspace (ws_bytes ws) (ws_audit ws + visited_count_from i count controls).
Proof.
  induction count as [| count' IH]; intros i controls [bs aud]; cbn.
  - rewrite Nat.add_0_r. reflexivity.
  - destruct (nth i controls VisitNext); cbn.
    + rewrite IH. cbn. rewrite Nat.add_succ_r. reflexivity.
    + rewrite Nat.add_succ_r, Nat.add_0_r. reflexivity.
    + rewrite IH. cbn. rewrite Nat.add_succ_r. reflexivity.
Qed.

Lemma propagated_equiv : forall N ws0 input n controls keep_view secret frame tok,
  run_prepare_and_inspect_propagated N ws0 input n controls keep_view secret frame tok =
  run_prepare_and_inspect N ws0 input n controls keep_view secret frame tok.
Proof.
  intros N ws0 input n controls keep_view secret frame tok.
  unfold run_prepare_and_inspect_propagated, run_prepare_and_inspect, check_header_result.
  destruct (fill_zero_from 0 N (ws_bytes ws0)) as [filled_bytes fill_trace].
  destruct (negb (n <=? length input)); [reflexivity |].
  destruct (negb (n <=? N)); [reflexivity |].
  destruct (copy_prefix_from 0 n input filled_bytes) as [copied_bytes copy_trace].
  destruct (descriptor_check (firstn n copied_bytes) n); reflexivity.
Qed.

(* ================================================================= *)
(* Part 4: Seven Required Qualification Theorems (Zero Axioms)       *)
(* ================================================================= *)

Theorem inhabited_ready_witness :
  let ws0 := mkWorkspace [99; 88; 77; 66] 5 in
  let input := [1; 2; 30; 40] in
  let controls := [VisitNext; VisitContinue; VisitNext; VisitNext] in
  let frame := [11; 22; 33] in
  let res := run_prepare_and_inspect 4 ws0 input 2 controls true 42 frame PreparationOpen in
  length (ws_bytes ws0) = 4 /\
  length input = 4 /\
  rr_outcome res = Ready 2 [1; 2] PreparationClosed /\
  ws_bytes (rr_workspace res) = [1; 2; 0; 0] /\
  ws_audit (rr_workspace res) = 2 /\
  rr_input res = input /\
  rr_frame res = frame.
Proof.
  cbn. repeat split; reflexivity.
Qed.

Theorem all_exits_close_preparation :
  forall N ws0 input n controls keep_view secret frame tok,
    outcome_token
      (rr_outcome (run_prepare_and_inspect N ws0 input n controls keep_view secret frame tok)) =
    PreparationClosed.
Proof.
  intros N ws0 input n controls keep_view secret frame tok.
  unfold run_prepare_and_inspect.
  destruct (fill_zero_from 0 N (ws_bytes ws0)) as [filled_bytes fill_trace].
  destruct (negb (n <=? length input)).
  - cbn. apply finish_token_closed.
  - destruct (negb (n <=? N)).
    + cbn. apply finish_token_closed.
    + destruct (copy_prefix_from 0 n input filled_bytes) as [copied_bytes copy_trace].
      destruct (negb (descriptor_check (firstn n copied_bytes) n)).
      * cbn. apply finish_token_closed.
      * destruct keep_view; cbn; apply finish_token_closed.
Qed.

Theorem short_and_large_refusals_zero_dst_and_no_reads :
  forall N ws0 input n controls keep_view secret frame tok,
    length (ws_bytes ws0) = N ->
    (n > length input \/ n > N) ->
    let res := run_prepare_and_inspect N ws0 input n controls keep_view secret frame tok in
    ws_bytes (rr_workspace res) = repeat 0 N /\
    ws_audit (rr_workspace res) = 0 /\
    no_input_reads (rr_trace res) /\
    (n > length input ->
      rr_outcome res = Rejected SourceTooShort (mkWorkspace (repeat 0 N) 0) PreparationClosed) /\
    (n <= length input -> n > N ->
      rr_outcome res = Rejected TooLarge (mkWorkspace (repeat 0 N) 0) PreparationClosed).
Proof.
  intros N ws0 input n controls keep_view secret frame tok Hlen Hbad.
  unfold run_prepare_and_inspect.
  destruct (fill_zero_from 0 N (ws_bytes ws0)) as [filled_bytes fill_trace] eqn:Hfill.
  assert (Hfill_fst : filled_bytes = repeat 0 N).
  { pose proof (fill_zero_from_spec N 0 (ws_bytes ws0) (eq_sym Hlen)) as Hspec.
    rewrite Hfill in Hspec. cbn in Hspec. exact Hspec. }
  assert (Hfill_tr : no_input_reads fill_trace).
  { pose proof (fill_zero_from_trace_counts N 0 (ws_bytes ws0)) as [Hno _].
    rewrite Hfill in Hno. exact Hno. }
  subst filled_bytes.
  destruct (n <=? length input) eqn:Hns; cbn [negb].
  - apply Nat.leb_le in Hns.
    assert (HnN : n > N).
    { destruct Hbad as [Hgt | Hgt]; [| exact Hgt].
      exfalso. eapply Nat.lt_irrefl. eapply Nat.lt_le_trans; [exact Hgt | exact Hns]. }
    destruct (n <=? N) eqn:HnN_b.
    + apply Nat.leb_le in HnN_b.
      exfalso. eapply Nat.lt_irrefl. eapply Nat.lt_le_trans; [exact HnN | exact HnN_b].
    + cbn. rewrite finish_token_closed.
      repeat split; try reflexivity; try exact Hfill_tr.
      intro Hcon. exfalso. eapply Nat.lt_irrefl. eapply Nat.lt_le_trans; [exact Hcon | exact Hns].
  - apply Nat.leb_gt in Hns.
    cbn. rewrite finish_token_closed.
    repeat split; try reflexivity; try exact Hfill_tr.
    intro Hle. exfalso. eapply Nat.lt_irrefl. eapply Nat.lt_le_trans; [exact Hns | exact Hle].
Qed.

Theorem ready_preserves_copied_prefix_and_tail_zeros :
  forall N ws0 input n controls keep_view secret frame tok m prefix tok',
    length (ws_bytes ws0) = N ->
    let res := run_prepare_and_inspect N ws0 input n controls keep_view secret frame tok in
    rr_outcome res = Ready m prefix tok' ->
    m = n /\
    n <= length input /\
    n <= N /\
    prefix = firstn n input /\
    firstn n (ws_bytes (rr_workspace res)) = firstn n input /\
    skipn n (ws_bytes (rr_workspace res)) = repeat 0 (N - n) /\
    ws_audit (rr_workspace res) = visited_count n controls /\
    rr_input res = input /\
    rr_frame res = frame /\
    tok' = PreparationClosed.
Proof.
  intros N ws0 input n controls keep_view secret frame tok m prefix tok' Hlen res Hready.
  unfold res, run_prepare_and_inspect in *.
  destruct (fill_zero_from 0 N (ws_bytes ws0)) as [filled_bytes fill_trace] eqn:Hfill.
  assert (Hfill_fst : filled_bytes = repeat 0 N).
  { pose proof (fill_zero_from_spec N 0 (ws_bytes ws0) (eq_sym Hlen)) as Hspec.
    rewrite Hfill in Hspec. cbn in Hspec. exact Hspec. }
  subst filled_bytes.
  destruct (n <=? length input) eqn:Hns; cbn [negb] in Hready; [| discriminate].
  apply Nat.leb_le in Hns.
  destruct (n <=? N) eqn:HnN; cbn [negb] in Hready; [| discriminate].
  apply Nat.leb_le in HnN.
  destruct (copy_prefix_from 0 n input (repeat 0 N)) as [copied_bytes copy_trace] eqn:Hcopy.
  assert (Hcopy_fst : copied_bytes = firstn n input ++ repeat 0 (N - n)).
  { pose proof (copy_prefix_from_spec n 0 N input Hns HnN) as Hspec.
    cbn in Hspec. rewrite Nat.sub_0_r in Hspec. rewrite Hcopy in Hspec. cbn in Hspec. exact Hspec. }
  subst copied_bytes.
  destruct (descriptor_check (firstn n (firstn n input ++ repeat 0 (N - n))) n) eqn:Hchk;
    cbn [negb] in Hready; [| discriminate].
  destruct keep_view; [| discriminate].
  rewrite inspect_prefix_from_spec in Hready. cbn in Hready.
  inversion Hready; subst m prefix tok'.
  assert (Hlen_pre : length (firstn n input) = n).
  { rewrite length_firstn. apply Nat.min_l. exact Hns. }
  assert (Hfirst : firstn n (firstn n input ++ repeat 0 (N - n)) = firstn n input).
  { rewrite <- Hlen_pre at 1. apply firstn_app_exact. }
  assert (Hskip : skipn n (firstn n input ++ repeat 0 (N - n)) = repeat 0 (N - n)).
  { rewrite <- Hlen_pre at 1. apply skipn_app_exact. }
  rewrite inspect_prefix_from_spec; cbn.
  rewrite Hfirst, Hskip.
  rewrite finish_token_closed.
  repeat split; try reflexivity; assumption.
Qed.

Theorem trace_fill_precedes_copy :
  forall N ws0 input n controls keep_view secret frame tok,
    let res := run_prepare_and_inspect N ws0 input n controls keep_view secret frame tok in
    (exists tr_fill tr_copy,
      rr_trace res = tr_fill ++ tr_copy /\
      count_events is_copy_cb tr_fill = 0 /\
      count_events is_fill_cb tr_copy = 0) /\
    (n <= length input -> n <= N ->
      count_events is_copy_cb (rr_trace res) = n /\
      count_events is_fill_cb (rr_trace res) = N).
Proof.
  intros N ws0 input n controls keep_view secret frame tok.
  unfold run_prepare_and_inspect.
  destruct (fill_zero_from 0 N (ws_bytes ws0)) as [filled_bytes fill_trace] eqn:Hfill.
  pose proof (fill_zero_from_trace_counts N 0 (ws_bytes ws0)) as Hft.
  rewrite Hfill in Hft. cbn in Hft.
  destruct Hft as [_ [Hfill_no_copy Hfill_cnt]].
  destruct (n <=? length input) eqn:Hns; cbn [negb].
  - destruct (n <=? N) eqn:HnN; cbn [negb].
    + destruct (copy_prefix_from 0 n input filled_bytes) as [copied_bytes copy_trace] eqn:Hcopy.
      pose proof (copy_prefix_from_trace_counts n 0 input filled_bytes) as Hct.
      rewrite Hcopy in Hct. cbn in Hct.
      destruct Hct as [Hcopy_no_fill Hcopy_cnt].
      assert (Htr_eq :
        forall tr_out,
          tr_out = fill_trace ++ copy_trace ->
          (exists tr_fill tr_copy,
            tr_out = tr_fill ++ tr_copy /\
            count_events is_copy_cb tr_fill = 0 /\
            count_events is_fill_cb tr_copy = 0) /\
          (n <= length input -> n <= N ->
            count_events is_copy_cb tr_out = n /\
            count_events is_fill_cb tr_out = N)).
      { intros tr_out ->. split.
        - exists fill_trace, copy_trace. repeat split; assumption.
        - intros _ _. unfold count_events in *.
          rewrite !filter_app, !length_app, Hcopy_no_fill, Hfill_no_copy, Hcopy_cnt, Hfill_cnt, Nat.add_0_r.
          split; reflexivity. }
      destruct (descriptor_check (firstn n copied_bytes) n); cbn [negb].
      * destruct keep_view; cbn; apply Htr_eq; reflexivity.
      * cbn. apply Htr_eq. reflexivity.
    + split.
      * exists fill_trace, []. cbn. split; [rewrite app_nil_r; reflexivity | split; [exact Hfill_no_copy | reflexivity]].
      * intros _ HleN. apply Nat.leb_gt in HnN.
        exfalso. eapply Nat.lt_irrefl. eapply Nat.lt_le_trans; [exact HnN | exact HleN].
  - split.
    + exists fill_trace, []. cbn. split; [rewrite app_nil_r; reflexivity | split; [exact Hfill_no_copy | reflexivity]].
    + intros Hles _. apply Nat.leb_gt in Hns.
      exfalso. eapply Nat.lt_irrefl. eapply Nat.lt_le_trans; [exact Hns | exact Hles].
Qed.

Theorem public_observation_noninterference :
  forall N ws0 input n controls keep_view secret1 secret2 frame tok,
    let r1 := run_prepare_and_inspect N ws0 input n controls keep_view secret1 frame tok in
    let r2 := run_prepare_and_inspect N ws0 input n controls keep_view secret2 frame tok in
    rr_trace r1 = rr_trace r2 /\
    rr_outcome r1 = rr_outcome r2 /\
    rr_workspace r1 = rr_workspace r2 /\
    rr_frame r1 = rr_frame r2.
Proof.
  intros N ws0 input n controls keep_view secret1 secret2 frame tok.
  repeat split; reflexivity.
Qed.

Theorem secret_branch_probe_breaks_observation :
  exists N ws0 input n controls keep_view frame tok s1 s2,
    s1 <> s2 /\
    let r1 := run_secret_branch_probe N ws0 input n controls keep_view s1 frame tok in
    let r2 := run_secret_branch_probe N ws0 input n controls keep_view s2 frame tok in
    rr_outcome r1 <> rr_outcome r2.
Proof.
  exists 4, (mkWorkspace [9; 9; 9; 9] 1), [1; 2; 30; 40], 2,
    [VisitNext; VisitNext], true, [7; 8], PreparationOpen, 0, 1.
  split.
  - discriminate.
  - cbn. discriminate.
Qed.

End PrepareAndInspect.
