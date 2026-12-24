(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List NArith.NArith Lia.
Import ListNotations.

(* Loop-carried exclusive nested-field loans, shared input borrows,
   lending-filtering loops across all four exits (hit, break, exhaustion,
   empty range), `out`-parameter initialization soundness, conditional
   `continue` writeback and strict measure progress, refusal of invalid
   carried-loan transitions, and correspondence to a hand-written model
   of the lowered C11 operations for Q25fa.

   Contract owners:
   - [Lending filtering loops](../../docs/language/loan-analysis.md#lending-filtering-loops-with-borrowed-returns)
   - [Core loan rules](../../docs/language/core-design.md#loans-and-control-flow)
   - [Q25cf](../../PLAN.md#q25cf) *)
Module LendingLoopLowering.

Open Scope N_scope.

(* ================================================================= *)
(* Part 1: Machine Bytes, Nested Records, Spans, and Carried Loans   *)
(* ================================================================= *)

Definition wrap8 (x : N) : N := N.modulo x 256.

Record InnerBox : Type := mkInner {
  inner_leaf : N;
  inner_tag : N;
}.

Record OuterBox : Type := mkOuter {
  outer_inner : InnerBox;
  outer_flag : N;
}.

Record PairBox : Type := mkPair {
  pair_count : N;
  pair_frame : N;
}.

Record SpanState : Type := mkSpan {
  sp_bytes : nat -> N;
  sp_cursor : nat;
  sp_base : nat;
  sp_len : nat;
  sp_tag : bool;
  sp_read : bool;
  sp_write : bool;
}.

Definition span_descriptor (s : SpanState) : nat * nat * nat * bool * bool * bool :=
  (sp_cursor s, sp_base s, sp_len s, sp_tag s, sp_read s, sp_write s).

Definition span_read (s : SpanState) (i : nat) : N :=
  sp_bytes s (sp_cursor s + i)%nat.

Definition span_write (s : SpanState) (i : nat) (v : N) : SpanState :=
  mkSpan
    (fun k => if Nat.eqb k (sp_cursor s + i)%nat then wrap8 v else sp_bytes s k)
    (sp_cursor s)
    (sp_base s)
    (sp_len s)
    (sp_tag s)
    (sp_read s)
    (sp_write s).

Definition span_slice_ro (s : SpanState) (off len : nat) : SpanState :=
  mkSpan
    (sp_bytes s)
    (sp_cursor s + off)%nat
    (sp_base s + off)%nat
    len
    (sp_tag s)
    (sp_read s)
    false.

Lemma span_write_descriptor : forall s i v,
  span_descriptor (span_write s i v) = span_descriptor s.
Proof.
  intros s i v. reflexivity.
Qed.

Lemma span_read_write_same : forall s i v,
  span_read (span_write s i v) i = wrap8 v.
Proof.
  intros s i v.
  unfold span_read, span_write; simpl.
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma span_read_write_other : forall s i j v,
  i <> j ->
  span_read (span_write s i v) j = span_read s j.
Proof.
  intros s i j v Hneq.
  unfold span_read, span_write; simpl.
  assert (Habs : Nat.eqb (sp_cursor s + j)%nat (sp_cursor s + i)%nat = false).
  { apply Nat.eqb_neq. lia. }
  rewrite Habs. reflexivity.
Qed.

Lemma span_write_preserves_outside : forall s i abs_k v,
  abs_k <> (sp_cursor s + i)%nat ->
  sp_bytes (span_write s i v) abs_k = sp_bytes s abs_k.
Proof.
  intros s i abs_k v Hneq.
  unfold span_write; simpl.
  assert (Habs : Nat.eqb abs_k (sp_cursor s + i)%nat = false) by (apply Nat.eqb_neq; exact Hneq).
  rewrite Habs. reflexivity.
Qed.

(* Nested field places for carried-loan discipline *)
Inductive FieldPlace : Type :=
| FOuterWhole
| FOuterInner
| FInnerLeaf
| FInnerTag
| FOuterFlag.

Definition field_place_eq (p1 p2 : FieldPlace) : bool :=
  match p1, p2 with
  | FOuterWhole, FOuterWhole => true
  | FOuterInner, FOuterInner => true
  | FInnerLeaf, FInnerLeaf => true
  | FInnerTag, FInnerTag => true
  | FOuterFlag, FOuterFlag => true
  | _, _ => false
  end.

Definition field_place_overlap (p1 p2 : FieldPlace) : bool :=
  match p1, p2 with
  | FOuterWhole, _ => true
  | _, FOuterWhole => true
  | FOuterInner, FOuterInner => true
  | FOuterInner, FInnerLeaf => true
  | FOuterInner, FInnerTag => true
  | FInnerLeaf, FOuterInner => true
  | FInnerTag, FOuterInner => true
  | FInnerLeaf, FInnerLeaf => true
  | FInnerTag, FInnerTag => true
  | FOuterFlag, FOuterFlag => true
  | _, _ => false
  end.

Inductive CarriedLoanState : Type :=
| CLActive (owner : nat) (fp : FieldPlace)
| CLRestored.

Inductive OutInitState : Type :=
| OutUninit
| OutInit (v : nat).

Inductive LoopStepError : Type :=
| ErrRebindPlace
| ErrOverlappingBackEdge
| ErrMissingRestoration
| ErrMissingOutInit.

Definition check_carried_rebind
  (st : CarriedLoanState) (new_owner : nat) (new_fp : FieldPlace)
  : option LoopStepError :=
  match st with
  | CLRestored => None
  | CLActive ow fp =>
      if Nat.eqb ow new_owner && field_place_eq fp new_fp
      then None
      else Some ErrRebindPlace
  end.

Definition check_back_edge_access
  (st : CarriedLoanState) (acc_owner : nat) (acc_fp : FieldPlace)
  : option LoopStepError :=
  match st with
  | CLRestored => None
  | CLActive ow fp =>
      if Nat.eqb ow acc_owner && field_place_overlap fp acc_fp
      then Some ErrOverlappingBackEdge
      else None
  end.

Definition check_exit_restoration
  (st : CarriedLoanState) (restored_on_exit : bool)
  : option LoopStepError :=
  match st with
  | CLRestored => None
  | CLActive _ _ =>
      if restored_on_exit then None else Some ErrMissingRestoration
  end.

Definition check_all_exits_out_init
  (on_hit on_break on_exhaust on_empty : bool) : bool :=
  on_hit && on_break && on_exhaust && on_empty.

(* ================================================================= *)
(* Part 2: Lending-Filtering Range Loop (Source & Lowered C11)       *)
(* ================================================================= *)

Inductive FilterOutcome : Type :=
| FHit (view : SpanState)
| FErr.

Record FilterResult : Type := mkFilterResult {
  fr_outcome : FilterOutcome;
  fr_post : SpanState;
  fr_out_idx : OutInitState;
  fr_restored : bool;
}.

Fixpoint lending_filter_loop
  (fuel : nat) (i len : nat) (accept : bool) (s : SpanState) (exit_pos : nat)
  : FilterResult :=
  match fuel with
  | 0%nat =>
      mkFilterResult FErr s (OutInit exit_pos) true
  | S fuel' =>
      if Nat.ltb i len then
        if N.eqb (span_read s i) 0 then
          (* Conditional `continue`: write 9, skip following `break`, advance *)
          let s1 := span_write s i 9 in
          lending_filter_loop fuel' (S i) len accept s1 exit_pos
        else if negb accept then
          (* `break` exit: preserve prior writeback, set out = i, restore owner *)
          mkFilterResult FErr s (OutInit i) true
        else
          (* Hit exit: return read-only view [i, i + 1), set out = i, restore owner *)
          let view := span_slice_ro s i 1%nat in
          mkFilterResult (FHit view) s (OutInit i) true
      else
        (* Exhaustion / empty range fallthrough *)
        mkFilterResult FErr s (OutInit exit_pos) true
  end.

Definition src_lending_filter
  (s : SpanState) (start : nat) (accept : bool) : FilterResult :=
  let len := sp_len s in
  lending_filter_loop (len - start) start len accept s len.

Lemma lending_filter_loop_preserves_descriptor :
  forall fuel i len accept s exit_pos,
    span_descriptor (fr_post (lending_filter_loop fuel i len accept s exit_pos)) =
    span_descriptor s.
Proof.
  induction fuel as [| f IH]; intros i len accept s exit_pos; simpl.
  - reflexivity.
  - destruct (Nat.ltb i len); [| reflexivity].
    destruct (N.eqb (span_read s i) 0).
    + rewrite IH. apply span_write_descriptor.
    + destruct (negb accept); reflexivity.
Qed.

Lemma lending_filter_loop_preserves_outside_range :
  forall fuel i len accept s exit_pos abs_k,
    (abs_k < sp_cursor s + i \/ sp_cursor s + len <= abs_k)%nat ->
    sp_bytes (fr_post (lending_filter_loop fuel i len accept s exit_pos)) abs_k =
    sp_bytes s abs_k.
Proof.
  induction fuel as [| f IH]; intros i len accept s exit_pos abs_k Hout; simpl.
  - reflexivity.
  - destruct (Nat.ltb i len) eqn:Hlt; [| reflexivity].
    apply Nat.ltb_lt in Hlt.
    destruct (N.eqb (span_read s i) 0).
    + rewrite IH.
      * apply span_write_preserves_outside. lia.
      * simpl. lia.
    + destruct (negb accept); reflexivity.
Qed.

Lemma lending_filter_loop_step_zero_hit :
  forall fuel k i len accept s exit_pos,
    (i <= k)%nat ->
    (k < len)%nat ->
    (len - i <= fuel)%nat ->
    (forall j, (i <= j < k)%nat -> span_read s j = 0) ->
    span_read s k <> 0 ->
    let res := lending_filter_loop fuel i len accept s exit_pos in
    fr_restored res = true /\
    fr_out_idx res = OutInit k /\
    fr_outcome res =
      (if accept then FHit (span_slice_ro (fr_post res) k 1%nat) else FErr) /\
    span_descriptor (fr_post res) = span_descriptor s /\
    (forall j, (i <= j < k)%nat -> span_read (fr_post res) j = 9) /\
    (forall j, (j < i \/ k <= j)%nat -> span_read (fr_post res) j = span_read s j) /\
    (forall abs_k, (abs_k < sp_cursor s + i \/ sp_cursor s + k <= abs_k)%nat ->
       sp_bytes (fr_post res) abs_k = sp_bytes s abs_k).
Proof.
  induction fuel as [| f IH]; intros k i len accept s exit_pos Hik Hklen Hfuel Hz Hnz.
  - exfalso. lia.
  - simpl.
    assert (Hilt : Nat.ltb i len = true) by (apply Nat.ltb_lt; lia).
    rewrite Hilt.
    destruct (Nat.eq_dec i k) as [Heq | Hne].
    + subst i.
      assert (Hknz : N.eqb (span_read s k) 0 = false) by (apply N.eqb_neq; exact Hnz).
      rewrite Hknz.
      destruct accept; simpl; repeat split; try reflexivity;
        try (intros j Hj; exfalso; lia);
        try (intros abs_k _; reflexivity).
    + assert (Hik' : (S i <= k)%nat) by lia.
      assert (Hi0 : span_read s i = 0) by (apply Hz; lia).
      rewrite Hi0; simpl.
      set (s1 := span_write s i 9).
      assert (Hs1_desc : span_descriptor s1 = span_descriptor s) by apply span_write_descriptor.
      assert (Hs1_cursor : sp_cursor s1 = sp_cursor s) by reflexivity.
      assert (Hs1_zero : forall j, (S i <= j < k)%nat -> span_read s1 j = 0).
      { intros j Hj. unfold s1. rewrite span_read_write_other by lia. apply Hz. lia. }
      assert (Hs1_nz : span_read s1 k <> 0).
      { unfold s1. rewrite span_read_write_other by lia. exact Hnz. }
      destruct (IH k (S i) len accept s1 exit_pos Hik' Hklen ltac:(lia) Hs1_zero Hs1_nz)
        as (Hrest & Hout & Houtcome & Hdesc & Hmarked & Hframe_rel & Hframe_abs).
      repeat split.
      * exact Hrest.
      * exact Hout.
      * exact Houtcome.
      * rewrite Hdesc. exact Hs1_desc.
      * intros j Hj.
        destruct (Nat.eq_dec j i) as [Hji | Hjne].
        -- subst j.
           rewrite Hframe_rel by lia.
           unfold s1. apply span_read_write_same.
        -- apply Hmarked. lia.
      * intros j Hj.
        rewrite Hframe_rel by lia.
        unfold s1. apply span_read_write_other. lia.
      * intros abs_k Habs.
        rewrite Hframe_abs by (rewrite Hs1_cursor; lia).
        unfold s1. apply span_write_preserves_outside. lia.
Qed.

Lemma lending_filter_loop_all_zero :
  forall fuel i len accept s exit_pos,
    (i <= len)%nat ->
    (len - i <= fuel)%nat ->
    (forall j, (i <= j < len)%nat -> span_read s j = 0) ->
    let res := lending_filter_loop fuel i len accept s exit_pos in
    fr_outcome res = FErr /\
    fr_out_idx res = OutInit exit_pos /\
    fr_restored res = true /\
    span_descriptor (fr_post res) = span_descriptor s /\
    (forall j, (i <= j < len)%nat -> span_read (fr_post res) j = 9) /\
    (forall abs_k, (abs_k < sp_cursor s + i \/ sp_cursor s + len <= abs_k)%nat ->
       sp_bytes (fr_post res) abs_k = sp_bytes s abs_k).
Proof.
  induction fuel as [| f IH]; intros i len accept s exit_pos Hilen Hfuel Hz.
  - assert (Heq : i = len) by lia. subst i.
    simpl. repeat split; try reflexivity.
    intros j Hj. exfalso. lia.
  - simpl. destruct (Nat.ltb i len) eqn:Hlt.
    + apply Nat.ltb_lt in Hlt.
      assert (Hi0 : span_read s i = 0) by (apply Hz; lia).
      rewrite Hi0; simpl.
      set (s1 := span_write s i 9).
      assert (Hs1_zero : forall j, (S i <= j < len)%nat -> span_read s1 j = 0).
      { intros j Hj. unfold s1. rewrite span_read_write_other by lia. apply Hz. lia. }
      destruct (IH (S i) len accept s1 exit_pos ltac:(lia) ltac:(lia) Hs1_zero)
        as (Houtc & Houti & Hrest & Hdesc & Hmarked & Hframe_abs).
      repeat split.
      * exact Houtc.
      * exact Houti.
      * exact Hrest.
      * rewrite Hdesc. apply span_write_descriptor.
      * assert (Hcursor : sp_cursor (fr_post (lending_filter_loop f (S i) len accept s1 exit_pos)) = sp_cursor s).
        { pose proof Hdesc as Hd. unfold span_descriptor in Hd.
          assert (Hb1 : sp_cursor s1 = sp_cursor s) by reflexivity. congruence. }
        intros j Hj.
        destruct (Nat.eq_dec j i) as [Hji | Hjne].
        -- subst j.
           unfold span_read. rewrite Hcursor.
           rewrite Hframe_abs by (unfold s1; simpl; lia).
           unfold s1. apply span_read_write_same.
        -- apply Hmarked. lia.
      * intros abs_k Habs.
        rewrite Hframe_abs by (unfold s1; simpl; lia).
        unfold s1. apply span_write_preserves_outside. lia.
    + apply Nat.ltb_ge in Hlt.
      repeat split; try reflexivity.
      intros j Hj. exfalso. lia.
Qed.

(* ================================================================= *)
(* Part 3: Carried Nested-Field While Loop and Shared-View While Loop*)
(* ================================================================= *)

Fixpoint walk_cursor_steps
  (rem : nat) (stop : bool) (bx : OuterBox) : N * OuterBox * CarriedLoanState :=
  match rem with
  | 0%nat => (inner_leaf (outer_inner bx), bx, CLRestored)
  | S rem' =>
      let leaf' := wrap8 (inner_leaf (outer_inner bx) + 1) in
      let bx' := mkOuter (mkInner leaf' (inner_tag (outer_inner bx))) (outer_flag bx) in
      if stop then (leaf', bx', CLRestored)
      else walk_cursor_steps rem' false bx'
  end.

Definition src_walk_cursor
  (steps : nat) (stop : bool) (bx : OuterBox) : N * OuterBox * CarriedLoanState :=
  walk_cursor_steps steps stop bx.

Definition src_write_after_walk
  (steps : nat) (stop : bool) (bx : OuterBox) : N * OuterBox :=
  let '(observed, bx1, _) := src_walk_cursor steps stop bx in
  let bx2 := mkOuter (mkInner (inner_leaf (outer_inner bx1)) 72) (outer_flag bx1) in
  (observed, bx2).

Fixpoint shared_view_steps
  (rem : nat) (early : bool) (first : N) (st : PairBox) : N * PairBox :=
  match rem with
  | 0%nat => (first, st)
  | S rem' =>
      let st' := mkPair (wrap8 (pair_count st + 1)) (pair_frame st) in
      if early then (first, st')
      else shared_view_steps rem' false first st'
  end.

Definition src_shared_view_loop
  (first _second : N) (st : PairBox) (steps : nat) (early : bool) : N * PairBox :=
  shared_view_steps steps early first st.

Lemma walk_cursor_steps_invariants : forall steps stop bx,
  let '(obs, bx', cl) := walk_cursor_steps steps stop bx in
  cl = CLRestored /\
  inner_tag (outer_inner bx') = inner_tag (outer_inner bx) /\
  outer_flag bx' = outer_flag bx /\
  obs = inner_leaf (outer_inner bx') /\
  match steps with
  | 0%nat => bx' = bx
  | S n =>
      if stop
      then inner_leaf (outer_inner bx') = wrap8 (inner_leaf (outer_inner bx) + 1)
      else inner_leaf (outer_inner bx') =
             wrap8 (inner_leaf (outer_inner bx) + N.of_nat (S n))
  end.
Proof.
  induction steps as [| n IH]; intros stop bx; simpl.
  - repeat split; reflexivity.
  - destruct stop; simpl.
    + repeat split; reflexivity.
    + specialize (IH false (mkOuter (mkInner (wrap8 (inner_leaf (outer_inner bx) + 1))
                                             (inner_tag (outer_inner bx)))
                                    (outer_flag bx))).
      destruct (walk_cursor_steps n false _) as [[obs' bx'] cl'] eqn:Hrec.
      destruct IH as (Hcl & Htag & Hflag & Hobs & Hleaf).
      repeat split; try assumption.
      destruct n as [| n']; simpl in *.
      * inversion Hleaf; subst. reflexivity.
      * rewrite Hleaf.
        unfold wrap8.
        rewrite N.Div0.add_mod_idemp_l by lia.
        f_equal. lia.
Qed.

Lemma shared_view_steps_invariants : forall steps early first st,
  let '(ret, st') := shared_view_steps steps early first st in
  ret = first /\
  pair_frame st' = pair_frame st /\
  match steps with
  | 0%nat => st' = st
  | S n =>
      if early
      then pair_count st' = wrap8 (pair_count st + 1)
      else pair_count st' = wrap8 (pair_count st + N.of_nat (S n))
  end.
Proof.
  induction steps as [| n IH]; intros early first st; simpl.
  - repeat split; reflexivity.
  - destruct early; simpl.
    + repeat split; reflexivity.
    + specialize (IH false first (mkPair (wrap8 (pair_count st + 1)) (pair_frame st))).
      destruct (shared_view_steps n false _ _) as [ret' st'] eqn:Hrec.
      destruct IH as (Hret & Hframe & Hcnt).
      repeat split; try assumption.
      destruct n as [| n']; simpl in *.
      * inversion Hcnt; subst. reflexivity.
      * rewrite Hcnt.
        unfold wrap8.
        rewrite N.Div0.add_mod_idemp_l by lia.
        f_equal. lia.
Qed.

(* ================================================================= *)
(* Part 4: Thirteen Zero-Axiom Theorems for Q25fa                    *)
(* ================================================================= *)

(* 1. Hit exit: early borrowed-view return preserves writeback, frame,
      out initialization, and restores parent descriptor. *)
Theorem lending_filter_hit_exit_preserves_writeback_frame_and_restores :
  forall s start k,
    (start <= k)%nat ->
    (k < sp_len s)%nat ->
    (forall j, (start <= j < k)%nat -> span_read s j = 0) ->
    span_read s k <> 0 ->
    let res := src_lending_filter s start true in
    fr_restored res = true /\
    fr_out_idx res = OutInit k /\
    fr_outcome res =
      FHit (mkSpan (sp_bytes (fr_post res)) (sp_cursor s + k)%nat (sp_base s + k)%nat 1%nat
                   (sp_tag s) (sp_read s) false) /\
    span_descriptor (fr_post res) = span_descriptor s /\
    (forall j, (start <= j < k)%nat -> span_read (fr_post res) j = 9) /\
    (forall abs_k, (abs_k < sp_cursor s + start \/ sp_cursor s + k <= abs_k)%nat ->
       sp_bytes (fr_post res) abs_k = sp_bytes s abs_k).
Proof.
  intros s start k Hsk Hklen Hz Hnz.
  unfold src_lending_filter.
  destruct (lending_filter_loop_step_zero_hit
              (sp_len s - start) k start (sp_len s) true s (sp_len s)
              Hsk Hklen ltac:(lia) Hz Hnz)
    as (Hrest & Hout & Houtcome & Hdesc & Hmarked & _ & Hframe).
  repeat split; try assumption.
  rewrite Houtcome.
  unfold span_slice_ro.
  assert (Hcursor : sp_cursor (fr_post (lending_filter_loop (sp_len s - start) start (sp_len s) true s (sp_len s))) = sp_cursor s).
  { pose proof Hdesc as Hd. unfold span_descriptor in Hd. congruence. }
  assert (Hbase : sp_base (fr_post (lending_filter_loop (sp_len s - start) start (sp_len s) true s (sp_len s))) = sp_base s).
  { pose proof Hdesc as Hd. unfold span_descriptor in Hd. congruence. }
  assert (Htag : sp_tag (fr_post (lending_filter_loop (sp_len s - start) start (sp_len s) true s (sp_len s))) = sp_tag s).
  { pose proof Hdesc as Hd. unfold span_descriptor in Hd. congruence. }
  assert (Hread : sp_read (fr_post (lending_filter_loop (sp_len s - start) start (sp_len s) true s (sp_len s))) = sp_read s).
  { pose proof Hdesc as Hd. unfold span_descriptor in Hd. congruence. }
  rewrite Hcursor, Hbase, Htag, Hread. reflexivity.
Qed.

(* 2. Break exit: preserves prior writeback, initializes out to break index,
      preserves untouched bytes, and restores owner descriptor. *)
Theorem lending_filter_break_exit_preserves_writeback_and_restores :
  forall s start k,
    (start <= k)%nat ->
    (k < sp_len s)%nat ->
    (forall j, (start <= j < k)%nat -> span_read s j = 0) ->
    span_read s k <> 0 ->
    let res := src_lending_filter s start false in
    fr_outcome res = FErr /\
    fr_out_idx res = OutInit k /\
    fr_restored res = true /\
    span_descriptor (fr_post res) = span_descriptor s /\
    (forall j, (start <= j < k)%nat -> span_read (fr_post res) j = 9) /\
    (forall abs_k, (abs_k < sp_cursor s + start \/ sp_cursor s + k <= abs_k)%nat ->
       sp_bytes (fr_post res) abs_k = sp_bytes s abs_k).
Proof.
  intros s start k Hsk Hklen Hz Hnz.
  unfold src_lending_filter.
  destruct (lending_filter_loop_step_zero_hit
              (sp_len s - start) k start (sp_len s) false s (sp_len s)
              Hsk Hklen ltac:(lia) Hz Hnz)
    as (Hrest & Hout & Houtcome & Hdesc & Hmarked & _ & Hframe).
  repeat split; assumption.
Qed.

(* 3. Exhaustion exit: all elements in [start..len) marked 9, out initialized
      to len, outside frame preserved, owner descriptor restored. *)
Theorem lending_filter_exhaustion_exit_preserves_writeback_and_restores :
  forall s start accept,
    (start <= sp_len s)%nat ->
    (forall j, (start <= j < sp_len s)%nat -> span_read s j = 0) ->
    let res := src_lending_filter s start accept in
    fr_outcome res = FErr /\
    fr_out_idx res = OutInit (sp_len s) /\
    fr_restored res = true /\
    span_descriptor (fr_post res) = span_descriptor s /\
    (forall j, (start <= j < sp_len s)%nat -> span_read (fr_post res) j = 9) /\
    (forall abs_k, (abs_k < sp_cursor s + start \/ sp_cursor s + sp_len s <= abs_k)%nat ->
       sp_bytes (fr_post res) abs_k = sp_bytes s abs_k).
Proof.
  intros s start accept Hle Hz.
  unfold src_lending_filter.
  apply lending_filter_loop_all_zero; lia || exact Hz.
Qed.

(* 4. Empty-range exit: zero iterations run, bytes and descriptor unchanged,
      out initialized to len. *)
Theorem lending_filter_empty_range_exit_unchanged :
  forall s start accept,
    (sp_len s <= start)%nat ->
    let res := src_lending_filter s start accept in
    fr_outcome res = FErr /\
    fr_out_idx res = OutInit (sp_len s) /\
    fr_restored res = true /\
    fr_post res = s.
Proof.
  intros s start accept Hempty.
  unfold src_lending_filter.
  assert (Hzero : (sp_len s - start = 0)%nat) by lia.
  rewrite Hzero; simpl.
  repeat split; reflexivity.
Qed.

(* 5. Conditional `continue` carries byte writeback, skips following `break`,
      preserves sibling/outside bytes, and strictly decreases the ranking measure. *)
Theorem conditional_continue_carries_writeback_and_decreases_measure :
  forall fuel i len accept s exit_pos,
    (i < len)%nat ->
    span_read s i = 0 ->
    let measure (idx : nat) := (len - idx)%nat in
    lending_filter_loop (S fuel) i len accept s exit_pos =
      lending_filter_loop fuel (S i) len accept (span_write s i 9) exit_pos /\
    span_read (span_write s i 9) i = 9 /\
    (forall j, j <> i -> span_read (span_write s i 9) j = span_read s j) /\
    (measure (S i) < measure i)%nat.
Proof.
  intros fuel i len accept s exit_pos Hlt Hz.
  simpl.
  assert (Hilt : Nat.ltb i len = true) by (apply Nat.ltb_lt; exact Hlt).
  rewrite Hilt, Hz; simpl.
  repeat split.
  - apply span_read_write_same.
  - intros j Hne. apply span_read_write_other. auto.
  - lia.
Qed.

(* 6. `out`-parameter initialization soundness across all returning exits. *)
Theorem out_init_sound_on_all_returning_exits :
  forall s start accept,
    exists idx, fr_out_idx (src_lending_filter s start accept) = OutInit idx.
Proof.
  intros s start accept.
  unfold src_lending_filter.
  generalize (sp_len s - start)%nat as fuel.
  generalize start as i.
  generalize (sp_len s) as len.
  intros len i fuel.
  revert i s.
  induction fuel as [| f IH]; intros i s; simpl.
  - eexists; reflexivity.
  - destruct (Nat.ltb i len).
    + destruct (N.eqb (span_read s i) 0).
      * apply IH.
      * destruct (negb accept); eexists; reflexivity.
    + eexists; reflexivity.
Qed.

(* 7. Missing `out` initialization on any reachable exit is refused. *)
Theorem missing_out_init_refused_on_any_exit :
  forall on_hit on_break on_exhaust on_empty,
    (on_hit = false \/ on_break = false \/ on_exhaust = false \/ on_empty = false) ->
    check_all_exits_out_init on_hit on_break on_exhaust on_empty = false.
Proof.
  intros on_hit on_break on_exhaust on_empty Hmiss.
  unfold check_all_exits_out_init.
  destruct Hmiss as [H | [H | [H | H]]]; rewrite H;
    destruct on_hit, on_break, on_exhaust, on_empty; reflexivity.
Qed.

(* 8. Bounded `while` carrying an exclusive nested-field loan preserves
      writeback, untouched sibling/enclosing fields, exit restoration, and
      caller reuse across empty, early, and ordinary exits. *)
Theorem carried_nested_field_while_writeback_frame_and_reuse :
  forall steps stop bx,
    let '(obs, bx_mid, cl) := src_walk_cursor steps stop bx in
    let '(obs2, bx_after) := src_write_after_walk steps stop bx in
    cl = CLRestored /\
    obs = obs2 /\
    inner_tag (outer_inner bx_mid) = inner_tag (outer_inner bx) /\
    outer_flag bx_mid = outer_flag bx /\
    inner_leaf (outer_inner bx_after) = inner_leaf (outer_inner bx_mid) /\
    inner_tag (outer_inner bx_after) = 72 /\
    outer_flag bx_after = outer_flag bx /\
    match steps with
    | 0%nat => bx_mid = bx
    | S n =>
        if stop
        then inner_leaf (outer_inner bx_mid) = wrap8 (inner_leaf (outer_inner bx) + 1)
        else inner_leaf (outer_inner bx_mid) =
               wrap8 (inner_leaf (outer_inner bx) + N.of_nat (S n))
    end.
Proof.
  intros steps stop bx.
  unfold src_write_after_walk, src_walk_cursor.
  pose proof (walk_cursor_steps_invariants steps stop bx) as Hinv.
  destruct (walk_cursor_steps steps stop bx) as [[obs bx_mid] cl].
  destruct Hinv as (Hcl & Htag & Hflag & Hobs & Hleaf).
  simpl.
  repeat split; try assumption; reflexivity.
Qed.

(* 9. Shared input borrow carried through `while` retains its declared region
      (returns `first`) and frames untouched fields across all exits. *)
Theorem shared_input_borrow_while_preserves_region_and_frame :
  forall first second st steps early,
    let '(ret, st') := src_shared_view_loop first second st steps early in
    ret = first /\
    pair_frame st' = pair_frame st /\
    match steps with
    | 0%nat => st' = st
    | S n =>
        if early
        then pair_count st' = wrap8 (pair_count st + 1)
        else pair_count st' = wrap8 (pair_count st + N.of_nat (S n))
    end.
Proof.
  intros first second st steps early.
  unfold src_shared_view_loop.
  apply shared_view_steps_invariants.
Qed.

(* 10. Refusal theorem: rebinding a carried loan to a different owner or field
       is refused at the rebind step. *)
Theorem refuse_carried_place_rebinding :
  forall ow1 ow2 fp1 fp2,
    (ow1 <> ow2 \/ fp1 <> fp2) ->
    check_carried_rebind (CLActive ow1 fp1) ow2 fp2 = Some ErrRebindPlace.
Proof.
  intros ow1 ow2 fp1 fp2 Hdiff.
  unfold check_carried_rebind.
  destruct Hdiff as [How | Hfp].
  - assert (Hne : Nat.eqb ow1 ow2 = false) by (apply Nat.eqb_neq; exact How).
    rewrite Hne. reflexivity.
  - destruct (Nat.eqb ow1 ow2); [| reflexivity].
    destruct fp1, fp2; simpl; try reflexivity; contradiction.
Qed.

(* 11. Refusal theorem: an overlapping access/loan surviving across a loop
       back edge is refused. *)
Theorem refuse_overlapping_loan_surviving_back_edge :
  forall ow fp acc_fp,
    field_place_overlap fp acc_fp = true ->
    check_back_edge_access (CLActive ow fp) ow acc_fp = Some ErrOverlappingBackEdge.
Proof.
  intros ow fp acc_fp Hov.
  unfold check_back_edge_access.
  rewrite Nat.eqb_refl, Hov. reflexivity.
Qed.

(* 12. Refusal theorem: missing restoration on early or break exit is refused. *)
Theorem refuse_missing_restoration_on_early_exit :
  forall ow fp,
    check_exit_restoration (CLActive ow fp) false = Some ErrMissingRestoration.
Proof.
  intros ow fp. reflexivity.
Qed.

(* Independent models of the operations emitted for the
   [lending fixtures](../toolchain/lending_loop_lowering.py). These models
   project records to their declared bytes in field order. They assume
   represented bytes, valid spans and permissions, non-overflowing indices
   and disjoint storage for the backing, owner and outputs. The comparison
   covers those operations and their observable results. Ghost loan state
   is checked separately by the source theorems above.
   The [compiler boundary](../../docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
   still requires a link to the compiled functions. *)

Record CSpan := mkCSpan {
  c_cursor : nat;
  c_base : nat;
  c_length : nat;
  c_tag : bool;
  c_read : bool;
  c_write : bool
}.

Definition encode_span (s : SpanState) : CSpan :=
  mkCSpan (sp_cursor s) (sp_base s) (sp_len s) (sp_tag s) (sp_read s) (sp_write s).

Record CFilterResult := mkCFilterResult {
  c_backing : nat -> N;
  c_owner : CSpan;
  c_selected_index : OutInitState;
  c_is_ok : bool;
  c_err : bool;
  c_ok_bytes : CSpan
}.

Definition encode_filter_result (res : FilterResult) : CFilterResult :=
  let post := fr_post res in
  let '(ok, view) :=
    match fr_outcome res with
    | FHit v => (true, encode_span v)
    | FErr => (false, mkCSpan 0 0 0 false false false)
    end in
  mkCFilterResult (sp_bytes post) (encode_span post) (fr_out_idx res) ok false view.

Definition c_filter_error (backing : nat -> N) (buf : CSpan) (exit_pos : nat) :=
  mkCFilterResult backing buf (OutInit exit_pos) false false (mkCSpan 0 0 0 false false false).

(* The C loop tests the guard once more after the final continue. Running
   out of fuel is distinct from publishing an error result. *)
Fixpoint c_filter_for (fuel i : nat) (accept : bool) (buf : CSpan)
    (backing : nat -> N) : option CFilterResult :=
  match fuel with
  | 0%nat => None
  | S remaining =>
      if Nat.ltb i (c_length buf) then
        let slot := (c_cursor buf + i)%nat in
        if N.eqb (backing slot) 0 then
          let updated := fun k => if Nat.eqb k slot then 9 else backing k in
          c_filter_for remaining (S i) accept buf updated
        else if accept then
          let selected := mkCSpan slot (c_base buf + i)%nat 1 (c_tag buf) (c_read buf) false in
          Some (mkCFilterResult backing buf (OutInit i) true false selected)
        else Some (c_filter_error backing buf i)
      else Some (c_filter_error backing buf (c_length buf))
  end.

Definition c_lending_filter (s : SpanState) (start : nat) (accept : bool) :=
  c_filter_for (S (sp_len s - start)) start accept (encode_span s) (sp_bytes s).

Lemma c_filter_for_correct : forall n i accept s,
  (sp_len s - i <= n)%nat ->
  c_filter_for (S n) i accept (encode_span s) (sp_bytes s) =
  Some (encode_filter_result (lending_filter_loop n i (sp_len s) accept s (sp_len s))).
Proof.
  induction n as [|n IH]; intros i accept s Hfuel.
  - assert (Hdone : Nat.ltb i (sp_len s) = false) by (apply Nat.ltb_ge; lia).
    cbn [c_filter_for encode_span c_length]. rewrite Hdone. reflexivity.
  - cbn [c_filter_for encode_span c_length c_cursor lending_filter_loop].
    destruct (Nat.ltb i (sp_len s)) eqn:Hmore; [|reflexivity].
    unfold span_read. destruct (N.eqb (sp_bytes s (sp_cursor s + i)%nat) 0).
    + apply Nat.ltb_lt in Hmore.
      apply (IH (S i) accept (span_write s i 9)). cbn [span_write sp_len]. lia.
    + destruct accept; reflexivity.
Qed.

(* Both C while loops update the first unsigned char of a record. The
   remaining bytes hold the sibling fields. A cursor return reads the
   updated byte, while a shared-view return reads an input parameter. *)
Definition c_increment (byte : N) := N.land (byte + 1) 255.

Lemma c_increment_wraps : forall byte, c_increment byte = wrap8 (byte + 1).
Proof.
  intro byte. unfold c_increment. change 255 with (N.ones 8).
  rewrite N.land_ones. reflexivity.
Qed.

Fixpoint c_byte_while (fuel i bound : nat) (early : bool) (observe : N -> N)
    (record_bytes : list N) : option (N * list N) :=
  match fuel, record_bytes with
  | S remaining, byte :: frame =>
      if Nat.ltb i bound then
        let next := c_increment byte in
        let updated := next :: frame in
        if early then Some (observe next, updated)
        else c_byte_while remaining (S i) bound early observe updated
      else Some (observe byte, record_bytes)
  | _, _ => None
  end.

Definition outer_bytes (bx : OuterBox) :=
  [inner_leaf (outer_inner bx); inner_tag (outer_inner bx); outer_flag bx].

Definition c_walk_cursor (steps : nat) (stop : bool) (bx : OuterBox) :=
  c_byte_while (S steps) 0 steps stop (fun leaf => leaf) (outer_bytes bx).

Definition c_write_after_walk (steps : nat) (stop : bool) (bx : OuterBox) :=
  match c_walk_cursor steps stop bx with
  | Some (observed, leaf :: _ :: frame) => Some (observed, leaf :: 72 :: frame)
  | _ => None
  end.

Definition c_shared_view_loop (first _second : N) (st : PairBox) (steps : nat) (early : bool) :=
  c_byte_while (S steps) 0 steps early (fun _ => first) [pair_count st; pair_frame st].

Definition encode_walk (result : N * OuterBox * CarriedLoanState) :=
  let '(observed, bx, _) := result in (observed, outer_bytes bx).

Definition encode_shared (result : N * PairBox) :=
  let '(observed, st) := result in (observed, [pair_count st; pair_frame st]).

Lemma c_walk_correct : forall n i bound stop bx,
  (i + n = bound)%nat ->
  c_byte_while (S n) i bound stop (fun leaf => leaf) (outer_bytes bx) =
  Some (encode_walk (walk_cursor_steps n stop bx)).
Proof.
  induction n as [|n IH]; intros i bound stop bx Hbound.
  - assert (Hdone : Nat.ltb i bound = false) by (apply Nat.ltb_ge; lia).
    cbn [outer_bytes c_byte_while]. rewrite Hdone. reflexivity.
  - assert (Hmore : Nat.ltb i bound = true) by (apply Nat.ltb_lt; lia).
    cbn [outer_bytes c_byte_while walk_cursor_steps].
    rewrite Hmore, c_increment_wraps. destruct stop; [reflexivity|].
    apply (IH (S i) bound false (mkOuter
      (mkInner (wrap8 (inner_leaf (outer_inner bx) + 1)) (inner_tag (outer_inner bx)))
      (outer_flag bx))). lia.
Qed.

Lemma c_shared_correct : forall n i bound early first st,
  (i + n = bound)%nat ->
  c_byte_while (S n) i bound early (fun _ => first) [pair_count st; pair_frame st] =
  Some (encode_shared (shared_view_steps n early first st)).
Proof.
  induction n as [|n IH]; intros i bound early first st Hbound.
  - assert (Hdone : Nat.ltb i bound = false) by (apply Nat.ltb_ge; lia).
    cbn [c_byte_while]. rewrite Hdone. reflexivity.
  - assert (Hmore : Nat.ltb i bound = true) by (apply Nat.ltb_lt; lia).
    cbn [c_byte_while shared_view_steps].
    rewrite Hmore, c_increment_wraps. destruct early; [reflexivity|].
    apply (IH (S i) bound false first (mkPair (wrap8 (pair_count st + 1)) (pair_frame st))).
    lia.
Qed.

(* 13. The C operations terminate with the represented source outputs. *)
Theorem lowered_c_lending_loops_agree_with_source :
  forall s start accept steps stop bx first second st early,
    c_lending_filter s start accept = Some (encode_filter_result (src_lending_filter s start accept)) /\
    c_walk_cursor steps stop bx = Some (encode_walk (src_walk_cursor steps stop bx)) /\
    c_write_after_walk steps stop bx =
      Some (let '(observed, after) := src_write_after_walk steps stop bx in (observed, outer_bytes after)) /\
    c_shared_view_loop first second st steps early =
      Some (encode_shared (src_shared_view_loop first second st steps early)).
Proof.
  intros s start accept steps stop bx first second st early.
  assert (Hwalk : c_walk_cursor steps stop bx = Some (encode_walk (src_walk_cursor steps stop bx))).
  { apply c_walk_correct. reflexivity. }
  split; [apply c_filter_for_correct; lia|].
  split; [exact Hwalk|]. split.
  - unfold c_write_after_walk, src_write_after_walk. rewrite Hwalk.
    destruct (src_walk_cursor steps stop bx) as [[obs mid] restored]. reflexivity.
  - apply c_shared_correct. reflexivity.
Qed.

Example c_filter_checks_cursor_and_base :
  let input := mkSpan (fun k => if Nat.eqb k 5 then 7 else 0) 2 100 4 true true true in
  match c_lending_filter input 1 true with
  | Some out =>
      c_selected_index out = OutInit 3 /\
      c_ok_bytes out = mkCSpan 5 103 1 true true false /\
      c_backing out 2%nat = 0 /\ c_backing out 3%nat = 9 /\
      c_backing out 4%nat = 9 /\ c_backing out 5%nat = 7
  | None => False
  end.
Proof. repeat split; reflexivity. Qed.

Example c_while_wraps_and_reuses_fields :
  let bx := mkOuter (mkInner 254 61) 42 in
  c_write_after_walk 3 false bx = Some (1, [1; 72; 42]) /\
  c_write_after_walk 3 true bx = Some (255, [255; 72; 42]) /\
  c_shared_view_loop 5 9 (mkPair 254 61) 3 false = Some (5, [1; 61]).
Proof. repeat split; reflexivity. Qed.

End LendingLoopLowering.
