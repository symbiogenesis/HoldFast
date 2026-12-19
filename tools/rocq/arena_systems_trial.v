(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.NArith Lia.
Import ListNotations.

(* Fixed-capacity aligned bump arena and asynchronous device grant lifecycle
   mechanization for Q25bs. *)
Module ArenaSystemsTrial.

(* ================================================================= *)
(* Part 1: Arena State, Views, Alignment, and Well-Formedness        *)
(* ================================================================= *)

Record AllocView : Type := mkAllocView {
  av_offset : nat;
  av_size : nat;
  av_align : nat;
}.

Record ArenaState : Type := mkArenaState {
  base : nat;
  capacity : nat;
  cursor : nat;
  live_bytes : nat;
  peak_live_bytes : nat;
  peak_backing_bytes : nat;
  active_allocs : list AllocView;
  generation : nat;
  device_grant : option AllocView;
  cancelled : bool;
  release_gate_passed : bool;
}.

Definition device_grant_live (st : ArenaState) : bool :=
  match device_grant st with Some _ => true | None => false end.

Definition init_arena (b cap : nat) : ArenaState :=
  mkArenaState b cap 0 0 0 0 [] 0 None false false.

Definition admitted_memory_budget (st : ArenaState) : nat :=
  capacity st.

Definition align_up (addr align : nat) : nat :=
  match align with
  | 0 => addr
  | S _ =>
      let rem := addr mod align in
      if Nat.eqb rem 0 then addr else addr + (align - rem)
  end.

Lemma align_up_ge : forall addr align,
  addr <= align_up addr align.
Proof.
  intros addr [| k]; unfold align_up; [lia |].
  destruct (Nat.eqb (addr mod S k) 0); lia.
Qed.

Lemma align_up_mod : forall addr align,
  align > 0 ->
  (align_up addr align) mod align = 0.
Proof.
  intros addr align Halign.
  destruct align as [| k]; [lia |].
  unfold align_up.
  destruct (Nat.eqb (addr mod S k) 0) eqn:Hrem.
  - apply Nat.eqb_eq in Hrem. exact Hrem.
  - assert (Hlt : addr mod S k < S k) by (apply Nat.mod_upper_bound; lia).
    assert (Hdiv : addr = S k * (addr / S k) + addr mod S k) by (apply Nat.div_mod; lia).
    replace (addr + (S k - addr mod S k)) with (S (addr / S k) * S k) by lia.
    apply Nat.Div0.mod_mul.
Qed.

Definition ranges_disjoint (off1 sz1 off2 sz2 : nat) : Prop :=
  off1 + sz1 <= off2 \/ off2 + sz2 <= off1.

Definition views_disjoint (v1 v2 : AllocView) : Prop :=
  ranges_disjoint (av_offset v1) (av_size v1) (av_offset v2) (av_size v2).

Fixpoint sum_view_sizes (vs : list AllocView) : nat :=
  match vs with
  | [] => 0
  | v :: rest => av_size v + sum_view_sizes rest
  end.

Lemma sum_view_sizes_app : forall xs ys,
  sum_view_sizes (xs ++ ys) = sum_view_sizes xs + sum_view_sizes ys.
Proof.
  intros xs ys.
  induction xs as [| x rest IH]; cbn; lia.
Qed.

Fixpoint remove_nth {A : Type} (idx : nat) (xs : list A) : list A :=
  match xs, idx with
  | [], _ => []
  | _ :: rest, 0 => rest
  | x :: rest, S k => x :: remove_nth k rest
  end.

Lemma sum_view_sizes_remove_nth : forall idx vs v,
  nth_error vs idx = Some v ->
  sum_view_sizes vs = av_size v + sum_view_sizes (remove_nth idx vs).
Proof.
  intros idx vs.
  revert idx.
  induction vs as [| x rest IH]; intros [| k] v Hnth; cbn in *.
  - discriminate.
  - discriminate.
  - inversion Hnth; subst. reflexivity.
  - specialize (IH k v Hnth). lia.
Qed.

Lemma Forall_remove_nth : forall (A : Type) (P : A -> Prop) idx (xs : list A),
  Forall P xs ->
  Forall P (remove_nth idx xs).
Proof.
  intros A P idx xs HF.
  revert idx.
  induction HF as [| x rest Hx Hrest IH]; intros [| k]; cbn.
  - constructor.
  - constructor.
  - exact Hrest.
  - constructor; [exact Hx | apply IH].
Qed.

Definition arena_wf (st : ArenaState) : Prop :=
  cursor st <= capacity st /\
  live_bytes st = sum_view_sizes (active_allocs st) /\
  live_bytes st <= cursor st /\
  live_bytes st <= peak_live_bytes st /\
  cursor st <= peak_backing_bytes st /\
  peak_live_bytes st <= peak_backing_bytes st /\
  peak_backing_bytes st <= capacity st /\
  Forall (fun v =>
    av_align v > 0 /\
    (base st + av_offset v) mod (av_align v) = 0 /\
    av_offset v + av_size v <= cursor st) (active_allocs st).

Lemma init_arena_wf : forall b cap,
  arena_wf (init_arena b cap).
Proof.
  intros b cap.
  unfold arena_wf, init_arena; cbn.
  repeat split; try lia; constructor.
Qed.

(* ================================================================= *)
(* Part 2: Arena Allocation, Deallocation, and Device Lifecycle Ops  *)
(* ================================================================= *)

Inductive AllocOutcome : Type :=
| AllocOk (view : AllocView) (state' : ArenaState)
| AllocExhausted (state' : ArenaState)
| AllocInvalid (state' : ArenaState).

Definition arena_alloc (st : ArenaState) (size align : nat) : AllocOutcome :=
  match align with
  | 0 => AllocInvalid st
  | S _ =>
      if device_grant_live st then AllocInvalid st
      else
        let aligned_addr := align_up (base st + cursor st) align in
        let offset := aligned_addr - base st in
        let new_cursor := offset + size in
        if new_cursor <=? capacity st then
          let view := mkAllocView offset size align in
          let new_live := live_bytes st + size in
          let new_peak_live := Nat.max (peak_live_bytes st) new_live in
          let new_peak_backing := Nat.max (peak_backing_bytes st) new_cursor in
          let st' := mkArenaState
            (base st) (capacity st) new_cursor new_live new_peak_live new_peak_backing
            (active_allocs st ++ [view])
            (generation st) (device_grant st) (cancelled st) (release_gate_passed st) in
          AllocOk view st'
        else
          AllocExhausted st
  end.

Definition arena_end_alloc (st : ArenaState) (idx : nat) : option ArenaState :=
  match nth_error (active_allocs st) idx with
  | None => None
  | Some v =>
      Some (mkArenaState
        (base st)
        (capacity st)
        (cursor st)
        (live_bytes st - av_size v)
        (peak_live_bytes st)
        (peak_backing_bytes st)
        (remove_nth idx (active_allocs st))
        (generation st)
        (device_grant st)
        (cancelled st)
        (release_gate_passed st))
  end.

Inductive SubmitOutcome : Type :=
| SubmitOk (grant_gen : nat) (state' : ArenaState)
| SubmitFailed (state' : ArenaState).

Definition grant_disjointb (offset size : nat) (view : AllocView) : bool :=
  Nat.eqb (av_size view) 0 ||
  ((av_offset view + av_size view <=? offset) ||
   (offset + size <=? av_offset view)).

Lemma grant_disjointb_forall : forall offset size views,
  forallb (grant_disjointb offset size) views = true <->
  Forall (fun view =>
    av_size view = 0 \/ ranges_disjoint (av_offset view) (av_size view) offset size) views.
Proof.
  intros offset size views.
  rewrite forallb_forall, Forall_forall.
  unfold grant_disjointb, ranges_disjoint.
  repeat setoid_rewrite Bool.orb_true_iff.
  setoid_rewrite Nat.eqb_eq.
  setoid_rewrite Nat.leb_le.
  reflexivity.
Qed.

Definition arena_submit_device
  (st : ArenaState) (req_offset req_size req_align : nat) (driver_ready : bool) : SubmitOutcome :=
  if device_grant_live st then SubmitFailed st
  else if negb driver_ready then SubmitFailed st
  else if Nat.eqb req_size 0 || Nat.eqb req_align 0 then SubmitFailed st
  else if negb (Nat.eqb ((base st + req_offset) mod req_align) 0) then SubmitFailed st
  else if negb (req_offset + req_size <=? capacity st) then SubmitFailed st
  else if negb (forallb (grant_disjointb req_offset req_size) (active_allocs st))
       then SubmitFailed st
  else
    let new_gen := S (generation st) in
    let st' := mkArenaState
      (base st) (capacity st) (cursor st) (live_bytes st)
      (peak_live_bytes st) (peak_backing_bytes st) (active_allocs st)
      new_gen (Some (mkAllocView req_offset req_size req_align)) false false in
    SubmitOk new_gen st'.

Definition device_generation_max : N := 4294967295.

Definition arena_submit_device_u32
  (st : ArenaState) (req_offset req_size req_align : nat) (driver_ready : bool) : SubmitOutcome :=
  if (N.of_nat (generation st) <? device_generation_max)%N then
    arena_submit_device st req_offset req_size req_align driver_ready
  else SubmitFailed st.

Definition arena_cancel_device (st : ArenaState) : ArenaState :=
  if device_grant_live st then
    mkArenaState
      (base st) (capacity st) (cursor st) (live_bytes st)
      (peak_live_bytes st) (peak_backing_bytes st) (active_allocs st)
      (generation st) (device_grant st) true (release_gate_passed st)
  else st.

Definition arena_complete_device (st : ArenaState) (comp_gen : nat) : ArenaState :=
  if device_grant_live st && Nat.eqb comp_gen (generation st) then
    mkArenaState
      (base st) (capacity st) (cursor st) (live_bytes st)
      (peak_live_bytes st) (peak_backing_bytes st) (active_allocs st)
      (generation st) None (cancelled st) (release_gate_passed st)
  else st.

Definition arena_late_completion (st : ArenaState) (stale_gen : nat) : ArenaState :=
  arena_complete_device st stale_gen.

Definition arena_pass_release_gate (st : ArenaState) : ArenaState :=
  if negb (device_grant_live st) &&
     match active_allocs st with [] => true | _ => false end
  then
    mkArenaState
      (base st) (capacity st) (cursor st) (live_bytes st)
      (peak_live_bytes st) (peak_backing_bytes st) (active_allocs st)
      (generation st) None (cancelled st) true
  else st.

Definition arena_try_reset (st : ArenaState) : option ArenaState :=
  if negb (device_grant_live st) &&
     match active_allocs st with [] => true | _ => false end &&
     release_gate_passed st
  then
    Some (mkArenaState
      (base st) (capacity st) 0 0
      (peak_live_bytes st) (peak_backing_bytes st) []
      (generation st) None false false)
  else None.

Definition arena_unchecked_reset (st : ArenaState) : ArenaState :=
  mkArenaState
    (base st) (capacity st) 0 0
    (peak_live_bytes st) (peak_backing_bytes st) []
    (generation st) None false false.

(* ================================================================= *)
(* Part 3: Core Safety, Peak Accounting, and Lifecycle Theorems      *)
(* ================================================================= *)

Theorem alloc_aligned_disjoint_and_bounded :
  forall st size align view st',
    arena_wf st ->
    arena_alloc st size align = AllocOk view st' ->
    av_align view = align /\
    align > 0 /\
    (base st + av_offset view) mod align = 0 /\
    cursor st <= av_offset view /\
    av_offset view + av_size view <= capacity st /\
    av_size view = size /\
    cursor st' = av_offset view + size /\
    Forall (fun prev => views_disjoint prev view) (active_allocs st) /\
    arena_wf st'.
Proof.
  intros st size align view st' Hwf Halloc.
  destruct Hwf as [Hcur_cap [Hlive_sum [Hlive_cur [Hlive_peak [Hcur_peak [Hpeak_ord [Hpeak_cap Hfor]]]]]]].
  unfold arena_alloc in Halloc.
  destruct align as [| k]; [discriminate |].
  destruct (device_grant_live st); [discriminate |].
  cbv zeta in Halloc.
  set (aligned_addr := align_up (base st + cursor st) (S k)) in *.
  set (offset := aligned_addr - base st) in *.
  set (new_cursor := offset + size) in *.
  destruct (Nat.leb new_cursor (capacity st)) eqn:Hle; [| discriminate].
  apply Nat.leb_le in Hle.
  inversion Halloc; subst.
  assert (Hge_addr : base st + cursor st <= aligned_addr).
  { unfold aligned_addr. apply align_up_ge. }
  assert (Hoff_ge : cursor st <= offset) by (unfold offset; lia).
  assert (Haddr_eq : base st + offset = aligned_addr) by (unfold offset; lia).
  assert (Hmod : (base st + offset) mod S k = 0).
  { rewrite Haddr_eq. unfold aligned_addr. apply align_up_mod. lia. }
  unfold arena_wf.
  cbn [av_align av_offset av_size base capacity cursor live_bytes
       peak_live_bytes peak_backing_bytes active_allocs
       generation device_grant_live cancelled release_gate_passed].
  unfold new_cursor in *.
  repeat split; try lia; try exact Hmod.
  - eapply Forall_impl; [| exact Hfor].
    intros prev [_ [_ Hbound]].
    unfold views_disjoint, ranges_disjoint; cbn [av_offset av_size].
    left. lia.
  - rewrite sum_view_sizes_app; cbn [sum_view_sizes av_size]. lia.
  - apply Forall_app; split.
    + eapply Forall_impl; [| exact Hfor].
      intros prev [Ha [Hm Hbound]].
      repeat split; [exact Ha | exact Hm | lia].
    + constructor; [| constructor].
      cbn [av_align av_offset av_size]. repeat split; [lia | exact Hmod | lia].
Qed.

Theorem exhaustion_preserves_state :
  forall st size align st',
    arena_alloc st size align = AllocExhausted st' ->
    st' = st /\
    cursor st' = cursor st /\
    live_bytes st' = live_bytes st /\
    active_allocs st' = active_allocs st /\
    peak_live_bytes st' = peak_live_bytes st /\
    peak_backing_bytes st' = peak_backing_bytes st.
Proof.
  intros st size align st' Halloc.
  unfold arena_alloc in Halloc.
  destruct align as [| k]; [discriminate |].
  destruct (device_grant_live st); [discriminate |].
  destruct (Nat.leb (align_up (base st + cursor st) (S k) - base st + size) (capacity st));
    [discriminate |].
  inversion Halloc; subst.
  repeat split; reflexivity.
Qed.

Theorem end_alloc_retains_backing :
  forall st idx v st',
    arena_wf st ->
    nth_error (active_allocs st) idx = Some v ->
    arena_end_alloc st idx = Some st' ->
    cursor st' = cursor st /\
    peak_backing_bytes st' = peak_backing_bytes st /\
    peak_live_bytes st' = peak_live_bytes st /\
    live_bytes st' = live_bytes st - av_size v /\
    capacity st' = capacity st /\
    arena_wf st'.
Proof.
  intros st idx v st' Hwf Hnth Hend.
  destruct Hwf as [Hcur_cap [Hlive_sum [Hlive_cur [Hlive_peak [Hcur_peak [Hpeak_ord [Hpeak_cap Hfor]]]]]]].
  unfold arena_end_alloc in Hend.
  rewrite Hnth in Hend.
  inversion Hend; subst.
  unfold arena_wf.
  cbn [base capacity cursor live_bytes peak_live_bytes peak_backing_bytes
       active_allocs generation device_grant_live cancelled release_gate_passed].
  pose proof (sum_view_sizes_remove_nth idx (active_allocs st) v Hnth) as Hrem_sum.
  repeat split; try lia.
  - apply Forall_remove_nth. exact Hfor.
Qed.

Theorem unavailable_device_refuses_submission :
  forall st offset size align,
    arena_submit_device st offset size align false = SubmitFailed st.
Proof.
  intros st offset size align.
  unfold arena_submit_device.
  destruct (device_grant_live st); reflexivity.
Qed.

Theorem refused_submission_preserves_state :
  forall st offset size align ready st',
    arena_submit_device st offset size align ready = SubmitFailed st' -> st' = st.
Proof.
  intros st offset size align ready st' Hsubmit.
  unfold arena_submit_device in Hsubmit.
  destruct (device_grant_live st), ready,
    (Nat.eqb size 0 || Nat.eqb align 0),
    (Nat.eqb ((base st + offset) mod align) 0),
    (offset + size <=? capacity st),
    (forallb (grant_disjointb offset size) (active_allocs st)); cbn in Hsubmit; congruence.
Qed.

Theorem overlapping_device_submission_preserves_state :
  forall st offset size align ready,
    ~ Forall (fun view =>
      av_size view = 0 \/ ranges_disjoint (av_offset view) (av_size view) offset size)
      (active_allocs st) ->
    arena_submit_device st offset size align ready = SubmitFailed st.
Proof.
  intros st offset size align ready Hoverlap.
  unfold arena_submit_device.
  assert (Hdisjoint : forallb (grant_disjointb offset size) (active_allocs st) = false).
  { destruct (forallb (grant_disjointb offset size) (active_allocs st)) eqn:Hviews;
      [exfalso; apply Hoverlap; now apply grant_disjointb_forall | reflexivity]. }
  rewrite Hdisjoint.
  destruct (device_grant_live st), ready,
    (Nat.eqb size 0 || Nat.eqb align 0),
    (Nat.eqb ((base st + offset) mod align) 0),
    (offset + size <=? capacity st); reflexivity.
Qed.

Theorem successful_device_submission_records_disjoint_extent :
  forall st offset size align ready gen st',
    arena_submit_device st offset size align ready = SubmitOk gen st' ->
    gen = S (generation st) /\
    device_grant st' = Some (mkAllocView offset size align) /\
    size > 0 /\ align > 0 /\
    (base st + offset) mod align = 0 /\
    offset + size <= capacity st /\
    Forall (fun view =>
      av_size view = 0 \/ ranges_disjoint (av_offset view) (av_size view) offset size)
      (active_allocs st).
Proof.
  intros st offset size align ready gen st' Hsubmit.
  unfold arena_submit_device in Hsubmit.
  destruct (device_grant_live st), ready; try discriminate.
  destruct (Nat.eqb size 0 || Nat.eqb align 0) eqn:Hpositive; [discriminate |].
  destruct (Nat.eqb ((base st + offset) mod align) 0) eqn:Haligned; [| discriminate].
  destruct (offset + size <=? capacity st) eqn:Hbounded; [| discriminate].
  destruct (forallb (grant_disjointb offset size) (active_allocs st)) eqn:Hdisjoint;
    [| discriminate].
  inversion Hsubmit; subst; clear Hsubmit.
  apply Bool.orb_false_iff in Hpositive as [Hsize Halign].
  apply Nat.eqb_neq in Hsize, Halign.
  apply Nat.eqb_eq in Haligned.
  apply Nat.leb_le in Hbounded.
  apply grant_disjointb_forall in Hdisjoint.
  repeat split; try lia; assumption.
Qed.

Theorem u32_device_submission_generation_increases_without_wrap :
  forall st offset size align ready gen st',
    arena_submit_device_u32 st offset size align ready = SubmitOk gen st' ->
    gen = S (generation st) /\
    (N.of_nat (generation st) < N.of_nat gen <= device_generation_max)%N.
Proof.
  intros st offset size align ready gen st' Hsubmit.
  unfold arena_submit_device_u32 in Hsubmit.
  destruct (N.of_nat (generation st) <? device_generation_max)%N eqn:Hroom;
    [| discriminate].
  apply N.ltb_lt in Hroom.
  pose proof (successful_device_submission_records_disjoint_extent
    st offset size align ready gen st' Hsubmit) as [Hgen _].
  subst gen.
  rewrite Nat2N.inj_succ.
  split; [reflexivity | lia].
Qed.

Theorem u32_device_submission_exhaustion_preserves_state :
  forall st offset size align ready,
    (device_generation_max <= N.of_nat (generation st))%N ->
    arena_submit_device_u32 st offset size align ready = SubmitFailed st.
Proof.
  intros st offset size align ready Hfull.
  unfold arena_submit_device_u32.
  apply N.ltb_ge in Hfull.
  now rewrite Hfull.
Qed.

Theorem device_grant_lifetime_is_generation_scoped :
  forall st view gen,
    device_grant st = Some view ->
    device_grant (arena_cancel_device st) = Some view /\
    (gen <> generation st -> arena_complete_device st gen = st) /\
    device_grant (arena_complete_device st (generation st)) = None.
Proof.
  intros st view gen Hgrant.
  unfold arena_cancel_device, arena_complete_device, device_grant_live.
  rewrite Hgrant, Nat.eqb_refl.
  cbn.
  repeat split; try reflexivity.
  intros Hneq.
  now rewrite (proj2 (Nat.eqb_neq _ _) Hneq).
Qed.

Theorem reset_refused_while_grant_live :
  forall st,
    device_grant_live st = true ->
    arena_try_reset st = None.
Proof.
  intros st Hlive.
  unfold arena_try_reset.
  rewrite Hlive.
  reflexivity.
Qed.

Theorem reset_requires_quiescence_and_release_gate :
  forall st st',
    arena_try_reset st = Some st' ->
    device_grant_live st = false /\
    active_allocs st = [] /\
    release_gate_passed st = true /\
    cursor st' = 0 /\
    live_bytes st' = 0 /\
    active_allocs st' = [] /\
    peak_live_bytes st' = peak_live_bytes st /\
    peak_backing_bytes st' = peak_backing_bytes st /\
    generation st' = generation st.
Proof.
  intros st st' Hreset.
  unfold arena_try_reset in Hreset.
  destruct (device_grant_live st) eqn:Hlive; [discriminate |].
  destruct (active_allocs st) eqn:Hact; [| discriminate].
  destruct (release_gate_passed st) eqn:Hgate; [| discriminate].
  inversion Hreset; subst; cbn.
  repeat split; reflexivity.
Qed.

Theorem u32_device_generation_stays_exhausted_after_reset :
  forall st st' offset size align ready,
    (device_generation_max <= N.of_nat (generation st))%N ->
    arena_try_reset st = Some st' ->
    arena_submit_device_u32 st' offset size align ready = SubmitFailed st'.
Proof.
  intros st st' offset size align ready Hfull Hreset.
  apply u32_device_submission_exhaustion_preserves_state.
  pose proof (reset_requires_quiescence_and_release_gate st st' Hreset) as
    [_ [_ [_ [_ [_ [_ [_ [_ Hgen]]]]]]]].
  now rewrite Hgen.
Qed.

Theorem late_completion_preserves_reissued_grant :
  forall st stale_gen,
    device_grant_live st = true ->
    stale_gen < generation st ->
    arena_late_completion st stale_gen = st /\
    device_grant_live (arena_late_completion st stale_gen) = true /\
    generation (arena_late_completion st stale_gen) = generation st.
Proof.
  intros st stale_gen Hlive Hlt.
  unfold arena_late_completion, arena_complete_device.
  rewrite Hlive.
  assert (Hneq : Nat.eqb stale_gen (generation st) = false).
  { apply Nat.eqb_neq. lia. }
  rewrite Hneq; cbn.
  split; [reflexivity | split; [exact Hlive | reflexivity]].
Qed.

Theorem alloc_refused_while_grant_live :
  forall st size align,
    device_grant_live st = true ->
    arena_alloc st size align = AllocInvalid st.
Proof.
  intros st size align Hlive.
  unfold arena_alloc.
  destruct align as [| k]; [reflexivity |].
  rewrite Hlive.
  reflexivity.
Qed.

Theorem release_gate_refused_unless_quiescent :
  forall st,
    (device_grant_live st = true \/ active_allocs st <> []) ->
    arena_pass_release_gate st = st.
Proof.
  intros st [Hlive | Hactive].
  - unfold arena_pass_release_gate.
    rewrite Hlive.
    reflexivity.
  - unfold arena_pass_release_gate.
    destruct (device_grant_live st); [reflexivity |].
    destruct (active_allocs st); [contradiction | reflexivity].
Qed.

Theorem reset_enables_disjoint_backing_reuse_and_preserves_peaks :
  forall st st' size align,
    arena_wf st ->
    arena_try_reset st = Some st' ->
    align > 0 ->
    (base st) mod align = 0 ->
    size <= capacity st ->
    exists view st_reused,
      arena_wf st' /\
      arena_alloc st' size align = AllocOk view st_reused /\
      av_offset view = 0 /\
      av_size view = size /\
      cursor st_reused = size /\
      peak_live_bytes st <= peak_live_bytes st_reused /\
      peak_backing_bytes st <= peak_backing_bytes st_reused /\
      arena_wf st_reused.
Proof.
  intros st st' size align Hwf Hreset Halign Hmod Hcap.
  destruct Hwf as [_ [_ [_ [_ [_ [Hpeak_ord [Hpeak_cap _]]]]]]].
  unfold arena_try_reset in Hreset.
  destruct (device_grant_live st) eqn:Hlive; [discriminate |].
  destruct (active_allocs st) eqn:Hact; [| discriminate].
  destruct (release_gate_passed st) eqn:Hgate; [| discriminate].
  inversion Hreset; subst; clear Hreset.
  assert (Hwf' : arena_wf (mkArenaState (base st) (capacity st) 0 0
    (peak_live_bytes st) (peak_backing_bytes st) [] (generation st) None false false)).
  { unfold arena_wf; cbn. repeat split; try lia; constructor. }
  destruct align as [| k]; [lia |].
  assert (Halign0 : align_up (base st + 0) (S k) = base st).
  { unfold align_up. rewrite Nat.add_0_r, Hmod. reflexivity. }
  assert (Hleb : (size <=? capacity st) = true) by (apply Nat.leb_le; exact Hcap).
  eexists (mkAllocView 0 size (S k)).
  eexists (mkArenaState (base st) (capacity st) size size
    (Nat.max (peak_live_bytes st) size) (Nat.max (peak_backing_bytes st) size)
    [mkAllocView 0 size (S k)] (generation st) None false false).
  assert (Halloc :
    arena_alloc (mkArenaState (base st) (capacity st) 0 0
      (peak_live_bytes st) (peak_backing_bytes st) [] (generation st) None false false)
      size (S k) =
    AllocOk (mkAllocView 0 size (S k))
      (mkArenaState (base st) (capacity st) size size
        (Nat.max (peak_live_bytes st) size) (Nat.max (peak_backing_bytes st) size)
        [mkAllocView 0 size (S k)] (generation st) None false false)).
  { unfold arena_alloc, device_grant_live.
    cbn [base capacity cursor live_bytes peak_live_bytes peak_backing_bytes
         active_allocs generation device_grant cancelled release_gate_passed].
    rewrite Halign0.
    replace (base st - base st) with 0 by lia.
    cbn [Nat.add].
    rewrite Hleb.
    reflexivity. }
  split; [exact Hwf' |].
  split; [exact Halloc |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [cbn; lia |].
  split; [cbn; lia |].
  unfold arena_wf; cbn.
  repeat split; try lia.
  constructor; [| constructor].
  cbn. repeat split; [lia | rewrite Nat.add_0_r; exact Hmod | lia].
Qed.

Lemma canonical_mod8_step3 : forall b,
  b mod 8 = 0 ->
  (b + 3) mod 8 = 3.
Proof.
  intros b Hb.
  rewrite Nat.Div0.add_mod.
  rewrite Hb; cbn. reflexivity.
Qed.

Lemma canonical_mod8_step9 : forall b,
  b mod 8 = 0 ->
  (b + 9) mod 8 = 1.
Proof.
  intros b Hb.
  rewrite Nat.Div0.add_mod.
  rewrite Hb; cbn. reflexivity.
Qed.

Theorem canonical_16byte_workload_peaks :
  forall b,
    b mod 8 = 0 ->
    let st0 := init_arena b 16 in
    exists v1 st1 v2 st2 st2_ex st3,
      arena_alloc st0 3 1 = AllocOk v1 st1 /\
      av_offset v1 = 0 /\
      arena_alloc st1 1 8 = AllocOk v2 st2 /\
      av_offset v2 = 8 /\
      arena_alloc st2 1 8 = AllocExhausted st2_ex /\
      st2_ex = st2 /\
      cursor st2_ex = 9 /\
      arena_end_alloc st2_ex 0 = Some st3 /\
      cursor st3 = 9 /\
      live_bytes st3 = 1 /\
      peak_live_bytes st3 = 4 /\
      peak_backing_bytes st3 = 9 /\
      admitted_memory_budget st3 = 16.
Proof.
  intros b Hb st0.
  assert (H2 : (b + 3) mod 8 = 3) by (apply canonical_mod8_step3; exact Hb).
  assert (H3 : (b + 9) mod 8 = 1) by (apply canonical_mod8_step9; exact Hb).
  eexists (mkAllocView 0 3 1).
  eexists (mkArenaState b 16 3 3 3 3 [mkAllocView 0 3 1] 0 None false false).
  eexists (mkAllocView 8 1 8).
  eexists (mkArenaState b 16 9 4 4 9 [mkAllocView 0 3 1; mkAllocView 8 1 8] 0 None false false).
  eexists (mkArenaState b 16 9 4 4 9 [mkAllocView 0 3 1; mkAllocView 8 1 8] 0 None false false).
  eexists (mkArenaState b 16 9 1 4 9 [mkAllocView 8 1 8] 0 None false false).
  repeat split.
  - unfold st0, arena_alloc, init_arena, align_up.
    cbn [base capacity cursor live_bytes peak_live_bytes peak_backing_bytes
         active_allocs generation device_grant device_grant_live cancelled release_gate_passed].
    rewrite Nat.add_0_r, Nat.mod_1_r; cbn [Nat.eqb].
    replace (b - b) with 0 by lia.
    reflexivity.
  - unfold arena_alloc, align_up.
    cbn [base capacity cursor live_bytes peak_live_bytes peak_backing_bytes
         active_allocs generation device_grant device_grant_live cancelled release_gate_passed].
    rewrite H2; cbn [Nat.eqb].
    replace (b + 3 + (8 - 3) - b) with 8 by lia.
    reflexivity.
  - unfold arena_alloc, align_up.
    cbn [base capacity cursor live_bytes peak_live_bytes peak_backing_bytes
         active_allocs generation device_grant device_grant_live cancelled release_gate_passed].
    rewrite H3; cbn [Nat.eqb].
    replace (b + 9 + (8 - 1) - b) with 16 by lia.
    reflexivity.
Qed.

Theorem premature_reset_violates_disjoint_grant :
  forall st grant_size grant_align new_size new_align,
    device_grant st = Some (mkAllocView 0 grant_size grant_align) ->
    grant_size > 0 ->
    new_size > 0 ->
    new_align > 0 ->
    (base st) mod new_align = 0 ->
    new_size <= capacity st ->
    arena_try_reset st = None /\
    exists view st_new,
      arena_alloc (arena_unchecked_reset st) new_size new_align = AllocOk view st_new /\
      ~ ranges_disjoint 0 grant_size (av_offset view) (av_size view).
Proof.
  intros st grant_size grant_align new_size new_align
    Hextent Hgrant Hnew Halign Hmod Hcap.
  split; [apply reset_refused_while_grant_live; unfold device_grant_live; now rewrite Hextent |].
  unfold arena_alloc, arena_unchecked_reset.
  cbn [base capacity cursor live_bytes peak_live_bytes peak_backing_bytes
       active_allocs generation device_grant device_grant_live cancelled release_gate_passed].
  destruct new_align as [| k]; [lia |].
  assert (Halign_0 : align_up (base st + 0) (S k) = base st).
  { unfold align_up. rewrite Nat.add_0_r, Hmod. reflexivity. }
  rewrite Halign_0.
  replace (base st - base st) with 0 by lia.
  cbn [Nat.add].
  assert (Hleb : Nat.leb new_size (capacity st) = true) by (apply Nat.leb_le; exact Hcap).
  rewrite Hleb.
  eexists; eexists; split; [reflexivity |].
  unfold ranges_disjoint; cbn [av_offset av_size]. lia.
Qed.

End ArenaSystemsTrial.
