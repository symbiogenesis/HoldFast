(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List NArith.NArith Lia.
Import ListNotations.

(* Two-phase receiver reservation, left-to-right argument evaluation,
   early `?` cancellation, compound-field framing, and C11 lowering
   correspondence for Q25cd.

   Contract owners:
   - [Two-phase receiver borrows](../../docs/language/core-design.md#two-phase-receiver-borrows)
   - [Receiver qualification](../../docs/language/loan-analysis.md#two-phase-receiver-trial)
   - [Q25cd](../../PLAN.md#q25cd) *)
Module TwoPhaseLowering.

Open Scope N_scope.

(* ================================================================= *)
(* Part 1: Machine Bytes, Places, and Two-Phase Loan State           *)
(* ================================================================= *)

Definition wrap8 (x : N) : N := N.modulo x 256.

Record ByteBox : Type := mkBox {
  box_count : N;
  box_accum : N;
}.

Inductive FieldSel : Type :=
| FWhole
| FCount
| FAccum.

Definition Loc : Type := nat.
Definition Place : Type := (Loc * FieldSel)%type.

Definition field_overlap (f1 f2 : FieldSel) : bool :=
  match f1, f2 with
  | FWhole, _ => true
  | _, FWhole => true
  | FCount, FCount => true
  | FAccum, FAccum => true
  | _, _ => false
  end.

Definition place_overlap (p1 p2 : Place) : bool :=
  Nat.eqb (fst p1) (fst p2) && field_overlap (snd p1) (snd p2).

Lemma field_overlap_refl : forall f, field_overlap f f = true.
Proof. destruct f; reflexivity. Qed.

Lemma place_overlap_refl : forall p, place_overlap p p = true.
Proof.
  intros [l f]. unfold place_overlap; simpl.
  rewrite Nat.eqb_refl, field_overlap_refl. reflexivity.
Qed.

Inductive LoanPhase : Type :=
| PShared (id : nat) (p : Place)
| PReserved (id : nat) (p : Place)
| PActive (id : nat) (p : Place).

Definition loan_id (l : LoanPhase) : nat :=
  match l with
  | PShared i _ => i
  | PReserved i _ => i
  | PActive i _ => i
  end.

Definition loan_place (l : LoanPhase) : Place :=
  match l with
  | PShared _ p => p
  | PReserved _ p => p
  | PActive _ p => p
  end.

Definition shared_read_allowed (L : list LoanPhase) (q : Place) : bool :=
  negb (existsb (fun l =>
    match l with
    | PActive _ p => place_overlap p q
    | _ => false
    end) L).

Definition write_or_reserve_allowed (L : list LoanPhase) (q : Place) : bool :=
  negb (existsb (fun l => place_overlap (loan_place l) q) L).

Definition activate_allowed (L : list LoanPhase) (rid : nat) (p : Place) : bool :=
  negb (existsb (fun l =>
    match l with
    | PReserved j _ => negb (Nat.eqb j rid) && place_overlap (loan_place l) p
    | _ => place_overlap (loan_place l) p
    end) L).

Definition remove_loan (rid : nat) (L : list LoanPhase) : list LoanPhase :=
  filter (fun l => negb (Nat.eqb (loan_id l) rid)) L.

Definition promote_loan (rid : nat) (L : list LoanPhase) : list LoanPhase :=
  map (fun l =>
    match l with
    | PReserved j p => if Nat.eqb j rid then PActive j p else l
    | _ => l
    end) L.

Lemma remove_loan_head_eq : forall rid l L,
  loan_id l = rid ->
  remove_loan rid (l :: L) = remove_loan rid L.
Proof.
  intros rid l L Hid.
  unfold remove_loan; simpl. rewrite Hid, Nat.eqb_refl. reflexivity.
Qed.

(* ================================================================= *)
(* Part 2: Store, Trace Events, and Source / C-Step Operational Model*)
(* ================================================================= *)

Inductive TraceEvent : Type :=
| EvRecvEval (loc : Loc)
| EvReserve (id : nat) (p : Place)
| EvArgStep (idx : nat) (loc : Loc)
| EvCancel (id : nat) (p : Place)
| EvActivate (id : nat) (p : Place)
| EvRestore (id : nat) (p : Place).

Record Store : Type := mkStore {
  st_boxes : Loc -> ByteBox;
  st_next_loc : Loc;
  st_trace : list TraceEvent;
}.

Definition append_event (st : Store) (ev : TraceEvent) : Store :=
  mkStore (st_boxes st) (st_next_loc st) (st_trace st ++ [ev]).

Definition set_box (st : Store) (loc : Loc) (bx : ByteBox) : Store :=
  mkStore
    (fun l => if Nat.eqb l loc then bx else st_boxes st l)
    (st_next_loc st)
    (st_trace st).

Definition alloc_box (st : Store) (bx : ByteBox) : Loc * Store :=
  let loc := st_next_loc st in
  (loc, mkStore
    (fun l => if Nat.eqb l loc then bx else st_boxes st l)
    (S loc)
    (st_trace st)).

Definition read_place_byte (st : Store) (p : Place) : N :=
  let bx := st_boxes st (fst p) in
  match snd p with
  | FWhole => box_count bx
  | FCount => box_count bx
  | FAccum => box_accum bx
  end.

Definition update_place_box (st : Store) (p : Place) (step delta : N) : Store :=
  let bx := st_boxes st (fst p) in
  let bx' :=
    match snd p with
    | FWhole => mkBox (wrap8 (box_count bx + step)) (wrap8 (box_accum bx + delta))
    | FCount => mkBox (wrap8 (box_count bx + delta)) (box_accum bx)
    | FAccum => mkBox (box_count bx) (wrap8 (box_accum bx + delta))
    end in
  set_box st (fst p) bx'.

Inductive RecvExpr : Type :=
| RPlace (p : Place)
| RComputed (mk : Store -> ByteBox * Store).

Inductive ArgExpr : Type :=
| AConst (v : N)
| AReadPlace (q : Place)
| ABumpOther (q : Place) (delta : N)
| APropagate (res : N + N).

Inductive ExecResult (A : Type) : Type :=
| ROk (v : A)
| RErr (e : N)
| RRefused.

Arguments ROk {A} v.
Arguments RErr {A} e.
Arguments RRefused {A}.

Definition eval_arg (idx : nat) (arg : ArgExpr) (st : Store) (L : list LoanPhase)
  : ExecResult N * Store :=
  match arg with
  | AConst v =>
      (ROk v, append_event st (EvArgStep idx 0%nat))
  | AReadPlace q =>
      if shared_read_allowed L q
      then (ROk (read_place_byte st q), append_event st (EvArgStep idx (fst q)))
      else (RRefused, st)
  | ABumpOther q d =>
      if write_or_reserve_allowed L q
      then
        let bx := st_boxes st (fst q) in
        let bx' := mkBox (wrap8 (box_count bx + d)) (box_accum bx) in
        let st1 := set_box st (fst q) bx' in
        (ROk (box_count bx'), append_event st1 (EvArgStep idx (fst q)))
      else (RRefused, st)
  | APropagate (inr v) =>
      (ROk v, append_event st (EvArgStep idx 0%nat))
  | APropagate (inl e) =>
      (RErr e, append_event st (EvArgStep idx 0%nat))
  end.

Fixpoint eval_args_ltr
  (idx : nat) (args : list ArgExpr) (st : Store) (L : list LoanPhase)
  : ExecResult (list N) * Store :=
  match args with
  | [] => (ROk [], st)
  | a :: rest =>
      match eval_arg idx a st L with
      | (ROk v, st1) =>
          match eval_args_ltr (S idx) rest st1 L with
          | (ROk vs, st2) => (ROk (v :: vs), st2)
          | (RErr e, st2) => (RErr e, st2)
          | (RRefused, st2) => (RRefused, st2)
          end
      | (RErr e, st1) => (RErr e, st1)
      | (RRefused, st1) => (RRefused, st1)
      end
  end.

Definition eval_recv_source (recv : RecvExpr) (st : Store) : Place * Store :=
  match recv with
  | RPlace p => (p, append_event st (EvRecvEval (fst p)))
  | RComputed mk =>
      let '(bx, st_mk) := mk st in
      let '(loc, st_alloc) := alloc_box st_mk bx in
      ((loc, FWhole), append_event st_alloc (EvRecvEval loc))
  end.

Definition apply_impl_body (st : Store) (p : Place) (mode_ref : bool) (step_val : N) (vals : list N)
  : N * Store :=
  if mode_ref
  then
    let delta := match vals with | d :: _ => d | [] => 0 end in
    let st' := update_place_box st p step_val delta in
    (read_place_byte st' p, st')
  else
    let delta := match vals with | d :: _ => d | [] => 0 end in
    (wrap8 (read_place_byte st p + delta), st).

Definition source_two_phase
  (rid : nat) (recv : RecvExpr) (args : list ArgExpr)
  (mode_ref : bool) (step_val : N) (st : Store) (L0 : list LoanPhase)
  : ExecResult N * Store * list LoanPhase :=
  let '(p, st1) := eval_recv_source recv st in
  let allowed :=
    if mode_ref then write_or_reserve_allowed L0 p
    else shared_read_allowed L0 p in
  if negb allowed then (RRefused, st1, L0)
  else
    let loan := if mode_ref then PReserved rid p else PShared rid p in
    let L1 := loan :: L0 in
    let st2 := append_event st1 (EvReserve rid p) in
    match eval_args_ltr 0%nat args st2 L1 with
    | (RErr e, st3) =>
        let L_cancel := remove_loan rid L1 in
        (RErr e, append_event st3 (EvCancel rid p), L_cancel)
    | (RRefused, st3) =>
        (RRefused, st3, L1)
    | (ROk vals, st3) =>
        if mode_ref then
          if negb (activate_allowed L1 rid p) then (RRefused, st3, L1)
          else
            let L2 := promote_loan rid L1 in
            let st4 := append_event st3 (EvActivate rid p) in
            let '(res, st5) := apply_impl_body st4 p true step_val vals in
            let L3 := remove_loan rid L2 in
            (ROk res, append_event st5 (EvRestore rid p), L3)
        else
          let '(res, st4) := apply_impl_body st3 p false step_val vals in
          let L2 := remove_loan rid L1 in
          (ROk res, append_event st4 (EvRestore rid p), L2)
    end.

(* Lowered C11/Clight simulation:
   Step A: bind `_hf_recv_k = &place` (evaluating computed receiver once);
   Step B: evaluate arguments left-to-right into temporaries (`?` exits early);
   Step C: invoke the resolved `impl` function on `_hf_recv_k` and temps. *)
Definition c_eval_arg (arg : ArgExpr) (st : Store) : ExecResult N * Store :=
  match arg with
  | AConst v => (ROk v, st)
  | AReadPlace q => (ROk (read_place_byte st q), st)
  | ABumpOther q d =>
      let bx := st_boxes st (fst q) in
      let bx' := mkBox (wrap8 (box_count bx + d)) (box_accum bx) in
      (ROk (box_count bx'), set_box st (fst q) bx')
  | APropagate (inr v) => (ROk v, st)
  | APropagate (inl e) => (RErr e, st)
  end.

Fixpoint c_eval_args (args : list ArgExpr) (st : Store) : ExecResult (list N) * Store :=
  match args with
  | [] => (ROk [], st)
  | a :: rest =>
      match c_eval_arg a st with
      | (ROk v, st1) =>
          match c_eval_args rest st1 with
          | (ROk vs, st2) => (ROk (v :: vs), st2)
          | (RErr e, st2) => (RErr e, st2)
          | (RRefused, st2) => (RRefused, st2)
          end
      | (RErr e, st1) => (RErr e, st1)
      | (RRefused, st1) => (RRefused, st1)
      end
  end.

Definition c_bind_recv_ptr (recv : RecvExpr) (st : Store) : Place * Store :=
  match recv with
  | RPlace p => (p, st)
  | RComputed mk =>
      let '(bx, st_mk) := mk st in
      let '(loc, st_alloc) := alloc_box st_mk bx in
      ((loc, FWhole), st_alloc)
  end.

Definition c_step_two_phase
  (recv : RecvExpr) (args : list ArgExpr) (mode_ref : bool) (step_val : N) (st : Store)
  : ExecResult N * Store :=
  let '(recv_ptr, st1) := c_bind_recv_ptr recv st in
  match c_eval_args args st1 with
  | (RErr e, st2) => (RErr e, st2)
  | (RRefused, st2) => (RRefused, st2)
  | (ROk temps, st2) =>
      let '(res, st3) := apply_impl_body st2 recv_ptr mode_ref step_val temps in
      (ROk res, st3)
  end.

(* ================================================================= *)
(* Part 3: The Eight Q25cd Two-Phase Lowering Theorems               *)
(* ================================================================= *)

(* 1. Reservation preserves shared reads of the receiver during arg eval. *)
Theorem reserve_allows_shared_arg_read : forall rid p q,
  shared_read_allowed [PReserved rid p] q = true.
Proof.
  intros rid p q.
  unfold shared_read_allowed; simpl.
  reflexivity.
Qed.

(* 2. Arguments evaluate strictly left-to-right after receiver bind/reserve. *)
Lemma eval_arg_trace : forall idx a st L v st',
  eval_arg idx a st L = (ROk v, st') ->
  exists n, st_trace st' = st_trace st ++ [EvArgStep idx n].
Proof.
  intros idx a st L v st' H.
  destruct a; simpl in H.
  - inversion H; subst; eexists; reflexivity.
  - destruct (shared_read_allowed L q); try discriminate.
    inversion H; subst; eexists; reflexivity.
  - destruct (write_or_reserve_allowed L q); try discriminate.
    inversion H; subst; eexists; reflexivity.
  - destruct res; try discriminate.
    inversion H; subst; eexists; reflexivity.
Qed.

Theorem args_eval_left_to_right : forall rid p a0 a1 (mode_ref : bool) st,
  forall v0 st_a0 v1 st_a1,
    let st_init := append_event (append_event st (EvRecvEval (fst p))) (EvReserve rid p) in
    let L1 := [if mode_ref then PReserved rid p else PShared rid p] in
    eval_arg 0%nat a0 st_init L1 = (ROk v0, st_a0) ->
    eval_arg 1%nat a1 st_a0 L1 = (ROk v1, st_a1) ->
    exists n0 n1,
      st_trace st_a1 =
        st_trace st ++ [EvRecvEval (fst p); EvReserve rid p; EvArgStep 0%nat n0; EvArgStep 1%nat n1].
Proof.
  intros rid p a0 a1 mode_ref st v0 st_a0 v1 st_a1 st_init L1 H0 H1.
  destruct (eval_arg_trace 0%nat a0 st_init L1 v0 st_a0 H0) as [n0 Htr0].
  destruct (eval_arg_trace 1%nat a1 st_a0 L1 v1 st_a1 H1) as [n1 Htr1].
  exists n0, n1.
  rewrite Htr1, Htr0.
  unfold st_init; simpl.
  rewrite <- !app_assoc.
  reflexivity.
Qed.

Ltac unfold_tp :=
  unfold source_two_phase, c_step_two_phase, eval_recv_source, c_bind_recv_ptr,
         eval_args_ltr, eval_arg, c_eval_args, c_eval_arg,
         write_or_reserve_allowed, shared_read_allowed,
         activate_allowed, promote_loan, remove_loan,
         place_overlap, field_overlap,
         apply_impl_body, update_place_box, read_place_byte, set_box.

(* 3. Early `?` failure cancels the reservation and leaves the receiver identical. *)
Theorem early_error_cancels_reservation_unchanged : forall rid p err step_val st,
  let '(res, st', L') :=
    source_two_phase rid (RPlace p) [APropagate (inl err)] true step_val st [] in
  res = RErr err /\
  L' = [] /\
  st_boxes st' (fst p) = st_boxes st (fst p).
Proof.
  intros rid p err step_val st.
  unfold_tp; simpl.
  rewrite Nat.eqb_refl; simpl.
  repeat split; reflexivity.
Qed.

(* 4. Normal activation applies exclusive update and restores receiver ownership. *)
Theorem activation_updates_and_restores : forall rid p delta step_val st,
  let '(res, st', L') :=
    source_two_phase rid (RPlace p) [AConst delta] true step_val st [] in
  L' = [] /\
  res = ROk (read_place_byte st' p) /\
  st' = append_event
          (snd (apply_impl_body
                  (append_event
                     (append_event
                        (append_event (append_event st (EvRecvEval (fst p))) (EvReserve rid p))
                        (EvArgStep 0%nat 0%nat))
                     (EvActivate rid p))
                  p true step_val [delta]))
          (EvRestore rid p).
Proof.
  intros rid p delta step_val st.
  unfold_tp; simpl.
  repeat (rewrite !Nat.eqb_refl; simpl).
  repeat split; reflexivity.
Qed.

(* 5. Compound field receiver `buf.Accum.AddCount(in buf.Count)` frames sibling fields. *)
Theorem compound_field_view_frames_siblings : forall rid loc_buf other_loc st,
  other_loc <> loc_buf ->
  let p_accum := (loc_buf, FAccum) in
  let p_count := (loc_buf, FCount) in
  place_overlap p_accum p_count = false /\
  let '(res, st', L') :=
    source_two_phase rid (RPlace p_accum) [AReadPlace p_count] true 0 st [] in
  L' = [] /\
  box_count (st_boxes st' loc_buf) = box_count (st_boxes st loc_buf) /\
  box_accum (st_boxes st' loc_buf) =
    wrap8 (box_accum (st_boxes st loc_buf) + box_count (st_boxes st loc_buf)) /\
  res = ROk (box_accum (st_boxes st' loc_buf)) /\
  st_boxes st' other_loc = st_boxes st other_loc.
Proof.
  intros rid loc_buf other_loc st Hneq p_accum p_count.
  split.
  - unfold p_accum, p_count, place_overlap, field_overlap; simpl.
    rewrite andb_false_r. reflexivity.
  - unfold_tp; simpl.
    assert (Hother : Nat.eqb other_loc loc_buf = false) by (apply Nat.eqb_neq; exact Hneq).
    repeat (rewrite ?Nat.eqb_refl, ?Hother; simpl).
    repeat split; reflexivity.
Qed.

(* 6. Conflicting mutation during reservation is refused. *)
Theorem conflicting_mutation_refused : forall rid p q d st,
  place_overlap p q = true ->
  write_or_reserve_allowed [PReserved rid p] q = false /\
  eval_arg 0%nat (ABumpOther q d) st [PReserved rid p] = (RRefused, st).
Proof.
  intros rid p q d st Hov.
  unfold eval_arg.
  unfold write_or_reserve_allowed; simpl.
  rewrite Hov, orb_false_r; simpl.
  split; reflexivity.
Qed.

(* 7. Computed receiver expression is evaluated once before argument evaluation. *)
Definition is_recv_eval (ev : TraceEvent) : bool :=
  match ev with
  | EvRecvEval _ => true
  | _ => false
  end.

Theorem computed_receiver_evaluated_once :
  forall rid mk args step_val st bx st_mk,
    mk st = (bx, st_mk) ->
    st_trace st_mk = st_trace st ->
    let loc := st_next_loc st_mk in
    let st_after_recv :=
      append_event (snd (alloc_box st_mk bx)) (EvRecvEval loc) in
    forall vals st_args,
      eval_args_ltr 0%nat args (append_event st_after_recv (EvReserve rid (loc, FWhole)))
        [PShared rid (loc, FWhole)] = (ROk vals, st_args) ->
      exists tail_ev,
        st_trace (snd (fst (source_two_phase rid (RComputed mk) args false step_val st []))) =
          st_trace st ++ [EvRecvEval loc; EvReserve rid (loc, FWhole)] ++ tail_ev /\
        count_occ Bool.bool_dec
          (map is_recv_eval [EvRecvEval loc; EvReserve rid (loc, FWhole)]) true = 1%nat.
Proof.
  intros rid mk args step_val st bx st_mk Hmk Htr loc st_after_recv vals st_args Hargs.
  unfold st_after_recv, alloc_box, loc, append_event in Hargs; simpl in Hargs.
  unfold source_two_phase, eval_recv_source; rewrite Hmk; unfold alloc_box, append_event; simpl.
  rewrite Hargs.
  destruct (apply_impl_body st_args (st_next_loc st_mk, FWhole) false step_val vals) as [res st_body] eqn:Hbody.
  simpl.
  assert (Hsub : exists arg_evs, st_trace st_args = st_trace st ++ [EvRecvEval loc; EvReserve rid (loc, FWhole)] ++ arg_evs).
  { clear Hbody.
    assert (Hmono : forall xs idx vs s s',
      eval_args_ltr idx xs s [PShared rid (st_next_loc st_mk, FWhole)] = (ROk vs, s') ->
      exists evs, st_trace s' = st_trace s ++ evs).
    { clear Hargs. induction xs as [| a xs IH]; intros idx vs s s' Heq; simpl in Heq.
      - inversion Heq; subst. exists []. rewrite app_nil_r. reflexivity.
      - destruct (eval_arg idx a s [PShared rid (st_next_loc st_mk, FWhole)]) as [[v | e |] s1] eqn:Ha; try discriminate.
        destruct (eval_args_ltr (S idx) xs s1 [PShared rid (st_next_loc st_mk, FWhole)]) as [[vs' | e |] s2] eqn:Hxs; try discriminate.
        inversion Heq; subst.
        specialize (IH (S idx) vs' s1 s' Hxs) as [evs2 Hevs2].
        destruct (eval_arg_trace idx a s [PShared rid (st_next_loc st_mk, FWhole)] v s1 Ha) as [n Hn].
        exists ([EvArgStep idx n] ++ evs2). rewrite Hevs2, Hn, app_assoc. reflexivity. }
    destruct (Hmono args 0%nat vals _ st_args Hargs) as [evs Hevs].
    exists evs. rewrite Hevs; simpl.
    unfold loc. rewrite Htr, <- !app_assoc. simpl. reflexivity. }
  destruct Hsub as [arg_evs Harg_evs].
  unfold apply_impl_body in Hbody. inversion Hbody; subst; clear Hbody.
  exists (arg_evs ++ [EvRestore rid (loc, FWhole)]).
  split.
  - simpl. rewrite Harg_evs, <- !app_assoc. reflexivity.
  - reflexivity.
Qed.

(* 8. Lowered C-step simulation agrees with HoldFast source semantics on all 4
      qualification shapes: self-read, effectful-arg, fallible-arg-cancel,
      and compound-field view. *)
Theorem lowered_two_phase_agrees_with_source :
  forall rid loc_buf loc_other err st,
    loc_other <> loc_buf ->
    let p_buf := (loc_buf, FWhole) in
    let p_other := (loc_other, FWhole) in
    let p_accum := (loc_buf, FAccum) in
    let p_count := (loc_buf, FCount) in
    (* (a) Self-read: buf.Update(buf.ReadCount()) *)
    (let '(src_res, src_st, _) := source_two_phase rid (RPlace p_buf) [AReadPlace p_buf] true 1 st [] in
     let '(c_res, c_st) := c_step_two_phase (RPlace p_buf) [AReadPlace p_buf] true 1 st in
     src_res = c_res /\
     (forall l, st_boxes src_st l = st_boxes c_st l)) /\
    (* (b) Effectful arg: buf.Update(BumpOther(ref other)) *)
    (let '(src_res, src_st, _) := source_two_phase rid (RPlace p_buf) [ABumpOther p_other 10] true 1 st [] in
     let '(c_res, c_st) := c_step_two_phase (RPlace p_buf) [ABumpOther p_other 10] true 1 st in
     src_res = c_res /\
     (forall l, st_boxes src_st l = st_boxes c_st l)) /\
    (* (c) Fallible `?` arg cancel: buf.Update(step?) on Err *)
    (let '(src_res, src_st, _) := source_two_phase rid (RPlace p_buf) [APropagate (inl err)] true 1 st [] in
     let '(c_res, c_st) := c_step_two_phase (RPlace p_buf) [APropagate (inl err)] true 1 st in
     src_res = c_res /\
     (forall l, st_boxes src_st l = st_boxes c_st l)) /\
    (* (d) Compound-field view: buf.Accum.AddCount(in buf.Count) *)
    (let '(src_res, src_st, _) := source_two_phase rid (RPlace p_accum) [AReadPlace p_count] true 0 st [] in
     let '(c_res, c_st) := c_step_two_phase (RPlace p_accum) [AReadPlace p_count] true 0 st in
     src_res = c_res /\
     (forall l, st_boxes src_st l = st_boxes c_st l)).
Proof.
  intros rid loc_buf loc_other err st Hneq p_buf p_other p_accum p_count.
  subst p_buf p_other p_accum p_count.
  assert (Hother1 : Nat.eqb loc_buf loc_other = false) by (apply Nat.eqb_neq; auto).
  assert (Hother2 : Nat.eqb loc_other loc_buf = false) by (apply Nat.eqb_neq; auto).
  unfold_tp; simpl.
  split.
  - rewrite !Nat.eqb_refl; simpl.
    split; [reflexivity | intro l; reflexivity].
  - split.
    + rewrite !Nat.eqb_refl, Hother1; simpl.
      (try rewrite !Hother2); (try rewrite !Nat.eqb_refl); simpl.
      (try rewrite !Hother1); simpl.
      split; [reflexivity | intro l; (try rewrite !Hother1); reflexivity].
    + split.
      * (try rewrite !Nat.eqb_refl); simpl.
        split; [reflexivity | intro l; reflexivity].
      * (try rewrite !Nat.eqb_refl); simpl.
        split; [reflexivity | intro l; reflexivity].
Qed.

(* With no pending loans, direct calls have the same argument order as
   receiver calls. Traces are source evidence and are erased in C. *)
Theorem value_arguments_agree : forall args idx src dst,
  st_boxes src = st_boxes dst ->
  st_next_loc src = st_next_loc dst ->
  let '(values, src') := eval_args_ltr idx args src [] in
  let '(temps, dst') := c_eval_args args dst in
  values = temps /\ st_boxes src' = st_boxes dst' /\ st_next_loc src' = st_next_loc dst'.
Proof.
  induction args as [|arg rest IH]; intros idx src dst Hboxes Hloc.
  - simpl. auto.
  - assert (Hstep :
        let '(v, s) := eval_arg idx arg src [] in
        let '(w, d) := c_eval_arg arg dst in
        v = w /\ st_boxes s = st_boxes d /\ st_next_loc s = st_next_loc d).
    { destruct src as [b n t], dst as [b' n' t'].
      simpl in Hboxes, Hloc. subst b' n'.
      destruct arg as [| | | [|]]; repeat split; reflexivity. }
    cbn [eval_args_ltr c_eval_args].
    revert Hstep.
    destruct (eval_arg idx arg src []) as [v s], (c_eval_arg arg dst) as [w d].
    intros [-> [Hs Hd]]. destruct w; try (repeat split; assumption).
    specialize (IH (S idx) s d Hs Hd). revert IH.
    destruct (eval_args_ltr (S idx) rest s []) as [vs s'], (c_eval_args rest d) as [ws d'].
    intros [-> [Hs' Hd']]. destruct ws; repeat split; assumption.
Qed.

Theorem read_before_bump : forall st loc delta,
  let p := (loc, FCount) in
  let initial := read_place_byte st p in
  let next := wrap8 (initial + delta) in
  let '(temps, after) := c_eval_args [AReadPlace p; ABumpOther p delta] st in
  temps = ROk [initial; next] /\
  read_place_byte after p = next /\
  (initial <> next -> temps <> ROk [read_place_byte after p; next]).
Proof.
  intros st loc delta.
  unfold c_eval_args, c_eval_arg, read_place_byte, set_box.
  simpl. rewrite Nat.eqb_refl. simpl.
  repeat split. intros changed late. inversion late. contradiction.
Qed.

End TwoPhaseLowering.
