(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.

(* Handler capture, resumption, suspension, and cancellation laws for [handlers-async](../../docs/extensions/handlers-async.md#proof-and-admission-obligations). *)
Module HandlerAsyncLaws.

(* ================================================================= *)
(* Part 1: Lexical Capabilities and Effect-Polymorphic Non-Intercept *)
(* ================================================================= *)

Definition CapId := nat.
Definition FrameSlot := nat.
Definition Incarnation := nat.

Record Handle : Type := mkHandle {
  h_slot : FrameSlot;
  h_inc : Incarnation;
}.

Record HandlerFrame : Type := mkHandlerFrame {
  hf_cap : CapId;
  hf_slot : FrameSlot;
  hf_inc : Incarnation;
  hf_effect_param : option CapId;
}.

Fixpoint lookup_lexical (target : CapId) (stack : list HandlerFrame) : option HandlerFrame :=
  match stack with
  | [] => None
  | f :: rest =>
      if hf_cap f =? target then Some f else lookup_lexical target rest
  end.

Fixpoint capture_segment
  (target : CapId)
  (stack : list HandlerFrame)
  : option (list HandlerFrame * HandlerFrame * list HandlerFrame) :=
  match stack with
  | [] => None
  | f :: rest =>
      if hf_cap f =? target then Some ([], f, rest)
      else
        match capture_segment target rest with
        | None => None
        | Some (mid, hit, outer) => Some (f :: mid, hit, outer)
        end
  end.

Fixpoint cap_in_list (c : CapId) (xs : list CapId) : bool :=
  match xs with
  | [] => false
  | x :: rest => (x =? c) || cap_in_list c rest
  end.

Definition lexical_scope_admissible (allowed_caps captured_caps : list CapId) : bool :=
  forallb (fun c => cap_in_list c allowed_caps) captured_caps.

Definition spawn_caps_admissible (captured_caps : list CapId) : bool :=
  match captured_caps with
  | [] => true
  | _ :: _ => false
  end.

Theorem ha_lexical_non_interception :
  forall (param_cap : CapId) (inner outer : list HandlerFrame),
    Forall (fun f => hf_cap f <> param_cap) inner ->
    lookup_lexical param_cap (inner ++ outer) = lookup_lexical param_cap outer /\
    (forall mid target rest,
       capture_segment param_cap outer = Some (mid, target, rest) ->
       capture_segment param_cap (inner ++ outer) = Some (inner ++ mid, target, rest)).
Proof.
  intros param_cap inner outer Hdisj.
  induction inner as [| f inner' IH]; cbn.
  - split; [reflexivity | intros mid target rest Hcap; exact Hcap].
  - inversion Hdisj as [| ? ? Hf Hrest]; subst.
    destruct (IH Hrest) as [Hlook Hseg].
    assert (Hneq : (hf_cap f =? param_cap) = false) by (apply Nat.eqb_neq; exact Hf).
    rewrite Hneq.
    split; [exact Hlook |].
    intros mid target rest Hcap.
    rewrite (Hseg mid target rest Hcap).
    reflexivity.
Qed.

Theorem ha_capture_segment_reconstructs_stack :
  forall target stack mid hit outer,
    capture_segment target stack = Some (mid, hit, outer) ->
    stack = mid ++ hit :: outer /\
    hf_cap hit = target /\
    Forall (fun f => hf_cap f <> target) mid.
Proof.
  intros target stack.
  induction stack as [| f rest IH]; intros mid hit outer Hcap; cbn in Hcap.
  - discriminate.
  - destruct (hf_cap f =? target) eqn:Heq.
    + inversion Hcap; subst.
      apply Nat.eqb_eq in Heq.
      split.
      * reflexivity.
      * split.
        { exact Heq. }
        { constructor. }
    + destruct (capture_segment target rest) as [[[mid' hit'] outer'] |] eqn:Hrec; [| discriminate].
      inversion Hcap; subst.
      apply Nat.eqb_neq in Heq.
      destruct (IH _ _ _ eq_refl) as [Hstack [Hhit Hdisj]].
      split.
      * cbn. rewrite Hstack. reflexivity.
      * split.
        { exact Hhit. }
        { constructor; [exact Heq | exact Hdisj]. }
Qed.

Theorem ha_nested_capture_preserves_outer_frame :
  forall inner_frame target outer mid hit rest,
    hf_cap inner_frame <> target ->
    capture_segment target outer = Some (mid, hit, rest) ->
    lookup_lexical target (inner_frame :: outer) = Some hit /\
    capture_segment target (inner_frame :: outer) = Some (inner_frame :: mid, hit, rest).
Proof.
  intros inner_frame target outer mid hit rest Hneq Hcap.
  destruct (ha_capture_segment_reconstructs_stack target outer mid hit rest Hcap)
    as [Houter [Hhit Hdisj]].
  assert (Hneqb : (hf_cap inner_frame =? target) = false) by (apply Nat.eqb_neq; exact Hneq).
  split.
  - subst outer.
    change (inner_frame :: mid ++ hit :: rest) with ((inner_frame :: mid) ++ hit :: rest).
    destruct (ha_lexical_non_interception target (inner_frame :: mid) (hit :: rest)
      (Forall_cons inner_frame Hneq Hdisj)) as [Hlook _].
    rewrite Hlook.
    cbn. rewrite (proj2 (Nat.eqb_eq _ _) Hhit). reflexivity.
  - cbn. rewrite Hneqb, Hcap. reflexivity.
Qed.

(* ================================================================= *)
(* Part 2: Separation, One-Shot Capture/Resume/Dispose, and Dup      *)
(* ================================================================= *)

Inductive ResItem : Type :=
| RKSharedCap (cap : CapId)
| RKPinnedLoan (id : nat)
| RKOwnedPacket (id : nat) (must_erase : bool)
| RKUniqueToken (id : nat)
| RKMandatoryVerdict (id : nat).

Definition res_exclusive_id (r : ResItem) : option nat :=
  match r with
  | RKSharedCap _ => None
  | RKPinnedLoan id => Some id
  | RKOwnedPacket id _ => Some id
  | RKUniqueToken id => Some id
  | RKMandatoryVerdict id => Some id
  end.

Fixpoint exclusive_ids (d : list ResItem) : list nat :=
  match d with
  | [] => []
  | r :: rest =>
      match res_exclusive_id r with
      | None => exclusive_ids rest
      | Some id => id :: exclusive_ids rest
      end
  end.

Lemma exclusive_ids_app : forall d1 d2,
  exclusive_ids (d1 ++ d2) = exclusive_ids d1 ++ exclusive_ids d2.
Proof.
  intros d1 d2.
  induction d1 as [| r rest IH]; cbn; [reflexivity |].
  destruct (res_exclusive_id r); [rewrite IH; reflexivity | exact IH].
Qed.

Lemma nodup_app_split : forall (A : Type) (l1 l2 : list A),
  NoDup (l1 ++ l2) ->
  NoDup l1 /\ NoDup l2 /\ (forall x, In x l1 -> ~ In x l2).
Proof.
  intros A l1 l2 Hnd.
  induction l1 as [| a l1' IH]; cbn in *.
  - repeat split; [constructor | exact Hnd | intros x Hin; contradiction].
  - inversion Hnd as [| ? ? Hnot Hrest]; subst.
    destruct (IH Hrest) as [H1 [H2 Hdisj]].
    repeat split.
    + constructor; [intro Hin; apply Hnot; apply in_or_app; left; exact Hin | exact H1].
    + exact H2.
    + intros x [Heq | Hin].
      * subst. intro Hin2. apply Hnot. apply in_or_app. right. exact Hin2.
      * exact (Hdisj x Hin).
Qed.

Lemma nodup_app_join : forall (A : Type) (l1 l2 : list A),
  NoDup l1 ->
  NoDup l2 ->
  (forall x, In x l1 -> ~ In x l2) ->
  NoDup (l1 ++ l2).
Proof.
  intros A l1 l2 H1 H2 Hdisj.
  induction l1 as [| a l1' IH]; cbn in *; [exact H2 |].
  inversion H1 as [| ? ? Hnot H1']; subst.
  constructor.
  - intro Hin. apply in_app_or in Hin. destruct Hin as [Hin1 | Hin2].
    + exact (Hnot Hin1).
    + exact (Hdisj a (or_introl eq_refl) Hin2).
  - apply IH; [exact H1' |].
    intros x Hinx. apply Hdisj. right. exact Hinx.
Qed.

Definition wf_delta (d : list ResItem) : Prop := NoDup (exclusive_ids d).

Definition disjoint_delta (d1 d2 : list ResItem) : Prop :=
  forall x, In x (exclusive_ids d1) -> ~ In x (exclusive_ids d2).

Definition delta_split (d_in d_run d_k d_frame : list ResItem) : Prop :=
  wf_delta d_in /\ d_in = d_run ++ d_k ++ d_frame.

Theorem ha_capture_preserves_separation :
  forall d_in d_run d_k d_frame d_reply,
    delta_split d_in d_run d_k d_frame ->
    wf_delta d_reply ->
    disjoint_delta (d_run ++ d_frame) d_reply ->
    disjoint_delta d_k d_reply ->
    wf_delta d_run /\
    wf_delta d_k /\
    wf_delta d_frame /\
    disjoint_delta d_run d_k /\
    disjoint_delta d_run d_frame /\
    disjoint_delta d_k d_frame /\
    wf_delta (d_run ++ d_k ++ d_reply ++ d_frame).
Proof.
  intros d_in d_run d_k d_frame d_reply [Hwf Heq] Hwfr Hdisj_rf Hdisj_kr.
  subst d_in.
  unfold wf_delta, disjoint_delta in *.
  repeat rewrite exclusive_ids_app in *.
  apply nodup_app_split in Hwf.
  destruct Hwf as [Hwfrun [Hwf_kf Hdisj_run_kf]].
  apply nodup_app_split in Hwf_kf.
  destruct Hwf_kf as [Hwfk [Hwfframe Hdisj_k_frame]].
  assert (Hdisj_run_k : forall x, In x (exclusive_ids d_run) -> ~ In x (exclusive_ids d_k)).
  { intros x Hin. intro Hink. apply (Hdisj_run_kf x Hin). apply in_or_app. left. exact Hink. }
  assert (Hdisj_run_f : forall x, In x (exclusive_ids d_run) -> ~ In x (exclusive_ids d_frame)).
  { intros x Hin. intro Hinf. apply (Hdisj_run_kf x Hin). apply in_or_app. right. exact Hinf. }
  repeat split; try assumption.
  apply nodup_app_join; [exact Hwfrun | |].
  - apply nodup_app_join; [exact Hwfk | |].
    + apply nodup_app_join; [exact Hwfr | exact Hwfframe |].
      intros x Hinr Hinf.
      apply (Hdisj_rf x); [apply in_or_app; right; exact Hinf | exact Hinr].
    + intros x Hink Hrf.
      apply in_app_or in Hrf. destruct Hrf as [Hinr | Hinf].
      * exact (Hdisj_kr x Hink Hinr).
      * exact (Hdisj_k_frame x Hink Hinf).
  - intros x Hinrun Hrest.
    apply in_app_or in Hrest. destruct Hrest as [Hink | Hrest2].
    + exact (Hdisj_run_k x Hinrun Hink).
    + apply in_app_or in Hrest2. destruct Hrest2 as [Hinr | Hinf].
      * apply (Hdisj_rf x); [apply in_or_app; left; exact Hinrun | exact Hinr].
      * exact (Hdisj_run_f x Hinrun Hinf).
Qed.

Record ContState : Type := mkCont {
  k_consumed : bool;
  k_delta : list ResItem;
  k_inv_frame : Handle;
  k_arg_loans_active : bool;
}.

Definition capture_cont (d_k : list ResItem) (inv : Handle) (arg_loans : bool) : ContState :=
  mkCont false d_k inv arg_loans.

Definition end_arg_loans (k : ContState) : ContState :=
  mkCont (k_consumed k) (k_delta k) (k_inv_frame k) false.

Definition resume_cont (k : ContState) (d_reply : list ResItem) : option (ContState * list ResItem) :=
  if k_consumed k || k_arg_loans_active k then None
  else Some (mkCont true [] (k_inv_frame k) false, k_delta k ++ d_reply).

Definition dispose_item (r : ResItem) : list ResItem :=
  match r with
  | RKOwnedPacket id _ => [RKOwnedPacket id false]
  | RKMandatoryVerdict _ => []
  | RKPinnedLoan _ => []
  | RKSharedCap c => [RKSharedCap c]
  | RKUniqueToken id => [RKUniqueToken id]
  end.

Fixpoint dispose_delta (d : list ResItem) : list ResItem :=
  match d with
  | [] => []
  | r :: rest => dispose_item r ++ dispose_delta rest
  end.

Definition dispose_cont (k : ContState) : option (ContState * list ResItem) :=
  if k_consumed k || k_arg_loans_active k then None
  else Some (mkCont true [] (k_inv_frame k) false, dispose_delta (k_delta k)).

Definition has_pending_erasure (d : list ResItem) : bool :=
  existsb (fun r => match r with RKOwnedPacket _ true => true | _ => false end) d.

Definition has_pending_verdicts (d : list ResItem) : bool :=
  existsb (fun r => match r with RKMandatoryVerdict _ => true | _ => false end) d.

Definition has_active_loans (d : list ResItem) : bool :=
  existsb (fun r => match r with RKPinnedLoan _ => true | _ => false end) d.

Theorem ha_oneshot_consumes_once :
  forall k d_reply k' out d_reply2,
    resume_cont k d_reply = Some (k', out) ->
    k_consumed k = false /\
    k_arg_loans_active k = false /\
    k_consumed k' = true /\
    out = k_delta k ++ d_reply /\
    resume_cont k' d_reply2 = None /\
    dispose_cont k' = None.
Proof.
  intros [cons kd inv loans] d_reply k' out d_reply2 Hres.
  unfold resume_cont in Hres; cbn in Hres.
  destruct cons; [discriminate |].
  destruct loans; [discriminate |].
  inversion Hres; subst.
  cbn. repeat split; reflexivity.
Qed.

Lemma dispose_delta_clears_duties :
  forall d,
    has_pending_erasure (dispose_delta d) = false /\
    has_pending_verdicts (dispose_delta d) = false /\
    has_active_loans (dispose_delta d) = false.
Proof.
  intro d.
  induction d as [| r rest [He [Hv Hl]]]; cbn; [repeat split; reflexivity |].
  destruct r; cbn in *; repeat split; assumption.
Qed.

Theorem ha_zero_shot_dispose_clears_duties :
  forall k k' disposed d_reply,
    dispose_cont k = Some (k', disposed) ->
    k_consumed k' = true /\
    has_pending_erasure disposed = false /\
    has_pending_verdicts disposed = false /\
    has_active_loans disposed = false /\
    resume_cont k' d_reply = None.
Proof.
  intros [cons kd inv loans] k' disposed d_reply Hdisp.
  unfold dispose_cont in Hdisp; cbn in Hdisp.
  destruct cons; [discriminate |].
  destruct loans; [discriminate |].
  inversion Hdisp; subst.
  destruct (dispose_delta_clears_duties kd) as [He [Hv Hl]].
  cbn. repeat split; try assumption; reflexivity.
Qed.

Definition item_duplicable (r : ResItem) : bool :=
  match r with
  | RKSharedCap _ => true
  | RKPinnedLoan _ => false
  | RKOwnedPacket _ _ => false
  | RKUniqueToken _ => false
  | RKMandatoryVerdict _ => false
  end.

Fixpoint delta_dup_admissible (d : list ResItem) : bool :=
  match d with
  | [] => true
  | r :: rest => item_duplicable r && delta_dup_admissible rest
  end.

Inductive CaptureGraph : Type :=
| CGLeaf (res : list ResItem)
| CGClosure (env : list ResItem) (inner : CaptureGraph)
| CGHandler (env : list ResItem) (body : CaptureGraph)
| CGCont (k : ContState) (nested : CaptureGraph).

Fixpoint dup_admissible (g : CaptureGraph) : bool :=
  match g with
  | CGLeaf res => delta_dup_admissible res
  | CGClosure env inner => delta_dup_admissible env && dup_admissible inner
  | CGHandler env body => delta_dup_admissible env && dup_admissible body
  | CGCont k nested =>
      delta_dup_admissible (k_delta k) && dup_admissible nested &&
      negb (k_consumed k || k_arg_loans_active k)
  end.

Fixpoint delta_has_unique_token (tok : nat) (d : list ResItem) : bool :=
  match d with
  | [] => false
  | RKUniqueToken id :: rest => (id =? tok) || delta_has_unique_token tok rest
  | _ :: rest => delta_has_unique_token tok rest
  end.

Fixpoint graph_has_unique_token (tok : nat) (g : CaptureGraph) : bool :=
  match g with
  | CGLeaf res => delta_has_unique_token tok res
  | CGClosure env inner => delta_has_unique_token tok env || graph_has_unique_token tok inner
  | CGHandler env body => delta_has_unique_token tok env || graph_has_unique_token tok body
  | CGCont k nested => delta_has_unique_token tok (k_delta k) || graph_has_unique_token tok nested
  end.

Lemma delta_has_unique_token_rejects_dup :
  forall tok d,
    delta_has_unique_token tok d = true ->
    delta_dup_admissible d = false.
Proof.
  intros tok d Hhas.
  induction d as [| r rest IH]; cbn in *; [discriminate |].
  destruct r; cbn in *;
    try exact (IH Hhas);
    try reflexivity;
    apply IH in Hhas; rewrite Hhas, andb_false_r; reflexivity.
Qed.

Theorem ha_dup_rejects_unique_token :
  forall tok g,
    graph_has_unique_token tok g = true ->
    dup_admissible g = false.
Proof.
  intros tok g Hhas.
  induction g as [res | env inner IH | env body IH | k nested IH]; cbn in *.
  - exact (delta_has_unique_token_rejects_dup tok res Hhas).
  - apply orb_prop in Hhas. destruct Hhas as [Henv | Hinner].
    + rewrite (delta_has_unique_token_rejects_dup tok env Henv). reflexivity.
    + rewrite (IH Hinner), andb_false_r. reflexivity.
  - apply orb_prop in Hhas. destruct Hhas as [Henv | Hbody].
    + rewrite (delta_has_unique_token_rejects_dup tok env Henv). reflexivity.
    + rewrite (IH Hbody), andb_false_r. reflexivity.
  - apply orb_prop in Hhas. destruct Hhas as [Hk | Hnested].
    + rewrite (delta_has_unique_token_rejects_dup tok (k_delta k) Hk). reflexivity.
    + rewrite (IH Hnested), andb_false_r. reflexivity.
Qed.

(* [Resumption and disposal](../../docs/extensions/handlers-async.md#handler-lookup-capture-and-return)
   are checked in their original interleaving. Dup tests the template
   before a clone can be allocated. *)
Inductive ControlAction :=
| ActCapture (env : list ResItem) (inv : Handle) (borrowed : bool)
| ActRelease
| ActResume (reply : list ResItem)
| ActDispose (erased examined closed : list nat)
| ActDup (nested : list ResItem).

Definition discharged erased examined closed r :=
  match r with
  | RKOwnedPacket id true => existsb (Nat.eqb id) erased
  | RKMandatoryVerdict id => existsb (Nat.eqb id) examined
  | RKPinnedLoan id => existsb (Nat.eqb id) closed
  | _ => true
  end.

Definition control_step (previous : option ContState) a : option ContState :=
  match previous, a with
  | None, ActCapture env inv borrowed => Some (capture_cont env inv borrowed)
  | Some k, ActRelease =>
      if negb (k_consumed k) && k_arg_loans_active k then Some (end_arg_loans k) else None
  | Some k, ActResume reply => option_map fst (resume_cont k reply)
  | Some k, ActDispose erased examined closed =>
      if forallb (discharged erased examined closed) (k_delta k)
      then option_map fst (dispose_cont k) else None
  | Some k, ActDup nested =>
      if dup_admissible (CGCont k (CGLeaf nested)) then Some k else None
  | _, _ => None
  end.

Definition Registry := nat -> option ContState.

Fixpoint replay_controls (registry : Registry) (events : list (nat * ControlAction)) :=
  match events with
  | [] => Some registry
  | (id, a) :: tail =>
      match control_step (registry id) a with
      | None => None
      | Some k => replay_controls (fun i => if i =? id then Some k else registry i) tail
      end
  end.

Theorem ha_no_dup_outside_lifetime k nested :
  k_consumed k = true \/ k_arg_loans_active k = true ->
  control_step (Some k) (ActDup nested) = None.
Proof.
  intros E. cbn [control_step dup_admissible].
  assert (H : k_consumed k || k_arg_loans_active k = true).
  { now apply orb_true_iff. }
  rewrite H, andb_false_r. reflexivity.
Qed.

Lemma consumed_blocks_actions k a :
  k_consumed k = true -> control_step (Some k) a = None.
Proof.
  intro C. destruct a; cbn [control_step].
  - reflexivity.
  - now rewrite C.
  - unfold resume_cont. now rewrite C.
  - unfold dispose_cont. rewrite C. now destruct (forallb _ _).
  - apply ha_no_dup_outside_lifetime. now left.
Qed.

Theorem ha_consumption_persists events registry final id k :
  registry id = Some k -> k_consumed k = true ->
  replay_controls registry events = Some final ->
  final id = Some k.
Proof.
  revert registry. induction events as [|[name a] tail IH]; intros registry At C E.
  - inversion E. subst final. exact At.
  - cbn [replay_controls] in E.
    destruct (control_step (registry name) a) as [new|] eqn:Step; [|discriminate].
    eapply IH; [|exact C|exact E]. cbn beta.
    destruct (id =? name) eqn:Same; [|exact At].
    apply Nat.eqb_eq in Same. subst name.
    rewrite At, (consumed_blocks_actions _ _ C) in Step. discriminate.
Qed.

(* ================================================================= *)
(* Part 3: Preassigned Frame Slots and Bounded Incarnations          *)
(* ================================================================= *)

Record FrameSlotState : Type := mkSlot {
  fs_slot_id : FrameSlot;
  fs_next_inc : Incarnation;
  fs_cur_inc : option Incarnation;
  fs_last_inc : option Incarnation;
  fs_max_inc : Incarnation;
  fs_active : bool;
}.

Record DormantComp : Type := mkDormant {
  dc_id : nat;
  dc_delta : list ResItem;
  dc_caps : list CapId;
}.

Inductive SpawnSlotStatus : Type :=
| SpawnOk
| SpawnCapacityExhausted (slot_id : FrameSlot)
| SpawnIncarnationExhausted (slot_id : FrameSlot).

Definition init_slot (slot_id max_inc : nat) : FrameSlotState :=
  mkSlot slot_id 0 None None max_inc false.

Definition release_slot (s : FrameSlotState) : FrameSlotState :=
  mkSlot (fs_slot_id s) (fs_next_inc s) None (fs_last_inc s) (fs_max_inc s) false.

Definition try_spawn_slot
  (s : FrameSlotState)
  (d : DormantComp)
  : FrameSlotState * option Handle * DormantComp * SpawnSlotStatus :=
  if fs_active s then
    (s, None, d, SpawnCapacityExhausted (fs_slot_id s))
  else if fs_max_inc s <? fs_next_inc s then
    (s, None, d, SpawnIncarnationExhausted (fs_slot_id s))
  else
    let inc := fs_next_inc s in
    let s' := mkSlot (fs_slot_id s) (S inc) (Some inc) (Some inc) (fs_max_inc s) true in
    (s', Some (mkHandle (fs_slot_id s) inc), d, SpawnOk).

Definition handle_live_for_slot (h : Handle) (s : FrameSlotState) : bool :=
  match fs_cur_inc s with
  | None => false
  | Some cur => fs_active s && (h_slot h =? fs_slot_id s) && (h_inc h =? cur)
  end.

Definition observe_slot (h : Handle) (s : FrameSlotState) : option FrameSlotState :=
  if handle_live_for_slot h s then Some s else None.

Inductive CommitPhase : Type :=
| PhasePreCommit
| PhaseCommitted
| PhaseTerminal.

Inductive CancelControlReply : Type :=
| CtrlCancelCancelled
| CtrlTooLate
| CtrlNotLive.

Definition cancel_slot_via_handle
  (h : Handle)
  (s : FrameSlotState)
  : CancelControlReply * FrameSlotState :=
  if handle_live_for_slot h s then (CtrlCancelCancelled, s)
  else (CtrlNotLive, s).

Theorem ha_incarnation_exhaustion_preserves_inputs :
  (forall s d,
     fs_active s = false ->
     fs_max_inc s < fs_next_inc s ->
     try_spawn_slot s d = (s, None, d, SpawnIncarnationExhausted (fs_slot_id s))) /\
  (forall d,
     let s0 := init_slot 0 3 in
     match try_spawn_slot s0 d with
     | (s1_a, Some h0, _, SpawnOk) =>
       let s1 := release_slot s1_a in
       match try_spawn_slot s1 d with
       | (s2_a, Some h1, _, SpawnOk) =>
         let s2 := release_slot s2_a in
         match try_spawn_slot s2 d with
         | (s3_a, Some h2, _, SpawnOk) =>
           let s3 := release_slot s3_a in
           match try_spawn_slot s3 d with
           | (s4_a, Some h3, _, SpawnOk) =>
             let s4 := release_slot s4_a in
             h_inc h0 = 0 /\ h_inc h1 = 1 /\ h_inc h2 = 2 /\ h_inc h3 = 3 /\
             try_spawn_slot s4 d = (s4, None, d, SpawnIncarnationExhausted 0)
           | _ => False
           end
         | _ => False
         end
       | _ => False
       end
     | _ => False
     end).
Proof.
  split.
  - intros s d Hact Hlt.
    unfold try_spawn_slot.
    rewrite Hact.
    assert (Hltb : (fs_max_inc s <? fs_next_inc s) = true) by (apply Nat.ltb_lt; exact Hlt).
    rewrite Hltb. reflexivity.
  - intro d. cbn. repeat split; reflexivity.
Qed.

Theorem ha_stale_incarnation_cannot_observe :
  forall h s,
    (fs_active s = false \/
     fs_cur_inc s = None \/
     h_slot h <> fs_slot_id s \/
     exists cur, fs_cur_inc s = Some cur /\ h_inc h <> cur) ->
    observe_slot h s = None /\ cancel_slot_via_handle h s = (CtrlNotLive, s).
Proof.
  intros h s Hcond.
  assert (Hdead : handle_live_for_slot h s = false).
  { unfold handle_live_for_slot.
    destruct (fs_cur_inc s) as [cur |] eqn:Hcur; [| reflexivity].
    destruct Hcond as [Hact | [Hnone | [Hslot | [cur' [Hcur' Hneq]]]]].
    - rewrite Hact. reflexivity.
    - discriminate.
    - apply Nat.eqb_neq in Hslot. rewrite Hslot, andb_false_r, andb_false_l. reflexivity.
    - inversion Hcur'; subst. apply Nat.eqb_neq in Hneq. rewrite Hneq, andb_false_r. reflexivity. }
  unfold observe_slot, cancel_slot_via_handle.
  rewrite Hdead. split; reflexivity.
Qed.

(* ================================================================= *)
(* Part 4: Scopes, Cancellation Latch, Commit Arbitration, Cleanup   *)
(* ================================================================= *)

Inductive TaskOutcome : Type :=
| OutOk (val : nat)
| OutErr (err : nat)
| OutCancelled
| OutFailed (reason : nat).

Record TaskRecord : Type := mkTask {
  tr_live : bool;
  tr_started : bool;
  tr_phase : CommitPhase;
  tr_cancel_latched : bool;
  tr_body_events : nat;
  tr_cleanup_events : nat;
  tr_outcome : option TaskOutcome;
}.

Definition task_cancel_request (t : TaskRecord) : CancelControlReply * TaskRecord :=
  if negb (tr_live t) then (CtrlNotLive, t)
  else
    match tr_phase t with
    | PhasePreCommit =>
        (CtrlCancelCancelled,
         mkTask (tr_live t) (tr_started t) PhasePreCommit true
           (tr_body_events t) (tr_cleanup_events t) (tr_outcome t))
    | PhaseCommitted =>
        (CtrlTooLate,
         mkTask (tr_live t) (tr_started t) PhaseCommitted true
           (tr_body_events t) (tr_cleanup_events t) (tr_outcome t))
    | PhaseTerminal =>
        (CtrlNotLive, t)
    end.

Definition run_task_checkpoint
  (t : TaskRecord)
  (ready : bool)
  (cleanup_cost : nat)
  (normal_ok_val : nat)
  : TaskRecord :=
  if negb (tr_live t) then t
  else if negb (tr_started t) then
    if tr_cancel_latched t then
      mkTask false false PhaseTerminal true 0 cleanup_cost (Some OutCancelled)
    else if ready then
      mkTask false true PhaseTerminal false (S (tr_body_events t)) 0 (Some (OutOk normal_ok_val))
    else
      mkTask true true (tr_phase t) false (S (tr_body_events t)) (tr_cleanup_events t) None
  else
    match tr_phase t with
    | PhasePreCommit =>
        if tr_cancel_latched t then
          mkTask false true PhaseTerminal true (tr_body_events t) (tr_cleanup_events t + cleanup_cost) (Some OutCancelled)
        else if ready then
          mkTask false true PhaseTerminal false (S (tr_body_events t)) (tr_cleanup_events t) (Some (OutOk normal_ok_val))
        else
          mkTask true true PhasePreCommit false (S (tr_body_events t)) (tr_cleanup_events t) None
    | PhaseCommitted =>
        mkTask false true PhaseTerminal (tr_cancel_latched t)
          (S (tr_body_events t)) (tr_cleanup_events t + cleanup_cost) (Some (OutOk normal_ok_val))
    | PhaseTerminal => t
    end.

Theorem ha_commit_cancel_arbitration :
  forall t,
    (tr_live t = true -> tr_phase t = PhasePreCommit ->
     exists t',
       task_cancel_request t = (CtrlCancelCancelled, t') /\
       tr_phase t' = PhasePreCommit /\
       tr_cancel_latched t' = true) /\
    (tr_live t = true -> tr_phase t = PhaseCommitted ->
     exists t',
       task_cancel_request t = (CtrlTooLate, t') /\
       tr_phase t' = PhaseCommitted /\
       tr_cancel_latched t' = true /\
       tr_outcome t' = tr_outcome t) /\
    ((tr_live t = false \/ tr_phase t = PhaseTerminal) ->
     task_cancel_request t = (CtrlNotLive, t)).
Proof.
  intro t.
  destruct t as [live started phase latched be ce out]; cbn.
  repeat split.
  - intros Hlive Hphase. subst. cbn. eexists; repeat split; reflexivity.
  - intros Hlive Hphase. subst. cbn. eexists; repeat split; reflexivity.
  - intros [Hdead | Hterm].
    + subst. reflexivity.
    + subst. destruct live; reflexivity.
Qed.

(* Project an accepted [scope trace](../../docs/extensions/handlers-async.md#cancellation-commit-and-all-exits)
   onto the events that determine cancellation replies and unstarted children.
   An absent target and a terminal target have the same control reply. *)
Inductive CancellationEvent :=
| RegisterChild (id : nat)
| CommitChild (id : nat)
| FinishChild (id : nat) (failed : bool)
| RequestCancel (id : nat).

Definition phase_reply phase :=
  match phase with
  | PhasePreCommit => CtrlCancelCancelled
  | PhaseCommitted => CtrlTooLate
  | PhaseTerminal => CtrlNotLive
  end.

Theorem ha_phase_reply t :
  phase_reply (if tr_live t then tr_phase t else PhaseTerminal) =
  fst (task_cancel_request t).
Proof. destruct t as [[] started [] latched be ce out]; reflexivity. Qed.

Definition set_phase (phases : nat -> CommitPhase) id phase :=
  fun i => if i =? id then phase else phases i.

Fixpoint replay_cancellations (phases : nat -> CommitPhase) (latched : bool)
    (events : list CancellationEvent) : list (nat * CancelControlReply) * list nat :=
  match events with
  | [] => ([], [])
  | RegisterChild id :: rest =>
      let phase := if latched then PhaseTerminal else PhasePreCommit in
      let '(replies, stopped) := replay_cancellations (set_phase phases id phase) latched rest in
      (replies, if latched then id :: stopped else stopped)
  | CommitChild id :: rest =>
      replay_cancellations (set_phase phases id PhaseCommitted) latched rest
  | FinishChild id failed :: rest =>
      replay_cancellations (set_phase phases id PhaseTerminal) (latched || failed) rest
  | RequestCancel id :: rest =>
      let reply := phase_reply (phases id) in
      let marked := match reply with CtrlNotLive => latched | _ => true end in
      let '(replies, stopped) := replay_cancellations phases marked rest in
      ((id, reply) :: replies, stopped)
  end.

Theorem ha_not_live_preserves_scope phases latched id rest :
  phases id = PhaseTerminal ->
  replay_cancellations phases latched (RequestCancel id :: rest) =
  let '(replies, stopped) := replay_cancellations phases latched rest in
  ((id, CtrlNotLive) :: replies, stopped).
Proof. intro H. cbn [replay_cancellations]. now rewrite H. Qed.

Theorem ha_commit_then_cancel_completes_normally :
  forall t ready cleanup_cost normal_val,
    tr_live t = true ->
    tr_started t = true ->
    tr_phase t = PhaseCommitted ->
    let '(reply, t1) := task_cancel_request t in
    let t2 := run_task_checkpoint t1 ready cleanup_cost normal_val in
    reply = CtrlTooLate /\
    tr_phase t2 = PhaseTerminal /\
    tr_outcome t2 = Some (OutOk normal_val).
Proof.
  intros [live started phase latched be ce out] ready cleanup_cost normal_val Hlive Hstarted Hphase.
  cbn in *; subst.
  repeat split; reflexivity.
Qed.

Theorem ha_precommit_cancel_never_commits_ok :
  forall t ready cleanup_cost normal_val,
    tr_live t = true ->
    tr_phase t = PhasePreCommit ->
    let '(reply, t1) := task_cancel_request t in
    let t2 := run_task_checkpoint t1 ready cleanup_cost normal_val in
    reply = CtrlCancelCancelled /\
    tr_phase t2 = PhaseTerminal /\
    tr_outcome t2 = Some OutCancelled.
Proof.
  intros [live started phase latched be ce out] ready cleanup_cost normal_val Hlive Hphase.
  cbn in *; subst.
  destruct started; cbn; repeat split; reflexivity.
Qed.

Record ScopeState : Type := mkScope {
  sc_cancel_latched : bool;
  sc_in_cleanup : bool;
  sc_children : list TaskRecord;
}.

Definition spawn_in_scope (sc : ScopeState) : option (ScopeState * TaskRecord) :=
  if sc_in_cleanup sc then None
  else
    let child := mkTask true false PhasePreCommit (sc_cancel_latched sc) 0 0 None in
    Some (mkScope (sc_cancel_latched sc) false (sc_children sc ++ [child]), child).

Theorem ha_cleanup_forbids_spawn :
  forall sc,
    sc_in_cleanup sc = true ->
    spawn_in_scope sc = None.
Proof.
  intros sc Hclean.
  unfold spawn_in_scope.
  rewrite Hclean.
  reflexivity.
Qed.

Theorem ha_spawn_after_latch_zero_effects :
  forall sc sc' child ready cleanup_cost normal_val,
    sc_cancel_latched sc = true ->
    sc_in_cleanup sc = false ->
    spawn_in_scope sc = Some (sc', child) ->
    tr_started child = false /\
    tr_cancel_latched child = true /\
    tr_body_events child = 0 /\
    let final_child := run_task_checkpoint child ready cleanup_cost normal_val in
    tr_body_events final_child = 0 /\
    tr_outcome final_child = Some OutCancelled.
Proof.
  intros sc sc' child ready cleanup_cost normal_val Hlatch Hclean Hspawn.
  unfold spawn_in_scope in Hspawn.
  rewrite Hclean, Hlatch in Hspawn.
  inversion Hspawn; subst; cbn.
  repeat split; reflexivity.
Qed.

Definition observe_child_outcome (sc : ScopeState) (out : TaskOutcome) : ScopeState :=
  match out with
  | OutOk _ => sc
  | OutErr _ => sc
  | OutCancelled => sc
  | OutFailed _ =>
      mkScope true (sc_in_cleanup sc) (map (fun c => snd (task_cancel_request c)) (sc_children sc))
  end.

Theorem ha_completed_err_preserves_siblings :
  forall sc e reason,
    observe_child_outcome sc (OutErr e) = sc /\
    sc_cancel_latched (observe_child_outcome sc (OutFailed reason)) = true /\
    (forall sib,
       In sib (sc_children sc) ->
       tr_live sib = true ->
       tr_phase sib = PhasePreCommit ->
       In (snd (task_cancel_request sib)) (sc_children (observe_child_outcome sc (OutFailed reason))) /\
       tr_cancel_latched (snd (task_cancel_request sib)) = true).
Proof.
  intros sc e reason.
  split; [reflexivity |].
  split; [reflexivity |].
  intros sib Hin Hlive Hphase.
  split.
  - cbn. apply (in_map (fun c => snd (task_cancel_request c))). exact Hin.
  - destruct (ha_commit_cancel_arbitration sib) as [Hpre _].
    destruct (Hpre Hlive Hphase) as [sib' [Heq [_ Hlat]]].
    rewrite Heq. cbn. exact Hlat.
Qed.

Theorem ha_scope_fail_preserves_committed_and_latches_precommit :
  forall sc reason,
    sc_cancel_latched (observe_child_outcome sc (OutFailed reason)) = true /\
    (forall c,
       In c (sc_children sc) ->
       tr_live c = true ->
       tr_phase c = PhaseCommitted ->
       let c' := snd (task_cancel_request c) in
       In c' (sc_children (observe_child_outcome sc (OutFailed reason))) /\
       tr_phase c' = PhaseCommitted /\
       tr_outcome c' = tr_outcome c /\
       tr_cancel_latched c' = true).
Proof.
  intros sc reason.
  split; [reflexivity |].
  intros c Hin Hlive Hphase.
  cbn.
  destruct (ha_commit_cancel_arbitration c) as [_ [Hcom _]].
  destruct (Hcom Hlive Hphase) as [c' [Heq [Hp [Hl Ho]]]].
  split.
  - apply (in_map (fun x => snd (task_cancel_request x))). exact Hin.
  - rewrite Heq. cbn. repeat split; assumption.
Qed.

Definition direct_await_step
  (caller_latched helper_ready : bool)
  (helper_work helper_dispose : nat)
  : bool * nat * nat :=
  if caller_latched then (false, 0, helper_dispose)
  else if helper_ready then (true, helper_work, 0)
  else (true, helper_work, 0).

Theorem ha_direct_await_ready_checkpoint_priority :
  forall helper_ready helper_work helper_dispose,
    direct_await_step true helper_ready helper_work helper_dispose = (false, 0, helper_dispose).
Proof.
  intros helper_ready helper_work helper_dispose.
  reflexivity.
Qed.

(* ================================================================= *)
(* Part 5: Exact Terminal Bound Equations                            *)
(* ================================================================= *)

Record TaskBoundSpec : Type := mkBoundSpec {
  b_deliver : nat;
  b_checkpoint : nat;
  b_children_terminal : list nat;
  b_collect : nat;
  b_cleanup : nat;
  b_quiesce : nat;
  b_publish : nat;
  b_normal_remaining : nat;
  b_unstarted_suffix : nat;
  b_normal_from_start : nat;
}.

Definition sum_nat (xs : list nat) : nat :=
  fold_right Nat.add 0 xs.

Definition b_decide (s : TaskBoundSpec) : nat :=
  b_deliver s + b_checkpoint s.

Definition b_tail (s : TaskBoundSpec) : nat :=
  sum_nat (b_children_terminal s) + b_collect s + b_cleanup s + b_quiesce s + b_publish s.

Definition b_cancel_suffix (s : TaskBoundSpec) : nat :=
  b_tail s.

Definition b_commit_suffix (s : TaskBoundSpec) : nat :=
  b_normal_remaining s + b_tail s.

Definition b_cancel_request (s : TaskBoundSpec) : nat :=
  b_decide s + Nat.max (b_cancel_suffix s) (Nat.max (b_commit_suffix s) (b_unstarted_suffix s)).

Definition b_terminal_min (s : TaskBoundSpec) : nat :=
  Nat.max (b_normal_from_start s) (b_cancel_request s).

Inductive ExecPathCost (s : TaskBoundSpec) : nat -> Prop :=
| EPNormal : forall c,
    c <= b_normal_from_start s ->
    ExecPathCost s c
| EPCancel : forall d u,
    d <= b_decide s ->
    u <= b_cancel_suffix s ->
    ExecPathCost s (d + u)
| EPCommit : forall d r t,
    d <= b_decide s ->
    r <= b_normal_remaining s ->
    t <= b_tail s ->
    ExecPathCost s (d + (r + t))
| EPUnstarted : forall d u,
    d <= b_decide s ->
    u <= b_unstarted_suffix s ->
    ExecPathCost s (d + u).

Definition witness_delay5_commit10_tail1 : TaskBoundSpec :=
  mkBoundSpec 3 2 [] 0 1 0 0 10 0 11.

Theorem ha_terminal_bound_sound :
  (forall s bt c,
     bt >= b_terminal_min s ->
     ExecPathCost s c ->
     c <= bt) /\
  (b_decide witness_delay5_commit10_tail1 = 5 /\
   b_commit_suffix witness_delay5_commit10_tail1 = 11 /\
   b_cancel_request witness_delay5_commit10_tail1 = 16 /\
   b_terminal_min witness_delay5_commit10_tail1 = 16 /\
   b_cancel_request witness_delay5_commit10_tail1 > Nat.max 6 11).
Proof.
  split.
  - intros s bt c Hbt Hpath.
    assert (Hnorm_le : b_normal_from_start s <= bt).
    { eapply Nat.le_trans; [apply Nat.le_max_l | exact Hbt]. }
    assert (Hcreq_le : b_cancel_request s <= bt).
    { eapply Nat.le_trans; [apply Nat.le_max_r | exact Hbt]. }
    assert (Hcsuf_le : b_decide s + b_cancel_suffix s <= bt).
    { eapply Nat.le_trans; [| exact Hcreq_le].
      unfold b_cancel_request. apply Nat.add_le_mono_l. apply Nat.le_max_l. }
    assert (Hcom_le : b_decide s + b_commit_suffix s <= bt).
    { eapply Nat.le_trans; [| exact Hcreq_le].
      unfold b_cancel_request. apply Nat.add_le_mono_l.
      eapply Nat.le_trans; [apply Nat.le_max_l | apply Nat.le_max_r]. }
    assert (Huns_le : b_decide s + b_unstarted_suffix s <= bt).
    { eapply Nat.le_trans; [| exact Hcreq_le].
      unfold b_cancel_request. apply Nat.add_le_mono_l.
      eapply Nat.le_trans; [apply Nat.le_max_r | apply Nat.le_max_r]. }
    unfold b_commit_suffix in Hcom_le.
    destruct Hpath.
    + eapply Nat.le_trans; eassumption.
    + eapply Nat.le_trans; [apply Nat.add_le_mono; eassumption | exact Hcsuf_le].
    + eapply Nat.le_trans; [apply Nat.add_le_mono; [eassumption | apply Nat.add_le_mono; eassumption] | exact Hcom_le].
    + eapply Nat.le_trans; [apply Nat.add_le_mono; eassumption | exact Huns_le].
  - unfold b_decide, b_commit_suffix, b_cancel_request, b_terminal_min, b_cancel_suffix, b_tail, sum_nat, witness_delay5_commit10_tail1.
    cbn. repeat split; apply Nat.ltb_lt; reflexivity.
Qed.

Theorem ha_masked_distance_monotonic :
  forall s1 s2,
    b_deliver s1 <= b_deliver s2 ->
    b_checkpoint s1 <= b_checkpoint s2 ->
    sum_nat (b_children_terminal s1) <= sum_nat (b_children_terminal s2) ->
    b_collect s1 <= b_collect s2 ->
    b_cleanup s1 <= b_cleanup s2 ->
    b_quiesce s1 <= b_quiesce s2 ->
    b_publish s1 <= b_publish s2 ->
    b_normal_remaining s1 <= b_normal_remaining s2 ->
    b_unstarted_suffix s1 <= b_unstarted_suffix s2 ->
    b_normal_from_start s1 <= b_normal_from_start s2 ->
    b_decide s1 <= b_decide s2 /\
    b_tail s1 <= b_tail s2 /\
    b_cancel_request s1 <= b_cancel_request s2 /\
    b_terminal_min s1 <= b_terminal_min s2.
Proof.
  intros s1 s2 Hdel Hchk Hch Hcol Hcln Hqui Hpub Hnrem Huns Hnorm.
  assert (Hdec : b_decide s1 <= b_decide s2).
  { unfold b_decide. apply Nat.add_le_mono; assumption. }
  assert (Htail : b_tail s1 <= b_tail s2).
  { unfold b_tail. repeat apply Nat.add_le_mono; assumption. }
  assert (Hcom : b_commit_suffix s1 <= b_commit_suffix s2).
  { unfold b_commit_suffix. apply Nat.add_le_mono; assumption. }
  assert (Hcreq : b_cancel_request s1 <= b_cancel_request s2).
  { unfold b_cancel_request, b_cancel_suffix.
    apply Nat.add_le_mono; [exact Hdec |].
    apply Nat.max_le_compat; [exact Htail |].
    apply Nat.max_le_compat; assumption. }
  assert (Hterm : b_terminal_min s1 <= b_terminal_min s2).
  { unfold b_terminal_min. apply Nat.max_le_compat; assumption. }
  repeat split; assumption.
Qed.

End HandlerAsyncLaws.
