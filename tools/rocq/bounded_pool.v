(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.

(* Explicit bounded-pool library, quiescence gate, generation stamps, and
   checkpoint/restore hazard safety mechanization for Q25bx. *)
Module BoundedPool.

(* ================================================================= *)
(* Part 1: Fixed-Capacity Pool State, Handles, and Surviving Refs    *)
(* ================================================================= *)

Inductive SlotState : Type :=
| SlotFree (gen : nat)
| SlotLive (gen : nat) (bytes : list nat) (readers : nat) (epoch : nat)
| SlotQuarantined (gen : nat) (readers : nat).

Record Handle : Type := mkHandle {
  h_pool : nat;
  h_idx : nat;
  h_gen : nat;
}.

Record SurvivingRef : Type := mkSurvivingRef {
  sr_pool : nat;
  sr_idx : nat;
  sr_gen : nat;
  sr_epoch : nat;
}.

Record Pool : Type := mkPool {
  p_id : nat;
  p_cap : nat;
  p_epoch : nat;
  p_slots : list SlotState;
  p_refs : list SurvivingRef;
}.

Definition init_pool (pid cap : nat) : Pool :=
  mkPool pid cap 0 (repeat (SlotFree 0) cap) [].

Definition pool_wf (p : Pool) : Prop :=
  length (p_slots p) = p_cap p.

Lemma init_pool_wf : forall pid cap,
  pool_wf (init_pool pid cap).
Proof.
  intros pid cap.
  unfold pool_wf, init_pool; cbn.
  apply repeat_length.
Qed.

Definition slot_gen (s : SlotState) : nat :=
  match s with
  | SlotFree g => g
  | SlotLive g _ _ _ => g
  | SlotQuarantined g _ => g
  end.

Fixpoint update_nth {A : Type} (idx : nat) (f : A -> A) (xs : list A) : list A :=
  match xs, idx with
  | [], _ => []
  | x :: rest, 0 => f x :: rest
  | x :: rest, S k => x :: update_nth k f rest
  end.

Lemma update_nth_length : forall A idx f (xs : list A),
  length (update_nth idx f xs) = length xs.
Proof.
  intros A idx f xs.
  revert idx.
  induction xs as [| x rest IH]; intros [| k]; cbn; auto.
Qed.

Lemma nth_error_update_nth_same : forall A idx f (xs : list A) x,
  nth_error xs idx = Some x ->
  nth_error (update_nth idx f xs) idx = Some (f x).
Proof.
  intros A idx f xs.
  revert idx.
  induction xs as [| y rest IH]; intros [| k] x Hnth; cbn in *.
  - discriminate.
  - discriminate.
  - inversion Hnth; subst. reflexivity.
  - apply IH. exact Hnth.
Qed.

Lemma nth_error_update_nth_other : forall A idx1 idx2 f (xs : list A),
  idx1 <> idx2 ->
  nth_error (update_nth idx1 f xs) idx2 = nth_error xs idx2.
Proof.
  intros A idx1 idx2 f xs.
  revert idx1 idx2.
  induction xs as [| y rest IH]; intros [| k1] [| k2] Hneq; cbn in *; auto;
    try contradiction; apply IH; congruence.
Qed.

(* ================================================================= *)
(* Part 2: Allocation and Capacity Exhaustion                        *)
(* ================================================================= *)

Inductive AllocOutcome : Type :=
| AllocOk (h : Handle) (pool' : Pool)
| CapacityExhausted.

Fixpoint find_free_slot_aux (offset : nat) (slots : list SlotState) : option (nat * nat) :=
  match slots with
  | [] => None
  | SlotFree g :: _ => Some (offset, g)
  | _ :: rest => find_free_slot_aux (S offset) rest
  end.

Lemma find_free_slot_aux_none : forall offset slots,
  find_free_slot_aux offset slots = None ->
  Forall (fun s => match s with SlotFree _ => False | _ => True end) slots.
Proof.
  intros offset slots.
  revert offset.
  induction slots as [| s rest IH]; intros offset Hfind; cbn in *.
  - constructor.
  - destruct s; try discriminate.
    + constructor; [exact I | eapply IH; exact Hfind].
    + constructor; [exact I | eapply IH; exact Hfind].
Qed.

Lemma find_free_slot_aux_some : forall offset slots idx g,
  find_free_slot_aux offset slots = Some (idx, g) ->
  offset <= idx /\
  idx - offset < length slots /\
  nth_error slots (idx - offset) = Some (SlotFree g).
Proof.
  intros offset slots.
  revert offset.
  induction slots as [| s rest IH]; intros offset idx g Hfind; cbn in *.
  - discriminate.
  - destruct s as [gs | gs bs rs ep | gs rs].
    + inversion Hfind; subst.
      rewrite Nat.sub_diag.
      cbn. split; [apply Nat.le_refl | split; [apply Nat.lt_0_succ | reflexivity]].
    + specialize (IH (S offset) idx g Hfind) as [Hle [Hlt Hnth]].
      assert (Hsub : idx - offset = S (idx - S offset)).
      { rewrite Nat.sub_succ_r. destruct (idx - offset) eqn:Hd;
          [apply Nat.sub_0_le in Hd; exfalso; eapply Nat.lt_irrefl; eapply Nat.lt_le_trans; [exact Hle | exact Hd] | reflexivity]. }
      rewrite Hsub.
      cbn. split; [eapply Nat.le_trans; [apply Nat.le_succ_diag_r | exact Hle] |].
      split; [apply -> Nat.succ_lt_mono; exact Hlt | exact Hnth].
    + specialize (IH (S offset) idx g Hfind) as [Hle [Hlt Hnth]].
      assert (Hsub : idx - offset = S (idx - S offset)).
      { rewrite Nat.sub_succ_r. destruct (idx - offset) eqn:Hd;
          [apply Nat.sub_0_le in Hd; exfalso; eapply Nat.lt_irrefl; eapply Nat.lt_le_trans; [exact Hle | exact Hd] | reflexivity]. }
      rewrite Hsub.
      cbn. split; [eapply Nat.le_trans; [apply Nat.le_succ_diag_r | exact Hle] |].
      split; [apply -> Nat.succ_lt_mono; exact Hlt | exact Hnth].
Qed.

Definition alloc (p : Pool) (init_bytes : list nat) : AllocOutcome :=
  match find_free_slot_aux 0 (p_slots p) with
  | None => CapacityExhausted
  | Some (idx, g) =>
      let slots' := update_nth idx (fun _ => SlotLive g init_bytes 0 (p_epoch p)) (p_slots p) in
      AllocOk (mkHandle (p_id p) idx g)
              (mkPool (p_id p) (p_cap p) (p_epoch p) slots' (p_refs p))
  end.

Theorem alloc_returns_fresh_or_exhausted : forall p init_bytes,
  (alloc p init_bytes = CapacityExhausted /\
   Forall (fun s => match s with SlotFree _ => False | _ => True end) (p_slots p)) \/
  (exists h p',
     alloc p init_bytes = AllocOk h p' /\
     h_pool h = p_id p /\
     h_idx h < length (p_slots p) /\
     nth_error (p_slots p) (h_idx h) = Some (SlotFree (h_gen h)) /\
     nth_error (p_slots p') (h_idx h) = Some (SlotLive (h_gen h) init_bytes 0 (p_epoch p)) /\
     p_cap p' = p_cap p /\
     length (p_slots p') = length (p_slots p)).
Proof.
  intros p init_bytes.
  unfold alloc.
  destruct (find_free_slot_aux 0 (p_slots p)) as [[idx g] |] eqn:Hfind.
  - right.
    apply find_free_slot_aux_some in Hfind as [Hle [Hlt Hnth]].
    rewrite Nat.sub_0_r in Hlt, Hnth.
    eexists (mkHandle (p_id p) idx g), _.
    repeat split; cbn; auto.
    + exact (nth_error_update_nth_same _ idx (fun _ => SlotLive g init_bytes 0 (p_epoch p)) (p_slots p) (SlotFree g) Hnth).
    + apply update_nth_length.
  - left. split; [reflexivity |].
    eapply find_free_slot_aux_none. exact Hfind.
Qed.

Theorem no_double_alloc_same_slot : forall p b1 b2 h1 p1 h2 p2,
  alloc p b1 = AllocOk h1 p1 ->
  alloc p1 b2 = AllocOk h2 p2 ->
  h_idx h1 <> h_idx h2.
Proof.
  intros p b1 b2 h1 p1 h2 p2 Ha1 Ha2.
  destruct (alloc_returns_fresh_or_exhausted p b1) as [[Hc _] | [h1' [p1' [Heq1 [_ [_ [_ [Hlive1 _]]]]]]]];
    [rewrite Ha1 in Hc; discriminate |].
  rewrite Ha1 in Heq1; inversion Heq1; subst h1' p1'.
  destruct (alloc_returns_fresh_or_exhausted p1 b2) as [[Hc _] | [h2' [p2' [Heq2 [_ [_ [Hfree2 _]]]]]]];
    [rewrite Ha2 in Hc; discriminate |].
  rewrite Ha2 in Heq2; inversion Heq2; subst h2' p2'.
  intro Heq_idx.
  rewrite <- Heq_idx in Hfree2.
  rewrite Hlive1 in Hfree2.
  discriminate.
Qed.

(* ================================================================= *)
(* Part 3: Generation Checks, Quiescence Gate, and Release/Reclaim   *)
(* ================================================================= *)

Definition ref_targets_slot (pid idx : nat) (r : SurvivingRef) : bool :=
  Nat.eqb (sr_pool r) pid && Nat.eqb (sr_idx r) idx.

Definition has_surviving_ref_for_slot (pid idx : nat) (refs : list SurvivingRef) : bool :=
  existsb (ref_targets_slot pid idx) refs.

Definition slot_quiescent (p : Pool) (idx readers : nat) : bool :=
  Nat.eqb readers 0 && negb (has_surviving_ref_for_slot (p_id p) idx (p_refs p)).

Definition read_slot (p : Pool) (h : Handle) : option (list nat) :=
  if Nat.eqb (h_pool h) (p_id p) then
    match nth_error (p_slots p) (h_idx h) with
    | Some (SlotLive g bytes _ _) =>
        if Nat.eqb (h_gen h) g then Some bytes else None
    | _ => None
    end
  else None.

Definition write_slot (p : Pool) (h : Handle) (new_bytes : list nat) : option Pool :=
  if Nat.eqb (h_pool h) (p_id p) then
    match nth_error (p_slots p) (h_idx h) with
    | Some (SlotLive g _ readers ep) =>
        if Nat.eqb (h_gen h) g && slot_quiescent p (h_idx h) readers then
          let slots' := update_nth (h_idx h) (fun _ => SlotLive g new_bytes readers ep) (p_slots p) in
          Some (mkPool (p_id p) (p_cap p) (p_epoch p) slots' (p_refs p))
        else None
    | _ => None
    end
  else None.

Definition borrow_reader (p : Pool) (h : Handle) : option Pool :=
  if Nat.eqb (h_pool h) (p_id p) then
    match nth_error (p_slots p) (h_idx h) with
    | Some (SlotLive g bytes readers ep) =>
        if Nat.eqb (h_gen h) g then
          let slots' := update_nth (h_idx h) (fun _ => SlotLive g bytes (S readers) ep) (p_slots p) in
          Some (mkPool (p_id p) (p_cap p) (p_epoch p) slots' (p_refs p))
        else None
    | _ => None
    end
  else None.

Definition end_reader (p : Pool) (h : Handle) : option Pool :=
  if Nat.eqb (h_pool h) (p_id p) then
    match nth_error (p_slots p) (h_idx h) with
    | Some (SlotLive g bytes (S readers') ep) =>
        if Nat.eqb (h_gen h) g then
          let slots' := update_nth (h_idx h) (fun _ => SlotLive g bytes readers' ep) (p_slots p) in
          Some (mkPool (p_id p) (p_cap p) (p_epoch p) slots' (p_refs p))
        else None
    | Some (SlotQuarantined g (S readers')) =>
        if Nat.eqb (h_gen h) g then
          let slots' := update_nth (h_idx h) (fun _ => SlotQuarantined g readers') (p_slots p) in
          Some (mkPool (p_id p) (p_cap p) (p_epoch p) slots' (p_refs p))
        else None
    | _ => None
    end
  else None.

Definition release_slot (p : Pool) (h : Handle) : option Pool :=
  if Nat.eqb (h_pool h) (p_id p) then
    match nth_error (p_slots p) (h_idx h) with
    | Some (SlotLive g _ readers _) =>
        if Nat.eqb (h_gen h) g then
          let slots' := update_nth (h_idx h) (fun _ => SlotQuarantined g readers) (p_slots p) in
          Some (mkPool (p_id p) (p_cap p) (p_epoch p) slots' (p_refs p))
        else None
    | _ => None
    end
  else None.

Definition reclaim_slot (p : Pool) (idx : nat) : option Pool :=
  match nth_error (p_slots p) idx with
  | Some (SlotQuarantined g readers) =>
      if slot_quiescent p idx readers then
        let slots' := update_nth idx (fun _ => SlotFree (S g)) (p_slots p) in
        Some (mkPool (p_id p) (p_cap p) (p_epoch p) slots' (p_refs p))
      else None
  | _ => None
  end.

Theorem quiescence_required_for_reclaim : forall p idx p',
  reclaim_slot p idx = Some p' ->
  exists g,
    nth_error (p_slots p) idx = Some (SlotQuarantined g 0) /\
    (forall r, In r (p_refs p) -> sr_pool r = p_id p -> sr_idx r <> idx) /\
    nth_error (p_slots p') idx = Some (SlotFree (S g)).
Proof.
  intros p idx p' Hrec.
  unfold reclaim_slot in Hrec.
  destruct (nth_error (p_slots p) idx) as [s |] eqn:Hnth; [| discriminate].
  destruct s as [g | g bs rs ep | g readers]; try discriminate.
  destruct (slot_quiescent p idx readers) eqn:Hq; [| discriminate].
  inversion Hrec; subst; cbn.
  unfold slot_quiescent in Hq.
  apply Bool.andb_true_iff in Hq as [Hrd Hnoref].
  apply Nat.eqb_eq in Hrd; subst readers.
  apply Bool.negb_true_iff in Hnoref.
  exists g.
  split; [exact Hnth || reflexivity |].
  split.
  - intros r Hin Hpid Hidx.
    assert (Hex : has_surviving_ref_for_slot (p_id p) idx (p_refs p) = true).
    { unfold has_surviving_ref_for_slot.
      apply existsb_exists.
      exists r. split; [exact Hin |].
      unfold ref_targets_slot.
      apply Bool.andb_true_iff.
      split; apply Nat.eqb_eq; congruence. }
    rewrite Hex in Hnoref. discriminate.
  - exact (nth_error_update_nth_same _ idx (fun _ => SlotFree (S g)) (p_slots p) (SlotQuarantined g 0) Hnth).
Qed.

Theorem non_quiescent_reclaim_refused : forall p idx g readers,
  nth_error (p_slots p) idx = Some (SlotQuarantined g readers) ->
  (readers > 0 \/ exists r, In r (p_refs p) /\ sr_pool r = p_id p /\ sr_idx r = idx) ->
  reclaim_slot p idx = None.
Proof.
  intros p idx g readers Hnth Hbad.
  unfold reclaim_slot.
  rewrite Hnth.
  unfold slot_quiescent.
  destruct Hbad as [Hgt | [r [Hin [Hpid Hidx]]]].
  - destruct readers as [| r']; [inversion Hgt |].
    cbn. reflexivity.
  - assert (Hex : has_surviving_ref_for_slot (p_id p) idx (p_refs p) = true).
    { unfold has_surviving_ref_for_slot.
      apply existsb_exists.
      exists r. split; [exact Hin |].
      unfold ref_targets_slot.
      apply Bool.andb_true_iff.
      split; apply Nat.eqb_eq; congruence. }
    rewrite Hex, Bool.andb_false_r. reflexivity.
Qed.

Theorem stale_generation_handle_rejected : forall p h s,
  nth_error (p_slots p) (h_idx h) = Some s ->
  h_gen h <> slot_gen s ->
  read_slot p h = None /\
  (forall b, write_slot p h b = None) /\
  borrow_reader p h = None /\
  end_reader p h = None /\
  release_slot p h = None.
Proof.
  intros p h s Hnth Hneq.
  assert (Hfalse : Nat.eqb (h_gen h) (slot_gen s) = false) by (apply Nat.eqb_neq; exact Hneq).
  unfold read_slot, write_slot, borrow_reader, end_reader, release_slot.
  rewrite Hnth.
  destruct (Nat.eqb (h_pool h) (p_id p)); cbn in *.
  - destruct s as [g | g bs rs ep | g rs]; cbn in *;
      try rewrite Hfalse.
    + repeat split; auto.
    + split; [reflexivity |].
      split; [intro b; reflexivity |].
      split; [reflexivity |].
      split; [destruct rs; reflexivity |].
      reflexivity.
    + destruct rs; cbn; try rewrite Hfalse; repeat split; auto.
  - repeat split; auto.
Qed.

Theorem cross_pool_handle_rejected : forall p h,
  h_pool h <> p_id p ->
  read_slot p h = None /\
  (forall b, write_slot p h b = None) /\
  borrow_reader p h = None /\
  end_reader p h = None /\
  release_slot p h = None.
Proof.
  intros p h Hneq.
  assert (Hfalse : Nat.eqb (h_pool h) (p_id p) = false) by (apply Nat.eqb_neq; exact Hneq).
  unfold read_slot, write_slot, borrow_reader, end_reader, release_slot.
  rewrite Hfalse.
  repeat split; auto.
Qed.

(* ================================================================= *)
(* Part 4: Checkpoint/Restore Hazard & Owned-Copy Preservation       *)
(* ================================================================= *)

Definition has_hazard_ref (pid checkpoint : nat) (refs : list SurvivingRef) : bool :=
  existsb (fun r => Nat.eqb (sr_pool r) pid && Nat.leb checkpoint (sr_epoch r)) refs.

Definition slot_blocks_checkpoint (checkpoint : nat) (s : SlotState) : bool :=
  match s with
  | SlotFree _ => false
  | SlotLive _ _ readers ep => Nat.leb checkpoint ep && negb (Nat.eqb readers 0)
  | SlotQuarantined _ _ => false
  end.

Definition reclaim_slot_at_checkpoint (checkpoint : nat) (s : SlotState) : SlotState :=
  match s with
  | SlotFree g => SlotFree g
  | SlotLive g bytes readers ep =>
      if Nat.leb checkpoint ep then SlotFree (S g) else SlotLive g bytes readers ep
  | SlotQuarantined g readers => SlotQuarantined g readers
  end.

Definition restore_checkpoint (p : Pool) (checkpoint : nat) : option Pool :=
  if has_hazard_ref (p_id p) checkpoint (p_refs p) then None
  else if existsb (slot_blocks_checkpoint checkpoint) (p_slots p) then None
  else
    Some (mkPool (p_id p) (p_cap p) (p_epoch p)
            (map (reclaim_slot_at_checkpoint checkpoint) (p_slots p))
            (p_refs p)).

Theorem checkpoint_reclaim_refused_with_surviving_ref : forall p checkpoint r,
  In r (p_refs p) ->
  sr_pool r = p_id p ->
  checkpoint <= sr_epoch r ->
  restore_checkpoint p checkpoint = None.
Proof.
  intros p checkpoint r Hin Hpid Hle.
  unfold restore_checkpoint.
  assert (Hhaz : has_hazard_ref (p_id p) checkpoint (p_refs p) = true).
  { unfold has_hazard_ref.
    apply existsb_exists.
    exists r. split; [exact Hin |].
    apply Bool.andb_true_iff. split.
    - apply Nat.eqb_eq. congruence.
    - apply Nat.leb_le. exact Hle. }
  rewrite Hhaz. reflexivity.
Qed.

Theorem checkpoint_reclaim_refused_with_live_reader p checkpoint idx g bytes readers epoch :
  nth_error (p_slots p) idx = Some (SlotLive g bytes (S readers) epoch) ->
  checkpoint <= epoch ->
  restore_checkpoint p checkpoint = None.
Proof.
  intros Hslot Hepoch.
  unfold restore_checkpoint.
  destruct (has_hazard_ref (p_id p) checkpoint (p_refs p)); [reflexivity |].
  assert (Hblock : existsb (slot_blocks_checkpoint checkpoint) (p_slots p) = true).
  { apply existsb_exists.
    exists (SlotLive g bytes (S readers) epoch). split.
    - eapply nth_error_In. exact Hslot.
    - apply Nat.leb_le in Hepoch. cbn. rewrite Hepoch. reflexivity. }
  rewrite Hblock. reflexivity.
Qed.

Theorem checkpoint_reclaim_preserves_frame p checkpoint next :
  restore_checkpoint p checkpoint = Some next ->
  p_id next = p_id p /\ p_cap next = p_cap p /\
  p_epoch next = p_epoch p /\ p_refs next = p_refs p /\
  forall idx slot,
    nth_error (p_slots p) idx = Some slot ->
    nth_error (p_slots next) idx =
      Some (match slot with
            | SlotLive g bytes readers epoch =>
                if Nat.leb checkpoint epoch then SlotFree (S g)
                else SlotLive g bytes readers epoch
            | _ => slot
            end).
Proof.
  unfold restore_checkpoint.
  destruct (has_hazard_ref (p_id p) checkpoint (p_refs p)); [discriminate |].
  destruct (existsb (slot_blocks_checkpoint checkpoint) (p_slots p)); [discriminate |].
  intros Hnext. inversion Hnext; subst; clear Hnext.
  repeat split. intros idx slot Hslot.
  cbn. rewrite nth_error_map, Hslot. destruct slot; reflexivity.
Qed.

Record ArenaSystem : Type := mkSystem {
  sys_pool : Pool;
  sys_owned : list nat;
}.

Definition sys_copy_to_owned (st : ArenaSystem) (h : Handle) : option ArenaSystem :=
  match read_slot (sys_pool st) h with
  | None => None
  | Some bytes => Some (mkSystem (sys_pool st) bytes)
  end.

Definition clear_post_checkpoint_loans (checkpoint : nat) (s : SlotState) : SlotState :=
  match s with
  | SlotLive g bytes readers ep =>
      if Nat.leb checkpoint ep then SlotLive g bytes 0 ep else SlotLive g bytes readers ep
  | other => other
  end.

Definition sys_end_scratch_loans (st : ArenaSystem) (checkpoint : nat) : ArenaSystem :=
  let p := sys_pool st in
  let slots' := map (clear_post_checkpoint_loans checkpoint) (p_slots p) in
  let refs' := filter (fun r => negb (Nat.eqb (sr_pool r) (p_id p) && Nat.leb checkpoint (sr_epoch r))) (p_refs p) in
  mkSystem (mkPool (p_id p) (p_cap p) (p_epoch p) slots' refs') (sys_owned st).

Definition sys_restore_checkpoint (st : ArenaSystem) (checkpoint : nat) : option ArenaSystem :=
  match restore_checkpoint (sys_pool st) checkpoint with
  | None => None
  | Some p' => Some (mkSystem p' (sys_owned st))
  end.

Definition overwrite_free_slot (p : Pool) (idx : nat) (sentinel : list nat) : option Pool :=
  match nth_error (p_slots p) idx with
  | Some (SlotFree g) =>
      let slots' := update_nth idx (fun _ => SlotLive g sentinel 0 (p_epoch p)) (p_slots p) in
      Some (mkPool (p_id p) (p_cap p) (p_epoch p) slots' (p_refs p))
  | _ => None
  end.

Definition sys_overwrite_slot (st : ArenaSystem) (idx : nat) (sentinel : list nat) : option ArenaSystem :=
  match overwrite_free_slot (sys_pool st) idx sentinel with
  | None => None
  | Some p' => Some (mkSystem p' (sys_owned st))
  end.

Lemma filter_has_no_hazard : forall pid checkpoint refs,
  has_hazard_ref pid checkpoint
    (filter (fun r => negb (Nat.eqb (sr_pool r) pid && Nat.leb checkpoint (sr_epoch r))) refs) = false.
Proof.
  intros pid checkpoint refs.
  unfold has_hazard_ref.
  induction refs as [| r rest IH]; cbn; [reflexivity |].
  destruct (Nat.eqb (sr_pool r) pid && Nat.leb checkpoint (sr_epoch r)) eqn:Hpred; cbn.
  - exact IH.
  - rewrite Hpred; cbn. exact IH.
Qed.

Lemma clear_loans_no_blocking_slot : forall checkpoint slots,
  existsb (slot_blocks_checkpoint checkpoint) (map (clear_post_checkpoint_loans checkpoint) slots) = false.
Proof.
  intros checkpoint slots.
  induction slots as [| s rest IH]; cbn; [reflexivity |].
  destruct s as [g | g bs rs ep | g rs]; cbn.
  - exact IH.
  - destruct (Nat.leb checkpoint ep) eqn:Hle; cbn.
    + rewrite Hle; cbn. exact IH.
    + rewrite Hle; cbn. exact IH.
  - exact IH.
Qed.

Theorem owned_copy_survives_reclaim_and_overwrite :
  forall st h checkpoint scratch_bytes readers ep sentinel,
    h_pool h = p_id (sys_pool st) ->
    nth_error (p_slots (sys_pool st)) (h_idx h) =
      Some (SlotLive (h_gen h) scratch_bytes readers ep) ->
    checkpoint <= ep ->
    exists st1 st3 st4,
      sys_copy_to_owned st h = Some st1 /\
      let st2 := sys_end_scratch_loans st1 checkpoint in
      sys_restore_checkpoint st2 checkpoint = Some st3 /\
      sys_overwrite_slot st3 (h_idx h) sentinel = Some st4 /\
      sys_owned st4 = scratch_bytes /\
      read_slot (sys_pool st4) h = None /\
      nth_error (p_slots (sys_pool st4)) (h_idx h) =
        Some (SlotLive (S (h_gen h)) sentinel 0 (p_epoch (sys_pool st))).
Proof.
  intros st h checkpoint scratch_bytes readers ep sentinel Hpid Hnth Hle.
  assert (Hread : read_slot (sys_pool st) h = Some scratch_bytes).
  { unfold read_slot.
    rewrite Hpid, Nat.eqb_refl, Hnth, Nat.eqb_refl.
    reflexivity. }
  exists (mkSystem (sys_pool st) scratch_bytes).
  assert (Hcp : Nat.leb checkpoint ep = true) by (apply Nat.leb_le; exact Hle).
  set (st1 := mkSystem (sys_pool st) scratch_bytes).
  set (st2 := sys_end_scratch_loans st1 checkpoint).
  assert (Hcopy : sys_copy_to_owned st h = Some st1).
  { unfold sys_copy_to_owned. rewrite Hread. reflexivity. }
  assert (Hhaz : has_hazard_ref (p_id (sys_pool st2)) checkpoint (p_refs (sys_pool st2)) = false).
  { unfold st2, sys_end_scratch_loans; cbn.
    apply filter_has_no_hazard. }
  assert (Hblk : existsb (slot_blocks_checkpoint checkpoint) (p_slots (sys_pool st2)) = false).
  { unfold st2, sys_end_scratch_loans; cbn.
    apply clear_loans_no_blocking_slot. }
  assert (Hrest : exists p3, restore_checkpoint (sys_pool st2) checkpoint = Some p3).
  { unfold restore_checkpoint. rewrite Hhaz, Hblk. eexists; reflexivity. }
  destruct Hrest as [p3 Hp3].
  assert (Hp3_slots : p_slots p3 =
    map (reclaim_slot_at_checkpoint checkpoint)
      (map (clear_post_checkpoint_loans checkpoint) (p_slots (sys_pool st)))).
  { unfold restore_checkpoint in Hp3.
    rewrite Hhaz, Hblk in Hp3.
    inversion Hp3; subst; reflexivity. }
  assert (Hp3_epoch : p_epoch p3 = p_epoch (sys_pool st)).
  { unfold restore_checkpoint in Hp3.
    rewrite Hhaz, Hblk in Hp3.
    inversion Hp3; subst; reflexivity. }
  assert (Hnth_p3 : nth_error (p_slots p3) (h_idx h) = Some (SlotFree (S (h_gen h)))).
  { rewrite Hp3_slots, !nth_error_map, Hnth; cbn.
    rewrite Hcp; cbn. rewrite Hcp; cbn. reflexivity. }
  assert (Hp3_id : p_id p3 = p_id (sys_pool st)).
  { unfold restore_checkpoint in Hp3.
    rewrite Hhaz, Hblk in Hp3.
    inversion Hp3; subst; reflexivity. }
  set (st3 := mkSystem p3 (sys_owned st2)).
  assert (Hs3 : sys_restore_checkpoint st2 checkpoint = Some st3).
  { unfold sys_restore_checkpoint. rewrite Hp3. reflexivity. }
  set (p4 := mkPool (p_id p3) (p_cap p3) (p_epoch p3)
               (update_nth (h_idx h) (fun _ => SlotLive (S (h_gen h)) sentinel 0 (p_epoch p3)) (p_slots p3))
               (p_refs p3)).
  set (st4 := mkSystem p4 (sys_owned st3)).
  exists st3, st4.
  split; [exact Hcopy |].
  split; [exact Hs3 |].
  split; [unfold sys_overwrite_slot, overwrite_free_slot, st3; cbn [sys_pool]; rewrite Hnth_p3; reflexivity |].
  split; [reflexivity |].
  split.
  - unfold read_slot, st4, p4; cbn [sys_pool p_slots p_id].
    rewrite Hp3_id, Hpid, Nat.eqb_refl.
    erewrite nth_error_update_nth_same; [| exact Hnth_p3].
    assert (Hneq : Nat.eqb (h_gen h) (S (h_gen h)) = false) by (apply Nat.eqb_neq; apply Nat.neq_succ_diag_r).
    rewrite Hneq. reflexivity.
  - unfold st4, p4; cbn [sys_pool p_slots].
    rewrite Hp3_epoch.
    exact (nth_error_update_nth_same _ (h_idx h)
      (fun _ => SlotLive (S (h_gen h)) sentinel 0 (p_epoch (sys_pool st)))
      (p_slots p3) (SlotFree (S (h_gen h))) Hnth_p3).
Qed.

(* ================================================================= *)
(* Part 5: Operational Trace Replay and Capacity Invariant           *)
(* ================================================================= *)

Inductive PoolOp : Type :=
| OpAlloc (pool_id : nat) (bytes : list nat)
| OpWrite (pool_id : nat) (h : Handle) (bytes : list nat)
| OpRead (pool_id : nat) (h : Handle)
| OpBorrowReader (pool_id : nat) (h : Handle)
| OpEndReader (pool_id : nat) (h : Handle)
| OpRelease (pool_id : nat) (h : Handle)
| OpReclaim (pool_id : nat) (idx : nat)
| OpAddSurvivingRef (pool_id : nat) (r : SurvivingRef)
| OpDropSurvivingRef (pool_id : nat) (r : SurvivingRef)
| OpCheckpoint (pool_id : nat)
| OpRestoreCheckpoint (pool_id : nat) (checkpoint : nat)
| OpCopyToOwned (pool_id : nat) (h : Handle)
| OpOverwriteScratch (pool_id : nat) (idx : nat) (sentinel : list nat).

Inductive RefusalReason : Type :=
| ErrCapacityExhausted
| ErrCrossPool
| ErrStaleGeneration
| ErrDoubleFree
| ErrNotQuiescent
| ErrRestoreHazard
| ErrInvalidSlot
| ErrNoActiveReader
| ErrInvalidEpoch
| ErrMissingReference
| ErrPoolNotFound.

Inductive StepOutcome : Type :=
| StepOk (pool' : Pool)
| StepRefused (reason : RefusalReason).

Definition check_live_handle (p : Pool) (h : Handle)
  : (nat * list nat * nat * nat) + RefusalReason :=
  if negb (Nat.eqb (h_pool h) (p_id p)) then inr ErrCrossPool
  else
    match nth_error (p_slots p) (h_idx h) with
    | None => inr ErrInvalidSlot
    | Some (SlotFree g) =>
        if Nat.eqb (h_gen h) g then inr ErrInvalidSlot else inr ErrStaleGeneration
    | Some (SlotQuarantined g _) =>
        if Nat.eqb (h_gen h) g then inr ErrInvalidSlot else inr ErrStaleGeneration
    | Some (SlotLive g bytes readers ep) =>
        if Nat.eqb (h_gen h) g then inl (g, bytes, readers, ep) else inr ErrStaleGeneration
    end.

Definition check_release_handle (p : Pool) (h : Handle)
  : (nat * nat) + RefusalReason :=
  if negb (Nat.eqb (h_pool h) (p_id p)) then inr ErrCrossPool
  else
    match nth_error (p_slots p) (h_idx h) with
    | None => inr ErrInvalidSlot
    | Some (SlotFree g) =>
        if Nat.eqb (h_gen h) g then inr ErrDoubleFree else inr ErrStaleGeneration
    | Some (SlotQuarantined g _) =>
        if Nat.eqb (h_gen h) g then inr ErrDoubleFree else inr ErrStaleGeneration
    | Some (SlotLive g _ readers _) =>
        if Nat.eqb (h_gen h) g then inl (g, readers) else inr ErrStaleGeneration
    end.

Definition same_surviving_ref (a b : SurvivingRef) : bool :=
  Nat.eqb (sr_pool a) (sr_pool b) &&
  Nat.eqb (sr_idx a) (sr_idx b) &&
  Nat.eqb (sr_gen a) (sr_gen b) &&
  Nat.eqb (sr_epoch a) (sr_epoch b).

(* Each registration is a distinct obligation even if all four fields
   coincide. A release may precede the corresponding close. *)
Fixpoint drop_one (r : SurvivingRef) (refs : list SurvivingRef) : option (list SurvivingRef) :=
  match refs with
  | [] => None
  | x :: rest =>
      if same_surviving_ref x r then Some rest
      else option_map (cons x) (drop_one r rest)
  end.

Definition step_pool (p : Pool) (op : PoolOp) : StepOutcome :=
  match op with
  | OpAlloc _ init_bytes =>
      match alloc p init_bytes with
      | CapacityExhausted => StepRefused ErrCapacityExhausted
      | AllocOk _ p' => StepOk p'
      end
  | OpWrite _ h new_bytes =>
      match check_live_handle p h with
      | inr err => StepRefused err
      | inl (g, _, readers, ep) =>
          if slot_quiescent p (h_idx h) readers then
            let slots' := update_nth (h_idx h) (fun _ => SlotLive g new_bytes readers ep) (p_slots p) in
            StepOk (mkPool (p_id p) (p_cap p) (p_epoch p) slots' (p_refs p))
          else StepRefused ErrNotQuiescent
      end
  | OpRead _ h =>
      match check_live_handle p h with
      | inr err => StepRefused err
      | inl _ => StepOk p
      end
  | OpBorrowReader _ h =>
      match check_live_handle p h with
      | inr err => StepRefused err
      | inl (g, bytes, readers, ep) =>
          let slots' := update_nth (h_idx h) (fun _ => SlotLive g bytes (S readers) ep) (p_slots p) in
          StepOk (mkPool (p_id p) (p_cap p) (p_epoch p) slots' (p_refs p))
      end
  | OpEndReader _ h =>
      match end_reader p h with
      | Some next => StepOk next
      | None =>
          if negb (Nat.eqb (h_pool h) (p_id p)) then StepRefused ErrCrossPool
          else match nth_error (p_slots p) (h_idx h) with
               | None => StepRefused ErrInvalidSlot
               | Some s =>
                   if negb (Nat.eqb (h_gen h) (slot_gen s)) then StepRefused ErrStaleGeneration
                   else match s with SlotFree _ => StepRefused ErrInvalidSlot
                         | _ => StepRefused ErrNoActiveReader end
               end
      end
  | OpRelease _ h =>
      match check_release_handle p h with
      | inr err => StepRefused err
      | inl (g, readers) =>
          let slots' := update_nth (h_idx h) (fun _ => SlotQuarantined g readers) (p_slots p) in
          StepOk (mkPool (p_id p) (p_cap p) (p_epoch p) slots' (p_refs p))
      end
  | OpReclaim _ idx =>
      match nth_error (p_slots p) idx with
      | None => StepRefused ErrInvalidSlot
      | Some (SlotFree _) => StepRefused ErrInvalidSlot
      | Some (SlotLive _ _ _ _) => StepRefused ErrNotQuiescent
      | Some (SlotQuarantined g readers) =>
          if slot_quiescent p idx readers then
            let slots' := update_nth idx (fun _ => SlotFree (S g)) (p_slots p) in
            StepOk (mkPool (p_id p) (p_cap p) (p_epoch p) slots' (p_refs p))
          else StepRefused ErrNotQuiescent
      end
  | OpAddSurvivingRef _ r =>
      match check_live_handle p (mkHandle (sr_pool r) (sr_idx r) (sr_gen r)) with
      | inr err => StepRefused err
      | inl (_, _, _, ep) =>
          if Nat.eqb (sr_epoch r) ep then
            StepOk (mkPool (p_id p) (p_cap p) (p_epoch p) (p_slots p) (r :: p_refs p))
          else StepRefused ErrInvalidEpoch
      end
  | OpDropSurvivingRef _ r =>
      if negb (Nat.eqb (sr_pool r) (p_id p)) then StepRefused ErrCrossPool
      else match drop_one r (p_refs p) with
           | None => StepRefused ErrMissingReference
           | Some refs' => StepOk (mkPool (p_id p) (p_cap p) (p_epoch p) (p_slots p) refs')
           end
  | OpCheckpoint _ =>
      StepOk (mkPool (p_id p) (p_cap p) (S (p_epoch p)) (p_slots p) (p_refs p))
  | OpRestoreCheckpoint _ checkpoint =>
      match restore_checkpoint p checkpoint with
      | None => StepRefused ErrRestoreHazard
      | Some p' => StepOk p'
      end
  | OpCopyToOwned _ h =>
      match check_live_handle p h with
      | inr err => StepRefused err
      | inl _ => StepOk p
      end
  | OpOverwriteScratch _ idx sentinel =>
      match overwrite_free_slot p idx sentinel with
      | None => StepRefused ErrInvalidSlot
      | Some p' => StepOk p'
      end
  end.

Theorem registration_has_live_origin p r next :
  step_pool p (OpAddSurvivingRef (p_id p) r) = StepOk next ->
  sr_pool r = p_id p /\ p_refs next = r :: p_refs p /\
  exists bytes readers, nth_error (p_slots p) (sr_idx r) =
    Some (SlotLive (sr_gen r) bytes readers (sr_epoch r)).
Proof.
  unfold step_pool, check_live_handle. cbn [h_pool h_idx h_gen].
  destruct (sr_pool r =? p_id p) eqn:pid; [|discriminate].
  destruct (nth_error (p_slots p) (sr_idx r)) as [[g|g bs rs ep|g rs]|]; cbn; try discriminate;
    destruct (sr_gen r =? g) eqn:gen; try discriminate.
  destruct (sr_epoch r =? ep) eqn:epoch; [|discriminate].
  intro ok. inversion ok; subst next. apply Nat.eqb_eq in pid, gen, epoch.
  split; [assumption |]. split; [reflexivity |]. exists bs, rs. now rewrite gen, epoch.
Qed.

Theorem drop_one_exact r refs remaining :
  drop_one r refs = Some remaining ->
  exists prefix suffix, refs = prefix ++ r :: suffix /\ remaining = prefix ++ suffix.
Proof.
  revert remaining. induction refs as [|x rest IH]; intros remaining ok; cbn in ok; [discriminate |].
  destruct (same_surviving_ref x r) eqn:same.
  - unfold same_surviving_ref in same. rewrite !andb_true_iff, !Nat.eqb_eq in same.
    assert (x = r) by (destruct x, r; cbn in same; intuition congruence).
    injection ok as <-. subst x. exists [], rest. auto.
  - destruct (drop_one r rest) as [tail|] eqn:drop; [|discriminate].
    injection ok as <-. destruct (IH tail eq_refl) as (pre & post & -> & ->).
    exists (x :: pre), post. auto.
Qed.

Theorem write_requires_quiescence p h data next :
  step_pool p (OpWrite (p_id p) h data) = StepOk next ->
  (exists old ep, nth_error (p_slots p) (h_idx h) = Some (SlotLive (h_gen h) old 0 ep)) /\
  has_surviving_ref_for_slot (p_id p) (h_idx h) (p_refs p) = false.
Proof.
  unfold step_pool, check_live_handle.
  destruct (negb (h_pool h =? p_id p)); [discriminate |].
  destruct (nth_error (p_slots p) (h_idx h)) as [[g|g bs rs ep|g rs]|]; try discriminate;
    destruct (h_gen h =? g) eqn:gen; try discriminate.
  destruct rs; [|discriminate]. unfold slot_quiescent. cbn.
  destruct (has_surviving_ref_for_slot _ _ _); [discriminate |].
  intro. split; [exists bs, ep; apply Nat.eqb_eq in gen; now rewrite gen |reflexivity].
Qed.

(* After cancellation the owner has released its slot. End the outstanding
   reads one at a time without granting fresh access or changing other slots. *)
Fixpoint drain_readers p h n : option Pool :=
  match n with
  | 0 => Some p
  | S rest =>
      match step_pool p (OpEndReader (p_id p) h) with
      | StepOk next => drain_readers next h rest
      | StepRefused _ => None
      end
  end.

Theorem drain_quarantined p h count :
  h_pool h = p_id p ->
  nth_error (p_slots p) (h_idx h) = Some (SlotQuarantined (h_gen h) count) ->
  exists last, drain_readers p h count = Some last /\
    p_refs last = p_refs p /\ p_id last = p_id p /\
    nth_error (p_slots last) (h_idx h) = Some (SlotQuarantined (h_gen h) 0) /\
    (forall other, other <> h_idx h -> nth_error (p_slots last) other = nth_error (p_slots p) other).
Proof.
  revert p. induction count as [|count IH]; intros p pid slot.
  - exists p. repeat split; auto.
  - set (slots := update_nth (h_idx h) (fun _ => SlotQuarantined (h_gen h) count) (p_slots p)).
    set (next := mkPool (p_id p) (p_cap p) (p_epoch p) slots (p_refs p)).
    assert (one : end_reader p h = Some next).
    { unfold end_reader. now rewrite pid, Nat.eqb_refl, slot, Nat.eqb_refl. }
    assert (target : nth_error (p_slots next) (h_idx h) = Some (SlotQuarantined (h_gen h) count)).
    { exact (nth_error_update_nth_same _ _ (fun _ => SlotQuarantined (h_gen h) count) _ _ slot). }
    destruct (IH next pid target) as (last & run & refs & id & result & frame).
    exists last. split; [cbn [drain_readers step_pool]; now rewrite one |].
    split; [exact refs |]. split; [exact id |]. split; [exact result |].
    intros other apart. rewrite frame by assumption. unfold next, slots. cbn [p_slots].
    apply nth_error_update_nth_other. congruence.
Qed.

Theorem drained_reuse p h count :
  h_pool h = p_id p ->
  nth_error (p_slots p) (h_idx h) = Some (SlotQuarantined (h_gen h) count) ->
  has_surviving_ref_for_slot (p_id p) (h_idx h) (p_refs p) = false ->
  exists last ready, drain_readers p h count = Some last /\
    reclaim_slot last (h_idx h) = Some ready /\
    nth_error (p_slots ready) (h_idx h) = Some (SlotFree (S (h_gen h))) /\
    read_slot ready h = None.
Proof.
  intros pid slot clear.
  destruct (drain_quarantined p h count pid slot) as (last & run & refs & id & result & _).
  exists last. unfold reclaim_slot. rewrite result. unfold slot_quiescent. rewrite id, refs, clear.
  eexists. split; [exact run |]. split; [reflexivity |].
  assert (free := nth_error_update_nth_same _ _ (fun _ => SlotFree (S (h_gen h))) _ _ result).
  split; [exact free |]. unfold read_slot. cbn [p_slots p_id]. now rewrite pid, Nat.eqb_refl, free.
Qed.

Theorem pool_capacity_invariant : forall p op p',
  pool_wf p ->
  step_pool p op = StepOk p' ->
  pool_wf p' /\ p_cap p' = p_cap p.
Proof.
  intros p op p' Hwf Hstep.
  unfold pool_wf in *.
  destruct op; cbn in Hstep.
  - unfold alloc in Hstep.
    destruct (find_free_slot_aux 0 (p_slots p)) as [[idx g] |]; [| discriminate].
    inversion Hstep; subst; cbn.
    split; [rewrite update_nth_length; exact Hwf | reflexivity].
  - destruct (check_live_handle p h) as [[[[g bs] rs] ep] | err]; [| discriminate].
    destruct (slot_quiescent p (h_idx h) rs); [|discriminate].
    inversion Hstep; subst; cbn.
    split; [rewrite update_nth_length; exact Hwf | reflexivity].
  - destruct (check_live_handle p h) as [[[[g bs] rs] ep] | err]; [| discriminate].
    inversion Hstep; subst; split; [exact Hwf | reflexivity].
  - destruct (check_live_handle p h) as [[[[g bs] rs] ep] | err]; [| discriminate].
    inversion Hstep; subst; cbn.
    split; [rewrite update_nth_length; exact Hwf | reflexivity].
  - unfold end_reader in Hstep.
    destruct (h_pool h =? p_id p); cbn in Hstep; [|discriminate].
    destruct (nth_error (p_slots p) (h_idx h)) as [[g|g bs [|rs] ep|g [|rs]]|];
      cbn in Hstep; try discriminate; destruct (h_gen h =? g); cbn in Hstep; try discriminate;
      inversion Hstep; subst; cbn; rewrite update_nth_length; auto.
  - destruct (check_release_handle p h) as [[g rs] | err]; [| discriminate].
    inversion Hstep; subst; cbn.
    split; [rewrite update_nth_length; exact Hwf | reflexivity].
  - destruct (nth_error (p_slots p) idx) as [[g | g bs rs ep | g rs] |]; try discriminate.
    destruct (slot_quiescent p idx rs); [| discriminate].
    inversion Hstep; subst; cbn.
    split; [rewrite update_nth_length; exact Hwf | reflexivity].
  - destruct (check_live_handle p (mkHandle (sr_pool r) (sr_idx r) (sr_gen r)))
      as [[[[g bs] rs] ep]|err]; [|discriminate].
    destruct (sr_epoch r =? ep); [|discriminate].
    inversion Hstep; subst; cbn; split; [exact Hwf | reflexivity].
  - destruct (negb (Nat.eqb (sr_pool r) (p_id p))); [discriminate |].
    destruct (drop_one r (p_refs p)); [|discriminate].
    inversion Hstep; subst; cbn; split; [exact Hwf | reflexivity].
  - inversion Hstep; subst; cbn; split; [exact Hwf | reflexivity].
  - unfold restore_checkpoint in Hstep.
    destruct (has_hazard_ref (p_id p) checkpoint (p_refs p)); [discriminate |].
    destruct (existsb (slot_blocks_checkpoint checkpoint) (p_slots p)); [discriminate |].
    inversion Hstep; subst; cbn.
    split; [rewrite length_map; exact Hwf | reflexivity].
  - destruct (check_live_handle p h) as [[[[g bs] rs] ep] | err]; [| discriminate].
    inversion Hstep; subst; split; [exact Hwf | reflexivity].
  - unfold overwrite_free_slot in Hstep.
    destruct (nth_error (p_slots p) idx) as [[g | g bs rs ep | g rs] |]; try discriminate.
    inversion Hstep; subst; cbn.
    split; [rewrite update_nth_length; exact Hwf | reflexivity].
Qed.

Record WorldState : Type := mkWorld {
  w_pools : list Pool;
  w_owned : list nat;
}.

Definition op_pool_id (op : PoolOp) : nat :=
  match op with
  | OpAlloc pid _ => pid
  | OpWrite pid _ _ => pid
  | OpRead pid _ => pid
  | OpBorrowReader pid _ => pid
  | OpEndReader pid _ => pid
  | OpRelease pid _ => pid
  | OpReclaim pid _ => pid
  | OpAddSurvivingRef pid _ => pid
  | OpDropSurvivingRef pid _ => pid
  | OpCheckpoint pid => pid
  | OpRestoreCheckpoint pid _ => pid
  | OpCopyToOwned pid _ => pid
  | OpOverwriteScratch pid _ _ => pid
  end.

Fixpoint find_pool (pid : nat) (pools : list Pool) : option Pool :=
  match pools with
  | [] => None
  | p :: rest => if Nat.eqb (p_id p) pid then Some p else find_pool pid rest
  end.

Fixpoint replace_pool (pid : nat) (p' : Pool) (pools : list Pool) : list Pool :=
  match pools with
  | [] => []
  | p :: rest =>
      if Nat.eqb (p_id p) pid then p' :: rest else p :: replace_pool pid p' rest
  end.

Lemma find_pool_wf : forall pid pools p,
  Forall pool_wf pools ->
  find_pool pid pools = Some p ->
  pool_wf p.
Proof.
  intros pid pools p Hforall.
  induction Hforall as [| hd tl Hhd Htl IH]; cbn; [discriminate |].
  destruct (Nat.eqb (p_id hd) pid).
  - intro Heq; inversion Heq; subst; exact Hhd.
  - exact IH.
Qed.

Lemma replace_pool_wf : forall pid p' pools,
  Forall pool_wf pools ->
  pool_wf p' ->
  Forall pool_wf (replace_pool pid p' pools).
Proof.
  intros pid p' pools Hforall Hp'.
  induction Hforall as [| hd tl Hhd Htl IH]; cbn; [constructor |].
  destruct (Nat.eqb (p_id hd) pid).
  - constructor; [exact Hp' | exact Htl].
  - constructor; [exact Hhd | exact IH].
Qed.

Inductive TraceOutcome : Type :=
| TraceAccepted (world' : WorldState)
| TraceRefused (reason : RefusalReason).

Definition step_world (w : WorldState) (op : PoolOp) : TraceOutcome :=
  let pid := op_pool_id op in
  match find_pool pid (w_pools w) with
  | None => TraceRefused ErrPoolNotFound
  | Some p =>
      match op with
      | OpCopyToOwned _ h =>
          match check_live_handle p h with
          | inr err => TraceRefused err
          | inl (_, bytes, _, _) => TraceAccepted (mkWorld (w_pools w) bytes)
          end
      | _ =>
          match step_pool p op with
          | StepRefused err => TraceRefused err
          | StepOk p' => TraceAccepted (mkWorld (replace_pool pid p' (w_pools w)) (w_owned w))
          end
      end
  end.

Fixpoint eval_trace (w : WorldState) (ops : list PoolOp) : TraceOutcome :=
  match ops with
  | [] => TraceAccepted w
  | op :: rest =>
      match step_world w op with
      | TraceRefused err => TraceRefused err
      | TraceAccepted w' => eval_trace w' rest
      end
  end.

Lemma step_world_capacity_invariant : forall w op w',
  Forall pool_wf (w_pools w) ->
  step_world w op = TraceAccepted w' ->
  Forall pool_wf (w_pools w').
Proof.
  intros w op w' Hwf Hstep.
  unfold step_world in Hstep.
  destruct (find_pool (op_pool_id op) (w_pools w)) as [p |] eqn:Hfind; [| discriminate].
  pose proof (find_pool_wf (op_pool_id op) (w_pools w) p Hwf Hfind) as Hpwf.
  destruct op;
    try (destruct (step_pool p _) as [p' | err] eqn:Hsp; [| discriminate];
         inversion Hstep; subst; cbn;
         apply replace_pool_wf; [exact Hwf |];
         eapply (proj1 (pool_capacity_invariant p _ p' Hpwf Hsp))).
  destruct (check_live_handle p h) as [[[[g bs] rs] ep] | err]; [| discriminate].
  inversion Hstep; subst; cbn. exact Hwf.
Qed.

Theorem eval_trace_capacity_invariant : forall ops w w',
  Forall pool_wf (w_pools w) ->
  eval_trace w ops = TraceAccepted w' ->
  Forall pool_wf (w_pools w').
Proof.
  induction ops as [| op rest IH]; intros w w' Hwf Heval; cbn in *.
  - inversion Heval; subst; exact Hwf.
  - destruct (step_world w op) as [w1 | err] eqn:Hstep; [| discriminate].
    eapply IH; [| exact Heval].
    eapply step_world_capacity_invariant; eassumption.
Qed.

(* Charge whole slots until reclamation and the entire reservation throughout
   the [pool trial](../../docs/language/first-release.md#bounded-pool-accounting). *)
Record Usage := mkUsage {
  live_payload : nat;
  pool_payload : nat;
  occupied_backing : nat;
  quarantined_backing : nat
}.

Definition peak (a b : Usage) :=
  mkUsage (Nat.max (live_payload a) (live_payload b))
    (Nat.max (pool_payload a) (pool_payload b))
    (Nat.max (occupied_backing a) (occupied_backing b))
    (Nat.max (quarantined_backing a) (quarantined_backing b)).

Fixpoint reservation (pools : list Pool) (widths : list nat) (owned : nat) : nat * nat * nat :=
  match pools, widths with
  | p :: ps, width :: ws =>
      let '(bytes, metadata, total) := reservation ps ws owned in
      let storage := p_cap p * width in
      let tables := 32 + p_cap p * 40 + p_cap p * 32 in
      (bytes + storage, metadata + tables, total + storage + tables)
  | _, _ => (0, 0, owned)
  end.

Definition is_free (s : SlotState) := match s with SlotFree _ => true | _ => false end.
Definition awaiting (s : SlotState) := match s with SlotQuarantined _ _ => true | _ => false end.
Definition payload (s : SlotState) := match s with SlotLive _ bs _ _ => length bs | _ => 0 end.

Fixpoint measure_pools (pools : list Pool) (widths : list nat) (owned : nat) : option Usage :=
  match pools, widths with
  | [], [] => Some (mkUsage owned 0 0 0)
  | p :: ps, width :: ws =>
      let slots := p_slots p in
      if (0 <? width) && (length slots =? p_cap p) && (length (p_refs p) <=? p_cap p)
         && forallb (fun s => payload s <=? width) slots then
        let used := p_cap p - length (filter is_free slots) in
        let retained := length (filter awaiting slots) in
        let data := fold_right Nat.add 0 (map payload slots) in
        option_map (fun u =>
          mkUsage (data + live_payload u) (data + pool_payload u)
            (used * width + occupied_backing u) (retained * width + quarantined_backing u))
          (measure_pools ps ws owned)
      else None
  | _, _ => None
  end.

Definition measure_world widths owned_capacity w :=
  if length (w_owned w) <=? owned_capacity
  then measure_pools (w_pools w) widths (length (w_owned w))
  else None.

Lemma slot_charge_bound slots width :
  forallb (fun s => payload s <=? width) slots = true ->
  fold_right Nat.add 0 (map payload slots) <= (length slots - length (filter is_free slots)) * width.
Proof.
  induction slots as [|s rest IH]; intro fits; [apply Nat.le_refl|].
  apply andb_true_iff in fits as [one tail]. apply Nat.leb_le in one. specialize (IH tail).
  assert (free : length (filter is_free rest) <= length rest).
  { clear IH one tail. induction rest as [|r rest IH]; [apply Nat.le_refl|].
    cbn [filter]. destruct (is_free r); cbn [length]; lia. }
  destruct s; cbn [filter is_free length fold_right map].
  - exact IH.
  - rewrite Nat.sub_succ_l, Nat.mul_succ_l by assumption. lia.
  - rewrite Nat.sub_succ_l, Nat.mul_succ_l by assumption. lia.
Qed.

Theorem measured_usage_bound pools widths owned u :
  measure_pools pools widths owned = Some u ->
  pool_payload u <= occupied_backing u /\
  occupied_backing u <= fst (fst (reservation pools widths owned)) /\
  live_payload u = owned + pool_payload u.
Proof.
  revert widths u. induction pools as [|p ps IH]; intros [|width ws] u measured;
    cbn [measure_pools] in measured; try discriminate.
  - inversion measured; subst. cbn. lia.
  - destruct (_ && _) eqn:fits; try discriminate.
    apply andb_true_iff in fits as [checks per_slot].
    apply andb_true_iff in checks as [checks _].
    apply andb_true_iff in checks as [_ count]. apply Nat.eqb_eq in count.
    destruct (measure_pools ps ws owned) as [v|] eqn:rest; try discriminate.
    specialize (IH ws v rest).
    inversion measured; subst. cbn [reservation].
    destruct (reservation ps ws owned) as [[backing meta] total].
    cbn [fst occupied_backing live_payload pool_payload] in *.
    pose proof (slot_charge_bound _ width per_slot) as charged. rewrite count in charged.
    assert ((p_cap p - length (filter is_free (p_slots p))) * width <= p_cap p * width).
    { apply Nat.mul_le_mono_r. lia. }
    lia.
Qed.

Fixpoint measure_trace widths owned_capacity w ops : option (Usage * Usage) :=
  match measure_world widths owned_capacity w with
  | None => None
  | Some current =>
      match ops with
      | [] => Some (current, current)
      | op :: rest =>
          match step_world w op with
          | TraceRefused _ => Some (current, current)
          | TraceAccepted next =>
              option_map (fun pair => (peak current (fst pair), snd pair))
                (measure_trace widths owned_capacity next rest)
          end
      end
  end.

Theorem measured_final_state widths owned_capacity ops w final high last :
  eval_trace w ops = TraceAccepted final ->
  measure_trace widths owned_capacity w ops = Some (high, last) ->
  measure_world widths owned_capacity final = Some last.
Proof.
  revert w high. induction ops as [|op rest IH]; intros w high result accounting;
    cbn [eval_trace] in result; cbn [measure_trace] in accounting;
    destruct (measure_world widths owned_capacity w) eqn:M; try discriminate.
  - inversion result; inversion accounting; subst. assumption.
  - destruct (step_world w op) as [next|err] eqn:E; try discriminate.
    destruct (measure_trace widths owned_capacity next rest) as [[top finish]|] eqn:N;
      try discriminate.
    inversion accounting; subst. eapply IH; eassumption.
Qed.

Definition within_usage (u high : Usage) :=
  live_payload u <= live_payload high /\
  pool_payload u <= pool_payload high /\
  occupied_backing u <= occupied_backing high /\
  quarantined_backing u <= quarantined_backing high.

Theorem measured_prefix_bound widths owned_capacity prefix rest w reached high last :
  eval_trace w prefix = TraceAccepted reached ->
  measure_trace widths owned_capacity w (prefix ++ rest) = Some (high, last) ->
  exists current, measure_world widths owned_capacity reached = Some current /\
                  within_usage current high.
Proof.
  revert w high. induction prefix as [|op prefix IH]; intros w high result accounting;
    cbn [eval_trace] in result; cbn [app] in accounting.
  - inversion result; subst. destruct rest as [|op rest]; cbn [measure_trace] in accounting;
      destruct (measure_world widths owned_capacity reached) as [u|] eqn:M; try discriminate.
    + inversion accounting; subst. eexists. split; [reflexivity|]. repeat split; apply Nat.le_refl.
    + destruct (step_world reached op) as [next|err].
      * destruct (measure_trace widths owned_capacity next rest) as [[top finish]|]; try discriminate.
        inversion accounting; subst. eexists. split; [reflexivity|]. repeat split; apply Nat.le_max_l.
      * inversion accounting; subst. eexists. split; [reflexivity|]. repeat split; apply Nat.le_refl.
  - cbn [measure_trace] in accounting.
    destruct (measure_world widths owned_capacity w) as [u|]; try discriminate.
    destruct (step_world w op) as [next|err]; try discriminate.
    destruct (measure_trace widths owned_capacity next (prefix ++ rest)) as [[top finish]|] eqn:N;
      try discriminate.
    inversion accounting; subst.
    destruct (IH next top result N) as (current & M & a & b & c & d).
    exists current. split; [assumption|].
    repeat split; (eapply Nat.le_trans; [eassumption|apply Nat.le_max_r]).
Qed.

(* ================================================================= *)
(* Part 6: Cross-Pool Isolation, Monotonic Generations, and Nesting  *)
(* ================================================================= *)

Theorem cross_pool_handle_operations_refused : forall p h bs,
  h_pool h <> p_id p ->
  read_slot p h = None /\
  write_slot p h bs = None /\
  borrow_reader p h = None /\
  end_reader p h = None /\
  release_slot p h = None.
Proof.
  intros p h bs Hneq.
  destruct (cross_pool_handle_rejected p h Hneq) as [Hr [Hw [Hb [He Hrel]]]].
  exact (conj Hr (conj (Hw bs) (conj Hb (conj He Hrel)))).
Qed.

Lemma find_pool_id : forall pid pools p,
  find_pool pid pools = Some p ->
  p_id p = pid.
Proof.
  intros pid pools p.
  induction pools as [| hd tl IH]; cbn; [discriminate |].
  destruct (Nat.eqb (p_id hd) pid) eqn:Heq.
  - intro H; inversion H; subst. apply Nat.eqb_eq. exact Heq.
  - exact IH.
Qed.

Lemma find_pool_replace_pool_other : forall pid1 pid2 p' pools,
  pid2 <> pid1 ->
  p_id p' = pid1 ->
  find_pool pid2 (replace_pool pid1 p' pools) = find_pool pid2 pools.
Proof.
  intros pid1 pid2 p' pools Hneq Hid.
  induction pools as [| hd tl IH]; cbn; [reflexivity |].
  destruct (Nat.eqb (p_id hd) pid1) eqn:Heq1; cbn.
  - apply Nat.eqb_eq in Heq1.
    assert (Hf1 : Nat.eqb (p_id p') pid2 = false) by (apply Nat.eqb_neq; congruence).
    assert (Hf2 : Nat.eqb (p_id hd) pid2 = false) by (apply Nat.eqb_neq; congruence).
    rewrite Hf1, Hf2. reflexivity.
  - destruct (Nat.eqb (p_id hd) pid2); [reflexivity | exact IH].
Qed.

Lemma step_pool_preserves_id : forall p op p',
  step_pool p op = StepOk p' ->
  p_id p' = p_id p.
Proof.
  intros p op p' Hstep.
  destruct op; cbn in Hstep.
  - unfold alloc in Hstep.
    destruct (find_free_slot_aux 0 (p_slots p)) as [[idx g] |]; [| discriminate].
    inversion Hstep; reflexivity.
  - destruct (check_live_handle p h) as [[[[g bs] rs] ep] |]; [| discriminate].
    destruct (slot_quiescent p (h_idx h) rs); [| discriminate].
    inversion Hstep; reflexivity.
  - destruct (check_live_handle p h) as [[[[g bs] rs] ep] |]; [| discriminate].
    inversion Hstep; reflexivity.
  - destruct (check_live_handle p h) as [[[[g bs] rs] ep] |]; [| discriminate].
    inversion Hstep; reflexivity.
  - unfold end_reader in Hstep.
    destruct (h_pool h =? p_id p); cbn in Hstep; [| discriminate].
    destruct (nth_error (p_slots p) (h_idx h)) as [[g|g bs [|rs] ep|g [|rs]]|];
      cbn in Hstep; try discriminate; destruct (h_gen h =? g); cbn in Hstep; try discriminate;
      inversion Hstep; reflexivity.
  - destruct (check_release_handle p h) as [[g rs] |]; [| discriminate].
    inversion Hstep; reflexivity.
  - destruct (nth_error (p_slots p) idx) as [[g|g bs rs ep|g rs]|]; try discriminate.
    destruct (slot_quiescent p idx rs); [| discriminate].
    inversion Hstep; reflexivity.
  - destruct (check_live_handle p (mkHandle (sr_pool r) (sr_idx r) (sr_gen r)))
      as [[[[g bs] rs] ep] |]; [| discriminate].
    destruct (sr_epoch r =? ep); [| discriminate].
    inversion Hstep; reflexivity.
  - destruct (negb (Nat.eqb (sr_pool r) (p_id p))); [discriminate |].
    destruct (drop_one r (p_refs p)); [| discriminate].
    inversion Hstep; reflexivity.
  - inversion Hstep; reflexivity.
  - unfold restore_checkpoint in Hstep.
    destruct (has_hazard_ref (p_id p) checkpoint (p_refs p)); [discriminate |].
    destruct (existsb (slot_blocks_checkpoint checkpoint) (p_slots p)); [discriminate |].
    inversion Hstep; reflexivity.
  - destruct (check_live_handle p h) as [[[[g bs] rs] ep] |]; [| discriminate].
    inversion Hstep; reflexivity.
  - unfold overwrite_free_slot in Hstep.
    destruct (nth_error (p_slots p) idx) as [[g|g bs rs ep|g rs]|]; try discriminate.
    inversion Hstep; reflexivity.
Qed.

Theorem step_world_preserves_other_pools : forall w op w' pid2,
  pid2 <> op_pool_id op ->
  step_world w op = TraceAccepted w' ->
  find_pool pid2 (w_pools w') = find_pool pid2 (w_pools w) /\
  (match op with OpCopyToOwned _ _ => True | _ => w_owned w' = w_owned w end).
Proof.
  intros w op w' pid2 Hneq Hstep.
  unfold step_world in Hstep.
  destruct (find_pool (op_pool_id op) (w_pools w)) as [p |] eqn:Hfind; [| discriminate].
  pose proof (find_pool_id (op_pool_id op) (w_pools w) p Hfind) as Hpid.
  destruct op;
    try (destruct (step_pool p _) as [p' | err] eqn:Hsp; [| discriminate];
         inversion Hstep; subst; cbn;
         split;
         [ apply find_pool_replace_pool_other;
           [exact Hneq | rewrite (step_pool_preserves_id p _ p' Hsp); exact Hpid]
         | reflexivity ]).
  destruct (check_live_handle p h) as [[[[g bs] rs] ep] | err]; [| discriminate].
  inversion Hstep; subst; cbn.
  split; [reflexivity | exact I].
Qed.

Lemma slot_gen_update_at_le : forall idx f (slots : list SlotState) target i s s',
  nth_error slots idx = Some target ->
  nth_error slots i = Some s ->
  nth_error (update_nth idx f slots) i = Some s' ->
  slot_gen target <= slot_gen (f target) ->
  slot_gen s <= slot_gen s'.
Proof.
  intros idx f slots target i s s' Htgt Hold Hnew Hmono.
  destruct (Nat.eq_dec idx i) as [Heq | Hneq].
  - subst i.
    rewrite Htgt in Hold. inversion Hold; subst s.
    rewrite (nth_error_update_nth_same _ idx f slots target Htgt) in Hnew.
    inversion Hnew; subst s'. exact Hmono.
  - rewrite (nth_error_update_nth_other _ idx i f slots Hneq) in Hnew.
    rewrite Hold in Hnew. inversion Hnew; subst s'. apply Nat.le_refl.
Qed.

Lemma check_live_handle_inl : forall p h g bs rs ep,
  check_live_handle p h = inl (g, bs, rs, ep) ->
  nth_error (p_slots p) (h_idx h) = Some (SlotLive g bs rs ep).
Proof.
  intros p h g bs rs ep Hchk.
  unfold check_live_handle in Hchk.
  destruct (negb (h_pool h =? p_id p)); [discriminate |].
  destruct (nth_error (p_slots p) (h_idx h)) as [[g0|g0 bs0 rs0 ep0|g0 rs0]|]; try discriminate.
  - destruct (h_gen h =? g0); discriminate.
  - destruct (h_gen h =? g0); [injection Hchk as <- <- <- <-; reflexivity | discriminate].
  - destruct (h_gen h =? g0); discriminate.
Qed.

Lemma check_release_handle_inl : forall p h g rs,
  check_release_handle p h = inl (g, rs) ->
  exists bs ep, nth_error (p_slots p) (h_idx h) = Some (SlotLive g bs rs ep).
Proof.
  intros p h g rs Hchk.
  unfold check_release_handle in Hchk.
  destruct (negb (h_pool h =? p_id p)); [discriminate |].
  destruct (nth_error (p_slots p) (h_idx h)) as [[g0|g0 bs0 rs0 ep0|g0 rs0]|]; try discriminate.
  - destruct (h_gen h =? g0); discriminate.
  - destruct (h_gen h =? g0); [injection Hchk as <- <-; exists bs0, ep0; reflexivity | discriminate].
  - destruct (h_gen h =? g0); discriminate.
Qed.

Theorem slot_generation_monotonic : forall p op p' i s s',
  step_pool p op = StepOk p' ->
  nth_error (p_slots p) i = Some s ->
  nth_error (p_slots p') i = Some s' ->
  slot_gen s <= slot_gen s'.
Proof.
  intros p op p' i s s' Hstep Hold Hnew.
  destruct op; cbn in Hstep.
  - unfold alloc in Hstep.
    destruct (find_free_slot_aux 0 (p_slots p)) as [[idx g] |] eqn:Hfind; [| discriminate].
    inversion Hstep; subst; cbn in Hnew.
    apply find_free_slot_aux_some in Hfind as [_ [_ Hnth]].
    rewrite Nat.sub_0_r in Hnth.
    eapply slot_gen_update_at_le; [exact Hnth | exact Hold | exact Hnew | cbn; apply Nat.le_refl].
  - destruct (check_live_handle p h) as [[[[g bs] rs] ep] |] eqn:Hchk; [| discriminate].
    destruct (slot_quiescent p (h_idx h) rs); [| discriminate].
    inversion Hstep; subst; cbn in Hnew.
    pose proof (check_live_handle_inl p h g bs rs ep Hchk) as Hnth.
    eapply slot_gen_update_at_le; [exact Hnth | exact Hold | exact Hnew | cbn; apply Nat.le_refl].
  - destruct (check_live_handle p h) as [[[[g bs] rs] ep] |]; [| discriminate].
    inversion Hstep; subst. rewrite Hold in Hnew; inversion Hnew; apply Nat.le_refl.
  - destruct (check_live_handle p h) as [[[[g bs] rs] ep] |] eqn:Hchk; [| discriminate].
    inversion Hstep; subst; cbn in Hnew.
    pose proof (check_live_handle_inl p h g bs rs ep Hchk) as Hnth.
    eapply slot_gen_update_at_le; [exact Hnth | exact Hold | exact Hnew | cbn; apply Nat.le_refl].
  - unfold end_reader in Hstep.
    destruct (h_pool h =? p_id p); cbn in Hstep; [| discriminate].
    destruct (nth_error (p_slots p) (h_idx h)) as [[g|g bs [|rs] ep|g [|rs]]|] eqn:Hnth;
      cbn in Hstep; try discriminate; destruct (h_gen h =? g); cbn in Hstep; try discriminate;
      inversion Hstep; subst; cbn in Hnew;
      (eapply slot_gen_update_at_le; [exact Hnth | exact Hold | exact Hnew | cbn; apply Nat.le_refl]).
  - destruct (check_release_handle p h) as [[g rs] |] eqn:Hchk; [| discriminate].
    inversion Hstep; subst; cbn in Hnew.
    destruct (check_release_handle_inl p h g rs Hchk) as [bs [ep Hnth]].
    eapply slot_gen_update_at_le; [exact Hnth | exact Hold | exact Hnew | cbn; apply Nat.le_refl].
  - destruct (nth_error (p_slots p) idx) as [[g|g bs rs ep|g rs]|] eqn:Hnth; try discriminate.
    destruct (slot_quiescent p idx rs); [| discriminate].
    inversion Hstep; subst; cbn in Hnew.
    eapply slot_gen_update_at_le; [exact Hnth | exact Hold | exact Hnew | cbn; lia].
  - destruct (check_live_handle p (mkHandle (sr_pool r) (sr_idx r) (sr_gen r)))
      as [[[[g bs] rs] ep] |]; [| discriminate].
    destruct (sr_epoch r =? ep); [| discriminate].
    inversion Hstep; subst; cbn in Hnew. rewrite Hold in Hnew; inversion Hnew; apply Nat.le_refl.
  - destruct (negb (Nat.eqb (sr_pool r) (p_id p))); [discriminate |].
    destruct (drop_one r (p_refs p)); [| discriminate].
    inversion Hstep; subst; cbn in Hnew. rewrite Hold in Hnew; inversion Hnew; apply Nat.le_refl.
  - inversion Hstep; subst; cbn in Hnew. rewrite Hold in Hnew; inversion Hnew; apply Nat.le_refl.
  - destruct (restore_checkpoint p checkpoint) as [p1 |] eqn:Hrest; [| discriminate].
    inversion Hstep; subst p1.
    destruct (checkpoint_reclaim_preserves_frame p checkpoint p' Hrest) as [_ [_ [_ [_ Hframe]]]].
    specialize (Hframe i s Hold).
    rewrite Hframe in Hnew. inversion Hnew; subst s'.
    destruct s as [g | g bs rs ep | g rs]; cbn.
    + apply Nat.le_refl.
    + destruct (Nat.leb checkpoint ep); cbn; lia.
    + apply Nat.le_refl.
  - destruct (check_live_handle p h) as [[[[g bs] rs] ep] |]; [| discriminate].
    inversion Hstep; subst. rewrite Hold in Hnew; inversion Hnew; apply Nat.le_refl.
  - unfold overwrite_free_slot in Hstep.
    destruct (nth_error (p_slots p) idx) as [[g|g bs rs ep|g rs]|] eqn:Hnth; try discriminate.
    inversion Hstep; subst; cbn in Hnew.
    eapply slot_gen_update_at_le; [exact Hnth | exact Hold | exact Hnew | cbn; apply Nat.le_refl].
Qed.

Theorem nested_checkpoint_restore_preserves_inner_older :
  forall p cp2 p1 i g bs rs ep,
    restore_checkpoint p cp2 = Some p1 ->
    nth_error (p_slots p) i = Some (SlotLive g bs rs ep) ->
    ep < cp2 ->
    nth_error (p_slots p1) i = Some (SlotLive g bs rs ep) /\
    forall cp1 p2,
      restore_checkpoint p1 cp1 = Some p2 ->
      cp1 <= ep ->
      nth_error (p_slots p2) i = Some (SlotFree (S g)).
Proof.
  intros p cp2 p1 i g bs rs ep Hrest2 Hslot Hlt.
  destruct (checkpoint_reclaim_preserves_frame p cp2 p1 Hrest2) as [_ [_ [_ [_ Hframe1]]]].
  specialize (Hframe1 i (SlotLive g bs rs ep) Hslot).
  cbn in Hframe1.
  assert (Hfalse : Nat.leb cp2 ep = false) by (apply Nat.leb_gt; exact Hlt).
  rewrite Hfalse in Hframe1.
  split; [exact Hframe1 |].
  intros cp1 p2 Hrest1 Hle.
  destruct (checkpoint_reclaim_preserves_frame p1 cp1 p2 Hrest1) as [_ [_ [_ [_ Hframe2]]]].
  specialize (Hframe2 i (SlotLive g bs rs ep) Hframe1).
  cbn in Hframe2.
  assert (Htrue : Nat.leb cp1 ep = true) by (apply Nat.leb_le; exact Hle).
  rewrite Htrue in Hframe2.
  exact Hframe2.
Qed.

End BoundedPool.
