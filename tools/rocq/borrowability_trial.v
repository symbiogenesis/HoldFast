(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool.
Require Import loan_semantics.
Import ListNotations LoanSemantics.

Module BorrowabilityTrial.

(* [Borrow analysis](../../docs/language/core-design.md#borrow-analysis-promotion) *)
Inductive holder := LocalHandle | CleanupHandle | Disposed.

Record handle_state := {
  handle_machine : machine_state;
  handle_owner : owner_id;
  handle_backing : backing_id;
  handle_holder : holder;
}.

Inductive action :=
| Lend (l : loan_id) (orig : origin_id) (child : place)
| CaptureCleanup (expected_backing : backing_id)
| ReadChild (l : loan_id) (child : place)
| WriteChild (l : loan_id) (child : place) (value : nat)
| EndChild (l : loan_id)
| ReadCleanup (p : place)
| RelocateCleanup (capacity : nat)
| DisposeCleanup.

Definition root (s : handle_state) : place := PRoot (handle_owner s).

Definition stable_backing (s : handle_state) : bool :=
  match lookup_owner (st_mem (handle_machine s)) (handle_owner s) with
  | Some owner =>
      match oe_val owner with
      | VContainer bid _ _ => negb (oe_borrowed owner) && Nat.eqb bid (handle_backing s)
      | _ => false
      end
  | None => false
  end.

Definition within_owner (s : handle_state) (p : place) : bool :=
  Nat.eqb (handle_owner s) (p_owner p).

Definition child_of (s : handle_state) (l : loan_id) : bool :=
  match lookup_loan (st_loans (handle_machine s)) l with
  | Some loan => within_owner s (ln_place loan)
  | None => false
  end.

Definition all_children_ended (s : handle_state) : bool :=
  forallb (fun loan => negb (within_owner s (ln_place loan))) (st_loans (handle_machine s)).

Definition set_handle (s : handle_state) (st : machine_state) (bid : backing_id)
    (at_holder : holder) : handle_state :=
  {| handle_machine := st;
     handle_owner := handle_owner s;
     handle_backing := bid;
     handle_holder := at_holder |}.

Definition kernel_step (s : handle_state) (op : step_op) (bid : backing_id)
    (at_holder : holder) : option handle_state :=
  option_map (fun st => set_handle s st bid at_holder) (exec_step (handle_machine s) op).

Definition run_step (s : handle_state) (a : action) : option handle_state :=
  if stable_backing s then
    let bid := handle_backing s in
    let h := handle_holder s in
    let step := fun op => kernel_step s op bid h in
    match h, a with
    | LocalHandle, Lend l orig child =>
        if within_owner s child then step (OpBorrow l orig None child LExclusive) else None
    | LocalHandle, CaptureCleanup expected =>
        if Nat.eqb expected bid then Some (set_handle s (handle_machine s) bid CleanupHandle)
        else None
    | Disposed, _ => None
    | _, ReadChild l child =>
        if child_of s l then step (OpRead child (Some l)) else None
    | _, WriteChild l child value =>
        if child_of s l then step (OpStableWrite child (Some l) value) else None
    | _, EndChild l =>
        if child_of s l then step (OpEndLoan l) else None
    | CleanupHandle, ReadCleanup p =>
        if all_children_ended s && within_owner s p then step (OpRead p None) else None
    | CleanupHandle, RelocateCleanup capacity =>
        if all_children_ended s then
          kernel_step s (OpUnstableWrite (root s) (UResize capacity))
            (st_next_bid (handle_machine s)) CleanupHandle
        else None
    | CleanupHandle, DisposeCleanup =>
        if all_children_ended s then kernel_step s (OpUnstableWrite (root s) UDrop) bid Disposed
        else None
    | _, _ => None
    end
  else None.

Fixpoint run (s : handle_state) (actions : list action) : option handle_state :=
  match actions with
  | [] => Some s
  | a :: remaining =>
      match run_step s a with
      | Some s' => run s' remaining
      | None => None
      end
  end.

Theorem capture_preserves_backing_and_loans : forall s expected next,
  run_step s (CaptureCleanup expected) = Some next ->
  handle_holder s = LocalHandle /\ handle_holder next = CleanupHandle /\
  handle_owner next = handle_owner s /\ handle_backing next = expected /\
  handle_backing next = handle_backing s /\ handle_machine next = handle_machine s /\
  stable_backing next = true.
Proof.
  intros [st owner bid holder] expected next H.
  unfold run_step in H.
  destruct (stable_backing _) eqn:Hstable; try discriminate.
  destruct holder; simpl in H; try discriminate.
  destruct (Nat.eqb expected bid) eqn:Hbid; try discriminate.
  inversion H; subst next.
  apply Nat.eqb_eq in Hbid. subst expected.
  repeat split. exact Hstable.
Qed.

Theorem outstanding_child_blocks_cleanup : forall s loan capacity,
  In loan (st_loans (handle_machine s)) ->
  p_owner (ln_place loan) = handle_owner s ->
  run_step s DisposeCleanup = None /\ run_step s (RelocateCleanup capacity) = None.
Proof.
  intros s loan capacity Hin Howner.
  assert (Hended : all_children_ended s = false).
  { destruct (all_children_ended s) eqn:Hended; [| reflexivity].
    unfold all_children_ended in Hended.
    rewrite forallb_forall in Hended.
    specialize (Hended loan Hin).
    unfold within_owner in Hended. rewrite Howner, Nat.eqb_refl in Hended.
    discriminate. }
  unfold run_step.
  destruct (stable_backing s), (handle_holder s); try (split; reflexivity).
  rewrite Hended. split; reflexivity.
Qed.

Theorem cleanup_consumes_authority : forall s next,
  run_step s DisposeCleanup = Some next ->
  handle_holder s = CleanupHandle /\ handle_holder next = Disposed /\
  run_step next DisposeCleanup = None.
Proof.
  intros s next H.
  unfold run_step in H.
  destruct (stable_backing s), (handle_holder s) eqn:Hholder; try discriminate.
  destruct (all_children_ended s); try discriminate.
  unfold kernel_step in H.
  destruct (exec_step (handle_machine s) (OpUnstableWrite (root s) UDrop));
    simpl in H; try discriminate.
  inversion H; subst next. repeat split.
  unfold run_step. destruct (stable_backing _); reflexivity.
Qed.

Definition initial : handle_state :=
  {| handle_machine :=
       {| st_mem :=
            [(1, {| oe_borrowed := false; oe_val := VContainer 5 2 [VScalar 3; VScalar 4] |});
             (2, {| oe_borrowed := false; oe_val := VScalar 99 |})];
          st_loans := []; st_refs := []; st_next_bid := 10 |};
     handle_owner := 1; handle_backing := 5; handle_holder := LocalHandle |}.

Definition element : place := PElem (PRoot 1) 0.
Definition other_element : place := PElem (PRoot 1) 1.
Definition outside : place := PRoot 2.
Definition lent : list action := [Lend 7 70 element].
Definition transferred : list action := lent ++ [CaptureCleanup 5].

Definition exit_actions (normal : bool) : list action :=
  (if normal then [WriteChild 7 element 8] else [ReadChild 7 element]) ++
  [EndChild 7; ReadCleanup element].

Definition read_observations (s : handle_state) : option nat * option nat * option nat :=
  let mem := st_mem (handle_machine s) in
  (read_scalar_mem mem element, read_scalar_mem mem other_element, read_scalar_mem mem outside).

Definition exit_observation (normal : bool) :=
  option_map read_observations (run initial (transferred ++ exit_actions normal)).

Definition disposal_observation (normal : bool) :=
  option_map read_observations (run initial (transferred ++ exit_actions normal ++ [DisposeCleanup])).

Example normal_exit_restores_written_value :
  exit_observation true = Some (Some 8, Some 4, Some 99) /\
  disposal_observation true = Some (None, None, Some 99).
Proof. vm_compute. split; reflexivity. Qed.

Example early_exit_restores_unmodified_value :
  exit_observation false = Some (Some 3, Some 4, Some 99) /\
  disposal_observation false = Some (None, None, Some 99).
Proof. vm_compute. split; reflexivity. Qed.

Example relocation_after_child_ends :
  option_map handle_backing
    (run initial (transferred ++ exit_actions true ++ [RelocateCleanup 3; ReadCleanup element])) = Some 10.
Proof. vm_compute. reflexivity. Qed.

Example early_cleanup_refused : run initial (transferred ++ [DisposeCleanup]) = None.
Proof. vm_compute. reflexivity. Qed.

Example early_relocation_refused : run initial (transferred ++ [RelocateCleanup 3]) = None.
Proof. vm_compute. reflexivity. Qed.

Example wrong_backing_refused : run initial (lent ++ [CaptureCleanup 6]) = None.
Proof. vm_compute. reflexivity. Qed.

Example duplicate_capture_refused : run initial (transferred ++ [CaptureCleanup 5]) = None.
Proof. vm_compute. reflexivity. Qed.

Example duplicate_cleanup_refused :
  run initial (transferred ++ exit_actions true ++ [DisposeCleanup; DisposeCleanup]) = None.
Proof. vm_compute. reflexivity. Qed.

Example cleanup_without_restoration_refused :
  run initial (transferred ++ [ReadChild 7 element; ReadCleanup element]) = None.
Proof. vm_compute. reflexivity. Qed.

Example child_use_after_restoration_refused :
  run initial (transferred ++ exit_actions true ++ [ReadChild 7 element]) = None.
Proof. vm_compute. reflexivity. Qed.

Example conflicting_child_refused :
  run initial (lent ++ [Lend 8 80 element]) = None.
Proof. vm_compute. reflexivity. Qed.

End BorrowabilityTrial.
