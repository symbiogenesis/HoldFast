(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.BinNat NArith.Nnat Lia.
Import ListNotations.

(* Five cell and interference law packages for [interior-mutability](../../docs/extensions/interior-mutability.md#qualification-cases-and-rejection-neighbors). *)
Module MutationCellLaws.

(* ================================================================= *)
(* Part 1: MUT-CELL (LocalCell, Masks, Selective Lifting, Move)      *)
(* ================================================================= *)

Inductive CellField : Type :=
| ByteField (n : nat)
| BoolField (b : bool).

Record CellRecord : Type := mkCellRecord {
  cr_val : nat;
  cr_aux : nat;
  cr_owner_id : nat;
  cr_has_owner : bool;
  cr_fields : list CellField;
}.

Inductive CellContent : Type :=
| CellEmpty
| CellFull (r : CellRecord).

Inductive CellMask : Type :=
| MaskClosed
| MaskOpen (scope : nat) (lifted : list nat).

Definition Clause : Type := nat * (CellRecord -> bool).

Record LocalCell : Type := mkLocalCell {
  lc_id : nat;
  lc_supports_empty : bool;
  lc_mask : CellMask;
  lc_content : CellContent;
}.

Record CloseDebt : Type := mkCloseDebt {
  cd_cell : nat;
  cd_scope : nat;
  cd_lifted : list nat;
}.

Fixpoint mem_nat (x : nat) (xs : list nat) : bool :=
  match xs with
  | [] => false
  | y :: ys => if Nat.eqb x y then true else mem_nat x ys
  end.

Lemma mem_nat_In : forall x xs,
  mem_nat x xs = true <-> In x xs.
Proof.
  intros x xs. induction xs as [| y ys IH]; cbn.
  - split; intro H; [discriminate | contradiction].
  - destruct (Nat.eqb x y) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst. split; intro; [left; reflexivity | reflexivity].
    + apply Nat.eqb_neq in Heq. split; intro H.
      * right. apply IH. exact H.
      * destruct H as [H | H]; [exfalso; apply Heq; symmetry; exact H | apply IH; exact H].
Qed.

Fixpoint all_clauses_hold_b (clauses : list Clause) (r : CellRecord) : bool :=
  match clauses with
  | [] => true
  | (_, p) :: rest => p r && all_clauses_hold_b rest r
  end.

Fixpoint unlifted_hold_b (clauses : list Clause) (lifted : list nat) (r : CellRecord) : bool :=
  match clauses with
  | [] => true
  | (cid, p) :: rest =>
      (if mem_nat cid lifted then true else p r) && unlifted_hold_b rest lifted r
  end.

Fixpoint lifted_hold_b (clauses : list Clause) (lifted : list nat) (r : CellRecord) : bool :=
  match clauses with
  | [] => true
  | (cid, p) :: rest =>
      (if mem_nat cid lifted then p r else true) && lifted_hold_b rest lifted r
  end.

Lemma all_clauses_split : forall clauses lifted r,
  all_clauses_hold_b clauses r = true <->
  unlifted_hold_b clauses lifted r = true /\ lifted_hold_b clauses lifted r = true.
Proof.
  intros clauses lifted r.
  induction clauses as [| [cid p] rest IH]; cbn.
  - split; [intro; split; reflexivity | intro; reflexivity].
  - destruct (mem_nat cid lifted), (p r); cbn.
    + rewrite IH; tauto.
    + split; intro H; [discriminate | destruct H as [H1 H2]; discriminate].
    + rewrite IH; tauto.
    + split; intro H; [discriminate | destruct H as [H1 H2]; discriminate].
Qed.

Definition cell_open (c : LocalCell) (scope : nat) (lifted : list nat)
  : option (LocalCell * CloseDebt) :=
  match lc_mask c, lc_content c with
  | MaskClosed, CellFull r =>
      Some (mkLocalCell (lc_id c) (lc_supports_empty c) (MaskOpen scope lifted) (CellFull r),
            mkCloseDebt (lc_id c) scope lifted)
  | _, _ => None
  end.

Definition cell_write_open (clauses : list Clause) (c : LocalCell) (r' : CellRecord)
  : option LocalCell :=
  match lc_mask c, lc_content c with
  | MaskOpen scope lifted, CellFull _ =>
      if unlifted_hold_b clauses lifted r' then
        Some (mkLocalCell (lc_id c) (lc_supports_empty c) (MaskOpen scope lifted) (CellFull r'))
      else None
  | _, _ => None
  end.

Definition cell_close (clauses : list Clause) (c : LocalCell) (debt : CloseDebt)
  : option LocalCell :=
  match lc_mask c, lc_content c with
  | MaskOpen scope lifted, CellFull r' =>
      if Nat.eqb (cd_cell debt) (lc_id c) &&
         Nat.eqb (cd_scope debt) scope &&
         (fix list_eqb (a b : list nat) : bool :=
            match a, b with
            | [], [] => true
            | x :: xs, y :: ys => Nat.eqb x y && list_eqb xs ys
            | _, _ => false
            end) (cd_lifted debt) lifted &&
         unlifted_hold_b clauses lifted r' &&
         lifted_hold_b clauses lifted r'
      then Some (mkLocalCell (lc_id c) (lc_supports_empty c) MaskClosed (CellFull r'))
      else None
  | _, _ => None
  end.

Record MoveResult : Type := mkMoveResult {
  mr_cell : LocalCell;
  mr_displaced : CellRecord;
  mr_copies_in_cell_old : nat;
  mr_copies_returned_old : nat;
  mr_copies_in_cell_new : nat;
  mr_copies_returned_new : nat;
}.

Definition cell_replace (clauses : list Clause) (c : LocalCell) (r_new : CellRecord)
  : option MoveResult :=
  match lc_mask c, lc_content c with
  | MaskClosed, CellFull r_old =>
      if all_clauses_hold_b clauses r_new then
        Some (mkMoveResult
          (mkLocalCell (lc_id c) (lc_supports_empty c) MaskClosed (CellFull r_new))
          r_old 0 1 1 0)
      else None
  | _, _ => None
  end.

Definition cell_take (c : LocalCell) : option (LocalCell * CellRecord) :=
  match lc_mask c, lc_supports_empty c, lc_content c with
  | MaskClosed, true, CellFull r =>
      Some (mkLocalCell (lc_id c) true MaskClosed CellEmpty, r)
  | _, _, _ => None
  end.

Inductive PutResult : Type :=
| PutInstalled (c' : LocalCell)
| PutOccupied (returned : CellRecord)
| PutInvalid.

Definition cell_put (clauses : list Clause) (c : LocalCell) (r_new : CellRecord) : PutResult :=
  match lc_mask c, lc_supports_empty c, lc_content c with
  | MaskClosed, true, CellEmpty =>
      if all_clauses_hold_b clauses r_new then
        PutInstalled (mkLocalCell (lc_id c) true MaskClosed (CellFull r_new))
      else PutInvalid
  | MaskClosed, true, CellFull _ => PutOccupied r_new
  | _, _, _ => PutInvalid
  end.

Theorem mut_cell_open_close_preserves_inv :
  forall clauses c scope lifted r c_open debt c_mid r' c_closed,
    lc_content c = CellFull r ->
    all_clauses_hold_b clauses r = true ->
    cell_open c scope lifted = Some (c_open, debt) ->
    cell_write_open clauses c_open r' = Some c_mid ->
    lifted_hold_b clauses lifted r' = true ->
    cell_close clauses c_mid debt = Some c_closed ->
    lc_mask c_closed = MaskClosed /\
    lc_content c_closed = CellFull r' /\
    all_clauses_hold_b clauses r' = true.
Proof.
  intros clauses [cid se m ct] scope lifted r c_open debt c_mid r' c_closed
         Hct Hall Hopen Hwrite Hlift Hclose.
  cbn in Hct. subst ct.
  unfold cell_open in Hopen. cbn in Hopen.
  destruct m; [| discriminate].
  inversion Hopen; subst; clear Hopen.
  unfold cell_write_open in Hwrite. cbn in Hwrite.
  destruct (unlifted_hold_b clauses lifted r') eqn:Hunlift; [| discriminate].
  inversion Hwrite; subst; clear Hwrite.
  unfold cell_close in Hclose. cbn in Hclose.
  rewrite Hunlift, Hlift in Hclose.
  repeat rewrite Bool.andb_true_r in Hclose.
  destruct (Nat.eqb cid cid && Nat.eqb scope scope && _) eqn:Heq; [| discriminate].
  inversion Hclose; subst; clear Hclose.
  cbn. repeat split; try reflexivity.
  apply (all_clauses_split clauses lifted r').
  split; assumption.
Qed.

Theorem mut_cell_reopen_refused :
  forall c scope lifted scope2 lifted2,
    lc_mask c = MaskOpen scope lifted ->
    cell_open c scope2 lifted2 = None.
Proof.
  intros [cid se m ct] scope lifted scope2 lifted2 Hm.
  cbn in Hm. subst m.
  unfold cell_open. cbn. reflexivity.
Qed.

Theorem mut_cell_write_open_rejects_unlifted_violation :
  forall clauses c scope lifted r',
    lc_mask c = MaskOpen scope lifted ->
    unlifted_hold_b clauses lifted r' = false ->
    cell_write_open clauses c r' = None.
Proof.
  intros clauses [cid se m ct] scope lifted r' Hm Hunlift.
  cbn in Hm. subst m.
  unfold cell_write_open. cbn.
  destruct ct as [| r]; [reflexivity |].
  rewrite Hunlift. reflexivity.
Qed.

Theorem mut_cell_close_rejects_wrong_debt_or_broken_lifted :
  forall clauses c scope lifted debt,
    lc_mask c = MaskOpen scope lifted ->
    (cd_cell debt <> lc_id c \/
     cd_scope debt <> scope \/
     exists r', lc_content c = CellFull r' /\ lifted_hold_b clauses lifted r' = false) ->
    cell_close clauses c debt = None.
Proof.
  intros clauses [cid se m ct] scope lifted debt Hm Hbad.
  cbn in Hm. subst m.
  unfold cell_close. cbn.
  destruct ct as [| r']; [reflexivity |].
  destruct Hbad as [Hcell | [Hscope | [r0 [Hct Hlift]]]].
  - cbn in Hcell.
    apply Nat.eqb_neq in Hcell. rewrite Hcell. cbn. reflexivity.
  - apply Nat.eqb_neq in Hscope. rewrite Hscope, Bool.andb_false_r. cbn. reflexivity.
  - cbn in Hct. inversion Hct; subst r0.
    rewrite Hlift, Bool.andb_false_r. reflexivity.
Qed.

Theorem mut_cell_replace_moves_once :
  forall clauses c r_old r_new res,
    lc_content c = CellFull r_old ->
    cell_replace clauses c r_new = Some res ->
    mr_displaced res = r_old /\
    lc_content (mr_cell res) = CellFull r_new /\
    all_clauses_hold_b clauses r_new = true /\
    mr_copies_in_cell_old res + mr_copies_returned_old res = 1 /\
    mr_copies_in_cell_new res + mr_copies_returned_new res = 1 /\
    mr_copies_in_cell_old res = 0 /\
    mr_copies_returned_old res = 1 /\
    mr_copies_in_cell_old res + mr_copies_returned_old res <> 2.
Proof.
  intros clauses [cid se m ct] r_old r_new res Hct Hrep.
  cbn in Hct. subst ct.
  unfold cell_replace in Hrep. cbn in Hrep.
  destruct m; [| discriminate].
  destruct (all_clauses_hold_b clauses r_new) eqn:Hall; [| discriminate].
  inversion Hrep; subst; clear Hrep.
  cbn. repeat split; try reflexivity; try assumption; lia.
Qed.

Theorem mut_cell_take_put_roundtrip :
  forall clauses c r_old r_new c_empty r_out,
    lc_supports_empty c = true ->
    lc_content c = CellFull r_old ->
    cell_take c = Some (c_empty, r_out) ->
    all_clauses_hold_b clauses r_new = true ->
    r_out = r_old /\
    lc_content c_empty = CellEmpty /\
    cell_take c_empty = None /\
    exists c_full,
      cell_put clauses c_empty r_new = PutInstalled c_full /\
      lc_content c_full = CellFull r_new /\
      cell_put clauses c_full r_old = PutOccupied r_old.
Proof.
  intros clauses [cid se m ct] r_old r_new c_empty r_out Hse Hct Htake Hnew.
  cbn in Hse, Hct. subst se ct.
  unfold cell_take in Htake. cbn in Htake.
  destruct m; [| discriminate].
  inversion Htake; subst; clear Htake.
  cbn. repeat split; try reflexivity.
  exists (mkLocalCell cid true MaskClosed (CellFull r_new)).
  unfold cell_put. cbn. rewrite Hnew.
  repeat split; reflexivity.
Qed.

(* ================================================================= *)
(* Part 2: MUT-BORROW (BorrowCell, Capacity, Sealed Guard IDs)       *)
(* ================================================================= *)

Inductive BorrowState : Type :=
| BIdle (v : CellRecord)
| BReaders (v : CellRecord) (guards : list nat)
| BWriter (v : CellRecord) (g : nat).

Record BorrowCell : Type := mkBorrowCell {
  bc_state : BorrowState;
  bc_max_readers : nat;
  bc_next_id : nat;
}.

Inductive BorrowOutcome : Type :=
| BOk (cell' : BorrowCell) (guard_opt : option nat)
| BBorrowConflict
| BCapacityExhausted
| BInvalidGuard.

Fixpoint remove_guard (g : nat) (gs : list nat) : option (list nat) :=
  match gs with
  | [] => None
  | x :: xs =>
      if Nat.eqb g x then Some xs
      else match remove_guard g xs with
           | Some xs' => Some (x :: xs')
           | None => None
           end
  end.

Lemma remove_guard_In : forall g gs gs',
  remove_guard g gs = Some gs' ->
  In g gs /\
  length gs = S (length gs') /\
  (forall y, In y gs' -> In y gs) /\
  (NoDup gs -> NoDup gs' /\ ~ In g gs').
Proof.
  intros g gs. induction gs as [| x xs IH]; intros gs' Hrem; cbn in Hrem.
  - discriminate.
  - destruct (Nat.eqb g x) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst. inversion Hrem; subst; clear Hrem.
      split; [left; reflexivity |].
      split; [reflexivity |].
      split; [intros y Hy; right; exact Hy |].
      intro Hnd. inversion Hnd; subst. split; assumption.
    + apply Nat.eqb_neq in Heq.
      destruct (remove_guard g xs) as [xs' |] eqn:Hrec; [| discriminate].
      inversion Hrem; subst; clear Hrem.
      destruct (IH xs' eq_refl) as [Hin [Hlen [Hsub Hnd]]].
      split; [right; exact Hin |].
      split; [cbn; rewrite Hlen; reflexivity |].
      split; [intros y [Hy | Hy]; [subst; left; reflexivity | right; apply Hsub; exact Hy] |].
      intro Hnd0. inversion Hnd0; subst.
      destruct (Hnd H2) as [Hnd' Hnin].
      split.
      * constructor; [intro Hx; apply H1; apply Hsub; exact Hx | exact Hnd'].
      * intros [Hgx | Hgin]; [apply Heq; symmetry; exact Hgx | contradiction].
Qed.

Definition borrow_try_read (bc : BorrowCell) : BorrowOutcome :=
  match bc_state bc with
  | BIdle v =>
      if Nat.eqb (bc_max_readers bc) 0 then BCapacityExhausted
      else
        let g := bc_next_id bc in
        BOk (mkBorrowCell (BReaders v [g]) (bc_max_readers bc) (S g)) (Some g)
  | BReaders v gs =>
      if Nat.leb (bc_max_readers bc) (length gs) then BCapacityExhausted
      else
        let g := bc_next_id bc in
        BOk (mkBorrowCell (BReaders v (g :: gs)) (bc_max_readers bc) (S g)) (Some g)
  | BWriter _ _ => BBorrowConflict
  end.

Definition borrow_try_write (bc : BorrowCell) : BorrowOutcome :=
  match bc_state bc with
  | BIdle v =>
      let g := bc_next_id bc in
      BOk (mkBorrowCell (BWriter v g) (bc_max_readers bc) (S g)) (Some g)
  | BReaders _ _ => BBorrowConflict
  | BWriter _ _ => BBorrowConflict
  end.

Definition borrow_release_read (bc : BorrowCell) (g : nat) : BorrowOutcome :=
  match bc_state bc with
  | BReaders v gs =>
      match remove_guard g gs with
      | None => BInvalidGuard
      | Some [] => BOk (mkBorrowCell (BIdle v) (bc_max_readers bc) (bc_next_id bc)) None
      | Some gs' => BOk (mkBorrowCell (BReaders v gs') (bc_max_readers bc) (bc_next_id bc)) None
      end
  | _ => BInvalidGuard
  end.

Definition borrow_release_write (clauses : list Clause) (bc : BorrowCell) (g : nat) (v' : CellRecord)
  : BorrowOutcome :=
  match bc_state bc with
  | BWriter _ g0 =>
      if Nat.eqb g g0 && all_clauses_hold_b clauses v' then
        BOk (mkBorrowCell (BIdle v') (bc_max_readers bc) (bc_next_id bc)) None
      else BInvalidGuard
  | _ => BInvalidGuard
  end.

Definition borrow_release_write_field (clauses : list Clause) (bc : BorrowCell) (g : nat)
    (aux : bool) (value : nat) : BorrowOutcome :=
  match bc_state bc with
  | BWriter old _ =>
      let next :=
        if aux then mkCellRecord (cr_val old) value (cr_owner_id old) (cr_has_owner old) (cr_fields old)
        else mkCellRecord value (cr_aux old) (cr_owner_id old) (cr_has_owner old) (cr_fields old) in
      if value <=? 255 then borrow_release_write clauses bc g next else BInvalidGuard
  | _ => BInvalidGuard
  end.

Definition fits_field (old value : CellField) : bool :=
  match old, value with
  | ByteField _, ByteField n => n <=? 255
  | BoolField _, BoolField _ => true
  | _, _ => false
  end.

Fixpoint update_field (fields : list CellField) (i : nat) (value : CellField)
    : option (list CellField) :=
  match fields, i with
  | [], _ => None
  | x :: xs, O => if fits_field x value then Some (value :: xs) else None
  | x :: xs, S j => option_map (cons x) (update_field xs j value)
  end.

Theorem mut_borrow_field_frame :
  forall fields i value after,
    update_field fields i value = Some after ->
    length after = length fields /\
    (exists old, nth_error fields i = Some old /\ fits_field old value = true) /\
    nth_error after i = Some value /\
    (forall j, j <> i -> nth_error after j = nth_error fields j).
Proof.
  induction fields as [| x xs IH]; intros [| i] value after H; cbn in H; try discriminate.
  - destruct (fits_field x value) eqn:Hfits; [| discriminate].
    inversion H; subst. split; [reflexivity |]. split.
    + exists x. auto.
    + split; [reflexivity |]. intros [| j] Hne; [contradiction | reflexivity].
  - destruct (update_field xs i value) as [ys |] eqn:Htail; [| discriminate].
    inversion H; subst. destruct (IH i value ys Htail) as [Hlen [Hfits [Hval Hframe]]].
    cbn. split; [now rewrite Hlen |]. split; [exact Hfits |]. split; [exact Hval |].
    intros [| j] Hne; [reflexivity |]. apply Hframe. lia.
Qed.

Definition borrow_observe_field (bc : BorrowCell) (g i : nat) : option CellField :=
  match bc_state bc with
  | BReaders r gs => if mem_nat g gs then nth_error (cr_fields r) i else None
  | _ => None
  end.

Definition borrow_write_field (bc : BorrowCell) (g i : nat) (value : CellField) : BorrowOutcome :=
  match bc_state bc with
  | BWriter old writer =>
      if Nat.eqb g writer then
        match update_field (cr_fields old) i value with
        | Some fields =>
            let next := mkCellRecord (cr_val old) (cr_aux old) (cr_owner_id old) (cr_has_owner old) fields in
            BOk (mkBorrowCell (BWriter next writer) (bc_max_readers bc) (bc_next_id bc)) None
        | None => BInvalidGuard
        end
      else BInvalidGuard
  | _ => BInvalidGuard
  end.

Definition borrow_close_writer (clauses : list Clause) (bc : BorrowCell) (g : nat) : BorrowOutcome :=
  match bc_state bc with
  | BWriter r _ => borrow_release_write clauses bc g r
  | _ => BInvalidGuard
  end.

Theorem mut_borrow_field_write_keeps_guard :
  forall bc g i value bc' guard,
    borrow_write_field bc g i value = BOk bc' guard ->
    guard = None /\
    exists old next, bc_state bc = BWriter old g /\ bc_state bc' = BWriter next g /\
      cr_owner_id next = cr_owner_id old /\ cr_has_owner next = cr_has_owner old /\
      nth_error (cr_fields next) i = Some value /\
      (forall j, j <> i -> nth_error (cr_fields next) j = nth_error (cr_fields old) j) /\
      borrow_try_read bc' = BBorrowConflict /\ borrow_try_write bc' = BBorrowConflict.
Proof.
  intros [st cap id] g i value bc' guard H.
  destruct st as [| | old writer]; cbn in H; try discriminate.
  destruct (g =? writer) eqn:Heq; [| discriminate]. apply Nat.eqb_eq in Heq. subst writer.
  destruct (update_field (cr_fields old) i value) as [fields |] eqn:Hu; [| discriminate].
  inversion H; subst. destruct (mut_borrow_field_frame _ _ _ _ Hu) as [_ [_ [Hval Hframe]]].
  split; [reflexivity |]. exists old.
  exists (mkCellRecord (cr_val old) (cr_aux old) (cr_owner_id old) (cr_has_owner old) fields).
  repeat split; assumption.
Qed.

Definition borrow_wf (bc : BorrowCell) : Prop :=
  match bc_state bc with
  | BIdle _ => True
  | BReaders _ gs =>
      gs <> [] /\
      length gs <= bc_max_readers bc /\
      NoDup gs /\
      (forall g, In g gs -> g < bc_next_id bc)
  | BWriter _ g => g < bc_next_id bc
  end.

Theorem mut_borrow_readers_exclude_writer :
  forall bc v gs,
    bc_state bc = BReaders v gs ->
    borrow_try_write bc = BBorrowConflict /\
    (forall v' g, bc_state bc = BWriter v' g -> False).
Proof.
  intros bc v gs Hst.
  split.
  - unfold borrow_try_write. rewrite Hst. reflexivity.
  - intros v' g Hw. rewrite Hst in Hw. discriminate.
Qed.

Theorem mut_borrow_writer_excludes_all :
  forall bc v g g_r,
    bc_state bc = BWriter v g ->
    borrow_try_read bc = BBorrowConflict /\
    borrow_try_write bc = BBorrowConflict /\
    borrow_release_read bc g_r = BInvalidGuard.
Proof.
  intros bc v g g_r Hst.
  unfold borrow_try_read, borrow_try_write, borrow_release_read.
  rewrite Hst. repeat split; reflexivity.
Qed.

Theorem mut_borrow_capacity_no_wrap :
  forall bc,
    borrow_wf bc ->
    (forall bc' g, borrow_try_read bc = BOk bc' g ->
      borrow_wf bc' /\
      match bc_state bc' with
      | BReaders _ gs' => length gs' <= bc_max_readers bc' /\ length gs' >= 1
      | _ => False
      end) /\
    (forall v gs, bc_state bc = BReaders v gs ->
      length gs >= bc_max_readers bc ->
      borrow_try_read bc = BCapacityExhausted).
Proof.
  intros [st cap nid] Hwf.
  unfold borrow_wf in Hwf. cbn in Hwf.
  split.
  - intros bc' g Hread.
    unfold borrow_try_read in Hread. cbn in Hread.
    destruct st as [v | v gs | v w].
    + destruct (Nat.eqb cap 0) eqn:Hcap; [discriminate |].
      apply Nat.eqb_neq in Hcap.
      inversion Hread; subst; clear Hread.
      cbn. repeat split.
      * discriminate.
      * lia.
      * constructor; [intro Hin; inversion Hin | constructor].
      * intros g0 [Hg0 | Hg0]; [subst; lia | contradiction].
      * lia.
      * lia.
    + destruct (Nat.leb cap (length gs)) eqn:Hfull; [discriminate |].
      apply Nat.leb_gt in Hfull.
      inversion Hread; subst; clear Hread.
      destruct Hwf as [Hne [Hlen [Hnd Hbound]]].
      cbn. repeat split.
      * discriminate.
      * lia.
      * constructor; [| exact Hnd].
        intro Hin. pose proof (Hbound nid Hin). lia.
      * intros g0 [Hg0 | Hg0]; [subst; lia | pose proof (Hbound g0 Hg0); lia].
      * lia.
      * lia.
    + discriminate.
  - intros v gs Hst Hge. cbn in Hst. subst st.
    unfold borrow_try_read. cbn.
    assert (Hleb : Nat.leb cap (length gs) = true) by (apply Nat.leb_le; cbn in Hge; lia).
    rewrite Hleb. reflexivity.
Qed.

Theorem mut_borrow_release_restores_idle :
  forall bc v g,
    bc_state bc = BReaders v [g] ->
    borrow_release_read bc g = BOk (mkBorrowCell (BIdle v) (bc_max_readers bc) (bc_next_id bc)) None /\
    (forall g_other, g_other <> g -> borrow_release_read bc g_other = BInvalidGuard).
Proof.
  intros [st cap nid] v g Hst. cbn in Hst. subst st.
  unfold borrow_release_read. cbn.
  rewrite Nat.eqb_refl.
  split; [reflexivity |].
  intros g_other Hneq.
  destruct (Nat.eqb g_other g) eqn:Heq.
  - apply Nat.eqb_eq in Heq. contradiction.
  - reflexivity.
Qed.

Lemma remove_guard_not_In : forall g gs,
  ~ In g gs -> remove_guard g gs = None.
Proof.
  intros g gs. induction gs as [| x xs IH]; intro Hnin; cbn.
  - reflexivity.
  - destruct (Nat.eqb g x) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst. exfalso. apply Hnin. left. reflexivity.
    + rewrite IH; [reflexivity | intro Hin; apply Hnin; right; exact Hin].
Qed.

Theorem mut_borrow_forged_and_double_release_rejected :
  forall clauses bc,
    (forall v gs g,
      bc_state bc = BReaders v gs ->
      ~ In g gs ->
      borrow_release_read bc g = BInvalidGuard) /\
    (forall v gs g bc',
      bc_state bc = BReaders v gs ->
      NoDup gs ->
      borrow_release_read bc g = BOk bc' None ->
      borrow_release_read bc' g = BInvalidGuard) /\
    (forall v g0 g_bad v',
      bc_state bc = BWriter v g0 ->
      g_bad <> g0 ->
      borrow_release_write clauses bc g_bad v' = BInvalidGuard).
Proof.
  intros clauses [st cap nid].
  split; [| split].
  - intros v gs g Hst Hnin. cbn in Hst. subst st.
    unfold borrow_release_read. cbn.
    rewrite (remove_guard_not_In g gs Hnin). reflexivity.
  - intros v gs g bc' Hst Hnd Hrel. cbn in Hst. subst st.
    unfold borrow_release_read in Hrel. cbn in Hrel.
    destruct (remove_guard g gs) as [gs' |] eqn:Hrem; [| discriminate].
    destruct (remove_guard_In g gs gs' Hrem) as [_ [_ [_ Hnd_fn]]].
    destruct (Hnd_fn Hnd) as [_ Hnin'].
    destruct gs' as [| x xs].
    + inversion Hrel; subst; clear Hrel.
      unfold borrow_release_read. cbn. reflexivity.
    + inversion Hrel; subst; clear Hrel.
      unfold borrow_release_read. cbn [bc_state].
      rewrite (remove_guard_not_In g (x :: xs) Hnin'). reflexivity.
  - intros v g0 g_bad v' Hst Hneq. cbn in Hst. subst st.
    unfold borrow_release_write. cbn.
    apply Nat.eqb_neq in Hneq. rewrite Hneq. cbn. reflexivity.
Qed.

(* ================================================================= *)
(* Part 3: MUT-SNAPSHOT (Historical Stability vs Current Invalidation)*)
(* ================================================================= *)

Record Snapshot : Type := mkSnapshot {
  snap_cell : nat;
  snap_event : nat;
  snap_payload : list nat;
}.

Record CurrentPacket : Type := mkCurrentPacket {
  cur_cell : nat;
  cur_event : nat;
  cur_payload : list nat;
}.

Definition snap_index_valid (s : Snapshot) (i : nat) : Prop :=
  i < length (snap_payload s).

Definition current_index_valid (cur : CurrentPacket) (i : nat) : Prop :=
  i < length (cur_payload cur).

Definition snapshot_matches_current (s : Snapshot) (cur : CurrentPacket) : Prop :=
  snap_cell s = cur_cell cur /\
  snap_event s = cur_event cur /\
  snap_payload s = cur_payload cur.

(* Each write changes the logical event, including a write of the same
   bytes. Other cells may change arbitrarily between two observations. *)
Definition PacketEdit := (nat * list nat)%type.

Definition observe_packet (p : CurrentPacket) :=
  mkSnapshot (cur_cell p) (cur_event p) (cur_payload p).

Fixpoint packet_after (p : CurrentPacket) (edits : list PacketEdit) : CurrentPacket :=
  match edits with
  | [] => p
  | (c, xs) :: rest =>
      packet_after (if Nat.eqb (cur_cell p) c
                    then mkCurrentPacket c (S (cur_event p)) xs else p) rest
  end.

Definition packet_touched (c : nat) (edits : list PacketEdit) : bool :=
  existsb (fun w => Nat.eqb c (fst w)) edits.

Theorem mut_snapshot_observe :
  forall p, snapshot_matches_current (observe_packet p) p.
Proof. intros. repeat split. Qed.

Theorem mut_snapshot_interference :
  forall edits p,
    cur_cell (packet_after p edits) = cur_cell p /\
    if packet_touched (cur_cell p) edits
    then cur_event p < cur_event (packet_after p edits)
    else packet_after p edits = p.
Proof.
  induction edits as [| [c xs] rest IH]; intros [id event bytes].
  - cbn. split; reflexivity.
  - unfold packet_touched in *. cbn.
    destruct (Nat.eqb id c) eqn:E; cbn.
    + apply Nat.eqb_eq in E. subst c.
      specialize (IH (mkCurrentPacket id (S event) xs)).
      cbn in IH. destruct IH as [Hid Hchange]. split; [exact Hid |].
      destruct (existsb (fun w : nat * list nat => Nat.eqb id (fst w)) rest).
      * exact (Nat.lt_trans _ _ _ (Nat.lt_succ_diag_r event) Hchange).
      * rewrite Hchange. cbn. lia.
    + exact (IH (mkCurrentPacket id event bytes)).
Qed.

Theorem mut_snapshot_exact_frame :
  forall p edits,
    snapshot_matches_current (observe_packet p) (packet_after p edits) <->
    packet_touched (cur_cell p) edits = false.
Proof.
  intros p edits. destruct (mut_snapshot_interference edits p) as [_ H].
  destruct (packet_touched (cur_cell p) edits).
  - split; [| discriminate]. intros [_ [E _]]. cbn in E. lia.
  - rewrite H. split; [reflexivity | intros; apply mut_snapshot_observe].
Qed.

Theorem mut_snapshot_no_revival :
  forall p before xs after,
    ~ snapshot_matches_current (observe_packet p)
        (packet_after p (before ++ (cur_cell p, xs) :: after)).
Proof.
  intros p before xs after H.
  apply mut_snapshot_exact_frame in H.
  unfold packet_touched in H. rewrite existsb_app in H.
  cbn in H. rewrite Nat.eqb_refl, Bool.orb_true_r in H. discriminate.
Qed.

Theorem mut_snapshot_transport :
  forall p edits i,
    packet_touched (cur_cell p) edits = false ->
    snap_index_valid (observe_packet p) i ->
    current_index_valid (packet_after p edits) i /\
    nth_error (cur_payload (packet_after p edits)) i =
      nth_error (snap_payload (observe_packet p)) i.
Proof.
  intros p edits i H Hi.
  destruct (mut_snapshot_interference edits p) as [_ He].
  rewrite H in He. rewrite He. split; [exact Hi | reflexivity].
Qed.

Definition copy_packet (p : CurrentPacket) (dst : list nat) : option (list nat) :=
  let xs := cur_payload p in
  if length xs <=? length dst
  then Some (xs ++ skipn (length xs) dst)
  else None.

Theorem mut_snapshot_copy :
  forall p edits dst,
    packet_touched (cur_cell p) edits = false ->
    let xs := snap_payload (observe_packet p) in
    let n := length xs in
    let result := copy_packet (packet_after p edits) dst in
    (n <= length dst ->
      exists out, result = Some out /\ length out = length dst /\
        firstn n out = xs /\ skipn n out = skipn n dst) /\
    (length dst < n -> result = None).
Proof.
  intros p edits dst H.
  destruct (mut_snapshot_interference edits p) as [_ He].
  rewrite H in He. rewrite He.
  unfold copy_packet. cbn. split.
  - intro Hfit. rewrite (proj2 (Nat.leb_le _ _) Hfit).
    eexists. split; [reflexivity |]. split.
    + rewrite app_length, skipn_length. lia.
    + split.
      * rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. apply app_nil_r.
      * rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  - intro Hshort. rewrite (proj2 (Nat.leb_gt _ _) Hshort). reflexivity.
Qed.

Theorem mut_snapshot_stable_but_current_invalidated :
  forall c e0 e1 xs0 xs1 i,
    e0 < e1 ->
    i < length xs0 ->
    length xs1 <= i ->
    let s := mkSnapshot c e0 xs0 in
    let cur' := mkCurrentPacket c e1 xs1 in
    snap_index_valid s i /\
    nth_error (snap_payload s) i <> None /\
    ~ current_index_valid cur' i /\
    nth_error (cur_payload cur') i = None /\
    ~ snapshot_matches_current s cur'.
Proof.
  intros c e0 e1 xs0 xs1 i He Hi0 Hi1 s cur'.
  unfold snap_index_valid, current_index_valid, snapshot_matches_current, s, cur'. cbn.
  repeat split.
  - exact Hi0.
  - intro Hnone. apply nth_error_None in Hnone. lia.
  - lia.
  - apply nth_error_None. exact Hi1.
  - intros [_ [Hev _]]. lia.
Qed.

(* Immutable publication in a fixed allocation. The occupied prefix is
   separate from the backing. A write can shorten the packet without
   making the unused suffix observable through its descriptor.
   [Lifecycle](../../docs/extensions/interior-mutability.md#immutable-publication-and-reclamation) *)

Record PacketStorage := mkPacketStorage {
  storage_event : nat;
  storage_length : nat;
  storage_bytes : list nat;
}.

Definition stored_packet (id : nat) (b : PacketStorage) :=
  mkCurrentPacket id (storage_event b) (firstn (storage_length b) (storage_bytes b)).

Definition bytes_valid (xs : list nat) := forallb (fun x => x <=? 255) xs.

Definition storage_valid (b : PacketStorage) :=
  storage_length b <= length (storage_bytes b) /\ bytes_valid (storage_bytes b) = true.

Definition store_payload (b : PacketStorage) (xs : list nat) : option PacketStorage :=
  if (length xs <=? length (storage_bytes b)) && bytes_valid xs
  then Some (mkPacketStorage (S (storage_event b)) (length xs)
                (xs ++ skipn (length xs) (storage_bytes b)))
  else None.

Theorem mut_storage_frame : forall b xs b',
  storage_valid b -> store_payload b xs = Some b' ->
  storage_valid b' /\
  length (storage_bytes b') = length (storage_bytes b) /\
  skipn (length xs) (storage_bytes b') = skipn (length xs) (storage_bytes b) /\
  forall id, stored_packet id b' = mkCurrentPacket id (S (storage_event b)) xs.
Proof.
  intros b xs b' [_ Hbytes] H.
  unfold store_payload in H.
  destruct ((length xs <=? length (storage_bytes b)) && bytes_valid xs) eqn:E; [|discriminate].
  apply Bool.andb_true_iff in E as [Hfit Hxs]. apply Nat.leb_le in Hfit.
  inversion H; subst. unfold storage_valid, stored_packet. cbn.
  rewrite length_app, length_skipn, skipn_app, skipn_all, firstn_app, firstn_all,
    Nat.sub_diag, firstn_O, app_nil_r. cbn.
  repeat split; try lia.
  unfold bytes_valid in *. rewrite forallb_app, Hxs. cbn.
  rewrite <- (firstn_skipn (length xs) (storage_bytes b)), forallb_app in Hbytes.
  now apply Bool.andb_true_iff in Hbytes as [_ ?].
Qed.

Inductive PacketMode :=
| PrivatePacket (writer_live : bool)
| PublishedPacket (holders : list nat).

Record PacketSlot := mkPacketSlot {
  slot_data : PacketStorage;
  slot_mode : PacketMode;
  slot_retired : list nat;
}.

Inductive PublicationAction :=
| StorePayload (xs : list nat)
| PublishPayload
| AcquirePayload (ticket : nat)
| ReleasePayload (ticket : nat)
| ReclaimPayload
| InspectPayload (reader : option nat) (event : nat) (xs : list nat).

(* Even tickets grant CPU reads. Odd tickets keep a device loan live
   without granting the CPU access. Ticket identities are local to a slot. *)
Definition packet_readable (m : PacketMode) (reader : option nat) : bool :=
  match m, reader with
  | PrivatePacket false, None => true
  | PublishedPacket holders, Some r => Nat.even r && mem_nat r holders
  | _, _ => false
  end.

Definition publication_step (s : PacketSlot) (a : PublicationAction) : option PacketSlot :=
  let b := slot_data s in
  let m := slot_mode s in
  let retired := slot_retired s in
  match a, m with
  | StorePayload xs, PrivatePacket _ =>
      option_map (fun b' => mkPacketSlot b' m retired) (store_payload b xs)
  | PublishPayload, PrivatePacket _ =>
      Some (mkPacketSlot b (PublishedPacket []) retired)
  | AcquirePayload t, PublishedPacket hs =>
      if mem_nat t hs || mem_nat t retired then None
      else Some (mkPacketSlot b (PublishedPacket (t :: hs)) retired)
  | ReleasePayload t, PublishedPacket hs =>
      if mem_nat t hs
      then Some (mkPacketSlot b (PublishedPacket (remove Nat.eq_dec t hs)) (t :: retired))
      else None
  | ReclaimPayload, PublishedPacket [] =>
      Some (mkPacketSlot b (PrivatePacket true) retired)
  | InspectPayload r event xs, _ =>
      if packet_readable m r && (storage_event b =? event)
      then if list_eq_dec Nat.eq_dec (firstn (storage_length b) (storage_bytes b)) xs
           then Some s else None
      else None
  | _, _ => None
  end.

Fixpoint publication_run (s : PacketSlot) (trace : list PublicationAction) : option PacketSlot :=
  match trace with
  | [] => Some s
  | a :: rest =>
      match publication_step s a with
      | None => None
      | Some next => publication_run next rest
      end
  end.

Fixpoint publication_edits (id : nat) (trace : list PublicationAction) : list PacketEdit :=
  match trace with
  | [] => []
  | StorePayload xs :: rest => (id, xs) :: publication_edits id rest
  | _ :: rest => publication_edits id rest
  end.

Theorem mut_publication_observation : forall s reader event xs s',
  publication_step s (InspectPayload reader event xs) = Some s' ->
  s' = s /\ packet_readable (slot_mode s) reader = true /\
  forall id, stored_packet id (slot_data s) = mkCurrentPacket id event xs.
Proof.
  intros s r event xs s' H. cbn in H.
  destruct (_ && _) eqn:E in H; [|discriminate].
  destruct (list_eq_dec _ _ _) as [Heq |] in H; [|discriminate].
  apply Bool.andb_true_iff in E as [Hr Ev]. apply Nat.eqb_eq in Ev.
  inversion H; subst s'. split; [reflexivity|]. split; [exact Hr|].
  intro id. unfold stored_packet. now rewrite Ev, Heq.
Qed.

Theorem mut_publication_replay : forall id trace s s',
  publication_run s trace = Some s' ->
  storage_valid (slot_data s) ->
  storage_valid (slot_data s') /\
  length (storage_bytes (slot_data s')) = length (storage_bytes (slot_data s)) /\
  stored_packet id (slot_data s') =
    packet_after (stored_packet id (slot_data s)) (publication_edits id trace).
Proof.
  intros id trace. induction trace as [| a rest IH]; intros s s' Hrun Hv.
  - cbn in Hrun. inversion Hrun; subst. auto.
  - cbn in Hrun. destruct (publication_step s a) as [next|] eqn:E; [|discriminate].
    destruct a as [xs| |ticket|ticket| |r event xs].
    + destruct s as [b [w|hs] retired]; cbn in E; [|discriminate].
      destruct (store_payload b xs) as [b'|] eqn:Hstore; [|discriminate].
      inversion E; subst next.
      destruct (mut_storage_frame b xs b' Hv Hstore) as [Hv' [Hlen [_ Hp]]].
      destruct (IH _ _ Hrun Hv') as [Hvalid [Hcap Hlogical]].
      cbn in *. rewrite Nat.eqb_refl. rewrite Hp in Hlogical.
      split; [assumption|]. split; [lia|assumption].
    + destruct s as [b [w|hs] retired]; cbn in E; [|discriminate].
      inversion E; subst. exact (IH _ _ Hrun Hv).
    + destruct s as [b [w|hs] retired]; cbn in E; [discriminate|].
      destruct (_ || _) in E; [discriminate|]. inversion E; subst. exact (IH _ _ Hrun Hv).
    + destruct s as [b [w|hs] retired]; cbn in E; [discriminate|].
      destruct (mem_nat ticket hs) in E; [|discriminate]. inversion E; subst. exact (IH _ _ Hrun Hv).
    + destruct s as [b [w|[|x hs]] retired]; cbn in E; try discriminate.
      inversion E; subst. exact (IH _ _ Hrun Hv).
    + apply mut_publication_observation in E as [-> _]. exact (IH _ _ Hrun Hv).
Qed.

Definition ticket_live (s : PacketSlot) (ticket : nat) : Prop :=
  match slot_mode s with
  | PublishedPacket hs => In ticket hs
  | PrivatePacket _ => False
  end.

Theorem mut_reclaim_quiescent : forall s s',
  publication_step s ReclaimPayload = Some s' <->
  slot_mode s = PublishedPacket [] /\
  s' = mkPacketSlot (slot_data s) (PrivatePacket true) (slot_retired s).
Proof.
  intros [b [w|[|x hs]] retired] s'; cbn; split; try discriminate.
  all: try (intros [H _]; discriminate).
  - intro H. inversion H. auto.
  - intros [_ ->]. reflexivity.
Qed.

Theorem mut_hold_stability : forall ticket trace s s',
  publication_run s trace = Some s' ->
  ticket_live s ticket -> ~ In (ReleasePayload ticket) trace ->
  ticket_live s' ticket /\ slot_data s' = slot_data s /\
  (forall id, publication_edits id trace = []) /\
  publication_step s' ReclaimPayload = None /\
  (forall xs, publication_step s' (StorePayload xs) = None).
Proof.
  intros t trace. induction trace as [|a rest IH]; intros [b [w|hs] retired] s' Hrun Hlive Hno;
    cbn in Hlive; try contradiction.
  - cbn in Hrun. inversion Hrun; subst s'. destruct hs; [contradiction|].
    repeat split; assumption.
  - cbn in Hno. apply Decidable.not_or in Hno as [Hne Hrest].
    cbn in Hrun. destruct (publication_step _ a) as [next|] eqn:E; [|discriminate].
    destruct a as [xs| |g|g| |r e xs]; try discriminate.
    + cbn in E. destruct (_ || _) in E; [discriminate|]. inversion E; subst next.
      apply (IH _ _ Hrun); [cbn; right; exact Hlive|exact Hrest].
    + cbn in E. destruct (mem_nat g hs) in E; [|discriminate]. inversion E; subst next.
      apply (IH _ _ Hrun); [|exact Hrest].
      cbn. apply in_in_remove; [intro; subst; contradiction|exact Hlive].
    + destruct hs; [contradiction|discriminate].
    + apply mut_publication_observation in E as [-> _].
      apply (IH _ _ Hrun); assumption.
Qed.

Lemma retired_preserved : forall t trace s s',
  publication_run s trace = Some s' -> In t (slot_retired s) -> ~ ticket_live s t ->
  In t (slot_retired s') /\ ~ ticket_live s' t.
Proof.
  intros t trace. induction trace as [|a rest IH]; intros s s' Hrun Hret Hdead.
  - cbn in Hrun. inversion Hrun; subst. auto.
  - cbn in Hrun. destruct (publication_step s a) as [next|] eqn:E; [|discriminate].
    destruct a as [xs| |g|g| |r e xs].
    + destruct s as [b [w|hs] retired]; cbn in E; [|discriminate].
      destruct (store_payload b xs) in E; [|discriminate].
      inversion E; subst. apply (IH _ _ Hrun); assumption.
    + destruct s as [b [w|hs] retired]; cbn in E; [|discriminate].
      inversion E; subst. apply (IH _ _ Hrun); [exact Hret|cbn; auto].
    + destruct s as [b [w|hs] retired]; cbn in E; [discriminate|].
      destruct (_ || _) eqn:Hbusy in E; [discriminate|].
      inversion E; subst. apply (IH _ _ Hrun); [exact Hret|].
      cbn in *. intros [Heq|Hin]; [|contradiction]. subst g.
      rewrite (proj2 (mem_nat_In _ _) Hret), Bool.orb_true_r in Hbusy. discriminate.
    + destruct s as [b [w|hs] retired]; cbn in E; [discriminate|].
      destruct (mem_nat g hs) in E; [|discriminate].
      inversion E; subst. apply (IH _ _ Hrun); [cbn; right; exact Hret|].
      cbn in *. intro H. apply in_remove in H as [Hin _]. contradiction.
    + apply mut_reclaim_quiescent in E as [_ ->]. apply (IH _ _ Hrun); [exact Hret|cbn; auto].
    + apply mut_publication_observation in E as [-> _]. apply (IH _ _ Hrun); assumption.
Qed.

Theorem mut_ticket_retirement : forall t trace s s',
  publication_run s (ReleasePayload t :: trace) = Some s' ->
  ~ ticket_live s' t /\ publication_step s' (AcquirePayload t) = None /\
  publication_step s' (ReleasePayload t) = None /\
  packet_readable (slot_mode s') (Some t) = false.
Proof.
  intros t trace [b [w|hs] retired] s' Hrun; cbn in Hrun; [discriminate|].
  destruct (mem_nat t hs) in Hrun; [|discriminate].
  destruct (retired_preserved t _ _ _ Hrun) as [Hin Hdead].
  - cbn. auto.
  - cbn. apply remove_In.
  - destruct s' as [b' [w'|hs'] retired']; cbn in *; [destruct w'; auto|].
    rewrite (proj2 (mem_nat_In _ _) Hin).
    destruct (mem_nat t hs') eqn:E.
    + apply mem_nat_In in E. contradiction.
    + rewrite Bool.andb_false_r. auto.
Qed.

(* Each byte may come from a different reachable state. There is no
   assumption that a non-atomic multi-byte load happens all at once. *)
Definition sampled_prefix (states : nat -> PacketSlot) (n : nat) :=
  map (fun i => nth i (storage_bytes (slot_data (states i))) 0) (seq 0 n).

Lemma prefix_by_index : forall n (xs : list nat), n <= length xs ->
  map (fun i => nth i xs 0) (seq 0 n) = firstn n xs.
Proof.
  induction n as [|n IH]; intros xs H; [reflexivity|].
  destruct xs as [|x xs]; cbn in H; [lia|].
  cbn. f_equal. rewrite <- seq_shift, map_map. apply IH. lia.
Qed.

Theorem mut_publication_copy : forall id s t states dst,
  storage_valid (slot_data s) ->
  packet_readable (slot_mode s) (Some t) = true ->
  let n := storage_length (slot_data s) in
  let bytes := sampled_prefix states n in
  (forall i, i < n -> exists trace, ~ In (ReleasePayload t) trace /\
    publication_run s trace = Some (states i)) ->
  (forall i, i < n -> packet_readable (slot_mode (states i)) (Some t) = true /\
    i < length (storage_bytes (slot_data (states i)))) /\
  bytes = cur_payload (stored_packet id (slot_data s)) /\
  copy_packet (stored_packet id (slot_data s)) dst =
    if n <=? length dst then Some (bytes ++ skipn n dst) else None.
Proof.
  intros id s t states dst [Hsize _] Hread n bytes Hreach.
  assert (Hlive : ticket_live s t /\ Nat.even t = true).
  { unfold ticket_live. destruct (slot_mode s) as [[|]|hs]; try discriminate.
    cbn in Hread. apply Bool.andb_true_iff in Hread as [He Hm].
    apply mem_nat_In in Hm. auto. }
  destruct Hlive as [Hlive He].
  assert (Hstable : forall i, i < n ->
    slot_data (states i) = slot_data s /\ packet_readable (slot_mode (states i)) (Some t) = true).
  { intros i Hi. destruct (Hreach _ Hi) as [trace [Hno Hr]].
    destruct (mut_hold_stability _ _ _ _ Hr Hlive Hno) as [Hl [Hb _]].
    split; [assumption|]. unfold ticket_live in Hl.
    destruct (slot_mode (states i)) as [w|hs]; [contradiction|].
    cbn. rewrite He. now apply mem_nat_In. }
  split.
  - intros i Hi. destruct (Hstable _ Hi) as [-> Hr]. split; [assumption|]. unfold n in Hi. lia.
  - assert (Hprefix : bytes = firstn n (storage_bytes (slot_data s))).
    { unfold bytes, sampled_prefix. rewrite <- prefix_by_index by exact Hsize.
      apply map_ext_in. intros i Hin. apply in_seq in Hin as [_ Hi].
      now rewrite (proj1 (Hstable i Hi)). }
    rewrite Hprefix. split; [reflexivity|].
    unfold copy_packet, stored_packet. cbn. unfold n.
    now rewrite length_firstn, Nat.min_l by assumption.
Qed.

Lemma packet_filter : forall edits id e xs,
  let p := mkCurrentPacket id e xs in
  packet_after p (filter (fun w => Nat.eqb id (fst w)) edits) = packet_after p edits.
Proof.
  induction edits as [|[c ys] rest IH]; intros id e xs; [reflexivity|].
  cbn. destruct (id =? c) eqn:E.
  - apply Nat.eqb_eq in E. subst c. cbn. rewrite Nat.eqb_refl. apply IH.
  - apply IH.
Qed.

Theorem mut_storage_history : forall id edits trace s s',
  publication_run s trace = Some s' ->
  storage_valid (slot_data s) ->
  publication_edits id trace = filter (fun w => Nat.eqb id (fst w)) edits ->
  let initial := stored_packet id (slot_data s) in
  let final := stored_packet id (slot_data s') in
  storage_valid (slot_data s') /\
  length (storage_bytes (slot_data s')) = length (storage_bytes (slot_data s)) /\
  final = packet_after initial edits /\
  (snapshot_matches_current (observe_packet initial) final <-> packet_touched id edits = false).
Proof.
  intros id edits trace s s' Hr Hv He initial final.
  destruct (mut_publication_replay id _ _ _ Hr Hv) as [Hvalid [Hlen Hp]].
  split; [exact Hvalid|]. split; [exact Hlen|].
  rewrite He in Hp. unfold stored_packet in Hp. rewrite packet_filter in Hp.
  change (final = packet_after initial edits) in Hp.
  rewrite Hp. split; [reflexivity|]. apply mut_snapshot_exact_frame.
Qed.

Theorem mut_publication_grant : forall s s' t,
  publication_step s (AcquirePayload t) = Some s' ->
  slot_data s' = slot_data s /\ ticket_live s' t /\
  (exists hs, slot_mode s = PublishedPacket hs /\ ~ In t hs /\ ~ In t (slot_retired s)) /\
  packet_readable (slot_mode s') (Some t) = Nat.even t.
Proof.
  intros [b [w|hs] retired] s' t H; cbn in H; [discriminate|].
  destruct (_ || _) eqn:E in H; [discriminate|].
  inversion H; subst. apply Bool.orb_false_iff in E as [Hl Hr].
  cbn. rewrite Nat.eqb_refl, Bool.andb_true_r.
  split; [reflexivity|]. split; [auto|]. split; [|reflexivity].
  exists hs. split; [reflexivity|]. split; intro Hin; apply mem_nat_In in Hin; congruence.
Qed.

(* The bounded C driver represents both the live and retired lists with
   bit masks. These equations concern the unsigned operations on them. *)
Definition ticket_bit (t : nat) := N.shiftl 1 (N.of_nat t).

Fixpoint ticket_mask (tickets : list nat) : N :=
  match tickets with
  | [] => 0%N
  | t :: rest => N.lor (ticket_mask rest) (ticket_bit t)
  end.

Lemma ticket_bit_at : forall t i,
  N.testbit (ticket_bit t) i = N.eqb (N.of_nat t) i.
Proof. intros. unfold ticket_bit. rewrite N.shiftl_1_l. apply N.pow2_bits_eqb. Qed.

Lemma ticket_mask_at : forall tickets t,
  N.testbit (ticket_mask tickets) (N.of_nat t) = mem_nat t tickets.
Proof.
  induction tickets as [|x rest IH]; intros t; [apply N.bits_0|].
  cbn [ticket_mask mem_nat]. rewrite N.lor_spec, IH, ticket_bit_at.
  destruct (t =? x) eqn:E.
  - apply Nat.eqb_eq in E. subst x. now rewrite N.eqb_refl, Bool.orb_true_r.
  - apply Nat.eqb_neq in E. rewrite (proj2 (N.eqb_neq _ _)) by lia.
    now rewrite Bool.orb_false_r.
Qed.

Theorem mut_ticket_mask_test : forall tickets t,
  N.land (ticket_mask tickets) (ticket_bit t) =
    if mem_nat t tickets then ticket_bit t else 0%N.
Proof.
  intros tickets t. apply N.bits_inj. intro i.
  rewrite N.land_spec, ticket_bit_at.
  destruct (N.eqb (N.of_nat t) i) eqn:E.
  - apply N.eqb_eq in E. subst i. rewrite ticket_mask_at, Bool.andb_true_r.
    destruct (mem_nat t tickets); [rewrite ticket_bit_at, N.eqb_refl|apply eq_sym, N.bits_0].
    reflexivity.
  - rewrite Bool.andb_false_r. destruct (mem_nat t tickets).
    + now rewrite ticket_bit_at, E.
    + apply eq_sym, N.bits_0.
Qed.

Theorem mut_ticket_mask_bound : forall tickets,
  Forall (fun t => t < 8) tickets -> (ticket_mask tickets < 256)%N.
Proof.
  intros tickets Hbounded.
  destruct (N.eq_dec (ticket_mask tickets) 0) as [->|Hne]; [reflexivity|].
  change (ticket_mask tickets < 2^8)%N. apply N.log2_lt_pow2; [lia|].
  pose proof (N.bit_log2 _ Hne) as Hbit.
  rewrite <- (N2Nat.id (N.log2 _)), ticket_mask_at in Hbit.
  apply mem_nat_In in Hbit. apply Forall_forall with (x := N.to_nat (N.log2 (ticket_mask tickets))) in Hbounded;
    [lia|assumption].
Qed.

Theorem mut_ticket_mask_release : forall tickets t,
  ticket_mask (remove Nat.eq_dec t tickets) =
    N.ldiff (ticket_mask tickets) (ticket_bit t).
Proof.
  intros tickets t. apply N.bits_inj. intro i.
  rewrite N.ldiff_spec, ticket_bit_at.
  replace i with (N.of_nat (N.to_nat i)) by apply N2Nat.id.
  rewrite !ticket_mask_at. apply Bool.eq_true_iff_eq.
  rewrite Bool.andb_true_iff, Bool.negb_true_iff, N.eqb_neq, !mem_nat_In.
  split.
  - intro H. apply in_remove in H as [Hin Hne]. split; [assumption|lia].
  - intros [Hin Hne]. apply in_in_remove; [lia|assumption].
Qed.

Theorem mut_ticket_mask_reclaim : forall b hs retired,
  ticket_mask hs = 0%N <->
  publication_step (mkPacketSlot b (PublishedPacket hs) retired) ReclaimPayload =
    Some (mkPacketSlot b (PrivatePacket true) retired).
Proof.
  intros b [|t hs] retired; [split; reflexivity|].
  split; [|discriminate]. intro H.
  pose proof (ticket_mask_at (t :: hs) t) as E. rewrite H, N.bits_0 in E.
  cbn in E. rewrite Nat.eqb_refl in E. discriminate.
Qed.

(* Reuse is constructive, including an empty payload or a replacement
   identical to the previous prefix. The old event never agrees again. *)
Theorem mut_publication_reuse : forall id b retired xs t,
  storage_valid b ->
  length xs <= length (storage_bytes b) ->
  bytes_valid xs = true ->
  Nat.even t = true -> ~ In t retired ->
  let start := mkPacketSlot b (PublishedPacket []) retired in
  let event := S (storage_event b) in
  exists final,
    publication_run start [ReclaimPayload; StorePayload xs; PublishPayload;
      AcquirePayload t; InspectPayload (Some t) event xs] = Some final /\
    ticket_live final t /\
    storage_valid (slot_data final) /\
    length (storage_bytes (slot_data final)) = length (storage_bytes b) /\
    skipn (length xs) (storage_bytes (slot_data final)) = skipn (length xs) (storage_bytes b) /\
    stored_packet id (slot_data final) = mkCurrentPacket id event xs /\
    ~ snapshot_matches_current (observe_packet (stored_packet id b)) (stored_packet id (slot_data final)).
Proof.
  intros id b retired xs t Hv Hlen Hvalid He Hfresh start event.
  set (next := mkPacketStorage event (length xs) (xs ++ skipn (length xs) (storage_bytes b))).
  assert (Hstore : store_payload b xs = Some next).
  { unfold store_payload. rewrite (proj2 (Nat.leb_le _ _) Hlen), Hvalid. reflexivity. }
  destruct (mut_storage_frame b xs next Hv Hstore) as [Hgood [Hcap [Hsuffix Hpacket]]].
  exists (mkPacketSlot next (PublishedPacket [t]) retired). split.
  - unfold start. cbn. rewrite Hstore. cbn.
    destruct (mem_nat t retired) eqn:Hmem; [apply mem_nat_In in Hmem; contradiction|].
    cbn -[list_eq_dec]. rewrite He, !Nat.eqb_refl, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
    destruct (list_eq_dec Nat.eq_dec xs xs); [reflexivity|contradiction].
  - split; [cbn; auto|]. split; [exact Hgood|]. split; [exact Hcap|].
    split; [exact Hsuffix|]. split; [apply Hpacket|].
    intros [_ [E _]]. unfold next, event in E. cbn in E. lia.
Qed.

(* ================================================================= *)
(* Part 4: MUT-SHARE (Transitive Capture/Dup/Dispose/Suspend/Transfer/Share) *)
(* ================================================================= *)

Inductive ResourceVal : Type :=
| RScalar (n : nat)
| RCapability (perm : nat) (mutable : bool)
| RExclusiveLoan (cell_id : nat)
| ROpenDebt (cell_id : nat) (scope : nat)
| RGuard (cell_id : nat) (guard_id : nat) (is_write : bool)
| RLocalCell (cell_id : nat) (contents : ResourceVal)
| RBorrowCell (cell_id : nat) (contents : ResourceVal)
| RFrame (fields : list ResourceVal)
| RClosure (env : list ResourceVal)
| RContinuation (frame : ResourceVal).

Fixpoint val_has_capability (v : ResourceVal) : bool :=
  let fix any_cap (xs : list ResourceVal) : bool :=
    match xs with
    | [] => false
    | y :: ys => val_has_capability y || any_cap ys
    end in
  match v with
  | RCapability _ _ => true
  | RLocalCell _ c | RBorrowCell _ c | RContinuation c => val_has_capability c
  | RFrame xs | RClosure xs => any_cap xs
  | _ => false
  end.

Fixpoint val_has_mutable_capability (v : ResourceVal) : bool :=
  let fix any_mcap (xs : list ResourceVal) : bool :=
    match xs with
    | [] => false
    | y :: ys => val_has_mutable_capability y || any_mcap ys
    end in
  match v with
  | RCapability _ true => true
  | RLocalCell _ c | RBorrowCell _ c | RContinuation c => val_has_mutable_capability c
  | RFrame xs | RClosure xs => any_mcap xs
  | _ => false
  end.

Fixpoint val_has_exclusive_loan (v : ResourceVal) : bool :=
  let fix any_loan (xs : list ResourceVal) : bool :=
    match xs with
    | [] => false
    | y :: ys => val_has_exclusive_loan y || any_loan ys
    end in
  match v with
  | RExclusiveLoan _ => true
  | RLocalCell _ c | RBorrowCell _ c | RContinuation c => val_has_exclusive_loan c
  | RFrame xs | RClosure xs => any_loan xs
  | _ => false
  end.

Fixpoint val_has_frame (v : ResourceVal) : bool :=
  match v with
  | RFrame _ => true
  | RLocalCell _ c | RBorrowCell _ c | RContinuation c => val_has_frame c
  | RClosure xs =>
      (fix any_frame (ys : list ResourceVal) : bool :=
         match ys with
         | [] => false
         | y :: zs => val_has_frame y || any_frame zs
         end) xs
  | _ => false
  end.

Fixpoint val_has_local_or_borrow_cell (v : ResourceVal) : bool :=
  let fix any_cell (xs : list ResourceVal) : bool :=
    match xs with
    | [] => false
    | y :: ys => val_has_local_or_borrow_cell y || any_cell ys
    end in
  match v with
  | RLocalCell _ _ | RBorrowCell _ _ => true
  | RContinuation c => val_has_local_or_borrow_cell c
  | RFrame xs | RClosure xs => any_cell xs
  | _ => false
  end.

Fixpoint val_dup (v : ResourceVal) : bool :=
  let fix all_dup (xs : list ResourceVal) : bool :=
    match xs with
    | [] => true
    | y :: ys => val_dup y && all_dup ys
    end in
  match v with
  | RScalar _ => true
  | RFrame xs | RClosure xs => all_dup xs
  | RContinuation f => val_dup f
  | _ => false
  end.

Fixpoint val_dispose (v : ResourceVal) : bool :=
  let fix all_disp (xs : list ResourceVal) : bool :=
    match xs with
    | [] => true
    | y :: ys => val_dispose y && all_disp ys
    end in
  match v with
  | RScalar _ | RCapability _ _ | RExclusiveLoan _ => true
  | ROpenDebt _ _ | RGuard _ _ _ => false
  | RLocalCell _ c | RBorrowCell _ c | RContinuation c => val_dispose c
  | RFrame xs | RClosure xs => all_disp xs
  end.

Fixpoint val_suspend (v : ResourceVal) : bool :=
  let fix all_susp (xs : list ResourceVal) : bool :=
    match xs with
    | [] => true
    | y :: ys => val_suspend y && all_susp ys
    end in
  match v with
  | RScalar _ | RCapability _ _ => true
  | RExclusiveLoan _ | ROpenDebt _ _ | RGuard _ _ _ => false
  | RLocalCell _ c | RBorrowCell _ c | RContinuation c => val_suspend c
  | RFrame xs | RClosure xs => all_susp xs
  end.

(* The [structural check](../../docs/extensions/interior-mutability.md#transfer-sharing-and-lifecycle-eligibility)
   has no evidence of rebinding a cell or delegating a capability. *)
Definition val_transfer (v : ResourceVal) : bool :=
  val_suspend v && negb (val_has_local_or_borrow_cell v) && negb (val_has_capability v).

Inductive retains_resource : ResourceVal -> ResourceVal -> Prop :=
| retained_self v : retains_resource v v
| retained_local id x v : retains_resource x v -> retains_resource (RLocalCell id x) v
| retained_borrow id x v : retains_resource x v -> retains_resource (RBorrowCell id x) v
| retained_continuation x v : retains_resource x v -> retains_resource (RContinuation x) v
| retained_frame xs x v : In x xs -> retains_resource x v -> retains_resource (RFrame xs) v
| retained_closure xs x v : In x xs -> retains_resource x v -> retains_resource (RClosure xs) v.

Lemma suspend_frame_member : forall xs x,
  In x xs -> val_suspend (RFrame xs) = true -> val_suspend x = true.
Proof.
  induction xs as [| y ys IH]; intros x Hin Hall; cbn in *; [contradiction |].
  apply Bool.andb_true_iff in Hall as [Hy Hys].
  destruct Hin as [Heq | Hin]; [now subst x | exact (IH x Hin Hys)].
Qed.

Theorem mut_suspend_retained : forall root v,
  retains_resource root v -> val_suspend root = true -> val_suspend v = true.
Proof.
  intros root v H. induction H; try exact (fun Hs => Hs);
    try (intro Hs; apply IHretains_resource; exact Hs).
  - intro Hs. apply IHretains_resource. exact (suspend_frame_member xs x H Hs).
  - intro Hs. apply IHretains_resource. exact (suspend_frame_member xs x H Hs).
Qed.

Theorem mut_transfer_requires_quiescent_unrestricted_storage :
  forall root, val_transfer root = true ->
    val_has_local_or_borrow_cell root = false /\ val_has_capability root = false /\
    (forall v, retains_resource root v -> val_suspend v = true).
Proof.
  intros root H. unfold val_transfer in H.
  rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in H.
  destruct H as [[Hs Hcell] Hcap]. split; [exact Hcell |]. split; [exact Hcap |].
  intros v Hv. exact (mut_suspend_retained root v Hv Hs).
Qed.

Fixpoint val_share (v : ResourceVal) : bool :=
  let fix all_sh (xs : list ResourceVal) : bool :=
    match xs with
    | [] => true
    | y :: ys => val_share y && all_sh ys
    end in
  match v with
  | RScalar _ => true
  | RClosure xs => all_sh xs
  | RContinuation f => val_share f
  | _ => false
  end.

Lemma ResourceVal_ind_deep :
  forall P : ResourceVal -> Prop,
    (forall n, P (RScalar n)) ->
    (forall p m, P (RCapability p m)) ->
    (forall c, P (RExclusiveLoan c)) ->
    (forall c s, P (ROpenDebt c s)) ->
    (forall c g w, P (RGuard c g w)) ->
    (forall c x, P x -> P (RLocalCell c x)) ->
    (forall c x, P x -> P (RBorrowCell c x)) ->
    (forall xs, Forall P xs -> P (RFrame xs)) ->
    (forall xs, Forall P xs -> P (RClosure xs)) ->
    (forall f, P f -> P (RContinuation f)) ->
    forall v, P v.
Proof.
  intros P Hsc Hcap Hln Hdb Hgd Hlc Hbc Hfr Hcl Hct.
  fix IH 1.
  intro v. destruct v.
  - apply Hsc.
  - apply Hcap.
  - apply Hln.
  - apply Hdb.
  - apply Hgd.
  - apply Hlc. apply IH.
  - apply Hbc. apply IH.
  - apply Hfr. induction fields as [| x xs Hxs]; [constructor | constructor; [apply IH | exact Hxs]].
  - apply Hcl. induction env as [| x xs Hxs]; [constructor | constructor; [apply IH | exact Hxs]].
  - apply Hct. apply IH.
Qed.

Lemma val_share_no_cap : forall v,
  val_has_capability v = true -> val_share v = false.
Proof.
  induction v using ResourceVal_ind_deep; cbn; intros Hcap;
    try discriminate; try reflexivity; auto.
  induction xs as [| x ys IHxs]; cbn in *; [discriminate |].
  inversion H; subst.
  destruct (val_has_capability x) eqn:Hx.
  - rewrite (H2 eq_refl). reflexivity.
  - cbn in Hcap. rewrite IHxs; [apply Bool.andb_false_r | exact H3 | exact Hcap].
Qed.

Lemma val_share_no_mcap : forall v,
  val_has_mutable_capability v = true -> val_share v = false.
Proof.
  induction v using ResourceVal_ind_deep; cbn; intros Hcap;
    try discriminate; try reflexivity; auto.
  induction xs as [| x ys IHxs]; cbn in *; [discriminate |].
  inversion H; subst.
  destruct (val_has_mutable_capability x) eqn:Hx.
  - rewrite (H2 eq_refl). reflexivity.
  - cbn in Hcap. rewrite IHxs; [apply Bool.andb_false_r | exact H3 | exact Hcap].
Qed.

Lemma val_share_no_loan : forall v,
  val_has_exclusive_loan v = true -> val_share v = false.
Proof.
  induction v using ResourceVal_ind_deep; cbn; intros Hln;
    try discriminate; try reflexivity; auto.
  induction xs as [| x ys IHxs]; cbn in *; [discriminate |].
  inversion H; subst.
  destruct (val_has_exclusive_loan x) eqn:Hx.
  - rewrite (H2 eq_refl). reflexivity.
  - cbn in Hln. rewrite IHxs; [apply Bool.andb_false_r | exact H3 | exact Hln].
Qed.

Lemma val_share_no_frame : forall v,
  val_has_frame v = true -> val_share v = false.
Proof.
  induction v using ResourceVal_ind_deep; cbn; intros Hfr;
    try discriminate; try reflexivity; auto.
  induction xs as [| x ys IHxs]; cbn in *; [discriminate |].
  inversion H; subst.
  destruct (val_has_frame x) eqn:Hx.
  - rewrite (H2 eq_refl). reflexivity.
  - cbn in Hfr. rewrite IHxs; [apply Bool.andb_false_r | exact H3 | exact Hfr].
Qed.

Lemma val_share_no_cell : forall v,
  val_has_local_or_borrow_cell v = true -> val_share v = false.
Proof.
  induction v using ResourceVal_ind_deep; cbn; intros Hcl;
    try discriminate; try reflexivity; auto.
  induction xs as [| x ys IHxs]; cbn in *; [discriminate |].
  inversion H; subst.
  destruct (val_has_local_or_borrow_cell x) eqn:Hx.
  - rewrite (H2 eq_refl). reflexivity.
  - cbn in Hcl. rewrite IHxs; [apply Bool.andb_false_r | exact H3 | exact Hcl].
Qed.

Theorem mut_share_rejects_shared_capability :
  forall v,
    (val_has_capability v = true \/
     val_has_mutable_capability v = true \/
     val_has_frame v = true \/
     val_has_exclusive_loan v = true \/
     val_has_local_or_borrow_cell v = true) ->
    val_share v = false.
Proof.
  intros v [H | [H | [H | [H | H]]]].
  - exact (val_share_no_cap v H).
  - exact (val_share_no_mcap v H).
  - exact (val_share_no_frame v H).
  - exact (val_share_no_loan v H).
  - exact (val_share_no_cell v H).
Qed.

Theorem mut_dup_rejects_cell_with_owner :
  forall v,
    val_has_local_or_borrow_cell v = true ->
    val_dup v = false.
Proof.
  induction v using ResourceVal_ind_deep; cbn; intros Hcl;
    try discriminate; try reflexivity; auto.
  - induction xs as [| x ys IHxs]; cbn in *; [discriminate |].
    inversion H; subst.
    destruct (val_has_local_or_borrow_cell x) eqn:Hx.
    + rewrite (H2 eq_refl). reflexivity.
    + cbn in Hcl. rewrite IHxs; [apply Bool.andb_false_r | exact H3 | exact Hcl].
  - induction xs as [| x ys IHxs]; cbn in *; [discriminate |].
    inversion H; subst.
    destruct (val_has_local_or_borrow_cell x) eqn:Hx.
    + rewrite (H2 eq_refl). reflexivity.
    + cbn in Hcl. rewrite IHxs; [apply Bool.andb_false_r | exact H3 | exact Hcl].
Qed.

(* ================================================================= *)
(* Part 5: CountCell Conservation, Generation Retirement, MUT-EXIT   *)
(* ================================================================= *)

Definition U64_MAX : N := 18446744073709551615%N.

Record AddOnce : Type := mkAddOnce {
  ao_cell : nat;
  ao_gen : nat;
  ao_req : nat;
  ao_amount : N;
}.

Record CountHandle : Type := mkCountHandle {
  ch_cell : nat;
  ch_gen : nat;
  ch_index : nat;
}.

Record CountCellState : Type := mkCountCellState {
  cc_id : nat;
  cc_gen : nat;
  cc_committed : N;
  cc_tokens : list AddOnce;
  cc_active : bool;
}.

Fixpoint outstanding_sum (tokens : list AddOnce) : N :=
  match tokens with
  | [] => 0%N
  | t :: rest => (ao_amount t + outstanding_sum rest)%N
  end.

Fixpoint has_req (req : nat) (tokens : list AddOnce) : bool :=
  match tokens with
  | [] => false
  | t :: rest => if Nat.eqb req (ao_req t) then true else has_req req rest
  end.

Fixpoint take_req (req : nat) (tokens : list AddOnce) : option (AddOnce * list AddOnce) :=
  match tokens with
  | [] => None
  | t :: rest =>
      if Nat.eqb req (ao_req t) then Some (t, rest)
      else match take_req req rest with
           | Some (found, rest') => Some (found, t :: rest')
           | None => None
           end
  end.

Lemma has_req_In : forall req tokens,
  has_req req tokens = true <-> In req (map ao_req tokens).
Proof.
  intros req tokens. induction tokens as [| t rest IH]; cbn.
  - split; intro H; [discriminate | contradiction].
  - destruct (Nat.eqb req (ao_req t)) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst. split; intro; [left; reflexivity | reflexivity].
    + apply Nat.eqb_neq in Heq. split; intro H.
      * right. apply IH. exact H.
      * destruct H as [H | H]; [symmetry in H; contradiction | apply IH; exact H].
Qed.

Lemma take_req_sound : forall req tokens tok rest,
  take_req req tokens = Some (tok, rest) ->
  ao_req tok = req /\
  In tok tokens /\
  outstanding_sum tokens = (ao_amount tok + outstanding_sum rest)%N /\
  (forall x, In x rest -> In x tokens) /\
  (NoDup (map ao_req tokens) -> NoDup (map ao_req rest) /\ ~ In req (map ao_req rest)).
Proof.
  intros req tokens. induction tokens as [| t ts IH]; intros tok rest Ht; cbn in Ht.
  - discriminate.
  - destruct (Nat.eqb req (ao_req t)) eqn:Heq.
    + apply Nat.eqb_eq in Heq. inversion Ht; subst; clear Ht.
      split; [reflexivity |].
      split; [left; reflexivity |].
      split; [cbn; reflexivity |].
      split; [intros x Hx; right; exact Hx |].
      intro Hnd. inversion Hnd; subst. split; assumption.
    + apply Nat.eqb_neq in Heq.
      destruct (take_req req ts) as [[found ts'] |] eqn:Hrec; [| discriminate].
      inversion Ht; subst; clear Ht.
      destruct (IH tok ts' eq_refl) as [Hreq [Hin [Hsum [Hsub Hnd]]]].
      split; [exact Hreq |].
      split; [right; exact Hin |].
      split; [cbn; rewrite Hsum; lia |].
      split; [intros x [Hx | Hx]; [subst; left; reflexivity | right; apply Hsub; exact Hx] |].
      intro Hnd0. inversion Hnd0; subst.
      destruct (Hnd H2) as [Hnd' Hnin].
      split.
      * constructor; [| exact Hnd'].
        intro Hmap. apply H1.
        apply in_map_iff in Hmap as [u [Hu Hinu]].
        rewrite <- Hu. apply in_map. apply Hsub. exact Hinu.
      * intros [Hhd | Htl]; [apply Heq; symmetry; exact Hhd | contradiction].
Qed.

Definition count_cell_inv (cc : CountCellState) : Prop :=
  (cc_committed cc + outstanding_sum (cc_tokens cc) <= U64_MAX)%N /\
  NoDup (map ao_req (cc_tokens cc)) /\
  (forall t, In t (cc_tokens cc) -> ao_cell t = cc_id cc /\ ao_gen t = cc_gen cc).

Definition handle_valid (cc : CountCellState) (h : CountHandle) : bool :=
  cc_active cc && Nat.eqb (ch_cell h) (cc_id cc) && Nat.eqb (ch_gen h) (cc_gen cc).

Definition cc_issue_allowance (cc : CountCellState) (req : nat) (n : N) : option CountCellState :=
  if negb (cc_active cc) || has_req req (cc_tokens cc) then None
  else if N.leb (cc_committed cc + outstanding_sum (cc_tokens cc) + n)%N U64_MAX then
    let tok := mkAddOnce (cc_id cc) (cc_gen cc) req n in
    Some (mkCountCellState (cc_id cc) (cc_gen cc) (cc_committed cc) (tok :: cc_tokens cc) true)
  else None.

Definition cc_commit_add (cc : CountCellState) (h : CountHandle) (req : nat) : option CountCellState :=
  if negb (handle_valid cc h) then None
  else
    match take_req req (cc_tokens cc) with
    | None => None
    | Some (tok, rest) =>
        if Nat.eqb (ao_cell tok) (cc_id cc) && Nat.eqb (ao_gen tok) (cc_gen cc) then
          Some (mkCountCellState (cc_id cc) (cc_gen cc) (cc_committed cc + ao_amount tok)%N rest (cc_active cc))
        else None
    end.

Definition cc_cancel_precommit (cc : CountCellState) (req : nat) : option CountCellState :=
  match take_req req (cc_tokens cc) with
  | None => None
  | Some (_, rest) =>
      Some (mkCountCellState (cc_id cc) (cc_gen cc) (cc_committed cc) rest (cc_active cc))
  end.

Definition cc_retire_generation (cc : CountCellState) : option CountCellState :=
  match cc_tokens cc with
  | [] => Some (mkCountCellState (cc_id cc) (S (cc_gen cc)) 0%N [] true)
  | _ :: _ => None
  end.

Theorem mut_count_cell_conserves_bound :
  forall cc,
    count_cell_inv cc ->
    (forall req n cc',
      cc_issue_allowance cc req n = Some cc' ->
      count_cell_inv cc' /\
      (cc_committed cc' + outstanding_sum (cc_tokens cc') <= U64_MAX)%N) /\
    (forall h req cc',
      cc_commit_add cc h req = Some cc' ->
      count_cell_inv cc' /\
      (cc_committed cc' + outstanding_sum (cc_tokens cc') <= U64_MAX)%N /\
      cc_commit_add cc' h req = None) /\
    (forall req cc',
      cc_cancel_precommit cc req = Some cc' ->
      count_cell_inv cc' /\
      (cc_committed cc' + outstanding_sum (cc_tokens cc') <= U64_MAX)%N) /\
    (forall cc',
      cc_retire_generation cc = Some cc' ->
      count_cell_inv cc' /\
      (cc_committed cc' + outstanding_sum (cc_tokens cc') <= U64_MAX)%N).
Proof.
  intros [cid cgen ccom ctoks cact] [Hbound [Hnd Hmeta]].
  cbn in Hbound, Hnd, Hmeta.
  split; [| split; [| split]].
  - intros req_id n_amt cc' Hiss.
    unfold cc_issue_allowance in Hiss. cbn in Hiss.
    destruct (negb cact || has_req req_id ctoks) eqn:Hbad; [discriminate |].
    apply Bool.orb_false_iff in Hbad as [Hact Hhas].
    destruct (N.leb (ccom + outstanding_sum ctoks + n_amt) U64_MAX) eqn:Hle; [| discriminate].
    apply N.leb_le in Hle.
    inversion Hiss; subst; clear Hiss.
    assert (Hinv : count_cell_inv (mkCountCellState cid cgen ccom (mkAddOnce cid cgen req_id n_amt :: ctoks) true)).
    { unfold count_cell_inv; cbn.
      split; [lia |].
      split.
      - constructor.
        + intro Hin. apply has_req_In in Hin. rewrite Hin in Hhas. discriminate.
        + exact Hnd.
      - intros t [Ht | Ht]; [subst; cbn; split; reflexivity | apply Hmeta; exact Ht]. }
    split; [exact Hinv | cbn; lia].
  - intros h req_id cc' Hcom.
    unfold cc_commit_add in Hcom. cbn in Hcom.
    destruct (negb (handle_valid (mkCountCellState cid cgen ccom ctoks cact) h)) eqn:Hhv; [discriminate |].
    destruct (take_req req_id ctoks) as [[tok rest] |] eqn:Ht; [| discriminate].
    destruct (Nat.eqb (ao_cell tok) cid && Nat.eqb (ao_gen tok) cgen) eqn:Hcg; [| discriminate].
    inversion Hcom; subst; clear Hcom.
    destruct (take_req_sound req_id ctoks tok rest Ht) as [Hreq [Hin [Hsum [Hsub Hnd_rest]]]].
    destruct (Hnd_rest Hnd) as [Hnd' Hnin'].
    assert (Hinv : count_cell_inv (mkCountCellState cid cgen (ccom + ao_amount tok) rest cact)).
    { unfold count_cell_inv; cbn.
      split; [rewrite Hsum in Hbound; lia |].
      split; [exact Hnd' |].
      intros t Htint. apply Hmeta. apply Hsub. exact Htint. }
    split; [exact Hinv |].
    split; [cbn; rewrite Hsum in Hbound; lia |].
    unfold cc_commit_add. cbn.
    destruct (negb (handle_valid (mkCountCellState cid cgen (ccom + ao_amount tok) rest cact) h)); [reflexivity |].
    destruct (take_req req_id rest) as [[tok2 rest2] |] eqn:Ht2; [| reflexivity].
    destruct (take_req_sound req_id rest tok2 rest2 Ht2) as [Hreq2 [Hin2 _]].
    exfalso. apply Hnin'. rewrite <- Hreq2. apply in_map. exact Hin2.
  - intros req_id cc' Hcan.
    unfold cc_cancel_precommit in Hcan. cbn in Hcan.
    destruct (take_req req_id ctoks) as [[tok rest] |] eqn:Ht; [| discriminate].
    inversion Hcan; subst; clear Hcan.
    destruct (take_req_sound req_id ctoks tok rest Ht) as [_ [_ [Hsum [Hsub Hnd_rest]]]].
    destruct (Hnd_rest Hnd) as [Hnd' _].
    assert (Hinv : count_cell_inv (mkCountCellState cid cgen ccom rest cact)).
    { unfold count_cell_inv; cbn.
      split; [rewrite Hsum in Hbound; lia |].
      split; [exact Hnd' |].
      intros t Htint. apply Hmeta. apply Hsub. exact Htint. }
    split; [exact Hinv | cbn; rewrite Hsum in Hbound; lia].
  - intros cc' Hret.
    unfold cc_retire_generation in Hret. cbn in Hret.
    destruct ctoks; [| discriminate].
    inversion Hret; subst; clear Hret.
    assert (Hinv : count_cell_inv (mkCountCellState cid (S cgen) 0%N [] true)).
    { unfold count_cell_inv, U64_MAX; cbn.
      split; [lia |].
      split; [constructor | intros t Hin; contradiction]. }
    split; [exact Hinv | unfold U64_MAX; cbn; lia].
Qed.

Theorem mut_count_cell_two_add_commutes :
  forall cgen cid req1 req2 idx1 idx2 n1 n2,
    req1 <> req2 ->
    (n1 + n2 <= U64_MAX)%N ->
    let cc0 := mkCountCellState cid cgen 0%N [] true in
    let h1 := mkCountHandle cid cgen idx1 in
    let h2 := mkCountHandle cid cgen idx2 in
    exists cc_i1 cc_i2 cc_a1 cc_a2 cc_b1 cc_b2,
      cc_issue_allowance cc0 req1 n1 = Some cc_i1 /\
      cc_issue_allowance cc_i1 req2 n2 = Some cc_i2 /\
      cc_commit_add cc_i2 h1 req1 = Some cc_a1 /\
      cc_commit_add cc_a1 h2 req2 = Some cc_a2 /\
      cc_commit_add cc_i2 h2 req2 = Some cc_b1 /\
      cc_commit_add cc_b1 h1 req1 = Some cc_b2 /\
      cc_committed cc_a1 = n1 /\
      cc_committed cc_b1 = n2 /\
      cc_committed cc_a2 = (n1 + n2)%N /\
      cc_committed cc_b2 = (n2 + n1)%N /\
      cc_committed cc_a2 = cc_committed cc_b2.
Proof.
  intros cgen cid req1 req2 idx1 idx2 n1 n2 Hneq Hle cc0 h1 h2.
  assert (Hle1 : N.leb n1 U64_MAX = true) by (apply N.leb_le; lia).
  assert (Hle2 : N.leb (n1 + 0 + n2)%N U64_MAX = true) by (apply N.leb_le; lia).
  assert (Hneq12 : Nat.eqb req2 req1 = false) by (apply Nat.eqb_neq; auto).
  assert (Hneq21 : Nat.eqb req1 req2 = false) by (apply Nat.eqb_neq; auto).
  eexists (mkCountCellState cid cgen 0%N [mkAddOnce cid cgen req1 n1] true).
  eexists (mkCountCellState cid cgen 0%N [mkAddOnce cid cgen req2 n2; mkAddOnce cid cgen req1 n1] true).
  eexists (mkCountCellState cid cgen (0 + n1)%N [mkAddOnce cid cgen req2 n2] true).
  eexists (mkCountCellState cid cgen ((0 + n1) + n2)%N [] true).
  eexists (mkCountCellState cid cgen (0 + n2)%N [mkAddOnce cid cgen req1 n1] true).
  eexists (mkCountCellState cid cgen ((0 + n2) + n1)%N [] true).
  unfold cc_issue_allowance, cc_commit_add, handle_valid, cc0, h1, h2; cbn.
  rewrite Hle1, Hneq12, Hle2, Hneq21, !Nat.eqb_refl.
  cbn. repeat split; try reflexivity; lia.
Qed.

Theorem mut_generation_retirement_rejects_stale :
  forall cc cc' h_old h_new req,
    cc_retire_generation cc = Some cc' ->
    ch_gen h_old = cc_gen cc ->
    ch_cell h_old = ch_cell h_new ->
    ch_index h_old = ch_index h_new ->
    handle_valid cc' h_old = false /\
    cc_commit_add cc' h_old req = None.
Proof.
  intros [cid cgen ccom ctoks cact] cc' [oc og oi] [nc ng ni] req Hret Hgen Hcell Hidx.
  cbn in Hgen, Hcell, Hidx. subst og.
  unfold cc_retire_generation in Hret. cbn in Hret.
  destruct ctoks; [| discriminate].
  inversion Hret; subst; clear Hret.
  assert (Hne : Nat.eqb cgen (S cgen) = false) by (apply Nat.eqb_neq; lia).
  unfold handle_valid, cc_commit_add. cbn.
  rewrite Hne, Bool.andb_false_r. cbn.
  split; [reflexivity | destruct (negb _); reflexivity].
Qed.

Theorem mut_count_cell_cancel_releases_budget :
  forall cc req n cc1,
    cc_issue_allowance cc req n = Some cc1 ->
    exists cc2,
      cc_cancel_precommit cc1 req = Some cc2 /\
      cc_committed cc2 = cc_committed cc /\
      outstanding_sum (cc_tokens cc2) = outstanding_sum (cc_tokens cc).
Proof.
  intros [cid cgen ccom ctoks cact] req n cc1 Hiss.
  unfold cc_issue_allowance in Hiss. cbn in Hiss.
  destruct (negb cact || has_req req ctoks) eqn:Hbad; [discriminate |].
  destruct (N.leb (ccom + outstanding_sum ctoks + n) U64_MAX) eqn:Hle; [| discriminate].
  inversion Hiss; subst; clear Hiss.
  exists (mkCountCellState cid cgen ccom ctoks true).
  unfold cc_cancel_precommit. cbn.
  rewrite Nat.eqb_refl.
  repeat split; reflexivity.
Qed.

Theorem mut_count_cell_retire_blocked_by_pending :
  forall cc,
    cc_tokens cc <> [] ->
    cc_retire_generation cc = None.
Proof.
  intros [cid cgen ccom ctoks cact] Hne.
  cbn in Hne.
  unfold cc_retire_generation. cbn.
  destruct ctoks; [contradiction | reflexivity].
Qed.

(* ================================================================= *)
(* Part 6: MUT-EXIT (Exit Closure of Open Debts, Guards, Allowances) *)
(* ================================================================= *)

Inductive ExitKind : Type :=
| ExitReturn
| ExitBreak
| ExitContinue
| ExitPropagateErr
| ExitAwait
| ExitCancel
| ExitSuspend
| ExitDiscard.

Record ExitEnv : Type := mkExitEnv {
  ee_open_debts : list (nat * nat);
  ee_read_guards : list (nat * nat);
  ee_write_guards : list (nat * nat);
  ee_unconsumed_tokens : list nat;
}.

Definition is_empty_list {A : Type} (xs : list A) : bool :=
  match xs with
  | [] => true
  | _ :: _ => false
  end.

Definition exit_allowed (k : ExitKind) (env : ExitEnv) : bool :=
  let base_closed :=
    is_empty_list (ee_open_debts env) &&
    is_empty_list (ee_read_guards env) &&
    is_empty_list (ee_write_guards env) in
  match k with
  | ExitReturn | ExitBreak | ExitContinue | ExitPropagateErr => base_closed
  | ExitAwait | ExitCancel | ExitSuspend | ExitDiscard =>
      base_closed && is_empty_list (ee_unconsumed_tokens env)
  end.

Theorem mut_exit_forbids_open_debt_or_guard :
  forall k env,
    (ee_open_debts env <> [] -> exit_allowed k env = false) /\
    (ee_read_guards env <> [] -> exit_allowed k env = false) /\
    (ee_write_guards env <> [] -> exit_allowed k env = false) /\
    (exit_allowed k env = true ->
      ee_open_debts env = [] /\
      ee_read_guards env = [] /\
      ee_write_guards env = []).
Proof.
  intros k [debts rgs wgs toks].
  unfold exit_allowed; cbn.
  split; [| split; [| split]].
  - intro Hd. destruct debts; [contradiction |].
    destruct k; cbn; reflexivity.
  - intro Hr. destruct debts; destruct rgs; try contradiction; destruct k; cbn; reflexivity.
  - intro Hw. destruct debts; destruct rgs; destruct wgs; try contradiction; destruct k; cbn; reflexivity.
  - intro Hallow.
    split; [destruct debts; [reflexivity | destruct k; cbn in Hallow; discriminate] |].
    split; [destruct debts, rgs; try reflexivity; destruct k; cbn in Hallow; discriminate |].
    destruct debts, rgs, wgs; try reflexivity; destruct k; cbn in Hallow; discriminate.
Qed.

Theorem mut_exit_await_forbids_unretired_token :
  forall k env,
    (k = ExitAwait \/ k = ExitCancel \/ k = ExitSuspend \/ k = ExitDiscard) ->
    ee_unconsumed_tokens env <> [] ->
    exit_allowed k env = false.
Proof.
  intros k [debts rgs wgs toks] Hk Htok.
  unfold exit_allowed; cbn.
  destruct toks; [contradiction |].
  destruct Hk as [Hk | [Hk | [Hk | Hk]]]; subst k; cbn;
    rewrite !Bool.andb_false_r; reflexivity.
Qed.

Theorem mut_exit_return_allows_unretired_token_when_closed :
  forall env,
    ee_open_debts env = [] ->
    ee_read_guards env = [] ->
    ee_write_guards env = [] ->
    exit_allowed ExitReturn env = true /\
    (ee_unconsumed_tokens env <> [] -> exit_allowed ExitAwait env = false).
Proof.
  intros [debts rgs wgs toks] Hd Hr Hw.
  cbn in Hd, Hr, Hw. subst debts rgs wgs.
  unfold exit_allowed. cbn.
  split; [reflexivity |].
  intro Ht. destruct toks; [contradiction | reflexivity].
Qed.

End MutationCellLaws.
