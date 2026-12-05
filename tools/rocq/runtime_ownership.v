(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List NArith.NArith Lia.
Import ListNotations.

(* Represented sequence, Slots<T, capacity>, bounded iterator, selective
   invariant lifting, and two-step relocation laws for Q25ay.
   Contract owner: [Ownership libraries](../../docs/language/first-release.md#ownership-libraries)
   and [Q25ay](../../PLAN.md#q25ay). *)
Module RuntimeOwnership.

Open Scope N_scope.

(* ================================================================= *)
(* Part 1: Seq Model Projections (Take / Skip / At)                  *)
(* ================================================================= *)

Definition seq_take {A : Type} (xs : list A) (k : N) : list A :=
  firstn (N.to_nat k) xs.

Definition seq_skip {A : Type} (xs : list A) (k : N) : list A :=
  skipn (N.to_nat k) xs.

Definition seq_at {A : Type} (xs : list A) (k : N) : option A :=
  nth_error xs (N.to_nat k).

Lemma seq_take_skip_reconstruct : forall (A : Type) (xs : list A) k,
  seq_take xs k ++ seq_skip xs k = xs.
Proof.
  intros A xs k.
  unfold seq_take, seq_skip.
  apply firstn_skipn.
Qed.

Lemma skipn_nth_error_head : forall (A : Type) (xs : list A) (n : nat) (v : A),
  nth_error xs n = Some v ->
  skipn n xs = v :: skipn (S n) xs.
Proof.
  intros A xs n. revert xs.
  induction n as [| n' IH]; intros [| x rest] v H; simpl in *; try discriminate.
  - inversion H; subst. reflexivity.
  - apply IH. exact H.
Qed.

Lemma firstn_succ_nth_error : forall (A : Type) (xs : list A) (n : nat) (v : A),
  nth_error xs n = Some v ->
  firstn (S n) xs = firstn n xs ++ [v].
Proof.
  intros A xs n. revert xs.
  induction n as [| n' IH]; intros [| x rest] v H; simpl in *; try discriminate.
  - inversion H; subst. reflexivity.
  - f_equal. apply IH. exact H.
Qed.

Lemma seq_take_succ_at : forall (A : Type) (xs : list A) k v,
  seq_at xs k = Some v ->
  seq_take xs (k + 1) = seq_take xs k ++ [v] /\
  seq_skip xs k = v :: seq_skip xs (k + 1).
Proof.
  intros A xs k v Hat.
  unfold seq_take, seq_skip, seq_at in *.
  replace (N.to_nat (k + 1)) with (S (N.to_nat k)) by lia.
  split.
  - apply firstn_succ_nth_error. exact Hat.
  - apply skipn_nth_error_head. exact Hat.
Qed.

(* ================================================================= *)
(* Part 2: Slots<T, capacity> State and Two-Step Relocation          *)
(* ================================================================= *)

Record SlotsState : Type := mkSlots {
  sl_base : N;
  sl_cap : N;
  sl_live : N;
  sl_tag : bool;
  sl_read : bool;
  sl_write : bool;
  sl_rep : list N;
  sl_model : list N;
  sl_rep_copied_from : option N;
  sl_rep_copied_count : N;
}.

Definition slots_can_read (s : SlotsState) : bool :=
  sl_tag s && sl_read s.

Definition slots_can_write (s : SlotsState) : bool :=
  sl_tag s && sl_write s.

Definition slots_wf (s : SlotsState) : Prop :=
  sl_live s <= sl_cap s /\
  N.of_nat (length (sl_model s)) = sl_live s /\
  N.of_nat (length (sl_rep s)) = sl_live s /\
  sl_rep s = sl_model s.

Definition slots_disjoint (a b : SlotsState) : Prop :=
  sl_cap a = 0 \/ sl_cap b = 0 \/
  sl_base a + sl_cap a <= sl_base b \/ sl_base b + sl_cap b <= sl_base a.

Definition slots_disjoint_test (a b : SlotsState) : bool :=
  if (sl_cap a =? 0) || (sl_cap b =? 0) then true
  else if sl_base a <=? sl_base b then sl_cap a <=? sl_base b - sl_base a
  else sl_cap b <=? sl_base a - sl_base b.

Theorem slots_disjoint_test_exact : forall a b,
  slots_disjoint_test a b = true <-> slots_disjoint a b.
Proof.
  intros a b. unfold slots_disjoint_test, slots_disjoint.
  destruct (N.eqb_spec (sl_cap a) 0), (N.eqb_spec (sl_cap b) 0); simpl; try tauto.
  destruct (N.leb_spec (sl_base a) (sl_base b)); rewrite N.leb_le; lia.
Qed.

Definition slots_alloc_vacant (base cap : N) : SlotsState :=
  mkSlots base cap 0 true true true [] [] None 0.

Lemma slots_alloc_vacant_wf : forall base cap,
  slots_wf (slots_alloc_vacant base cap).
Proof.
  intros base cap. unfold slots_wf, slots_alloc_vacant. simpl.
  repeat split; try lia; reflexivity.
Qed.

Definition slots_read (s : SlotsState) (idx : N) : option N :=
  if slots_can_read s && (idx <? sl_live s)
  then seq_at (sl_model s) idx
  else None.

Theorem slots_read_live_prefix : forall s idx v,
  slots_wf s ->
  slots_can_read s = true ->
  idx < sl_live s ->
  seq_at (sl_model s) idx = Some v ->
  slots_read s idx = Some v.
Proof.
  intros s idx v _ Hread Hidx Hat.
  unfold slots_read. rewrite Hread.
  assert (Hlt : (idx <? sl_live s) = true) by (apply N.ltb_lt; exact Hidx).
  rewrite Hlt. exact Hat.
Qed.

Definition slots_push_vacant (s : SlotsState) (val : N) : option SlotsState :=
  if slots_can_write s && (sl_live s <? sl_cap s)
  then Some (mkSlots
         (sl_base s)
         (sl_cap s)
         (sl_live s + 1)
         (sl_tag s)
         (sl_read s)
         (sl_write s)
         (sl_rep s ++ [val])
         (sl_model s ++ [val])
         None
         0)
  else None.

Theorem slots_write_vacant_extends_live : forall s val s',
  slots_wf s ->
  slots_can_write s = true ->
  sl_live s < sl_cap s ->
  slots_push_vacant s val = Some s' ->
  slots_wf s' /\
  sl_live s' = sl_live s + 1 /\
  seq_take (sl_model s') (sl_live s) = sl_model s /\
  seq_at (sl_model s') (sl_live s) = Some val.
Proof.
  intros s val s' [Hcap [Hm [Hr Hrm]]] Hwr Hvac Hpush.
  unfold slots_push_vacant in Hpush.
  rewrite Hwr in Hpush.
  assert (Hlt : (sl_live s <? sl_cap s) = true) by (apply N.ltb_lt; exact Hvac).
  rewrite Hlt in Hpush.
  inversion Hpush; subst; clear Hpush.
  split.
  - unfold slots_wf; simpl.
    split; [lia |].
    split; [rewrite length_app, Nat2N.inj_add, Hm; simpl; lia |].
    split; [rewrite length_app, Nat2N.inj_add, Hr; simpl; lia |].
    rewrite Hrm. reflexivity.
  - split; [reflexivity |].
    split.
    + unfold seq_take; simpl.
      rewrite <- Hm, Nat2N.id, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all.
      reflexivity.
    + unfold seq_at; simpl.
      rewrite nth_error_app2 by (rewrite <- Hm, Nat2N.id; lia).
      rewrite <- Hm, Nat2N.id, Nat.sub_diag. reflexivity.
Qed.

Definition slots_copy_representation (src dst : SlotsState) (count : N) : option SlotsState :=
  if slots_can_read src && slots_can_write dst &&
     (count <=? sl_live src) && (sl_live dst + count <=? sl_cap dst)
  then Some (mkSlots
         (sl_base dst)
         (sl_cap dst)
         (sl_live dst)
         (sl_tag dst)
         (sl_read dst)
         (sl_write dst)
         (sl_rep dst ++ seq_take (sl_rep src) count)
         (sl_model dst)
         (Some (sl_base src))
         count)
  else None.

Definition slots_rep_equal (src dst : SlotsState) (count : N) : Prop :=
  sl_rep_copied_from dst = Some (sl_base src) /\
  sl_rep_copied_count dst = count /\
  seq_take (sl_rep dst) (sl_live dst) = sl_model dst /\
  seq_skip (sl_rep dst) (sl_live dst) = seq_take (sl_rep src) count.

Theorem copy_representation_preserves_vacant_and_establishes_rep_eq :
  forall src dst count dst',
    slots_wf src ->
    slots_wf dst ->
    slots_can_read src = true ->
    slots_can_write dst = true ->
    count <= sl_live src ->
    sl_live dst + count <= sl_cap dst ->
    slots_copy_representation src dst count = Some dst' ->
    sl_live dst' = sl_live dst /\
    sl_model dst' = sl_model dst /\
    slots_rep_equal src dst' count.
Proof.
  intros src dst count dst' [_ [_ [_ _]]] [_ [Hdm [Hdr Hdrm]]]
    HsrcR HdstW Hcnt Hcap Hcopy.
  unfold slots_copy_representation in Hcopy.
  rewrite HsrcR, HdstW in Hcopy.
  assert (Hc1 : (count <=? sl_live src) = true) by (apply N.leb_le; exact Hcnt).
  assert (Hc2 : (sl_live dst + count <=? sl_cap dst) = true) by (apply N.leb_le; exact Hcap).
  rewrite Hc1, Hc2 in Hcopy.
  inversion Hcopy; subst; clear Hcopy.
  split; [reflexivity |].
  split; [reflexivity |].
  unfold slots_rep_equal; simpl.
  split; [reflexivity |].
  split; [reflexivity |].
  split.
  - unfold seq_take.
    rewrite <- Hdr, Nat2N.id, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all.
    exact Hdrm.
  - unfold seq_skip.
    rewrite skipn_app, <- Hdr, Nat2N.id, Nat.sub_diag, skipn_all, app_nil_l.
    reflexivity.
Qed.

Inductive TransferOutcome : Type :=
| TransferOk (src' dst' : SlotsState)
| TransferErrMissingCopy
| TransferErrPrecondition.

Definition slots_transfer_type (src dst : SlotsState) (count : N) : TransferOutcome :=
  if negb (slots_can_write src && slots_can_write dst &&
           (count =? sl_live src) && (sl_live dst + count <=? sl_cap dst))
  then TransferErrPrecondition
  else
    match sl_rep_copied_from dst with
    | Some from_base =>
        if (from_base =? sl_base src) && (sl_rep_copied_count dst =? count)
        then
          let src' := mkSlots (sl_base src) (sl_cap src) 0
                        (sl_tag src) (sl_read src) (sl_write src) [] [] None 0 in
          let dst' := mkSlots (sl_base dst) (sl_cap dst) (sl_live dst + count)
                        (sl_tag dst) (sl_read dst) (sl_write dst)
                        (sl_rep dst) (sl_model dst ++ seq_take (sl_model src) count) None 0 in
          TransferOk src' dst'
        else TransferErrMissingCopy
    | None => TransferErrMissingCopy
    end.

Theorem transfer_type_moves_ownership_and_vacates_source :
  forall src dst count dst_mid,
    slots_wf src ->
    slots_wf dst ->
    slots_disjoint src dst ->
    slots_can_read src = true ->
    slots_can_write src = true ->
    slots_can_write dst = true ->
    count = sl_live src ->
    sl_live dst + count <= sl_cap dst ->
    slots_copy_representation src dst count = Some dst_mid ->
    exists src' dst',
      slots_transfer_type src dst_mid count = TransferOk src' dst' /\
      slots_wf src' /\
      slots_wf dst' /\
      sl_live src' = 0 /\
      sl_model src' = [] /\
      sl_live dst' = sl_live dst + count /\
      sl_model dst' = sl_model dst ++ sl_model src.
Proof.
  intros src dst count dst_mid [Hsc [Hsm [Hsr Hsrm]]] [Hdc [Hdm [Hdr Hdrm]]]
    _ HsrcR HsrcW HdstW Hcnt Hcap Hcopy.
  unfold slots_copy_representation in Hcopy.
  rewrite HsrcR, HdstW in Hcopy.
  assert (Hc1 : (count <=? sl_live src) = true) by (apply N.leb_le; lia).
  assert (Hc2 : (sl_live dst + count <=? sl_cap dst) = true) by (apply N.leb_le; exact Hcap).
  rewrite Hc1, Hc2 in Hcopy.
  inversion Hcopy; subst dst_mid; clear Hcopy.
  unfold slots_transfer_type.
  change (slots_can_write
    {| sl_base := sl_base dst; sl_cap := sl_cap dst; sl_live := sl_live dst;
       sl_tag := sl_tag dst; sl_read := sl_read dst; sl_write := sl_write dst;
       sl_rep := sl_rep dst ++ seq_take (sl_rep src) count;
       sl_model := sl_model dst;
       sl_rep_copied_from := Some (sl_base src);
       sl_rep_copied_count := count |}) with (slots_can_write dst).
  cbn [sl_live sl_cap sl_rep_copied_from sl_rep_copied_count].
  rewrite HsrcW, HdstW.
  assert (Heq_cnt : (count =? sl_live src) = true) by (apply N.eqb_eq; exact Hcnt).
  rewrite Heq_cnt, Hc2, N.eqb_refl, N.eqb_refl. cbn [andb negb].
  eexists; eexists.
  split; [reflexivity |].
  split.
  - unfold slots_wf; simpl.
    split; [lia |].
    split; [reflexivity |].
    split; reflexivity.
  - split.
    + unfold slots_wf; simpl.
      assert (Htake_all_rep : seq_take (sl_rep src) count = sl_rep src).
      { unfold seq_take. rewrite Hcnt, <- Hsr, Nat2N.id, firstn_all. reflexivity. }
      assert (Htake_all_mod : seq_take (sl_model src) count = sl_model src).
      { unfold seq_take. rewrite Hcnt, <- Hsm, Nat2N.id, firstn_all. reflexivity. }
      split; [exact Hcap |].
      split; [rewrite length_app, Nat2N.inj_add, Hdm, Htake_all_mod, Hsm, Hcnt; reflexivity |].
      split; [rewrite length_app, Nat2N.inj_add, Hdr, Htake_all_rep, Hsr, Hcnt; reflexivity |].
      rewrite Hdrm, Htake_all_rep, Htake_all_mod, Hsrm. reflexivity.
    + split; [reflexivity |].
      split; [reflexivity |].
      split; [reflexivity |].
      unfold seq_take. rewrite Hcnt, <- Hsm, Nat2N.id, firstn_all. reflexivity.
Qed.

Theorem transfer_without_copy_refused : forall src dst count,
  sl_rep_copied_from dst = None ->
  slots_can_write src = true ->
  slots_can_write dst = true ->
  count = sl_live src ->
  sl_live dst + count <= sl_cap dst ->
  slots_transfer_type src dst count = TransferErrMissingCopy.
Proof.
  intros src dst count Hnone HsrcW HdstW Hcnt Hcap.
  unfold slots_transfer_type.
  rewrite HsrcW, HdstW.
  assert (Heq : (count =? sl_live src) = true) by (apply N.eqb_eq; exact Hcnt).
  assert (Hle : (sl_live dst + count <=? sl_cap dst) = true) by (apply N.leb_le; exact Hcap).
  rewrite Heq, Hle, Hnone. reflexivity.
Qed.

(* ================================================================= *)
(* Part 3: Bounded Iteration & Selective Invariant Lifting           *)
(* ================================================================= *)

Inductive LoopExit : Type :=
| LoopCompleted (processed : list N) (loan_restored : bool)
| LoopBreakAt (idx : N) (processed : list N) (loan_restored : bool).

Definition bounded_iter_run (xs : list N) (stop_at : option N) : LoopExit :=
  match stop_at with
  | None => LoopCompleted xs true
  | Some k =>
      if k <? N.of_nat (length xs)
      then LoopBreakAt k (seq_take xs k) true
      else LoopCompleted xs true
  end.

Theorem bounded_iter_step_laws : forall xs k v,
  seq_at xs k = Some v ->
  seq_take xs (k + 1) = seq_take xs k ++ [v] /\
  seq_skip xs k = v :: seq_skip xs (k + 1) /\
  seq_take xs k ++ seq_skip xs k = xs /\
  bounded_iter_run xs None = LoopCompleted xs true /\
  (k < N.of_nat (length xs) ->
   bounded_iter_run xs (Some k) = LoopBreakAt k (seq_take xs k) true).
Proof.
  intros xs k v Hat.
  destruct (seq_take_succ_at N xs k v Hat) as [Htk Hsk].
  repeat split; try assumption.
  - apply seq_take_skip_reconstruct.
  - intro Hlt. unfold bounded_iter_run.
    assert (Hltb : (k <? N.of_nat (length xs)) = true) by (apply N.ltb_lt; exact Hlt).
    rewrite Hltb. reflexivity.
Qed.

Record LiftedInvariant : Type := mkInv {
  inv_c1 : bool;
  inv_c2 : bool;
  inv_c1_lifted : bool;
}.

Definition inv_open_c1 (st : LiftedInvariant) : option LiftedInvariant :=
  if inv_c1 st && inv_c2 st && negb (inv_c1_lifted st)
  then Some (mkInv (inv_c1 st) (inv_c2 st) true)
  else None.

Definition inv_close_c1 (st : LiftedInvariant) (new_c1 : bool) : option LiftedInvariant :=
  if inv_c1_lifted st && new_c1 && inv_c2 st
  then Some (mkInv new_c1 (inv_c2 st) false)
  else None.

Theorem selective_invariant_lift_restoration : forall st st_open st_closed,
  inv_open_c1 st = Some st_open ->
  inv_c2 st_open = true /\
  inv_close_c1 st_open false = None /\
  (inv_close_c1 st_open true = Some st_closed ->
   inv_c1 st_closed = true /\ inv_c2 st_closed = true /\ inv_c1_lifted st_closed = false).
Proof.
  intros st st_open st_closed Hopen.
  unfold inv_open_c1 in Hopen.
  destruct (inv_c1 st) eqn:Hc1; destruct (inv_c2 st) eqn:Hc2;
    destruct (inv_c1_lifted st) eqn:Hlift; simpl in Hopen; try discriminate.
  inversion Hopen; subst; clear Hopen.
  split; [reflexivity |].
  split.
  - unfold inv_close_c1. simpl. reflexivity.
  - intro Hclose. unfold inv_close_c1 in Hclose. simpl in Hclose.
    inversion Hclose.
    split; [reflexivity | split; reflexivity].
Qed.

(* ================================================================= *)
(* Part 4: Capacity-Invariance Theorem (Universal in cap : N)        *)
(* ================================================================= *)

Theorem slots_capacity_invariant_relocation : forall cap base_src base_dst v0 v1,
  2 <= cap ->
  base_src + cap <= base_dst ->
  let src0 := slots_alloc_vacant base_src cap in
  let dst0 := slots_alloc_vacant base_dst cap in
  match slots_push_vacant src0 v0 with
  | None => False
  | Some src1 =>
      match slots_push_vacant src1 v1 with
      | None => False
      | Some src2 =>
          match slots_copy_representation src2 dst0 2 with
          | None => False
          | Some dst_mid =>
              exists src' dst',
                slots_transfer_type src2 dst_mid 2 = TransferOk src' dst' /\
                sl_cap src' = cap /\
                sl_cap dst' = cap /\
                sl_live src' = 0 /\
                sl_live dst' = 2 /\
                sl_model dst' = [v0; v1]
          end
      end
  end.
Proof.
  intros cap base_src base_dst v0 v1 Hcap Hdisj src0 dst0.
  assert (Hwf0 : slots_wf src0) by apply slots_alloc_vacant_wf.
  assert (Hdwf0 : slots_wf dst0) by apply slots_alloc_vacant_wf.
  unfold slots_push_vacant at 1.
  assert (Hlt0 : (0 <? cap) = true) by (apply N.ltb_lt; lia).
  unfold src0, slots_alloc_vacant. simpl. rewrite Hlt0.
  set (src1 := mkSlots base_src cap 1 true true true [v0] [v0] None 0).
  assert (Hlt1 : (1 <? cap) = true) by (apply N.ltb_lt; lia).
  unfold slots_push_vacant. simpl. rewrite Hlt1.
  set (src2 := mkSlots base_src cap 2 true true true [v0; v1] [v0; v1] None 0).
  fold src2.
  assert (Hcopy_ok : slots_copy_representation src2 dst0 2 =
    Some (mkSlots base_dst cap 0 true true true
            ([] ++ seq_take (sl_rep src2) 2) [] (Some base_src) 2)).
  { unfold slots_copy_representation, src2, dst0, slots_alloc_vacant; simpl.
    assert (Hle2 : (2 <=? cap) = true) by (apply N.leb_le; lia).
    rewrite Hle2. reflexivity. }
  rewrite Hcopy_ok.
  assert (Hwf2 : slots_wf src2).
  { unfold slots_wf, src2; simpl. repeat split; try lia; reflexivity. }
  pose proof (transfer_type_moves_ownership_and_vacates_source
    src2 dst0 2
    (mkSlots base_dst cap 0 true true true ([] ++ seq_take (sl_rep src2) 2) [] (Some base_src) 2)
    Hwf2 Hdwf0 (or_intror (or_intror (or_introl Hdisj))) eq_refl eq_refl eq_refl eq_refl ltac:(simpl; lia) Hcopy_ok)
    as [src' [dst' [Htr [_ [_ [Hsl [Hsm [Hdl Hdm]]]]]]]].
  assert (Hcaps : sl_cap src' = cap /\ sl_cap dst' = cap).
  { pose proof Htr as Htr'.
    unfold slots_transfer_type in Htr'.
    cbn [sl_live sl_cap sl_rep_copied_from sl_rep_copied_count] in Htr'.
    change (slots_can_write src2) with true in Htr'.
    change (slots_can_write
      {| sl_base := base_dst; sl_cap := cap; sl_live := 0;
         sl_tag := true; sl_read := true; sl_write := true;
         sl_rep := [] ++ seq_take (sl_rep src2) 2; sl_model := [];
         sl_rep_copied_from := Some base_src; sl_rep_copied_count := 2 |}) with true in Htr'.
    assert (Hc2 : (0 + 2 <=? cap) = true) by (apply N.leb_le; lia).
    rewrite N.eqb_refl, Hc2, N.eqb_refl in Htr'.
    cbn [andb negb] in Htr'.
    inversion Htr'; split; reflexivity. }
  destruct Hcaps as [Hcap_src Hcap_dst].
  exists src', dst'.
  repeat split; try assumption.
Qed.

Example capacity_invariance_4 :
  exists src' dst', sl_cap src' = 4 /\ sl_cap dst' = 4 /\ sl_live src' = 0 /\ sl_live dst' = 2 /\ sl_model dst' = [10; 20].
Proof.
  pose proof (slots_capacity_invariant_relocation 4 0 100 10 20 ltac:(lia) ltac:(lia)) as H.
  cbv zeta in H.
  assert (E1 : slots_push_vacant (slots_alloc_vacant 0 4) 10 =
    Some (mkSlots 0 4 1 true true true [10] [10] None 0)) by reflexivity.
  rewrite E1 in H.
  assert (E2 : slots_push_vacant (mkSlots 0 4 1 true true true [10] [10] None 0) 20 =
    Some (mkSlots 0 4 2 true true true [10; 20] [10; 20] None 0)) by reflexivity.
  rewrite E2 in H.
  assert (E3 : slots_copy_representation (mkSlots 0 4 2 true true true [10; 20] [10; 20] None 0)
    (slots_alloc_vacant 100 4) 2 =
    Some (mkSlots 100 4 0 true true true [10; 20] [] (Some 0) 2)) by reflexivity.
  rewrite E3 in H.
  destruct H as [src' [dst' [_ [Hc1 [Hc2 [Hs [Hd Hm]]]]]]].
  exists src', dst'. repeat split; assumption.
Qed.

Example capacity_invariance_billion :
  exists src' dst', sl_cap src' = 1000000000 /\ sl_cap dst' = 1000000000 /\ sl_live src' = 0 /\ sl_live dst' = 2 /\ sl_model dst' = [10; 20].
Proof.
  pose proof (slots_capacity_invariant_relocation 1000000000 0 2000000000 10 20 ltac:(lia) ltac:(lia)) as H.
  cbv zeta in H.
  assert (E1 : slots_push_vacant (slots_alloc_vacant 0 1000000000) 10 =
    Some (mkSlots 0 1000000000 1 true true true [10] [10] None 0)) by reflexivity.
  rewrite E1 in H.
  assert (E2 : slots_push_vacant (mkSlots 0 1000000000 1 true true true [10] [10] None 0) 20 =
    Some (mkSlots 0 1000000000 2 true true true [10; 20] [10; 20] None 0)) by reflexivity.
  rewrite E2 in H.
  assert (E3 : slots_copy_representation (mkSlots 0 1000000000 2 true true true [10; 20] [10; 20] None 0)
    (slots_alloc_vacant 2000000000 1000000000) 2 =
    Some (mkSlots 2000000000 1000000000 0 true true true [10; 20] [] (Some 0) 2)) by reflexivity.
  rewrite E3 in H.
  destruct H as [src' [dst' [_ [Hc1 [Hc2 [Hs [Hd Hm]]]]]]].
  exists src', dst'. repeat split; assumption.
Qed.

End RuntimeOwnership.
