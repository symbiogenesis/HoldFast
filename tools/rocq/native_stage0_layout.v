(* SPDX-License-Identifier: Apache-2.0 *)
(* Lay out each [explicit frame](native_stage0_ir.v#IRFrame) in eight-byte
   units. Capability starts occupy even indices, each reserving the next
   unit as well. Place all scalar spills after them and pad the whole
   frame to a multiple of sixteen bytes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_frames.
Import NativeStage0IR StageFrames ListNotations.
Local Open Scope nat_scope.

Module StageLayout.

Definition pairs n := (n + 1) / 2.
Definition cells ks :=
  repeat SlotCap (2 * fee SlotCap ks) ++ repeat SlotInt (2 * pairs (fee SlotInt ks)).
Definition bytes (ks : list SlotKind) := 8 * length ks.
Definition reserve ks := bytes (cells ks).
Definition width k := match k with SlotCap => 2 | SlotInt => 1 end.

Fixpoint rank k ks i :=
  match ks, i with
  | h :: tail, S j => (if slot_kind_eqb k h then 1 else 0) + rank k tail j
  | _, _ => 0
  end.
Definition position ks k i :=
  match k with
  | SlotCap => 2 * rank SlotCap ks i
  | SlotInt => 2 * fee SlotCap ks + rank SlotInt ks i
  end.
Definition offset ks k i := 8 * position ks k i.

Lemma rank_below ks k i :
  nth_error ks i = Some k -> rank k ks i < fee k ks.
Proof.
  unfold fee. revert i. induction ks as [|h tail IH]; intros [|i] H; try discriminate.
  - injection H as ->. destruct k; cbn; lia.
  - specialize (IH i H). cbn [rank filter]. destruct (slot_kind_eqb k h); cbn [length]; lia.
Qed.

Lemma rank_before ks k i j :
  nth_error ks i = Some k -> i < j -> rank k ks i < rank k ks j.
Proof.
  revert i j. induction ks as [|h tail IH]; intros [|i] [|j] H L; try discriminate; try lia.
  - injection H as ->. destruct k; cbn [rank slot_kind_eqb]; lia.
  - specialize (IH i j H ltac:(lia)). cbn [rank]. lia.
Qed.

Lemma padding n : n <= 2 * pairs n <= n + 1.
Proof.
  unfold pairs. pose proof (Nat.div_mod (n+1) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (n+1) 2 ltac:(lia)). lia.
Qed.

Theorem footprint ks :
  reserve ks = 16 * (fee SlotCap ks + pairs (fee SlotInt ks)) /\
  let payload := 16 * fee SlotCap ks + 8 * fee SlotInt ks in
  payload <= reserve ks <= payload + 8.
Proof.
  unfold reserve, bytes, cells. rewrite length_app, !repeat_length.
  pose proof (padding (fee SlotInt ks)). cbn zeta. lia.
Qed.

Theorem geometry ks i k :
  nth_error ks i = Some k ->
  offset ks k i + 8 * width k <= reserve ks /\
  exists n, offset ks k i = 8 * width k * n.
Proof.
  intro H. pose proof (rank_below _ _ _ H) as R.
  pose proof (footprint ks) as [E S]. cbn zeta in S.
  destruct k; unfold offset, position, width.
  - split; [lia|exists (2 * fee SlotCap ks + rank SlotInt ks i); lia].
  - split; [lia|exists (rank SlotCap ks i); lia].
Qed.

Theorem separate ks i k j h :
  nth_error ks i = Some k -> nth_error ks j = Some h -> i <> j ->
  position ks k i + width k <= position ks h j \/ position ks h j + width h <= position ks k i.
Proof.
  intros A B D. pose proof (rank_below _ _ _ A). pose proof (rank_below _ _ _ B).
  destruct k,h; unfold position,width; try lia.
  all:
    destruct (Nat.lt_ge_cases i j);
    [pose proof (rank_before _ _ _ j A ltac:(lia)) | pose proof (rank_before _ _ _ i B ltac:(lia))]; lia.
Qed.

Theorem suspended ks i k sub j h :
  nth_error ks i = Some k -> nth_error sub j = Some h ->
  offset ks k i + 8 * width k <= reserve ks + offset sub h j /\
  reserve ks + offset sub h j + 8 * width h <= reserve ks + reserve sub /\
  exists n, reserve ks + offset sub h j = 8 * width h * n.
Proof.
  intros A B. destruct (geometry _ _ _ A) as [outer _], (geometry _ _ _ B) as [inner [n align]].
  destruct (footprint ks) as [size _]. split; [lia|]. split; [lia|].
  destruct h; unfold width in *.
  - exists (2 * (fee SlotCap ks + pairs (fee SlotInt ks)) + n). lia.
  - exists (fee SlotCap ks + pairs (fee SlotInt ks) + n). lia.
Qed.

Theorem storage ks i k :
  nth_error ks i = Some k -> nth_error (cells ks) (position ks k i) = Some k.
Proof.
  intro E. pose proof (rank_below _ _ _ E).
  destruct k; unfold cells, position.
  - rewrite nth_error_app2, repeat_length by (rewrite repeat_length; lia).
    apply nth_error_repeat. pose proof (padding (fee SlotInt ks)). lia.
  - rewrite nth_error_app1 by (rewrite repeat_length; lia).
    apply nth_error_repeat. lia.
Qed.

Fixpoint lower ks code :=
  match code with
  | IRSeq a b => IRSeq (lower ks a) (lower ks b)
  | IRBranch c a b => IRBranch c (lower ks a) (lower ks b)
  | IRLoop n c body => IRLoop n c (lower ks body)
  | IRFrame slots body => IRFrame (cells slots) (lower slots body)
  | IRSpillCap i r => IRSpillCap (position ks SlotCap i) r
  | IRSpillInt i r => IRSpillInt (position ks SlotInt i) r
  | IRReloadCap r i => IRReloadCap r (position ks SlotCap i)
  | IRReloadInt r i => IRReloadInt r (position ks SlotInt i)
  | _ => code
  end.

Definition link (env : FuncEnv) : FuncEnv :=
  fun f => let '(ks,body,r) := env f in (cells ks, lower ks body, r).

Lemma slot ks i k :
  check_slot_kind ks i k = true -> nth_error ks i = Some k.
Proof.
  unfold check_slot_kind. now destruct (nth_error ks i) as [[]|],k.
Qed.

Theorem typed code ks :
  wf_purecap_frame ks code = true -> wf_purecap_frame (cells ks) (lower ks code) = true.
Proof.
  revert ks. induction code; intros ks E; cbn [lower wf_purecap_frame] in *; try assumption;
    try (apply IHcode; assumption);
    try (apply andb_true_iff in E as [L R]; rewrite IHcode1, IHcode2 by assumption; reflexivity).
  all: apply slot, storage in E; unfold check_slot_kind; now rewrite E.
Qed.

Theorem peak_bytes env search code ks :
  peak (link env) bytes search (lower ks code) = peak env reserve search code.
Proof.
  revert code ks. induction search as [|d IH]; [reflexivity|].
  intros code ks. destruct code; cbn [peak lower]; try reflexivity; try now rewrite !IH.
  unfold link at 1. destruct (env callee) as [[[|k tail] body] src].
  - apply IH.
  - assert (H : reserve (k :: tail) > 0).
    { destruct (footprint (k :: tail)) as [_ P]. cbn zeta in P.
      unfold fee in P. destruct k; cbn [filter slot_kind_eqb length] in P; lia. }
    unfold reserve in H. destruct (cells (k :: tail)); [exact (False_rect _ (Nat.lt_irrefl 0 H))|reflexivity].
Qed.

End StageLayout.
