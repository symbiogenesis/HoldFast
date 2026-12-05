(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.

(* Declarative bit-level layout and lens algebra for [credits-reactive-layouts](../../docs/extensions/credits-reactive-layouts.md#declarative-bit-level-layouts). *)
Module LayoutLenses.

(* ================================================================= *)
(* Part 1: Bit-Range Storage Model and Disjointness                  *)
(* ================================================================= *)

Record BitRange : Type := mkBitRange {
  br_off : nat;
  br_width : nat;
}.

Definition in_range (idx : nat) (r : BitRange) : bool :=
  Nat.leb (br_off r) idx && Nat.ltb idx (br_off r + br_width r).

Definition ranges_disjoint (r1 r2 : BitRange) : Prop :=
  br_off r1 + br_width r1 <= br_off r2 \/
  br_off r2 + br_width r2 <= br_off r1.

Lemma ranges_disjoint_excl : forall r1 r2 idx,
  ranges_disjoint r1 r2 ->
  in_range idx r1 = true ->
  in_range idx r2 = false.
Proof.
  intros r1 r2 idx Hdisj H1.
  unfold in_range in *.
  rewrite Bool.andb_true_iff, Nat.leb_le, Nat.ltb_lt in H1.
  destruct (Nat.leb (br_off r2) idx) eqn:Hlo;
    destruct (Nat.ltb idx (br_off r2 + br_width r2)) eqn:Hhi; cbn; try reflexivity.
  apply Nat.leb_le in Hlo. apply Nat.ltb_lt in Hhi.
  destruct Hdisj as [H12 | H21]; exfalso; apply (Nat.lt_irrefl idx).
  - eapply Nat.lt_le_trans; [exact (proj2 H1) | eapply Nat.le_trans; [exact H12 | exact Hlo]].
  - eapply Nat.lt_le_trans; [exact Hhi | eapply Nat.le_trans; [exact H21 | exact (proj1 H1)]].
Qed.

(* Abstract bit memory mapping bit index -> bit value *)
Definition BitMem := nat -> bool.

Fixpoint read_bits_from (off width : nat) (mem : BitMem) : nat :=
  match width with
  | 0 => 0
  | S w' =>
      let bit := if mem off then 1 else 0 in
      bit + 2 * read_bits_from (S off) w' mem
  end.

Definition get_bits (r : BitRange) (mem : BitMem) : nat :=
  read_bits_from (br_off r) (br_width r) mem.

Definition set_bits (r : BitRange) (v : nat) (mem : BitMem) : BitMem :=
  fun idx =>
    if in_range idx r
    then Nat.odd (Nat.div v (Nat.pow 2 (idx - br_off r)))
    else mem idx.

(* ================================================================= *)
(* Part 2: Lens Frame, Overwrite, and Bounded-Range Round-Trip Laws  *)
(* ================================================================= *)

Lemma pow2_nonzero : forall k, Nat.pow 2 k <> 0.
Proof.
  intro k. apply Nat.pow_nonzero. discriminate.
Qed.

Lemma pow2_succ_step : forall off w mem,
  read_bits_from off (S w) mem =
  (if mem off then 1 else 0) + 2 * read_bits_from (S off) w mem.
Proof.
  reflexivity.
Qed.

Theorem get_bits_ext : forall w off m1 m2,
  (forall k, off <= k -> k < off + w -> m1 k = m2 k) ->
  read_bits_from off w m1 = read_bits_from off w m2.
Proof.
  induction w as [| w IH]; intros off m1 m2 Hext; cbn.
  - reflexivity.
  - rewrite (Hext off (Nat.le_refl off) (Nat.lt_add_pos_r _ _ (Nat.lt_0_succ w))).
    rewrite (IH (S off) m1 m2).
    + reflexivity.
    + intros k Hlo Hhi. apply Hext;
        [eapply Nat.le_trans; [apply Nat.le_succ_diag_r | exact Hlo] | rewrite Nat.add_succ_comm in Hhi; exact Hhi].
Qed.

Theorem get_set_other : forall r1 r2 v mem,
  ranges_disjoint r1 r2 ->
  get_bits r2 (set_bits r1 v mem) = get_bits r2 mem.
Proof.
  intros r1 r2 v mem Hdisj.
  unfold get_bits. apply get_bits_ext.
  intros k Hlo Hhi.
  unfold set_bits.
  assert (Hr2 : in_range k r2 = true).
  { unfold in_range. rewrite Bool.andb_true_iff, Nat.leb_le, Nat.ltb_lt. split; assumption. }
  assert (Hout : in_range k r1 = false).
  { apply ranges_disjoint_excl with (r1 := r2).
    - destruct Hdisj; [right | left]; assumption.
    - exact Hr2. }
  rewrite Hout. reflexivity.
Qed.

Theorem set_set_same : forall r v1 v2 mem idx,
  set_bits r v2 (set_bits r v1 mem) idx = set_bits r v2 mem idx.
Proof.
  intros r v1 v2 mem idx.
  unfold set_bits.
  destruct (in_range idx r); reflexivity.
Qed.

Lemma mod_two_mul_step : forall q m,
  m <> 0 ->
  (if Nat.odd q then 1 else 0) + 2 * (Nat.div q 2 mod m) = q mod (2 * m).
Proof.
  intros q m Hm.
  assert (Hbit : (if Nat.odd q then 1 else 0) = q mod 2).
  { rewrite <- Nat.bit0_mod. unfold Nat.odd. rewrite Nat.bit0_odd.
    destruct (Nat.testbit q 0); reflexivity. }
  rewrite Hbit.
  set (a := Nat.div (Nat.div q 2) m).
  set (b := Nat.div q 2 mod m).
  assert (Hq : q = (b * 2 + q mod 2) + a * (2 * m)).
  { pose proof (Nat.div_mod q 2 ltac:(discriminate)) as H1.
    pose proof (Nat.div_mod (Nat.div q 2) m Hm) as H2.
    fold a b in H2. rewrite H2 in H1.
    rewrite Nat.mul_add_distr_l, (Nat.mul_comm 2 (m * a)), (Nat.mul_comm 2 b) in H1.
    rewrite (Nat.mul_comm m a), <- Nat.mul_assoc, (Nat.mul_comm m 2) in H1.
    rewrite <- Nat.add_assoc, (Nat.add_comm (a * (2 * m))) in H1.
    exact H1. }
  replace (q mod (2 * m)) with (((b * 2 + q mod 2) + a * (2 * m)) mod (2 * m)) by (f_equal; symmetry; exact Hq).
  rewrite Nat.Div0.mod_add.
  rewrite (Nat.mod_small (b * 2 + q mod 2) (2 * m)).
  - unfold b. rewrite Nat.add_comm, Nat.mul_comm. reflexivity.
  - assert (Hb : b < m) by (apply Nat.mod_upper_bound; exact Hm).
    assert (Hr : q mod 2 < 2) by (apply Nat.mod_upper_bound; discriminate).
    eapply Nat.lt_le_trans; [apply Nat.add_lt_mono_l; exact Hr |].
    replace (b * 2 + 2) with (S b * 2) by (cbn; rewrite Nat.add_comm; reflexivity).
    rewrite (Nat.mul_comm 2 m). apply Nat.mul_le_mono_r. exact Hb.
Qed.

Lemma read_set_bits_exact : forall w off base v mem,
  base <= off ->
  read_bits_from off w (set_bits (mkBitRange base (off - base + w)) v mem) =
  (Nat.div v (Nat.pow 2 (off - base))) mod (Nat.pow 2 w).
Proof.
  induction w as [| w IH]; intros off base v mem Hle.
  - cbn [read_bits_from Nat.pow]. rewrite Nat.mod_1_r. reflexivity.
  - cbn [read_bits_from].
    assert (Hin : in_range off (mkBitRange base (off - base + S w)) = true).
    { unfold in_range. cbn [br_off br_width].
      rewrite Bool.andb_true_iff, Nat.leb_le, Nat.ltb_lt.
      split; [exact Hle |].
      rewrite Nat.add_assoc, (Nat.add_comm base (off - base)), Nat.sub_add by exact Hle.
      apply Nat.lt_add_pos_r, Nat.lt_0_succ. }
    unfold set_bits at 1. rewrite Hin. cbn [br_off].
    assert (Hrange : off - base + S w = S off - base + w).
    { rewrite Nat.add_succ_r, <- Nat.add_succ_l, <- (Nat.sub_succ_l base off Hle). reflexivity. }
    rewrite Hrange.
    rewrite IH by (apply le_S; exact Hle).
    replace (S off - base) with (S (off - base)) by (symmetry; apply Nat.sub_succ_l; exact Hle).
    set (q := Nat.div v (Nat.pow 2 (off - base))).
    assert (Hpow_eq : Nat.div v (Nat.pow 2 (S (off - base))) = Nat.div q 2).
    { unfold q. replace (Nat.pow 2 (S (off - base))) with (Nat.pow 2 (off - base) * 2)
        by (cbn [Nat.pow]; rewrite Nat.mul_comm; reflexivity).
      rewrite Nat.Div0.div_div. reflexivity. }
    rewrite Hpow_eq.
    change (Nat.pow 2 (S w)) with (2 * Nat.pow 2 w).
    apply mod_two_mul_step. apply pow2_nonzero.
Qed.

(* Reading the field after writing v recovers the low br_width r bits of v. *)
Theorem get_set_same : forall r v mem,
  get_bits r (set_bits r v mem) = v mod (Nat.pow 2 (br_width r)).
Proof.
  intros [off width] v mem.
  unfold get_bits; cbn.
  pose proof (read_set_bits_exact width off off v mem (Nat.le_refl off)) as H.
  rewrite Nat.sub_diag in H. cbn [Nat.pow] in H. rewrite Nat.div_1_r in H.
  exact H.
Qed.

(* ================================================================= *)
(* Part 3: Padding Zeroization and CHERI 128-Bit Capability Alignment*)
(* ================================================================= *)

Definition mask_declared (fields : list BitRange) (mem : BitMem) : BitMem :=
  fun idx =>
    if existsb (in_range idx) fields then mem idx else false.

Theorem zero_padding_preserves_field : forall r fields mem,
  In r fields ->
  get_bits r (mask_declared fields mem) = get_bits r mem.
Proof.
  intros r fields mem HIn.
  unfold get_bits. apply get_bits_ext.
  intros k Hlo Hhi.
  unfold mask_declared.
  assert (Hsome : existsb (in_range k) fields = true).
  { apply existsb_exists. exists r. split; [exact HIn |].
    unfold in_range. rewrite Bool.andb_true_iff, Nat.leb_le, Nat.ltb_lt. split; assumption. }
  rewrite Hsome. reflexivity.
Qed.

Theorem zero_padding_clears_pad_bit : forall fields mem idx,
  (forall r, In r fields -> in_range idx r = false) ->
  mask_declared fields mem idx = false.
Proof.
  intros fields mem idx Hout.
  unfold mask_declared.
  destruct (existsb (in_range idx) fields) eqn:Hex; [| reflexivity].
  apply existsb_exists in Hex. destruct Hex as [r [HIn Htrue]].
  rewrite (Hout r HIn) in Htrue. discriminate.
Qed.

Definition cheri_cap_aligned (r : BitRange) : Prop :=
  Nat.modulo (br_off r) 128 = 0 /\ br_width r = 128.

Theorem cheri_cap_disjoint_from_header : forall hdr cap,
  br_off hdr + br_width hdr <= 128 ->
  br_off cap >= 128 ->
  cheri_cap_aligned cap ->
  ranges_disjoint hdr cap.
Proof.
  intros hdr cap Hhdr Hcap _.
  left. eapply Nat.le_trans; [exact Hhdr | exact Hcap].
Qed.

End LayoutLenses.
