(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith ZArith.ZArith Lia.
From Stdlib Require Numbers.DecimalString.
Import ListNotations.

(* Model [scalar operations](../../docs/language/first-release.md#primitive-semantics)
   and [text processing](../../docs/language/first-release.md#bytes-and-text) with bounded storage. *)
Module RuntimePrimitives.

(* Exact, checked and modular integer operations *)

Open Scope Z_scope.

Record IntWidth : Type := mkWidth {
  w_bits : nat;
  w_signed : bool;
  w_bits_pos : (0 < Z.of_nat w_bits)%Z;
}.

Inductive ArithError : Type :=
| ErrOverflow
| ErrZeroDivisor
| ErrInvalidShift.

Inductive ConvError : Type :=
| ErrOutOfRange.

Inductive ArithResult (A E : Type) : Type :=
| ResOk (val : A)
| ResErr (err : E).

Arguments ResOk {A E} _.
Arguments ResErr {A E} _.

Definition modulus (w : IntWidth) : Z :=
  Z.pow 2 (Z.of_nat (w_bits w)).

Lemma modulus_pos : forall w, 0 < modulus w.
Proof.
  intro w. unfold modulus.
  apply Z.pow_pos_nonneg; [lia | apply Nat2Z.is_nonneg].
Qed.

Definition half_modulus (w : IntWidth) : Z :=
  Z.pow 2 (Z.of_nat (w_bits w) - 1).

Lemma half_modulus_pos : forall w, 0 < half_modulus w.
Proof.
  intro w. unfold half_modulus.
  apply Z.pow_pos_nonneg; [lia |].
  pose proof (w_bits_pos w). lia.
Qed.

Lemma modulus_eq_twice_half : forall w,
  modulus w = 2 * half_modulus w.
Proof.
  intro w. unfold modulus, half_modulus.
  pose proof (w_bits_pos w) as Hpos.
  replace (Z.of_nat (w_bits w)) with (1 + (Z.of_nat (w_bits w) - 1)) at 1 by lia.
  rewrite Z.pow_add_r by lia.
  simpl. ring.
Qed.

Definition width_lo (w : IntWidth) : Z :=
  if w_signed w then - half_modulus w else 0.

Definition width_hi (w : IntWidth) : Z :=
  if w_signed w then half_modulus w - 1 else modulus w - 1.

Lemma width_lo_le_hi : forall w, width_lo w <= width_hi w.
Proof.
  intro w. unfold width_lo, width_hi.
  pose proof (modulus_pos w).
  pose proof (half_modulus_pos w).
  destruct (w_signed w); lia.
Qed.

Lemma width_span_eq_modulus : forall w,
  width_hi w - width_lo w + 1 = modulus w.
Proof.
  intro w. unfold width_lo, width_hi.
  pose proof (modulus_eq_twice_half w).
  destruct (w_signed w); lia.
Qed.

Definition in_range (w : IntWidth) (x : Z) : bool :=
  (width_lo w <=? x) && (x <=? width_hi w).

Lemma in_range_iff : forall w x,
  in_range w x = true <-> width_lo w <= x <= width_hi w.
Proof.
  intros w x. unfold in_range.
  rewrite andb_true_iff, !Z.leb_le. reflexivity.
Qed.

Definition wrap_bits (w : IntWidth) (x : Z) : Z :=
  width_lo w + Z.modulo (x - width_lo w) (modulus w).

Definition clamp_range (w : IntWidth) (x : Z) : Z :=
  if x <? width_lo w then width_lo w
  else if width_hi w <? x then width_hi w
  else x.

Definition checked_exact (w : IntWidth) (exact : Z) : ArithResult Z ArithError :=
  if in_range w exact then ResOk exact else ResErr ErrOverflow.

Definition checked_add (w : IntWidth) (a b : Z) : ArithResult Z ArithError :=
  checked_exact w (a + b).

Definition checked_sub (w : IntWidth) (a b : Z) : ArithResult Z ArithError :=
  checked_exact w (a - b).

Definition checked_mul (w : IntWidth) (a b : Z) : ArithResult Z ArithError :=
  checked_exact w (a * b).

Definition checked_neg (w : IntWidth) (a : Z) : ArithResult Z ArithError :=
  checked_exact w (- a).

Definition checked_div (w : IntWidth) (a b : Z) : ArithResult Z ArithError :=
  if b =? 0 then ResErr ErrZeroDivisor
  else checked_exact w (Z.quot a b).

Definition checked_rem (w : IntWidth) (a b : Z) : ArithResult Z ArithError :=
  if b =? 0 then ResErr ErrZeroDivisor
  else ResOk (Z.rem a b).

Definition checked_shl (w : IntWidth) (a count : Z) : ArithResult Z ArithError :=
  if (count <? 0) || (Z.of_nat (w_bits w) <=? count) then ResErr ErrInvalidShift
  else checked_exact w (a * Z.pow 2 count).

Definition checked_shr (w : IntWidth) (a count : Z) : ArithResult Z ArithError :=
  if (count <? 0) || (Z.of_nat (w_bits w) <=? count) then ResErr ErrInvalidShift
  else ResOk (Z.div a (Z.pow 2 count)).

Definition wrapping_add (w : IntWidth) (a b : Z) : Z := wrap_bits w (a + b).
Definition wrapping_sub (w : IntWidth) (a b : Z) : Z := wrap_bits w (a - b).
Definition wrapping_mul (w : IntWidth) (a b : Z) : Z := wrap_bits w (a * b).
Definition wrapping_neg (w : IntWidth) (a : Z) : Z := wrap_bits w (- a).

Definition saturating_add (w : IntWidth) (a b : Z) : Z := clamp_range w (a + b).
Definition saturating_sub (w : IntWidth) (a b : Z) : Z := clamp_range w (a - b).
Definition saturating_mul (w : IntWidth) (a b : Z) : Z := clamp_range w (a * b).
Definition saturating_neg (w : IntWidth) (a : Z) : Z := clamp_range w (- a).

Definition try_from (dst : IntWidth) (x : Z) : ArithResult Z ConvError :=
  if in_range dst x then ResOk x else ResErr ErrOutOfRange.

Theorem trunc_div_rem_identity : forall a b,
  b <> 0 ->
  a = b * Z.quot a b + Z.rem a b /\ Z.abs (Z.rem a b) < Z.abs b.
Proof.
  intros a b Hb.
  split.
  - apply Z.quot_rem'.
  - apply Z.rem_bound_abs. exact Hb.
Qed.

Theorem checked_add_sound : forall w a b,
  checked_add w a b =
  if in_range w (a + b) then ResOk (a + b) else ResErr ErrOverflow.
Proof.
  intros w a b. reflexivity.
Qed.

Theorem checked_sub_sound : forall w a b,
  checked_sub w a b =
  if in_range w (a - b) then ResOk (a - b) else ResErr ErrOverflow.
Proof.
  intros w a b. reflexivity.
Qed.

Theorem checked_mul_sound : forall w a b,
  checked_mul w a b =
  if in_range w (a * b) then ResOk (a * b) else ResErr ErrOverflow.
Proof.
  intros w a b. reflexivity.
Qed.

Theorem checked_div_zero_before_overflow : forall w a,
  checked_div w a 0 = ResErr ErrZeroDivisor /\
  checked_rem w a 0 = ResErr ErrZeroDivisor /\
  (w_signed w = true ->
   checked_div w (width_lo w) (-1) = ResErr ErrOverflow /\
   checked_rem w (width_lo w) (-1) = ResOk 0).
Proof.
  intros w a.
  split; [unfold checked_div; simpl; reflexivity |].
  split; [unfold checked_rem; simpl; reflexivity |].
  intro Hsig.
  split.
  - unfold checked_div, checked_exact.
    change (-1 =? 0) with false. simpl.
    unfold width_lo. rewrite Hsig.
    assert (Hq : Z.quot (- half_modulus w) (-1) = half_modulus w).
    { replace (-1) with (- (1)) by reflexivity.
      rewrite Z.quot_opp_l by lia.
      rewrite Z.quot_opp_r by lia.
      rewrite Z.quot_1_r. lia. }
    rewrite Hq.
    assert (Hout : in_range w (half_modulus w) = false).
    { unfold in_range, width_lo, width_hi. rewrite Hsig.
      apply andb_false_iff. right. apply Z.leb_gt. lia. }
    rewrite Hout. reflexivity.
  - unfold checked_rem.
    change (-1 =? 0) with false. simpl.
    unfold width_lo. rewrite Hsig.
    replace (-1) with (- (1)) by reflexivity.
    rewrite Z.rem_opp_l by lia.
    rewrite Z.rem_opp_r by lia.
    rewrite Z.rem_1_r. reflexivity.
Qed.

Theorem wrapping_in_range : forall w x,
  in_range w (wrap_bits w x) = true /\
  (in_range w x = true -> wrap_bits w x = x).
Proof.
  intros w x.
  pose proof (modulus_pos w) as Hmod.
  pose proof (width_span_eq_modulus w) as Hspan.
  split.
  - apply in_range_iff.
    unfold wrap_bits.
    pose proof (Z.mod_pos_bound (x - width_lo w) (modulus w) Hmod).
    lia.
  - intro Hin.
    apply in_range_iff in Hin.
    unfold wrap_bits.
    rewrite Z.mod_small by lia.
    lia.
Qed.

Theorem saturating_in_range_and_exact : forall w x,
  in_range w (clamp_range w x) = true /\
  (in_range w x = true -> clamp_range w x = x) /\
  (x < width_lo w -> clamp_range w x = width_lo w) /\
  (width_hi w < x -> clamp_range w x = width_hi w).
Proof.
  intros w x.
  pose proof (width_lo_le_hi w) as Hlohi.
  unfold clamp_range.
  repeat split.
  - apply in_range_iff.
    destruct (x <? width_lo w) eqn:Hlt; [| destruct (width_hi w <? x) eqn:Hgt].
    + lia.
    + lia.
    + apply Z.ltb_ge in Hlt. apply Z.ltb_ge in Hgt. lia.
  - intro Hin. apply in_range_iff in Hin.
    destruct (x <? width_lo w) eqn:Hlt.
    + apply Z.ltb_lt in Hlt. lia.
    + destruct (width_hi w <? x) eqn:Hgt.
      * apply Z.ltb_lt in Hgt. lia.
      * reflexivity.
  - intro Hlt.
    destruct (x <? width_lo w) eqn:E; [reflexivity |].
    apply Z.ltb_ge in E. lia.
  - intro Hgt.
    destruct (x <? width_lo w) eqn:E1.
    + apply Z.ltb_lt in E1. lia.
    + destruct (width_hi w <? x) eqn:E2; [reflexivity |].
      apply Z.ltb_ge in E2. lia.
Qed.

Theorem checked_shift_sound : forall w a count,
  ((count < 0 \/ Z.of_nat (w_bits w) <= count) ->
   checked_shl w a count = ResErr ErrInvalidShift /\
   checked_shr w a count = ResErr ErrInvalidShift) /\
  (0 <= count < Z.of_nat (w_bits w) ->
   checked_shl w a count = checked_exact w (a * Z.pow 2 count) /\
   checked_shr w a count = ResOk (Z.div a (Z.pow 2 count))).
Proof.
  intros w a count. split.
  - intros [Hneg | Hbig].
    + assert (Hflag : (count <? 0) || (Z.of_nat (w_bits w) <=? count) = true).
      { apply orb_true_iff. left. apply Z.ltb_lt. exact Hneg. }
      unfold checked_shl, checked_shr. rewrite Hflag. split; reflexivity.
    + assert (Hflag : (count <? 0) || (Z.of_nat (w_bits w) <=? count) = true).
      { apply orb_true_iff. right. apply Z.leb_le. exact Hbig. }
      unfold checked_shl, checked_shr. rewrite Hflag. split; reflexivity.
  - intros [Hlo Hhi].
    assert (Hflag : (count <? 0) || (Z.of_nat (w_bits w) <=? count) = false).
    { apply orb_false_iff. split; [apply Z.ltb_ge | apply Z.leb_gt]; lia. }
    unfold checked_shl, checked_shr. rewrite Hflag. split; reflexivity.
Qed.

Theorem widening_from_exact : forall src dst x,
  width_lo dst <= width_lo src ->
  width_hi src <= width_hi dst ->
  in_range src x = true ->
  in_range dst x = true /\
  wrap_bits dst x = x /\
  try_from dst x = ResOk x.
Proof.
  intros src dst x Hlo Hhi Hin.
  apply in_range_iff in Hin.
  assert (Hdst : in_range dst x = true).
  { apply in_range_iff. lia. }
  repeat split.
  - exact Hdst.
  - exact (proj2 (wrapping_in_range dst x) Hdst).
  - unfold try_from. rewrite Hdst. reflexivity.
Qed.

Theorem try_from_range_sound : forall dst x,
  (in_range dst x = true -> try_from dst x = ResOk x) /\
  (in_range dst x = false -> try_from dst x = ResErr ErrOutOfRange).
Proof.
  intros dst x. unfold try_from. split; intro H; rewrite H; reflexivity.
Qed.

(* Unicode scalars and strict UTF-8 validation *)

Close Scope Z_scope.
Open Scope N_scope.

Definition is_unicode_scalar (c : N) : bool :=
  (c <=? 1114111) && negb ((55296 <=? c) && (c <=? 57343)).

Definition char_try_from_u32 (c : N) : ArithResult N ConvError :=
  if is_unicode_scalar c then ResOk c else ResErr ErrOutOfRange.

Theorem char_scalar_boundaries :
  is_unicode_scalar 0 = true /\
  is_unicode_scalar 55295 = true /\
  is_unicode_scalar 55296 = false /\
  is_unicode_scalar 57343 = false /\
  is_unicode_scalar 57344 = true /\
  is_unicode_scalar 1114111 = true /\
  is_unicode_scalar 1114112 = false /\
  char_try_from_u32 55296 = ResErr ErrOutOfRange /\
  char_try_from_u32 1114111 = ResOk 1114111.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Fixpoint utf8_check_loop (bs : list N) (remaining low high : N) {struct bs} : bool :=
  match bs with
  | [] => remaining =? 0
  | b :: tail =>
      match remaining with
      | 0 =>
          if b <? 128 then utf8_check_loop tail 0 0 0
          else if b <? 194 then false
          else if b <? 224 then utf8_check_loop tail 1 128 191
          else if b <? 240 then
            utf8_check_loop tail 2
              (if b =? 224 then 160 else 128)
              (if b =? 237 then 159 else 191)
          else if b <=? 244 then
            utf8_check_loop tail 3
              (if b =? 240 then 144 else 128)
              (if b =? 244 then 143 else 191)
          else false
      | _ =>
          (low <=? b) && (b <=? high) && utf8_check_loop tail (remaining - 1) 128 191
      end
  end.

Definition valid_utf8 (bs : list N) : bool :=
  utf8_check_loop bs 0 0 0.

(* Each [chunk](../../docs/language/first-release.md#ordered-utf-8-validation)
   acts on all possible incoming states. Only the final test requires Ready. *)
Inductive Utf8State :=
| Ready | Reject | Need1 | Need2 | Need3 | AfterE0 | AfterED | AfterF0 | AfterF4.

Definition utf8_step (s : Utf8State) (b : N) : Utf8State :=
  let cont lo hi next := if (lo <=? b) && (b <=? hi) then next else Reject in
  match s with
  | Ready =>
      if b <? 128 then Ready
      else if b <? 194 then Reject
      else if b <? 224 then Need1
      else if b <? 240 then
        if b =? 224 then AfterE0 else if b =? 237 then AfterED else Need2
      else if b <=? 244 then
        if b =? 240 then AfterF0 else if b =? 244 then AfterF4 else Need3
      else Reject
  | Reject => Reject
  | Need1 => cont 128 191 Ready
  | Need2 => cont 128 191 Need1
  | Need3 => cont 128 191 Need2
  | AfterE0 => cont 160 191 Need1
  | AfterED => cont 128 159 Need1
  | AfterF0 => cont 144 191 Need2
  | AfterF4 => cont 128 143 Need2
  end.

Definition utf8_finish (s : Utf8State) : bool :=
  match s with Ready => true | _ => false end.

Definition utf8_resume s bs :=
  match s with
  | Ready => valid_utf8 bs
  | Reject => false
  | Need1 => utf8_check_loop bs 1 128 191
  | Need2 => utf8_check_loop bs 2 128 191
  | Need3 => utf8_check_loop bs 3 128 191
  | AfterE0 => utf8_check_loop bs 2 160 191
  | AfterED => utf8_check_loop bs 2 128 159
  | AfterF0 => utf8_check_loop bs 3 144 191
  | AfterF4 => utf8_check_loop bs 3 128 143
  end.

Lemma utf8_resume_step s b bs :
  utf8_resume (utf8_step s b) bs = utf8_resume s (b :: bs).
Proof.
  destruct s; cbn [utf8_step utf8_resume valid_utf8 utf8_check_loop].
  - destruct (b <? 128), (b <? 194), (b <? 224); try reflexivity.
    destruct (b <? 240).
    + destruct (b =? 224) eqn:A, (b =? 237) eqn:B; try reflexivity.
      apply N.eqb_eq in A, B. lia.
    + destruct (b <=? 244); [|reflexivity].
      destruct (b =? 240) eqn:A, (b =? 244) eqn:B; try reflexivity.
      apply N.eqb_eq in A, B. lia.
  - reflexivity.
  - destruct ((128 <=? b) && (b <=? 191)); [destruct bs|]; reflexivity.
  - destruct ((128 <=? b) && (b <=? 191)); reflexivity.
  - destruct ((128 <=? b) && (b <=? 191)); reflexivity.
  - destruct ((160 <=? b) && (b <=? 191)); reflexivity.
  - destruct ((128 <=? b) && (b <=? 159)); reflexivity.
  - destruct ((144 <=? b) && (b <=? 191)); reflexivity.
  - destruct ((128 <=? b) && (b <=? 143)); reflexivity.
Qed.

Definition utf8_chunk (bs : list N) s := fold_left utf8_step bs s.
Definition Utf8Summary := Utf8State -> Utf8State.
Definition utf8_join (p q : Utf8Summary) : Utf8Summary := fun s => q (p s).

Theorem utf8_chunk_correct bs s :
  utf8_finish (utf8_chunk bs s) = utf8_resume s bs.
Proof.
  revert s. induction bs as [|b bs IH]; intro s.
  - destruct s; reflexivity.
  - rewrite <- utf8_resume_step. apply IH.
Qed.

Theorem utf8_join_correct xs ys s :
  utf8_join (utf8_chunk xs) (utf8_chunk ys) s = utf8_chunk (xs ++ ys) s.
Proof. symmetry. apply fold_left_app. Qed.

Theorem utf8_join_laws (p q r : Utf8Summary) :
  utf8_join (utf8_chunk []) p = p /\ utf8_join p (utf8_chunk []) = p /\
  utf8_join (utf8_join p q) r = utf8_join p (utf8_join q r).
Proof. repeat split; reflexivity. Qed.

Inductive Utf8Tree :=
| Utf8Leaf (bytes : list N)
| Utf8Fork (l r : Utf8Tree).

Fixpoint utf8_bytes t :=
  match t with
  | Utf8Leaf bs => bs
  | Utf8Fork l r => utf8_bytes l ++ utf8_bytes r
  end.

Fixpoint utf8_reduce t : Utf8Summary :=
  match t with
  | Utf8Leaf bs => utf8_chunk bs
  | Utf8Fork l r => utf8_join (utf8_reduce l) (utf8_reduce r)
  end.

Lemma utf8_tree_action t s : utf8_reduce t s = utf8_chunk (utf8_bytes t) s.
Proof.
  revert s. induction t as [bs|l L r R]; intro s; [reflexivity|].
  cbn [utf8_reduce utf8_bytes]. unfold utf8_join. rewrite R, L. apply utf8_join_correct.
Qed.

Theorem utf8_ordered_validation t :
  utf8_finish (utf8_reduce t Ready) = valid_utf8 (utf8_bytes t).
Proof. rewrite utf8_tree_action, utf8_chunk_correct. reflexivity. Qed.

Lemma utf8_check_loop_app_at_boundary : forall prefix suffix remaining low high,
  utf8_check_loop prefix remaining low high = true ->
  utf8_check_loop (prefix ++ suffix) remaining low high =
    valid_utf8 suffix.
Proof.
  induction prefix as [| b prefix IH]; intros suffix remaining low high Hprefix.
  - cbn [app utf8_check_loop] in *.
    apply N.eqb_eq in Hprefix. subst remaining.
    destruct suffix; reflexivity.
  - destruct remaining; cbn [app utf8_check_loop] in *.
    + destruct (b <? 128); [now apply IH |].
      destruct (b <? 194); [discriminate |].
      destruct (b <? 224); [now apply IH |].
      destruct (b <? 240); [now apply IH |].
      destruct (b <=? 244); [now apply IH | discriminate].
    + destruct (low <=? b), (b <=? high); cbn in Hprefix |- *;
        try discriminate.
      now apply IH.
Qed.

Theorem utf8_boundary_controls :
  valid_utf8 [] = true /\
  valid_utf8 [0] = true /\
  valid_utf8 [97; 0; 98] = true /\
  valid_utf8 [195; 169] = true /\
  valid_utf8 [226; 130; 172] = true /\
  valid_utf8 [240; 159; 152; 128] = true /\
  valid_utf8 [192; 128] = false /\
  valid_utf8 [237; 160; 128] = false /\
  valid_utf8 [195] = false /\
  valid_utf8 [244; 144; 128; 128] = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(* TextBuilder, u8 formatting and bounded word counts *)

Record TextBuilderState : Type := mkTB {
  tb_cap : N;
  tb_len : N;
  tb_bytes : list N;
}.

Inductive CapacityError : Type :=
| ErrCapacityExhausted.

Definition tb_empty (cap : N) : TextBuilderState :=
  mkTB cap 0 [].

Definition tb_valid (tb : TextBuilderState) : Prop :=
  tb_len tb <= tb_cap tb /\
  N.of_nat (length (tb_bytes tb)) = tb_len tb /\
  valid_utf8 (tb_bytes tb) = true.

Definition tb_write (tb : TextBuilderState) (chunk : list N)
  : ArithResult TextBuilderState CapacityError :=
  let next_len := tb_len tb + N.of_nat (length chunk) in
  if (next_len <=? tb_cap tb) && valid_utf8 chunk
  then ResOk (mkTB (tb_cap tb) next_len (tb_bytes tb ++ chunk))
  else ResErr ErrCapacityExhausted.

Lemma tb_empty_valid : forall cap, tb_valid (tb_empty cap).
Proof.
  intro cap. unfold tb_valid, tb_empty. simpl.
  repeat split; try lia; reflexivity.
Qed.

Theorem tb_write_exact_fit : forall tb chunk,
  tb_valid tb ->
  valid_utf8 (tb_bytes tb ++ chunk) = true ->
  tb_len tb + N.of_nat (length chunk) = tb_cap tb ->
  exists tb',
    tb_write tb chunk = ResOk tb' /\
    tb_cap tb' = tb_cap tb /\
    tb_len tb' = tb_cap tb /\
    tb_bytes tb' = tb_bytes tb ++ chunk /\
    tb_valid tb'.
Proof.
  intros tb chunk [Hlen [Hcount Hutf8]] Hchunk_utf8 Hfit.
  unfold tb_write.
  assert (Hleb : (tb_len tb + N.of_nat (length chunk) <=? tb_cap tb) = true).
  { apply N.leb_le. lia. }
  assert (Hchunk : valid_utf8 chunk = true).
  { rewrite <- (utf8_check_loop_app_at_boundary (tb_bytes tb) chunk 0 0 0 Hutf8).
    exact Hchunk_utf8. }
  rewrite Hleb, Hchunk.
  eexists.
  split; [reflexivity |].
  split; [reflexivity |].
  split; [exact Hfit |].
  split; [reflexivity |].
  unfold tb_valid. simpl.
  split; [lia |].
  split; [rewrite length_app, Nat2N.inj_add, Hcount; reflexivity |].
  exact Hchunk_utf8.
Qed.

Theorem tb_write_exhaustion_preserves_state : forall tb chunk,
  tb_cap tb < tb_len tb + N.of_nat (length chunk) ->
  tb_write tb chunk = ResErr ErrCapacityExhausted.
Proof.
  intros tb chunk Hover.
  unfold tb_write.
  assert (Hleb : (tb_len tb + N.of_nat (length chunk) <=? tb_cap tb) = false).
  { apply N.leb_gt. exact Hover. }
  rewrite Hleb. reflexivity.
Qed.

Theorem tb_write_rejects_malformed_chunk : forall tb chunk,
  valid_utf8 chunk = false ->
  tb_write tb chunk = ResErr ErrCapacityExhausted.
Proof.
  intros tb chunk Hmalformed.
  unfold tb_write. rewrite Hmalformed, andb_false_r. reflexivity.
Qed.

(* A formatter produces a fixed list of complete chunks after evaluating the
   holes. Check each boundary, including when two malformed chunks would
   happen to make a valid scalar together. *)
Fixpoint tb_preflight (room : N) (chunks : list (list N)) : bool :=
  match chunks with
  | [] => true
  | chunk :: rest =>
      let n := N.of_nat (length chunk) in
      (n <=? room) && valid_utf8 chunk && tb_preflight (room - n) rest
  end.

Fixpoint tb_stream (tb : TextBuilderState) (chunks : list (list N))
  : option TextBuilderState :=
  match chunks with
  | [] => Some tb
  | chunk :: rest =>
      match tb_write tb chunk with
      | ResOk next => tb_stream next rest
      | ResErr _ => None
      end
  end.

Definition tb_extend (tb : TextBuilderState) (bytes : list N) :=
  mkTB (tb_cap tb) (tb_len tb + N.of_nat (length bytes)) (tb_bytes tb ++ bytes).

Lemma tb_stream_checked : forall chunks tb,
  tb_len tb <= tb_cap tb ->
  tb_stream tb chunks =
    if tb_preflight (tb_cap tb - tb_len tb) chunks
    then Some (tb_extend tb (concat chunks)) else None.
Proof.
  induction chunks as [|chunk rest IH]; intros [cap len bytes] Hlen.
  - cbn [tb_stream tb_preflight concat tb_extend tb_len tb_cap tb_bytes].
    unfold tb_extend. cbn. now rewrite N.add_0_r, app_nil_r.
  - cbn [tb_stream tb_preflight]. unfold tb_write.
    cbn [tb_cap tb_len tb_bytes] in *.
    replace (N.of_nat (length chunk) <=? cap - len)
      with (len + N.of_nat (length chunk) <=? cap)
      by (apply Bool.eq_true_iff_eq; rewrite !N.leb_le; lia).
    destruct (len + N.of_nat (length chunk) <=? cap) eqn:Hfit;
      destruct (valid_utf8 chunk); cbn [andb]; try reflexivity.
    apply N.leb_le in Hfit.
    rewrite IH by exact Hfit.
    cbn [tb_cap tb_len concat].
    rewrite N.sub_add_distr.
    unfold tb_extend. cbn [tb_cap tb_len tb_bytes].
    now rewrite length_app, Nat2N.inj_add, N.add_assoc, app_assoc.
Qed.

Lemma tb_preflight_complete : forall chunks room,
  tb_preflight room chunks = true ->
  N.of_nat (length (concat chunks)) <= room /\ valid_utf8 (concat chunks) = true.
Proof.
  induction chunks as [|chunk rest IH]; intros room H.
  - split; [apply N.le_0_l | reflexivity].
  - cbn [tb_preflight] in H. rewrite !andb_true_iff in H.
    destruct H as [[Hlen Hvalid] Hrest]. apply N.leb_le in Hlen.
    destruct (IH _ Hrest) as [Hbound Hutf8]. cbn [concat]. split.
    + rewrite length_app, Nat2N.inj_add. lia.
    + rewrite <- (utf8_check_loop_app_at_boundary chunk (concat rest) 0 0 0 Hvalid) in Hutf8.
      exact Hutf8.
Qed.

Definition tb_staged (tb : TextBuilderState) (chunks : list (list N)) :=
  match tb_stream (tb_empty (tb_cap tb - tb_len tb)) chunks with
  | None => None
  | Some scratch =>
      match tb_write tb (tb_bytes scratch) with
      | ResOk result => Some result
      | ResErr _ => None
      end
  end.

(* The direct path enters the writing pass only when every append will
   succeed. On failure it never calls the writer, even for a fitting prefix. *)
Theorem tb_write_preflight_equivalent : forall tb chunks,
  tb_len tb <= tb_cap tb ->
  let ready := tb_preflight (tb_cap tb - tb_len tb) chunks in
  (if ready then tb_stream tb chunks else None) = tb_staged tb chunks /\
  (ready = true -> tb_stream tb chunks = Some (tb_extend tb (concat chunks))).
Proof.
  intros tb chunks Hlen ready. unfold ready, tb_staged.
  rewrite tb_stream_checked by exact Hlen.
  rewrite tb_stream_checked by apply N.le_0_l.
  cbn [tb_empty tb_len tb_cap]. rewrite N.sub_0_r.
  destruct (tb_preflight (tb_cap tb - tb_len tb) chunks) eqn:H.
  - destruct (tb_preflight_complete _ _ H) as [Hbound Hvalid].
    split; [|reflexivity].
    unfold tb_extend, tb_write. cbn [tb_empty tb_bytes app].
    assert (Hfit : (tb_len tb + N.of_nat (length (concat chunks)) <=? tb_cap tb) = true)
      by (apply N.leb_le; lia).
    now rewrite Hfit, Hvalid.
  - split; [reflexivity | discriminate].
Qed.

Definition ascii_digit (d : N) : N := 48 + d.

Definition format_u8_dec (x : N) : list N :=
  if x <? 10 then [ascii_digit x]
  else if x <? 100 then [ascii_digit (x / 10); ascii_digit (x mod 10)]
  else [ascii_digit (x / 100); ascii_digit ((x / 10) mod 10); ascii_digit (x mod 10)].

Definition decimal_ascii_bytes (x : N) : list N :=
  map Ascii.N_of_ascii
    (String.list_ascii_of_string (DecimalString.NilZero.string_of_uint (N.to_uint x))).

Theorem format_u8_dec_exact : forall x,
  x <= 255 -> format_u8_dec x = decimal_ascii_bytes x.
Proof.
  intros x Hx.
  set (bytes := map N.of_nat (seq 0 256)).
  assert (Hall : map format_u8_dec bytes = map decimal_ascii_bytes bytes) by reflexivity.
  apply (ext_in_map Hall x).
  unfold bytes. apply in_map_iff. exists (N.to_nat x).
  split; [apply N2Nat.id | apply in_seq; lia].
Qed.

Lemma ascii_digit_valid_utf8 : forall d,
  d < 10 -> valid_utf8 [ascii_digit d] = true.
Proof.
  intros d Hd.
  unfold valid_utf8, ascii_digit. cbn [utf8_check_loop].
  destruct (48 + d <? 128) eqn:Hlt; [reflexivity | apply N.ltb_ge in Hlt; lia].
Qed.

Lemma ascii_digits2_valid_utf8 : forall d1 d2,
  d1 < 10 -> d2 < 10 -> valid_utf8 [ascii_digit d1; ascii_digit d2] = true.
Proof.
  intros d1 d2 Hd1 Hd2.
  unfold valid_utf8, ascii_digit. cbn [utf8_check_loop].
  destruct (48 + d1 <? 128) eqn:H1; [| apply N.ltb_ge in H1; lia].
  destruct (48 + d2 <? 128) eqn:H2; [reflexivity | apply N.ltb_ge in H2; lia].
Qed.

Lemma ascii_digits3_valid_utf8 : forall d1 d2 d3,
  d1 < 10 -> d2 < 10 -> d3 < 10 ->
  valid_utf8 [ascii_digit d1; ascii_digit d2; ascii_digit d3] = true.
Proof.
  intros d1 d2 d3 Hd1 Hd2 Hd3.
  unfold valid_utf8, ascii_digit. cbn [utf8_check_loop].
  destruct (48 + d1 <? 128) eqn:H1; [| apply N.ltb_ge in H1; lia].
  destruct (48 + d2 <? 128) eqn:H2; [| apply N.ltb_ge in H2; lia].
  destruct (48 + d3 <? 128) eqn:H3; [reflexivity | apply N.ltb_ge in H3; lia].
Qed.

Theorem format_u8_dec_valid_utf8_and_bounded : forall x,
  x <= 255 ->
  valid_utf8 (format_u8_dec x) = true /\
  1 <= N.of_nat (length (format_u8_dec x)) <= 3.
Proof.
  intros x Hx.
  unfold format_u8_dec.
  destruct (x <? 10) eqn:H1.
  - apply N.ltb_lt in H1. split.
    + apply ascii_digit_valid_utf8. exact H1.
    + simpl. lia.
  - destruct (x <? 100) eqn:H2.
    + apply N.ltb_lt in H2. split.
      * apply ascii_digits2_valid_utf8.
        -- apply N.Div0.div_lt_upper_bound; lia.
        -- apply N.mod_lt; lia.
      * simpl. lia.
    + apply N.ltb_ge in H2. split.
      * apply ascii_digits3_valid_utf8.
        -- apply N.Div0.div_lt_upper_bound; lia.
        -- apply N.mod_lt; lia.
        -- apply N.mod_lt; lia.
      * simpl. lia.
Qed.

(* Only the encoders below can bypass exact measurement. Literal lengths are
   byte lengths and the checker supplies complete UTF-8 literals. *)
Inductive tb_bound : list N -> N -> Prop :=
| tb_literal bytes : valid_utf8 bytes = true ->
    tb_bound bytes (N.of_nat (length bytes))
| tb_decimal x : x <= 255 -> tb_bound (format_u8_dec x) 3
| tb_true : tb_bound [116; 114; 117; 101] 5
| tb_false : tb_bound [102; 97; 108; 115; 101] 5.

Lemma tb_bound_sound bytes limit :
  tb_bound bytes limit ->
  valid_utf8 bytes = true /\ N.of_nat (length bytes) <= limit.
Proof.
  intros H. destruct H.
  - split; [assumption | apply N.le_refl].
  - destruct (format_u8_dec_valid_utf8_and_bounded x H) as [Hvalid [_ Hbound]].
    now split.
  - split; [reflexivity | cbn; lia].
  - split; [reflexivity | cbn; lia].
Qed.

Lemma tb_preflight_bounded chunks bounds :
  Forall2 tb_bound chunks bounds -> forall room,
  fold_right N.add 0 bounds <= room -> tb_preflight room chunks = true.
Proof.
  intros H. induction H as [|bytes limit chunks bounds Hchunk _ IH]; intros room Hroom.
  - reflexivity.
  - destruct (tb_bound_sound _ _ Hchunk) as [Hvalid Hlen].
    cbn [fold_right] in Hroom. cbn [tb_preflight].
    rewrite !andb_true_iff. repeat split; [apply N.leb_le; lia | exact Hvalid | apply IH; lia].
Qed.

Theorem tb_write_bounded_equivalent : forall tb chunks bounds,
  tb_len tb <= tb_cap tb ->
  Forall2 tb_bound chunks bounds ->
  fold_right N.add 0 bounds <= tb_cap tb - tb_len tb ->
  tb_stream tb chunks = tb_staged tb chunks /\
  tb_stream tb chunks = Some (tb_extend tb (concat chunks)).
Proof.
  intros tb chunks bounds Hlen Hchunks Hroom.
  pose proof (tb_write_preflight_equivalent tb chunks Hlen) as [Heq Hsuccess].
  pose proof (tb_preflight_bounded _ _ Hchunks _ Hroom) as Hready.
  rewrite Hready in Heq. split; [exact Heq | now apply Hsuccess].
Qed.

(* Model of the [bounded word counter](../../examples/systems/WordCount.hf). *)
Record WCEntry : Type := mkWCEntry {
  wc_offset : N;
  wc_length : N;
  wc_count : N;
}.

Record WCTable : Type := mkWCTable {
  wc_keys : TextBuilderState;
  wc_first : WCEntry;
  wc_second : WCEntry;
}.

Inductive WCOutcome : Type :=
| WCCounted (table : WCTable)
| WCKeyBytesFull (table : WCTable)
| WCEntriesFull (table : WCTable).

Fixpoint list_n_eqb (xs ys : list N) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xr, y :: yr => (x =? y) && list_n_eqb xr yr
  | _, _ => false
  end.

Definition list_slice (xs : list N) (off len : N) : list N :=
  firstn (N.to_nat len) (skipn (N.to_nat off) xs).

Definition wc_matches (keys : TextBuilderState) (entry : WCEntry) (word : list N) : bool :=
  if (wc_count entry =? 0) || (tb_len keys <? wc_offset entry + wc_length entry) then false
  else list_n_eqb (list_slice (tb_bytes keys) (wc_offset entry) (wc_length entry)) word.

Definition wc_count_word (table : WCTable) (word : list N) : WCOutcome :=
  if wc_matches (wc_keys table) (wc_first table) word then
    let first_entry := wc_first table in
    WCCounted (mkWCTable (wc_keys table) (mkWCEntry (wc_offset first_entry) (wc_length first_entry) (wc_count first_entry + 1)) (wc_second table))
  else if wc_matches (wc_keys table) (wc_second table) word then
    let second_entry := wc_second table in
    WCCounted (mkWCTable (wc_keys table) (wc_first table) (mkWCEntry (wc_offset second_entry) (wc_length second_entry) (wc_count second_entry + 1)))
  else if negb (wc_count (wc_first table) =? 0) && negb (wc_count (wc_second table) =? 0) then
    WCEntriesFull table
  else
    match tb_write (wc_keys table) word with
    | ResErr _ => WCKeyBytesFull table
    | ResOk next_keys =>
        let entry := mkWCEntry (tb_len (wc_keys table)) (N.of_nat (length word)) 1 in
        if wc_count (wc_first table) =? 0
        then WCCounted (mkWCTable next_keys entry (wc_second table))
        else WCCounted (mkWCTable next_keys (wc_first table) entry)
    end.

Theorem word_count_full_buffer_hit_and_failed_insert_frame :
  let empty_table := mkWCTable (tb_empty 3) (mkWCEntry 0 0 0) (mkWCEntry 0 0 0) in
  let red := [114; 101; 100] in
  let blue := [98; 108; 117; 101] in
  match wc_count_word empty_table red with
  | WCCounted after_insert =>
      match wc_count_word after_insert red with
      | WCCounted after_hit =>
          tb_bytes (wc_keys after_hit) = red /\
          tb_len (wc_keys after_hit) = 3 /\
          wc_first after_hit = mkWCEntry 0 3 2 /\
          wc_count_word after_hit blue = WCKeyBytesFull after_hit
      | _ => False
      end
  | _ => False
  end.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

End RuntimePrimitives.
