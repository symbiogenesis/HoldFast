(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_steps packet_caller_words.
Import ListNotations.

(* Invert the [packet packing function](packet_steps.v#packed). This
   fragment requires exact endpoints and an in-bounds or one-past cursor. *)
Module PacketCapabilityBits.
Import PacketSteps.
Local Open Scope N_scope.

Definition split radix bits := (bits / radix, bits mod radix).

Lemma parts radix high low :
  low < radix -> split radix (high * radix + low) = (high, low).
Proof.
  intro small. unfold split. rewrite N.add_comm, N.Div0.mod_add, N.div_add by lia.
  now rewrite N.div_small, N.mod_small, N.add_0_l by assumption.
Qed.

Definition permissions code :=
  match code with 1 => 2 | 2 => 6 | 9 => 254 | 25 => 255 | _ => 0 end.

Definition distance a b radix := (b mod radix + radix - a mod radix) mod radix.

Lemma distance_short a b radix :
  a <= b < a + radix -> distance a b radix = b - a.
Proof.
  intros range. unfold distance.
  pose proof (N.div_mod a radix ltac:(lia)) as qa.
  pose proof (N.div_mod b radix ltac:(lia)) as qb.
  pose proof (N.mod_lt a radix ltac:(lia)) as ra.
  pose proof (N.mod_lt b radix ltac:(lia)) as rb.
  destruct (N.eq_dec (b / radix) (a / radix)) as [same|different].
  - replace (b mod radix + radix - a mod radix) with (b - a + 1 * radix) by nia.
    rewrite N.Div0.mod_add. now apply N.mod_small; lia.
  - assert (lb : a / radix <= b / radix) by (apply N.Div0.div_le_mono; lia).
    assert (ub : b / radix < a / radix + 2) by (apply N.Div0.div_lt_upper_bound; nia).
    assert (inc : b / radix = a / radix + 1) by lia. rewrite inc in qb.
    replace (b mod radix + radix - a mod radix) with (b - a) by nia.
    apply N.mod_small. lia.
Qed.

Definition data perm encoded lower upper pos :=
  let exponent := 31 - encoded in
  let g := 2^(exponent - 1) in
  let here := pos / g in
  let base := here - distance lower here 256 in
  let size := (if exponent =? 0 then 0 else 64) + distance base upper 64 in
  C.Data (base * g) pos ((base + size) * g) (permissions perm).

Definition decode flag bits :=
  if flag =? 0 then C.Scalar bits else
  let '(bounds, pos) := split (2^36) bits in
  let '(prefix, upper) := split 64 bounds in
  let '(metadata, lower) := split 256 prefix in
  let '(kind, expo) := split 32 metadata in
  let '(perm, edge) := split 16 kind in
  match perm, edge with
  | 29, 0 => C.Code pos
  | 29, 1 => C.Sentry pos
  | 29, 2 => C.Link pos
  | _, _ => data perm expo lower upper pos
  end.

Lemma unpack perm edge expo lower upper pos :
  edge < 16 -> expo < 32 -> lower < 256 -> upper < 64 -> pos < 2^36 ->
  decode 1 (perm * 2^59 + edge * 2^55 + expo * 2^50 + lower * 2^42 + upper * 2^36 + pos) =
  match perm, edge with
  | 29, 0 => C.Code pos
  | 29, 1 => C.Sentry pos
  | 29, 2 => C.Link pos
  | _, _ => data perm expo lower upper pos
  end.
Proof.
  intros. unfold decode.
  replace (perm * 2^59 + edge * 2^55 + expo * 2^50 + lower * 2^42 + upper * 2^36 + pos)
    with (((((perm * 16 + edge) * 32 + expo) * 256 + lower) * 64 + upper) * 2^36 + pos) by lia.
  now rewrite !parts by assumption.
Qed.

Definition unit n := 2^(N.log2 n - 6).

Lemma normalized n :
  0 < n -> let g := unit n in
  (if (N.log2 n - 5) =? 0 then n < 64 * g else 64 * g <= n < 128 * g).
Proof.
  intro pos. pose proof (N.log2_spec n pos) as bounds. unfold unit.
  destruct (N.eqb_spec (N.log2 n - 5) 0).
  - replace (N.log2 n - 6) with 0 by lia.
    pose proof (N.pow_le_mono_r 2 (N.succ (N.log2 n)) 6 ltac:(discriminate) ltac:(lia)). lia.
  - replace (N.log2 n) with (6 + (N.log2 n - 6)) in bounds by lia.
    rewrite N.pow_succ_r', N.pow_add_r in bounds. lia.
Qed.

Lemma long_distance a b :
  a + 64 <= b < a + 128 -> distance a b 64 = b - (a + 64).
Proof.
  intro size. rewrite <- (distance_short (a+64) b 64 ltac:(lia)).
  unfold distance. replace (a+64) with (a+1*64) by lia. now rewrite N.Div0.mod_add.
Qed.

Lemma endpoints perm lo pos hi :
  lo <= pos <= hi -> lo < hi -> hi <= 2^36 ->
  lo mod unit (hi-lo) = 0 -> hi mod unit (hi-lo) = 0 ->
  data perm (31 - (N.log2 (hi-lo) - 5))
    (lo / unit (hi-lo) mod 256) (hi / unit (hi-lo) mod 64) pos =
  C.Data lo pos hi (permissions perm).
Proof.
  intros range ordered limit low high.
  assert (size_bound : hi-lo <= 2^36) by lia.
  pose proof (N.log2_le_mono _ _ size_bound) as bound.
  change (N.log2 (hi-lo) <= 36) in bound.
  unfold data. replace (31 - (31 - (N.log2 (hi-lo) - 5))) with (N.log2 (hi-lo) - 5) by lia.
  replace (N.log2 (hi-lo) - 5 - 1) with (N.log2 (hi-lo) - 6) by lia.
  fold (unit (hi-lo)). set (g := unit (hi-lo)) in *.
  assert (nz : g <> 0) by (apply N.pow_nonzero; discriminate).
  pose proof (N.div_mod lo g nz) as a. pose proof (N.div_mod hi g nz) as b.
  rewrite low, N.add_0_r in a. rewrite high, N.add_0_r in b.
  pose proof (normalized (hi-lo) ltac:(lia)) as size. cbv zeta in size. fold g in size.
  assert (inside : lo/g <= pos/g <= hi/g) by (split; apply N.Div0.div_le_mono; lia).
  assert (max : hi/g < lo/g + 128).
  { apply N.Div0.div_lt_upper_bound. rewrite N.mul_add_distr_l, <- a.
    destruct (_ =? _) in size; lia. }
  unfold distance. rewrite !N.Div0.mod_mod.
  fold (distance (lo/g) (pos/g) 256).
  rewrite distance_short by lia.
  assert (subtract : forall x y : N, y <= x -> x - (x-y) = y) by (intros; lia).
  rewrite subtract by exact (proj1 inside).
  fold (distance (lo/g) (hi/g) 64).
  assert (total : lo/g + ((if N.log2 (hi-lo) - 5 =? 0 then 0 else 64) +
    distance (lo/g) (hi/g) 64) = hi/g).
  { destruct (_ =? _) in size |- *.
    - assert (small : hi/g < lo/g + 64)
        by (apply N.Div0.div_lt_upper_bound; rewrite N.mul_add_distr_l, <- a; lia).
      rewrite distance_short by lia. lia.
    - assert (large : lo/g + 64 <= hi/g)
        by (apply N.div_le_lower_bound; [assumption|rewrite N.mul_add_distr_l, <- a; lia]).
      rewrite long_distance by lia. lia. }
  rewrite total. f_equal; nia.
Qed.

Definition code perm :=
  match perm with 255 => 25 | 254 => 9 | 6 => 2 | 2 => 1 | _ => 32 end.

Lemma as_data lo pos hi perm :
  lo <= pos <= hi -> lo < hi -> hi <= 2^36 -> pos < 2^36 ->
  lo mod unit (hi-lo) = 0 -> hi mod unit (hi-lo) = 0 ->
  In perm [2;6;254;255] ->
  decode 1 (packed (C.Data lo pos hi perm)) = C.Data lo pos hi perm.
Proof.
  intros range ordered limit address low high allowed.
  cbv beta iota zeta delta [packed C.encoded C.E.arg_perm C.E.arg_addr C.E.arg_base C.E.arg_len].
  fold (code perm). replace (lo + (hi - lo)) with hi by lia.
  replace (N.log2 (hi-lo) - 5 - 1) with (N.log2 (hi-lo) - 6) by lia.
  fold (unit (hi-lo)).
  rewrite <- (N.add_0_r (code perm * 2^59)).
  rewrite (unpack (code perm) 0) by (try apply N.mod_lt; lia).
  pose proof (endpoints (code perm) lo pos hi range ordered limit low high) as exact_data.
  cbn in allowed. destruct allowed as [<-|[<-|[<-|[<-|[]]]]]; exact exact_data.
Qed.

Theorem roundtrip v : valid v = true -> decode (tag v) (packed v) = v.
Proof.
  destruct v as [|x|lo pos hi perm|p|p|p]; [discriminate|reflexivity| | | |].
  - cbn [valid]. rewrite !andb_true_iff, existsb_exists, !N.leb_le, !N.ltb_lt, !N.eqb_eq.
    intros [[[[[[[left right] ord] bound] addr] low] high] [q [ok eq]]].
    apply N.eqb_eq in eq. subst q. now apply as_data.
  - cbn [valid cursor]. rewrite N.ltb_lt. intro address.
    exact (unpack 29 0 0 0 0 p ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) address).
  - cbn [valid cursor]. rewrite N.ltb_lt. intro address.
    exact (unpack 29 1 0 0 0 p ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) address).
  - cbn [valid cursor]. rewrite N.ltb_lt. intro address.
    exact (unpack 29 2 0 0 0 p ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) address).
Qed.

Theorem unique x y :
  valid x = true -> valid y = true -> tag x = tag y -> packed x = packed y -> x = y.
Proof.
  intros a b flag bits. rewrite <- (roundtrip x a), flag, bits. now apply roundtrip.
Qed.

Definition checked flag bits :=
  let v := decode flag bits in
  if valid v && (tag v =? flag) && (packed v =? bits) then Some v else None.

Theorem exact_encoding flag bits v :
  checked flag bits = Some v <-> valid v = true /\ tag v = flag /\ packed v = bits.
Proof.
  unfold checked. split.
  - destruct (_ && _) eqn:ok; [|discriminate]. injection 1 as <-.
    rewrite !andb_true_iff, !N.eqb_eq in ok. tauto.
  - intros [ok [<- <-]]. rewrite (roundtrip v ok), ok, !N.eqb_refl. reflexivity.
Qed.

Theorem reload s rd addr es t :
  read s rd addr 8 true = Some (es,t) ->
  exists bits, B.little_endian (memory s) addr 8 = Some bits /\
    checked 1 bits = Some (tags s (addr/8)) /\
    loaded s rd addr 8 bits (decode 1 bits) = Some (es,t).
Proof.
  unfold read. destruct (B.little_endian _ _ _) as [bits|] eqn:bytes; [|discriminate].
  destruct (_ && _) eqn:ok; [|discriminate]. rewrite andb_true_iff, !N.eqb_eq in ok.
  intros step. exists bits. split; [reflexivity|].
  destruct ok as [flag same].
  assert (legal : valid (tags s (addr/8)) = true).
  { unfold loaded, write in step. destruct (valid _) eqn:legal; [reflexivity|discriminate]. }
  split; [apply exact_encoding; auto|].
  pose proof (roundtrip _ legal) as recovered.
  rewrite flag, same in recovered. now rewrite recovered.
Qed.

Example boundary_cases :
  checked 1 0xc87c218080008008 = Some (C.Data 0x80008008 0x80008008 0x80008018 255) /\
  checked 0 0xc87c218080008008 = Some (C.Scalar 0xc87c218080008008) /\
  checked 1 0xc87c218080008018 = Some (C.Data 0x80008008 0x80008018 0x80008018 255) /\
  checked 1 0xc87c218080008019 = None /\
  checked 1 0xc800000000000000 = Some (C.Data 0 0 (2^36) 255) /\
  checked 1 0xe900000080000044 = Some (C.Link 0x80000044) /\
  checked 1 0xe980000080000044 = None.
Proof. vm_compute. repeat split. Qed.

End PacketCapabilityBits.
