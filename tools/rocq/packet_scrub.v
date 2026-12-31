(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_registers packet_steps packet_caller_switch.
Import ListNotations.

(* After the [reload](packet_registers.v#load_bank), erase every granule
   in the private window before returning to the interrupted code. Include
   the two slots unused by the save, even if they held old capabilities. *)
Module PacketScrub.
Import PacketSteps.
Module V := PacketRegisters.
Module S := PacketCallerSwitch.
Local Open Scope N_scope.

Definition indices := map N.of_nat (seq 0 32).
Definition zero r :=
  0x3023 + 31 * 2^15 + (8*r mod 32) * 2^7 + (8*r / 32) * 2^25.
Definition code := map zero indices.

Lemma fits r : In r indices <-> r < 32.
Proof.
  unfold indices. rewrite in_map_iff. split.
  - intros [n [<- included]]. apply in_seq in included. lia.
  - intros bound. exists (N.to_nat r). rewrite in_seq. lia.
Qed.

Lemma decode_store r s : In r indices -> bank s 31 = V.window ->
  execute s (zero r) = V.storing s (S.slot r) (bank s 0) false.
Proof.
  intros member base.
  do 32 (destruct member as [<-|member]; [match goal with
    | |- execute _ ?w = ?rhs =>
      change (transfer s w (F.bits w 7 5) (bank s 0) (bank s 31) = rhs)
    end; rewrite base; reflexivity|]).
  contradiction.
Qed.

Lemma decode r s : In r indices -> bank s 31 = V.window -> bank s 0 = C.Scalar 0 ->
  execute s (zero r) = store_value s (S.slot r) 8 (C.Scalar 0).
Proof. intros member base fixed. now rewrite decode_store, fixed by assumption. Qed.

Lemma zero_bytes n addr m q :
  addr <= q < addr + N.of_nat n ->
  B.last_write (C.store_bytes n addr 0 m) q = Some 0.
Proof.
  revert addr m. induction n as [|k ih]; intros addr m bound; [lia|].
  cbn [C.store_bytes]. destruct (N.eq_dec addr q) as [->|ne].
  - rewrite V.frame by lia. cbn [B.last_write]. now rewrite N.eqb_refl.
  - apply ih. lia.
Qed.

Definition clean t r :=
  tags t (V.slot_index r) = C.Unknown /\
  forall q, S.slot r <= q < S.slot r + 8 -> B.last_write (memory t) q = Some 0.

Definition updated s r :=
  machine (pc s + 4) (bank s) (C.store_bytes 8 (S.slot r) 0 (memory s))
    (replace (tags s) (V.slot_index r) C.Unknown) (returns s) false.

Lemma erase_one s r : In r indices -> bank s 31 = V.window -> bank s 0 = C.Scalar 0 ->
  execute s (zero r) = Some ([Store (S.slot r) 8 0 0], updated s r) /\
  V.preserves s (updated s r) /\ clean (updated s r) r /\
  forall k, clean s k -> clean (updated s r) k.
Proof.
  intros inside base fixed. rewrite decode by assumption. apply fits in inside.
  split.
  - unfold store_value. assert (far : (S.slot r =? host) = false).
    { apply N.eqb_neq. unfold S.slot, C.stack, host. lia. }
    now rewrite far.
  - unfold clean, V.preserves, updated. cbn [tags memory]. split.
    + intros q away. split.
      * apply V.frame. unfold S.slot. lia.
      * unfold replace. rewrite V.slot_number.
        destruct (N.eqb_spec (q / 8) (C.stack / 8 + r)) as [collision|]; [|reflexivity].
        destruct away as [low|high].
        -- assert (q / 8 < C.stack / 8) by (apply N.Div0.div_lt_upper_bound; exact low). lia.
        -- assert (C.stack / 8 + 32 <= q / 8) by
             (apply N.div_le_lower_bound; [discriminate|exact high]). lia.
    + assert (here : forall q, S.slot r <= q < S.slot r + 8 ->
        B.last_write (C.store_bytes 8 (S.slot r) 0 (memory s)) q = Some 0).
      { intros q bound. now apply zero_bytes. }
      split.
      * split; [unfold replace; now rewrite N.eqb_refl|exact here].
      * intros k [old before]. split.
        -- unfold replace. destruct (_ =? _); auto.
        -- intros q bounds. destruct (N.eq_dec k r) as [->|ne]; [now apply here|].
           rewrite V.frame by (unfold S.slot in *; lia). now apply before.
Qed.

Lemma erase_all rs s :
  incl rs indices -> stopped s = false -> bank s 31 = V.window -> bank s 0 = C.Scalar 0 ->
  exists t, V.Block (map zero rs) s t /\ bank t = bank s /\ V.preserves s t /\
    (forall r, In r rs -> clean t r) /\ (forall k, clean s k -> clean t k).
Proof.
  revert s. induction rs as [|r tail ih]; intros s subset active base fixed.
  - exists s. split; [constructor|]. split; [reflexivity|]. split; [intros; now split|].
    split; [contradiction|auto].
  - destruct (erase_one s r (subset _ (or_introl eq_refl)) base fixed) as [step [outside [here prior]]].
    destruct (ih (updated s r) (fun k h => subset k (or_intror h)) eq_refl base fixed)
      as [t [block [regs [far [erased kept]]]]].
    exists t. split; [econstructor; [exact active|exact step|reflexivity|exact block]|].
    split; [exact regs|]. split.
    + intros q away. destruct (far _ away) as [bytes saved]. rewrite bytes, saved. now apply outside.
    + split; [intros k [<-|member]; auto|auto].
Qed.

Definition blank t :=
  forall q, C.stack <= q < C.stack + 256 ->
    B.last_write (memory t) q = Some 0 /\ tags t (q / 8) = C.Unknown.

Theorem scrub s : bank s 0 = C.Scalar 0 ->
  exists t, V.ran code (V.armed s) t /\ bank t = bank (V.armed s) /\
    V.preserves s t /\ blank t.
Proof.
  intro fixed.
  destruct (erase_all indices (V.armed s) (incl_refl _) eq_refl eq_refl fixed)
    as [t [block [same [outside [cleared _]]]]].
  exists t. split; [exact (V.from_words _ _ _ block [] eq_refl)|].
  split; [exact same|]. split; [exact outside|].
  intros q [low high]. set (r := (q-C.stack)/8).
  assert (r < 32) by (unfold r; apply N.Div0.div_lt_upper_bound; lia).
  destruct (cleared r (proj2 (fits r) H)) as [tag bytes].
  assert (pos : S.slot r <= q < S.slot r + 8).
  { change (C.stack + 8*r <= q < C.stack + 8*r + 8).
    pose proof (N.div_mod (q-C.stack) 8 ltac:(discriminate)) as pieces.
    pose proof (N.mod_lt (q-C.stack) 8 ltac:(discriminate)) as limit.
    fold r in pieces. assert (repr : q = 8*r + (q-C.stack) mod 8 + C.stack).
    { rewrite <- pieces. symmetry. now apply N.sub_add. }
    set (remainder := (q-C.stack) mod 8) in *. split; lia. }
  split; [now apply bytes|].
  replace (q/8) with (V.slot_index r); [exact tag|].
  rewrite V.slot_number. change (0x10001020 + r = q / 8).
  change (0x80008100 + 8*r <= q < 0x80008100 + 8*r + 8) in pos.
  assert (0x10001020 + r <= q / 8) by (apply N.div_le_lower_bound; [discriminate|lia]).
  assert (q / 8 < 0x10001020 + r + 1) by (apply N.Div0.div_lt_upper_bound; lia).
  lia.
Qed.

(* Restoring through the same tagged load after retirement must fail,
   even if the trap again supplies its privileged window capability. *)
Theorem stale t r : blank t -> In r V.indices ->
  execute (V.armed t) (V.fill r true) = None.
Proof.
  intros empty inside. rewrite V.decode_load by (assumption || reflexivity).
  apply V.fits in inside.
  destruct (empty (S.slot r) ltac:(unfold S.slot; lia)) as [_ erased].
  unfold read. cbn [V.armed tags memory]. rewrite erased.
  destruct (B.little_endian _ _ _); [destruct (_ && _)|]; reflexivity.
Qed.

End PacketScrub.
