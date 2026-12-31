(* SPDX-License-Identifier: Apache-2.0 *)
(* Argument permutation reads [saved registers](native_stage0_window.v#save)
   via c2 and the caller's overflow via c6. No read depends on a register
   overwritten earlier in the permutation. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_bank native_stage0_machine
  native_stage0_realization native_stage0_window native_stage0_return native_stage0_overflow packet_steps.
Import ListNotations NativeStage0IR StageBank StageMachine StageRealization PacketBlock.

Module StageArguments.
Module P := PacketSteps.
Module C := P.C.
Module W := StageWindow.
Module R := StageReturn.
Module O := StageOverflow.
Local Open Scope N_scope.

Definition source i := if i <? 24 then 2 else 6.
Definition index i := if i <? 24 then i else i - 24.
Definition load r i (cap : bool) :=
  (if cap then 0x200f else 0x3003) + r * 2^7 + source i * 2^15 + 16 * index i * 2^20.
Definition zero r := 0x13 + r * 2^7.

Definition fields r i cap :=
  let w := load r i cap in
  (N.land w 0x707f =? if cap then 0x200f else 0x3003) &&
  (P.F.bits w 7 5 =? r) && (P.F.bits w 15 5 =? source i) &&
  (C.signed 12 (P.F.bits w 20 12) =? 16 * index i) &&
  (P.F.bits w 12 3 =? if cap then 2 else 3) &&
  (P.F.bits w 0 7 =? if cap then 0x0f else 3).

Definition inputs := map N.of_nat (seq 0 82).

Lemma checked r i cap :
  In r (W.active 24) -> In i inputs -> fields r i cap = true.
Proof.
  assert (tested : forallb (fun d => forallb (fun j => fields d j true && fields d j false)
    inputs) (W.active 24) = true) by (vm_compute; reflexivity).
  intros H J. rewrite forallb_forall in tested. specialize (tested r H).
  rewrite forallb_forall in tested. specialize (tested i J). apply andb_true_iff in tested.
  now destruct cap.
Qed.

Lemma decode s base r i cap :
  In r (W.active 24) -> In i inputs -> P.bank s (source i) = W.root base ->
  P.execute s (load r i cap) = W.loading s (C.advance base (16 * index i)) r cap.
Proof.
  intros dest slot sp.
  pose proof (checked _ _ cap dest slot) as shape. unfold fields in shape.
  rewrite !andb_true_iff, !N.eqb_eq in shape.
  destruct shape as [[[[[form rd] rs] offset] mode] op].
  unfold P.execute. rewrite form,rd,rs,sp.
  destruct cap; cbv beta iota zeta delta [P.transfer]; rewrite op,mode;
    cbv beta iota zeta delta [N.eqb Pos.eqb]; rewrite offset; reflexivity.
Qed.

Lemma reset s r : In r (W.active 24) -> P.bank s 0 = C.Scalar 0 ->
  P.execute s (zero r) = Some ([P.Register r 0 0],PacketBlock.assign s r (C.Scalar 0)).
Proof.
  intros hit x0. do 24 (destruct hit as [<-|hit]; [
    match goal with |- P.execute _ ?w = ?rhs =>
      change (P.write s (P.pc s + 4) (P.returns s) (P.F.bits w 7 5)
        (P.compute w (P.bank s 0) (P.bank s (P.F.bits w 20 5))) = rhs)
    end; rewrite x0; reflexivity|]). contradiction.
Qed.

Definition cursors cold base s :=
  P.bank s 0 = C.Scalar 0 /\ P.bank s 2 = W.root base /\ P.bank s 6 = W.root cold.

Definition image n cold base f s :=
  O.represents 0 n cold f s /\
  forall r, In r (W.active n) ->
    let v := R.physical (hard f (N.to_nat r)) in
    W.stored s (W.slot base r) v /\ P.valid v = true.

Lemma one n cold base f s r i :
  O.reserved 0 n cold -> W.reserved n base -> cursors cold base s -> image n cold base f s ->
  In r (W.active 24) -> (i < n)%nat ->
  let v := R.physical (fetch f i) in
  P.valid v = true /\
  exists changes, P.execute s (load r (N.of_nat i) (W.tagged v)) =
    Some (changes,PacketBlock.assign s r v).
Proof.
  intros A B [x0 [hot soft]] [area saves] dest width v.
  assert (slot : In (N.of_nat i) inputs).
  { unfold inputs. apply in_map_iff. exists i. rewrite in_seq. destruct A as [_ [H _]]. lia. }
  assert (positive : r <> 0) by (apply W.live in dest; lia).
  unfold v. destruct (Nat.ltb_spec i window) as [h|h].
  - assert (hit : In (N.of_nat (8+i)) (W.active n)) by (apply W.live; lia).
    destruct (saves _ hit) as [stored ok]. rewrite Nat2N.id in stored,ok.
    destruct (W.checked _ _ _ B hit) as [addr [allowed _]].
    unfold fetch. rewrite (proj2 (Nat.ltb_lt _ _) h). split; [exact ok|].
    assert (H : (N.of_nat i <? 24) = true) by (apply N.ltb_lt; unfold window in h; lia).
    rewrite (decode _ base _ _ _ dest slot) by (unfold source; now rewrite H).
    unfold index. rewrite H.
    replace (16 * N.of_nat i) with (W.offset (N.of_nat (8+i))) by (unfold W.offset; lia).
    rewrite addr. eexists. now apply W.fill_value.
  - pose proof (O.location 0 _ _ (conj h width)) as hit.
    destruct (area i (conj h width)) as [stored ok]. split; [assumption|].
    destruct (O.checked _ _ _ _ A hit) as [addr [allowed _]].
    assert (H : (N.of_nat i <? 24) = false) by (apply N.ltb_ge; unfold window in h; lia).
    rewrite (decode _ cold _ _ _ dest slot) by (unfold source; now rewrite H).
    unfold index. rewrite H.
    replace (16 * (N.of_nat i - 24)) with (W.offset (O.row 0 (i-window)))
      by (unfold W.offset,O.row,O.first,window; lia).
    rewrite addr. eexists. now apply W.fill_value.
Qed.

Local Open Scope nat_scope.

Lemma actual compact args n i r :
  arguments compact args <= n -> nth_error args i = Some r -> place compact r < n.
Proof.
  revert i. induction args as [|a args ih]; intros [|i] bound found;
    cbn [arguments] in bound; try discriminate.
  - injection found as <-. lia.
  - exact (ih i ltac:(lia) found).
Qed.

Lemma lookup args regs start i :
  init_callee_regs_list args regs start (start+i) =
  match nth_error args i with Some r => regs r | None => VInt 0 end.
Proof.
  revert start i. induction args as [|a args ih]; intros start [|i];
    cbn [init_callee_regs_list nth_error]; try reflexivity.
  - now rewrite Nat.add_0_r,Nat.eqb_refl.
  - rewrite (proj2 (Nat.eqb_neq (start + S i) start) ltac:(lia)). replace (start + S i) with (S start + i) by lia.
    apply ih.
Qed.

Definition choose compact n b args r :=
  match nth_error args (N.to_nat r - 8) with
  | None => zero r
  | Some j => load r (N.of_nat (place compact j)) (W.tagged (R.physical (read compact n b j)))
  end.

Definition words compact n child b args := map (choose compact n b args) (W.active child).

Lemma selected compact n child b args cold base s r :
  O.reserved 0 n cold -> W.reserved n base -> cursors cold base s -> image n cold base (regs b) s ->
  arguments compact args <= n -> In r (W.active child) ->
  let v := R.physical (hard (regs (O.callee compact n child b args)) (N.to_nat r)) in
  P.valid v = true /\ exists changes, P.execute s (choose compact n b args r) =
    Some (changes,PacketBlock.assign s r v).
Proof.
  intros A B state data granted dest. apply W.live in dest.
  assert (hit : In r (W.active 24)) by (apply W.live; unfold window in *; lia).
  cbn [O.callee regs encode hard].
  set (i := N.to_nat r - 8).
  assert (low : i < child /\ i < window) by (unfold i; lia).
  assert (unchanged : place compact i = i).
  { unfold window in low. unfold place. destruct compact; [|reflexivity].
    repeat match goal with
    | |- context[if i =? ?k then _ else _] => rewrite (proj2 (Nat.eqb_neq i k) ltac:(lia))
    end. reflexivity. }
  rewrite (proj2 (Nat.ltb_lt i _) (proj1 low)),unchanged.
  replace (init_callee_regs_list args (read compact n b) 0 i) with
    (match nth_error args i with Some j => read compact n b j | None => VInt 0 end)
      by (symmetry; exact (lookup args (read compact n b) 0 i)).
  unfold choose. fold i. destruct (nth_error args i) as [j|] eqn:E.
  - pose proof (actual _ _ _ _ _ granted E) as fits.
    unfold read. rewrite (proj2 (Nat.ltb_lt _ _) fits).
    exact (one _ _ _ _ _ _ _ A B state data hit fits).
  - split; [reflexivity|]. eexists. apply reset; [assumption|apply state].
Qed.

Theorem permutation compact n child b args cold base s :
  O.reserved 0 n cold -> W.reserved n base -> cursors cold base s -> image n cold base (regs b) s ->
  P.stopped s = false -> arguments compact args <= n ->
  exists t, Block (words compact n child b args) s t /\
    P.stopped t = false /\ cursors cold base t /\
    P.memory t = P.memory s /\ P.tags t = P.tags s /\
    R.represents child (regs (O.callee compact n child b args)) t.
Proof.
  intros A B state data ready granted.
  pose (value := fun r => R.physical (hard (regs (O.callee compact n child b args)) (N.to_nat r))).
  pose (inv := fun u => cursors cold base u /\ image n cold base (regs b) u).
  destruct (PacketBlock.sweep (choose compact n b args) value inv (W.active child)
    s ready (conj state data)) as [t [ran [live [mem [tags [loaded fixed]]]]]].
  - intros u r [ptrs saved] member.
    exact (proj2 (selected _ _ _ _ _ _ _ _ _ A B ptrs saved granted member)).
  - intros u r [[x0 [sp bp]] saved] member. split; [|exact saved].
    apply W.live in member. unfold cursors. cbn [PacketBlock.assign P.bank]. unfold P.replace.
    now rewrite (proj2 (N.eqb_neq 0 r) ltac:(lia)), (proj2 (N.eqb_neq 2 r) ltac:(lia)),
      (proj2 (N.eqb_neq 6 r) ltac:(lia)).
  - exists t. split; [exact ran|]. split; [assumption|]. split.
    + unfold cursors. rewrite !fixed; [exact state|..]; rewrite W.live; lia.
    + split; [assumption|]. split; [assumption|]. intros r member.
      rewrite loaded by assumption. split; [reflexivity|].
      exact (proj1 (selected _ _ _ _ _ _ _ _ _ A B state data granted member)).
Qed.

(* The caller's overflow lies below all current saves and locals. *)
Definition region n cold base := O.reserved 0 n cold /\ (cold + N.of_nat (overflow n) <= base)%N.

Lemma preserve n cold base f s t rs :
  region n cold base -> O.represents 0 n cold f s -> W.outside base rs s t ->
  O.represents 0 n cold f t.
Proof.
  intros [R order] data far i bound. destruct (data i bound) as [held ok]. split; [|assumption].
  apply (W.keep _ _ _ _ held). intros q near. apply far.
  destruct (O.footprint _ _ _ _ R (O.location 0 _ _ bound)) as [_ [_ [_ hi]]].
  intros [r [_ range]]. unfold W.slot in range. change (saved 0) with 0 in hi. lia.
Qed.

Definition prefix compact n child b args s :=
  O.prefix n child s ++ words compact n child b args.

Theorem prologue compact ks n child base cold a b args s :
  region n cold base -> O.reserved n child base ->
  P.pc s = P.F.base -> P.stopped s = false -> cursors cold base s ->
  same compact ks n a b -> R.represents n (regs b) s -> O.represents 0 n cold (regs b) s ->
  length args <= window -> arguments compact args <= n ->
  let callee := O.callee compact n child b args in
  exists t, ran (prefix compact n child b args s) s t /\ P.stopped t = false /\
    cursors cold base t /\ image n cold base (regs b) t /\
    W.outside base (W.active n ++ O.area n child) s t /\
    R.represents child (regs callee) t /\ O.represents n child base (regs callee) t /\
    same compact [] child
      (mkState (st_mem a) (init_callee_regs_list args (st_regs a) 0)
        (init_frame_slots []) (fun _ => false)) callee.
Proof.
  intros region_ok R start ready ptrs initial hardware soft_f short fits callee.
  destruct (O.prologue compact ks n child base a b args s R
    (conj start (conj ready (proj1 (proj2 ptrs)))) (proj1 ptrs) initial hardware short fits)
    as [u [steps [live [fixed [held [apart [erased entry]]]]]]].
  assert (data : image n cold base (regs b) u).
  { split; [exact (preserve _ _ _ _ _ _ _ region_ok soft_f apart)|].
    intros r hit. destruct (hardware _ hit) as [value ok]. rewrite <- value. split; [now apply held|assumption]. }
  destruct (permutation compact n child b args cold base u (proj1 region_ok) (proj1 R))
    as [t [move [done [keep [mem [marks active]]]]]].
  - unfold cursors. now rewrite fixed.
  - exact data.
  - exact live.
  - exact fits.
  - exists t. split; [exact (from_words _ _ _ (consecutive _ _ _ _ _ steps move) [] start)|].
    split; [assumption|]. split; [assumption|]. split.
    + unfold image,O.represents,W.stored. rewrite mem,marks. exact data.
    + split.
      * intros q remote. unfold W.unchanged. rewrite mem,marks. now apply apart.
      * split; [exact active|]. split; [|exact entry].
        unfold O.represents,W.stored. rewrite mem,marks. exact erased.
Qed.
End StageArguments.
