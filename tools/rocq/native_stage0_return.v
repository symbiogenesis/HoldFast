(* SPDX-License-Identifier: Apache-2.0 *)
(* Reconstruct the caller window from executed [load words](native_stage0_window.v#restore)
   before the [interpreter's result move](native_stage0_machine.v#return_to).
   Overflow, private slots and child execution still use the register model. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_bank native_stage0_machine
  native_stage0_realization native_stage0_window packet_steps.
Import ListNotations NativeStage0IR StageBank StageMachine StageRealization.

Module StageReturn.
Module P := PacketSteps.
Module C := P.C.
Module W := StageWindow.
Local Open Scope nat_scope.

(* Only live readable data capabilities with exactly representable
   bounds and unsigned scalars fitting one word cross this boundary. *)
Definition physical v :=
  match v with
  | VInt x => C.Scalar x
  | VCap c =>
    if cap_tag c && cap_perm_read c then
      C.Data (N.of_nat (cap_base c)) (N.of_nat (cap_addr c))
        (N.of_nat (cap_base c + cap_length c)) (if cap_perm_write c then 6 else 2)
    else C.Unknown
  end.
Definition logical v :=
  match v with
  | C.Scalar x => VInt x
  | C.Data lo pos hi perm =>
    VCap (mkCapVal true (N.to_nat lo) (N.to_nat (hi-lo)) (N.to_nat pos) true (N.eqb perm 6))
  | _ => VInt 0
  end.

Theorem inverse v : P.valid (physical v) = true -> logical (physical v) = v.
Proof.
  destruct v as [x|[tag base len pos rd wr]]; [reflexivity|].
  destruct tag,rd; try discriminate. cbn [logical physical cap_tag cap_perm_read cap_base cap_addr
    cap_length cap_perm_write andb].
  rewrite N2Nat.inj_sub,!Nat2N.id. replace (base+len-base) with len by lia. now destruct wr.
Qed.

Definition represents n f s := forall r, In r (W.active n) ->
  P.bank s r = physical (hard f (N.to_nat r)) /\ P.valid (P.bank s r) = true.

Definition from_bank b v :=
  Machine (memory b) (File (fun i => logical (P.bank v (N.of_nat i))) (soft (regs b)))
    (private b) (loans b).

Lemma reloaded compact ks n a b s u v :
  same compact ks n a b -> represents n (regs b) s ->
  PacketBlock.sets (W.active n) (P.bank s) u v ->
  same compact ks n a (from_bank b v).
Proof.
  intros [M [L [R S]]] source [_ [_ [_ [loaded _]]]].
  split; [exact M|]. split; [exact L|]. split; [|exact S].
  intros i bound. rewrite R by exact bound. cbn [from_bank regs]. unfold fetch.
  destruct (place compact i <? window) eqn:hard_reg; [|reflexivity].
  apply Nat.ltb_lt in hard_reg. cbn [hard].
  assert (hit : In (N.of_nat (8 + place compact i)) (W.active n)) by (apply W.live; lia).
  destruct (source _ hit) as [initial valid]. rewrite loaded,initial by exact hit.
  rewrite initial,Nat2N.id in valid. rewrite Nat2N.id. symmetry. now apply inverse.
Qed.

(* The caller supplies aligned space at the current stack cursor.
   A successful cost check at a static call pays for the whole save
   area before the callee's overflow and private storage. *)
Theorem charge compact search env n f args dst room limit base :
  peak compact (S search) env n (IRCall f args dst) = Some limit -> limit <= room ->
  (C.stack <= base /\ base mod 16 = 0 /\ base + N.of_nat room <= C.top)%N ->
  W.reserved n base /\
  exists body src extra, env f = ([],body,src) /\
    let child := span compact args body src in
    peak compact search env child body = Some extra /\
    saved n + overflow child + extra = limit /\
    forall q, W.touches base (W.active n) q ->
      (base <= q < base + N.of_nat (saved n))%N.
Proof.
  cbn [peak]. destruct (env f) as [[[|k rest] body] src]; [|discriminate].
  destruct (peak _ _ _ _ _) as [extra|] eqn:E; [|discriminate].
  cbn [option_map bill]. injection 1 as <-. intros enough [above [align below]].
  unfold bill in enough. assert (reserved : W.reserved n base) by (unfold W.reserved; lia).
  split; [assumption|]. exists body,src,extra. split; [reflexivity|].
  cbn zeta. split; [exact E|]. split; [reflexivity|].
  intros q [r [member near]]. destruct (W.footprint _ _ _ reserved member) as [_ [_ [lo hi]]]. lia.
Qed.

Theorem nested n base child next t u :
  W.reserved n base -> (base + N.of_nat (saved n) <= next)%N ->
  W.outside next (W.active child) t u -> W.intact base (W.active n) t u.
Proof.
  intros R disjoint child_frame q [r [member range]]. apply child_frame.
  destruct (W.footprint _ _ _ R member) as [_ [_ [_ end_slot]]].
  intros [k [_ [hit _]]]. unfold W.slot in hit. lia.
Qed.

Definition resume compact child b v dst src :=
  let caller := from_bank b v in
  return_to compact child (suspend (regs caller)) (soft (regs caller))
    (private caller) (loans caller) dst src.

Theorem returns compact ks n a b s base :
  same compact ks n a b -> represents n (regs b) s ->
  W.reserved n base -> W.entry base s ->
  exists t, PacketBlock.ran (W.select false (P.bank s) (W.table n)) s t /\
    W.outside base (W.active n) s t /\
    forall u, W.entry base u -> W.intact base (W.active n) t u ->
    exists v, PacketBlock.ran (W.select true (P.bank s) (W.table n)) u v /\
      PacketBlock.sets (W.active n) (P.bank s) u v /\
      (P.bank u 0 = C.Scalar 0 ->
       exists w, PacketBlock.ran
         (W.select true (P.bank s) (W.table n) ++ map snd (W.table n)) u w /\
         P.bank w = P.bank v /\ W.erased base (W.active n) w /\ W.outside base (W.active n) u w) /\
      forall child dst src x y, place compact src < child -> outcome compact [] child x y ->
      outcome compact ks n (option_map (fun '(r,log) => (StageTrace.resume a dst src r,log)) x)
        (option_map (resume compact child b v dst src) y).
Proof.
  intros agrees_before rep reserved entry.
  destruct (W.across_call n base s reserved entry (fun r member => proj2 (rep r member)))
    as [t [ran [_ [far [_ continuation]]]]].
  destruct (W.selection n (P.bank s)) as [save [fill _]]. rewrite save,fill,W.wipe_words.
  exists t. split; [exact ran|]. split; [exact far|]. intros u ready frame.
  destruct (continuation u ready frame) as [v [loaded [kept cleanup]]].
  exists v. split; [exact loaded|]. split; [exact kept|]. split; [exact cleanup|].
  intros child dst src x y. apply (returned compact ks n child a (from_bank b v)).
  exact (reloaded compact ks n a b s u v agrees_before rep kept).
Qed.

Example controls :
  let narrow := mkCapVal true 256 8 257 true false in
  let wide := mkCapVal true 256 8 257 true true in
  P.valid (physical (VCap narrow)) = true /\
  P.valid (physical (VCap wide)) = true /\
  logical (physical (VCap narrow)) <> logical (physical (VCap wide)) /\
  P.valid (physical (VCap (mkCapVal false 256 8 257 true true))) = false /\
  P.valid (physical (VCap (mkCapVal true 256 8 257 false true))) = false /\
  P.valid (physical (VCap (mkCapVal true 257 256 257 true false))) = false /\
  P.valid (physical (VInt (2^64))) = false.
Proof. vm_compute. repeat split. discriminate. Qed.

End StageReturn.
