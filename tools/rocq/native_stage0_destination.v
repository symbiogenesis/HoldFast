(* SPDX-License-Identifier: Apache-2.0 *)
(* Write the return value from x5/c5 after [restoring the caller](native_stage0_overflow.v#epilogue).
   As in [argument selection](native_stage0_arguments.v#source), c6 points
   at the start of the caller's own overflow. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_bank native_stage0_machine
  native_stage0_realization native_stage0_window native_stage0_return native_stage0_overflow
  native_stage0_arguments packet_steps.
Import ListNotations NativeStage0IR StageBank StageMachine StageRealization PacketBlock.

Module StageDestination.
Module P := PacketSteps.
Module C := P.C.
Module W := StageWindow.
Module R := StageReturn.
Module O := StageOverflow.
Module A := StageArguments.
Local Open Scope N_scope.

Definition move r (cap : bool) :=
  (if cap then 0xfea0005b else 0x13) + r * 2^7 + 5 * 2^15.

Definition store r (cap : bool) :=
  (if cap then 0x4023 else 0x3023) + 6 * 2^15 + 5 * 2^20 +
    (W.offset r mod 32) * 2^7 + (W.offset r / 32) * 2^25.

Lemma decode_store s base r cap : In r (O.area 0 82) -> P.bank s 6 = W.root base ->
  P.execute s (store r cap) = W.storing s (C.advance base (W.offset r)) (P.bank s 5) cap.
Proof.
  intros member sp. do 58 (destruct member as [<-|member]; [destruct cap;
    match goal with |- P.execute _ ?w = ?rhs =>
      change (P.transfer s w (P.F.bits w 7 5) (P.bank s (P.F.bits w 20 5)) (P.bank s 6) = rhs)
    end; rewrite sp; reflexivity|]). contradiction.
Qed.

Lemma decode_move s r cap : In r (W.active 24) -> cap = W.tagged (P.bank s 5) ->
  P.execute s (move r cap) =
    P.write s (P.pc s + 4) (P.returns s) r
      (match P.bank s 5 with
       | C.Data _ _ _ _ => P.bank s 5
       | C.Scalar x => C.Scalar (C.advance x 0) | _ => C.Unknown end).
Proof.
  intros member ->. destruct (P.bank s 5) eqn:E;
    do 24 (destruct member as [<-|member]; [
    match goal with |- P.execute _ ?w = ?rhs =>
      change (P.write s (P.pc s + 4) (P.returns s) (P.F.bits w 7 5)
        (P.compute w (P.bank s 5) (P.bank s (P.F.bits w 20 5))) = rhs);
      rewrite E; reflexivity
    end|]); contradiction.
Qed.

Lemma put s r v : In r (W.active 24) -> O.transfer s v -> P.stopped s = false ->
  Block [move r (W.tagged (R.physical v))] s (PacketBlock.assign s r (R.physical v)).
Proof.
  intros hit [value ok] running. rewrite value in ok.
  eapply Next with (t := PacketBlock.assign s r (R.physical v)); [assumption| |reflexivity|constructor].
  rewrite decode_move, value by (assumption || now rewrite value).
  assert (result : (match R.physical v with
    | C.Data _ _ _ _ => R.physical v
    | C.Scalar x => C.Scalar (C.advance x 0) | _ => C.Unknown end)
    = R.physical v).
  { destruct v as [x|[tag lo len pos rd wr]].
    - cbn [R.physical W.tagged]. unfold C.advance. rewrite N.add_0_r, N.mod_small; [reflexivity|].
      now apply N.ltb_lt.
    - now destruct tag,rd. }
  apply W.live in hit. rewrite result. unfold P.write. rewrite ok,(proj2 (N.eqb_neq r 0) ltac:(lia)).
  reflexivity.
Qed.

Local Open Scope nat_scope.

Definition word i cap :=
  if i <? window then move (N.of_nat (8+i)) cap else store (O.row 0 (i-window)) cap.

Definition represented n cold f s := R.represents n f s /\ O.represents 0 n cold f s.

Theorem writeback n cold f i v s :
  O.reserved 0 n cold -> represented n cold f s -> P.bank s 6 = W.root cold ->
  i < n -> P.stopped s = false -> O.transfer s v ->
  exists t, Block [word i (W.tagged (R.physical v))] s t /\ P.stopped t = false /\
    represented n cold (StageBank.assign f i v) t /\ W.outside cold (O.area 0 n) s t.
Proof.
  intros R [active area] ptr width running [value valid]. rewrite value in valid.
  unfold word. destruct (i <? window) eqn:hot.
  - apply Nat.ltb_lt in hot.
    assert (hit : In (N.of_nat (8+i)) (W.active 24)) by (apply W.live; unfold window in *; lia).
    eexists. split; [apply put; [exact hit|split; [exact value|now rewrite value]|assumption]|].
    split; [reflexivity|]. split; [split|intros q _; now split].
    + intros r member. cbn [PacketBlock.assign P.bank].
      unfold P.replace,StageBank.assign. rewrite (proj2 (Nat.ltb_lt _ _) hot). cbn [hard]. unfold upd_reg.
      destruct (N.eqb_spec r (N.of_nat (8+i))) as [->|different].
      * rewrite Nat2N.id,Nat.eqb_refl. now split.
      * rewrite (proj2 (Nat.eqb_neq (N.to_nat r) (8+i)) ltac:(lia)). now apply active.
    + intros j range. rewrite update. unfold upd_reg. rewrite (proj2 (Nat.eqb_neq j i) ltac:(lia)).
      exact (area _ range).
  - apply Nat.ltb_ge in hot. pose (r := O.row 0 (i-window)).
    pose proof (O.location 0 _ _ (conj hot width)) as hit. fold r in hit.
    destruct (O.footprint _ _ _ _ R hit) as [_ [aligned _]].
    destruct (O.checked _ _ _ _ R hit) as [advance [guard away]].
    assert (all : In r (O.area 0 82)).
    { apply O.member. apply O.member in hit. destruct R as [_ [upper _]]. lia. }
    destruct (W.spill_value cold s r (R.physical v) (store r (W.tagged (R.physical v)))
      aligned guard away running valid) as [t [step [live [fixed [here apart]]]]].
    + now rewrite (decode_store _ cold), advance, value by assumption.
    + exists t. split; [exact step|]. split; [assumption|]. split; [split|].
      * intros j member. unfold StageBank.assign. rewrite (proj2 (Nat.ltb_ge _ _) hot),fixed. now apply active.
      * intros j bound. rewrite update. unfold upd_reg.
        destruct (Nat.eqb_spec j i) as [->|different]; [now split|].
        destruct (area _ bound) as [old ok]. split; [|assumption].
        apply (W.keep _ _ _ _ old). intros a near. apply apart.
        intros [k [[<-|[]] overlap]].
        pose proof (O.separated _ _ _ _ _ _ hit (O.location 0 _ _ bound) overlap near) as eq.
        unfold r,O.row in eq. lia.
      * intros q far. apply apart. intros [k [[<-|[]] near]]. apply far. exists r. now split.
Qed.


Definition result compact child src out b :=
  match out with
  | Fault _ => None
  | Failed e => Some (VInt e)
  | Done => Some (read compact child b src)
  end.

Definition finish compact child src out b dst :=
  match result compact child src out b with
  | Some v => [word (place compact dst) (W.tagged (R.physical v))]
  | None => []
  end.

Definition suffix compact n child src out b s dst :=
  O.suffix compact n child src out b s ++ finish compact child src out b dst.

Lemma recover n cold caller s :
  represented n cold (regs caller) s -> represented n cold (regs (R.from_bank caller s)) s.
Proof.
  intros [hardware data]. split.
  - intros r member. destruct (hardware r member) as [value ok].
    cbn [R.from_bank regs hard]. rewrite N2Nat.id. split; [|assumption].
    rewrite value in ok |- *. now rewrite R.inverse.
  - intros i range. unfold fetch. rewrite (proj2 (Nat.ltb_ge i window) (proj1 range)).
    specialize (data _ range). unfold fetch in data.
    rewrite (proj2 (Nat.ltb_ge i window) (proj1 range)) in data. exact data.
Qed.

Definition file_of (x : exit * state * list StageTrace.event) := regs (snd (fst x)).

Theorem commit compact n child src out b dst cold caller s :
  O.reserved 0 n cold -> represented n cold (regs caller) s -> P.bank s 6 = W.root cold ->
  place compact dst < n -> P.stopped s = false -> O.carried compact child src out b s ->
  exists t, Block (finish compact child src out b dst) s t /\ P.stopped t = false /\
    W.outside cold (O.area 0 n) s t /\
    forall log, represented n cold (file_of (O.publish compact caller s dst out b log)) t.
Proof.
  intros R rep ptr fits ready value. apply recover in rep.
  destruct out; cbn [O.carried] in value.
  - destruct (writeback _ _ _ _ _ _ R rep ptr fits ready value)
      as [t [step [live [realized apart]]]].
    exists t. split; [exact step|]. split; [assumption|]. split; [assumption|].
    intros log. destruct value as [delivered valid]. rewrite delivered in valid.
    cbn [file_of O.publish fst snd regs write]. rewrite delivered, R.inverse by assumption. exact realized.
  - destruct (writeback _ _ _ _ _ _ R rep ptr fits ready value)
      as [t [step [live [realized apart]]]].
    exists t. split; [exact step|]. split; [assumption|]. split; [assumption|].
    intros log. destruct value as [delivered valid]. rewrite delivered in valid.
    cbn [file_of O.publish fst snd regs write]. rewrite delivered, R.inverse by assumption. exact realized.
  - exists s. split; [constructor|]. split; [assumption|]. split; [intros q _; now split|].
    intro log. exact rep.
Qed.

Theorem epilogue compact ks n child base cold a caller s src out b dst u :
  A.region n cold base -> O.reserved n child base ->
  same compact ks n a caller -> R.represents n (regs caller) s ->
  A.image n cold base (regs caller) u ->
  P.pc u = P.F.base -> P.stopped u = false -> A.cursors cold base u ->
  O.fits n child base out b u -> place compact src < child -> place compact dst < n ->
  exists t, ran (suffix compact n child src out b s dst) u t /\ P.stopped t = false /\
    W.erased base (O.area n child ++ W.active n) t /\
    (forall q, ~ W.touches base (O.area n child ++ W.active n) q ->
      ~ W.touches cold (O.area 0 n) q -> W.unchanged u t q) /\
    forall log x, outcome compact [] child x (Some (out,b,log)) ->
    exists y, outcome compact ks n
      (option_map (fun '(r,l) => (StageTrace.resume a dst src r,l)) x) (Some y) /\
      represented n cold (file_of y) t.
Proof.
  intros frame R initial rep [area saves] entry live [x0 [sp bp]] fit src_ok dst_ok.
  destruct (O.epilogue compact ks n child base a caller s src out b u R initial rep)
    as [v [steps [ready [cold_v [active [wiped [far [value back]]]]]]]].
  - intros r hit. rewrite (proj1 (rep r hit)). exact (proj1 (saves r hit)).
  - now repeat split.
  - exact x0.
  - exact fit.
  - exact src_ok.
  - destruct (commit compact n child src out b dst cold caller v (proj1 frame)
      (conj active (A.preserve _ _ _ _ _ _ _ frame area far)) (eq_trans cold_v bp) dst_ok ready value)
      as [t [step [done [apart realized]]]].
    exists t. split; [exact (from_words _ _ _ (consecutive _ _ _ _ _ steps step) [] entry)|].
    split; [assumption|]. split.
    + intros r hit. apply (W.keep _ _ _ _ (wiped r hit)). intros q near. apply apart.
      intros [k [slot overlap]]. destruct frame as [region order].
      destruct (O.footprint _ _ _ _ region slot) as [_ [_ [_ end_slot]]].
      change (saved 0) with 0 in end_slot. unfold W.slot in near. lia.
    + split.
      * intros q outside1 outside2. destruct (apart q outside2) as [bytes marks].
        unfold W.unchanged. rewrite bytes,marks. now apply far.
      * intros log x exit_ok. eexists. split; [exact (back dst log x exit_ok)|apply realized].
Qed.

Definition table :=
  (map (fun r => (A.zero r,map (fun i => (A.load r i false,A.load r i true)) A.inputs)) (W.active 24),
   map (fun i => (word i false,word i true)) (seq 0 82)).

Local Open Scope N_scope.

Definition sample :=
  let t := W.sample (C.stack + 928) in
  let bank := P.replace (P.replace (P.bank t) 6 (W.root C.stack)) 5 (P.bank t 31) in
  P.machine (P.pc t) bank [] (P.tags t) [] false.

Definition observe code :=
  match P.run code (P.F.base + P.F.extent code) 32 sample with
  | Some (_,t) => Some (P.bank t 8,P.bank t 9,P.bank t 10,P.bank t 11,P.bank t 12,P.bank t 31)
  | None => None
  end.

(* Copy the capability from position 23 twice while shifting position zero.
   A position in the caller's overflow supplies a third copy. Reading via
   the wrong assignment or erasing the tag changes the execution. *)
Example controls :
  let pointer := C.Data 256 258 264 2 in
  let scalar := C.Scalar (2^64-1) in
  let zero := C.Scalar 0 in
  let data := VCap (mkCapVal true 256 8 258 true false) in
  let caller := Machine (fun _ => 0)
    (encode (fun i => if Nat.eqb i 0 then VInt (2^64-1) else data)) empty (fun _ => false) in
  let args := [23%nat;0%nat;23%nat;81%nat] in
  let prepare compact := [word (place compact 81) true;W.store 8 false;W.store 31 true;O.error 7] in
  let get compact := A.words compact 82 5 caller args in
  let expected := Some (pointer,scalar,pointer,pointer,zero,pointer) in
  observe (prepare false ++ get false) = expected /\
  observe (prepare true ++ get true) = expected /\
  observe (prepare true ++ get false) = None /\
  observe (prepare false ++ get true) = None /\
  observe (prepare true ++ [A.load 11 45 false]) =
    Some (scalar,zero,zero,C.Scalar (P.packed pointer),zero,pointer) /\
  observe (prepare true ++ get true ++ finish true 1 0 (Failed 7) caller 23) =
    Some (pointer,scalar,pointer,pointer,zero,C.Scalar 7) /\
  observe (prepare true ++ get true ++ finish true 1 0 (Fault 2) caller 23) = expected /\
  observe [word 81 true;O.error 7;word 81 false;A.load 8 81 true] = None /\
  observe [word 81 true;O.error 7;word 81 false;A.load 8 81 false] =
    Some (C.Scalar 7,zero,zero,zero,zero,pointer).
Proof. vm_compute. repeat split. Qed.

End StageDestination.
