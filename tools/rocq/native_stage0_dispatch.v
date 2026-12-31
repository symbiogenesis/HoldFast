(* SPDX-License-Identifier: Apache-2.0 *)
(* Compose the [selected transfers](native_stage0_activation.v#dispatch)
   with the actual PC, return link and continuation stack in one text. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_bank native_stage0_machine
  native_stage0_realization native_stage0_window native_stage0_return native_stage0_overflow
  native_stage0_arguments native_stage0_destination native_stage0_activation packet_steps
  native_stage0_link native_stage0_link_words.
Import ListNotations NativeStage0IR StageBank StageMachine StageTrace PacketBlock.
Local Open Scope N_scope.

Module StageDispatch.
Import StageActivation StageLink.

Lemma entered child cold f t dest :
  D.represented child cold f t -> D.represented child cold f (StageLink.enter t dest).
Proof.
  intros [active area]. split; [|exact area].
  intros r hit. cbn [StageLink.enter P.bank]. unfold P.replace.
  assert (r <> 1) by (apply W.live in hit; lia).
  now rewrite (proj2 (N.eqb_neq r 1) H); apply active.
Qed.

(* [StageActivation.preserved](native_stage0_activation.v#preserved)
   requires the child's writes to respect the caller's frame. Jumps
   themselves preserve all byte and tag observations. *)
Theorem linked compact n child pos cold ks a b args src dst s text w dest :
  O.reserved n child pos -> A.region n cold pos ->
  StageRealization.same compact ks n a b -> D.represented n cold (regs b) s ->
  P.stopped s = false -> A.cursors cold pos s ->
  (length args <= window)%nat -> (arguments compact args <= n)%nat ->
  (place compact src < child)%nat -> (place compact dst < n)%nat ->
  let prefix := A.prefix compact n child b args s in
  let addr := P.pc s + F.extent prefix in
  let next := addr + 4 in
  located text (P.pc s) prefix -> P.fetch text addr = Some w -> direct addr dest w = true ->
  let callee := O.callee compact n child b args in
  exists t first, P.Steps text s first t /\ map P.word first = prefix ++ [w] /\
    P.pc t = dest /\ P.bank t 1 = C.Link next /\ P.returns t = next :: P.returns s /\
    D.represented child (cursor n pos) (regs callee) t /\
    StageRealization.same compact [] child
      (mkState (st_mem a) (init_callee_regs_list args (st_regs a) 0)
        (init_frame_slots []) (fun _ => false)) callee /\
    forall u body out final log x,
      P.Steps text t body u -> changes (cursor n pos) t u ->
      P.stopped u = false -> P.fetch text (P.pc u) = Some ret ->
      P.bank u 1 = C.Link next -> P.returns u = P.returns t ->
      A.cursors cold pos u -> O.fits n child pos out final u ->
      StageRealization.outcome compact [] child x (Some (out,final,log)) ->
      let suffix := D.suffix compact n child src out final s dst in
      located text next suffix ->
      exists v y last, P.Steps text s (first ++ body ++ last) v /\
        map P.word last = ret :: suffix /\
        P.pc v = next + F.extent suffix /\ P.returns v = P.returns s /\
        W.erased pos (O.area n child ++ W.active n) v /\
        StageRealization.outcome compact ks n (option_map (fun '(r,l) => (StageTrace.resume a dst src r,l)) x)
          (Some y) /\ D.represented n cold (D.file_of y) v /\
        N.of_nat (length (first ++ body ++ last)) = N.of_nat (length body) + charge n child x + 2.
Proof.
  intros R region initial [hardware area] live state short granted src_ok dst_ok
    prefix addr next loaded fetch call callee.
  pose proof (StageLinkWords.prefix compact n child b args s pos cold R region granted) as plain.
  destruct (A.prologue compact ks n child pos cold a b args s region R live state
    initial hardware area short granted) as [pre [block [ready [_ [data [_ [active [overflowed same]]]]]]]].
  destruct (relocate _ _ _ _ loaded block) as [before [ran [words here]]].
  destruct (preserve _ _ _ block plain) as [frames _].
  change (P.pc pre = addr) in here.
  rewrite <- here in call,fetch.
  destruct (invoke _ _ _ _ ready fetch call) as [e jump].
  pose (t := StageLink.enter pre dest).
  pose (first := before ++ [P.retired (P.pc pre) w e]).
  assert (entered_run : P.Steps text s first t) by (eapply P.compose; eassumption).
  assert (all_words : map P.word first = prefix ++ [w]) by (unfold first; now rewrite map_app,words).
  assert (frames_t : P.returns t = next :: P.returns s)
    by (unfold t,next; cbn [StageLink.enter P.returns]; now rewrite here,frames).
  exists t,first. split; [exact entered_run|]. split; [exact all_words|]. split; [reflexivity|].
  split; [unfold next; rewrite <- here; reflexivity|]. split; [exact frames_t|]. split.
  - apply entered. split; [exact active|exact (proj1 (relocated n child pos _ pre) overflowed)].
  - split; [exact same|].
    intros u body out final log x executed changed running fetched link balance ptrs fit outcome
      suffix found.
    pose proof (StageLinkWords.suffix compact n child src out final s dst u pos cold R region
      src_ok dst_ok fit) as ordinary_words.
    rewrite frames_t in balance.
    pose proof (StageLink.resume _ _ _ _ running fetched link balance) as returned.
    pose (resume_state := back u next (P.returns s)).
    assert (kept : A.image n cold pos (regs b) resume_state).
    { exact (preserved n child cold pos (regs b) t u region R data changed). }
    assert (fits : O.fits n child pos out final resume_state) by (destruct out; exact fit).
    destruct (D.epilogue compact ks n child pos cold a b s src out final dst resume_state region R
      initial hardware kept eq_refl ptrs fits src_ok dst_ok) as [v [steps [_ [zero [_ exit_ok]]]]].
    destruct (exit_ok log x outcome) as [y [resumed stored]].
    change (located text (P.pc resume_state) suffix) in found.
    destruct (relocate _ _ _ _ found steps) as [after [ending [emitted cursor_end]]].
    destruct (preserve _ _ _ steps ordinary_words) as [stack _].
    pose (last := P.retired (P.pc u) ret [] :: after).
    exists v,y,last. split.
    + eapply P.compose; [exact entered_run|]. eapply P.compose; [exact executed|].
      exact (P.compose _ _ _ _ _ _ returned ending).
    + split; [unfold last; cbn [map P.word]; now rewrite emitted|].
      split; [exact cursor_end|]. split; [exact stack|]. split; [exact zero|].
      split; [exact resumed|]. split; [exact stored|].
      rewrite (measured compact n child src out final s x log b args dst outcome).
      apply (f_equal (@length N)) in all_words,emitted.
      rewrite length_map,length_app in all_words. rewrite length_map in emitted.
      fold prefix suffix. unfold last. rewrite !length_app. cbn [length] in *. lia.
Qed.

(* One reachable nested return, including preservation of the parent's
   link and c6 in a separate aligned private frame. The leaf clobbers
   its pointer register and recovers it from the higher stack address. *)
Definition pointer := C.Data 256 258 264 2.
Definition base := C.stack + 16.
Definition initial :=
  P.machine F.base
    (fun r => if r =? 2 then W.root base else if r =? 6 then W.root C.stack else
      if r =? 8 then pointer else if r =? 9 then C.Scalar 7 else C.Scalar 0)
    [] (fun _ => C.Unknown) [] false.
Definition caller := Machine (fun _ => 0)
  (encode (fun i => if Nat.eqb i 0 then VCap (mkCapVal true 256 8 258 true false) else VInt 7))
  empty (fun _ => false).
Definition args := [1%nat;0%nat].
Definition head := A.prefix false 2 2 caller args initial.
Definition tail := D.suffix false 2 2 1 Done (O.callee false 2 2 caller args) initial 1.
Definition stop := F.base + 44.
Definition retired := (List.seq 0 5 ++ List.seq 12 5 ++ List.seq 23 5 ++ List.seq 17 6 ++ List.seq 5 6)%list.

Definition residue t off := (P.B.little_endian (P.memory t) (base + off) 8,P.tags t ((base + off)/8)).
Definition observation text fuel :=
  match P.run text stop fuel initial with
  | Some (log,t) => Some (map P.location log,P.returns t,P.bank t 2,P.bank t 6,
      P.bank t 8,P.bank t 9,map (residue t) [0;16;32;40;48])
  | None => None
  end.
Definition expected := Some (map (fun i => F.base + 4 * N.of_nat i) retired,([] : list N),
  W.root base,W.root C.stack,pointer,pointer,repeat (Some 0,C.Unknown) 5).
Definition patch (text : list N) i w := firstn i text ++ w :: skipn (S i) text.

Definition control text :=
  firstn 4 text = head /\ firstn 6 (skipn 5 text) = tail /\
  forallb ordinary head = true /\ forallb ordinary tail = true /\
  observation text 27 = expected /\
  observation text 26 = None /\
  observation (patch text 16 0x1c0006f) 27 = None /\
  observation (patch text 19 0x281208f) 27 = None /\
  observation (patch text 17 0xfd81115b) 27 = None /\
  observation (patch text 25 0x13483) 27 = None.

Theorem executed text :
  control text ->
  exists log t, P.Steps text initial log t /\ P.pc t = stop /\
    map P.location log = map (fun i => F.base + 4 * N.of_nat i) retired /\
    P.returns t = [] /\ P.bank t 2 = W.root base /\ P.bank t 6 = W.root C.stack /\
    P.bank t 8 = pointer /\ P.bank t 9 = pointer /\
    map (residue t) [0;16;32;40;48] = repeat (Some 0,C.Unknown) 5.
Proof.
  intros [_ [_ [_ [_ [pass _]]]]]. unfold observation in pass.
  destruct (P.run _ _ _ _) as [[log t]|] eqn:run; [|discriminate].
  destruct (P.sound _ _ _ _ _ _ run) as [steps reached].
  unfold expected in pass. exists log,t.
  remember (map (residue t) [0;16;32;40;48]) as cells.
  injection pass as pcs stack c2 c6 c8 c9 zero. repeat split; assumption.
Qed.

End StageDispatch.
