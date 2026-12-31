(* SPDX-License-Identifier: Apache-2.0 *)
(* Use the [two-word control frame](native_stage0_cursors.v#save) around
   fetched calls. The child may destroy c6, but must respect suspended storage. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_bank native_stage0_machine
  native_stage0_realization native_stage0_window native_stage0_return native_stage0_overflow
  native_stage0_arguments native_stage0_destination native_stage0_activation packet_steps
  native_stage0_link native_stage0_link_words native_stage0_dispatch native_stage0_cursors.
Import ListNotations NativeStage0IR StageBank StageMachine StageTrace PacketBlock.
Local Open Scope N_scope.

Module StageInvoke.
Import StageActivation StageLink.
Module K := StageCursors.

Definition protects n child pos s t :=
  forall a, a < cursor n pos \/ K.guard n child pos <= a < K.high n child pos ->
  W.unchanged s t a.

(* A nested call can update its caller's own overflow but it must leave
   every other lower byte and tag untouched, including the parent's link. *)
Definition frame n cold pos s t :=
  forall a, a < pos -> ~ W.touches cold (O.area 0 n) a -> W.unchanged s t a.

Theorem nested n child pos base s t :
  O.reserved n child pos -> K.high n child pos <= base ->
  frame child (cursor n pos) base s t -> protects n child pos s t.
Proof.
  intros R high writes a below. apply writes.
  - unfold cursor,K.high,K.guard,bill in *. lia.
  - intros [r [hit near]].
    destruct (O.footprint _ _ _ _ (proj1 (descend _ _ _ R)) hit) as [_ [_ [start end_slot]]].
    change (saved 0) with 0%nat in start,end_slot.
    unfold cursor,K.high,K.guard,bill in *. lia.
Qed.

Theorem compose n child pos s t u :
  protects n child pos s t -> protects n child pos t u -> protects n child pos s u.
Proof.
  intros first second q range.
  destruct (second q range) as [bytes tags]. unfold W.unchanged.
  rewrite bytes,tags. now apply first.
Qed.

Lemma hold q s t a b : K.record q s a b ->
  (forall j, q <= j < q + 16 -> W.unchanged s t j) -> K.record q t a b.
Proof.
  intros [first second] same. split; [eapply W.keep; [exact first|]|eapply W.keep; [exact second|]];
    intros; apply same; lia.
Qed.

Lemma transfer n child pos s t f :
  O.reserved n child pos -> K.preserved s t -> K.apart (K.guard n child pos) s t ->
  StageReturn.represents child f s /\ O.represents n child pos f s ->
  StageReturn.represents child f t /\ O.represents n child pos f t.
Proof.
  intros R regs mem [active extra]. split.
  - intros r hit. rewrite regs; [now apply active|apply W.live in hit; lia].
  - intros i range. destruct (extra _ range) as [value ok]. split; [|assumption].
    apply (W.keep _ _ _ _ value). intros j near. apply mem.
    destruct (O.footprint _ _ _ _ R (O.location n _ _ range)) as [_ [_ [_ last]]].
    unfold K.guard,bill. lia.
Qed.

Lemma caller n child pos cold a s t :
  O.reserved n child pos -> A.region n cold pos -> A.image n cold pos a s ->
  (forall j, j < cursor n pos -> W.unchanged s t j) -> A.image n cold pos a t.
Proof.
  intros R [region order] [overflowed saved'] low. split.
  - intros i range. destruct (overflowed _ range) as [value ok]. split; [|assumption].
    apply (W.keep _ _ _ _ value). intros j near. apply low.
    destruct (O.footprint _ _ _ _ region (O.location 0 _ _ range)) as [_ [_ [_ last]]].
    unfold cursor. change (saved 0) with 0%nat in last. lia.
  - intros r hit. destruct (saved' _ hit) as [value ok]. split; [|assumption].
    apply (W.keep _ _ _ _ value). intros j near. apply low.
    destruct (W.footprint _ _ _ (proj1 R) hit) as [_ [_ [_ last]]]. unfold cursor. lia.
Qed.

Lemma separate n child pos cold q :
  O.reserved n child pos -> A.region n cold pos -> K.guard n child pos <= q ->
  ~ W.touches pos (O.area n child ++ W.active n) q /\ ~ W.touches cold (O.area 0 n) q.
Proof.
  intros R [region order] upper. unfold K.guard,bill in upper. split.
  - intros [r [hit near]]. apply in_app_or in hit as [extra|active].
    + destruct (O.footprint _ _ _ _ R extra) as [_ [_ [_ last]]]. lia.
    + destruct (W.footprint _ _ _ (proj1 R) active) as [_ [_ [_ last]]]. lia.
  - intros [r [hit near]]. destruct (O.footprint _ _ _ _ region hit) as [_ [_ [_ last]]].
    change (saved 0) with 0%nat in last. lia.
Qed.

Theorem linked compact n child pos cold ks a b args src dst s text w dest parent :
  K.room n child pos -> A.region n cold pos ->
  StageRealization.same compact ks n a b -> D.represented n cold (regs b) s ->
  P.stopped s = false -> A.cursors cold pos s -> P.bank s 1 = C.Link parent -> parent < 2^36 ->
  (length args <= window)%nat -> (arguments compact args <= n)%nat ->
  (place compact src < child)%nat -> (place compact dst < n)%nat ->
  let prefix := A.prefix compact n child b args s ++ K.before n child in
  let addr := P.pc s + F.extent prefix in
  let next := addr + 4 in
  located text (P.pc s) prefix -> P.fetch text addr = Some w -> direct addr dest w = true ->
  let callee := O.callee compact n child b args in
  exists t first, P.Steps text s first t /\ map P.word first = prefix ++ [w] /\
    N.of_nat (length first) = charge n child None + 5 /\
    P.pc t = dest /\ P.stopped t = false /\ next < 2^36 /\ P.bank t 1 = C.Link next /\ P.returns t = next :: P.returns s /\
    A.cursors (cursor n pos) (K.high n child pos) t /\
    K.record (K.guard n child pos) t (C.Link parent) (W.root cold) /\
    D.represented child (cursor n pos) (regs callee) t /\
    StageRealization.same compact [] child
      (mkState (st_mem a) (init_callee_regs_list args (st_regs a) 0)
        (init_frame_slots []) (fun _ => false)) callee /\
    forall u body out final log x,
      P.Steps text t body u -> protects n child pos t u ->
      P.stopped u = false -> P.fetch text (P.pc u) = Some ret ->
      P.bank u 1 = C.Link next -> P.returns u = P.returns t ->
      P.bank u 0 = C.Scalar 0 -> P.bank u 2 = W.root (K.high n child pos) ->
      O.fits n child pos out final u ->
      StageRealization.outcome compact [] child x (Some (out,final,log)) ->
      let suffix := K.after n child ++ D.suffix compact n child src out final s dst in
      located text next suffix ->
      exists v y last, P.Steps text s (first ++ body ++ last) v /\
        map P.word last = ret :: suffix /\
        P.pc v = next + F.extent suffix /\ P.returns v = P.returns s /\
        P.stopped v = false /\ frame n cold pos s v /\
        P.bank v 1 = C.Link parent /\ A.cursors cold pos v /\
        K.record (K.guard n child pos) v (C.Scalar 0) (C.Scalar 0) /\
        W.erased pos (O.area n child ++ W.active n) v /\
        StageRealization.outcome compact ks n (option_map (fun '(r,l) => (StageTrace.resume a dst src r,l)) x)
          (Some y) /\ D.represented n cold (D.file_of y) v /\
        N.of_nat (length (first ++ body ++ last)) = N.of_nat (length body) + charge n child x + 11.
Proof.
  intros room region initial [hardware area] live state cra target short granted src_ok dst_ok
    prefix addr next loaded fetch call callee.
  pose proof (proj1 room) as R.
  assert (fp : C.stack <= cold <= C.top) by (destruct region as [[ [lo [_ hi]] _] _]; lia).
  pose proof (StageLinkWords.prefix compact n child b args s pos cold R region granted) as plain.
  destruct (A.prologue compact ks n child pos cold a b args s region R live state
    initial hardware area short granted)
    as [saved' [block [ready [ptrs [data [initial_writes [active [overflowed same]]]]]]]].
  destruct (preserve _ _ _ block plain) as [frames registers].
  destruct (K.save n child pos cold parent saved' room fp target ready ptrs
    (eq_trans (registers 1 (or_intror eq_refl)) cra))
    as [pre [push [going [adjusted [_ [frames' [regs' [held apart]]]]]]]].
  destruct (relocate _ _ _ _ loaded (consecutive _ _ _ _ _ block push)) as [before [ran [words here]]].
  change (P.pc pre = addr) in here.
  assert (valid_link : next < 2^36).
  { unfold direct in call. apply andb_true_iff in call. apply N.ltb_lt. exact (proj2 call). }
  rewrite <- here in call,fetch.
  destruct (invoke _ _ _ _ going fetch call) as [e jump].
  pose (t := StageLink.enter pre dest).
  pose (first := before ++ [P.retired (P.pc pre) w e]).
  assert (entered_run : P.Steps text s first t) by (eapply P.compose; eassumption).
  assert (all_words : map P.word first = prefix ++ [w]) by (unfold first; now rewrite map_app,words).
  assert (frames_t : P.returns t = next :: P.returns s)
    by (unfold t,next; cbn [StageLink.enter P.returns]; now rewrite here,frames',frames).
  exists t,first. split; [exact entered_run|]. split; [exact all_words|]. split.
  { apply (f_equal (@length N)) in all_words. rewrite length_map,length_app in all_words.
    unfold prefix in all_words. rewrite length_app,StageActivation.prefix in all_words.
    change (length (K.before n child)) with 4%nat in all_words. cbn [length] in all_words.
    unfold charge. lia. }
  split; [reflexivity|].
  split; [reflexivity|]. split; [assumption|]. split; [unfold next; rewrite <- here; reflexivity|]. split; [exact frames_t|].
  split; [exact adjusted|]. split; [exact held|]. split.
  - apply StageDispatch.entered. destruct (transfer _ _ _ _ _ _ R regs' apart (conj active overflowed))
      as [hot cold']. split; [exact hot|exact (proj1 (relocated n child pos _ pre) cold')].
  - split; [exact same|].
    intros u body out final log x executed changed running fetched link balance x0 sp fit outcome suffix found.
    pose proof (StageLinkWords.suffix compact n child src out final s dst u pos cold R region
      src_ok dst_ok fit) as ordinary_words.
    rewrite frames_t in balance.
    pose proof (StageLink.resume _ _ _ _ running fetched link balance) as returned.
    pose (back' := back u next (P.returns s)).
    assert (saved_record : K.record (K.guard n child pos) back' (C.Link parent) (W.root cold)).
    { eapply (hold _ t); [exact held|]. intros. apply changed. now right. }
    destruct (K.restore _ _ _ _ _ back' room fp target eq_refl x0 sp saved_record)
      as [post [pop [running' [resumed_ptrs [parent' [returned_stack [values [cleared apart']]]]]]]].
    assert (kept : A.image n cold pos (regs b) post).
    { eapply caller; [exact R|exact region|exact data|]. intros j bound.
      assert (low : j < K.guard n child pos) by (unfold cursor,K.guard,bill in *; lia).
      destruct (apart' j (or_introl low)) as [bytes tags].
      destruct (changed j (or_introl bound)) as [bytes' tags'].
      unfold W.unchanged. rewrite bytes,tags. unfold back'. cbn [back P.memory P.tags].
      rewrite bytes',tags'. exact (apart j (or_introl low)). }
    assert (fits : O.fits n child pos out final post).
    { destruct out; [eapply transfer; [exact R|exact values|exact apart'|exact fit]|exact fit|exact fit]. }
    destruct (D.epilogue compact ks n child pos cold a b s src out final dst post region R
      initial hardware kept running' resumed_ptrs fits src_ok dst_ok) as [v [steps [done [zero [far exit_ok]]]]].
    destruct (exit_ok log x outcome) as [y [resumed stored]].
    change (located text (P.pc back') suffix) in found.
    destruct (relocate _ _ _ _ found (consecutive _ _ _ _ _ pop steps)) as [after [ending [emitted cursor_end]]].
    destruct (preserve _ _ _ steps ordinary_words) as [stack fixed].
    pose (last := P.retired (P.pc u) ret [] :: after).
    exists v,y,last. split.
    + eapply P.compose; [exact entered_run|]. eapply P.compose; [exact executed|].
      exact (P.compose _ _ _ _ _ _ returned ending).
    + split; [unfold last; cbn [map P.word]; now rewrite emitted|].
      split; [exact cursor_end|]. split; [exact (eq_trans stack returned_stack)|].
      split; [exact done|]. split.
      { intros q low skip.
        assert (under : q < K.guard n child pos) by (unfold K.guard; lia).
        destruct (far q ltac:(intros [r [_ near]]; unfold W.slot in near; lia) skip) as [b1 t1].
        destruct (apart' q (or_introl under)) as [b2 t2].
        assert (earlier : q < cursor n pos) by (unfold cursor; lia).
        destruct (changed q (or_introl earlier)) as [b3 t3].
        destruct (apart q (or_introl under)) as [b4 t4].
        unfold W.unchanged. rewrite b1,t1,b2,t2. unfold back'. cbn [back P.memory P.tags].
        rewrite b3,t3. unfold t. cbn [StageLink.enter P.memory P.tags]. rewrite b4,t4.
        apply initial_writes. intros [r [_ near]]. unfold W.slot in near. lia. }
      split; [now rewrite (fixed 1 (or_intror eq_refl))|].
      split; [unfold A.cursors; rewrite (fixed 0 (or_introl eq_refl)),(fixed 2 (or_intror eq_refl)),
        (fixed 6 (or_intror eq_refl)); exact resumed_ptrs|]. split.
      * eapply (hold _ post); [exact cleared|]. intros q near.
        destruct (separate _ _ _ _ _ R region (proj1 near)). now apply far.
      * split; [exact zero|]. split; [exact resumed|]. split; [exact stored|].
        rewrite (measured compact n child src out final s x log b args dst outcome).
        apply (f_equal (@length N)) in all_words,emitted.
        unfold prefix,suffix in *. rewrite length_map,!length_app in all_words,emitted.
        unfold last. rewrite !length_app. cbn [K.before K.after K.pushes K.pops length app] in *.
        rewrite length_app in all_words. change (length (K.before n child)) with 4%nat in all_words. lia.
Qed.

End StageInvoke.
