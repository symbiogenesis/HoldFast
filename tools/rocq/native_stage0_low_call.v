(* SPDX-License-Identifier: Apache-2.0 *)
(* Discharge [linked dispatch](native_stage0_invoke.v#linked) for every
   lowered WriteU32 call to [LowByte](native_stage0_low_byte.v#body). *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_bank
  native_stage0_machine native_stage0_realization native_stage0_window native_stage0_return
  native_stage0_overflow native_stage0_arguments native_stage0_destination native_stage0_activation
  native_stage0_link native_stage0_cursors native_stage0_invoke native_stage0_low_byte native_stage0_relocations packet_steps.
Import NativeStage0IR StageBank StageMachine ListNotations PacketBlock.
Local Open Scope N_scope.

Module StageLowCall.
Import StageActivation StageLink.
Module R := StageRealization.
Module K := StageCursors.
Module L := StageLowByte.

Definition begin_call a src := mkState (st_mem a) (init_callee_regs_list [src] (st_regs a) 0)
    (init_frame_slots []) (fun _ => false).
Definition end_call a dst x := mkState (st_mem a) (upd_reg (st_regs a) dst (L.value x))
    (st_slots a) (st_loans a).
Definition prologue compact b src s :=
  A.prefix compact 31 7 b [src] s ++ K.before 31 7.
Definition epilogue compact b src dst x s :=
  K.after 31 7 ++ D.suffix compact 31 7 6 Done (L.final compact (O.callee compact 31 7 b [src]) x) s dst.

Lemma fixed compact i : (i < 31)%nat -> place compact i = i.
Proof.
  intro small. unfold place. destruct compact; [|reflexivity].
  repeat match goal with |- context [Nat.eqb i ?k] =>
    rewrite (proj2 (Nat.eqb_neq i k) ltac:(lia)) end. reflexivity.
Qed.

Lemma sizes compact b src dst s x :
  length (prologue compact b src s) = 35%nat /\
  length (epilogue compact b src dst x s) = 55%nat.
Proof.
  unfold prologue,epilogue. rewrite !length_app,StageActivation.prefix,StageActivation.suffix.
  now split.
Qed.

Lemma input compact a b s x :
  R.same compact [] 7 a b -> StageReturn.represents 7 (regs b) s ->
  st_regs a 0%nat = VInt x -> P.bank s 8 = C.Scalar x.
Proof.
  intros [_ [_ [agree _]]] hardware reg.
  pose proof (proj1 (hardware 8 (or_introl eq_refl))) as actual.
  specialize (agree 0%nat ltac:(destruct compact; exact (Nat.lt_0_succ _))).
  rewrite reg,fixed in agree by lia.
  change (VInt x = hard (regs b) 8%nat) in agree.
  change (P.bank s 8 = StageReturn.physical (hard (regs b) 8%nat)) in actual.
  now rewrite actual,<- agree.
Qed.

Theorem dispatch p d env compact pos cold ks a b src dst x s text w dest parent :
  env 4%nat = ([],L.body,6%nat) -> (src < 31)%nat -> (dst < 31)%nat ->
  st_regs a src = VInt x ->
  K.room 31 7 pos -> A.region 31 cold pos ->
  R.same compact ks 31 a b -> D.represented 31 cold (regs b) s ->
  P.stopped s = false -> A.cursors cold pos s -> P.bank s 1 = C.Link parent -> parent < 2^36 ->
  let addr := P.pc s + 140 in
  located text (P.pc s) (prologue compact b src s) -> P.fetch text addr = Some w ->
  direct addr dest w = true -> located text dest L.routine ->
  located text (addr+4) (epilogue compact b src dst x s) ->
  let result := Some (ResOk (end_call a dst x),[]) in
  StageGuard.run p (5+d) env (IRCall 4 [src] dst) a [] = result /\
  exists v y log, P.Steps text s log v /\
    map P.word log = prologue compact b src s ++ [w] ++ L.routine ++ epilogue compact b src dst x s /\
    length log = 95%nat /\ P.pc v = addr + 224 /\
    P.returns v = P.returns s /\ P.stopped v = false /\ StageInvoke.frame 31 cold pos s v /\
    P.bank v 1 = C.Link parent /\ A.cursors cold pos v /\
    K.record (K.guard 31 7 pos) v (C.Scalar 0) (C.Scalar 0) /\
    W.erased pos (W.active 31) v /\
    R.outcome compact ks 31 result (Some y) /\ D.represented 31 cold (D.file_of y) v.
Proof.
  intros calls small fits scalar room region initial rep live state link target
    addr here fetched jump code tail result.
  pose (start := begin_call a src).
  assert (value : st_regs start 0%nat = VInt x) by exact scalar.
  split.
  { cbn [Nat.add StageGuard.run]. rewrite calls.
    change (option_map (fun '(r,l) => (StageTrace.resume a dst 6 r,l))
      (StageGuard.run p (4+d) env L.body start []) = result).
    rewrite (L.source _ _ _ _ _ _ value). reflexivity. }
  assert (args : (arguments compact [src] <= 31)%nat).
  { cbn [arguments]. rewrite fixed by assumption. lia. }
  assert (bound : (place compact 6 < 7)%nat) by (rewrite fixed; lia).
  assert (writeable : (place compact dst < 31)%nat) by (rewrite fixed; lia).
  destruct (sizes compact b src dst s x) as [left right].
  assert (entry : P.pc s + F.extent (A.prefix compact 31 7 b [src] s ++ K.before 31 7) = addr).
  { unfold F.extent. unfold prologue in left. now rewrite left. }
  pose proof (StageInvoke.linked compact 31 7 pos cold ks a b [src] 6 dst s text w dest parent room
    region initial rep live state link target ltac:(unfold window; cbn; lia) args bound writeable) as call.
  cbn zeta in call. rewrite entry in call.
  destruct (call here fetched jump) as
    [t [first [ran [words [_ [pc [ready [_ [link_back [frames [ptrs [_ [active [same finish]]]]]]]]]]]]]].
  pose proof (input compact start _ _ _ same (proj1 active) value) as arg.
  destruct (L.loaded _ _ code) as [installed ret_found].
  rewrite <- pc in installed,ret_found.
  destruct (relocate _ _ _ _ installed (L.moves _ _ ready arg))
    as [local [body [emitted reached]]].
  pose (u := L.exit t (x mod 256)).
  pose (child := O.callee compact 31 7 b [src]).
  pose (answer := L.final compact child x).
  destruct (finish u local Done answer [] (Some (ResOk (L.update start x),[])))
    as [v [y [last [steps [suffix [resume [balance [done [outside [parent' [cursors' [scrubbed
      [wiped [matches [stored cost]]]]]]]]]]]]]]].
  - exact body.
  - intros j _. now split.
  - reflexivity.
  - unfold u. rewrite reached. exact ret_found.
  - exact link_back.
  - reflexivity.
  - exact (proj1 ptrs).
  - exact (proj1 (proj2 ptrs)).
  - apply L.represents. exact (proj1 active).
  - now apply L.registers.
  - exact tail.
  - exists v,y,(first ++ local ++ last)%list. split; [assumption|]. split.
    + rewrite !map_app,words,emitted,suffix. unfold L.routine,prologue,epilogue,answer,child.
      now rewrite <- !app_assoc.
    + split.
      * apply (f_equal (@length N)) in emitted. rewrite length_map in emitted.
        change (length local = 3%nat) in emitted.
        change (N.of_nat (length (first ++ local ++ last)) = N.of_nat (length local) + 81 + 11) in cost.
        lia.
      * split.
        -- change (P.pc v = addr + 4 + F.extent (epilogue compact b src dst x s)) in resume.
           unfold F.extent in resume. rewrite right in resume. lia.
        -- exact (conj balance (conj done (conj outside (conj parent'
             (conj cursors' (conj scrubbed (conj wiped (conj matches stored)))))))).
Qed.

(* Map only the selected fragments. Gaps contain zero and are outside the
   execution theorem. Offsets are word indices relative to the image base. *)
Definition fragment := (N * list N)%type.
Definition address i := F.base + 4*i.
Fixpoint pack at_word (parts : list fragment) :=
  match parts with
  | [] => []
  | (i,words) :: more =>
    repeat 0 (N.to_nat (i-at_word)) ++ words ++ pack (i + N.of_nat (length words)) more
  end.
Fixpoint ordered at_word (parts : list fragment) :=
  match parts with
  | [] => true
  | (i,words) :: more =>
    (at_word <=? i) && ordered (i + N.of_nat (length words)) more
  end.

Theorem placed parts at_word i words pre :
  ordered at_word parts = true -> N.of_nat (length pre) = at_word ->
  In (i,words) parts -> located (pre ++ pack at_word parts) (address i) words.
Proof.
  revert at_word pre. induction parts as [|[j code] more ih]; intros at_word pre valid start hit.
  - contradiction.
  - cbn [ordered] in valid. apply andb_true_iff in valid as [lo rest]. apply N.leb_le in lo.
    cbn [pack]. rewrite app_assoc.
    destruct hit as [found|later].
    + injection found as -> ->.
      eexists. eexists. split; [reflexivity|]. unfold address,F.extent.
      rewrite length_app,repeat_length,Nat2N.inj_add,start,N2Nat.id. lia.
    + rewrite app_assoc. apply ih; [assumption| |assumption].
      rewrite !length_app,repeat_length,!Nat2N.inj_add,start,N2Nat.id. lia.
Qed.

Definition tag r := if r =? 8 then W.root C.stack else C.Scalar 0.
Definition modes s :=
  W.select false (P.bank s) (W.table 31) = W.select false tag (W.table 31) /\
  W.select true (P.bank s) (W.table 31) = W.select true tag (W.table 31).

Definition left src :=
  (W.select false tag (W.table 31) ++ A.load 8 (N.of_nat src) false ::
    map A.zero [9;10;11;12;13;14]) ++ K.before 31 7.
Definition right dst :=
  K.after 31 7 ++ (O.move 14 false :: W.select true tag (W.table 31) ++ map snd (W.table 31)) ++
    [D.word dst false].

Lemma select compact b a ks src dst s x :
  modes s -> R.same compact ks 31 a b -> (src < 31)%nat -> (dst < 31)%nat ->
  st_regs a src = VInt x ->
  prologue compact b src s = left src /\ epilogue compact b src dst x s = right dst.
Proof.
  intros [l r] [_ [_ [agree _]]] small valid input'.
  assert (source : StageMachine.read compact 31 b src = VInt x).
  { rewrite <- input'. symmetry. apply R.lookup; [exact agree|rewrite fixed by assumption; assumption]. }
  split.
  - unfold prologue,A.prefix,O.prefix,left. rewrite l.
    change (((W.select false tag (W.table 31) ++ []) ++
      A.load 8 (N.of_nat (place compact src)) (W.tagged (StageReturn.physical (StageMachine.read compact 31 b src))) ::
      map A.zero [9;10;11;12;13;14])%list ++ K.before 31 7 = ((W.select false tag (W.table 31) ++ A.load 8 (N.of_nat src) false ::
      map A.zero [9;10;11;12;13;14]) ++ K.before 31 7)).
    now rewrite app_nil_r,source,fixed by assumption.
  - unfold epilogue,D.suffix,O.suffix,right. rewrite r.
    unfold D.finish,D.result. rewrite (fixed compact dst valid).
    destruct compact; reflexivity.
Qed.

Definition operation := (nat * nat * nat * N)%type.
Definition offset j := 90205 + 256 * N.of_nat j.
Definition segment (item : operation) : fragment :=
  let '(j,src,dst,w) := item in (offset j,left src ++ w :: right dst).
Definition fragments operations := (81920,L.routine) :: map segment operations.
Definition image operations := pack 0 (fragments operations).

Lemma middle text pc pre w post :
  located text pc (pre ++ w :: post) ->
  located text pc pre /\ P.fetch text (pc + F.extent pre) = Some w /\
  located text (pc + F.extent pre + 4) post.
Proof.
  intros [head [tail [-> ->]]].
  assert (sum : F.base + F.extent head + F.extent pre = F.base + F.extent (head ++ pre))
    by (unfold F.extent; rewrite length_app; lia).
  rewrite sum. split.
  - exists head,((w :: post) ++ tail). rewrite <- !app_assoc. split; reflexivity.
  - rewrite <- !app_assoc,app_assoc. split.
    + apply fetch_next.
    + exists ((head ++ pre) ++ [w]),tail. split.
      * rewrite <- !app_assoc. reflexivity.
      * unfold F.extent. rewrite !length_app. cbn [length]. lia.
Qed.

Local Opaque pack.
Theorem installed operations j src dst w :
  ordered 0 (fragments operations) = true -> In (j,src,dst,w) operations ->
  let text := image operations in let pc := StageRelocations.site 9 j in
  located text (StageRelocations.entry 8) L.routine /\
  located text (pc - 140) (left src) /\ P.fetch text pc = Some w /\
  located text (pc + 4) (right dst).
Proof.
  intros valid hit text pc.
  pose proof (placed _ 0 81920 L.routine [] valid eq_refl (in_eq _ _)) as leaf.
  assert (slot : In (segment (j,src,dst,w)) (fragments operations)) by (right; now apply in_map).
  pose proof (placed _ 0 (offset j) (left src ++ w :: right dst) [] valid eq_refl slot) as selected.
  split; [exact leaf|].
  assert (at_pc : address (offset j) = pc - 140)
    by (unfold address,offset,pc,StageRelocations.site,StageRelocations.entry,F.base; lia).
  destruct (middle text (address (offset j)) (left src) w (right dst) selected) as [a [b c]].
  assert (start : address (offset j) + F.extent (left src) = pc).
  { change (F.extent (left src)) with 140. unfold address,offset,pc,StageRelocations.site,
      StageRelocations.entry,F.base; lia. }
  now rewrite start in b,c; rewrite at_pc in a.
Qed.

Definition check (item : operation) :=
  let '(j,src,dst,w) := item in
  (src <? 31)%nat && (dst <? 31)%nat &&
  direct (StageRelocations.site 9 j) (StageRelocations.entry 8) w.
Definition checked operations :=
  ordered 0 (fragments operations) && forallb check operations.

Theorem execute p d env compact pos cold ks a b src dst x s operations j w parent :
  env 4%nat = ([],L.body,6%nat) ->
  checked operations = true -> In (j,src,dst,w) operations ->
  P.pc s = StageRelocations.site 9 j - 140 ->
  modes s -> st_regs a src = VInt x ->
  K.room 31 7 pos -> A.region 31 cold pos ->
  R.same compact ks 31 a b -> D.represented 31 cold (regs b) s ->
  P.stopped s = false -> A.cursors cold pos s -> P.bank s 1 = C.Link parent -> parent < 2^36 ->
  let result := Some (ResOk (end_call a dst x),[]) in
  StageGuard.run p (5+d) env (IRCall 4 [src] dst) a [] = result /\
  exists v y log, P.Steps (image operations) s log v /\
    length log = 95%nat /\ P.pc v = StageRelocations.site 9 j + 224 /\
    P.returns v = P.returns s /\ P.stopped v = false /\ StageInvoke.frame 31 cold pos s v /\
    P.bank v 1 = C.Link parent /\ A.cursors cold pos v /\
    K.record (K.guard 31 7 pos) v (C.Scalar 0) (C.Scalar 0) /\
    W.erased pos (W.active 31) v /\
    R.outcome compact ks 31 result (Some y) /\ D.represented 31 cold (D.file_of y) v.
Proof.
  intros calls valid hit entry tags scalar room region initial rep live state link target result.
  apply andb_true_iff in valid as [order all]. rewrite forallb_forall in all.
  specialize (all _ hit). cbn [check] in all.
  apply andb_true_iff in all as [bounds jump]. apply andb_true_iff in bounds as [lo hi].
  apply Nat.ltb_lt in lo. apply Nat.ltb_lt in hi.
  destruct (select compact b a ks src dst s x tags initial lo hi scalar) as [pre post].
  destruct (installed _ _ _ _ _ order hit) as [code [head [fetched tail]]].
  assert (pc : P.pc s + 140 = StageRelocations.site 9 j).
  { rewrite entry. unfold StageRelocations.site,StageRelocations.entry. lia. }
  pose proof (dispatch p d env compact pos cold ks a b src dst x s (image operations) w
    (StageRelocations.entry 8) parent calls lo hi scalar room region initial rep live state link target)
    as run.
  cbn zeta in run. rewrite pc,pre,post,entry in run.
  destruct (run head fetched jump code tail) as [ok [v [y [log [steps [_ done]]]]]].
  split; [exact ok|]. exists v,y,log. exact (conj steps done).
Qed.

Example controls :
  ordered 0 [(2,[ret;ret]);(4,[ret])] = true /\
  ordered 0 [(2,[ret;ret]);(3,[ret])] = false /\
  ordered 0 [(4,[ret]);(2,[ret])] = false /\
  checked [(0%nat,2%nat,24%nat,0)] = false.
Proof. vm_compute. repeat split. Qed.

End StageLowCall.
