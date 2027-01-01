(* SPDX-License-Identifier: Apache-2.0 *)
(* Run all four [byte publications](native_stage0_word_call.v#publish_byte)
   after checking the loan bytes at the relocated function entry. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_bank
  native_stage0_machine native_stage0_window native_stage0_return native_stage0_overflow
  native_stage0_arguments native_stage0_destination native_stage0_activation native_stage0_link
  native_stage0_low_byte native_stage0_low_call native_stage0_relocations native_stage0_word
  native_stage0_word_call packet_steps native_slot_check.
Import NativeStage0IR StageBank ListNotations PacketBlock.
Local Open Scope N_scope.

Module StageWordImage.
Import StageActivation StageLink StageWord StageWordCall.

Definition entry := StageRelocations.entry 9.
Definition approved := entry + 36.
Definition denied := entry + 40.
Definition point := 0x229183db.
Definition probe (j : nat) := 0x3c283 + N.of_nat j * 2^20.
Definition refuse (j : nat) :=
  match j with O => 0x2029063 | 1%nat => 0x29c63 | 2%nat => 0x29863 | _ => 0x29463 end.
Definition failure := 0x100f13.
Definition jump := 0x1500006f.
Definition skip := 0x2800006f.
Definition scrub := 0x393.
Definition zero := 0xf13.
Definition branch (j : nat) :=
  match j with O => 0xe01f70ef | 1%nat => 0xa01f70ef | 2%nat => 0xe00f70ef | _ => 0xa00f70ef end.
Definition before j := match j with O => 0 | _ => 2 end.
Definition start_pc j := site j - 140 - 4 * before j.
Definition finish j := site j + 236.
Definition part j : list Call.fragment :=
  let i := Call.offset j in
  [(i - before j, prepare j); (i, Call.left (arg j)); (i + 35,[branch j]);
   (i + 36,Call.right (dst j)); (i + 91,publish j);
   (i + 94,if (j <? 3)%nat then [skip] else [scrub;zero;ret])].
Definition checks :=
  (90112,[point]) ::
  flat_map (fun j => [(90113+2*N.of_nat j,[probe j]); (90114+2*N.of_nat j,[refuse j])]) (List.seq 0 4).
Definition parts := (81920,L.routine) ::
  (checks ++ (90121,[jump]) :: (90122,[scrub;failure;ret]) :: flat_map part (List.seq 0 4)).
Definition text := Call.pack 0 parts.

Lemma present i words : In (i,words) parts -> located text (Call.address i) words.
Proof.
  intro hit. apply (Call.placed parts 0 i words []); [vm_compute;reflexivity|reflexivity|exact hit].
Qed.

Local Opaque text.
Lemma single addr w : located text addr [w] -> P.fetch text addr = Some w.
Proof. intros [pre [post [-> ->]]]. apply fetch_next. Qed.

Theorem installed j : (j < 4)%nat ->
  located text (start_pc j) (prepare j) /\
  located text (site j - 140) (Call.left (arg j)) /\ P.fetch text (site j) = Some (branch j) /\
  direct (site j) leaf (branch j) = true /\ located text leaf L.routine /\
  located text (site j+4) (Call.right (dst j)) /\
  located text (site j+224) (publish j) /\
  located text (finish j) (if (j <? 3)%nat then [skip] else [scrub;zero;ret]).
Proof.
  intro bound.
  assert (piece : forall i code, In (i,code) (part j) -> located text (Call.address i) code).
  { intros i code hit. apply present. right. apply in_or_app. right. right. right. apply in_flat_map.
    exists j. split; [apply in_seq; lia|exact hit]. }
  set (i := Call.offset j).
  assert (at_site : Call.address (i+35) = site j) by
    (unfold Call.address,i,Call.offset,site,StageRelocations.site,StageRelocations.entry; lia).
  assert (head : Call.address i = site j - 140) by (rewrite <- at_site; unfold Call.address; lia).
  assert (lo : Call.address (i - before j) = start_pc j).
  { unfold start_pc. rewrite <- head. unfold Call.address,i,Call.offset. destruct j; cbn [before]; lia. }
  assert (a : Call.address (i+36) = site j + 4) by (rewrite <- at_site; unfold Call.address; lia).
  assert (b : Call.address (i+91) = site j + 224) by (rewrite <- at_site; unfold Call.address; lia).
  assert (c : Call.address (i+94) = finish j) by (unfold finish; rewrite <- at_site; unfold Call.address; lia).
  split; [rewrite <- lo; apply piece; now left|].
  split; [rewrite <- head; apply piece; right; now left|].
  split; [apply single; rewrite <- at_site; apply piece; do 2 right; now left|].
  split; [cases j; reflexivity|].
  split; [exact (present 81920 L.routine (in_eq _ _))|].
  split; [rewrite <- a; apply piece; do 3 right; now left|].
  split; [rewrite <- b; apply piece; do 4 right; now left|].
  rewrite <- c. apply piece. do 5 right. now left.
Qed.

Definition segment j :=
  prepare j ++ (Call.left (arg j) ++ [branch j] ++ L.routine ++ Call.right (dst j)) ++ publish j.
Definition route :=
  [jump] ++ (segment 0 ++ [skip]) ++ (segment 1 ++ [skip]) ++ (segment 2 ++ [skip])
    ++ segment 3 ++ [scrub;zero;ret].

Section Run.
Context (z : job) (ok : valid z).

Theorem one s f j :
  live z s -> D.represented 31 (cold z) f s -> (j < 4)%nat -> P.pc s = start_pc j ->
  exists t g log, P.Steps text s log t /\ map P.word log = segment j /\
    N.of_nat (length log) = before j + 98 /\
    P.pc t = finish j /\ live z t /\ D.represented 31 (cold z) g t /\ changed z j s t.
Proof.
  intros active rep bound pc.
  destruct (installed _ bound) as [pre [left [word [jumps [code [right [stores _]]]]]]].
  destruct (prepare_arg z s f j ok active rep bound) as [u [d [init [ready [data [src frame1]]]]]].
  rewrite <- pc in pre.
  destruct (relocate _ _ _ _ pre init) as [first [ran [words at_call]]].
  assert (size : N.of_nat (length (prepare j)) = before j) by (destruct j; reflexivity).
  assert (here : P.pc u = site j - 140).
  { rewrite at_call,pc. unfold start_pc,F.extent. rewrite size.
    unfold site,StageRelocations.site. destruct j; cbn [before]; lia. }
  destruct (linked z u d j text (branch j) ok ready data bound src here left word jumps code right) as
    [v [e [middle [call [trace [count [at_store [resumed [spill [result [frame2 _]]]]]]]]]]].
  destruct (publish_byte z v e j ok resumed spill bound result) as [t [block [final [end_rep update]]]].
  rewrite <- at_store in stores.
  destruct (relocate _ _ _ _ stores block) as [last [stored [ops end_pc]]].
  exists t,e,(first ++ middle ++ last)%list. split.
  - eapply P.compose; [exact ran|]. eapply P.compose; eassumption.
  - split; [now rewrite !map_app,words,trace,ops|].
    apply (f_equal (@length N)) in words,ops. rewrite length_map in words,ops.
    split.
    + change (length last = 3%nat) in ops. rewrite !length_app. lia.
    + split.
      * rewrite end_pc,at_store. change (F.extent (publish j)) with 12. unfold finish. lia.
      * split; [exact final|]. split; [exact end_rep|]. intros q low.
        destruct (earlier _ _ _ _ frame1 frame2 q low) as [mem tag]. now rewrite <- mem,<- tag; apply update.
Qed.

Lemma hop s f dest w :
  live z s -> D.represented 31 (cold z) f s -> P.fetch text (P.pc s) = Some w ->
  w = jump \/ w = skip -> F.jump_pc (P.pc s) w = dest ->
  let t := P.jump s dest in
  P.Steps text s [P.retired (P.pc s) w []] t /\ live z t /\ D.represented 31 (cold z) f t.
Proof.
  intros valid_s data found choice pc t. split.
  - econstructor; [exact (running _ _ valid_s)|assumption| |constructor].
    unfold t. rewrite <- pc. destruct choice as [->| ->]; reflexivity.
  - split; [|exact data].
    refine (again z s t valid_s _ eq_refl (cursors _ _ valid_s) (link _ _ valid_s) eq_refl).
    intros r hit. reflexivity.
Qed.

Lemma next s f j : live z s -> D.represented 31 (cold z) f s -> (j < 3)%nat ->
  P.pc s = start_pc j ->
  exists t g log, P.Steps text s log t /\ map P.word log = segment j ++ [skip] /\
    N.of_nat (length log) = before j + 99 /\
    P.pc t = start_pc (Datatypes.S j) /\ live z t /\ D.represented 31 (cold z) g t /\ changed z j s t.
Proof.
  intros active rep bound pc.
  destruct (one s f j active rep ltac:(lia) pc) as [u [g [first [run [trace [cost [pos [live' [data change]]]]]]]]].
  assert (fetched : P.fetch text (P.pc u) = Some skip).
  { rewrite pos. apply single. destruct (installed j ltac:(lia)) as [_ [_ [_ [_ [_ [_ [_ tail]]]]]]].
    now rewrite (proj2 (Nat.ltb_lt _ _) bound) in tail. }
  assert (step : F.jump_pc (P.pc u) skip = start_pc (Datatypes.S j)).
  { rewrite pos. destruct j as [|[|[|j]]]; [reflexivity|reflexivity|reflexivity|lia]. }
  destruct (hop u g _ _ live' data fetched (or_intror eq_refl) step) as [jumped [ready fits]].
  exists (P.jump u (start_pc (Datatypes.S j))),g,(first ++ [P.retired (P.pc u) skip []]).
  split; [eapply P.compose; eassumption|]. split; [now rewrite map_app,trace|].
  split; [rewrite length_app; cbn [length]; lia|].
  split; [reflexivity|]. split; [assumption|]. split; [assumption|exact change].
Qed.

Definition clear s :=
  PacketBlock.assign (PacketBlock.assign s 7 (C.Scalar 0)) 30 (C.Scalar 0).

Lemma leave s tail : live z s -> P.pc s = finish 3 -> stack z = parent z :: tail ->
  let t := back (clear s) (parent z) tail in
  exists log, P.Steps text s log t /\ map P.word log = [scrub;zero;ret] /\ length log = 3%nat /\
    A.cursors (cold z) (pos z) t /\ P.bank t 7 = C.Scalar 0 /\ P.bank t 30 = C.Scalar 0.
Proof.
  intros ready pc callers t.
  destruct (installed 3 ltac:(lia)) as [_ [_ [_ [_ [_ [_ [_ end_code]]]]]]].
  change (located text (finish 3) ([scrub;zero] ++ ret :: [])) in end_code.
  rewrite <- pc in end_code.
  destruct (Call.middle text (P.pc s) [scrub;zero] ret [] end_code) as [words [fetched _]].
  assert (zero_reg := proj1 (cursors _ _ ready)).
  assert (sequence : Block [scrub;zero] s (clear s)).
  { pose (u := PacketBlock.assign s 7 (C.Scalar 0)).
    eapply Next with (t := u) (es := [P.Register 7 0 0]); [exact (running _ _ ready)| |reflexivity|].
    - change (P.write s (P.pc s+4) (P.returns s) 7 (P.compute scrub (P.bank s 0) (P.bank s 0)) =
        Some ([P.Register 7 0 0],u)). now rewrite zero_reg.
    - eapply Next with (t := clear s) (es := [P.Register 30 0 0]); [reflexivity| |reflexivity|constructor].
      change (P.write u (P.pc u+4) (P.returns u) 30 (P.compute zero (P.bank s 0) (P.bank s 0)) =
        Some ([P.Register 30 0 0],clear s)). now rewrite zero_reg. }
  destruct (relocate _ _ _ _ words sequence) as [log [ran [seen next_pc]]].
  rewrite <- next_pc in fetched.
  pose proof (resume text (clear s) (parent z) tail eq_refl fetched (link _ _ ready)
    (eq_trans (chain _ _ ready) callers)) as ended.
  exists (log ++ [P.retired (P.pc (clear s)) ret []]).
  split; [eapply P.compose; eassumption|]. split; [now rewrite map_app,seen|]. split.
  - apply (f_equal (@length N)) in seen. rewrite length_map in seen. rewrite length_app,seen. reflexivity.
  - split; [exact (cursors _ _ ready)|now split].
Qed.

Definition published s t :=
  (forall j, (j < 4)%nat ->
    P.B.last_write (P.memory t) (address z + N.of_nat j) = Some (byte (x z) j) /\
    P.tags t ((address z + N.of_nat j)/8) = C.Unknown) /\
  (forall q, q < cold z -> q < address z \/ address z + 4 <= q ->
    P.B.last_write (P.memory t) q = P.B.last_write (P.memory s) q) /\
  (forall q, q < cold z -> (forall j, (j < 4)%nat -> q/8 <> (address z + N.of_nat j)/8) ->
    P.tags t (q/8) = P.tags s (q/8)).

Lemma effects s a b c t :
  changed z 0 s a -> changed z 1 a b -> changed z 2 b c -> changed z 3 c t ->
  published s t.
Proof.
  intros first second third fourth.
  Ltac unfold_effects q low first second third fourth :=
    destruct (fourth q low) as [m3 t3]; destruct (third q low) as [m2 t2];
    destruct (second q low) as [m1 t1]; destruct (first q low) as [m0 t0].
  split.
  - intros j range. pose (q := address z + N.of_nat j).
    assert (low : q < cold z) by (unfold q; pose proof (space _ ok); pose proof (end_data _ ok); lia).
    unfold_effects q low first second third fourth. fold q. rewrite m3,m2,m1,m0,t3,t2,t1,t0. unfold q.
    cases j; split.
    all: try solve [repeat match goal with |- context [?a =? ?b] =>
      first [rewrite N.eqb_refl | rewrite (proj2 (N.eqb_neq a b) ltac:(lia))] end; reflexivity].
    all: rewrite N.eqb_refl; repeat match goal with |- context [if ?x then _ else _] => destruct x end; reflexivity.
  - split.
    + intros q low far. unfold_effects q low first second third fourth. rewrite m3,m2,m1,m0.
      repeat match goal with |- context [?a =? ?b] =>
        rewrite (proj2 (N.eqb_neq a b) ltac:(lia)) end. reflexivity.
    + intros q low far. unfold_effects q low first second third fourth. rewrite t3,t2,t1,t0.
      now rewrite (proj2 (N.eqb_neq _ _) (far 3%nat ltac:(lia))), (proj2 (N.eqb_neq _ _) (far 2%nat ltac:(lia))),
        (proj2 (N.eqb_neq _ _) (far 1%nat ltac:(lia))), (proj2 (N.eqb_neq _ _) (far 0%nat ltac:(lia))).
Qed.

Theorem execute s f tail :
  live z s -> D.represented 31 (cold z) f s -> P.pc s = approved -> stack z = parent z :: tail ->
  exists t log, P.Steps text s log t /\ map P.word log = route /\ length log = 405%nat /\ P.pc t = parent z /\
    P.returns t = tail /\ A.cursors (cold z) (pos z) t /\ P.bank t 7 = C.Scalar 0 /\
    P.bank t 30 = C.Scalar 0 /\ published s t.
Proof.
  intros active data pc callers.
  assert (found : P.fetch text (P.pc s) = Some jump).
  { rewrite pc. apply single. apply (present 90121 [jump]). right. apply in_or_app. right. now left. }
  assert (here : F.jump_pc (P.pc s) jump = start_pc 0) by (now rewrite pc).
  destruct (hop _ _ _ _ active data found (or_introl eq_refl) here) as [entered [init loaded]].
  destruct (next _ _ 0 init loaded ltac:(lia) eq_refl) as [a [fa [la [ran0 [w0 [n0 [p0 [a0 [d0 c0]]]]]]]]].
  destruct (next _ _ 1 a0 d0 ltac:(lia) p0) as [b [fb [lb [ran1 [w1 [n1 [p1 [a1 [d1 c1]]]]]]]]].
  destruct (next _ _ 2 a1 d1 ltac:(lia) p1) as [c [fc [lc [ran2 [w2 [n2 [p2 [a2 [d2 c2]]]]]]]]].
  destruct (one _ _ 3 a2 d2 ltac:(lia) p2) as [d [fd [ld [ran3 [w3 [n3 [p3 [a3 [_ c3]]]]]]]]].
  destruct (leave _ _ a3 p3 callers) as [last [retired [words [cost [ptr [clean result]]]]]].
  exists (back (clear d) (parent z) tail),
    ([P.retired (P.pc s) jump []] ++ la ++ lb ++ lc ++ ld ++ last)%list.
  split.
  - eapply P.compose; [exact entered|]. eapply P.compose; [exact ran0|].
    eapply P.compose; [exact ran1|]. eapply P.compose; [exact ran2|]. eapply P.compose; eassumption.
  - split; [now rewrite !map_app,w0,w1,w2,w3,words|]. split.
    + rewrite !length_app. cbn [length]. cbn [before] in n0,n1,n2,n3. lia.
    + split; [reflexivity|]. split; [reflexivity|]. split; [exact ptr|]. split; [exact clean|].
      split; [exact result|]. exact (effects _ _ _ _ _ c0 c1 c2 c3).
Qed.

Theorem correspondence env policy st origin base len offset s f tail :
  env 4%nat = ([],L.body,6%nat) ->
  lo z = origin + N.of_nat base -> hi z = origin + N.of_nat (base+len) -> off z = N.of_nat offset ->
  StageGuard.clean policy (events (base+offset) (x z)) = true ->
  live z s -> D.represented 31 (cold z) f s -> P.pc s = approved -> stack z = parent z :: tail ->
  exists final t log,
    StageGuard.run policy 24 env caller (NativeSlots.word_entry st base len offset (x z) true true) [] =
      Some (ResOk final,events (base+offset) (x z)) /\
    NativeSlots.packed (st_mem final) (base+offset) = x z /\
    st_slots final = st_slots st /\ st_loans final = st_loans st /\
    P.Steps text s log t /\ map P.word log = route /\ length log = 405%nat /\ P.pc t = parent z /\
    P.returns t = tail /\
    A.cursors (cold z) (pos z) t /\ P.bank t 7 = C.Scalar 0 /\
    P.bank t 30 = H.physical (st_regs final 22%nat) /\ published s t /\
    forall j, (j < 4)%nat -> P.B.last_write (P.memory t) (origin + N.of_nat (base+offset+j)) =
      Some (st_mem final (base+offset+j)%nat).
Proof.
  intros calls lo' hi' off' permitted active data pc stack'.
  assert (extent : (offset+4 <= len)%nat).
  { pose proof (space _ ok) as enough. unfold address in enough. lia. }
  destruct (guarded env st base len offset (x z) policy calls extent)
    as [final [memory [slots [loans [result run]]]]]. rewrite permitted in run.
  destruct (execute s f tail active data pc stack')
    as [t [log [steps [trace [cost [back [popped [ptr [clean [ret_value writes]]]]]]]]]].
  exists final,t,log. split; [exact run|]. split.
  - rewrite memory. now apply NativeSlots.word_roundtrip,width.
  - split; [exact slots|]. split; [exact loans|]. split; [exact steps|]. split; [exact trace|]. split; [exact cost|].
    split; [exact back|]. split; [exact popped|]. split; [exact ptr|]. split; [exact clean|].
    split; [rewrite result; exact ret_value|]. split; [exact writes|]. intros j bound.
    rewrite memory,StageWord.stored by assumption.
    replace (origin + N.of_nat (base+offset+j)) with (address z + N.of_nat j) by (unfold address; lia).
    exact (proj1 (proj1 writes j bound)).
Qed.

End Run.

Example controls :
  let p := C.stack + 16 in
  let sample hi perm := P.machine entry (fun i => if i =? 7 then C.Data p p hi perm
    else if i =? 5 then C.Scalar 55 else C.Scalar 0x12345678) [] (fun _ => C.Unknown) [] false in
  let run n perm j := option_map fst (P.execute (sample (p+n) perm) (sb j)) in
  let shift_at j := option_map fst (P.execute (sample (p+4) 6) (srli j)) in
  run 4 6 3%nat = Some [P.Store (p+3) 1 0 55] /\ run 3 6 3%nat = None /\ run 4 2 3%nat = None /\
  run 4 6 4%nat = None /\ shift_at 2%nat = Some [P.Register 5 0 0x1234] /\
  shift_at 3%nat = Some [P.Register 5 0 0x12] /\
  StageGuard.clean (fun q _ => negb (Nat.eqb q 3)) (events 1 0x12345678) = false /\
  F.jump_pc (finish 0) skip = start_pc 1 /\ F.jump_pc (finish 0) (skip+2^20) <> start_pc 1.
Proof. vm_compute. repeat split. discriminate. Qed.

End StageWordImage.
