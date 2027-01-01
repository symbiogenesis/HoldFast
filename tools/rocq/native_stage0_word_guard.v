(* SPDX-License-Identifier: Apache-2.0 *)
(* Check the caller's read-only loan bytes before any store in the
   [relocated writer](native_stage0_word_image.v#correspondence). *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_authority native_stage0_entry
  native_stage0_bank native_stage0_machine native_stage0_window native_stage0_return native_stage0_overflow
  native_stage0_arguments native_stage0_destination native_stage0_activation native_stage0_link
  native_stage0_low_byte native_stage0_low_call native_stage0_relocations native_stage0_word
  native_stage0_word_call native_stage0_word_image native_stage0_envelope native_stage0_word_route
  native_stage0_representation packet_steps native_slot_check.
Import NativeStage0IR StageBank ListNotations PacketBlock.
Local Open Scope N_scope.

Module StageWordGuard.
Import StageActivation StageLink StageWord StageWordCall StageWordImage.
Local Opaque text.

Definition at_probe (j : nat) := entry + 4 + 8 * N.of_nat j.

Theorem installed :
  P.fetch text entry = Some point /\
  (forall j, (j < 4)%nat ->
    P.fetch text (at_probe j) = Some (probe j) /\
    P.fetch text (at_probe j + 4) = Some (refuse j) /\
    F.branch_pc (at_probe j + 4) (refuse j) = denied) /\
  located text denied [scrub;failure;ret].
Proof.
  split.
  - apply single. apply (present 90112 [point]). right. apply in_or_app. left. now left.
  - split.
    + intros j bound.
      assert (pieces : forall i code, In (i,code) [(90113+2*N.of_nat j,[probe j]); (90114+2*N.of_nat j,[refuse j])] ->
        located text (Call.address i) code).
      { intros i code hit. apply present. right. apply in_or_app. left. right.
        apply in_flat_map. exists j. split; [apply in_seq; lia|exact hit]. }
      split.
      * apply single. replace (at_probe j) with (Call.address (90113+2*N.of_nat j))
          by (unfold at_probe,entry,StageRelocations.entry,Call.address,F.base; lia).
        apply pieces. now left.
      * split.
        -- apply single. replace (at_probe j + 4) with (Call.address (90114+2*N.of_nat j))
             by (unfold at_probe,entry,StageRelocations.entry,Call.address,F.base; lia).
           apply pieces. right. now left.
        -- cases j; reflexivity.
    + apply (present 90122 [scrub;failure;ret]). right. apply in_or_app. right. right. now left.
Qed.

Lemma load s base limit addr j flag :
  (j < 4)%nat -> C.stack <= base -> base <= addr -> addr+4 <= limit -> limit <= C.top ->
  P.bank s 7 = C.Data base addr limit 2 ->
  let q := addr + N.of_nat j in
  let v := P.bit flag in
  P.B.last_write (P.memory s) q = Some v ->
  P.execute s (probe j) =
    Some ([P.Load q 1 0 v; P.Register 5 0 v],PacketBlock.assign s 5 (C.Scalar v)).
Proof.
  intros bound start low space ceiling cap q v found.
  assert (decode : P.execute s (probe j) =
    if (base <=? C.advance addr (N.of_nat j)) && (C.advance addr (N.of_nat j) + 1 <=? limit) &&
       (C.advance addr (N.of_nat j) mod 1 =? 0) && true && true
    then if (C.stack <=? C.advance addr (N.of_nat j)) && (C.advance addr (N.of_nat j)+1 <=? C.top)
    then P.read s 5 (C.advance addr (N.of_nat j)) 1 false else None else None).
  { cases j; match goal with |- P.execute _ ?w = ?rhs =>
      change (P.transfer s w 5 (P.bank s (F.bits w 20 5)) (P.bank s 7) = rhs);
      rewrite cap; reflexivity
    end. }
  assert (here : C.advance addr (N.of_nat j) = q)
    by (unfold C.advance,q; apply N.mod_small; unfold C.top,C.stack in ceiling; lia).
  rewrite decode,here,N.mod_1_r.
  repeat match goal with |- context [?a <=? ?b] => rewrite (proj2 (N.leb_le a b) ltac:(unfold q; lia)) end.
  change (P.read s 5 q 1 false =
    Some ([P.Load q 1 0 v; P.Register 5 0 v],PacketBlock.assign s 5 (C.Scalar v))).
  unfold P.read. change (N.to_nat 1) with 1%nat.
  cbn [P.B.little_endian]. rewrite found. unfold v. destruct flag; reflexivity.
Qed.

Lemma decide s j flag :
  (j < 4)%nat -> P.pc s = at_probe j + 4 -> P.bank s 5 = C.Scalar (P.bit flag) ->
  P.bank s 0 = C.Scalar 0 ->
  P.execute s (refuse j) = Some ([],P.jump s (if flag then denied else at_probe (Datatypes.S j))).
Proof.
  intros bound pc bits zero_reg.
  assert (decode : P.execute s (refuse j) = P.branch s (refuse j) (P.bank s 5) (P.bank s 0))
    by (cases j; reflexivity).
  rewrite decode,bits,zero_reg. unfold P.branch.
  rewrite pc. cases j; destruct flag; reflexivity.
Qed.

Definition first (busy : nat -> bool) :=
  if busy 0%nat then 0%nat else if busy 1%nat then 1%nat else
  if busy 2%nat then 2%nat else if busy 3%nat then 3%nat else 4%nat.

Theorem earliest busy :
  (first busy <= 4)%nat /\
  (forall j, (j < first busy)%nat -> busy j = false) /\
  ((first busy < 4)%nat -> busy (first busy) = true).
Proof.
  unfold first. destruct (busy 0%nat) eqn:b0; [|destruct (busy 1%nat) eqn:b1;
    [|destruct (busy 2%nat) eqn:b2; [|destruct (busy 3%nat) eqn:b3]]].
  all: split; [lia|]; split; [intros j range; cases j; assumption || lia|intro bound; assumption || lia].
Qed.

Definition status st p := fun j : nat => st_loans st (p+j)%nat.

Theorem policy origin st p x :
  origin + N.of_nat p + 4 <= 2^36 ->
  StageGuard.clean (StageGuard.byte_policy origin (fun i => i) (st_loans st)) (events p x) =
    Nat.eqb (first (status st p)) 4.
Proof.
  intro fits.
  assert (allowed : forall j, (j < 4)%nat ->
    StageGuard.permits (StageGuard.byte_policy origin (fun i => i) (st_loans st))
      (StageTrace.Write (p+j) (byte x j)) = negb (status st p j)).
  { intros j bound. change (((origin+N.of_nat (p+j)) <? 68719476736) &&
      ((byte x j <? 256) && negb (status st p j)) = negb (status st p j)).
    assert (small : byte x j < 256) by (apply N.mod_lt; discriminate).
    rewrite (proj2 (N.ltb_lt _ _) small).
    rewrite (proj2 (N.ltb_lt (origin+N.of_nat (p+j)) 68719476736) ltac:(lia)). reflexivity. }
  unfold StageGuard.clean,events. cbn [map forallb].
  rewrite !allowed by lia. unfold first.
  destruct (status st p 0%nat), (status st p 1%nat), (status st p 2%nat), (status st p 3%nat);
    reflexivity.
Qed.

Definition poll a busy j :=
  let v := P.bit (busy j) in
  [P.retired (at_probe j) (probe j) [P.Load (a + N.of_nat j) 1 0 v; P.Register 5 0 v];
   P.retired (at_probe j + 4) (refuse j) []].

Fixpoint polls a busy n :=
  match n with O => [] | Datatypes.S j => polls a busy j ++ poll a busy j end.

Lemma polls_length a busy n : length (polls a busy n) = (2*n)%nat.
Proof.
  induction n; [reflexivity|]. cbn [polls]. rewrite length_app,IHn. cbn [poll length]. lia.
Qed.

Definition attempts busy := Nat.min 4 (Datatypes.S (first busy)).

Section Check.
Context (z : job) (ok : valid z) (shadow limit : N) (busy : nat -> bool).
Definition addr := shadow + off z.
Definition cap := C.Data shadow addr limit 2.

Record table (s : P.Machine) : Prop := Table {
  base_ok : C.stack <= shadow;
  apart : limit <= lo z;
  enough : addr+4 <= limit;
  aligned : P.valid cap = true;
  bits : forall j, (j < 4)%nat ->
    P.B.last_write (P.memory s) (addr + N.of_nat j) = Some (P.bit (busy j))
}.

Definition started := P.retired entry point [P.Register 7 1 (P.packed cap)].
Definition preflight := started :: polls addr busy (attempts busy).
Definition released := Nat.eqb (first busy) 4.
Definition ready f s :=
  live z s /\ D.represented 31 (cold z) f s /\ P.bank s 7 = cap.

Lemma top s : table s -> limit <= C.top.
Proof.
  intro holds. pose proof (apart _ holds).
  destruct (region _ ok) as [[_ [_ bound]] _].
  pose proof (space _ ok). unfold address in *. pose proof (end_data _ ok). lia.
Qed.

Lemma start_check s f :
  table s -> live z s -> D.represented 31 (cold z) f s ->
  P.bank s 3 = C.Data shadow shadow limit 2 -> P.pc s = entry ->
  let u := PacketBlock.assign s 7 cap in
  P.Steps text s [started] u /\ ready f u /\ P.pc u = at_probe 0.
Proof.
  intros holds active data descriptor pc u.
  assert (pointed : P.execute s point = Some ([P.Register 7 1 (P.packed cap)],u)).
  { change (P.write s (P.pc s+4) (P.returns s) 7 (P.compute point (P.bank s 3) (P.bank s 9)) =
      Some ([P.Register 7 1 (P.packed cap)],u)).
    rewrite descriptor,(index _ _ active).
    change (P.write s (P.pc s+4) (P.returns s) 7 (C.Data shadow (C.advance shadow (off z)) limit 2) =
      Some ([P.Register 7 1 (P.packed cap)],u)).
    assert (fits : shadow + off z < 2^64).
    { pose proof (enough _ holds). pose proof (top _ holds). unfold C.top,C.stack,addr in *. lia. }
    unfold C.advance. rewrite N.mod_small by assumption. fold addr cap. unfold P.write.
    rewrite (aligned _ holds). reflexivity. }
  split.
  - unfold started. rewrite <- pc. econstructor; [exact (running _ _ active)|rewrite pc; exact (proj1 installed)|exact pointed|constructor].
  - split.
    + destruct (scratch _ _ _ _ cap active data (or_intror eq_refl)) as [live' rep].
      exact (conj live' (conj rep eq_refl)).
    + change (P.pc s + 4 = at_probe 0). now rewrite pc.
Qed.

Lemma check_byte s f j :
  table s -> ready f s -> P.pc s = at_probe j -> (j < 4)%nat ->
  exists t, P.Steps text s (poll addr busy j) t /\
    P.pc t = (if busy j then denied else at_probe (Datatypes.S j)) /\
    ready f t /\ P.memory t = P.memory s /\ P.tags t = P.tags s.
Proof.
  intros holds [active [data saved]] pc bound.
  destruct (proj1 (proj2 installed) j bound) as [fetched [jumped _]].
  pose proof (load s shadow limit addr j (busy j) bound (base_ok _ holds) ltac:(unfold addr; lia)
    (enough _ holds) (top _ holds) saved (bits _ holds j bound)) as read.
  pose (u := PacketBlock.assign s 5 (C.Scalar (P.bit (busy j)))).
  destruct (scratch z s f 5 (C.Scalar (P.bit (busy j))) active data (or_introl eq_refl)) as [live' rep].
  assert (here : P.pc u = at_probe j + 4) by (change (P.pc s + 4 = at_probe j + 4); now rewrite pc).
  pose proof (decide u j (busy j) bound here eq_refl (proj1 (cursors _ _ live'))) as step.
  pose (t := P.jump u (if busy j then denied else at_probe (Datatypes.S j))).
  exists t. split.
  - unfold poll. replace (at_probe j + 4) with (P.pc u) by assumption.
    rewrite <- pc. econstructor; [exact (running _ _ active)|rewrite pc; exact fetched|exact read|].
    econstructor; [reflexivity|rewrite here; exact jumped|exact step|constructor].
  - split; [reflexivity|]. split; [|now split].
    split; [|exact (conj rep saved)]. exact (again z u t live' (fun _ _ => eq_refl) eq_refl
      (cursors _ _ live') (link _ _ live') eq_refl).
Qed.

Lemma unchanged s t : table s -> P.memory t = P.memory s -> table t.
Proof.
  intros [a b c d e] same. constructor; try assumption. intros j range. rewrite same. now apply e.
Qed.

Lemma before_failure s f n :
  table s -> ready f s -> P.pc s = at_probe 0 -> (n <= first busy)%nat ->
  exists u, P.Steps text s (polls addr busy n) u /\ P.pc u = at_probe n /\
    ready f u /\ P.memory u = P.memory s /\ P.tags u = P.tags s.
Proof.
  intros holds state pc.
  destruct (earliest busy) as [bound [free _]].
  induction n as [|j ih]; intro range.
  - exists s. split; [constructor|]. exact (conj pc (conj state (conj eq_refl eq_refl))).
  - destruct (ih ltac:(lia)) as [u [run [at_j [active [bytes tags]]]]].
    destruct (check_byte u f j (unchanged s u holds bytes) active at_j ltac:(lia))
      as [v [step [next [resumed [mem kept]]]]].
    rewrite (free j range) in next.
    exists v. split; [eapply P.compose; eassumption|].
    rewrite mem,bytes,kept,tags. exact (conj next (conj resumed (conj eq_refl eq_refl))).
Qed.

Theorem inspect s f :
  table s -> live z s -> D.represented 31 (cold z) f s ->
  P.bank s 3 = C.Data shadow shadow limit 2 -> P.pc s = entry ->
  exists t, P.Steps text s preflight t /\
    P.pc t = (if released then approved else denied) /\
    live z t /\ D.represented 31 (cold z) f t /\ P.memory t = P.memory s /\ P.tags t = P.tags s.
Proof.
  intros holds active data ptr pc.
  destruct (start_check _ _ holds active data ptr pc) as [first_step [state start]].
  pose (u := PacketBlock.assign s 7 cap).
  destruct (before_failure u f (first busy) (unchanged s u holds eq_refl) state start (Nat.le_refl _))
    as [v [run [at_j [ready_v [bytes tags_v]]]]].
  destruct (earliest busy) as [last [_ conflict]].
  unfold preflight,attempts,released.
  destruct (Nat.eqb_spec (first busy) 4) as [end_of_list|blocked].
  - exists v. split.
    + rewrite end_of_list in run |- *. exact (P.compose _ _ _ _ _ _ first_step run).
    + split; [now rewrite at_j,end_of_list|].
      exact (conj (proj1 ready_v) (conj (proj1 (proj2 ready_v)) (conj bytes tags_v))).
  - destruct (check_byte v f (first busy) (unchanged s v holds bytes) ready_v at_j ltac:(lia))
      as [t [step [jumped [[running_t [data_t _]] [mem tags_t]]]]].
    rewrite conflict in jumped by lia.
    exists t. split.
    + rewrite Nat.min_r by lia. change (P.Steps text s ([started] ++ polls addr busy (first busy)
        ++ poll addr busy (first busy)) t).
      eapply P.compose; [exact first_step|]. eapply P.compose; eassumption.
    + split; [assumption|]. split; [assumption|]. split; [assumption|].
      rewrite mem,bytes,tags_t,tags_v. now split.
Qed.

Lemma preserved s t :
  table s -> published z s t -> table t.
Proof.
  intros [a b c d e] [_ [mem _]]. constructor; try assumption.
  intros j range. pose proof (space _ ok). pose proof (end_data _ ok). unfold address in *.
  rewrite mem by lia. now apply e.
Qed.

End Check.

Definition rejection :=
  [P.retired denied scrub [P.Register 7 0 0];
   P.retired (denied+4) failure [P.Register 30 0 1];
   P.retired (denied+8) ret []].

Definition refused z s tail :=
  back (PacketBlock.assign (PacketBlock.assign s 7 (C.Scalar 0)) 30 (C.Scalar 1)) (parent z) tail.

Theorem reject z s tail :
  live z s -> P.pc s = denied -> stack z = parent z :: tail ->
  let t := refused z s tail in
  P.Steps text s rejection t /\
  A.cursors (cold z) (pos z) t /\ P.bank t 7 = C.Scalar 0 /\ P.bank t 30 = C.Scalar 1.
Proof.
  intros active pc callers t.
  pose (u := PacketBlock.assign s 7 (C.Scalar 0)).
  pose (v := PacketBlock.assign u 30 (C.Scalar 1)).
  pose proof (proj2 (proj2 installed)) as code.
  destruct (Call.middle text denied [] scrub [failure;ret] code) as [_ [wipe _]].
  destruct (Call.middle text denied [scrub] failure [ret] code) as [_ [set _]].
  destruct (Call.middle text denied [scrub;failure] ret [] code) as [_ [exit _]].
  change (P.fetch text denied = Some scrub) in wipe.
  change (P.fetch text (denied+4) = Some failure) in set.
  change (P.fetch text (denied+4+4) = Some ret) in exit.
  rewrite <- pc in wipe,set,exit.
  assert (zero_reg := proj1 (cursors _ _ active)).
  assert (first_step : P.execute s scrub = Some ([P.Register 7 0 0],u)).
  { change (P.write s (P.pc s+4) (P.returns s) 7 (P.compute scrub (P.bank s 0) (P.bank s 0)) =
      Some ([P.Register 7 0 0],u)). now rewrite zero_reg. }
  assert (second_step : P.execute u failure = Some ([P.Register 30 0 1],v)).
  { change (P.write u (P.pc u+4) (P.returns u) 30 (P.compute failure (P.bank s 0) (P.bank u 1)) =
      Some ([P.Register 30 0 1],v)). now rewrite zero_reg. }
  split; [|exact (conj (cursors _ _ active) (conj eq_refl eq_refl))].
  unfold rejection. change (denied+8) with (denied+4+4). rewrite <- pc.
  econstructor; [exact (running _ _ active)|exact wipe|exact first_step|].
  econstructor; [reflexivity|exact set|exact second_step|].
  exact (resume text v (parent z) tail eq_refl exit (link _ _ active)
    (eq_trans (chain _ _ active) callers)).
Qed.

Definition retired busy :=
  if released busy then 414%nat else (6 + 2 * first busy)%nat.

Lemma count z shadow limit busy (more : list P.Sample) :
  length more = (if released busy then 405%nat else 3%nat) ->
  length (preflight z shadow limit busy ++ more) = retired busy.
Proof.
  intro suffix. rewrite length_app. unfold preflight. cbn [length]. rewrite polls_length,suffix.
  unfold attempts,retired,released. destruct (Nat.eqb_spec (first busy) 4) as [ok|blocked].
  - now rewrite ok.
  - pose proof (proj1 (earliest busy)). lia.
Qed.

Fixpoint probes n :=
  match n with O => [] | Datatypes.S j => probes j ++ [probe j;refuse j] end.

Definition trace k :=
  point :: (probes (Nat.min 4 (Datatypes.S k)) ++
    if Nat.eqb k 4 then route else [scrub;failure;ret]).

Lemma fetched z shadow limit busy (more : list P.Sample) :
  map P.word more = (if released busy then route else [scrub;failure;ret]) ->
  map P.word (preflight z shadow limit busy ++ more) = trace (first busy).
Proof.
  intro words.
  assert (read : forall n, map P.word (polls (addr z shadow) busy n) = probes n).
  { induction n; [reflexivity|]. cbn [polls]. now rewrite map_app,IHn. }
  rewrite map_app,words. unfold preflight. cbn [map]. now rewrite read.
Qed.

Fixpoint probe_pcs n :=
  match n with O => [] | Datatypes.S j => probe_pcs j ++ [at_probe j;at_probe j+4] end.

Definition path k :=
  entry :: (probe_pcs (Nat.min 4 (Datatypes.S k)) ++
    if Nat.eqb k 4 then StageWordRoute.body else [denied;denied+4;denied+8]).

Lemma visited z shadow limit busy (more : list P.Sample) :
  map P.location more = (if released busy then StageWordRoute.body else [denied;denied+4;denied+8]) ->
  map P.location (preflight z shadow limit busy ++ more) = path (first busy).
Proof.
  intro locations.
  assert (read : forall n, map P.location (polls (addr z shadow) busy n) = probe_pcs n).
  { induction n; [reflexivity|]. cbn [polls]. now rewrite map_app,IHn. }
  rewrite map_app,locations. unfold preflight. cbn [map]. now rewrite read.
Qed.

Theorem correspondence z shadow limit env st origin base len offset s f tail :
  valid z -> env 4%nat = ([],L.body,6%nat) ->
  lo z = origin + N.of_nat base -> hi z = origin + N.of_nat (base+len) -> off z = N.of_nat offset ->
  live z s -> D.represented 31 (cold z) f s -> P.pc s = entry -> stack z = parent z :: tail ->
  P.bank s 3 = C.Data shadow shadow limit 2 ->
  let p := (base+offset)%nat in let busy := status st p in
  let input := NativeSlots.word_entry st base len offset (x z) true true in
  let answer := StageGuard.execute origin (fun i => i) 24 env caller input in
  table z shadow limit busy s ->
  exists t more, let log := preflight z shadow limit busy ++ more in
    P.Steps text s log t /\ map P.word log = trace (first busy) /\
    map P.location log = path (first busy) /\ length log = retired busy /\
    P.pc t = parent z /\ P.returns t = tail /\ A.cursors (cold z) (pos z) t /\
    P.bank t 7 = C.Scalar 0 /\ table z shadow limit busy t /\
    if released busy then
      exists final, answer = Some (ResOk final,events p (x z)) /\
        NativeSlots.packed (st_mem final) p = x z /\
        st_slots final = st_slots st /\ st_loans final = st_loans st /\
        P.bank t 30 = H.physical (st_regs final 22%nat) /\ published z s t /\
        forall j, (j < 4)%nat ->
          P.B.last_write (P.memory t) (origin + N.of_nat (p+j)) = Some (st_mem final (p+j)%nat)
    else answer = None /\ more = rejection /\ P.bank t 30 = C.Scalar 1 /\
      P.memory t = P.memory s /\ P.tags t = P.tags s.
Proof.
  intros ok calls lo' hi' off' active data pc stack' ptr p busy input answer holds.
  assert (extent : (offset+4 <= len)%nat).
  { pose proof (space _ ok). unfold address in *. lia. }
  assert (fits : origin + N.of_nat p + 4 <= 2^36).
  { pose proof (end_data _ ok). destruct (region _ ok) as [[_ [_ bound]] _].
    unfold C.top,C.stack,p in *. lia. }
  pose proof (policy origin st p (x z) fits) as test. fold busy in test. fold (released busy) in test.
  destruct (inspect z ok shadow limit busy s f holds active data ptr pc)
    as [u [prefix [at_u [ready' [values [bytes tags']]]]]].
  destruct (released busy) eqn:free.
  - destruct (StageWordImage.correspondence z ok env _ st origin base len offset u f tail calls lo' hi' off' test
      ready' values at_u stack') as [final [t [more [run [packed [slots [loans [path
        [words [cost [back [popped [cursors' [wiped [result [writes agree]]]]]]]]]]]]]]]].
    assert (changed : published z s t) by (unfold published in *; now rewrite bytes,tags' in writes).
    exists t,more. cbn zeta. split; [eapply P.compose; eassumption|]. split.
    + apply fetched. now rewrite free.
    + split; [apply visited; rewrite free; exact (StageWordRoute.complete _ _ _ path words at_u)|].
      split; [apply count; now rewrite free|].
      split; [exact back|]. split; [exact popped|]. split; [exact cursors'|]. split; [exact wiped|].
      split; [exact (preserved _ ok _ _ _ _ _ holds changed)|].
      exists final. exact (conj run (conj packed (conj slots (conj loans (conj result (conj changed agree)))))).
  - destruct (guarded env st base len offset (x z) (StageGuard.byte_policy origin (fun i => i) (st_loans st))
      calls extent) as [final [_ [_ [_ [_ run]]]]].
    unfold p in test. rewrite test in run.
    destruct (reject z u tail ready' at_u stack') as [path [cursors' [wiped result]]].
    exists (refused z u tail),rejection. cbn zeta. split; [eapply P.compose; eassumption|]. split.
    + apply fetched. now rewrite free.
    + split; [apply visited; now rewrite free|].
      split; [apply count; now rewrite free|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact cursors'|]. split; [exact wiped|].
      split; [exact (unchanged _ _ _ _ _ (refused z u tail) holds bytes)|].
      exact (conj run (conj eq_refl (conj result (conj bytes tags')))).
Qed.

(* All four calls complete or none begins. The selected body can pay the
   transfer allowance exactly because each LowByte call returns normally. *)
Theorem cost env busy :
  StageWordRoute.charged env ->
  N.of_nat (retired busy) =
    (if released busy then StageEnvelope.price false 256 env 31 caller + 46
     else 2 * N.of_nat (attempts busy) + 4).
Proof.
  intros [price _]. rewrite price.
  unfold retired,attempts,released.
  destruct (Nat.eqb_spec (first busy) 4); [reflexivity|].
  pose proof (proj1 (earliest busy)). lia.
Qed.

Theorem disclosure a b left right :
  map P.location left = path (first a) -> map P.word left = trace (first a) -> length left = retired a ->
  map P.location right = path (first b) -> map P.word right = trace (first b) -> length right = retired b ->
  (length left = length right <-> first a = first b) /\
  (map P.location left = map P.location right <-> first a = first b) /\
  (map P.word left = map P.word right <-> first a = first b).
Proof.
  intros pcs_a words_a n pcs_b words_b m.
  assert (timing : length left = length right <-> first a = first b).
  { rewrite n,m. unfold retired,released. pose proof (proj1 (earliest a)). pose proof (proj1 (earliest b)).
    destruct (Nat.eqb_spec (first a) 4), (Nat.eqb_spec (first b) 4); lia. }
  split; [exact timing|]. split; split.
  - intro same. apply timing. now rewrite <- (length_map P.location left),<- (length_map P.location right),same.
  - intro same. now rewrite pcs_a,pcs_b,same.
  - intro same. apply timing. now rewrite <- (length_map P.word left),<- (length_map P.word right),same.
  - intro same. now rewrite words_a,words_b,same.
Qed.

Definition counts := map (fun k => length (path k)) (List.seq 0 5).

Example count_controls :
  counts = [6;8;10;12;414]%nat /\
  map (fun k => length (trace k)) (List.seq 0 5) = counts /\
  length (flat_map snd parts) = 405%nat.
Proof. vm_compute. repeat split. Qed.

Module Rep := StageRepresentation.

(* The installed byte arena and its shadow share indices. A shadow entry
   stores only the loan bit at that position, independently of the payload. *)
Definition shadow_history start a :=
  Rep.snapshot start 0 (map (fun x => (P.bit (snd x),false)) (Rep.contents a)).

Theorem shadow_byte start a i :
  (i < length (Rep.contents a))%nat ->
  P.B.last_write (shadow_history start a) (start + N.of_nat i) =
    Some (P.bit (StageEntry.held (Rep.loans_of a) i)).
Proof.
  intro range. unfold shadow_history, Rep.loans_of.
  pose proof (proj1 (Rep.lookup start (map (fun x => (P.bit (snd x),false)) (Rep.contents a)) 0 i)) as mem.
  pose proof (proj2 (Rep.lookup start (Rep.contents a) 0 i)) as loans.
  cbn [Nat.add] in mem,loans. unfold StageAuthority.address in mem.
  rewrite mem,nth_error_map,loans.
  apply nth_error_Some in range.
  destruct (nth_error (Rep.contents a) i) as [[v b]|]; [reflexivity|contradiction].
Qed.

Theorem projection z st a start base len offset s :
  valid z -> lo z = Rep.origin a + N.of_nat base -> hi z = Rep.origin a + N.of_nat (base+len) ->
  off z = N.of_nat offset -> (base+len <= length (Rep.contents a))%nat ->
  st_loans st = StageEntry.held (Rep.loans_of a) ->
  C.stack <= start -> start + N.of_nat (length (Rep.contents a)) <= Rep.origin a ->
  (forall i, (i < length (Rep.contents a))%nat ->
    P.B.last_write (P.memory s) (start + N.of_nat i) =
      P.B.last_write (shadow_history start a) (start + N.of_nat i)) ->
  let shadow := start + N.of_nat base in let limit := start + N.of_nat (base+len) in
  P.valid (C.Data shadow shadow limit 2) = true ->
  table z shadow limit (status st (base+offset)) s.
Proof.
  intros ok low high index extent map_ok left apart' loaded shadow limit valid_cap.
  pose proof (space _ ok). unfold address in *. unfold shadow,limit in *.
  constructor; [lia|lia|unfold addr; lia| |].
  - unfold cap. cbn [P.valid] in valid_cap |- *. rewrite !andb_true_iff in valid_cap |- *.
    rewrite !N.leb_le,!N.ltb_lt in valid_cap |- *. unfold addr. intuition lia.
  - intros j range. unfold addr,status.
    replace (start + N.of_nat base + off z + N.of_nat j)
      with (start + N.of_nat (base+offset+j)) by lia.
    now rewrite loaded,shadow_byte,map_ok by lia.
Qed.

Theorem conflicts st a bytes slots p :
  Rep.contents a = Rep.mark bytes slots -> st_loans st = StageEntry.held (Rep.loans_of a) ->
  (p+4 <= length bytes)%nat ->
  let busy := status st p in
  (forall j, (j < first busy)%nat -> ~ Rep.suspended slots (p+j)) /\
  (released busy = false -> Rep.suspended slots (p+first busy)).
Proof.
  intros image loans extent busy.
  destruct (earliest busy) as [bound [free conflict]].
  assert (hit : forall j, (j < 4)%nat -> (busy j = true <-> Rep.suspended slots (p+j))).
  { intros j inside. unfold busy,status. rewrite loans.
    rewrite (proj2 (Rep.loan_table a bytes slots image (p+j))). intuition lia. }
  split.
  - intros j range covered. apply (proj2 (hit j ltac:(lia))) in covered.
    now rewrite (free _ range) in covered.
  - unfold released. rewrite Nat.eqb_neq. intros. apply hit; [lia|]. apply conflict. lia.
Qed.

Example controls :
  let p := C.stack in
  let s hi perm mem := P.machine entry (fun i => if i =? 7 then C.Data p p hi perm else C.Scalar 0)
    mem (fun _ => C.Unknown) [] false in
  let test hi mem := option_map fst (P.execute (s hi 2 mem) (probe 3)) in
  let loans := [Some (1,2);None;Some (2,2)]%nat in
  let a := Rep.arena (p+16) (Rep.mark [11;22;33;44] loans) [] in
  let flags := StageEntry.held (Rep.loans_of a) in
  let last := [(p+3,Some 1)] in
  first flags = 1%nat /\ retired flags = 8%nat /\
  retired (fun _ => false) = 414%nat /\ retired (fun j => Nat.eqb j 3) = 12%nat /\
  P.B.last_write (shadow_history p a) (p+2) = Some 1 /\
  test (p+4) last = Some [P.Load (p+3) 1 0 1; P.Register 5 0 1] /\
  test (p+3) last = None /\ test (p+4) [] = None /\ test (p+4) [(p+3,Some 256)] = None /\
  P.execute (s (p+4) 2 last) (sb 3) = None /\
  F.branch_pc (at_probe 3+4) (refuse 3+512) <> denied.
Proof. vm_compute. repeat split. discriminate. Qed.

End StageWordGuard.
