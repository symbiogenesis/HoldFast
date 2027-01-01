(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_steps packet_execution packet_storage packet_storage_replay packet_storage_call
  packet_authored_core packet_roundtrip packet_view packet_consumer packet_revocation packet_owner
  packet_handoff packet_scratch.
Import ListNotations PacketAuthoredCore.

Module PacketStorageReader.
Import PacketSteps PacketExecution.
Module S := PacketStorage.
Module R := PacketStorageReplay.
Module K := PacketStorageCall.
Module V := PacketView.
Module L := PacketConsumer.
Module W := PacketRevocation.
Module O := PacketOwner.
Local Open Scope N_scope.

Lemma scalar x : x < 2^64 -> S.operand (Some (false,x)) = C.Scalar x.
Proof.
  intro bound. exact (S.decodes (C.Scalar x) (proj2 (N.ltb_lt _ _) bound)).
Qed.

(* Even an execution ending at a refused instruction or missing word
   determines its exact successful prefix and the surviving bank. *)
Theorem prefix text fuel p rows reason q :
  R.replay text fuel p = (rows,reason,q) ->
  K.segment text p rows q /\
  forall s, S.Represents p s ->
    exists t, Steps text s rows t /\ S.Represents q t.
Proof.
  unfold R.replay, K.segment. revert p rows reason q.
  induction fuel as [|n ih]; intros p rows reason q; cbn [R.run];
    destruct (S.halted p) eqn:done;
    try (injection 1 as <- <- <-; split;
      [unfold R.replay; cbn [length R.run]; now rewrite done|intros s rep; exists s; split; [constructor|exact rep]]).
  destruct (fetch text (S.address p)) as [w|] eqn:fetched.
  - destruct (S.step p w) as [[es next]|] eqn:one.
    + destruct (R.run _ _ _ _ _ next) as [[rest why] last] eqn:later.
      injection 1 as <- <- <-. destruct (ih _ _ _ _ later) as [short path].
      split.
      * unfold R.replay in short |- *. cbn [length R.run]. now rewrite done, fetched, one, short.
      * intros s rep. pose proof (R.instruction _ _ w rep) as runs. rewrite one in runs.
        destruct (execute s w) as [[changes t]|] eqn:ran; [|contradiction].
        destruct runs as [<- same]. destruct (path _ same) as [u [trace final]].
        exists u. split; [|exact final]. rewrite (S.at_pc _ _ rep) in fetched |- *.
        rewrite (S.at_halt _ _ rep) in done. econstructor; eauto.
    + injection 1 as <- <- <-. split.
      * unfold R.replay. cbn [length R.run]. now rewrite done.
      * intros s rep. exists s. split; [constructor|exact rep].
  - injection 1 as <- <- <-. split.
    + unfold R.replay. cbn [length R.run]. now rewrite done.
    + intros s rep. exists s. split; [constructor|exact rep].
Qed.

Definition install (regs : N -> S.Word) p :=
  S.state F.base regs (S.bytes p) (S.marks p) [] false.

Definition isolate p index :=
  install (fun r => if r =? 14 then S.registers p 14 else if r =? 9 then Some (false,index)
                    else if r =? 0 then Some (false,0) else None) p.

Lemma isolated p s index : S.Represents p s -> index < 2^64 ->
  S.Represents (isolate p index) (L.isolated s index).
Proof.
  intros [addr regs mem caps ret done] bounded. constructor; try reflexivity; try assumption.
  intro r. cbn [S.expand isolate install bank S.registers L.isolated].
  destruct (r =? 14); [exact (regs 14)|].
  destruct (r =? 9); [exact (scalar _ bounded)|]. now destruct (r =? 0).
Qed.

Definition gate p := install (fun r => if r =? 0 then Some (false,0) else S.registers p r) p.

Lemma closing p s : S.Represents p s -> S.Represents (gate p) (W.gate s).
Proof.
  intros [addr regs mem caps ret done]. constructor; try reflexivity; try assumption.
  intro r. cbn [S.expand gate install bank S.registers W.gate]. unfold replace.
  destruct (r =? 0); [reflexivity|exact (regs r)].
Qed.

Definition preserved p q := S.bytes q = S.bytes p /\ forall g, S.marks q g = S.marks p g.

Definition wiped p :=
  exists log q, K.segment W.wipe (gate p) log q /\ length log = 31%nat /\
    (forall r, r < 32 -> S.registers q r = Some (false,0)) /\ preserved p q.

Lemma wipe_readonly s :
  match W.clear W.wipe s with
  | Some (log,_) => PacketScratch.read_only log = true
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem wipe p : wiped p.
Proof.
  set (s := S.expand p).
  destruct (W.verify _ _ (W.erased s)) as (log & t & clear & steps & _ & count & _ & zero & mem & _).
  pose proof (wipe_readonly s) as clean. rewrite clear in clean.
  assert (rep : S.Represents p s) by (constructor; reflexivity).
  destruct (K.lift _ _ _ _ _ (closing _ _ rep) steps) as [q [trace same]].
  exists log,q. split; [exact trace|]. split; [exact count|]. split.
  - intros r bound. apply R.raw_scalar.
    exact (eq_trans (S.at_register _ _ same r) (zero r bound)).
  - split; [exact (eq_trans (S.at_memory _ _ same) mem)|].
    exact (K.marks _ _ _ _ trace clean).
Qed.

Definition safe lo hi p :=
  forall text fuel index, index < 2^64 ->
    let '(rows,_,last) := R.replay text fuel (isolate p index) in
    preserved p last /\
    Forall (fun row => Forall (L.visible lo hi) (effects row)) rows /\
    (forall w r v base, F.bits w 0 7 = 0x23 ->
      transfer (S.expand last) w r v (S.operand (S.registers last base)) = None) /\
    wiped last.

Theorem confinement p s a d inp :
  S.Represents p s -> V.reads s a d inp ->
  let '(lo,hi) := L.extent a d inp in safe lo hi p.
Proof.
  intros rep reads. pose proof (L.starts _ _ _ _ reads) as start.
  destruct (L.extent _ _ _) as [lo hi].
  intros text fuel index bound. destruct (R.replay _ _ _) as [[rows why] last] eqn:run.
  destruct (prefix _ _ _ _ _ _ run) as [ran path].
  destruct (path _ (isolated _ _ _ rep bound)) as [t [steps same]].
  destruct (L.confinement _ _ _ _ _ _ steps (start index)) as (limited & mem & _ & quiet).
  split.
  - split; [rewrite (S.at_memory _ _ same), mem; exact (eq_sym (S.at_memory _ _ rep))|].
    apply (K.marks _ _ _ _ ran).
    unfold PacketScratch.read_only. rewrite forallb_forall.
    intros row member. apply Forall_forall with (x:=row) in quiet; [|assumption].
    rewrite forallb_forall. intros e seen. apply Forall_forall with (x:=e) in quiet; [|assumption].
    destruct e; try reflexivity; contradiction.
  - split; [exact quiet|]. split; [|apply wipe].
    apply (W.cannot_store lo hi). intro r. now rewrite (S.at_register _ _ same).
Qed.

(* The reader begins with the arena and result words retained at raw
   entry and a fresh empty grant slot. Its only memory is the actual
   returned byte history and the associated marks. *)
Definition caller raw reply :=
  install (fun r => match r with
    | 0 => Some (false,0) | 10 | 11 => S.registers raw r | _ => None end) reply.

Lemma start_reader p raw reply :
  PacketRoundtrip.held p (S.expand raw) ->
  S.Represents (caller raw reply) (V.caller (PacketHandoff.resume p (S.expand reply))).
Proof.
  intro held. constructor; try reflexivity.
  intro r. cbn [S.expand caller install S.registers bank V.caller entry PacketHandoff.resume].
  repeat match goal with |- context [match ?n with _ => _ end] =>
    destruct n; try reflexivity; try solve [apply held; lia]
  end.
Qed.

Definition grant a d inp : S.Word :=
  match classifier_exit inp with
  | ExitAccepted (S k) =>
      let lo := V.payload a d in Some (true,packed (C.Data lo lo (lo + N.of_nat (S k)) 2))
  | _ => None
  end.

Lemma grant_word s a d inp : V.reads s a d inp ->
  K.slot (K.V.register (bank s 14)) = grant a d inp.
Proof.
  unfold grant, V.reads. destruct (classifier_exit inp) as [| | | |[|k]];
    try (intros ->; reflexivity). intros [-> _]. reflexivity.
Qed.

(* Like the [source of the probe](packet_view.v#lookup), stop at its
   continuation rather than consuming any words beyond it. *)
Fixpoint seek text stop fuel p : option S.State :=
  if S.address p =? stop then Some p else
  match fuel with
  | O => None
  | S n =>
    if S.halted p then None else
    match fetch text (S.address p) with
    | Some w =>
      match S.step p w with
      | Some (_,next) => seek text stop n next
      | None => None
      end
    | None => None
    end
  end.

Theorem seeking text stop fuel p s :
  S.Represents p s ->
  match seek text stop fuel p, run text stop fuel s with
  | Some q, Some (_,t) => S.Represents q t
  | None, None => True
  | _, _ => False
  end.
Proof.
  revert p s. induction fuel as [|n ih]; intros p s rep; cbn [seek run];
    rewrite (S.at_pc _ _ rep); destruct (pc s =? stop); try exact rep; try exact I.
  rewrite (S.at_halt _ _ rep). destruct (stopped s); [exact I|].
  destruct (fetch text (pc s)) as [w|]; [|exact I].
  pose proof (R.instruction _ _ w rep) as both.
  destruct (S.step p w) as [[es next]|], (execute s w) as [[changes t]|]; try contradiction; try exact I.
  specialize (ih _ _ (proj2 both)).
  destruct (seek text stop n next), (run text stop n t) as [[rows last]|]; exact ih.
Qed.

Definition probe p i :=
  install (fun r => if r =? 14 then S.registers p 14 else if r =? 9 then Some (false,i) else None) p.

Definition lookup p i :=
  match seek [0x2297045b; 0x44383] (F.base + 8) 2 (probe p i) with
  | Some q => match S.operand (S.registers q 7) with C.Scalar v => Some v | _ => None end
  | None => None end.

Lemma agreement p s i : S.Represents p s -> i < 2^64 -> lookup p i = V.lookup s i.
Proof.
  intros rep bound. assert (start : S.Represents (probe p i) (V.probe s i)).
  { destruct rep as [addr regs mem caps ret done]. constructor; try reflexivity; try assumption.
    intro r. cbn [S.expand probe install S.registers bank V.probe].
    destruct (r =? 14); [exact (regs 14)|]. destruct (r =? 9); [exact (scalar _ bound)|reflexivity]. }
  unfold lookup, V.lookup.
  pose proof (seeking [0x2297045b; 0x44383] (F.base+8) 2 _ _ start) as result.
  destruct (seek _ _ _ _) as [q|], (run _ _ _ _) as [[rows t]|]; try contradiction; try reflexivity.
  now rewrite <- (S.at_register _ _ result 7).
Qed.

Definition reads p inp :=
  match classifier_exit inp with
  | ExitAccepted (S k) =>
    lookup p (N.of_nat (S k)) = None /\
    forall i, (i < S k)%nat ->
      lookup p (N.of_nat i) = Some (N.of_nat (packet_byte inp (4+i)))
  | _ => True
  end.

Theorem payload p s a d inp : S.Represents p s -> V.reads s a d inp -> reads p inp.
Proof.
  intros rep. unfold reads, V.reads.
  destruct (classifier_exit inp) as [| | | |[|k]]; try (intros; exact I).
  intros [cap [_ [past within]]].
  assert (small : N.of_nat (S k) < 2^64).
  { rewrite <- (S.at_register _ _ rep) in cap. cbn [S.expand bank] in cap.
    destruct (S.registers p 14) as [[flag word]|]; [|discriminate].
    cbn [S.operand] in cap. unfold S.value in cap.
    destruct (S.Bits.checked _ _) as [v|] eqn:decoded; [|discriminate].
    subst v. apply S.Bits.exact_encoding in decoded as [ok _].
    cbn [valid] in ok. rewrite !andb_true_iff, !N.leb_le in ok. lia. }
  split; [now rewrite (agreement _ _ _ rep small)|].
  intros i index. rewrite (agreement _ _ (N.of_nat i) rep ltac:(lia)). now apply within.
Qed.

Definition issued reader raw reply a d inp :=
  exists log out, K.segment reader (caller raw reply) log out /\ preserved reply out /\
    S.registers out 14 = grant a d inp /\
    S.registers out 15 = Some (false, if O.live inp then 1 else 0) /\
    reads out inp /\ (exists s, S.Represents out s /\ V.reads s a d inp) /\
    let '(lo,hi) := L.extent a d inp in safe lo hi out.

Local Opaque run execute R.replay classifier_exit.

Lemma readback reader p a d inp raw reply rows s :
  PacketRoundtrip.held p (S.expand raw) ->
  Steps reader (V.caller (PacketHandoff.resume p (S.expand reply))) rows s ->
  PacketScratch.read_only rows = true ->
  O.status s = Some (O.live inp) -> V.reads s a d inp -> issued reader raw reply a d inp.
Proof.
  intros held path clean bit view.
  pose proof (start_reader _ _ reply held) as initial.
  destruct (K.lift _ _ _ _ _ initial path) as [out [ran same]].
  exists rows,out. split; [exact ran|].
  split.
  - split; [|exact (K.marks _ _ _ _ ran clean)].
    rewrite (S.at_memory _ _ same). exact (proj1 (PacketScratch.unchanged _ _ _ _ path clean)).
  - split.
    + rewrite (K.register _ _ _ _ _ _ 14 path ran eq_refl).
      exact (grant_word _ _ _ _ view).
    + split.
      * apply R.raw_scalar. exact (eq_trans (S.at_register _ _ same 15) (O.flag_correct _ _ bit)).
      * split; [exact (payload _ _ _ _ _ same view)|]. split; [now exists s|].
        exact (confinement _ _ _ _ _ same view).
Qed.

Theorem issue reader code p a m d pkt raw reply :
  PacketRoundtrip.held p (S.expand raw) -> PacketHandoff.footprint reader (O.lock :: code) p a d = true ->
  PacketHandoff.applied reader code a m p d pkt (S.expand reply) ->
  issued reader raw reply a d (PacketHandoff.M.snapshot a m d pkt).
Proof.
  intros held footprint (rows & s & original & _ & path & bit & view & _).
  refine (readback _ _ _ _ _ _ _ _ _ held path _ bit view).
  unfold PacketHandoff.footprint, PacketHandoff.examined in footprint. unfold V.inspect in original.
  rewrite original, andb_true_iff in footprint.
  unfold PacketScratch.read_only. rewrite forallb_forall. intros row member.
  apply (PacketHandoff.ABI.readonly a). destruct footprint as [checked _].
  exact (proj1 (forallb_forall _ _) checked row member).
Qed.

End PacketStorageReader.
