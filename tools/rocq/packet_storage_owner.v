(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat Lia.
Require Import packet_steps packet_execution packet_storage_reader packet_roundtrip packet_handoff
  packet_startup packet_history_claim packet_residue.
Import ListNotations.

(* The owner and reader use separate routines. Save the incoming arena and
   destination words, but reload the cursor and length from the returned
   memory. Even an empty success denies recovery until the wipe completes. *)
Module PacketStorageOwner.
Import PacketSteps PacketExecution PacketStorageReader.
Local Open Scope N_scope.

Definition restore raw latch index :=
  install (fun r => match r with
    | 0 => Some (false,0) | 9 => Some (false,index)
    | 10 | 12 => S.registers raw r | 15 => S.registers latch r | _ => None end) latch.

Definition writer ptr v :=
  install (fun r => match r with
    | 0 => Some (false,0) | 9 => Some (false,v) | 14 => S.registers ptr r | _ => None end) ptr.

Lemma restored p raw reply latch i b :
  PacketRoundtrip.held p (S.expand raw) -> preserved reply latch ->
  S.registers latch 15 = Some (false,if b : bool then 1 else 0) -> i < 2^64 ->
  S.Represents (restore raw latch i)
    (O.restore (PacketHandoff.resume p (S.expand reply)) i (C.Scalar (if b then 1 else 0))).
Proof.
  intros held [mem marks] flag small. constructor; try reflexivity; try assumption.
  - intro r. cbn [S.expand restore install S.registers bank O.restore entry PacketHandoff.resume].
    repeat match goal with |- context [match ?n with _ => _ end] =>
      destruct n; try reflexivity; try solve [apply held; lia |apply scalar; exact small|
        rewrite flag; destruct b; reflexivity]
    end.
  - intro g. cbn [tags S.expand restore O.restore install S.marks S.bytes PacketHandoff.resume returned].
    now rewrite mem, marks.
Qed.

Lemma selected ptr s v : S.Represents ptr s -> v < 256 ->
  S.Represents (writer ptr v) (O.writer s v).
Proof.
  intros [addr regs mem caps ret done] small. constructor; try reflexivity; try assumption.
  intro r. cbn [S.expand writer install S.registers bank O.writer].
  repeat match goal with |- context [match ?n with _ => _ end] =>
    destruct n; try reflexivity; try solve [exact (regs 14)|apply scalar; lia]
  end.
Qed.

Definition write ptr q v :=
  exists after,
    K.segment [O.store] (writer ptr v) [retired F.base O.store [Store q 1 0 v]] after /\
    S.bytes after = (q,Some v) :: S.bytes ptr /\
    forall g, S.marks after g = if g =? q/8 then false else S.marks ptr g.

Theorem commit ptr s q v :
  S.Represents ptr s -> v < 256 -> O.commit s q v -> write ptr q v.
Proof.
  intros rep small (t & steps & bytes & tags).
  destruct (K.lift _ _ _ _ _ (selected _ _ _ rep small) steps) as [after [ran same]].
  exists after. split; [exact ran|]. split.
  - now rewrite (S.at_memory _ _ same), bytes, (S.at_memory _ _ rep).
  - intro g. rewrite (proj2 (K.contents _ _ _ _ ran)). reflexivity.
Qed.

Definition blocked code raw latch :=
  forall index, index < 2^64 ->
    exists ptr, K.segment (O.lock :: code) (restore raw latch index) [retired F.base O.lock []] ptr /\
      S.address ptr = F.base + F.extent (O.lock :: code) /\ S.registers ptr 14 = None /\
      forall v, v < 256 -> S.step (writer ptr v) O.store = None.

Theorem deny code p raw reply latch :
  length code = 5%nat ->
  PacketRoundtrip.held p (S.expand raw) -> preserved reply latch ->
  S.registers latch 15 = Some (false,1) -> blocked code raw latch.
Proof.
  intros size held mem flag i bound.
  pose proof (restored _ _ _ _ _ true held mem flag bound) as rep.
  destruct (O.deny _ (PacketHandoff.resume p (S.expand reply)) i size)
    as (s & path & finish & empty & _ & _ & refusal).
  destruct (K.lift _ _ _ _ _ rep path) as [ptr [ran same]].
  exists ptr. split; [exact ran|]. split; [now rewrite (S.at_pc _ _ same)|].
  split; [rewrite (proj1 (K.contents _ _ _ _ ran)); reflexivity|].
  intros v small. pose proof (R.instruction _ _ O.store (selected _ _ _ same small)) as result.
  rewrite refusal in result. now destruct (S.step _ _) as [[es t]|].
Qed.

Definition available code raw latch a d :=
  forall i, (i < O.G.count d)%nat ->
    exists rows ptr, K.segment (O.lock :: code) (restore raw latch (N.of_nat i)) rows ptr /\
      preserved latch ptr /\
      let q := O.G.address a d i in
      let base := O.R.start (O.G.origin a) d in
      S.registers ptr 14 = Some (true,packed (C.Data base q (base + B.L.length d) 6)) /\
      forall sig v, (v < 256)%nat ->
        O.source_write a d (S.bytes latch) sig O.R.Caller.restored i v =
          Some ((q,Some (N.of_nat v)) :: S.bytes ptr) /\
        write ptr q (N.of_nat v).

Theorem release code p raw reply latch a d pkt m :
  PacketRoundtrip.held p (S.expand raw) -> preserved reply latch ->
  S.registers latch 15 = Some (false,0) ->
  O.ready (O.lock :: code) (PacketHandoff.resume p (S.expand reply)) a d = true ->
  O.source_law a d (S.bytes reply) (O.G.snapshot a m d pkt) ->
  available code raw latch a d.
Proof.
  intros held mem flag ready [_ [_ reuse]] i within.
  assert (bound : N.of_nat i < 2^64).
  { unfold O.ready in ready. rewrite !andb_true_iff, !N.leb_le in ready.
    destruct ready as [[_ high] _]. unfold O.G.count in within.
    assert (C.top < 2^64) by reflexivity. lia. }
  pose proof (restored _ _ _ _ _ false held mem flag bound) as rep.
  destruct (O.select_byte _ _ _ _ _ ready within)
    as (s & (rows & path & end_pc & quiet) & grant & bytes & _ & stores).
  destruct (K.lift _ _ _ _ _ rep path) as [ptr [ran same]].
  exists rows,ptr. split; [exact ran|].
  assert (data : S.bytes ptr = S.bytes reply) by exact (eq_trans (S.at_memory _ _ same) bytes).
  split; [split; [now rewrite data, (proj1 mem)|exact (K.marks _ _ _ _ ran quiet)]|].
  split.
  - exact (K.exact_word _ _ _ (eq_trans (S.at_register _ _ same 14) grant) ltac:(discriminate)).
  - intros sig v small. split.
    + rewrite data, (proj1 mem). exact (O.exact_write _ _ _ _ _ reuse sig i v within small).
    + apply (commit _ _ _ _ same); [lia|apply stores; lia].
Qed.

Lemma chain x y z : preserved x y -> preserved y z -> preserved x z.
Proof. intros [b g] [b' g']. split; [congruence|intro k; now rewrite g', g]. Qed.

Definition lifecycle code raw out a d inp :=
  if O.live inp then
    blocked code raw out /\
    forall text fuel index, index < 2^64 ->
      let last := snd (R.replay text fuel (isolate out index)) in
      exists rows idle, K.segment W.wipe (gate last) rows idle /\
        (forall r, r < 32 -> S.registers idle r = Some (false,0)) /\
        preserved out idle /\ available code raw idle a d
  else available code raw out a d.

Theorem ownership code p raw reply out a d pkt m :
  length code = 5%nat -> PacketRoundtrip.held p (S.expand raw) -> preserved reply out ->
  O.ready (O.lock :: code) (PacketHandoff.resume p (S.expand reply)) a d = true ->
  let inp := O.G.snapshot a m d pkt in
  O.source_law a d (S.bytes reply) inp ->
  S.registers out 15 = Some (false,if O.live inp then 1 else 0) ->
  (let '(lo,hi) := L.extent a d inp in safe lo hi out) ->
  lifecycle code raw out a d inp.
Proof.
  intros size held mem ready inp law flag safe_read. unfold lifecycle.
  destruct (O.live inp) eqn:live.
  - split; [exact (deny _ _ _ _ _ size held mem flag)|].
    intros text fuel index bound.
    destruct (L.extent _ _ _) as [lo hi]. specialize (safe_read text fuel index bound).
    destruct (R.replay _ _ _) as [[seen reason] last]. cbn [snd].
    destruct safe_read as (untouched & _ & _ & rows & idle & ran & _ & cleared & same).
    pose proof (chain _ _ _ untouched same) as stable.
    exists rows,idle. split; [exact ran|]. split; [exact cleared|]. split; [exact stable|].
    exact (release _ _ _ _ _ _ _ _ _ held (chain _ _ _ mem stable) (cleared 15 eq_refl) ready law).
  - exact (release _ _ _ _ _ _ _ _ _ held mem flag ready law).
Qed.

(* Both trusted readers operate on the same returned memory. Neither
   routine needs a grant or any scratch bytes from a reference execution. *)
Definition use reader code raw reply a d inp :=
  exists log out, K.segment reader (caller raw reply) log out /\ preserved reply out /\
    S.registers out 14 = grant a d inp /\
    S.registers out 15 = Some (false, if O.live inp then 1 else 0) /\
    reads out inp /\
    (let '(lo,hi) := L.extent a d inp in safe lo hi out) /\
    lifecycle code raw out a d inp /\
    (exists s, S.Represents out s /\ V.reads s a d inp) /\
    (forall idle, preserved out idle -> S.registers idle 15 = Some (false,0) ->
      available code raw idle a d).

Local Opaque run execute R.replay.

Lemma handoff reader code p a m d pkt raw reply i f :
  O.check reader code i a m = true -> PacketHandoff.check reader code i a m = true ->
  evaluate i true = Some p -> O.G.prepare a m = Some (d,pkt) ->
  PacketRoundtrip.held p (S.expand raw) ->
  PacketHistoryClaim.postcondition f a m d pkt (memory (returned p)) ->
  PacketStartup.includes a (memory (returned p)) (S.bytes reply) ->
  PacketHistoryClaim.postcondition f a m d pkt (S.bytes reply) ->
  use reader code raw reply a d (O.G.snapshot a m d pkt).
Proof.
  intros gate footprint evaluated prep held post more actual.
  pose proof (PacketHandoff.returned_view _ _ _ _ _ _ _ _ _ (S.expand reply)
    gate footprint evaluated prep post more actual) as read.
  unfold PacketHandoff.check in footprint. unfold O.check in gate.
  rewrite evaluated, prep in gate, footprint.
  destruct (issue _ _ _ _ _ _ _ _ _ held footprint read)
    as (rows & out & ran & kept & view & flag & loads & decoded & limited).
  exists rows,out. split; [exact ran|]. split; [exact kept|]. split; [exact view|].
  split; [exact flag|]. split; [exact loads|]. split; [exact limited|].
  destruct (V.inspect reader p) as [[log s]|]; [|discriminate].
  rewrite !andb_true_iff, Nat.eqb_eq in gate. destruct gate as [[[[[size _] _] _] _] ready].
  pose proof (PacketHandoff.owner _ _ _ (S.expand reply) _ _ more footprint ready) as resume.
  pose proof (O.source _ _ _ _ _ _ actual) as source.
  split; [exact (ownership _ _ _ _ _ _ _ _ _ size held kept resume source flag limited)|].
  split; [exact decoded|]. intros idle stable cleared.
  exact (release _ _ _ _ _ _ _ _ _ held (chain _ _ _ kept stable) cleared resume source).
Qed.

Definition complete reader code f i log a m es :=
  exists p d pkt, agrees i true log a m es p /\ O.G.prepare a m = Some (d,pkt) /\
    forall prior old flags, exists raw reply,
      K.admitted i a m d pkt p (R.reset prior old flags) raw /\
      K.segment (F.linked i) raw (body p) reply /\ S.address reply = F.resume i /\
      PacketHistoryClaim.postcondition f a m d pkt (S.bytes reply) /\
      use reader code raw reply a d (O.G.snapshot a m d pkt).

Theorem through reader code model f i log a m es census :
  PacketStartup.S.check i = true -> PacketStartup.witness i = Some a ->
  PacketStartup.W.policy i a m census -> delivered model f i log a m es ->
  O.check reader code i a m = true -> PacketHandoff.check reader code i a m = true ->
  complete reader code f i log a m es.
Proof.
  intros sentry startup policy (_ & p & d & pkt & evaluated & matching & prep & post) gate footprint.
  exists p,d,pkt. split; [exact matching|]. split; [exact prep|].
  destruct matching as [(_ & _ & _ & _ & body_steps & resume & _) (_ & _ & _ & stores & _)].
  assert (decision : PacketStartup.decision a true).
  { unfold O.G.prepare, O.G.describe in prep. unfold PacketStartup.decision.
    destruct (C.E.run_entry_guard a); [reflexivity|discriminate]. }
  pose proof (PacketStartup.opened _ _ _ evaluated) as opening.
  pose proof (PacketStartup.cross _ _ _ _ sentry startup decision opening) as crossed.
  intros prior old flags.
  destruct (K.enter _ _ _ _ _ _ _ opening stores crossed policy prep prior old flags)
    as (raw & entry & same).
  destruct (PacketResidue.replay _ _ _ _ _ body_steps _ same) as [t [path extension]].
  assert (initial : S.Represents raw (S.expand raw)) by (constructor; reflexivity).
  destruct (K.lift _ _ _ _ _ initial path) as [reply [ran final]].
  exists raw,reply. split; [exact entry|]. split; [exact ran|].
  split; [now rewrite (S.at_pc _ _ final), (PacketResidue.at_pc _ _ _ extension)|].
  assert (more : PacketStartup.includes a (memory (returned p)) (S.bytes reply)).
  { intros q v _ defined. rewrite (S.at_memory _ _ final), (PacketResidue.bytes _ _ _ extension).
    now apply PacketResidue.byte. }
  pose proof (PacketRoundtrip.extend _ _ _ _ _ _ _ more post) as result.
  split; [exact result|]. destruct entry as (_ & _ & _ & held).
  exact (handoff _ _ _ _ _ _ _ _ _ _ _ gate footprint evaluated prep held post more result).
Qed.

End PacketStorageOwner.
