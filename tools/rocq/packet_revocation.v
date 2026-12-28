(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_steps packet_execution packet_consumer packet_privacy.
Import ListNotations.

Module PacketRevocation.
Import PacketSteps.
Module U := PacketConsumer.
Local Open Scope N_scope.

(* The trusted return gate selects this text and a fresh continuation.
   It supplies architectural x0. The other 31 registers are arbitrary.
   Each instruction is addi rd,x0,0. The isolated client has no writable
   storage in which to hide an additional copy. *)
Definition wipe := map (fun r => 0x13 + 128 * N.of_nat r) (seq 1 31).

Definition gate t :=
  machine F.base (replace (bank t) 0 (C.Scalar 0)) (memory t) (tags t) [] false.

Definition clear code t := run code (F.base + F.extent code) 31 (gate t).

Definition zero s := forallb (fun r =>
  match bank s (N.of_nat r) with C.Scalar 0 => true | _ => false end) (seq 0 32).

Lemma registers s : zero s = true -> forall r, r < 32 -> bank s r = C.Scalar 0.
Proof.
  unfold zero. rewrite forallb_forall. intros clean r in_bank.
  specialize (clean (N.to_nat r) (proj2 (in_seq 32 0 (N.to_nat r)) ltac:(lia))).
  rewrite N2Nat.id in clean. destruct (bank s r) as [|[|n]| | | |]; first [discriminate|reflexivity].
Qed.

Definition checked code t :=
  match clear code t with
  | Some (rows,s) =>
      length rows = 31%nat /\ zero s = true /\ memory s = memory t /\
      tags s = tags t /\ returns s = [] /\ PacketExecution.transfers rows = []
  | None => False
  end.

Lemma erased t : checked wipe t.
Proof. vm_compute. repeat split. Qed.

(* Only the architectural register file can be passed to a new invocation. *)
Definition resume s :=
  machine F.base (fun r => if r <? 32 then bank s r else C.Unknown)
    (memory s) (tags s) [] false.

Definition revoked t s :=
  (forall r, r < 32 -> bank s r = C.Scalar 0) /\
  memory s = memory t /\ tags s = tags t /\ returns s = [] /\
  PacketPrivacy.private_run 0 0 (resume s) /\
  forall text rows u, Steps text (resume s) rows u ->
    memory u = memory t /\ tags u = tags t /\ PacketExecution.transfers rows = [].

Lemma quiet log :
  Forall (fun row => Forall (U.visible 0 0) (effects row)) log ->
  PacketExecution.transfers log = [].
Proof.
  unfold PacketExecution.transfers. induction 1 as [|row rest visible _ ih]; [reflexivity|].
  cbn [flat_map]. rewrite ih, app_nil_r. induction visible as [|e tail ok _ more]; [reflexivity|].
  destruct e; cbn [U.visible] in ok; first [exact more |contradiction|lia].
Qed.

Lemma verify code t : checked code t ->
  exists log s, clear code t = Some (log,s) /\ Steps code (gate t) log s /\ pc s = F.base + F.extent code /\
    length log = 31%nat /\ PacketExecution.transfers log = [] /\ revoked t s.
Proof.
  unfold checked. destruct (clear code t) as [[log s]|] eqn:run_clear; [|contradiction].
  intros [size [empty [mem [saved [links silent]]]]].
  unfold clear in run_clear. destruct (sound _ _ _ _ _ _ run_clear) as [path finish].
  exists log, s. split; [reflexivity|]. split; [exact path|]. split; [exact finish|]. split; [exact size|].
  split; [exact silent|]. unfold revoked. split; [now apply registers|].
  split; [exact mem|]. split; [exact saved|]. split; [exact links|].
  assert (safe : U.confined 0 0 (resume s)).
  { intro r. cbn [bank resume]. destruct (N.ltb_spec0 r 32) as [inside|]; [|exact I].
    rewrite (registers s empty _ inside). exact I. }
  split; [now apply PacketPrivacy.indistinguishable|].
  intros text rows u trace.
  destruct (U.confinement _ _ _ _ _ _ trace safe) as [_ [same [tags_same accesses]]].
  split; [now rewrite same|]. split; [now rewrite tags_same|]. now apply quiet.
Qed.

Theorem revoke t :
  exists log s, Steps wipe (gate t) log s /\ pc s = F.base + 124 /\
    length log = 31%nat /\ PacketExecution.transfers log = [] /\ revoked t s.
Proof.
  destruct (verify _ _ (erased t)) as [log [s [_ result]]].
  exists log, s. exact result.
Qed.

Lemma clear_result code t log u :
  checked code t -> clear code t = Some (log,u) ->
  Steps code (gate t) log u /\ revoked t u.
Proof.
  intros checks done. destruct (verify _ _ checks) as [rows [s [run [trace [_ [_ [_ result]]]]]]].
  rewrite done in run. injection run as -> ->. now split.
Qed.

Definition terminal s :=
  forall text index log t, Steps text (U.isolated s index) log t ->
    memory t = memory s /\ tags t = tags s /\
    (forall w r v base, F.bits w 0 7 = 0x23 -> transfer t w r v (bank t base) = None) /\
    exists closing u, Steps wipe (gate t) closing u /\ revoked t u.

Lemma cannot_store lo hi t :
  U.confined lo hi t ->
  forall w r v base, F.bits w 0 7 = 0x23 -> transfer t w r v (bank t base) = None.
Proof.
  intros safe w r v base opcode. specialize (safe base).
  destruct (bank t base) as [| |l pos h perm| | |]; try reflexivity.
  destruct safe as [_ [_ [_ [->| ->]]]]; unfold transfer; rewrite opcode;
    cbn [N.eqb N.testbit]; now rewrite andb_false_r.
Qed.

Theorem terminate lo hi s :
  (forall index, U.confined lo hi (U.isolated s index)) -> terminal s.
Proof.
  intros start_safe text index log t path.
  destruct (U.confinement _ _ _ _ _ _ path (start_safe index)) as [safe [mem [saved _]]].
  split; [exact mem|]. split; [exact saved|]. split; [exact (cannot_store _ _ _ safe)|].
  destruct (revoke t) as [closing [u [wipe_steps [_ [_ [_ result]]]]]].
  now exists closing, u.
Qed.
End PacketRevocation.
