(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith Sorting.Permutation.
Require Import packet_steps packet_execution packet_startup packet_roundtrip packet_handoff
  packet_owner packet_session packet_dispatch packet_readers packet_caller.
Import ListNotations.

(* After [the last close](packet_handoff.v#release), execute one caller
   write and restart a second development image with the resulting bytes
   and tags. The trusted caller supplies fresh legal registers. *)
Module PacketRestart.
Import PacketSteps PacketExecution.
Module J := PacketRoundtrip.
Module U := PacketStartup.
Module K := PacketHandoff.
Module O := PacketOwner.
Module T := PacketDispatch.
Module S := PacketSession.
Local Open Scope N_scope.

Definition writes code p a d state sig i v grant after :=
  let addr := O.G.address a d i in
  let octet := N.of_nat v in
  O.grant (O.lock :: code) p a d i grant /\
  O.restore p (N.of_nat i) (bank state 15) = O.restore p (N.of_nat i) (C.Scalar 0) /\
  memory grant = memory state /\ tags grant = tags state /\
  Steps [O.store] (O.writer grant octet) [retired F.base O.store [Store addr 1 0 octet]] after /\
  O.source_write a d (memory state) sig PacketCaller.restored i v = Some (memory after) /\
  memory after = (addr,Some octet) :: memory state /\
  tags after = replace (tags state) (addr / 8) C.Unknown.

Definition restarts reader code execute image log a m es after :=
  exists p dst pkt,
    agrees image true log a m es p /\ U.crossed image a true p /\
    O.G.prepare a m = Some (dst,pkt) /\
    forall prior, (forall r, 2 <= r <= 30 -> valid (prior r) = true) ->
      let initial := J.D.previous prior (memory after) (tags after) in
      let rows := prefix p ++ checks p in
      exists t, Steps (F.linked image) initial rows t /\
        forall n, J.T.resumed n (F.linked image) initial rows t
          (fun u => J.I.aligned t u /\ U.metadata image a m dst pkt u /\ J.held p u /\
            J.finishes execute image a m dst pkt p u (K.applied reader code a m p dst pkt)).

Theorem reuse reader code p a d state execute image log args m es :
  O.available (O.lock :: code) p a d state ->
  K.complete reader code execute image log args m es ->
  forall sig i v, (i < O.G.count d)%nat -> (v < 256)%nat ->
    exists grant after, writes code p a d state sig i v grant after /\
      restarts reader code execute image log args m es after.
Proof.
  intros available [q [dst [pkt [agree [crossed [prepared enter]]]]]] sig i v inside byte.
  destruct (available i inside) as [s [authorized [flag [bytes [saved commit]]]]].
  destruct (commit sig v byte) as [source [after [ran [stored cleared]]]].
  exists s,after. split.
  - split; [exact authorized|]. split; [exact flag|]. split; [exact bytes|]. split; [exact saved|].
    split; [exact ran|]. split; [now rewrite stored|]. now rewrite stored, cleared, bytes, saved.
  - exists q,dst,pkt. split; [exact agree|]. split; [exact crossed|]. split; [exact prepared|].
    intro prior. exact (enter prior (memory after) (tags after)).
Qed.

Theorem after_drain reader code p a d cfg n b execute image log args m es :
  K.drainage reader code p a d cfg n b ->
  K.complete reader code execute image log args m es ->
  forall order, Permutation order (PacketReaders.keys (T.active b)) ->
    exists final,
      S.run_session reader cfg (S.state n (Some b))
        (map (fun k => S.Ask (T.handle n k) T.Close) order) =
        (map (fun _ => Some (S.Answer T.Closed)) order,S.state n (Some final)) /\
      T.delta final = PacketCaller.restored /\ K.retired reader cfg n final /\
      forall sig i v, (i < O.G.count d)%nat -> (v < 256)%nat ->
        exists grant after, writes code p a d (T.latch final) sig i v grant after /\
          restarts reader code execute image log args m es after.
Proof.
  intros drain next order perm.
  destruct (drain _ perm) as [final [done [restored [available stale]]]].
  exists final. split; [exact done|]. split; [exact restored|]. split; [exact stale|].
  exact (reuse _ _ _ _ _ _ _ _ _ _ _ _ available next).
Qed.

End PacketRestart.
