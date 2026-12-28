(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
Require Import packet_steps packet_execution packet_scratch packet_authored_core
  packet_history_review packet_context_roots packet_context packet_reentry packet_caller_switch.
Import ListNotations PacketAuthoredCore.

Module PacketInterruption.
Import PacketSteps PacketExecution.
Module S := PacketCallerSwitch.
Module R := PacketContextRoots.

(* Byte contents outside the argument objects are arbitrary. In particular
   the context can read initialized data of its own before it writes. *)
Lemma preserved m initial es :
  (forall q v, B.last_write m q = Some v -> B.last_write initial q = Some v) ->
  A.consistent m es -> A.consistent initial es.
Proof.
  revert m initial. induction es as [|[q v|q v] es ih]; intros m initial includes; [auto| |].
  - intros [read later]. split; [now apply includes |exact (ih m initial includes later)].
  - apply ih. intros a b. cbn [B.last_write]. destruct (q =? a)%N; [auto |apply includes].
Qed.

Lemma selected a m q v :
  B.last_write (objects a m) q = Some v -> A.private a q = true.
Proof.
  unfold objects. induction m as [|[at_byte value] rest ih]; [discriminate|].
  cbn [filter fst]. destruct (A.private a at_byte) eqn:here; [|exact ih].
  cbn [B.last_write]. destruct (N.eqb_spec at_byte q); [now subst|exact ih].
Qed.

(* At every byte cut the switcher's modeled saves remain available. The
   validator stream includes every load and store of every executed helper,
   including all capability spills. Context observations here are bytes. *)
Definition joined execute i log a m es :=
  exists p registers,
    agrees i true log a m es p /\
    C.evaluate i = Some ((a, m), registers) /\
    forall initial s ctx w mixed,
      (forall q, A.private a q = true -> B.last_write initial q = B.last_write m q) ->
      R.permit S.stack s = true ->
      PacketContext.Path (R.expose (S.switched registers s)) ctx w ->
      A.Shuffle (transfers (body p)) ctx mixed ->
      (A.consistent initial mixed <-> A.consistent initial ctx) /\
      (forall pre post, mixed = pre ++ post ->
         S.recover (S.remaining registers pre) = map Some registers) /\
      PacketReentry.returns execute a m (H.effects initial mixed).

Theorem interrupt model execute i log a m es words :
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  P.ready i a m ->
  PacketHistoryReview.conclusion model execute a m es ->
  S.policy i a m words ->
  PacketScratch.covers i log a m es ->
  joined execute i log a m es.
Proof.
  intros canonical ready result policy [p [matching [shuffle [memory_ok [scratch above]]]]].
  pose proof (proj1 (proj2 ready)) as computed. unfold C.run in computed.
  destruct (C.evaluate i) as [[[actual stores] registers]|] eqn:entry_state; [|discriminate].
  injection computed as -> ->.
  exists p, registers. split; [exact matching|]. split; [exact entry_state|].
  intros initial s ctx w mixed same permitted path weave.
  pose proof (S.resume_external _ _ _ _ _ _ _ _ _ canonical ready result policy entry_state same) as switched.
  apply (switched s _ _ _ _ mixed permitted path scratch above shuffle); [|exact weave].
  apply (preserved m); [|exact memory_ok]. intros q v defined.
  destruct matching as [_ [_ [_ [_ [objects_only _]]]]]. rewrite <- objects_only in defined.
  rewrite same by (eapply selected; exact defined). now rewrite <- objects_only.
Qed.
End PacketInterruption.
