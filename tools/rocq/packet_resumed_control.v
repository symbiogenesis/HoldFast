(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import packet_steps packet_execution packet_residue packet_control
  packet_registers packet_interruption packet_schedule packet_callback_privacy.
Import ListNotations.

(* Carry the [projected frame bound](packet_control.v#protection) through
   interruption at any linked instruction boundary up to return. A visit
   can end immediately after resumption or after more linked steps. *)
Module PacketResumedControl.
Import PacketSteps PacketExecution.
Module D := PacketResidue.
Module I := PacketInterruption.
Module V := PacketRegisters.
Module K := PacketControl.
Module S := PacketSchedule.
Local Open Scope N_scope.

Definition protected p := prefix p ++ checks p ++ body p.

Definition local e := (C.stack + 256 <=? A.address e) && (A.address e <? C.top).

Definition check i entered :=
  match evaluate i entered with
  | Some p => forallb local (transfers (protected p))
  | None => false
  end.

Theorem recover i s rows t plan linked log v :
  V.legal s -> Steps (F.linked i) s rows t -> Forall I.local_access (transfers rows) ->
  (length linked <= length rows)%nat ->
  S.visit (F.linked i) plan s linked log v ->
  linked = firstn (length linked) rows /\
  exists u, Steps (F.linked i) s linked u /\ pc v = pc u /\ returns v = returns u.
Proof.
  intros legal ran safe count path.
  destruct (I.split_execution _ _ _ _ ran _ _ (eq_sym (firstn_skipn (length linked) rows)))
    as [u [first rest]].
  assert (ok : Forall I.local_access (transfers (firstn (length linked) rows))).
  { unfold transfers in *. rewrite <- (firstn_skipn (length linked) rows), flat_map_app, Forall_app in safe.
    exact (proj1 safe). }
  assert (external : PacketCallbackPrivacy.external s s) by (intros; now split).
  destruct (S.recover _ plan _ _ _ _ linked log v legal first ok external
    ltac:(now rewrite length_firstn, Nat.min_l) path) as [same [matched _]].
  split; [exact same|]. exists u. split; [now rewrite same|].
  exact (conj (I.position _ _ matched) (I.shadow _ _ matched)).
Qed.

Definition confined args i regions bound entered :=
  exists p, evaluate i entered = Some p /\
    forall prior old saved, (forall r, 2 <= r <= 30 -> valid (prior r) = true) ->
      forall plan linked log v, (length linked <= length (protected p))%nat ->
        S.visit (F.linked i) plan (D.previous prior old saved) linked log v ->
        linked = firstn (length linked) (protected p) /\
        K.protection args i regions bound v.

Theorem carry args i regions bound entered :
  K.confined args i regions bound -> check i entered = true ->
  confined args i regions bound entered.
Proof.
  intros control. unfold check. destruct (evaluate i entered) as [p|] eqn:run; [|discriminate].
  intro ok. exists p. split; [exact run|].
  intros prior old saved valid_regs plan linked log v count visit.
  destruct (evaluated _ _ _ run) as [setup [_ [guard [_ [core _]]]]].
  pose proof (compose _ _ _ _ _ _ setup (compose _ _ _ _ _ _ guard core)) as path.
  destruct (D.replay _ _ _ _ _ path _ (D.starting prior old saved)) as [t [steps _]].
  assert (safe : Forall I.local_access (transfers (protected p))).
  { rewrite forallb_forall in ok. apply Forall_forall. intros e member.
    specialize (ok e member). unfold local in ok. now rewrite andb_true_iff, N.leb_le, N.ltb_lt in ok. }
  destruct (recover _ _ _ _ _ _ _ _ (V.init _ _ _ valid_regs) steps safe count visit)
    as [same [u [actual [pos shadow]]]].
  split; [exact same|]. unfold K.protection. rewrite pos, shadow. exact (control _ _ _ _ _ actual).
Qed.

End PacketResumedControl.
