(* SPDX-License-Identifier: Apache-2.0 *)

(* Interpret the [checked proof fragment](../rocq/minicic_core.v) in the
   [map support](MapKernel.v). The five dual replay inputs remain unchanged. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
Require Import MapKernel Provider Roster MapReference MapClaims minicic_core MapCertificates.
Import ListNotations MiniCore.

Module MapBridge.

Fixpoint code (x : mnat) : nat :=
  match x with mz => 0 | ms y => S (code y) end.

Lemma reflect_same : forall x y, code x = code y -> same mnat x y.
Proof.
  assert (inj : forall x y, code x = code y -> x = y).
  { induction x; destruct y; cbn; intro H; try discriminate; [reflexivity |].
    f_equal. now apply IHx, Nat.succ_inj. }
  intros x y H. rewrite (inj x y H). apply same_refl.
Qed.

(* The two applications of the public frame law supply different proofs.
   Their endpoints must meet at the read from the intermediate map. *)
Definition first_edge := Equal (Name 0) (Name 1).
Definition second_edge := Equal (Name 1) (Name 2).
Definition join_goal := Arrow first_edge (Arrow second_edge (Equal (Name 0) (Name 2))).

Theorem checked_join : forall x y z, same mnat x y -> same mnat y z -> same mnat x z.
Proof.
  intros x y z u v.
  assert (H : replay_bytes join_goal join_evidence = true) by reflexivity.
  pose proof (replay_bytes_valid _ _ H
    (fun n => match n with 0 => code x | 1 => code y | _ => code z end)
    (fun _ => False)) as K.
  apply reflect_same. apply K.
  - exact (u (fun w => code x = code w) eq_refl).
  - exact (v (fun w => code y = code w) eq_refl).
Qed.

Theorem frame : forall (m : Provider_Map mnat) s a b h,
  same mbool (off_shift m s h) yes ->
  same mnat (Provider_Read mnat (Roster_AssignDay m s a b) h) (Provider_Read mnat m h).
Proof.
  intros m s a b h p.
  pose proof (holdfast_and_left (holdfast_and (valid m h) (am s h)) (pm s h) p) as both.
  pose proof (holdfast_and_left (valid m h) (am s h) both) as bound.
  apply (checked_join _ (Provider_Read mnat (early m s a) h)).
  - exact (Provider_ReadOutside mnat (early m s a) (madd s five) (madd s nine) b h
      bound (holdfast_and_right (holdfast_and (valid m h) (am s h)) (pm s h) p)).
  - exact (Provider_ReadOutside mnat m s (madd s four) a h
      bound (holdfast_and_right (valid m h) (am s h) both)).
Qed.

(* A free index names the requested hour. Discharge its premise with the
   actual read, retaining the hour in the statement even when values agree. *)
Definition observation (hour : nat) (x : nat) := Equal (Name hour) (Lit x).
Definition claim (m : Provider_Map mnat) (hour expected : mnat) :=
  Arrow (observation (code hour) (code (Provider_Read mnat m hour)))
        (observation (code hour) (code expected)).

Theorem read_correct : forall m h y w, replay_bytes (claim m h y) w = true ->
  same mnat (Provider_Read mnat m h) y.
Proof.
  intros m h y w H. apply reflect_same.
  exact (replay_bytes_valid _ _ H (fun _ => code (Provider_Read mnat m h)) (fun _ => False) eq_refl).
Qed.

Theorem at_eight : same mnat (Provider_Read mnat (Roster_Tuesday mt) eight) one.
Proof. apply (read_correct _ _ _ first_evidence). reflexivity. Qed.

Theorem at_twelve : same mnat (Provider_Read mnat (Roster_Tuesday mt) twelve) mz.
Proof. apply (read_correct _ _ _ gap_evidence). reflexivity. Qed.

Theorem at_thirteen : same mnat (Provider_Read mnat (Roster_Tuesday mt) thirteen) two.
Proof. apply (read_correct _ _ _ second_evidence). reflexivity. Qed.

Theorem at_seventeen : same mnat (Provider_Read mnat (Roster_Tuesday mt) seventeen) mz.
Proof. apply (read_correct _ _ _ end_evidence). reflexivity. Qed.

Definition other := Roster_AssignDay (Provider_Repeat mnat day five) two one four.

Theorem at_six : same mnat (Provider_Read mnat other (ms five)) five.
Proof. apply (read_correct _ _ _ before_evidence). reflexivity. Qed.

Theorem at_seven : same mnat (Provider_Read mnat other (ms (ms five))) four.
Proof. apply (read_correct _ _ _ start_evidence). reflexivity. Qed.

Theorem changed_hour_refused :
  replay_bytes (claim (Roster_Tuesday mt) seventeen mz) changed_hour = false.
Proof. reflexivity. Qed.

Theorem changed_result_refused :
  replay_bytes (claim (Roster_Tuesday mt) twelve one) changed_result = false.
Proof. reflexivity. Qed.

End MapBridge.
