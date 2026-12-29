(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat Lia.
Require Import packet_steps packet_execution packet_authored_core packet_history_claim.
Import ListNotations PacketAuthoredCore.

(* A separate caller of the scalar ABI. It retains only the original arena
   and result capabilities for the [reader](../toolchain/packet_execution.py#reader).
   Only c14 is handed to the consumer. It starts empty. *)
Module PacketView.
Import PacketSteps PacketExecution.
Local Open Scope N_scope.

Definition caller p :=
  machine F.base (fun r => match r with
    | 0 => C.Scalar 0 | 10 | 11 => bank (entry p) r | _ => C.Unknown end)
    (memory (returned p)) (tags (returned p)) [] false.

Definition inspect code p := run code (F.base + F.extent code) 32 (caller p).

(* The isolated consumer gets the view and an unsigned index. Its words are
   cincoffset c8,c14,x9 and lbu x7,0(c8). A one-past cursor is legal, but
   an access there must still fail. *)
Definition probe s i :=
  machine F.base
    (fun r => if r =? 14 then bank s 14 else if r =? 9 then C.Scalar i else C.Unknown)
    (memory s) (tags s) [] false.

Definition lookup s i :=
  match run [0x2297045b; 0x44383] (F.base + 8) 2 (probe s i) with
  | Some (_, t) => match bank t 7 with C.Scalar v => Some v | _ => None end
  | None => None end.

Definition read_only lo hi :=
  forall pos s w rd source,
    F.bits w 0 7 = 0x23 ->
    transfer s w rd source (C.Data lo pos hi 2) = None.

Theorem no_store lo hi : read_only lo hi.
Proof.
  intros pos s w rd v op. unfold transfer. rewrite op.
  cbn [N.eqb N.testbit]. now rewrite andb_false_r.
Qed.

Definition payload a d := H.H.origin a + Layout.cursor d + 4.
Definition bound s lo hi :=
  match bank s 14 with
  | C.Data base pos limit rights =>
      (base =? lo) && (pos =? lo) && (limit =? hi) && (rights =? 2)
  | _ => false end.

Definition absent s :=
  match bank s 14 with C.Unknown => true | _ => false end.

Definition checked s a d inp :=
  match classifier_exit inp with
  | ExitAccepted (S k) =>
      let lo := payload a d in
      let n := S k in
      bound s lo (lo + N.of_nat n) &&
      (match lookup s (N.of_nat n) with None => true | _ => false end) &&
      forallb (fun i => match lookup s (N.of_nat i) with
        | Some v => v =? N.of_nat (packet_byte inp (4+i))
        | None => false end) (seq 0 n)
  | _ => absent s
  end.

Definition reads s a d inp :=
  match classifier_exit inp with
  | ExitAccepted (S k) =>
      let lo := payload a d in
      let n := S k in
      bank s 14 = C.Data lo lo (lo + N.of_nat n) 2 /\
      read_only lo (lo + N.of_nat n) /\
      lookup s (N.of_nat n) = None /\
      forall i, (i < n)%nat ->
        lookup s (N.of_nat i) = Some (N.of_nat (packet_byte inp (4+i)))
  | _ => bank s 14 = C.Unknown
  end.

Lemma grants s a d inp : checked s a d inp = true -> reads s a d inp.
Proof.
  unfold checked, reads. destruct (classifier_exit inp) as [| | | |[|k]];
    try (unfold absent; destruct (bank s 14); [reflexivity|..]; discriminate).
  cbv zeta. rewrite !andb_true_iff. intros [[narrow past] all].
  split.
  - unfold bound in narrow. destruct (bank s 14); try discriminate.
    rewrite !andb_true_iff, !N.eqb_eq in narrow. destruct narrow as [[[-> ->] ->] ->]. reflexivity.
  - split; [apply no_store |]. split.
    + destruct (lookup _ _) eqn:result; [discriminate|reflexivity].
    + intros i within. apply forallb_forall with (x := i) in all; [|apply in_seq; lia].
      destruct (lookup s (N.of_nat i)) eqn:result; [|discriminate]. now apply N.eqb_eq in all; subst.
Qed.

Definition accepted code i a m :=
  match evaluate i true, H.H.prepare a m with
  | Some p, Some (d, pkt) =>
     match inspect code p with
     | Some (rows, s) =>
        forallb (fun e => match e with H.Read _ _ => true | _ => false end)
          (transfers rows) &&
        checked s a d (H.H.snapshot a m d pkt)
     | None => false end
  | _, _ => false
  end.

Definition consumer code execute i log a m es :=
  exists p d pkt rows s,
    agrees i true log a m es p /\
    H.H.prepare a m = Some (d, pkt) /\
    PacketHistoryClaim.postcondition execute a m d pkt (memory (returned p)) /\
    Steps code (caller p) rows s /\
    Forall (fun e => match e with H.Read _ _ => True | _ => False end) (transfers rows) /\
    reads s a d (H.H.snapshot a m d pkt).

Theorem consume code model execute i log a m es :
  delivered model execute i log a m es ->
  accepted code i a m = true -> consumer code execute i log a m es.
Proof.
  intros [_ [p [d [pkt [ev [matching [prep post]]]]]]].
  unfold accepted. rewrite ev, prep.
  unfold inspect. destruct (run _ _ _ _) as [[rows s]|] eqn:run_reader; [|discriminate].
  rewrite andb_true_iff. intros [quiet view].
  exists p, d, pkt, rows, s. split; [exact matching|]. split; [exact prep|]. split; [exact post|].
  split; [exact (proj1 (sound _ _ _ _ _ _ run_reader)) |]. split; [|now apply grants].
  rewrite Forall_forall. intros e member. apply forallb_forall with (x := e) in quiet; [|exact member].
  destruct e; [exact I |discriminate].
Qed.
End PacketView.
