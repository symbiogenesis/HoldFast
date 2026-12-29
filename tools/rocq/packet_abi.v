(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat Lia.
Require Import packet_steps packet_execution packet_scratch packet_privacy packet_startup.
Import ListNotations.

(* The caller may retain writable grants when reading the result and
   restoring the owner. Check the actual accesses of those routines.
   Unlike [untrusted consumers](packet_privacy.v#replay), they can read
   descriptors outside the returned view. They need no incoming tags. *)
Module PacketABI.
Import PacketSteps PacketExecution.
Module U := PacketStartup.
Module S := PacketScratch.
Module P := PacketPrivacy.
Local Open Scope N_scope.

Definition allowed a e :=
  match e with
  | Load q width t _ =>
      (t =? 0) && forallb (fun j => A.private a (q + N.of_nat j)) (seq 0 (N.to_nat width))
  | Store _ _ _ _ => false
  | _ => true
  end.

Definition checks a rows := forallb (fun row => forallb (allowed a) (effects row)) rows.

Lemma readonly a es : forallb (allowed a) es = true -> forallb S.nonwriting es = true.
Proof.
  rewrite !forallb_forall. intros all e member. specialize (all e member).
  destruct e; auto.
Qed.

Lemma within a q width :
  forallb (fun j => A.private a (q + N.of_nat j)) (seq 0 width) = true ->
  forall x, q <= x < q + N.of_nat width -> A.private a x = true.
Proof.
  rewrite forallb_forall. intros all x bound.
  specialize (all (N.to_nat (x-q)) (proj2 (in_seq width 0 (N.to_nat (x-q))) ltac:(lia))).
  now replace (q + N.of_nat (N.to_nat (x-q))) with x in all by lia.
Qed.

Section Install.
Context (a : C.E.EntryArgs) (s : Machine) (m : B.Stores) (saved : N -> C.Value).
Context (more : U.includes a (memory s) m).

Definition follows (x y : Result) :=
  forall changes t, x = Some (changes,t) -> forallb (allowed a) changes = true ->
    y = Some (changes,P.install m saved t).

Lemma refused y : follows None y.
Proof. intros es t. discriminate. Qed.

Lemma transported x y : y = P.transport m saved x -> follows x y.
Proof. intros -> es t ->. reflexivity. Qed.

Lemma scalar rd q width tagged :
  follows (read s rd q width tagged) (read (P.install m saved s) rd q width tagged).
Proof.
  unfold read. cbn [P.install memory].
  destruct (B.little_endian (memory s) q (N.to_nat width)) as [bits|] eqn:loaded_bits;
    [|apply refused].
  destruct tagged.
  - destruct (_ && _) eqn:ok; [|apply refused].
    apply andb_true_iff in ok as [cap _]. apply N.eqb_eq in cap.
    unfold loaded. destruct (write s _ _ _ _) as [[changes u]|]; [|apply refused].
    intros es t eq. injection eq as <- <-. cbn [forallb allowed]. rewrite cap. discriminate.
  - unfold loaded. cbn [P.install pc returns].
    destruct (write s _ _ _ _) as [[changes u]|] eqn:step; [|apply refused].
    intros es t eq. injection eq as <- <-. cbn [forallb allowed].
    rewrite andb_true_iff. intros [bound _].
    rewrite (U.scalar _ _ _ _ _ _ more (within _ _ _ bound) loaded_bits), P.written, step.
    reflexivity.
Qed.

Lemma store q width tag value t y :
  follows (Some ([Store q width tag value], t)) y.
Proof. intros es u eq. injection eq as <- _. discriminate. Qed.

Lemma access w rd src base :
  follows (transfer s w rd src base) (transfer (P.install m saved s) w rd src base).
Proof.
  unfold transfer. destruct base; try apply refused.
  cbv zeta. destruct (_ && _); [|apply refused].
  destruct (F.bits w 0 7 =? 0x23).
  - destruct (_ && _); [apply store|apply refused].
  - destruct (_ && _); [apply scalar|apply refused].
Qed.

Theorem instruction w :
  follows (execute s w) (execute (P.install m saved s) w).
Proof.
  unfold execute. cbv zeta. cbn [P.install pc bank returns].
  destruct (existsb _ _); [apply access|]. apply transported.
  destruct (F.bits w 0 7 =? 0x63); [apply P.branch_equal|].
  destruct (F.bits w 0 7 =? 0x6f).
  - destruct (F.bits w 7 5 =? 1); [apply P.written|].
    destruct (F.bits w 7 5 =? 0); reflexivity.
  - destruct (w =? 0x700e7).
    + destruct (bank s _); first [reflexivity |apply P.written].
    + destruct (w =? 0x8067).
      * destruct (bank s _); try reflexivity. destruct (returns s); [reflexivity|].
        destruct (_ =? _); reflexivity.
      * destruct (F.bits w 0 7 =? 0x37); [apply P.written|].
        destruct (F.bits w 0 7 =? 0x17); [apply P.written|].
        destruct (w =? 0x03c4805b); [|apply P.written].
        destruct (bank s _); try reflexivity. destruct (_ =? _); reflexivity.
Qed.
End Install.

(* Replay exactly the same instruction and effect list on another
   memory. Defined private bytes must agree. Padding, other memory,
   and even tags on the objects may differ. *)
Theorem replay a text stop fuel s rows t m saved :
  run text stop fuel s = Some (rows,t) -> checks a rows = true ->
  U.includes a (memory s) m ->
  run text stop fuel (P.install m saved s) = Some (rows,P.install m saved t).
Proof.
  revert s rows t. induction fuel as [|n ih]; intros s rows t;
    cbn [run P.install stopped pc]; destruct (N.eqb _ stop);
    try (injection 1 as <- <-; reflexivity); try discriminate.
  destruct (stopped s); [discriminate|].
  destruct (fetch text (pc s)) as [w|]; [|discriminate].
  destruct (execute s w) as [[changes u]|] eqn:step; [|discriminate].
  destruct (run text stop n u) as [[tail v]|] eqn:rest; [|discriminate].
  injection 1 as <- <-. cbn [checks forallb effects]. rewrite andb_true_iff.
  intros [ok quiet] more.
  pose proof (proj1 (proj2 (S.instruction _ _ _ _ step) (readonly _ _ ok))) as unchanged.
  rewrite (instruction _ _ _ saved more w _ _ step ok),
          (ih _ _ _ rest quiet ltac:(now rewrite unchanged)). reflexivity.
Qed.

End PacketABI.
