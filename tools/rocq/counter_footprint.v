(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import mutation_cell_laws counter_word counter_history.
Import ListNotations.

(* Physical byte intervals after translation. Each grant gives the entire
   reach of one peer. Only the counter protocol can use a shared word.
   [Concurrent protocols](../../docs/extensions/interior-mutability.md#concurrent-protocols-and-the-actual-memory-model) *)
Module CounterFootprint.
Import MutationCellLaws CounterWord CounterHistory.
Local Open Scope N_scope.

Inductive Kind := Cpu | Device | Atomic (id generation : nat).
Record Grant := grant { kind : Kind; lo : N; hi : N }.
Record Layout := layout {
  count : Access;
  private : Access;
  peers : list Grant
}.

Definition apart p q x y := (q <=? x) || (y <=? p).

Lemma apart_iff p q x y : apart p q x y = true <-> q <= x \/ y <= p.
Proof. unfold apart. now rewrite orb_true_iff, !N.leb_le. Qed.

Definition address l := cursor (private l).

Definition compatible l cc g :=
  let c := cursor (count l) in
  let p := address l in
  (lo g <? hi g) && (hi g <=? limit (count l)) &&
  apart (lo g) (hi g) p (p + 64) &&
  match kind g with
  | Cpu | Device => apart (lo g) (hi g) c (c + 8)
  | Atomic id generation =>
      Nat.eqb id (cc_id cc) && Nat.eqb generation (cc_gen cc) &&
      (lo g =? c) && (hi g =? c + 8)
  end.

Definition check l cc :=
  let d := count l in
  let r := private l in
  let p := address l in
  authorized d && tagged r && unsealed r && can_load r && can_store r && normal_ram r &&
  (base r <=? p) && (p + 64 <=? top r) && (top r <=? limit r) &&
  (limit d =? limit r) && (limit d <=? 2^64) && (p mod 8 =? 0) &&
  apart p (p + 64) (cursor d) (cursor d + 8) &&
  forallb (compatible l cc) (peers l).

Theorem regions l cc : check l cc = true ->
  authorized (count l) = true /\
  tagged (private l) = true /\ unsealed (private l) = true /\
  can_load (private l) = true /\ can_store (private l) = true /\
  normal_ram (private l) = true /\ base (private l) <= address l /\
  address l + 64 <= top (private l) /\ top (private l) <= limit (count l) /\
  limit (count l) <= 2^64 /\ address l mod 8 = 0 /\
  (address l + 64 <= cursor (count l) \/ cursor (count l) + 8 <= address l).
Proof.
  unfold check. rewrite !andb_true_iff, !N.leb_le, !N.eqb_eq, apart_iff.
  intros [ok _]. decompose [and] ok. repeat split; try assumption. lia.
Qed.

Theorem alias_exclusion l cc g :
  check l cc = true -> In g (peers l) ->
  let c := cursor (count l) in
  lo g < hi g <= limit (count l) /\
  (hi g <= address l \/ address l + 64 <= lo g) /\
  match kind g with
  | Cpu | Device => hi g <= c \/ c + 8 <= lo g
  | Atomic id gen =>
      id = cc_id cc /\ gen = cc_gen cc /\ lo g = c /\ hi g = c + 8
  end.
Proof.
  unfold check. rewrite andb_true_iff, forallb_forall.
  intros [_ safe] inside. specialize (safe g inside).
  unfold compatible in safe. rewrite !andb_true_iff, N.ltb_lt, N.leb_le, apart_iff in safe.
  destruct safe as [[[gt lt] record] mode]. split; [auto|]. split; [assumption|].
  destruct (kind g); try now apply apart_iff.
  rewrite !andb_true_iff, !Nat.eqb_eq, !N.eqb_eq in mode. tauto.
Qed.

(* Select a peer by grant number. The peer issues the atomic operation
   through bounds narrowed to exactly one word. *)
Definition narrow d g :=
  access (lo g) (lo g) (hi g) (limit d) (tagged d) (unsealed d)
    (can_load d) (can_store d) (normal_ram d) (atomic_doubleword d).

Theorem peer_execution l cc g id gen m word n :
  check l cc = true -> In g (peers l) -> kind g = Atomic id gen ->
  id = cc_id cc /\ gen = cc_gen cc /\
  execute (narrow (count l) g) m word n = execute (count l) m word n.
Proof.
  intros ok member atomic. destruct (alias_exclusion _ _ _ ok member) as [fit [_ precise]].
  rewrite atomic in precise. destruct precise as [-> [-> [low high]]].
  split; [reflexivity|]. split; [reflexivity|].
  pose proof (proj1 (regions _ _ ok)) as authorized_count.
  assert (peer : authorized (narrow (count l) g) = true).
  { unfold authorized in *. cbn [narrow base cursor top limit tagged unsealed can_load can_store
      normal_ram atomic_doubleword]. rewrite low, high. rewrite !andb_true_iff, !N.leb_le in *.
    decompose [and] authorized_count. repeat split; try assumption; lia. }
  unfold execute, observe. rewrite peer, authorized_count.
  unfold put. cbn [narrow cursor]. now rewrite low.
Qed.

(* Preserve initialized and uninitialized bytes and every enclosed tag
   granule. The write may straddle a granule boundary. *)
Definition Agrees p n m m' :=
  (forall q, p <= q < p + n -> bytes m' q = bytes m q) /\
  (forall q, p <= q -> q + 8 <= p + n -> tags m' q = tags m q).

Lemma same p n m : Agrees p n m m.
Proof. split; reflexivity. Qed.

Lemma combine p n m s t : Agrees p n m s -> Agrees p n s t -> Agrees p n m t.
Proof.
  intros [a b] [c d]. split.
  - intros q within. now rewrite c, a.
  - intros q low high. now rewrite d, b.
Qed.

Lemma subset p n x y m m' :
  Agrees p n m m' -> p <= x -> x + y <= p + n -> Agrees x y m m'.
Proof. intros [a b] low high. split; intros; [apply a|apply b]; lia. Qed.

Lemma still_observed d m m' :
  Agrees (cursor d) 8 m m' -> observe d m' = observe d m.
Proof.
  intros [a b]. unfold observe. rewrite b by lia.
  rewrite (load_ext 8 (cursor d) (bytes m') (bytes m)) by exact a. reflexivity.
Qed.

Lemma still_private l cc m m' :
  check l cc = true -> frame (count l) m m' -> Agrees (address l) 64 m m'.
Proof.
  intros ok keep. pose proof (regions _ _ ok) as bounds.
  destruct bounds as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ away]]]]]]]]]]].
  split; intros q; intros; [apply (proj1 (keep q ltac:(lia)))|apply (proj2 (keep q ltac:(lia)))].
Qed.

Definition store_scalar m start width value :=
  memory (store width start value (bytes m))
    (fun q => if apart q (q + 8) start (start + N.of_nat width) then tags m q else false).

Lemma store_preserves m start width value p n :
  start + N.of_nat width <= p \/ p + n <= start ->
  Agrees p n m (store_scalar m start width value).
Proof.
  intro away. split; cbn [store_scalar bytes tags].
  - intros q inside. apply store_frame. lia.
  - intros q low high. rewrite (proj2 (apart_iff q (q + 8) start (start + N.of_nat width)) ltac:(lia)). reflexivity.
Qed.

(* The grant index selects an already checked physical range. Ordinary
   stores cannot travel through an atomic grant even for a full word. *)
Definition interfere l m index start width value :=
  match nth_error (peers l) index with
  | None => None
  | Some g =>
      match kind g with
      | Atomic _ _ => None
      | Cpu | Device =>
          if (lo g <=? start) && (0 <? N.of_nat width) &&
             (start + N.of_nat width <=? hi g)
          then Some (store_scalar m start width value)
          else None
      end
  end.

Theorem isolated_store l cc m index start width value m' :
  check l cc = true -> interfere l m index start width value = Some m' ->
  Agrees (cursor (count l)) 8 m m' /\
  Agrees (address l) 64 m m' /\
  observe (count l) m' = observe (count l) m.
Proof.
  intros ok. unfold interfere. destruct (nth_error _ _) as [g|] eqn:found; [|discriminate].
  destruct (alias_exclusion _ _ _ ok (nth_error_In _ _ found)) as [_ [receipt counter]].
  destruct (kind g) eqn:k; try discriminate;
    destruct (_ && _) eqn:access_ok; try discriminate;
    rewrite !andb_true_iff, !N.leb_le in access_ok;
    intros moved; inversion moved; subst m';
    (split; [apply store_preserves|split; [apply store_preserves|apply still_observed, store_preserves]]; lia).
Qed.

(* The two edge-touching grants include both CPU and device stores.
   The counter capability itself has spare space below its cursor. *)
Definition demo_record := access 40 40 104 128 true true true true true false.
Definition demo_counter := access 24 32 40 128 true true true true true true.
Definition demo_layout := layout demo_counter demo_record
  [grant Cpu 24 32; grant Device 104 128; grant (Atomic 9 7) 32 40].
Definition demo_cell := mkCountCellState 9 7 0 [] true.
Definition allow g := check (layout demo_counter demo_record [g]) demo_cell.

Example touching :
  check demo_layout demo_cell = true /\
  interfere demo_layout empty_bank 0 31 1 255 = Some (store_scalar empty_bank 31 1 255) /\
  interfere demo_layout empty_bank 1 104 8 5 = Some (store_scalar empty_bank 104 8 5).
Proof. repeat split; reflexivity. Qed.

Example alias_controls :
  allow (grant Device 39 40) = false /\ allow (grant Cpu 32 40) = false /\
  allow (grant Device 103 104) = false /\ allow (grant Cpu 39 41) = false /\
  allow (grant (Atomic 9 7) 32 36) = false /\ allow (grant (Atomic 9 7) 24 40) = false /\
  allow (grant (Atomic 9 6) 32 40) = false /\ allow (grant (Atomic 8 7) 32 40) = false /\
  allow (grant Cpu 24 24) = false /\ allow (grant Device 120 129) = false /\
  check (layout demo_counter (access 32 32 96 128 true true true true true false) []) demo_cell = false /\
  check (layout demo_counter (access 40 40 103 128 true true true true true false) []) demo_cell = false /\
  check (layout demo_counter (access 40 41 105 128 true true true true true false) []) demo_cell = false /\
  interfere demo_layout empty_bank 0 31 2 0 = None /\
  interfere demo_layout empty_bank 2 32 8 0 = None /\
  interfere demo_layout empty_bank 3 24 8 0 = None.
Proof. repeat split; reflexivity. Qed.

End CounterFootprint.
