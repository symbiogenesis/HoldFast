(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Lia Lists.List.
Import ListNotations.

(* The two runs used by [MoveJobs](../../examples/fifo_jobs.hf). The
   logical index uses unbounded addition, the schedule uses subtraction. *)
Module OwnedFifo.
Definition runs c h n := seq h (Nat.min n (c - h)) ++ seq 0 (n - (c - h)).
Definition position c h i := (h + i) mod c.

Lemma runs_length c h n : length (runs c h n) = n.
Proof. unfold runs. rewrite length_app, !length_seq. lia. Qed.

Lemma seq_index start n i :
  i < n -> nth_error (seq start n) i = Some (start + i).
Proof.
  revert start n. induction i as [|i IH]; intros start [|n] bound; try lia.
  - cbn. now rewrite Nat.add_0_r.
  - cbn [seq nth_error]. rewrite IH by lia. f_equal. lia.
Qed.

Theorem runs_index c h n i : h < c -> n <= c -> i < n ->
  nth_error (runs c h n) i = Some (position c h i).
Proof.
  intros head fits live. unfold runs, position.
  destruct (Nat.lt_ge_cases i (c - h)).
  - rewrite nth_error_app1 by (rewrite length_seq; lia).
    now rewrite seq_index, Nat.mod_small by lia.
  - rewrite nth_error_app2, !length_seq, seq_index by (rewrite ?length_seq; lia).
    f_equal. apply Nat.mod_unique with (q := 1); lia.
Qed.

Theorem runs_once c h n : (h < c \/ h = 0) -> n <= c -> NoDup (runs c h n).
Proof.
  intros head fits. unfold runs. apply NoDup_app; try apply seq_NoDup.
  intros p left right. rewrite in_seq in *. lia.
Qed.

Lemma position_injective c h i j : h < c -> i < c -> j < c ->
  position c h i = position c h j -> i = j.
Proof.
  intros head left right same.
  pose proof (runs_once c h c (or_introl head) (Nat.le_refl _)) as unique.
  rewrite NoDup_nth_error in unique. apply unique.
  - now rewrite runs_length.
  - now rewrite !runs_index, same by lia.
Qed.

(* Physical representations and logical ownership are separate. A vacant
   slot may contain stale data or no representation at all. Each live
   occurrence, including equal payloads, has its own ownership identity. *)
Section Elements.
Context {A R : Type}.
Variable identity : A -> nat.
Variable represents : nat -> A -> R -> Prop.

Record buffer := Buffer {
  owner : nat -> option A;
  data : nat -> option R
}.

Definition vacant (b : buffer) := forall p, owner b p = None.
Definition read (b : buffer) p :=
  match owner b p with None => None | Some _ => data b p end.

Record queue base c h (xs : list A) (b : buffer) : Prop := Queue {
  fits : length xs <= c;
  head_bound : h < c \/ h = 0;
  distinct : NoDup (map identity xs);
  occupied : forall p a, owner b p = Some a <->
    exists i, nth_error xs i = Some a /\ p = position c h i;
  initialized : forall p a, owner b p = Some a ->
    exists r, data b p = Some r /\ represents (base + p) a r
}.

Lemma vacant_queue base c b : vacant b -> queue base c 0 [] b.
Proof.
  intro empty. constructor; [cbn; lia|now right|constructor| |].
  - intros p a. rewrite empty. split; [discriminate|].
    intros ([|i] & live & _); discriminate.
  - intros p a. rewrite empty. discriminate.
Qed.

Definition put {T : Type} (f : nat -> T) p x i := if i =? p then x else f i.
Definition insert b p a r := Buffer (put (owner b) p (Some a)) (put (data b) p (Some r)).

Theorem enqueue base c h xs b a r :
  queue base c h xs b -> length xs < c -> ~ In (identity a) (map identity xs) ->
  let p := position c h (length xs) in
  represents (base + p) a r ->
  owner b p = None /\ queue base c h (xs ++ [a]) (insert b p a r).
Proof.
  intros [bound head unique slots init] room fresh p valid.
  assert (empty : owner b p = None).
  { destruct (owner b p) as [v|] eqn:item; [|reflexivity]. apply slots in item as (i & at_i & equal).
    assert (i < length xs) by (apply nth_error_Some; congruence).
    unfold p in equal. apply position_injective in equal; lia. }
  split; [assumption|]. constructor; [rewrite length_app; cbn; lia|assumption| | |].
  - rewrite map_app. apply NoDup_app; [assumption|constructor; [cbn; tauto|constructor]|].
    intros v used [<-|[]]. contradiction.
  - intros q v. cbn [insert owner]. unfold put. split.
    + destruct (Nat.eqb_spec q p) as [->|different].
      * intro item. injection item as same. subst v. exists (length xs). split; [|reflexivity].
        now rewrite nth_error_app2, Nat.sub_diag by lia.
      * intro item. apply slots in item as (i & at_i & ->).
        assert (i < length xs) by (apply nth_error_Some; congruence).
        exists i. now rewrite nth_error_app1 by assumption.
    + intros (i & item & ->). destruct (Nat.lt_ge_cases i (length xs)) as [inside|last].
      * rewrite nth_error_app1 in item by assumption.
        destruct (Nat.eqb_spec (position c h i) p) as [equal|different].
        -- unfold p in equal. apply position_injective in equal; lia.
        -- apply slots. now exists i.
      * assert (i < length (xs ++ [a])) by (apply nth_error_Some; congruence).
        rewrite length_app in H. cbn [length] in H. replace i with (length xs) in * by lia.
        rewrite nth_error_app2, Nat.sub_diag in item by lia.
        unfold p. now rewrite Nat.eqb_refl.
  - intros q v. cbn [insert owner data]. unfold put. destruct (Nat.eqb_spec q p) as [->|different].
    + intro item. injection item as same. subst v. now exists r.
    + apply init.
Qed.

Definition remove b h := Buffer (put (owner b) h None) (data b).

Lemma advance c h i : c <> 0 ->
  position c (position c h 1) i = position c h (S i).
Proof.
  intro nonzero. unfold position. rewrite Nat.add_mod_idemp_l by assumption. f_equal. lia.
Qed.

Theorem dequeue base c h a xs b :
  queue base c h (a :: xs) b ->
  owner b h = Some a /\
  (exists r, read b h = Some r /\ represents (base + h) a r) /\
  read (remove b h) h = None /\ queue base c (position c h 1) xs (remove b h).
Proof.
  intros [bound head unique slots init]. cbn [length] in bound.
  assert (first : position c h 0 = h) by (unfold position; rewrite Nat.add_0_r, Nat.mod_small; lia).
  assert (owns : owner b h = Some a) by (apply slots; exists 0; now split).
  split; [assumption|]. split; [unfold read; rewrite owns; now apply init|].
  split; [unfold read; cbn [remove owner]; unfold put; now rewrite Nat.eqb_refl|].
  constructor.
  - lia.
  - left. unfold position. apply Nat.mod_upper_bound. lia.
  - now inversion unique.
  - intros q v. cbn [remove owner]. unfold put. split.
    + destruct (Nat.eqb_spec q h) as [->|other]; [discriminate|].
      intro owned. apply slots in owned as ([|i] & entry & equal).
      * contradiction other. now rewrite equal.
      * exists i. now rewrite advance by lia.
    + intros (i & entry & ->). rewrite advance by lia.
      destruct (Nat.eqb_spec (position c h (S i)) h) as [equal|other].
      * assert (i < length xs) by (apply nth_error_Some; congruence).
        assert (position c h (S i) = position c h 0) by congruence.
        apply position_injective in H0; lia.
      * apply slots. now exists (S i).
  - intros q v. cbn [remove owner data]. unfold put. destruct (Nat.eqb_spec q h); [discriminate|].
    apply init.
Qed.

(* A drain must obtain both the ownership token and the stored value.
   A missing slot fails the whole observation instead of shortening it. *)
Fixpoint drain c h b fuel : option (list (A * R) * buffer) :=
  match fuel with
  | 0 => Some ([], b)
  | S n =>
      match owner b h, read b h with
      | Some a, Some r =>
          match drain c (position c h 1) (remove b h) n with
          | Some (rest, final) => Some ((a, r) :: rest, final)
          | None => None
          end
      | _, _ => None
      end
  end.

Theorem drain_all base c h xs b :
  queue base c h xs b ->
  exists output final,
    drain c h b (length xs) = Some (output, final) /\ map fst output = xs /\
    Forall (fun item => exists addr, represents addr (fst item) (snd item)) output /\
    vacant final /\ (forall i, data final i = data b i).
Proof.
  revert b h. induction xs as [|a xs IH]; intros b h q.
  - exists [], b. repeat split; try reflexivity; try constructor.
    intro p. destruct (owner b p) as [v|] eqn:entry; [|reflexivity].
    apply (occupied _ _ _ _ _ q) in entry as ([|i] & impossible & _); discriminate.
  - destruct (dequeue _ _ _ _ _ _ q) as (owns & (r & raw & valid) & _ & rest).
    destruct (IH _ _ rest) as (items & final & run & order & represented & empty & same).
    exists ((a, r) :: items), final. cbn [length drain map fst].
    rewrite owns, raw, run, order. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor; [now exists (base + h)|assumption]|exact (conj empty same)].
Qed.

(* Copy the representations into a vacant destination, leaving the owner
   map untouched. Transfer the owners from those same locations together. *)
Definition gather {T : Type} (order : list nat) (src dst : nat -> option T) i :=
  match nth_error order i with Some p => src p | None => dst i end.
Definition stage order src dst :=
  Buffer (owner dst) (gather order (data src) (data dst)).
Definition publish order src mid :=
  Buffer (gather order (owner src) (owner mid)) (data mid).
Definition release src := Buffer (fun _ => None) (data src).

Theorem live_reads base c h xs src :
  queue base c h xs src -> forall p,
  In p (runs c h (length xs)) <-> exists a r,
    owner src p = Some a /\ read src p = Some r /\ represents (base + p) a r.
Proof.
  intros q p. destruct q as [bound head _ slots init]. split.
  - intro found. apply In_nth_error in found. destruct found as [i at_p].
    assert (inside : i < length xs).
    { rewrite <- (runs_length c h (length xs)). apply nth_error_Some. congruence. }
    rewrite runs_index in at_p by lia. injection at_p as at_p.
    apply nth_error_Some in inside. destruct (nth_error xs i) as [a|] eqn:entry; [|contradiction].
    assert (owns : owner src p = Some a).
    { apply slots. exists i. now split. }
    destruct (init p a owns) as (r & raw & valid).
    exists a, r. unfold read. rewrite owns. auto.
  - intros (a & r & owns & _). apply slots in owns.
    destruct owns as (i & entry & ->).
    assert (inside : i < length xs) by (apply nth_error_Some; congruence).
    apply nth_error_In with (n := i). apply runs_index; lia.
Qed.

Theorem staged_copy base c h xs src dst :
  queue base c h xs src -> vacant dst ->
  let order := runs c h (length xs) in
  let mid := stage order src dst in
  (forall i, read mid i = None) /\
  (forall i, i < length xs -> data mid i = read src (position c h i)) /\
  (forall i, length xs <= i -> data mid i = data dst i).
Proof.
  intros q empty order mid. split.
  - intro i. unfold read, mid, stage. cbn [owner]. now rewrite empty.
  - split.
    + intros i live.
      assert (address := runs_index c h (length xs) i
          ltac:(destruct q; lia) (fits _ _ _ _ _ q) live).
      destruct (proj1 (live_reads _ _ _ _ _ q _) (nth_error_In _ _ address))
        as (a & r & owns & _).
      unfold mid, stage, order, read. cbn [data]. unfold gather. now rewrite address, owns.
    + intros i suffix. unfold mid, stage, order. cbn [data]. unfold gather.
      now rewrite (proj2 (nth_error_None _ _) ltac:(rewrite runs_length; exact suffix)).
Qed.

Lemma packed_owners base c h xs src dst :
  queue base c h xs src -> vacant dst ->
  let order := runs c h (length xs) in
  forall i, owner (publish order src (stage order src dst)) i = nth_error xs i.
Proof.
  intros [bound head _ slots _] empty order i.
  unfold publish, stage, order. cbn [owner]. unfold gather.
  destruct (Nat.lt_ge_cases i (length xs)) as [live|suffix].
  - rewrite runs_index by lia. apply nth_error_Some in live.
    destruct (nth_error xs i) as [a|] eqn:entry; [|contradiction].
    apply slots. now exists i.
  - rewrite (proj2 (nth_error_None _ _) ltac:(rewrite runs_length; exact suffix)).
    now rewrite empty, (proj2 (nth_error_None _ _) suffix).
Qed.

(* The [relocation law](../../docs/language/first-release.md#relocation-and-storage-reuse)
   is required for each moved element at its old and new addresses. The two
   buffers are separately owned and exclusively available to the operation. *)
Theorem transfer base dst_base c h xs src dst :
  queue base c h xs src -> vacant dst ->
  (forall i a r, nth_error xs i = Some a ->
    represents (base + position c h i) a r -> represents (dst_base + i) a r) ->
  let order := runs c h (length xs) in
  let moved := publish order src (stage order src dst) in
  vacant (release src) /\ (forall i, read (release src) i = None) /\
  queue dst_base c 0 xs moved /\
  (forall i, owner moved i = nth_error xs i) /\
  (forall i, length xs <= i -> data moved i = data dst i).
Proof.
  intros q empty relocate order moved.
  pose proof (packed_owners _ _ _ _ _ _ q empty) as owners.
  destruct (staged_copy _ _ _ _ _ _ q empty) as (_ & copy & frame).
  split; [intro; reflexivity|]. split; [intro; reflexivity|].
  split; [|exact (conj owners frame)].
  destruct q as [bound head unique slots init].
  constructor; try assumption; [now right| |].
  - intros p a. unfold moved, order. rewrite owners. split.
    + intro live. exists p. split; [assumption|].
      assert (p < length xs) by (apply nth_error_Some; congruence).
      unfold position. now rewrite Nat.add_0_l, Nat.mod_small by lia.
    + intros (i & live & ->).
      assert (i < length xs) by (apply nth_error_Some; congruence).
      unfold position. now rewrite Nat.add_0_l, Nat.mod_small by lia.
  - intros i a live. unfold moved, order in live. rewrite owners in live.
    assert (inside : i < length xs) by (apply nth_error_Some; congruence).
    assert (owns : owner src (position c h i) = Some a) by (apply slots; now exists i).
    destruct (init _ _ owns) as (r & raw & valid).
    exists r. split; [|now apply relocate].
    unfold moved, publish, order. cbn [data]. rewrite copy by assumption.
    unfold read. now rewrite owns.
Qed.
End Elements.

End OwnedFifo.
