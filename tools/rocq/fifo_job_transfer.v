(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
Require Import owned_fifo fifo_jobs.
Import OwnedFifo HoldFast_FifoJobs ListNotations.

(* Instantiate [generic relocation](owned_fifo.v) with the generated
   [Job transfer](../../examples/memory/FifoJobs.hf). An occurrence identity
   is separate from its record. Even identical tickets may be queued. *)
Module FifoJobTransfer.
Local Abbreviation job := holdfast_d0_Job.
Local Abbreviation index := (holdfast_int_to_nat 4).
Local Abbreviation model := (holdfast_Slots_Model job).
Local Abbreviation live := (holdfast_Slots_LiveCount job).
Local Abbreviation zero := (holdfast_nat_to_usize 0).
Local Abbreviation bank := (@buffer (nat * job) job).
Definition holds (_ : nat) (owned : nat * job) (stored : job) := snd owned = stored.

Fixpoint records (items : holdfast_Seq job) : list job :=
  match items with
  | holdfast_Seq_Empty _ => []
  | holdfast_Seq_Cons _ item rest => item :: records rest
  end.

Lemma take_all xs :
  holdfast_Seq_Take job xs (holdfast_Seq_Count job xs) = xs.
Proof. induction xs; cbn [holdfast_Seq_Take holdfast_Seq_Count]; now f_equal. Qed.

Definition run (src : bank) start cap (s : holdfast_Slots job cap) n :=
  holdfast_Slots_LivePrefix job cap s n = true /\
  map (@Some job) (records (model cap s)) = map (data src) (seq start (index n)).

Lemma copied_run src start cap s n :
  run src start cap s n ->
  map (@Some job) (records (holdfast_Seq_Take job (model cap s) (index n))) =
    map (data src) (seq start (index n)).
Proof.
  intros [prefix order]. unfold holdfast_Slots_LivePrefix in prefix.
  pose proof (holdfast_and_right _ _ (holdfast_and_right _ _ (holdfast_and_right _ _ prefix))) as count.
  apply Nat.eqb_eq in count. now rewrite <- count, take_all, count.
Qed.

Lemma ordered_jobs base c h xs src :
  queue fst holds base c h xs src ->
  map (data src) (runs c h (length xs)) = map (fun x => Some (snd x)) xs.
Proof.
  intros [bound head _ slots init]. apply nth_error_ext. intro i.
  rewrite !nth_error_map. destruct (nth_error xs i) as [a|] eqn:entry.
  - assert (inside : i < length xs) by (apply nth_error_Some; congruence).
    rewrite runs_index by lia. cbn [option_map].
    assert (owns : owner src (position c h i) = Some a) by (apply slots; now exists i).
    destruct (init _ _ owns) as (r & raw & valid). unfold holds in valid. now rewrite raw, valid.
  - apply nth_error_None in entry.
    now rewrite (proj2 (nth_error_None (runs c h (length xs)) i) ltac:(rewrite runs_length; exact entry)).
Qed.

Lemma records_equal (xs ys : list job) :
  map (@Some job) xs = map (@Some job) ys -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] same; cbn in same; try discriminate.
  - reflexivity.
  - injection same as first rest. now rewrite first, (IH _ rest).
Qed.

Lemma drained_records (items : list ((nat * job) * job)) :
  Forall (fun item => exists addr, holds addr (fst item) (snd item)) items ->
  map snd items = map snd (map fst items).
Proof.
  intro correct. induction correct as [|pair rest [addr same] _ IH]; [reflexivity|].
  unfold holds in same. cbn [map]. now rewrite same, IH.
Qed.

(* The caller splits at the head. High is the extent from the head to
   the allocation end. A nonempty low run follows a full high run. *)
Theorem generated_transfer high low tail wrap first second before after
    base dst_base xs (src dst : bank) :
  let capacity := index high + index low in
  queue fst holds base capacity (index low) xs src ->
  vacant dst ->
  index before + index after = length xs ->
  index before <= index high -> (index after = 0 \/ index before = index high) ->
  run src (index low) (index high) tail before ->
  run src 0 (index low) wrap after ->
  let old1 := holdfast_d4_MoveJobs_post_tail high low tail wrap first second before after in
  let old2 := holdfast_d4_MoveJobs_post_wrap high low tail wrap first second before after in
  let new1 := holdfast_d4_MoveJobs_post_first high low tail wrap first second before after in
  let new2 := holdfast_d4_MoveJobs_post_second high low tail wrap first second before after in
  let order := runs capacity (index low) (length xs) in
  let moved := publish order src (stage order src dst) in
  live (index high) old1 = zero /\ live (index low) old2 = zero /\
  records (model (index high) old1) = [] /\ records (model (index low) old2) = [] /\
  live (index high) new1 = before /\ live (index low) new2 = after /\
  records (model (index high) new1) ++ records (model (index low) new2) = map snd xs /\
  queue fst holds dst_base capacity 0 xs moved /\ vacant (release src) /\
  exists output final, drain capacity 0 moved (length xs) = Some (output, final) /\
    map fst output = xs /\ map snd output = map snd xs /\ vacant final.
Proof.
  intros cap q empty size bound split_at tail_run wrap_run old1 old2 new1 new2 order moved.
  pose proof (transfer fst holds base dst_base cap (index low) xs src dst q empty
    ltac:(intros; assumption)) as (vacated & _ & packed & _).
  do 6 (split; [reflexivity|]). split.
  2: { split; [assumption|]. split; [assumption|].
       destruct (drain_all _ _ _ _ _ _ _ packed) as (items & final & result & fifo & valid & empty' & _).
       exists items, final. rewrite (drained_records _ valid), fifo. auto. }
  apply records_equal.
  rewrite map_app, map_map, <- (ordered_jobs _ _ _ _ _ q).
  change (map (@Some job) (records (holdfast_Seq_Take job (model (index high) tail) (index before))) ++
          map (@Some job) (records (holdfast_Seq_Take job (model (index low) wrap) (index after))) =
          map (data src) (runs cap (index low) (length xs))).
  rewrite (copied_run _ _ _ _ _ tail_run), (copied_run _ _ _ _ _ wrap_run).
  unfold runs, cap. rewrite map_app.
  replace (Nat.min (length xs) (index high + index low - index low)) with (index before) by lia.
  now replace (length xs - (index high + index low - index low)) with (index after) by lia.
Qed.
End FifoJobTransfer.
