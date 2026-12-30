(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith Bool.Bool Lia.
Require Import packet_authored_core packet_history packet_publication.
Import ListNotations PacketAuthoredCore PacketHistory PacketPublication.

Module PacketFootprint.

(* A read-only upper bound alone permits omission of a required load.
   Check the two directions independently of the [instruction observer](../toolchain/packet_entry.py).
   Duplicate accesses to the same address count only once for coverage. *)
Definition loads es := flat_map (fun e =>
  match e with Read q _ => [q] | Write _ _ => [] end) es.
Definition stores es := flat_map (fun e =>
  match e with Read _ _ => [] | Write q _ => [q] end) es.

Lemma reads_member es q : In q (loads es) <-> exists v, In (Read q v) es.
Proof.
  unfold loads. rewrite in_flat_map. split.
  - intros [[a v|a v] [member hit]]; [|contradiction].
    destruct hit as [->|bad]; [now exists v |contradiction].
  - intros [v member]. exists (Read q v). split; [exact member |now left].
Qed.

Lemma writes_member es q : In q (stores es) <-> exists v, In (Write q v) es.
Proof.
  unfold stores. rewrite in_flat_map. split.
  - intros [[a v|a v] [member hit]]; [contradiction |].
    destruct hit as [->|bad]; [now exists v |contradiction].
  - intros [v member]. exists (Write q v). split; [exact member |now left].
Qed.

Definition covers base width accesses :=
  forallb (fun i => existsb (N.eqb (base + N.of_nat i)) accesses) (seq 0 (N.to_nat width)).

Lemma complete base width accesses :
  covers base width accesses = true ->
  forall q, (base <= q < base + width)%N -> In q accesses.
Proof.
  unfold covers. rewrite forallb_forall.
  intros all q bounds. specialize (all (N.to_nat (q - base))
    (proj2 (in_seq (N.to_nat width) 0 (N.to_nat (q - base))) ltac:(lia))).
  apply existsb_exists in all as [a [member hit]].
  apply N.eqb_eq in hit. replace q with a by lia. assumption.
Qed.

Definition work inp := if framing_ok inp then 8%N else 0%N.

Definition footprint args inp es :=
  let arena := H.origin args in
  let read_base := R.start arena (pi_packet inp) in
  let write_base := R.start arena (pi_destination inp) in
  covers read_base (reads_allowed inp) (loads es) &&
  covers write_base (work inp) (stores es) &&
  covers (P.output args) 52 (stores es) &&
  forallb (fun q => inside write_base (work inp) q || inside (P.output args) 52 q) (stores es) &&
  forallb (fun q => negb (inside arena G.ARENA_SIZE q) || inside read_base (reads_allowed inp) q) (loads es).

Definition check args before es :=
  match H.prepare args before with
  | Some (d, p) => footprint args (H.snapshot args before d p) es
  | None => false
  end.

Definition interval_at base width q := (base <= q < base + width)%N.

Definition exact_access args inp es :=
  let arena := H.origin args in
  let dst := R.start arena (pi_destination inp) in
  let pkt := R.start arena (pi_packet inp) in
  (forall q, interval_at arena G.ARENA_SIZE q ->
    ((exists v, In (Read q v) es) <-> interval_at pkt (reads_allowed inp) q)) /\
  (forall q, (exists v, In (Write q v) es) <->
    interval_at dst (work inp) q \/ interval_at (P.output args) 52 q).

Theorem checked_access args inp es :
  footprint args inp es = true -> exact_access args inp es.
Proof.
  unfold footprint, exact_access. cbv zeta. rewrite !andb_true_iff, !forallb_forall.
  intros [[[[reads writes] fields] allowed] valid]. split.
  - intros q inside_arena. rewrite <- reads_member. split; [|exact (complete _ _ _ reads q)].
    intro hit. specialize (valid q hit). apply orb_true_iff in valid as [away|within].
    + rewrite (proj2 (interval _ _ _) inside_arena) in away. discriminate.
    + now apply interval.
  - intro q. rewrite <- writes_member. split.
    + intro hit. specialize (allowed q hit). now rewrite orb_true_iff, !interval in allowed.
    + intros [hit|hit]; [exact (complete _ _ _ writes q hit) |exact (complete _ _ _ fields q hit)].
Qed.

(* Preservation at arbitrary cut points also excludes a transient
   overwrite followed by repair. *)
Lemma untouched before es q :
  ~ (exists v, In (Write q v) es) ->
  forall pre post, es = pre ++ post -> B.last_write (effects before pre) q = B.last_write before q.
Proof.
  intros absent pre post ->. revert before absent.
  induction pre as [|[a v|a v] rest ih]; intros before absent; cbn [effects]; [reflexivity | |].
  - apply ih. intros [x later]. apply absent. exists x. now right.
  - rewrite ih.
    + cbn [B.last_write]. destruct (N.eqb_spec a q); [|reflexivity].
      subst a. exfalso. apply absent. exists v. now left.
    + intros [x later]. apply absent. exists x. now right.
Qed.

Definition stable args inp q :=
  let arena := H.origin args in
  Layout.backing_byte arena (pi_packet inp) q \/
  (interval_at arena G.ARENA_SIZE q /\
    ~ interval_at (R.start arena (pi_destination inp)) (work inp) q) \/
  interval_at (H.destination args) 40 q \/ interval_at (H.packet args) 40 q \/
  interval_at (P.output args + 52) 4 q.

Lemma outside_writes args before d p q :
  H.protected args before d p ->
  let inp := H.snapshot args before d p in
  stable args inp q ->
  ~ (interval_at (R.start (H.origin args) d) (work inp) q \/ interval_at (P.output args) 52 q).
Proof.
  intros entry inp.
  pose proof (Layout.call_objects_separate _ _ _ _ entry) as separate.
  unfold Layout.separate_call_objects, Layout.separate_objects, Layout.argument_address in separate.
  cbn [B.decoded_call B.decoded_argument Layout.argument_capability Layout.descriptor_address
       Layout.arena_argument Layout.result_argument Layout.destination_argument Layout.packet_argument
       Layout.arena_length] in separate.
  fold (H.origin args) (H.destination args) (H.packet args) (P.output args) in separate.
  pose proof (Layout.destination_representation _ _ _ _ entry) as df.
  pose proof (Layout.packet_representation _ _ _ _ entry) as pf.
  change (Layout.represents G.ARENA_SIZE d) in df.
  change (Layout.represents G.ARENA_SIZE p) in pf.
  assert (limit : (work inp <= Layout.length d)%N).
  { unfold work. destruct (framing_ok inp) eqn:ok; [|lia].
    rewrite H.same_framing in ok.
    exact (proj1 (Layout.framing_accepts_disjoint_backing (H.origin args) _ d p df pf ok)). }
  pose proof (proj2 df) as db. pose proof (proj2 pf) as pb.
  unfold stable, interval_at, R.start. cbn [inp H.snapshot pi_destination pi_packet].
  intros [packet|other] [write|result]; try (unfold Layout.backing_byte in *; lia).
  unfold work in write. destruct (framing_ok inp) eqn:ok; [|lia].
  rewrite H.same_framing in ok.
  destruct (Layout.framing_accepts_disjoint_backing (H.origin args) _ d p df pf ok)
    as [room [_ disjoint]].
  apply (disjoint q); [unfold Layout.backing_byte; lia |exact packet].
Qed.

Definition guarantee args before es :=
  exists d p, H.prepare args before = Some (d, p) /\
  let inp := H.snapshot args before d p in
  exact_access args inp es /\
  forall pre post, es = pre ++ post -> forall q, stable args inp q ->
    B.last_write (effects before pre) q = B.last_write before q.

Theorem sound args before es : check args before es = true -> guarantee args before es.
Proof.
  unfold check. destruct (H.prepare args before) as [[d p]|] eqn:ready; [|discriminate].
  intro ok. pose proof (checked_access _ _ _ ok) as access.
  exists d, p. split; [exact ready |]. split; [exact access |].
  intros pre post cut q stable_byte. refine (untouched before es q _ pre post cut).
  rewrite (proj2 access q).
  exact (outside_writes args before d p q (proj1 (H.resource_inputs _ _ _ _ ready)) stable_byte).
Qed.

(* Relate the [stream law](packet_resources.v#prefix_independence) to the
   actual reads of a checked trace. A load whose value is discarded must
   still fall inside the consumed frame. *)
Theorem frame_reads args before es dst pkt frame tail :
  check args before es = true ->
  H.prepare args before = Some (dst, pkt) ->
  let inp := H.snapshot args before dst pkt in
  pi_packet_bytes inp = frame ++ tail ->
  R.Stream.complete frame -> R.Stream.ready inp ->
  forall q, interval_at (H.origin args) G.ARENA_SIZE q ->
    ((exists v, In (Read q v) es) <->
     interval_at (R.start (H.origin args) pkt) (N.of_nat (length frame)) q).
Proof.
  intros checked prepared inp contents valid ready.
  destruct (sound args before es checked) as [d [p [same [access _]]]].
  rewrite prepared in same. injection same as <- <-.
  pose proof (Layout.packet_representation _ _ _ _ (proj1 (H.resource_inputs _ _ _ _ prepared))) as rep.
  change (Layout.represents G.ARENA_SIZE pkt) in rep.
  assert (snapshot : inp = R.Stream.input dst (Layout.cursor pkt) (frame ++ tail)).
  { rewrite <- contents. unfold inp, H.snapshot, R.Stream.input, H.count.
    cbn [pi_packet_bytes]. rewrite length_map, length_seq, N2Nat.id.
    destruct pkt as [cursor base len], rep as [eq _]. cbn in eq. now subst base. }
  rewrite snapshot in ready.
  destruct (R.Stream.extends_frame _ _ _ _ valid ready) as [count accepted].
  assert (extent : reads_allowed inp = N.of_nat (length frame)).
  { unfold reads_allowed. rewrite snapshot, accepted, count, (proj1 valid), Nat2N.inj_add. reflexivity. }
  rewrite <- extent. exact (proj1 access).
Qed.

End PacketFootprint.
