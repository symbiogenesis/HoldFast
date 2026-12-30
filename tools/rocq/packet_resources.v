(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.NArith ZArith.ZArith Lia.
Require Import packet_authored_core sync_core packet_caller packet_elaborated_execution packet_source_correspondence.
Import ListNotations PacketAuthoredCore SyncCore.

Module PacketResources.
Module Caller := PacketCaller.

(* A projection of one [backing arena](packet_span_layout.v). A missing byte
   is uninitialized. Physical write access is stable under ordinary byte
   stores. The [caller](packet_caller.v) must separately own the loan. *)
Record Bank := {
  memory : Type;
  load : memory -> N -> option nat;
  writable : memory -> N -> Prop;
  put : memory -> N -> nat -> memory;
  byte_law : forall h a v, writable h a -> v < 256 ->
    load (put h a v) a = Some v /\
    (forall q, q <> a -> load (put h a v) q = load h q) /\
    (forall q, writable h q -> writable (put h a v) q)
}.

Arguments load {b}.
Arguments writable {b}.
Arguments put {b}.

Definition at_offset (base : N) (i : nat) := (base + N.of_nat i)%N.
Definition start (arena : N) (s : Layout.Span) := (arena + Layout.cursor s)%N.

Fixpoint prefix {B : Bank} (h : memory B) (base : N) (value : nat -> nat) (n : nat) :=
  match n with
  | 0 => h
  | S i => put (prefix h base value i) (at_offset base i) (value i)
  end.

Lemma prefix_law {B : Bank} (h : memory B) base value n :
  (forall i, i < n -> writable h (at_offset base i) /\ value i < 256) ->
  let after := prefix h base value n in
  (forall i, load after (at_offset base i) =
    if i <? n then Some (value i) else load h (at_offset base i)) /\
  (forall q, (forall i, i < n -> q <> at_offset base i) -> load after q = load h q) /\
  (forall q, writable h q -> writable after q).
Proof.
  induction n as [|n IH]; intro valid; cbn [prefix].
  - repeat split; auto.
  - destruct (IH (fun i lt => valid i (Nat.lt_trans i n (S n) lt (Nat.lt_succ_diag_r n))))
      as [bytes [frame stable]].
    destruct (valid n (Nat.lt_succ_diag_r _)) as [access octet].
    destruct (byte_law B _ _ _ (stable _ access) octet) as [same [other keep]].
    split.
    + intro i. destruct (Nat.eq_dec i n) as [-> | ne].
      * rewrite (proj2 (Nat.ltb_lt n (S n)) (Nat.lt_succ_diag_r n)). exact same.
      * rewrite other, bytes by (unfold at_offset; lia).
        destruct (Nat.ltb_spec0 i n), (Nat.ltb_spec0 i (S n)); try reflexivity; lia.
    + split; [|auto]. intros q apart.
      rewrite other by (apply apart; lia). apply frame. intros. apply apart. lia.
Qed.

Definition scrub_count (st : ExecState) := if es_work_scrubbed st then 8 else 0.
Definition copy_count (st : ExecState) (inp : PacketInput) :=
  if es_payload_copied st then 4 + pi_raw_len inp else 0.

(* Replay the scrub followed by header and payload writes. Each prefix
   uses the original [packet bytes](packet_authored_core.v). *)
Definition apply_writes {B : Bank} (h : memory B) base st inp :=
  let zeroed := prefix h base (fun _ => 0) (scrub_count st) in
  prefix zeroed base (packet_byte inp) (copy_count st inp).

Lemma write_extents m inp before :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  let st := eval_authored_core m inp in
  scrub_count st = (if framing_ok inp then 8 else 0) /\
  copy_count st inp <= scrub_count st /\ copy_count st inp <= pi_pkt_len inp /\
  forall i, destination_byte_after_execution st inp before i =
    if i <? copy_count st inp then packet_byte inp i
    else if i <? scrub_count st then 0 else before i.
Proof.
  intro canonical.
  destruct (classifier_exit inp) as [| | | |n] eqn:exit.
  5: {
    destruct (authored_core_accepted_destination_matches_reference m inp n before canonical exit)
      as [_ [limit [packet [_ bytes]]]].
    rewrite <- authored_core_proof_erasure_preserves_semantics, canonical, eval_canonical_cases in bytes |- *.
    unfold classifier_exit in exit.
    destruct (framing_ok inp), (header_ok inp), (length_ok inp), (checksum_ok inp);
      try discriminate.
    injection exit as e. subst n.
    split; [reflexivity |]. split; [change (4 + pi_raw_len inp <= 8); lia |].
    split; [exact packet | exact bytes].
  }
  all: rewrite <- authored_core_proof_erasure_preserves_semantics, canonical, eval_canonical_cases;
    unfold classifier_exit in exit;
    destruct (framing_ok inp), (header_ok inp), (length_ok inp), (checksum_ok inp);
    try discriminate; repeat split; try apply Nat.le_0_l; intros [|i]; reflexivity.
Qed.

Definition initialized {B : Bank} (h : memory B) arena size inp before :=
  Layout.represents size (pi_destination inp) /\
  Layout.represents size (pi_packet inp) /\
  (forall i, i < pi_dst_len inp ->
    let a := at_offset (start arena (pi_destination inp)) i in
    writable h a /\ load h a = Some (before i) /\ before i < 256) /\
  (forall i, i < pi_pkt_len inp ->
    load h (at_offset (start arena (pi_packet inp)) i) = Some (packet_byte inp i) /\
    packet_byte inp i < 256).

Definition separated arena inp :=
  framing_ok inp = true ->
  forall i j, i < pi_dst_len inp -> j < pi_pkt_len inp ->
    at_offset (start arena (pi_packet inp)) j <> at_offset (start arena (pi_destination inp)) i.

Definition preserves {B : Bank} (h after : memory B) arena inp before st :=
  let base := start arena (pi_destination inp) in
  (forall i, i < pi_dst_len inp ->
    writable after (at_offset base i) /\
    load after (at_offset base i) = Some (destination_byte_after_execution st inp before i)) /\
  (forall q, (forall i, i < 8 -> q <> at_offset base i) -> load after q = load h q) /\
  (forall i, i < pi_pkt_len inp ->
    load after (at_offset (start arena (pi_packet inp)) i) = Some (packet_byte inp i)) /\
  separated arena inp /\ (classifier_exit inp = ExitFramingShort -> after = h).

Lemma backing arena s i : i < N.to_nat (Layout.length s) ->
  Layout.backing_byte arena s (at_offset (start arena s) i).
Proof. unfold Layout.backing_byte, at_offset, start. lia. Qed.

Theorem arena_preservation m {B : Bank} (h : memory B) arena size inp before :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  initialized h arena size inp before ->
  let st := eval_authored_core m inp in
  preserves h (apply_writes h (start arena (pi_destination inp)) st inp) arena inp before st.
Proof.
  intros canonical [dst [pkt [dest packet]]].
  destruct (write_extents m inp before canonical) as [count [copied [bounded bytes]]].
  set (st := eval_authored_core m inp) in *.
  set (base := start arena (pi_destination inp)) in *.
  assert (apart : separated arena inp).
  { intros framed i j hi hj eq.
    rewrite <- authored_framing_matches_reference in framed.
    destruct (authored_framing_accepts_disjoint_backing arena size inp dst pkt framed)
      as [_ [_ disjoint]].
    apply (disjoint (at_offset base i)); [now apply backing |].
    unfold base. rewrite <- eq. now apply backing. }
  assert (work : scrub_count st <= pi_dst_len inp).
  { rewrite count. destruct (framing_ok inp) eqn:framed; [|lia].
    unfold framing_ok in framed. rewrite !andb_true_iff, !Nat.leb_le in framed. tauto. }
  destruct (prefix_law h base (fun _ => 0) (scrub_count st))
    as [zeroed [outside ready]].
  { intros i hi. split; [apply dest |]; lia. }
  destruct (prefix_law (prefix h base (fun _ => 0) (scrub_count st)) base (packet_byte inp)
    (copy_count st inp))
    as [written [beyond granted]].
  { intros i hi. split; [apply ready, dest | apply packet]; lia. }
  unfold preserves, apply_writes. fold base.
  split.
  - intros i hi. destruct (dest i hi) as [access [initial _]]. split.
    + now apply granted, ready.
    + rewrite written, zeroed, initial, bytes.
      destruct (i <? copy_count st inp), (i <? scrub_count st); reflexivity.
  - split.
    + intros q off. rewrite beyond; [apply outside |]; intros i hi; apply off;
        destruct (framing_ok inp); lia.
    + split.
      * intros j hj. rewrite beyond, outside; [exact (proj1 (packet j hj)) | |].
        all: intros i hi; destruct (framing_ok inp) eqn:framed; [|lia];
          apply apart; [exact framed |lia |exact hj].
      * split; [exact apart |]. intro rejected. unfold classifier_exit in rejected.
        destruct (framing_ok inp).
        -- destruct (header_ok inp), (length_ok inp), (checksum_ok inp); discriminate.
        -- assert (empty : copy_count st inp = 0) by lia. now rewrite empty, count.
Qed.

(* Location 1 in the [synchronous core](sync_core.v) denotes the selected
   destination byte. Project the byte from the same arena on every access.
   A caller write frames all distinct addresses, including every packet byte
   unless the caller reuses an alias after an overlap refusal. *)
Definition owner_write {B : Bank} (h : memory B) base len sig d i v :=
  if (i <? len) && (v <? 256) then
    let a := at_offset base i in
    match load h a with
    | None => None
    | Some old =>
        match eval_cmd sig (store_set 1 old []) d (CWrite 1 (VNat v)) with
        | Some (VUnit, ExitNormal, _, _, _) => Some (put h a v)
        | _ => None
        end
    end
  else None.

Definition read_view {B : Bank} (h : memory B) base sig d view n i :=
  if i <? n then
    match load h (at_offset base (4 + i)) with
    | None => None
    | Some byte =>
        match eval_cmd sig (store_set 1 byte []) d (CReadView view) with
        | Some (VNat v, ExitNormal, _, _, _) => Some v
        | _ => None
        end
    end
  else None.

Definition reuse {B : Bank} (after : memory B) arena inp d :=
  forall sig i v, i < pi_dst_len inp -> v < 256 ->
  let a := at_offset (start arena (pi_destination inp)) i in
  exists next,
    owner_write after (start arena (pi_destination inp)) (pi_dst_len inp) sig d i v = Some next /\
    load next a = Some v /\
    (forall q, q <> a -> load next q = load after q) /\
    (forall j, j < pi_pkt_len inp ->
      let p := at_offset (start arena (pi_packet inp)) j in
      framing_ok inp = true \/ p <> a -> load next p = Some (packet_byte inp j)) /\
    (forall q, writable after q -> writable next q).

Lemma owner_reuse {B : Bank} (h after : memory B) arena inp before st d :
  preserves h after arena inp before st ->
  Caller.reusable d -> reuse after arena inp d.
Proof.
  intros [dst [_ [pkt [apart _]]]] [_ [_ [_ [_ owner]]]] sig i v hi hv.
  destruct (dst i hi) as [access initial].
  destruct (byte_law B _ _ _ access hv) as [same [other keep]].
  destruct (owner sig (store_set 1 (destination_byte_after_execution st inp before i) []) v)
    as [write _].
  exists (put after (at_offset (start arena (pi_destination inp)) i) v).
  split.
  { unfold owner_write. rewrite (proj2 (Nat.ltb_lt _ _) hi), (proj2 (Nat.ltb_lt _ _) hv).
    cbn [andb]. now rewrite initial, write. }
  split; [exact same |]. split; [exact other |]. split; [|exact keep].
  intros j hj p [framed | distinct]; rewrite other; try now apply pkt.
  - now apply apart.
  - exact distinct.
Qed.

Definition resume {B : Bank} (after : memory B) arena inp :=
  let base := start arena (pi_destination inp) in
  let '(view, _, d) := Caller.resources (classifier_exit inp) in
  match classifier_exit inp with
  | ExitAccepted n =>
      (forall sig i,
        read_view after base sig d view n i =
          (if i <? n then Some (packet_byte inp (4 + i)) else None) /\
        read_view after base sig Caller.restored view n i = None) /\
      (forall sig i v, owner_write after base (pi_dst_len inp) sig d i v = None) /\
      (forall sig slot,
        eval_cmd sig slot d (CCloseLoan 2) = Some (VUnit, ExitNormal, slot, Caller.restored, eff_empty) /\
        eval_cmd sig slot Caller.restored (CCloseLoan 2) = None) /\
      reuse after arena inp Caller.restored
  | _ => reuse after arena inp d
  end.

Lemma resume_caller {B : Bank} (h after : memory B) arena inp before st :
  preserves h after arena inp before st -> Caller.continuation st inp before ->
  resume after arena inp.
Proof.
  intros preserved [_ [_ actions]]. unfold resume, Caller.caller_actions in *.
  destruct (classifier_exit inp) as [| | | |n].
  1-4: apply (owner_reuse _ _ _ _ _ _ _ preserved); exact (proj2 (proj2 actions)).
  destruct actions as [_ [_ [bound [_ [reads [loan reusable]]]]]].
  split.
  - intros sig i. specialize (reads i).
    unfold read_view, Caller.read_payload in *.
    destruct (i <? n) eqn:inside; [|now split].
    apply Nat.ltb_lt in inside.
    rewrite (proj2 (proj1 preserved (4 + i) (ltac:(lia)))).
    destruct (proj2 reads sig [] 0) as [read _].
    destruct (loan sig (store_set 1 (destination_byte_after_execution st inp before (4 + i)) []) 0)
      as [_ [_ [_ [_ stale]]]].
    now rewrite read, stale.
  - split.
    + intros sig i v. unfold owner_write.
      destruct ((i <? pi_dst_len inp) && (v <? 256)); [|reflexivity].
      destruct (load after (at_offset (start arena (pi_destination inp)) i)) as [old|]; [|reflexivity].
      now rewrite (proj1 (loan sig (store_set 1 old []) v)).
    + split; [|exact (owner_reuse _ _ _ _ _ _ _ preserved reusable)].
      intros sig slot. destruct (loan sig slot 0) as [_ [_ [close [twice _]]]]. now split.
Qed.

Definition restores m :=
  forall (B : Bank) (h : memory B) arena size inp before,
  initialized h arena size inp before ->
  let st := eval_authored_core m inp in
  let after := apply_writes h (start arena (pi_destination inp)) st inp in
  preserves h after arena inp before st /\
  Caller.continuation st inp before /\ resume after arena inp.

Theorem resource_restoration m :
  erase_proof_steps (core_steps m) = canonical_runtime_steps -> restores m.
Proof.
  intros canonical B h arena size inp before entry.
  pose proof (arena_preservation m h arena size inp before canonical entry) as kept.
  pose proof (Caller.authored_caller_restoration m inp before canonical) as caller.
  split; [exact kept |]. split; [exact caller |].
  exact (resume_caller _ _ _ _ _ _ kept caller).
Qed.

(* Each call lends the same destination and the entire unconsumed input.
   Only a successful return moves the cursor. Its view closes before reuse.
   [Stream example](../../docs/tooling/packet-walkthrough.md#successive-packets) *)
Module Stream.

Definition input dst base bytes :=
  mkPacketInput dst (Layout.span base base (N.of_nat (length bytes))) bytes.

Definition isolated bytes := disjoint_packet_case 8 (length bytes) bytes.

Definition complete bytes :=
  let one := isolated bytes in
  length bytes = 4 + pi_raw_len one /\
  classifier_exit one = ExitAccepted (pi_raw_len one).

Definition ready inp :=
  8 <= pi_dst_len inp /\ Layout.disjoint_test (pi_destination inp) (pi_packet inp) = true.

Lemma extent dst base bytes : pi_pkt_len (input dst base bytes) = length bytes.
Proof. unfold pi_pkt_len, input. cbn [pi_packet Layout.length]. apply Nat2N.id. Qed.

Lemma same_byte dst base frame tail i :
  i < length frame ->
  packet_byte (input dst base (frame ++ tail)) i = packet_byte (isolated frame) i.
Proof. apply app_nth1. Qed.

(* A correct checksum depends only on the selected bytes. In particular,
   a truncated header or payload is not a complete frame. *)
Lemma extends_frame dst base frame tail :
  complete frame -> ready (input dst base (frame ++ tail)) ->
  let inp := input dst base (frame ++ tail) in
  let one := isolated frame in
  pi_raw_len inp = pi_raw_len one /\
  classifier_exit inp = ExitAccepted (pi_raw_len one).
Proof.
  intros [size accepted] [room apart] inp one.
  fold one in size, accepted. fold inp in room, apart.
  pose proof (same_byte dst base frame tail) as same. fold inp one in same.
  assert (count : pi_raw_len inp = pi_raw_len one) by (apply same; lia).
  split; [exact count |].
  unfold classifier_exit in accepted |- *.
  destruct (framing_ok one); [|discriminate].
  destruct (header_ok one) eqn:header; [|discriminate].
  destruct (length_ok one) eqn:len; [|discriminate].
  destruct (checksum_ok one) eqn:sum_ok; [|discriminate].
  unfold length_ok in len. rewrite !andb_true_iff, !Nat.leb_le in len.
  assert (pkt : pi_pkt_len inp = length frame + length tail)
    by (unfold inp; rewrite extent, length_app; reflexivity).
  assert (framed : framing_ok inp = true).
  { unfold framing_ok. rewrite apart, !andb_true_iff, !Nat.leb_le. lia. }
  assert (bounded : length_ok inp = true).
  { unfold length_ok. rewrite !andb_true_iff, !Nat.leb_le. lia. }
  assert (valid : header_ok inp = true).
  { unfold header_ok. rewrite (same 0), (same 3) by lia. exact header. }
  assert (sum : checksum_ok inp = true).
  { unfold checksum_ok, pi_expected_checksum in sum_ok |- *.
    rewrite <- !authored_checksum_matches_reference in sum_ok |- *.
    unfold evaluate_checksum in sum_ok |- *.
    rewrite count, (same 2) by lia.
    rewrite !authored_checksum_reads_payload_prefix in sum_ok |- * by lia.
    assert (fold_same : forall offsets acc, Forall (fun i => i < length frame) offsets ->
      fold_left (fun a i => Nat.lxor a (packet_byte inp i)) offsets acc =
      fold_left (fun a i => Nat.lxor a (packet_byte one i)) offsets acc).
    { intros offsets acc all. revert acc. induction all; intro acc; [reflexivity |].
      cbn [fold_left]. rewrite same by assumption. apply IHall. }
    rewrite fold_same; [exact sum_ok |].
    apply Forall_forall. intros i at_i. apply in_seq in at_i. lia. }
  now rewrite framed, valid, bounded, sum, count.
Qed.

Definition advance inp n :=
  input (pi_destination inp) (at_offset (Layout.cursor (pi_packet inp)) (4 + n))
    (skipn (4 + n) (pi_packet_bytes inp)).

Definition step m inp before frame :=
  let one := isolated frame in
  let st := eval_authored_core m inp in
  es_exited st = Some (ExitAccepted (pi_raw_len one)) /\
  es_returned_view st = Some (mkViewCap true true false 4 (pi_raw_len one)) /\
  (forall i, destination_byte_after_execution st inp before i =
             reference_accepted_destination_byte one (pi_raw_len one) before i) /\
  (forall i, read_returned_view st inp before i =
             if i <? pi_raw_len one then Some (packet_byte one (4 + i)) else None).

Theorem prefix_independence m dst base frame tail before :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  complete frame -> ready (input dst base (frame ++ tail)) ->
  let inp := input dst base (frame ++ tail) in
  step m inp before frame /\
  advance inp (pi_raw_len (isolated frame)) = input dst (at_offset base (length frame)) tail.
Proof.
  intros canonical valid room inp.
  destruct (extends_frame _ _ _ _ valid room) as [_ accepted].
  fold inp in accepted.
  destruct valid as [size _].
  pose proof (same_byte dst base frame tail) as same. fold inp in same.
  split.
  - destruct (authored_core_accepted_destination_matches_reference _ _ _ before canonical accepted)
      as [_ [_ [_ [_ bytes]]]].
    destruct (authored_core_returned_view_reads_payload _ _ _ before canonical accepted)
      as [_ [_ view]].
    unfold step. split; [now rewrite authored_core_matches_five_exits, accepted |].
    split; [exact (proj1 (authored_core_accepted_returns_readonly_view _ _ _ canonical accepted)) |].
    split; intro i.
    + rewrite bytes. unfold reference_accepted_destination_byte.
      destruct (Nat.ltb_spec0 i (4 + pi_raw_len (isolated frame))); [apply same; lia |reflexivity].
    + rewrite view. destruct (Nat.ltb_spec0 i (pi_raw_len (isolated frame)));
        [now rewrite same by lia |reflexivity].
  - unfold advance, inp, input. cbn [pi_destination pi_packet pi_packet_bytes Layout.cursor].
    rewrite <- size, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

(* Transfer the same initialized arena through the actual scrub and copy,
   dropping the consumed bytes from the input loan. *)
Lemma next_ready m {B : Bank} (h : memory B) arena size dst base frame tail before :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  ready (input dst base (frame ++ tail)) ->
  let inp := input dst base (frame ++ tail) in
  initialized h arena size inp before ->
  let st := eval_authored_core m inp in
  let after := apply_writes h (start arena dst) st inp in
  let next := input dst (at_offset base (length frame)) tail in
  resume after arena inp /\ ready next /\
  initialized after arena size next (destination_byte_after_execution st inp before).
Proof.
  intros canonical [enough apart] inp initial st after next.
  destruct (resource_restoration m canonical B h arena size inp before initial)
    as [[dest [_ [packet _]]] [_ close]].
  fold st after in dest, packet, close. split; [exact close |].
  destruct initial as [layout [fits [old bytes]]].
  assert (bound : (N.of_nat (length frame) + N.of_nat (length tail) <= Layout.length (pi_packet inp))%N).
  { unfold inp, input. cbn [pi_packet Layout.length]. rewrite length_app. lia. }
  destruct (Layout.represented_slice arena size _ _ _ fits bound) as [fits_next subset].
  split.
  - split; [exact enough |].
    apply (proj2 (Layout.logical_disjoint_matches_backing arena size _ _ layout fits_next)).
    intros a in_dst in_next.
    exact (proj1 (Layout.logical_disjoint_matches_backing arena size _ _ layout fits)
             apart a in_dst (subset a in_next)).
  - split; [exact layout |]. split; [exact fits_next |]. split.
    + intros i hi. destruct (dest i hi) as [can_write value].
      split; [exact can_write |]. split; [exact value |].
      destruct (write_extents m inp before canonical) as [_ [_ [copied result]]].
      fold st in copied, result. rewrite result.
      destruct (Nat.ltb_spec0 i (copy_count st inp)); [apply bytes; lia |].
      destruct (i <? scrub_count st); [lia |apply old; exact hi].
    + intros i hi. unfold next in hi. rewrite extent in hi.
      assert (offset : length frame + i < pi_pkt_len inp).
      { unfold inp. rewrite extent, length_app. lia. }
      specialize (packet _ offset).
      pose proof (proj2 (bytes _ offset)) as byte.
      unfold packet_byte, inp, next, input, start, at_offset in byte, packet |- *.
      cbn [pi_packet pi_packet_bytes Layout.cursor] in byte, packet |- *.
      rewrite app_nth2, Nat.add_sub_swap, Nat.sub_diag, Nat.add_0_l in byte, packet by lia.
      split; [|exact byte].
      replace (arena + (base + N.of_nat (length frame)) + N.of_nat i)%N with
        (arena + base + N.of_nat (length frame + i))%N by lia.
      exact packet.
Qed.

(* The observed exit determines the next span. The last span must
   describe precisely the arbitrary suffix. *)
Fixpoint parses m {B : Bank} (h : memory B) arena size before inp frames final : Prop :=
  ready inp /\ initialized h arena size inp before /\
  match frames with
  | [] => inp = final
  | frame :: rest =>
      let st := eval_authored_core m inp in
      let after := apply_writes h (start arena (pi_destination inp)) st inp in
      step m inp before frame /\ resume after arena inp /\
      match es_exited st with
      | Some (ExitAccepted n) =>
          parses m after arena size (destination_byte_after_execution st inp before)
            (advance inp n) rest final
      | _ => False
      end
  end.

Definition compositional m :=
  forall (B : Bank) (h : memory B) arena size dst base before frames tail,
  Forall complete frames ->
  let inp := input dst base (concat frames ++ tail) in
  ready inp -> initialized h arena size inp before ->
  parses m h arena size before inp frames (input dst (at_offset base (length (concat frames))) tail).

Theorem successive_packets m :
  erase_proof_steps (core_steps m) = canonical_runtime_steps -> compositional m.
Proof.
  intros canonical B h arena size dst base before frames tail valid.
  revert h base before. induction valid as [|frame rest first others ih]; intros h base before.
  - cbn [concat app parses]. intros room init. split; [exact room |]. split; [exact init |].
    unfold at_offset. now rewrite N.add_0_r.
  - cbn [concat]. rewrite <- app_assoc. intros room init.
    destruct (prefix_independence m _ _ _ _ before canonical first room) as [obs advance_ok].
    destruct (next_ready m h arena size _ _ _ _ before canonical room init)
      as [close [next ready_tail]].
    cbn [parses]. split; [exact room |]. split; [exact init |].
    split; [exact obs |]. split; [exact close |].
    rewrite (proj1 obs), advance_ok, length_app.
    replace (at_offset base (length frame + length (concat rest))) with
      (at_offset (at_offset base (length frame)) (length (concat rest))) by (unfold at_offset; lia).
    exact (ih _ _ _ next ready_tail).
Qed.

Theorem stream_controls :
  let empty := [86; 0; 90; 1] in
  let full := [86; 4; 78; 1; 11; 22; 33; 44] in
  let partial := [86; 2; 107; 1; 120; 75] in
  let tail := [99; 98] in
  let stream := input (Layout.span 0 0 9)%N 16%N (empty ++ full ++ partial ++ tail) in
  let second := advance stream 0 in
  let third := advance second 4 in
  Forall complete [empty; full; partial] /\
  classifier_exit stream = ExitAccepted 0 /\
  classifier_exit second = ExitAccepted 4 /\
  classifier_exit third = ExitAccepted 2 /\
  advance third 2 = input (Layout.span 0 0 9)%N 34%N tail /\
  classifier_exit (advance stream 1) = ExitBadMagicOrFlags /\
  classifier_exit (isolated (firstn 5 partial)) = ExitLengthOutOfBounds /\
  classifier_exit (input (Layout.span 4 4 8)%N 0%N (empty ++ tail)) = ExitFramingShort.
Proof.
  split.
  - constructor; [split; reflexivity |]. constructor; [split; reflexivity |].
    constructor; [split; reflexivity |constructor].
  - repeat split; reflexivity.
Qed.

End Stream.

(* Concrete controls put the packet at offset sixteen or at the last
   destination byte. The overlapping byte has one initial value. *)
Definition example_bank : Bank.
Proof.
  refine {| memory := N -> option nat;
            load := fun h a => h a;
            writable := fun h a => h a <> None;
            put := fun h a v q => if N.eqb q a then Some v else h q |}.
  intros h a v _ _. rewrite N.eqb_refl. split; [reflexivity |]. split.
  - intros q ne. now rewrite (proj2 (N.eqb_neq _ _) ne).
  - intros q known. destruct (N.eqb q a); [discriminate |exact known].
Defined.

Definition example_input := disjoint_packet_case 9 6 [86; 2; 107; 1; 120; 75].
Definition overlap := mkPacketInput (Layout.span 0 0 9)%N (Layout.span 8 8 4)%N [203; 0; 90; 1].
Definition example_memory (inp : PacketInput) : memory example_bank :=
  let base := Layout.cursor (pi_packet inp) in
  fun a => if (a <? base)%N then Some 203 else Some (packet_byte inp (N.to_nat (a - base))).
Definition example_after inp :=
  apply_writes (example_memory inp) 0%N (eval_steps inp init_exec_state canonical_runtime_steps) inp.

Lemma example_initialized :
  initialized (example_memory example_input) 0%N 22%N example_input (fun _ => 203) /\
  initialized (example_memory overlap) 0%N 22%N overlap (fun _ => 203).
Proof.
  split; (split; [split; easy |]); (split; [split; easy |]); split; intros i hi.
  1,3: change (i < 9) in hi;
    do 9 (destruct i as [|i]; [repeat split; first [discriminate | lia] |]); lia.
  all: vm_compute in hi; do 4 (destruct i as [|i]; [split; [reflexivity | vm_compute; lia] |]); try lia.
  do 2 (destruct i as [|i]; [split; [reflexivity | vm_compute; lia] |]). lia.
Qed.

Theorem resource_controls :
  let sig := mkSigma [] in
  let read := fun h d n i => @read_view example_bank h 0%N sig d (VReturnedView 2 1) n i in
  let write := fun h d i v => @owner_write example_bank h 0%N 9 sig d i v in
  let accepted := example_after example_input in
  let empty := example_after (disjoint_packet_case 9 4 [86; 0; 90; 1]) in
  let rejected := example_after (disjoint_packet_case 9 6 [86; 2; 106; 1; 120; 75]) in
  (initialized (example_memory example_input) 0%N 22%N example_input (fun _ => 203) /\
   initialized (example_memory overlap) 0%N 22%N overlap (fun _ => 203)) /\
  classifier_exit overlap = ExitFramingShort /\
  example_after overlap = example_memory overlap /\
  read accepted Caller.returned 2 0 = Some 120 /\
  read accepted Caller.returned 2 2 = None /\
  read accepted Caller.restored 2 0 = None /\
  read empty Caller.returned 0 0 = None /\
  write accepted Caller.returned 4 99 = None /\
  write empty Caller.returned 4 99 = None /\
  write accepted Caller.restored 9 99 = None /\
  write accepted Caller.restored 4 256 = None /\
  option_map (fun next => load next 4%N) (write empty Caller.restored 4 99) = Some (Some 99) /\
  option_map (fun next => map (load next) [4; 5; 7; 8; 20]%N)
    (write accepted Caller.restored 4 99) = Some (map Some [99; 75; 0; 203; 120]) /\
  option_map (fun next => map (load next) [4; 5; 7; 8; 20]%N)
    (write rejected Caller.restored 4 99) = Some (map Some [99; 0; 0; 203; 120]).
Proof. split; [exact example_initialized |]. vm_compute. repeat split; reflexivity. Qed.

(* Relate the [elaborated execution](packet_elaborated_execution.v) to the
   arena without assuming agreement of the guards or of the exit. *)
Import FirstSlice.HoldFast_HoldFast_FirstSlice.
Module E := PacketElaboratedExecution.
Module C := PacketSourceCorrespondence.
Module W := HoldFastWordReplay.
Module U := HoldFastUnsigned.
Local Abbreviation word := (holdfast_int 4).
Local Abbreviation size := holdfast_nat_to_usize.
Local Abbreviation len := (holdfast_Span_Length (holdfast_int 0)).
Local Abbreviation base_of := (holdfast_Span_Base (holdfast_int 0)).
Local Abbreviation rd := (holdfast_Span_CanRead (holdfast_int 0)).
Local Abbreviation wr := (holdfast_Span_CanWrite (holdfast_int 0)).

Definition decode {tag} (x : holdfast_int tag) := Z.to_nat (W.unsigned tag x).

Lemma digits w n :
  holdfast_bits_len (holdfast_nat_to_bits_lsb w n) = w /\
  ((Z.of_nat n < W.capacity w)%Z -> U.little (holdfast_nat_to_bits_lsb w n) = Z.of_nat n).
Proof.
  revert n. induction w as [|k IH]; intro n; cbn [holdfast_nat_to_bits_lsb holdfast_bits_len W.capacity U.little].
  - split; [reflexivity |lia].
  - destruct (IH (Nat.div2 n)) as [width value].
    split; [now rewrite width |]. intro bound.
    pose proof (Nat.div2_odd n) as parity.
    rewrite value by lia. destruct (Nat.odd n); cbn [U.digit Nat.b2n] in *; lia.
Qed.

Lemma literal tag i :
  (Z.of_nat i < W.capacity (holdfast_tag_bits tag))%Z ->
  decode (holdfast_mk_int tag (holdfast_nat_to_bits (holdfast_tag_bits tag) i)) = i.
Proof.
  intro bound. destruct (digits (holdfast_tag_bits tag) i) as [width value].
  unfold decode, W.unsigned, holdfast_mk_int, holdfast_nat_to_bits.
  cbn [holdfast_int_bits]. rewrite holdfast_bits_word_exact by now rewrite holdfast_bits_rev_length.
  change 0%Z with (U.little holdfast_bnil). rewrite <- U.rev_value.
  unfold holdfast_bits_rev. rewrite holdfast_bits_rev_acc_rev. cbn [holdfast_bits_rev_acc].
  now rewrite value, Nat2Z.id.
Qed.

Lemma index_value i : (N.of_nat i <= 2 ^ 36)%N -> decode (size i) = i.
Proof.
  intro bound. apply (literal 4).
  change (W.capacity (holdfast_tag_bits 4)) with 18446744073709551616%Z. lia.
Qed.

Lemma byte_value i : i < 256 -> decode (C.byte_literal i) = i.
Proof. intro bound. apply (literal 0). change (W.capacity (holdfast_tag_bits 0)) with 256%Z. lia. Qed.

Lemma xor_digit a b x y :
  Nat.lxor (2 * a + Nat.b2n x) (2 * b + Nat.b2n y) = 2 * Nat.lxor a b + Nat.b2n (xorb x y).
Proof.
  rewrite (Nat.div2_odd (Nat.lxor _ _)), <- Nat.bit0_odd, Nat.lxor_spec, !Nat.testbit_0_r.
  assert (shift : forall n, Nat.div2 n = Nat.shiftr n 1) by reflexivity.
  rewrite shift, Nat.shiftr_lxor, <- !shift.
  destruct x, y; cbn [Nat.b2n]; now rewrite ?Nat.div2_odd', ?Nat.add_0_r, ?Nat.div2_double.
Qed.

Lemma bits_xor x y : holdfast_bits_len x = holdfast_bits_len y ->
  forall a b, (0 <= a)%Z -> (0 <= b)%Z ->
  Z.to_nat (U.big (holdfast_bits_xor x y) (Z.of_nat (Nat.lxor (Z.to_nat a) (Z.to_nat b)))) =
  Nat.lxor (Z.to_nat (U.big x a)) (Z.to_nat (U.big y b)).
Proof.
  revert y. induction x as [|x xs IH]; intros [|y ys] width a b ha hb; try discriminate.
  - cbn [U.big holdfast_bits_xor]. now rewrite Nat2Z.id.
  - injection width as width. cbn [holdfast_bits_xor U.big].
    assert (digit : forall n d, (0 <= n)%Z ->
      Z.to_nat (2 * n + U.digit d) = 2 * Z.to_nat n + Nat.b2n d).
    { intros n [] nonnegative; cbn [U.digit Nat.b2n]; lia. }
    rewrite <- (IH ys width) by (unfold U.digit; destruct x, y; lia).
    rewrite !digit by assumption. rewrite xor_digit.
    destruct x, y; cbn [U.digit Nat.b2n holdfast_xorb holdfast_not xorb];
      f_equal; f_equal; lia.
Qed.

Lemma xor_value (a b : E.byte) :
  decode (holdfast_int_xor 0 a b) = Nat.lxor (decode a) (decode b).
Proof.
  unfold decode, W.unsigned. rewrite holdfast_int_xor_bits.
  refine (bits_xor _ _ _ 0%Z 0%Z _ _); try lia. now rewrite !holdfast_int_width.
Qed.

Lemma byte_bound (b : E.byte) : decode b < 256.
Proof. unfold decode. pose proof (W.range 0 b). change (W.capacity (holdfast_tag_bits 0)) with 256%Z in *. lia. Qed.

Lemma widened b : decode (holdfast_int_from 0 4 b) = decode b.
Proof. unfold decode. rewrite W.unsigned_from by (reflexivity || (cbn; lia)). reflexivity. Qed.

Lemma sum a b :
  (N.of_nat (decode a + decode b) <= 2 ^ 36)%N ->
  decode (holdfast_int_add 4 a b) = decode a + decode b.
Proof.
  unfold decode. intro bound. pose proof (W.range 4 a). pose proof (W.range 4 b).
  change (W.capacity (holdfast_tag_bits 4)) with 18446744073709551616%Z in *.
  rewrite W.sum; [|change (W.capacity (holdfast_tag_bits 4)) with 18446744073709551616%Z]; lia.
Qed.

Lemma difference a b : decode b <= decode a ->
  decode (holdfast_int_sub 4 a b) = decode a - decode b.
Proof.
  unfold decode. intro bound. pose proof (W.range 4 a). pose proof (W.range 4 b).
  pose proof (W.range 4 (holdfast_int_sub 4 a b)) as r. rewrite W.full_capacity in r.
  pose proof (W.sum_cases 4 b (holdfast_int_sub 4 a b)) as h.
  cbv zeta in h. rewrite holdfast_int_sub_add in h. lia.
Qed.

Lemma le_value a b : holdfast_int_le 4 a b = (decode a <=? decode b).
Proof.
  apply eq_true_iff_eq. rewrite W.le by reflexivity. rewrite Nat.leb_le.
  unfold decode. pose proof (W.range 4 a). pose proof (W.range 4 b). lia.
Qed.

Lemma lt_value a b : holdfast_int_lt 4 a b = (decode a <? decode b).
Proof.
  apply eq_true_iff_eq. rewrite W.lt by reflexivity. rewrite Nat.ltb_lt.
  unfold decode. pose proof (W.range 4 a). pose proof (W.range 4 b). lia.
Qed.

Lemma eq_value tag a b : holdfast_tag_signed tag = false ->
  holdfast_int_eq tag a b = (decode a =? decode b).
Proof.
  intro sign. apply eq_true_iff_eq. rewrite Nat.eqb_eq. split.
  - intro h. now apply holdfast_int_eq_true in h; subst.
  - unfold decode. intro h. apply holdfast_int_eq_of_eq, holdfast_int_le_antisym;
      apply (proj2 (W.le _ _ _ sign)); pose proof (W.range tag a); pose proof (W.range tag b); lia.
Qed.

Local Opaque decode size holdfast_int_le holdfast_int_lt holdfast_int_eq.

Definition extent (s : E.span) (layout : Layout.Span) :=
  decode (base_of s) = N.to_nat (Layout.logical_base layout) /\
  decode (len s) = N.to_nat (Layout.length layout).

Definition contents (s : E.span) n bytes :=
  forall i, i < n -> decode (C.read_byte s i) = bytes i.

Definition represents (dst pkt : E.span) inp before :=
  extent dst (pi_destination inp) /\ extent pkt (pi_packet inp) /\
  rd dst = true /\ wr dst = true /\ rd pkt = true /\
  contents dst (pi_dst_len inp) before /\ contents pkt (pi_pkt_len inp) (packet_byte inp).

Lemma disjoint dst pkt d p :
  extent dst d -> extent pkt p ->
  holdfast_Span_Disjoint (holdfast_int 0) dst pkt = Layout.disjoint_test d p.
Proof.
  intros [db dl] [pb pl]. unfold holdfast_Span_Disjoint, holdfast_extents_disjoint, Layout.disjoint_test.
  assert (zero : decode holdfast_usize_zero = 0) by reflexivity.
  rewrite !eq_value, !le_value, dl, pl, db, pb, zero by reflexivity.
  destruct (N.eqb_spec (Layout.length d) 0), (N.eqb_spec (Layout.length p) 0),
    (Nat.eqb_spec (N.to_nat (Layout.length d)) 0),
    (Nat.eqb_spec (N.to_nat (Layout.length p)) 0); cbn [orb]; try reflexivity; try lia.
  destruct (N.leb_spec0 (Layout.logical_base d) (Layout.logical_base p)),
    (Nat.leb_spec0 (N.to_nat (Layout.logical_base d)) (N.to_nat (Layout.logical_base p)));
    try lia; rewrite difference by lia; rewrite db, pb;
    apply eq_true_iff_eq; rewrite Nat.leb_le, N.leb_le; lia.
Qed.

Lemma neg_le a b : negb (a <=? b) = (b <? a).
Proof. apply eq_true_iff_eq. now rewrite negb_true_iff, Nat.leb_gt, Nat.ltb_lt. Qed.

Lemma frame dst pkt inp before :
  represents dst pkt inp before ->
  C.bad_framing dst pkt = negb (framing_ok inp).
Proof.
  intros [d [p rest]]. unfold C.bad_framing, framing_ok, pi_dst_len, pi_pkt_len.
  rewrite (disjoint _ _ _ _ d p), !lt_value, (proj2 d), (proj2 p), !index_value by lia.
  now rewrite !negb_andb, !neg_le.
Qed.

Lemma header pkt inp :
  contents pkt (pi_pkt_len inp) (packet_byte inp) -> 4 <= pi_pkt_len inp ->
  C.bad_header pkt = negb (header_ok inp).
Proof.
  intros bytes enough. unfold C.bad_header, holdfast_int_ne, header_ok.
  rewrite !eq_value by reflexivity. rewrite !bytes, !byte_value by lia.
  now rewrite negb_involutive.
Qed.

Lemma payload pkt inp :
  contents pkt (pi_pkt_len inp) (packet_byte inp) -> 4 <= pi_pkt_len inp ->
  decode (C.payload_length pkt) = pi_raw_len inp.
Proof. intros bytes enough. unfold C.payload_length, pi_raw_len. rewrite widened. apply bytes. lia. Qed.

Lemma length_check dst pkt inp before :
  represents dst pkt inp before -> 4 <= pi_pkt_len inp ->
  C.bad_length dst pkt = negb (length_ok inp).
Proof.
  intros [d [p [_ [_ [_ [_ bytes]]]]]] enough. pose proof (payload _ _ bytes enough) as count.
  pose proof (byte_bound (C.read_byte pkt 1)) as raw.
  unfold C.bad_length, length_ok, pi_dst_len, pi_pkt_len.
  assert (gt : forall a b, holdfast_int_gt 4 a b = holdfast_int_lt 4 b a) by reflexivity.
  rewrite !gt, !lt_value. rewrite sum by
    (rewrite index_value, count by lia; unfold pi_raw_len; rewrite <- bytes by lia; lia).
  rewrite !index_value, count, (proj2 d), (proj2 p) by lia.
  now rewrite !negb_andb, !neg_le.
Qed.

Fixpoint checksum (inp : PacketInput) k :=
  match k with
  | 0 => Nat.lxor 90 (pi_raw_len inp)
  | S i => if i <? pi_raw_len inp then Nat.lxor (checksum inp i) (packet_byte inp (4 + i))
           else checksum inp i
  end.

Lemma checksum_value pkt inp :
  contents pkt (pi_pkt_len inp) (packet_byte inp) ->
  4 + pi_raw_len inp <= pi_pkt_len inp ->
  forall k, k <= 4 -> decode (C.prefix_checksum pkt (C.payload_length pkt) k) = checksum inp k.
Proof.
  intros bytes bound k. pose proof (payload _ _ bytes (ltac:(lia))) as count.
  induction k as [|k IH]; intro limit; cbn [C.prefix_checksum checksum].
  - rewrite xor_value, byte_value, bytes by lia. reflexivity.
  - rewrite lt_value, index_value, count by lia. destruct (Nat.ltb_spec0 k (pi_raw_len inp)).
    + now rewrite xor_value, IH, bytes by lia.
    + apply IH. lia.
Qed.

Definition observe (result : C.packet_exit) :=
  match result with
  | C.FramingShort => ExitFramingShort
  | C.BadMagicOrFlags => ExitBadMagicOrFlags
  | C.LengthOutOfBounds => ExitLengthOutOfBounds
  | C.ChecksumRejected => ExitChecksumRejected
  | C.Accepted n => ExitAccepted (decode n)
  end.

Theorem span_classifier dst pkt inp before :
  represents dst pkt inp before -> observe (C.classify dst pkt) = classifier_exit inp.
Proof.
  intro rep. destruct (rep) as [_ [_ [_ [_ [_ [_ bytes]]]]]].
  unfold C.classify, classifier_exit. rewrite (frame _ _ _ _ rep).
  destruct (framing_ok inp) eqn:framed; [|reflexivity].
  unfold framing_ok in framed. rewrite !andb_true_iff, !Nat.leb_le in framed.
  assert (enough : 4 <= pi_pkt_len inp) by tauto.
  rewrite (header _ _ bytes enough), (length_check _ _ _ _ rep enough).
  destruct (header_ok inp); [|reflexivity]. destruct (length_ok inp) eqn:fits; [|reflexivity].
  unfold length_ok in fits. rewrite !andb_true_iff, !Nat.leb_le in fits.
  unfold C.bad_checksum, holdfast_int_ne.
  rewrite eq_value by reflexivity.
  rewrite (checksum_value _ _ bytes ltac:(tauto) 4 ltac:(lia)), bytes by lia.
  change (checksum inp 4) with (reference_checksum inp).
  unfold checksum_ok, pi_expected_checksum.
  destruct (reference_checksum inp =? packet_byte inp 2); [|reflexivity].
  cbn [negb holdfast_not observe]. now rewrite (payload _ _ bytes enough).
Qed.

Definition cleared dst := E.scrub canonical_scrub dst.
Definition copied dst pkt n := E.copy_bytes canonical_copy (cleared dst) pkt n.

Lemma destination_shape dst pkt :
  E.source_destination dst pkt =
    match C.classify dst pkt with
    | C.FramingShort => dst
    | C.Accepted n => copied dst pkt n
    | _ => cleared dst
    end /\
  match C.classify dst pkt with
  | C.Accepted n =>
      E.source_result dst pkt = E.return_view canonical_view (E.source_destination dst pkt) pkt n
  | _ => True
  end.
Proof.
  pose proof (E.canonical_execution dst pkt) as run.
  change ((if C.bad_framing dst pkt then Some (inl (holdfast_d1_ValidationError_FramingShort tt), dst)
           else if C.bad_header pkt then Some (inl (holdfast_d2_ValidationError_BadMagicOrFlags tt), cleared dst)
           else if C.bad_length dst pkt then Some (inl (holdfast_d3_ValidationError_LengthOutOfBounds tt), cleared dst)
           else if C.bad_checksum pkt then Some (inl (holdfast_d4_ValidationError_ChecksumRejected tt), cleared dst)
           else Some (E.return_view canonical_view (copied dst pkt (C.payload_length pkt)) pkt (C.payload_length pkt),
                      copied dst pkt (C.payload_length pkt))) =
          Some (E.source_result dst pkt, E.source_destination dst pkt)) in run.
  unfold C.classify. destruct (C.bad_framing dst pkt); [|destruct (C.bad_header pkt);
    [|destruct (C.bad_length dst pkt); [|destruct (C.bad_checksum pkt)]]];
    injection run as result dest; rewrite <- dest; split; auto.
Qed.

Lemma read_cleared dst i :
  (N.of_nat i <= 2 ^ 36)%N ->
  decode (C.read_byte (cleared dst) i) = if i <? 8 then 0 else decode (C.read_byte dst i).
Proof.
  intro bound.
  change (C.read_byte (cleared dst) i) with
    (if holdfast_in_extent (size i) (size 0) (size 8) then C.byte_literal 0 else C.read_byte dst i).
  unfold holdfast_in_extent. change (holdfast_extent_end (size 0) (size 8)) with (size 8).
  rewrite le_value, lt_value, !index_value by lia.
  destruct (i <? 8); [apply byte_value; lia |reflexivity].
Qed.

Lemma read_copied dst pkt n i :
  (N.of_nat i <= 2 ^ 36)%N -> decode n <= 4 ->
  decode (C.read_byte (copied dst pkt n) i) =
    if i <? 4 + decode n then decode (C.read_byte pkt i)
    else if i <? 8 then 0 else decode (C.read_byte dst i).
Proof.
  intros bound limit.
  change (C.read_byte (copied dst pkt n) i) with
    (if holdfast_in_extent (size i) (size 4) n
    then holdfast_Span_Read E.byte pkt
      (holdfast_int_add 4 (size 4) (holdfast_int_add 4 holdfast_usize_zero (holdfast_int_sub 4 (size i) (size 4))))
    else if holdfast_int_eq 4 (size i) (size 3) then C.read_byte pkt 3
    else if holdfast_int_eq 4 (size i) (size 2) then C.read_byte pkt 2
    else if holdfast_int_eq 4 (size i) (size 1) then C.read_byte pkt 1
    else if holdfast_int_eq 4 (size i) (size 0) then C.read_byte pkt 0
    else C.read_byte (cleared dst) i).
  rewrite holdfast_int_usize_zero_left, holdfast_int_sub_add.
  unfold holdfast_in_extent. change (holdfast_extent_end (size 4) n) with (holdfast_int_add 4 (size 4) n).
  rewrite le_value, lt_value, !eq_value by reflexivity.
  rewrite sum by (rewrite index_value by lia; lia).
  rewrite !index_value by lia.
  destruct i as [|[|[|[|i]]]]; try reflexivity.
  change (decode (if (4 + i <? 4 + decode n) then C.read_byte pkt (4 + i)
                  else C.read_byte (cleared dst) (4 + i)) =
          if 4 + i <? 4 + decode n then decode (C.read_byte pkt (4 + i))
          else if 4 + i <? 8 then 0 else decode (C.read_byte dst (4 + i))).
  destruct (4 + i <? 4 + decode n); [reflexivity |now apply read_cleared].
Qed.

Lemma refused_bytes m inp before i :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  is_protocol_error (classifier_exit inp) = true ->
  destination_byte_after_execution (eval_authored_core m inp) inp before i =
    if i <? 8 then 0 else before i.
Proof.
  intros canonical refused.
  destruct (authored_core_protocol_error_scrub_extent m inp before canonical refused) as [_ bytes].
  destruct (authored_core_protocol_error_scrubs_work_area m inp canonical refused) as [_ no_copy].
  unfold destination_byte_after_execution, es_payload_copied in *.
  destruct (es_copy (eval_authored_core m inp)); [discriminate |apply bytes].
Qed.

Lemma destination_contents m dst pkt inp before :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  represents dst pkt inp before -> (Layout.length (pi_destination inp) <= 2 ^ 36)%N ->
  contents (E.source_destination dst pkt) (pi_dst_len inp)
    (destination_byte_after_execution (eval_authored_core m inp) inp before).
Proof.
  intros canonical rep limit i inside.
  destruct (rep) as [_ [_ [_ [_ [_ [initial bytes]]]]]].
  assert (small : (N.of_nat i <= 2 ^ 36)%N) by (unfold pi_dst_len in inside; lia).
  pose proof (span_classifier _ _ _ _ rep) as exit.
  rewrite (proj1 (destination_shape dst pkt)).
  destruct (C.classify dst pkt) as [| | | |n]; cbn [observe] in exit; symmetry in exit.
  2-4: rewrite read_cleared, initial, refused_bytes by (try assumption; now rewrite exit); reflexivity.
  - rewrite <- authored_core_proof_erasure_preserves_semantics, canonical, eval_canonical_cases.
    unfold classifier_exit in exit.
    destruct (framing_ok inp); [destruct (header_ok inp), (length_ok inp), (checksum_ok inp);
      discriminate |exact (initial i inside)].
  - destruct (authored_core_accepted_destination_matches_reference m inp (decode n) before canonical exit)
      as [_ [bound [packet [_ accepted]]]].
    rewrite read_copied, accepted, initial by assumption. unfold reference_accepted_destination_byte.
    destruct (Nat.ltb_spec0 i (4 + decode n)); [apply bytes; lia |reflexivity].
Qed.

Lemma post_represents m dst pkt inp before :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  represents dst pkt inp before -> (Layout.length (pi_destination inp) <= 2 ^ 36)%N ->
  represents (E.source_destination dst pkt) pkt inp
    (destination_byte_after_execution (eval_authored_core m inp) inp before).
Proof.
  intros canonical rep limit.
  pose proof (destination_contents m dst pkt inp before canonical rep limit) as post.
  destruct rep as [d [p [dr [dw [pr [initial bytes]]]]]].
  pose proof (C.destination_metadata_preserved dst pkt) as metadata.
  unfold C.descriptor_metadata in metadata. injection metadata as base length tag read write.
  unfold represents, extent, E.source_destination, holdfast_Span_CanRead, holdfast_Span_CanWrite.
  rewrite base, length, read, write, tag.
  exact (conj d (conj p (conj dr (conj dw (conj pr (conj post bytes)))))).
Qed.

(* The backing projection checks every readable byte, including the
   destination suffix. Bounds refer to the same arena used by
   [foreign entry](../../docs/language/first-release.md#foreign-entry). *)
Definition backed {B : Bank} (h : memory B) arena capacity layout (s : E.span) :=
  Layout.represents capacity layout /\ extent s layout /\ rd s = true /\
  forall i, i < decode (len s) ->
    let a := at_offset (start arena layout) i in
    a = at_offset (arena + N.of_nat (decode (base_of s)))%N i /\
    (arena <= a < arena + capacity)%N /\ (a < 2 ^ 36)%N /\
    load h a = Some (decode (C.read_byte s i)).

Lemma backing_projection {B : Bank} (h : memory B) arena capacity layout s bytes :
  (arena + capacity <= 2 ^ 36)%N -> Layout.represents capacity layout ->
  extent s layout -> rd s = true -> contents s (N.to_nat (Layout.length layout)) bytes ->
  (forall i, i < N.to_nat (Layout.length layout) ->
    load h (at_offset (start arena layout) i) = Some (bytes i)) ->
  backed h arena capacity layout s.
Proof.
  intros bound fits ext read bytes_match initial.
  split; [exact fits |]. split; [exact ext |]. split; [exact read |].
  destruct ext as [base length]. intros i inside a. rewrite length in inside.
  destruct (Layout.represented_backing_byte arena capacity layout (N.of_nat i) fits bound ltac:(lia))
    as [address [region safe]].
  rewrite base, N2Nat.id, bytes_match by assumption.
  exact (conj address (conj region (conj safe (initial i inside)))).
Qed.

Definition returned_layout (s : Layout.Span) (count : nat) :=
  Layout.span (Layout.cursor s + 4) (Layout.logical_base s + 4) (N.of_nat count).

Definition payload_view dst n :=
  holdfast_Span_ReadOnly E.byte (holdfast_Span_Slice E.byte dst (size 4) n).

Lemma view_backing {B : Bank} (h : memory B) arena capacity layout dst n :
  (arena + capacity <= 2 ^ 36)%N -> backed h arena capacity layout dst ->
  4 + decode n <= decode (len dst) ->
  backed h arena capacity (returned_layout layout (decode n)) (payload_view dst n) /\
  wr (payload_view dst n) = false /\
  forall i, i < decode n ->
    decode (C.read_byte (payload_view dst n) i) = decode (C.read_byte dst (4 + i)).
Proof.
  intros bound [[same fits] [[base length] [read bytes]]] enough.
  assert (reads : forall i, i < decode n ->
    decode (C.read_byte (payload_view dst n) i) = decode (C.read_byte dst (4 + i))).
  { intros i inside.
    assert (index : holdfast_int_add 4 (size 4) (size i) = size (4 + i)).
    { apply holdfast_int_eq_true. rewrite eq_value by reflexivity.
      rewrite sum by (rewrite !index_value by lia; lia). rewrite !index_value by lia. apply Nat.eqb_refl. }
    change (decode (holdfast_Span_Read E.byte dst (holdfast_int_add 4 (size 4) (size i))) =
      decode (C.read_byte dst (4 + i))). now rewrite index. }
  split; [|now split].
  apply (backing_projection _ _ _ _ _ (fun i => decode (C.read_byte dst (4 + i)))).
  - exact bound.
  - unfold returned_layout, Layout.represents. cbn [Layout.cursor Layout.logical_base Layout.length]. split; lia.
  - split.
    + change (decode (holdfast_int_add 4 (base_of dst) (size 4)) =
              N.to_nat (Layout.logical_base layout + 4)).
      rewrite sum by (rewrite base, index_value by lia; lia). rewrite base, index_value by lia. lia.
    + change (decode n = N.to_nat (N.of_nat (decode n))). now rewrite Nat2N.id.
  - exact read.
  - unfold returned_layout. cbn [Layout.length]. now rewrite Nat2N.id.
  - intros i inside. unfold returned_layout in *. cbn [Layout.cursor Layout.length] in *.
    rewrite Nat2N.id in inside. destruct (bytes (4 + i) ltac:(lia)) as [_ [_ [_ data]]].
    rewrite <- data.
    unfold start, at_offset. cbn [Layout.cursor]. f_equal. lia.
Qed.

(* Tie the [caller's loan](packet_caller.v) to the actual returned span.
   Even an empty view must be closed before the owner can write. *)
Definition access {B : Bank} (after : memory B) arena capacity inp (result : E.result) :=
  let base := start arena (pi_destination inp) in
  match result with
  | inl _ => reuse after arena inp Caller.restored
  | inr (n, view) =>
      backed after arena capacity (returned_layout (pi_destination inp) (decode n)) view /\
      wr view = false /\
      (forall sig i,
        read_view after base sig Caller.returned (VReturnedView 2 1) (decode (len view)) i =
          (if i <? decode (len view) then Some (decode (C.read_byte view i)) else None) /\
        read_view after base sig Caller.restored (VReturnedView 2 1) (decode (len view)) i = None) /\
      (forall sig i v, owner_write after base (pi_dst_len inp) sig Caller.returned i v = None) /\
      (forall sig slot,
        eval_cmd sig slot Caller.returned (CCloseLoan 2) =
          Some (VUnit, ExitNormal, slot, Caller.restored, eff_empty) /\
        eval_cmd sig slot Caller.restored (CCloseLoan 2) = None) /\
      reuse after arena inp Caller.restored
  end.

Lemma caller_access m {B : Bank} (after : memory B) arena capacity inp dst pkt before :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  (arena + capacity <= 2 ^ 36)%N ->
  represents dst pkt inp before ->
  backed after arena capacity (pi_destination inp) (E.source_destination dst pkt) ->
  contents (E.source_destination dst pkt) (pi_dst_len inp)
    (destination_byte_after_execution (eval_authored_core m inp) inp before) ->
  resume after arena inp -> access after arena capacity inp (E.source_result dst pkt).
Proof.
  intros canonical bound rep backed_dst bytes actions.
  destruct (rep) as [_ [_ [dr [dw [pr _]]]]].
  pose proof (C.validator_exit_matches_classifier dst pkt dr dw pr) as verdict.
  change (C.observe (E.source_result dst pkt) = C.classify dst pkt) in verdict.
  pose proof (span_classifier _ _ _ _ rep) as exit.
  pose proof (proj2 (destination_shape dst pkt)) as shape.
  rewrite <- verdict in exit, shape.
  unfold resume in actions. rewrite <- exit in actions.
  destruct (E.source_result dst pkt) as [[[] | [[] | [[] | []]]] | [n view]]; try exact actions.
  cbn [C.observe observe] in exit. symmetry in exit.
  change (inr (n, view) = (@inr holdfast_d0_ValidationError holdfast_d5_ValidatedPacket
    (n, payload_view (E.source_destination dst pkt) n))) in shape. injection shape as same. subst view.
  destruct (authored_core_accepted_destination_matches_reference m inp (decode n) before canonical exit)
      as [_ [_ [_ [enough accepted]]]].
  destruct (backed_dst) as [_ [[_ length] _]].
  destruct (view_backing _ _ _ _ _ n bound backed_dst ltac:(unfold pi_dst_len in enough; lia))
    as [backing_view [readonly reads]].
  destruct actions as [read rest].
  split; [exact backing_view |]. split; [exact readonly |]. split; [|exact rest].
  intros sig i. specialize (read sig i).
  change (len (payload_view (E.source_destination dst pkt) n)) with n.
  destruct (Nat.ltb_spec0 i (decode n)); [|exact read].
  rewrite reads, bytes, accepted by lia.
  unfold reference_accepted_destination_byte.
  now rewrite (proj2 (Nat.ltb_lt (4 + i) (4 + decode n)) ltac:(lia)).
Qed.

Definition execution_resources m (execute : E.span -> E.span -> option (E.result * E.span)) :=
  forall (B : Bank) (h : memory B) arena capacity inp before dst pkt,
  (arena + capacity <= 2 ^ 36)%N ->
  initialized h arena capacity inp before -> represents dst pkt inp before ->
  let st := eval_authored_core m inp in
  let after := apply_writes h (start arena (pi_destination inp)) st inp in
  match execute dst pkt with
  | None => False
  | Some (result, post) =>
      observe (C.observe result) = classifier_exit inp /\
      preserves h after arena inp before st /\
      backed after arena capacity (pi_destination inp) post /\ wr post = true /\
      backed after arena capacity (pi_packet inp) pkt /\
      access after arena capacity inp result
  end.

Theorem span_resources m execute :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  (forall dst pkt, execute dst pkt = Some (E.source_result dst pkt, E.source_destination dst pkt)) ->
  execution_resources m execute.
Proof.
  intros canonical run B h arena capacity inp before dst pkt bound entry rep.
  rewrite run.
  destruct (resource_restoration m canonical B h arena capacity inp before entry) as [kept [_ actions]].
  destruct (entry) as [d [p _]]. destruct (d) as [_ fits].
  assert (limit : (Layout.length (pi_destination inp) <= 2 ^ 36)%N) by lia.
  destruct (post_represents m dst pkt inp before canonical rep limit)
    as [dest [packet [read [write [shared [bytes input]]]]]].
  assert (backing_dst : backed
    (apply_writes h (start arena (pi_destination inp)) (eval_authored_core m inp) inp)
    arena capacity (pi_destination inp) (E.source_destination dst pkt)).
  { apply (backing_projection _ _ _ _ _ _ bound d dest read bytes).
    intros i hi. exact (proj2 (proj1 kept i hi)). }
  split.
  - destruct (rep) as [_ [_ [dr [dw [pr _]]]]].
    unfold E.source_result. rewrite (C.validator_exit_matches_classifier dst pkt dr dw pr).
    exact (span_classifier _ _ _ _ rep).
  - split; [exact kept |]. split; [exact backing_dst |]. split; [exact write |].
    split.
    + exact (backing_projection _ _ _ _ _ _ bound p packet shared input (proj1 (proj2 (proj2 kept)))).
    + exact (caller_access m _ _ _ _ _ _ _ canonical bound rep backing_dst bytes actions).
Qed.

Definition example_destination :=
  holdfast_Span_Fill E.byte (holdfast_Span_AllocZeroed E.byte (size 0) (size 9))
    (size 0) (size 9) (C.byte_literal 203).

Definition example_packet origin :=
  holdfast_Span_ReadOnly E.byte
    (fold_left (fun s i => holdfast_Span_Write E.byte s (size i)
        (C.byte_literal (packet_byte example_input i))) (seq 0 6)
      (holdfast_Span_AllocZeroed E.byte (size origin) (size 6))).

Lemma example_representation :
  represents example_destination (example_packet 16) example_input (fun _ => 203).
Proof.
  split; [split; reflexivity |]. split; [split; reflexivity |].
  split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  split; intros i hi.
  - change (i < 9) in hi. do 9 (destruct i as [|i]; [vm_compute; reflexivity |]). lia.
  - change (i < 6) in hi. do 6 (destruct i as [|i]; [vm_compute; reflexivity |]). lia.
Qed.

Theorem span_controls :
  let dst := example_destination in
  let pkt := example_packet 16 in
  let initial := fun _ => 203 in
  let span_readonly := holdfast_Span_ReadOnly E.byte dst in
  let missing : memory example_bank :=
    fun a => if N.eqb a 21 then None else example_memory example_input a in
  (initialized (example_memory example_input) 0%N 22%N example_input initial /\
   represents dst pkt example_input initial) /\
  ~ initialized missing 0%N 22%N example_input initial /\
  ~ represents dst (example_packet 15) example_input initial /\
  ~ represents span_readonly pkt example_input initial /\
  ~ represents dst (holdfast_Span_Write E.byte pkt (size 5) (C.byte_literal 74)) example_input initial /\
  observe (C.observe (E.source_result dst pkt)) = ExitAccepted 2 /\
  decode (C.read_byte (E.source_destination dst pkt) 8) = 203 /\
  match E.source_result dst pkt with
  | inl _ => False
  | inr (_, view) =>
      decode (base_of view) = 4 /\ decode (len view) = 2 /\ wr view = false /\
      decode (C.read_byte view 0) = 120 /\ decode (C.read_byte view 1) = 75
  end.
Proof.
  cbv zeta. split; [exact (conj (proj1 example_initialized) example_representation) |].
  split; [intros [_ [_ [_ bytes]]]; destruct (bytes 5 (ltac:(vm_compute; lia))) as [bad _]; discriminate |].
  split; [intros [_ [[bad _] _]]; vm_compute in bad; discriminate |].
  split; [intros [_ [_ [_ [bad _]]]]; discriminate |].
  split.
  - intros [_ [_ [_ [_ [_ [_ bytes]]]]]].
    specialize (bytes 5 (ltac:(vm_compute; lia))). vm_compute in bytes. discriminate.
  - vm_compute. repeat split; reflexivity.
Qed.

End PacketResources.
