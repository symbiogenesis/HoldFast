(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Bool.Bool.
From compcert.lib Require Import Integers.
From compcert.common Require Import AST Memory Values.
Require Import packet_authored_core packet_resources PacketAuthoredBinding PacketClight.
Import PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding FirstSlice.HoldFast_HoldFast_FirstSlice.
Module R := PacketResources.
Local Open Scope nat_scope.

(* The arena is a single block in the caller's compartment. Its base and
   span cursors are offsets within that block. The [source bank](../rocq/packet_resources.v)
   distinguishes initialized octets from unreadable or undefined values. *)
Section Arena.
Context (b : block) (cp : compartment).

Definition read_byte (h : mem) (a : N) :=
  match Mem.load Mint8unsigned h b (Z.of_N a) cp with
  | Some (Vint x) => Some (Z.to_nat (Int.unsigned x))
  | _ => None
  end.

Definition writable_byte h a := Mem.valid_access h Mint8unsigned b (Z.of_N a) Writable cp.
Definition store_byte h a v := Mem.store Mint8unsigned h b (Z.of_N a) (Vint (Int.repr (Z.of_nat v))) cp.

(* The abstract write is total. Prove that the failure branch is unreachable
   at every write in the validator's two prefixes. *)
Definition put_byte h a v :=
  match store_byte h a v with Some next => next | None => h end.

Lemma store_success h a v :
  writable_byte h a -> store_byte h a v = Some (put_byte h a v).
Proof.
  intro valid. unfold put_byte, store_byte.
  destruct (Mem.valid_access_store _ _ _ _ _ (Vint (Int.repr (Z.of_nat v))) valid) as [next ok].
  now rewrite ok.
Qed.

Lemma read_exact h a v :
  read_byte h a = Some v ->
  Mem.load Mint8unsigned h b (Z.of_N a) cp = Some (Vint (Int.repr (Z.of_nat v))).
Proof.
  unfold read_byte. destruct (Mem.load _ _ _ _ _) as [[|x| | | | |] |]; try discriminate.
  intro eq. injection eq as <-. rewrite Z2Nat.id, Int.repr_unsigned; [reflexivity |].
  exact (proj1 (Int.unsigned_range x)).
Qed.

Definition bank : R.Bank.
Proof.
  refine {| R.memory := mem; R.load := read_byte; R.writable := writable_byte; R.put := put_byte |}.
  intros h a v access byte.
  pose proof (store_success h a v access) as stored. unfold store_byte in stored.
  split.
  - unfold read_byte. rewrite (Mem.load_store_same _ _ _ _ _ _ _ stored).
    change (Some (Z.to_nat (Int.unsigned (Int.zero_ext 8 (Int.repr (Z.of_nat v))))) = Some v).
    rewrite Int.zero_ext_mod by (change Int.zwordsize with 32%Z; lia).
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295%Z; lia).
    change (two_p 8) with 256%Z. now rewrite Z.mod_small, Nat2Z.id by lia.
  - split.
    + intros q ne. unfold read_byte.
      rewrite (Mem.load_store_other _ _ _ _ _ _ _ stored); [reflexivity |].
      change (size_chunk Mint8unsigned) with 1%Z. lia.
    + intros q granted. exact (Mem.store_valid_access_1 _ _ _ _ _ _ _ stored _ _ _ _ _ granted).
Defined.

Fixpoint stores h base (value : nat -> nat) n : option mem :=
  match n with
  | 0 => Some h
  | S i =>
      match stores h base value i with
      | Some m => store_byte m (R.at_offset base i) (value i)
      | None => None
      end
  end.

Definition framed h after base n :=
  forall chunk other ofs reader,
    other <> b \/ (ofs + size_chunk chunk <= Z.of_N base)%Z \/
    (Z.of_N base + Z.of_nat n <= ofs)%Z ->
    Mem.load chunk after other ofs reader = Mem.load chunk h other ofs reader.

Definition prefix_ready h base (value : nat -> nat) n :=
  forall i, i < n -> writable_byte h (R.at_offset base i) /\ value i < 256.

Lemma store_prefix h base value n :
  prefix_ready h base value n ->
  let after := @R.prefix bank h base value n in
  stores h base value n = Some after /\ framed h after base n /\
  forall q, writable_byte h q -> writable_byte after q.
Proof.
  induction n as [|n IH]; intro valid; cbn [R.prefix stores].
  - split; [reflexivity |]. split; [intros chunk other ofs reader _; reflexivity | auto].
  - destruct (IH (fun i hi => valid i (Nat.lt_trans _ _ _ hi (Nat.lt_succ_diag_r n))))
      as [previous [frame stable]].
    rewrite previous.
    pose proof (store_success _ _ (value n) (stable _ (proj1 (valid n (Nat.lt_succ_diag_r n))))) as stored.
    split; [apply stored |]. unfold store_byte in stored.
    split.
    + intros chunk other ofs reader disjoint.
      rewrite (Mem.load_store_other _ _ _ _ _ _ _ stored).
      * apply frame. destruct disjoint as [ne | outside]; [now left | right; lia].
      * destruct disjoint as [ne | outside]; [now left |].
        right. unfold R.at_offset. change (size_chunk Mint8unsigned) with 1%Z. lia.
    + intros q granted. exact (Mem.store_valid_access_1 _ _ _ _ _ _ _ stored _ _ _ _ _ (stable q granted)).
Qed.

Lemma scrub_extent h arena capacity inp before :
  @R.initialized bank h arena capacity inp before ->
  let st := eval_authored_core extracted_model inp in
  R.scrub_count st <= pi_dst_len inp /\
  prefix_ready h (R.start arena (pi_destination inp)) (fun _ => 0) (R.scrub_count st).
Proof.
  intros [_ [_ [dst _]]] st.
  assert (fits : R.scrub_count st <= pi_dst_len inp).
  { unfold st. rewrite (proj1 (R.write_extents extracted_model inp before binding_erasure_canonical)).
    destruct (framing_ok inp) eqn:framed; [|lia].
    unfold framing_ok in framed. rewrite !andb_true_iff, !Nat.leb_le in framed. tauto. }
  split; [exact fits |]. intros i hi. split; [exact (proj1 (dst i ltac:(lia))) |lia].
Qed.

(* Replay the [erased validator](packet_source_core.py) on the
   concrete arena. The store sequence describes the modeled writes. Its
   execution by the compiler's typed builtins is a separate obligation. *)
Theorem packet_memory h arena capacity inp before dst pkt :
  (arena + capacity <= 2 ^ 36)%N ->
  @R.initialized bank h arena capacity inp before -> R.represents dst pkt inp before ->
  let st := eval_authored_core extracted_model inp in
  let base := R.start arena (pi_destination inp) in
  exists cleared after result post,
    stores h base (fun _ => 0) (R.scrub_count st) = Some cleared /\
    stores cleared base (packet_byte inp) (R.copy_count st inp) = Some after /\
    framed h after base (R.scrub_count st) /\
    erased_run dst pkt = Some (result, post) /\
    R.observe (R.C.observe result) = classifier_exit inp /\
    @R.preserves bank h after arena inp before st /\
    @R.backed bank after arena capacity (pi_destination inp) post /\
    holdfast_Span_CanWrite R.E.byte post = true /\
    @R.backed bank after arena capacity (pi_packet inp) pkt /\
    @R.access bank after arena capacity inp result.
Proof.
  intros bound entry rep st base.
  pose proof (binding_erased_resources bank h arena capacity inp before dst pkt bound entry rep) as resources.
  destruct (erased_run dst pkt) as [[result post] |] eqn:run; [|exact (False_rect _ resources)].
  destruct (R.write_extents extracted_model inp before binding_erasure_canonical)
    as [_ [count [limit _]]]. fold st in count, limit.
  destruct (scrub_extent _ _ _ _ _ entry) as [fits valid]. fold st in fits, valid.
  destruct (store_prefix h base (fun _ => 0) (R.scrub_count st) valid)
    as [scrub [untouched stable]].
  destruct entry as [_ [_ [destination packet]]].
  destruct (store_prefix (@R.prefix bank h base (fun _ => 0) (R.scrub_count st))
    base (packet_byte inp) (R.copy_count st inp)) as [copied [other _]].
  { intros i hi. split.
    - apply stable. exact (proj1 (destination i ltac:(lia))).
    - exact (proj2 (packet i ltac:(lia))). }
  do 2 eexists. exists result, post.
  split; [exact scrub |]. split; [exact copied |].
  split.
  - intros chunk obj ofs reader apart. rewrite other; [now apply untouched |].
    destruct apart as [ne | disjoint]; [now left |right; lia].
  - split; [reflexivity |exact resources].
Qed.

(* The checksum executes after the scrub. Recover the packet projection
   required by [checksum_read](packet_clight.py) from the
   initialized, separated spans across the successful stores. *)
Theorem checksum_memory h arena capacity inp before i :
  (arena + capacity <= 2 ^ 36)%N ->
  @R.initialized bank h arena capacity inp before ->
  framing_ok inp = true -> evaluate_length extracted_length inp = true ->
  (i <? pi_raw_len inp) = true -> pi_pkt_len inp <= List.length (pi_packet_bytes inp) ->
  exists cleared displacement text cursor index,
    stores h (R.start arena (pi_destination inp)) (fun _ => 0) 8 = Some cleared /\
    read_offset text cursor index (N.to_nat (Layout.cursor (pi_packet inp))) (4 + i) displacement /\
    (Z.of_N arena + Int64.signed displacement =
      Z.of_N (arena + Layout.logical_base (pi_packet inp) + N.of_nat (4 + i)))%Z /\
    Mem.load Mint8unsigned cleared b (Z.of_N arena + Int64.signed displacement) cp =
      Some (Vint (Int.repr (Z.of_nat (packet_byte inp (4 + i))))).
Proof.
  intros bound entry ok valid selected present.
  pose proof (R.arena_preservation extracted_model _ _ _ _ _ binding_erasure_canonical entry) as kept.
  destruct kept as [_ [_ [_ [apart _]]]].
  destruct (scrub_extent _ _ _ _ _ entry) as [fits ready].
  rewrite (proj1 (R.write_extents extracted_model inp before binding_erasure_canonical)), ok in fits, ready.
  destruct entry as [_ [layout [_ packet]]].
  set (base := R.start arena (pi_destination inp)).
  destruct (store_prefix h base (fun _ => 0) 8 ready) as [stored _].
  destruct (@R.prefix_law bank h base (fun _ => 0) 8 ready) as [_ [outside _]].
  destruct (checksum_read inp i arena capacity valid selected layout bound present
    (fun j hj => proj2 (packet j hj))) as [_ [_ [_ [d [offset [address [_ read]]]]]]].
  eexists. exists d. do 3 eexists. split; [exact stored |]. split; [exact offset |].
  split; [exact address |]. apply read. intros j hj.
  rewrite <- (proj1 layout). apply read_exact.
  change (@R.load bank (@R.prefix bank h base (fun _ => 0) 8)
    (R.at_offset (R.start arena (pi_packet inp)) j) = Some (packet_byte inp j)).
  rewrite outside; [exact (proj1 (packet j hj)) |].
  intros k hk. apply apart; assumption || lia.
Qed.

(* A fresh allocation contains no initialized bytes.
   Write the [span fixture](../rocq/packet_resources.v#example_input) in order and withhold just its
   last payload byte in the refusal case. *)
Definition example_octet i :=
  if i <? 16 then 203 else packet_byte R.example_input (i - 16).

Theorem memory_controls initial fresh :
  Mem.alloc initial cp 0 22 = (fresh, b) ->
  let ready h := @R.initialized bank h 0%N 22%N R.example_input (fun _ => 203) in
  exists partial complete,
    stores fresh 0%N example_octet 21 = Some partial /\ ~ ready partial /\
    stores fresh 0%N example_octet 22 = Some complete /\ ready complete /\
    R.represents R.example_destination (R.example_packet 16) R.example_input (fun _ => 203).
Proof.
  intros allocated ready.
  destruct (proj1 R.example_initialized) as [dst [pkt [_ bytes]]].
  assert (valid : prefix_ready fresh 0%N example_octet 22).
  { intros i hi. split.
    - apply Mem.valid_access_freeable_any.
      apply (Mem.valid_access_alloc_same _ _ _ _ _ _ allocated).
      + lia.
      + unfold R.at_offset. change (size_chunk Mint8unsigned) with 1%Z. lia.
      + apply Z.divide_1_l.
    - unfold example_octet. destruct (Nat.ltb_spec0 i 16); [lia |].
      exact (proj2 (bytes (i - 16) ltac:(change (i - 16 < 6); lia))). }
  destruct (store_prefix fresh 0%N example_octet 21 (fun i hi => valid i ltac:(lia)))
    as [partial [frame _]].
  destruct (store_prefix fresh 0%N example_octet 22 valid) as [complete [_ stable]].
  destruct (@R.prefix_law bank fresh 0%N example_octet 22 valid) as [written _].
  do 2 eexists. split; [exact partial |]. split.
  - intros [_ [_ [_ packet]]].
    pose proof (read_exact _ _ _ (proj1 (packet 5 ltac:(change (5 < 6); lia)))) as last.
    rewrite frame in last by (right; right; change (0 + 21 <= 21)%Z; lia).
    discriminate (Mem.load_alloc_same _ _ _ _ _ _ allocated _ _ _ _ last).
  - split; [exact complete |]. split; [|exact R.example_representation].
    split; [exact dst |]. split; [exact pkt |]. split.
    + intros i hi. change (i < 9) in hi. split.
      * apply stable. exact (proj1 (valid i ltac:(lia))).
      * split; [|lia]. rewrite written. unfold example_octet.
        now rewrite (proj2 (Nat.ltb_lt i 22) ltac:(lia)), (proj2 (Nat.ltb_lt i 16) ltac:(lia)).
    + intros i hi. change (i < 6) in hi. split; [|exact (proj2 (bytes i hi))].
      replace (R.at_offset (R.start 0 (pi_packet R.example_input)) i) with (R.at_offset 0 (16 + i))
        by (change ((0 + N.of_nat (16 + i))%N = (16 + N.of_nat i)%N); lia).
      rewrite written, (proj2 (Nat.ltb_lt (16 + i) 22) ltac:(lia)). unfold example_octet.
      rewrite (proj2 (Nat.ltb_ge (16 + i) 16) ltac:(lia)).
      now replace (16 + i - 16) with i by lia.
Qed.

End Arena.
