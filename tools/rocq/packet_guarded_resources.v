(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.NArith Lia.
Require Import packet_entry_exclusion packet_entry_bridge packet_authored_core
  packet_elaborated_execution packet_source_correspondence packet_resources.
Import ListNotations PacketAuthoredCore FirstSlice.HoldFast_HoldFast_FirstSlice.

Module PacketGuardedResources.
Module G := PacketEntryExclusion.
Module B := PacketEntryBridge.
Module R := PacketResources.
Module E := PacketElaboratedExecution.
Module C := PacketSourceCorrespondence.
Local Abbreviation size := holdfast_nat_to_usize.

(* A single [caller history](packet_entry_bridge.v#Stores) describes both
   descriptors and the backing bytes. A store extends that history. The
   [bank](packet_resources.v#Bank) grants writes only inside the destination.
   The installed caller must still supply the guard inputs and last writes. *)
Definition origin args := G.arg_addr (G.ea_arena args).
Definition destination args := G.arg_addr (G.ea_dst args).
Definition packet args := G.arg_addr (G.ea_pkt args).

Definition bank (args : G.EntryArgs) (dst : Layout.Span) : R.Bank.
Proof.
  refine {| R.memory := B.Stores;
            R.load := fun stores a => option_map N.to_nat (B.last_write stores a);
            R.writable := fun _ a => Layout.backing_byte (origin args) dst a;
            R.put := fun stores a v => (a, Some (N.of_nat v)) :: stores |}.
  intros stores a v _ _. cbn [B.last_write]. rewrite N.eqb_refl.
  split; [cbn [option_map]; now rewrite Nat2N.id |].
  split; [intros q ne; now rewrite (proj2 (N.eqb_neq a q) (not_eq_sym ne)) |auto].
Defined.

(* The packet descriptor is last in the checked order. Its end therefore
   suffices to establish the 36-bit bound for all four objects. *)
Lemma call_bound args :
  G.run_entry_guard args = G.ReachRaw ->
  B.address_bounded (G.ea_pkt args) -> B.call_address_bounded args.
Proof.
  unfold G.run_entry_guard. destruct (_ && _) eqn:checks; [|discriminate].
  repeat rewrite andb_true_iff in checks.
  destruct checks as [[[[arena result] dst] pkt] order].
  destruct (G.guard_args_nonoverlapping_true _ order) as [ar [rd dp]].
  destruct (G.guard_arg_ok_true _ _ _ arena) as [_ [_ [_ [_ [al _]]]]].
  destruct (G.guard_arg_ok_true _ _ _ result) as [_ [_ [_ [_ [rl _]]]]].
  destruct (G.guard_arg_ok_true _ _ _ dst) as [_ [_ [_ [_ [dl _]]]]].
  unfold B.call_address_bounded, B.address_bounded. intros. repeat split; lia.
Qed.

Definition describe args stores :=
  match G.run_entry_guard args with
  | G.ExitRefuse _ => None
  | G.ReachRaw =>
    if (G.arg_base (G.ea_pkt args) + G.arg_len (G.ea_pkt args) <=? 2 ^ 36)%N then
      match B.decode_descriptor stores (destination args) true,
            B.decode_descriptor stores (packet args) false with
      | Some dst, Some pkt => Some (dst, pkt)
      | _, _ => None
      end
    else None
  end.

Theorem checked_descriptors args stores dst pkt :
  describe args stores = Some (dst, pkt) ->
  Layout.protected_entry_inputs (B.decoded_call args) (B.written stores) dst pkt /\
  B.descriptor_values stores (destination args) true dst /\
  B.descriptor_values stores (packet args) false pkt.
Proof.
  unfold describe.
  destruct (G.run_entry_guard args) eqn:guard; [|discriminate].
  destruct (N.leb _ _) eqn:bounded; [|discriminate].
  destruct (B.decode_descriptor stores (destination args) true) as [d|] eqn:hd; [|discriminate].
  destruct (B.decode_descriptor stores (packet args) false) as [p|] eqn:hp; [|discriminate].
  intro ok. injection ok as -> ->.
  apply B.caller_stores_establish_entry; [exact guard | |exact hd |exact hp].
  apply call_bound; [exact guard |now apply N.leb_le].
Qed.

Definition address args layout := R.at_offset (R.start (origin args) layout).
Definition count layout := N.to_nat (Layout.length layout).

Definition complete args stores layout :=
  forallb (fun i =>
    match B.last_write stores (address args layout i) with
    | Some v => (v <? 256)%N
    | None => false
    end) (seq 0 (count layout)).

(* Construct the source values, including the overlap case, without
   assuming either a separate packet snapshot or a representation proof.
   This mathematical projection adds no runtime scan of the arena. *)
Definition octet args stores layout i :=
  match B.last_write stores (address args layout i) with
  | Some byte => N.to_nat byte
  | None => 0
  end.

Lemma complete_byte args stores layout :
  complete args stores layout = true ->
  forall i, i < count layout ->
    option_map N.to_nat (B.last_write stores (address args layout i)) = Some (octet args stores layout i) /\
    octet args stores layout i < 256.
Proof.
  unfold complete. rewrite forallb_forall.
  intros all i inside. specialize (all i (proj2 (in_seq (count layout) 0 i) ltac:(lia))).
  unfold octet. destruct (B.last_write stores (address args layout i)); [|discriminate].
  split; [reflexivity |apply N.ltb_lt in all; lia].
Qed.

Definition snapshot args stores dst pkt :=
  mkPacketInput dst pkt (map (octet args stores pkt) (seq 0 (count pkt))).

Lemma packet_snapshot args stores dst pkt i :
  i < count pkt -> packet_byte (snapshot args stores dst pkt) i = octet args stores pkt i.
Proof.
  intro inside. unfold packet_byte, snapshot. cbn [pi_packet_bytes].
  rewrite (nth_indep _ _ (octet args stores pkt 0)) by (rewrite length_map, length_seq; exact inside).
  rewrite map_nth, seq_nth by assumption. reflexivity.
Qed.

Fixpoint image (bytes : nat -> nat) n :=
  match n with
  | 0 => holdfast_bs_empty
  | S i => holdfast_bs_write (size i) (C.byte_literal (bytes i)) (image bytes i)
  end.

Definition span args stores layout can_write :=
  holdfast_mk_span E.byte (size (N.to_nat (Layout.logical_base layout))) (size (count layout))
    true true can_write (image (octet args stores layout) (count layout)).

Lemma image_read bytes n :
  (N.of_nat n <= 2 ^ 36)%N ->
  forall i, i < n -> holdfast_store_lookup (image bytes n) (size i) = C.byte_literal (bytes i).
Proof.
  induction n as [|n ih]; intros limit i inside; [lia |].
  cbn [image holdfast_store_lookup].
  rewrite R.eq_value, !R.index_value by (reflexivity || lia).
  destruct (Nat.eqb_spec i n) as [-> |ne]; [reflexivity |apply ih; lia].
Qed.

Lemma span_projection args stores layout can_write :
  Layout.represents G.ARENA_SIZE layout -> complete args stores layout = true ->
  let s := span args stores layout can_write in
  R.extent s layout /\ R.contents s (count layout) (octet args stores layout).
Proof.
  intros [base fits] valid s.
  assert (limit : (G.ARENA_SIZE <= 2 ^ 36)%N) by (vm_compute; discriminate).
  split.
  - unfold R.extent, s, span, count. cbn [holdfast_Span_Base holdfast_Span_Length].
    split; apply R.index_value; lia.
  - intros i inside. unfold C.read_byte, holdfast_Span_Read, s, span.
    cbn [holdfast_Span_Store].
    rewrite image_read by (unfold count in *; lia).
    exact (R.byte_value _ (proj2 (complete_byte _ _ _ valid i inside))).
Qed.

Definition packet_writable args stores :=
  match B.field_value stores (packet args) Layout.WritePermissionField with
  | Some 1%N => true
  | _ => false
  end.

Definition prepare args stores :=
  match describe args stores with
  | Some (dst, pkt) =>
      if complete args stores dst && complete args stores pkt then Some (dst, pkt) else None
  | None => None
  end.

Definition protected args stores dst pkt :=
  Layout.protected_entry_inputs (B.decoded_call args) (B.written stores) dst pkt.

Theorem resource_inputs args stores dst pkt :
  prepare args stores = Some (dst, pkt) ->
  let inp := snapshot args stores dst pkt in
  let before := octet args stores dst in
  let d := span args stores dst true in
  let p := span args stores pkt (packet_writable args stores) in
  protected args stores dst pkt /\
  (origin args + G.ARENA_SIZE <= 2 ^ 36)%N /\
  length (pi_packet_bytes inp) = pi_pkt_len inp /\
  @R.initialized (bank args dst) stores (origin args) G.ARENA_SIZE inp before /\
  R.represents d p inp before.
Proof.
  unfold prepare.
  destruct (describe args stores) as [[d p]|] eqn:described; [|discriminate].
  destruct (_ && _) eqn:valid; [|discriminate].
  intro pair. injection pair as -> ->. cbv zeta.
  apply andb_true_iff in valid as [dc pc].
  pose proof (proj1 (checked_descriptors _ _ _ _ described)) as entry.
  pose proof (Layout.destination_representation _ _ _ _ entry) as df.
  pose proof (Layout.packet_representation _ _ _ _ entry) as pf.
  destruct (span_projection args stores dst true df dc) as [de db].
  destruct (span_projection args stores pkt (packet_writable args stores) pf pc) as [pe pb].
  split; [exact entry |]. split.
  - destruct (Layout.arena_object_bounds _ _ _ _ entry) as [_ [hi limit]].
    rewrite N.add_0_r in hi. exact (N.le_trans _ _ _ hi limit).
  - split; [unfold snapshot; cbn [pi_packet_bytes]; rewrite length_map, length_seq; reflexivity |].
    split.
    + split; [exact df |]. split; [exact pf |]. split.
      * intros i inside. split; [exact (R.backing (origin args) dst i inside) |].
        exact (complete_byte _ _ _ dc i inside).
      * intros i inside. rewrite packet_snapshot by exact inside. exact (complete_byte _ _ _ pc i inside).
    + split; [exact de |]. split; [exact pe |].
      split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
      split; [exact db |]. intros i inside. rewrite packet_snapshot by exact inside. exact (pb i inside).
Qed.

Lemma same_framing inp :
  framing_ok inp = Layout.framing_test (pi_destination inp) (pi_packet inp).
Proof.
  apply eq_true_iff_eq. unfold framing_ok, Layout.framing_test, pi_dst_len, pi_pkt_len.
  rewrite !andb_true_iff, !Nat.leb_le, !N.leb_le. intuition lia.
Qed.

(* Short or overlapping extents reject on metadata alone. No assumption
   about arena initialization enters this result. *)
Theorem metadata_refusal m args stores dst pkt :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  describe args stores = Some (dst, pkt) -> Layout.framing_test dst pkt = false ->
  protected args stores dst pkt /\
  forall bytes,
    let inp := mkPacketInput dst pkt bytes in
    let st := eval_authored_core m inp in
    classifier_exit inp = ExitFramingShort /\
    @R.apply_writes (bank args dst) stores (R.start (origin args) dst) st inp = stores.
Proof.
  intros canonical described short. split; [exact (proj1 (checked_descriptors _ _ _ _ described)) |].
  intros bytes inp st. assert (frame : framing_ok inp = false) by (rewrite same_framing; exact short).
  split; [unfold classifier_exit; now rewrite frame |].
  destruct (R.write_extents m inp (fun _ => 0) canonical) as [clear [copy _]].
  rewrite frame in clear. change (R.scrub_count st = 0) in clear.
  change (R.copy_count st inp <= R.scrub_count st) in copy.
  assert (none : R.copy_count st inp = 0) by lia.
  unfold R.apply_writes. rewrite clear, none. reflexivity.
Qed.

(* Preserve the descriptor bytes, even the bytes outside the six fields.
   This relates the caller's next decode to the entry decode. *)
Lemma unchanged_scalar stores after base :
  (forall i, (i < 40)%N -> B.last_write after (base + i) = B.last_write stores (base + i)) ->
  forall width offset, (offset + N.of_nat width <= 40)%N ->
    B.little_endian after (base + offset) width = B.little_endian stores (base + offset) width.
Proof.
  intros same width. induction width as [|n ih]; intros offset fits; [reflexivity |].
  cbn [B.little_endian]. rewrite same by lia.
  rewrite <- N.add_assoc.
  now rewrite ih by lia.
Qed.

Lemma unchanged_descriptor stores after base mode :
  (forall i, (i < 40)%N -> B.last_write after (base + i) = B.last_write stores (base + i)) ->
  B.decode_descriptor after base mode = B.decode_descriptor stores base mode.
Proof.
  intro same. pose proof (unchanged_scalar _ _ _ same) as fields.
  pose proof (fields 8 0%N ltac:(lia)) as cursor. rewrite N.add_0_r in cursor.
  unfold B.decode_descriptor. rewrite cursor, !fields by lia. reflexivity.
Qed.

Definition outside args q :=
  ~ (origin args <= q < origin args + G.ARENA_SIZE)%N.

Definition framed args stores after :=
  forall q, outside args q -> B.last_write after q = B.last_write stores q.

Lemma outside_arena args stores after dst pkt inp before st :
  protected args stores dst pkt -> pi_destination inp = dst ->
  @R.preserves (bank args dst) stores after (origin args) inp before st ->
  framed args stores after.
Proof.
  intros entry hd [_ [other [_ [_ short]]]] q out.
  destruct (framing_ok inp) eqn:ok.
  - assert (wide : (8 <= Layout.length dst)%N).
    { rewrite same_framing, hd in ok. unfold Layout.framing_test in ok.
      repeat rewrite andb_true_iff in ok. apply N.leb_le. tauto. }
    destruct (Layout.destination_representation _ _ _ _ entry) as [_ fits].
    change (Layout.cursor dst + Layout.length dst <= G.ARENA_SIZE)%N in fits.
    assert (unchanged : option_map N.to_nat (B.last_write after q) =
                        option_map N.to_nat (B.last_write stores q)).
    { apply other. intros i hi. rewrite hd. unfold R.at_offset, R.start.
      intro eq. apply out. lia. }
    destruct (B.last_write after q), (B.last_write stores q);
      try reflexivity; try discriminate.
    injection unchanged as eq. f_equal. lia.
  - rewrite short; [reflexivity |unfold classifier_exit; now rewrite ok].
Qed.

Theorem metadata_frame args stores after dst pkt :
  protected args stores dst pkt -> framed args stores after ->
  (forall i, (i < 40)%N ->
    B.last_write after (destination args + i) = B.last_write stores (destination args + i) /\
    B.last_write after (packet args + i) = B.last_write stores (packet args + i)) /\
  describe args after = describe args stores /\
  (forall field, Layout.result_field_writable (B.decoded_call args) field) /\
  (forall q, Layout.result_byte (B.decoded_call args) q ->
    B.last_write after q = B.last_write stores q).
Proof.
  intros entry same.
  destruct (Layout.call_objects_separate _ _ _ _ entry) as [_ [ad [ap _]]].
  change (origin args + G.ARENA_SIZE <= destination args \/ destination args + 40 <= origin args)%N in ad.
  change (origin args + G.ARENA_SIZE <= packet args \/ packet args + 40 <= origin args)%N in ap.
  assert (descriptors : forall i, (i < 40)%N ->
    B.last_write after (destination args + i) = B.last_write stores (destination args + i) /\
    B.last_write after (packet args + i) = B.last_write stores (packet args + i)).
  { intros i hi. split; apply same; unfold outside; lia. }
  split; [exact descriptors |]. split.
  - unfold describe.
    rewrite (unchanged_descriptor stores after (destination args) true (fun i hi => proj1 (descriptors i hi))).
    now rewrite (unchanged_descriptor stores after (packet args) false (fun i hi => proj2 (descriptors i hi))).
  - destruct (Layout.result_fields_writable_and_disjoint _ _ _ _ entry) as [fields apart].
    split; [exact fields |]. intros q member. apply same. exact (proj1 (apart q member)).
Qed.

Definition authority args dst pkt (result : E.result) :=
  match result with
  | inl _ => True
  | inr (n, view) =>
      Layout.returned_view_authority (B.decoded_call args) dst pkt
        (R.returned_layout dst (R.decode n))
        (holdfast_Span_CanRead E.byte view = true) (holdfast_Span_CanWrite E.byte view = true)
  end.

Lemma accepted_authority m args stores after dst pkt result :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  protected args stores dst pkt ->
  let inp := snapshot args stores dst pkt in
  R.observe (C.observe result) = classifier_exit inp ->
  @R.access (bank args dst) after (origin args) G.ARENA_SIZE inp result ->
  authority args dst pkt result.
Proof.
  intros canonical entry inp verdict access.
  destruct result as [err |[n view]]; [exact I |].
  change (ExitAccepted (R.decode n) = classifier_exit inp) in verdict. symmetry in verdict.
  destruct (authored_core_accepted_destination_matches_reference m inp (R.decode n)
    (octet args stores dst) canonical verdict) as [_ [limit [_ [fit _]]]].
  assert (frame : Layout.framing_test dst pkt = true).
  { unfold classifier_exit in verdict. rewrite same_framing in verdict.
    change (Layout.framing_test (pi_destination inp) (pi_packet inp)) with (Layout.framing_test dst pkt) in verdict.
    destruct (Layout.framing_test dst pkt); [reflexivity |discriminate]. }
  change (4 + R.decode n <= N.to_nat (Layout.length dst)) in fit.
  destruct (Layout.returned_view_narrowing_sound _ _ _ _ (N.of_nat (R.decode n)) entry frame
    ltac:(lia) ltac:(lia)) as [_ [_ narrowed]].
  destruct access as [[_ [_ [read _]]] [readonly _]].
  split; [exact read |]. split; [intro write; exact (diff_false_true (eq_trans (eq_sym readonly) write)) |exact narrowed].
Qed.

Definition guarded_resources m (execute : E.span -> E.span -> option (E.result * E.span)) :=
  forall args stores dst pkt, prepare args stores = Some (dst, pkt) ->
  let inp := snapshot args stores dst pkt in
  let before := octet args stores dst in
  let st := eval_authored_core m inp in
  let arena := origin args in
  let mem := bank args dst in
  let after := @R.apply_writes mem stores (R.start arena dst) st inp in
  let d := span args stores dst true in
  let p := span args stores pkt (packet_writable args stores) in
  protected args stores dst pkt /\
  framed args stores after /\
  describe args after = Some (dst, pkt) /\
  match execute d p with
  | None => False
  | Some (result, post) =>
      R.observe (C.observe result) = classifier_exit inp /\
      @R.preserves mem stores after arena inp before st /\
      @R.backed mem after arena G.ARENA_SIZE dst post /\
      holdfast_Span_CanWrite E.byte post = true /\
      @R.backed mem after arena G.ARENA_SIZE pkt p /\
      @R.access mem after arena G.ARENA_SIZE inp result /\
      authority args dst pkt result
  end.

Theorem guarded_execution m execute :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  R.execution_resources m execute -> guarded_resources m execute.
Proof.
  intros canonical run args stores dst pkt ready inp before st arena mem after d p.
  destruct (resource_inputs _ _ _ _ ready) as [entry [bound [_ [initial rep]]]].
  specialize (run mem stores arena G.ARENA_SIZE inp before d p bound initial rep).
  cbv zeta in run. fold st after in run.
  destruct (execute d p) as [[result post]|]; [|contradiction].
  destruct run as [verdict [kept [dest [write [input access]]]]].
  pose proof (outside_arena args stores after dst pkt inp before st entry eq_refl kept) as frame.
  split; [exact entry |]. split; [exact frame |]. split.
  - rewrite (proj1 (proj2 (metadata_frame _ _ _ _ _ entry frame))).
    unfold prepare in ready. destruct (describe args stores) as [[left right]|]; [|discriminate].
    destruct (_ && _); [exact ready |discriminate].
  - split; [exact verdict |]. split; [exact kept |]. split; [exact dest |]. split; [exact write |].
    split; [exact input |]. split; [exact access |].
    exact (accepted_authority m args stores after dst pkt result canonical entry verdict access).
Qed.

(* In these controls the arena starts at 16. Both descriptor addresses and
   the absolute backing addresses are distinct from their logical offsets. *)
Definition store_bytes (base : N) (bytes : list nat) : B.Stores :=
  map (fun i => (R.at_offset base i, Some (N.of_nat (nth i bytes 0)))) (seq 0 (length bytes)).

Definition fixture (before payload : list nat) (cursor : N) : B.Stores :=
  B.fixture_stores 208 64 (N.of_nat (length before)) ++
  B.fixture_stores 248 cursor (N.of_nat (length payload)) ++
  store_bytes (16 + cursor) payload ++ store_bytes 80 before.

Definition valid := fixture (repeat 203 9) [86; 2; 107; 1; 120; 75] 128.
Definition d9 := Layout.span 64 64 9.
Definition p6 := Layout.span 128 128 6.

Theorem history_controls :
  prepare B.control_args valid = Some (d9, p6) /\
  classifier_exit (snapshot B.control_args valid d9 p6) = ExitAccepted 2 /\
  prepare B.control_args ((80%N, None) :: valid) = None /\
  prepare B.control_args ((149%N, Some 256%N) :: valid) = None /\
  prepare B.control_args ((240%N, Some 0%N) :: valid) = None /\
  prepare B.control_args ((256%N, Some 127%N) :: valid) = None /\
  prepare B.control_args ((149%N, Some 74%N) :: valid) = Some (d9, p6) /\
  classifier_exit (snapshot B.control_args ((149%N, Some 74%N) :: valid) d9 p6) = ExitChecksumRejected /\
  describe B.control_args B.short_stores = Some (B.control_dst, B.control_short_pkt) /\
  prepare B.control_args B.short_stores = None /\
  let overlap := fixture (repeat 203 9) [86; 2; 107; 1; 120; 75] 72 in
  let p := Layout.span 72 72 6 in
  prepare B.control_args overlap = Some (d9, p) /\
  octet B.control_args overlap d9 8 = 86 /\
  classifier_exit (snapshot B.control_args overlap d9 p) = ExitFramingShort.
Proof. vm_compute. repeat split. Qed.

End PacketGuardedResources.
