(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.NArith Lia.
Require Import HoldFastPrelude packet_entry_exclusion packet_entry_bridge packet_authored_core
  packet_elaborated_execution packet_source_correspondence packet_resources packet_guarded_resources.
Import ListNotations PacketAuthoredCore.

Module PacketResultStorage.
Module G := PacketEntryExclusion.
Module B := PacketEntryBridge.
Module R := PacketResources.
Module H := PacketGuardedResources.
Module E := PacketElaboratedExecution.
Module C := PacketSourceCorrespondence.

Definition output args := G.arg_addr (G.ea_result args).

(* The [scalar ABI](../toolchain/packet_entry.py#ActiveCall) initializes
   all nine fields. Failure clears the tag and permissions while retaining
   the destination coordinates. Success narrows and removes write access. *)
Definition ok exit : N := match exit with ExitAccepted _ => 1 | _ => 0 end.
Definition error exit : N :=
  match exit with
  | ExitFramingShort => 1
  | ExitBadMagicOrFlags => 2
  | ExitLengthOutOfBounds => 3
  | ExitChecksumRejected => 4
  | ExitAccepted _ => 0
  end.

Definition copied exit := match exit with ExitAccepted n => N.of_nat n | _ => 0%N end.
Definition view dst exit :=
  match exit with
  | ExitAccepted n => R.returned_layout dst n
  | _ => dst
  end.

Definition field_value dst exit field :=
  match field with
  | Layout.ResultOkFlag => ok exit
  | Layout.ResultErrorCode => error exit
  | Layout.ResultCopiedBytes => copied exit
  | Layout.ResultViewField f =>
    match f with
    | Layout.CursorField => Layout.cursor (view dst exit)
    | Layout.LogicalBaseField => Layout.logical_base (view dst exit)
    | Layout.LengthField => Layout.length (view dst exit)
    | Layout.TagField | Layout.ReadPermissionField => ok exit
    | Layout.WritePermissionField => 0%N
    end
  end.

Definition read_field args stores f :=
  B.little_endian stores (output args + Layout.result_field_offset f)
    (N.to_nat (Layout.result_field_width f)).

(* The 136-byte arena bounds even the 64-bit fields to one low byte.
   Initialize every high byte, regardless of the old contents. *)
Local Open Scope N_scope.
Definition encoded dst exit (i : N) : N :=
  match i with
  | 0 | 40 | 44 => ok exit
  | 4 => error exit
  | 8 => copied exit
  | 16 => Layout.cursor (view dst exit)
  | 24 => Layout.logical_base (view dst exit)
  | 32 => Layout.length (view dst exit)
  | _ => 0
  end.

Local Close Scope N_scope.

Fixpoint push (base : N) (data : N -> N) (stores : B.Stores) n :=
  match n with
  | 0 => stores
  | S i => ((base + N.of_nat i)%N, Some (data (N.of_nat i))) :: push base data stores i
  end.

Definition publish args stores dst exit :=
  push (output args) (encoded dst exit) stores 52.

Lemma push_at base data stores n :
  (forall i, (i < N.of_nat n)%N ->
    B.last_write (push base data stores n) (base + i) = Some (data i)) /\
  forall q, ~ (base <= q < base + N.of_nat n)%N ->
    B.last_write (push base data stores n) q = B.last_write stores q.
Proof.
  induction n as [|n [member away]]; cbn [push B.last_write].
  - split; intros; [lia |reflexivity].
  - split.
    + intros i inside. destruct (N.eqb_spec (base + N.of_nat n) (base + i)).
      * now replace i with (N.of_nat n) by lia.
      * apply member. lia.
    + intros q outside. destruct (N.eqb_spec (base + N.of_nat n) q); [lia |apply away; lia].
Qed.

Lemma zero_high stores address n :
  (forall i, (i < N.of_nat n)%N -> B.last_write stores (address + i) = Some 0%N) ->
  B.little_endian stores address n = Some 0%N.
Proof.
  revert address. induction n as [|n ih]; intros address zeros; [reflexivity |].
  cbn [B.little_endian].
  pose proof (zeros 0%N ltac:(lia)) as first. rewrite N.add_0_r in first.
  rewrite first, ih; [reflexivity |].
  intros i inside. rewrite <- N.add_assoc. apply zeros. lia.
Qed.

Lemma decode_low stores address n value :
  (value < 256)%N -> B.last_write stores address = Some value ->
  (forall i, (0 < i < N.of_nat (S n))%N -> B.last_write stores (address + i) = Some 0%N) ->
  B.little_endian stores address (S n) = Some value.
Proof.
  intros fits first zeros. cbn [B.little_endian].
  rewrite first, zero_high; [now rewrite (proj2 (N.ltb_lt _ _) fits), N.add_0_r |].
  intros i inside. rewrite <- N.add_assoc. apply zeros. lia.
Qed.

Definition valid dst (exit : AuthoredExit) :=
  Layout.represents G.ARENA_SIZE dst /\
  match exit with ExitAccepted n => n <= 4 | _ => True end.

Lemma field_bound dst exit f :
  valid dst exit -> (field_value dst exit f < 256)%N.
Proof.
  intros [[base length] limit]. unfold G.ARENA_SIZE in length.
  destruct f as [| | | []], exit;
    cbn [field_value ok error copied view R.returned_layout Layout.cursor Layout.logical_base Layout.length] in *; lia.
Qed.

Lemma field_high dst exit f i :
  (0 < i < Layout.result_field_width f)%N ->
  encoded dst exit (Layout.result_field_offset f + i) = 0%N.
Proof.
  intro inside. assert (bound : (i < 8)%N).
  { destruct f as [| | | []]; cbn [Layout.result_field_width Layout.descriptor_field_width] in *; lia. }
  assert (cases : i = 1%N \/ i = 2%N \/ i = 3%N \/ i = 4%N \/ i = 5%N \/ i = 6%N \/ i = 7%N) by lia.
  destruct cases as [-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]];
    destruct f as [| | | []]; try reflexivity; vm_compute in inside; intuition discriminate.
Qed.

Lemma encoded_bound dst exit i :
  valid dst exit -> (encoded dst exit i < 256)%N.
Proof.
  intros [[base length] limit]. unfold G.ARENA_SIZE in length.
  unfold encoded.
  repeat match goal with
  | |- context [match ?p with _ => _ end] => destruct p
  end; try solve [lia]; destruct exit;
    cbn [ok error copied view R.returned_layout Layout.cursor Layout.logical_base Layout.length] in *; lia.
Qed.

Definition result_bytes args dst exit stores :=
  (forall f, read_field args stores f = Some (field_value dst exit f)) /\
  (forall q, Layout.result_byte (B.decoded_call args) q -> B.written stores q).

Theorem published_fields args stores dst exit :
  valid dst exit -> result_bytes args dst exit (publish args stores dst exit).
Proof.
  intro validity.
  pose proof (proj1 (push_at (output args) (encoded dst exit) stores 52)) as bytes.
  split.
  - intro f. unfold read_field, publish.
    assert (width : (0 < Layout.result_field_width f /\
       Layout.result_field_offset f + Layout.result_field_width f <= 52)%N).
    { destruct f as [| | | []]; vm_compute; split; discriminate || reflexivity. }
    destruct (N.to_nat (Layout.result_field_width f)) as [|n] eqn:size; [lia |].
    apply decode_low; [now apply field_bound | |].
    + rewrite bytes by lia. destruct f as [| | | []]; reflexivity.
    + intros i inside. rewrite <- N.add_assoc, bytes by lia. now rewrite field_high by lia.
  - intros q member.
    change (output args <= q < output args + 52)%N in member.
    replace q with (output args + (q - output args))%N by lia.
    exists (encoded dst exit (q - output args)).
    split; [apply bytes; lia |].
    apply encoded_bound. exact validity.
Qed.

Definition within args q := Layout.result_byte (B.decoded_call args) q.

Theorem publication_frame args stores dst exit q :
  ~ within args q -> B.last_write (publish args stores dst exit) q = B.last_write stores q.
Proof.
  exact (proj2 (push_at (output args) (encoded dst exit) stores 52) q).
Qed.

Lemma disjoint_byte args stores dst pkt :
  H.protected args stores dst pkt ->
  forall layout i, Layout.represents G.ARENA_SIZE layout -> i < H.count layout ->
    ~ within args (H.address args layout i).
Proof.
  intros entry layout i [_ fits] inside hit.
  pose proof (proj1 (proj2 (Layout.result_fields_writable_and_disjoint _ _ _ _ entry) _ hit)) as apart.
  apply apart. change (H.origin args <= H.address args layout i < H.origin args + G.ARENA_SIZE)%N.
  unfold H.count in inside. unfold H.address, R.at_offset, R.start. lia.
Qed.

Lemma descriptor_restore args stores after dst pkt exit :
  H.protected args stores dst pkt ->
  H.describe args (publish args after dst exit) = H.describe args after.
Proof.
  intro entry.
  pose proof (proj2 (Layout.result_fields_writable_and_disjoint _ _ _ _ entry)) as separated.
  unfold H.describe.
  rewrite (H.unchanged_descriptor after _ (H.destination args) true).
  - rewrite (H.unchanged_descriptor after _ (H.packet args) false); [reflexivity |].
    intros i hi. apply publication_frame. intro hit. apply (proj2 (proj2 (separated _ hit))).
    change (H.packet args <= H.packet args + i < H.packet args + 40)%N. lia.
  - intros i hi. apply publication_frame. intro hit. apply (proj1 (proj2 (separated _ hit))).
    change (H.destination args <= H.destination args + i < H.destination args + 40)%N. lia.
Qed.

Lemma arena_load args dst exit after q :
  ~ within args q ->
  @R.load (H.bank args dst) (publish args after dst exit) q = @R.load (H.bank args dst) after q.
Proof.
  intro apart. cbn [H.bank R.load]. now rewrite publication_frame.
Qed.

(* The same result overlay on both sides keeps the caller proof's
   whole-memory frame meaningful even on a no-write framing exit. *)
Lemma published_preservation args stores after dst pkt exit before st :
  H.protected args stores dst pkt ->
  let mem := H.bank args dst in
  let inp := H.snapshot args stores dst pkt in
  @R.preserves mem stores after (H.origin args) inp before st ->
  @R.preserves mem (publish args stores dst exit) (publish args after dst exit) (H.origin args) inp before st.
Proof.
  intros entry mem inp [dest [other [input [apart short]]]]. unfold mem in *.
  pose proof (disjoint_byte _ _ _ _ entry) as outside.
  pose proof (Layout.destination_representation _ _ _ _ entry) as df.
  pose proof (Layout.packet_representation _ _ _ _ entry) as pf.
  split.
  - intros i hi. split; [exact (proj1 (dest i hi)) |].
    rewrite arena_load; [exact (proj2 (dest i hi)) |exact (outside dst i df hi)].
  - split.
    + intros q rest.
      assert (location : (output args <= q < output args + 52)%N \/ ~ within args q).
      { change ((output args <= q < output args + 52)%N \/ ~ (output args <= q < output args + 52)%N). lia. }
      destruct location as [inside |outside_result].
      * replace q with (output args + (q - output args))%N by lia.
        cbn [H.bank R.load]. unfold publish.
        rewrite (proj1 (push_at _ _ after 52)), (proj1 (push_at _ _ stores 52)) by lia. reflexivity.
      * rewrite !arena_load by exact outside_result. exact (other q rest).
    + split.
      * intros i hi. rewrite arena_load; [exact (input i hi) |exact (outside pkt i pf hi)].
      * split; [exact apart |intro rejected; now rewrite short].
Qed.

Lemma published_backing args stores after dst pkt exit layout s :
  H.protected args stores dst pkt ->
  @R.backed (H.bank args dst) after (H.origin args) G.ARENA_SIZE layout s ->
  @R.backed (H.bank args dst) (publish args after dst exit) (H.origin args) G.ARENA_SIZE layout s.
Proof.
  intros entry [fits [extent [read bytes]]].
  split; [exact fits |]. split; [exact extent |]. split; [exact read |].
  intros i hi a. destruct (bytes i hi) as [eq [region [bound value]]].
  split; [exact eq |]. split; [exact region |]. split; [exact bound |].
  rewrite arena_load; [exact value |]. intro hit.
  exact (proj1 (proj2 (Layout.result_fields_writable_and_disjoint _ _ _ _ entry) a hit) region).
Qed.

Definition view_address args := (output args + 16)%N.

Theorem read_view_descriptor args stores dst exit :
  result_bytes args dst exit stores ->
  Layout.represents G.ARENA_SIZE (view dst exit) ->
  B.decode_descriptor stores (view_address args) false =
  match exit with ExitAccepted _ => Some (view dst exit) | _ => None end.
Proof.
  intros [fields _] [same fits].
  assert (scalars : forall f, B.field_value stores (view_address args) f =
    Some (field_value dst exit (Layout.ResultViewField f))).
  { intro f. unfold B.field_value, view_address. rewrite <- N.add_assoc.
    exact (fields (Layout.ResultViewField f)). }
  pose proof (scalars Layout.CursorField) as cursor.
  pose proof (scalars Layout.LogicalBaseField) as base.
  pose proof (scalars Layout.LengthField) as len.
  pose proof (scalars Layout.TagField) as tag.
  pose proof (scalars Layout.ReadPermissionField) as rd.
  pose proof (scalars Layout.WritePermissionField) as wr.
  unfold B.field_value in cursor, base, len, tag, rd, wr.
  cbn [Layout.descriptor_field_offset Layout.descriptor_field_width field_value]
    in cursor, base, len, tag, rd, wr.
  change (N.to_nat 8) with 8 in cursor, base, len.
  change (N.to_nat 4) with 4 in tag, rd, wr.
  rewrite N.add_0_r in cursor.
  unfold B.decode_descriptor.
  rewrite cursor, base, len, tag, rd, wr.
  rewrite (proj2 (N.eqb_eq _ _) same), (proj2 (N.leb_le _ _) fits).
  destruct exit; reflexivity.
Qed.

Definition stored_execution m (execute : E.span -> E.span -> option (E.result * E.span)) :=
  forall args stores dst pkt, H.prepare args stores = Some (dst, pkt) ->
  let inp := H.snapshot args stores dst pkt in
  let st := eval_authored_core m inp in
  let arena := H.origin args in
  let mem := H.bank args dst in
  let after := @R.apply_writes mem stores (R.start arena dst) st inp in
  let d := H.span args stores dst true in
  let p := H.span args stores pkt (H.packet_writable args stores) in
  match execute d p with
  | None => False
  | Some (result, post) =>
      let exit := R.observe (C.observe result) in
      let final := publish args after dst exit in
      exit = classifier_exit inp /\
      result_bytes args dst exit final /\
      B.decode_descriptor final (view_address args) false =
        match exit with ExitAccepted n => Some (R.returned_layout dst n) | _ => None end /\
      H.describe args final = Some (dst, pkt) /\
      (forall q, ~ within args q -> B.last_write final q = B.last_write after q) /\
      @R.backed mem final arena G.ARENA_SIZE dst post /\
      @R.backed mem final arena G.ARENA_SIZE pkt p /\
      @R.access mem final arena G.ARENA_SIZE inp result /\
      H.authority args dst pkt result
  end.

Theorem stored_result m execute :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  (forall d p, execute d p = Some (E.source_result d p, E.source_destination d p)) ->
  H.guarded_resources m execute -> stored_execution m execute.
Proof.
  intros canonical run guarded args stores dst pkt ready inp st arena mem after d p.
  pose proof (guarded args stores dst pkt ready) as evidence.
  cbv zeta in evidence. fold inp st arena mem after d p in evidence.
  rewrite run in evidence |- *.
  destruct evidence as [entry [_ [described [verdict [kept [dest [_ [input [_ authority]]]]]]]]].
  set (exit := R.observe (C.observe (E.source_result d p))) in *.
  pose proof (Layout.destination_representation _ _ _ _ entry) as df.
  change (Layout.represents G.ARENA_SIZE dst) in df.
  assert (bounds : valid dst exit /\ Layout.represents G.ARENA_SIZE (view dst exit)).
  { destruct exit as [| | | |n]; try exact (conj (conj df I) df).
    symmetry in verdict.
    destruct (authored_core_accepted_destination_matches_reference m inp n
      (H.octet args stores dst) canonical verdict) as [_ [limit [_ [fit _]]]].
    split; [exact (conj df limit) |].
    change (4 + n <= N.to_nat (Layout.length dst)) in fit.
    destruct df as [same length]. unfold view, R.returned_layout, Layout.represents.
    cbn [Layout.cursor Layout.logical_base Layout.length]. split; lia. }
  pose proof (published_fields args after dst exit (proj1 bounds)) as bytes.
  split; [exact verdict |]. split; [exact bytes |]. split.
  - rewrite (read_view_descriptor _ _ _ _ bytes (proj2 bounds)). destruct exit; reflexivity.
  - split; [rewrite (descriptor_restore _ _ _ _ _ _ entry); exact described |].
    split; [apply publication_frame |].
    pose proof (published_backing args stores after dst pkt exit _ _ entry dest) as dest_final.
    split; [exact dest_final |]. split; [exact (published_backing args stores after dst pkt exit _ _ entry input) |].
    split; [|exact authority].
    destruct (H.resource_inputs _ _ _ _ ready) as [_ [bound [_ [_ rep]]]].
    pose proof (published_preservation args stores after dst pkt exit _ _ entry kept) as updated.
    pose proof (R.Caller.authored_caller_restoration m inp (H.octet args stores dst) canonical) as caller.
    apply (R.caller_access m _ _ _ _ d p _ canonical bound rep dest_final).
    + apply R.destination_contents; [exact canonical |exact rep |].
      change (Layout.length dst <= 2 ^ 36)%N.
      destruct df as [_ fits]. unfold arena in *. lia.
    + exact (R.resume_caller _ _ _ _ _ _ updated caller).
Qed.

(* Compare every initialized byte to the independent
   [entry observer](../toolchain/packet_entry.py#ActiveCall), including
   zeros in the high bytes of the result. *)
Definition bytes_at stores base n :=
  map (fun i => option_map N.to_nat (B.last_write stores (R.at_offset base i))) (seq 0 n).

Definition scenario m (execute : E.span -> E.span -> option (E.result * E.span))
    (before payload : list nat) cursor (expected result : list nat) :=
  let args := B.control_args in
  let stores := H.fixture before payload cursor in
  match H.prepare args stores with
  | None => False
  | Some (dst, pkt) =>
      let inp := H.snapshot args stores dst pkt in
      let st := eval_authored_core m inp in
      let after := @R.apply_writes (H.bank args dst) stores (R.start (H.origin args) dst) st inp in
      match execute (H.span args stores dst true) (H.span args stores pkt (H.packet_writable args stores)) with
      | None => False
      | Some (ret, _) =>
          let final := publish args after dst (R.observe (C.observe ret)) in
          bytes_at stores 80 (H.count dst) = map (@Some nat) before /\
          bytes_at final 80 (H.count dst) = map (@Some nat) expected /\
          bytes_at final (16 + cursor) (H.count pkt) = map (@Some nat) payload /\
          bytes_at final (output args) 52 = map (@Some nat) result
      end
  end.

Theorem result_controls :
  let args := B.control_args in
  let active := publish args H.valid H.d9 (ExitAccepted 2) in
  let empty := publish args active H.d9 (ExitAccepted 0) in
  let refused := publish args active H.d9 ExitChecksumRejected in
  B.decode_descriptor active (view_address args) false = Some (Layout.span 68 68 2) /\
  B.decode_descriptor empty (view_address args) false = Some (Layout.span 68 68 0) /\
  B.decode_descriptor refused (view_address args) false = None /\
  ~ result_bytes args H.d9 (ExitAccepted 2) ((200%N, Some 1%N) :: active) /\
  ~ result_bytes args H.d9 (ExitAccepted 2) ((169%N, Some 1%N) :: active) /\
  ~ result_bytes args H.d9 ExitChecksumRejected ((159%N, None) :: refused) /\
  ~ result_bytes args H.d9 (ExitAccepted 2) ((168%N, Some 132%N) :: active).
Proof.
  cbv zeta.
  split; [vm_compute; reflexivity |]. split; [vm_compute; reflexivity |]. split; [vm_compute; reflexivity |].
  split; [intros [fields _]; specialize (fields (Layout.ResultViewField Layout.WritePermissionField));
    vm_compute in fields; discriminate |].
  split; [intros [fields _]; specialize (fields (Layout.ResultViewField Layout.CursorField));
    vm_compute in fields; discriminate |].
  split; [intros [fields _]; specialize (fields Layout.ResultErrorCode); vm_compute in fields; discriminate |].
  intros [fields _]. specialize (fields (Layout.ResultViewField Layout.CursorField)).
  vm_compute in fields. discriminate.
Qed.

End PacketResultStorage.
