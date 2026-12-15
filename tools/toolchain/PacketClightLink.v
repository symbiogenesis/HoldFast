(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Globalenvs.
From compcert.cfrontend Require Import Ctypes Clight.
Require Import packet_authored_core PacketClight PacketClightMemory PacketClightRead.
Import ListNotations PacketAuthoredCore.

(* Resolve the [read helper](PacketClightRead.v#reader) in the program's
   own global environment. Only a later definition of the same identifier
   could mask it. Other externals may have repeated declarations. *)
Definition reader_definition (p : Clight.program) cp :=
  exists prefix suffix,
    Ctypes.prog_defs p = prefix ++ (50%positive, Gfun (Internal (reader cp))) :: suffix /\
    ~ In 50%positive (List.map fst suffix).

Theorem reader_symbol (p : Clight.program) cp :
  reader_definition p cp ->
  exists target,
    Genv.find_symbol (globalenv p) 50%positive = Some target /\
    Genv.find_def (globalenv p) target = Some (Gfun (Internal (reader cp))).
Proof.
  intros [prefix [suffix [defs last]]].
  apply (proj1 (Genv.find_def_symbol p 50%positive (Gfun (Internal (reader cp))))).
  eapply (prog_defmap_unique p prefix _ _ suffix); assumption.
Qed.

Theorem reader_unshadowed ge (caller : function) args m e le after :
  fn_vars caller = [] ->
  function_entry2 ge caller args m e le after ->
  PTree.get 50%positive e = None.
Proof.
  intros empty entered. inversion entered as [_ _ _ allocated _].
  rewrite empty in allocated. inversion allocated. reflexivity.
Qed.

(* Initialize an input descriptor according to the [span layout](../rocq/packet_span_layout.v).
   The two permission integers describe the packet bytes. These stores
   require separate write access to the descriptor during construction. *)
Definition descriptor_fields :=
  [Layout.CursorField; Layout.LogicalBaseField; Layout.LengthField;
   Layout.TagField; Layout.ReadPermissionField; Layout.WritePermissionField].

Definition field_chunk f :=
  match f with
  | Layout.CursorField | Layout.LogicalBaseField | Layout.LengthField => Mint64
  | Layout.TagField | Layout.ReadPermissionField | Layout.WritePermissionField => Mint32
  end.

Definition field_address off f := (Ptrofs.unsigned off + Z.of_N (Layout.descriptor_field_offset f))%Z.

Definition packet_field span f :=
  match f with
  | Layout.CursorField => Vlong (word (N.to_nat (Layout.cursor span)))
  | Layout.LogicalBaseField => Vlong (word (N.to_nat (Layout.logical_base span)))
  | Layout.LengthField => Vlong (word (N.to_nat (Layout.length span)))
  | Layout.TagField | Layout.ReadPermissionField => Vint Int.one
  | Layout.WritePermissionField => Vint Int.zero
  end.

Section Descriptor.
Context (cp : compartment) (s : block) (off : ptrofs) (span : Layout.Span).

Fixpoint put_fields fs (h : mem) : option mem :=
  match fs with
  | [] => Some h
  | f :: rest =>
      match Mem.store (field_chunk f) h s (field_address off f) (packet_field span f) cp with
      | Some next => put_fields rest next
      | None => None
      end
  end.

Definition descriptor_stores h m := put_fields descriptor_fields h = Some m.

Definition field_read h f :=
  Mem.load (field_chunk f) h s (field_address off f) cp = Some (packet_field span f).

Lemma put_fields_read fs h m f :
  put_fields fs h = Some m -> In f fs \/ field_read h f -> field_read m f.
Proof.
  revert h. induction fs as [|g rest IH]; intros h stored ready; cbn [put_fields] in stored.
  - injection stored as <-. now destruct ready as [[]|].
  - destruct (Mem.store _ _ _ _ _ _) as [next|] eqn:put; [|discriminate].
    apply (IH _ stored).
    assert (same : {g = f} + {g <> f}) by decide equality.
    destruct same as [->|different].
    + right. unfold field_read. rewrite (Mem.load_store_same _ _ _ _ _ _ _ put).
      destruct f; reflexivity.
    + destruct ready as [[equal|later]|loaded]; [contradiction|now left|].
      right. unfold field_read. rewrite (Mem.load_store_other _ _ _ _ _ _ _ put); [exact loaded|].
      unfold field_address.
      destruct f, g; try contradiction; cbn [field_chunk Layout.descriptor_field_offset size_chunk]; lia.
Qed.

Theorem descriptor_reads h m :
  descriptor_stores h m -> forall f, field_read m f.
Proof.
  intros stores f. eapply put_fields_read; [exact stores |left].
  destruct f; cbn; auto 7.
Qed.

Lemma put_fields_ready fs h :
  (forall f, Mem.valid_access h (field_chunk f) s (field_address off f) Writable cp) ->
  exists m, put_fields fs h = Some m.
Proof.
  revert h. induction fs as [|f rest IH]; intros h access.
  - now exists h.
  - destruct (Mem.valid_access_store _ _ _ _ _ (packet_field span f) (access f)) as [next put].
    cbn [put_fields]. rewrite put. apply IH.
    intro g. apply (Mem.store_valid_access_1 _ _ _ _ _ _ _ put). apply access.
Qed.

End Descriptor.

(* A fresh 40-byte descriptor can be initialized for every input span.
   No field has a scalar value before the corresponding stores. *)
Theorem descriptor_fresh cp s span h fresh :
  Mem.alloc h cp 0 40 = (fresh, s) ->
  (forall f, ~ field_read cp s Ptrofs.zero span fresh f) /\
  exists m, descriptor_stores cp s Ptrofs.zero span fresh m.
Proof.
  intro allocated. split.
  - intros f loaded.
    pose proof (Mem.load_alloc_same _ _ _ _ _ _ allocated _ _ _ _ loaded) as undef.
    destruct f; discriminate.
  - apply put_fields_ready.
    intro f. apply Mem.valid_access_freeable_any.
    apply (Mem.valid_access_alloc_same _ _ _ _ _ _ allocated);
      unfold field_address; rewrite Ptrofs.unsigned_zero;
      destruct f; cbn; try lia; apply Z.mod_divide; solve [lia | reflexivity].
Qed.

Theorem descriptor_cursor cp s off span h m :
  descriptor_stores cp s off span h m ->
  Mem.loadv Mint64 m (Vptr s off) cp = Some (Vlong (word (N.to_nat (Layout.cursor span)))).
Proof.
  intro written.
  pose proof (descriptor_reads cp s off span h m written Layout.CursorField) as loaded.
  unfold field_read, field_address in loaded.
  change (Z.of_N (Layout.descriptor_field_offset Layout.CursorField)) with 0%Z in loaded.
  rewrite Z.add_0_r in loaded.
  cbn [field_chunk packet_field] in loaded. unfold Mem.loadv. rewrite loaded. reflexivity.
Qed.

(* Writing the descriptor does not consume the [arena initialization](../rocq/packet_resources.v#initialized)
   required by the checksum call. Both byte contents and permissions survive. *)
Theorem descriptor_frame cp s off inp h m b arena capacity before :
  descriptor_stores cp s off (pi_packet inp) h m -> s <> b ->
  @R.initialized (bank b cp) h arena capacity inp before ->
  @R.initialized (bank b cp) m arena capacity inp before.
Proof.
  unfold descriptor_stores. generalize descriptor_fields.
  intro fs. revert h. induction fs as [|f rest IH]; intros h stored apart entry.
  - now injection stored as <-.
  - cbn [put_fields] in stored. destruct (Mem.store _ _ _ _ _ _) as [next|] eqn:put; [|discriminate].
    apply (IH _ stored apart).
    assert (same : forall a, read_byte b cp next a = read_byte b cp h a).
    { intro a. unfold read_byte. rewrite (Mem.load_store_other _ _ _ _ _ _ _ put)
        by (left; congruence). reflexivity. }
    destruct entry as [dst [pkt [dst_bytes pkt_bytes]]].
    split; [exact dst|]. split; [exact pkt|]. split.
    + intros i inside. destruct (dst_bytes i inside) as [grant bytes].
      split.
      * apply (Mem.store_valid_access_1 _ _ _ _ _ _ _ put). exact grant.
      * cbn [R.load bank]. rewrite same. exact bytes.
    + intros i inside. cbn [R.load bank]. rewrite same. apply pkt_bytes. exact inside.
Qed.
