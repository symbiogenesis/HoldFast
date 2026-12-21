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

(* The [caller](packet_entry.py#ActiveCall) sets the packet's scalar
   write bit even though the call passes the descriptor read-only. Either
   source bit is representable. These stores require separate permission
   during construction and give the validator no write authority. *)
Definition descriptor_fields :=
  [Layout.CursorField; Layout.LogicalBaseField; Layout.LengthField;
   Layout.TagField; Layout.ReadPermissionField; Layout.WritePermissionField].

Definition field_chunk f :=
  match f with
  | Layout.CursorField | Layout.LogicalBaseField | Layout.LengthField => Mint64
  | Layout.TagField | Layout.ReadPermissionField | Layout.WritePermissionField => Mint32
  end.

Definition field_address off f := (Ptrofs.unsigned off + Z.of_N (Layout.descriptor_field_offset f))%Z.

Definition packet_field span (write_bit : bool) f :=
  match f with
  | Layout.CursorField => Vlong (word (N.to_nat (Layout.cursor span)))
  | Layout.LogicalBaseField => Vlong (word (N.to_nat (Layout.logical_base span)))
  | Layout.LengthField => Vlong (word (N.to_nat (Layout.length span)))
  | Layout.TagField | Layout.ReadPermissionField => Vint Int.one
  | Layout.WritePermissionField => Vint (if write_bit then Int.one else Int.zero)
  end.

Section Descriptor.
Context (cp : compartment) (s : block) (off : ptrofs) (span : Layout.Span).

Fixpoint put_fields write_bit fs (h : mem) : option mem :=
  match fs with
  | [] => Some h
  | f :: rest =>
      match Mem.store (field_chunk f) h s (field_address off f) (packet_field span write_bit f) cp with
      | Some next => put_fields write_bit rest next
      | None => None
      end
  end.

Definition descriptor_stores h m := exists bit, put_fields bit descriptor_fields h = Some m.

Definition scalar_read write_bit h f :=
  Mem.load (field_chunk f) h s (field_address off f) cp = Some (packet_field span write_bit f).

Definition field_read h f :=
  Mem.load (field_chunk f) h s (field_address off f) cp = Some (packet_field span false f).

Lemma put_fields_read write_bit fs h m f :
  put_fields write_bit fs h = Some m -> In f fs \/ scalar_read write_bit h f -> scalar_read write_bit m f.
Proof.
  revert h. induction fs as [|g rest IH]; intros h stored ready; cbn [put_fields] in stored.
  - injection stored as <-. now destruct ready as [[]|].
  - destruct (Mem.store _ _ _ _ _ _) as [next|] eqn:put; [|discriminate].
    apply (IH _ stored).
    assert (same : {g = f} + {g <> f}) by decide equality.
    destruct same as [->|different].
    + right. unfold scalar_read. rewrite (Mem.load_store_same _ _ _ _ _ _ _ put).
      destruct f; reflexivity.
    + destruct ready as [[equal|later]|loaded]; [contradiction|now left|].
      right. unfold scalar_read. rewrite (Mem.load_store_other _ _ _ _ _ _ _ put); [exact loaded|].
      unfold field_address.
      destruct f, g; try contradiction; cbn [field_chunk Layout.descriptor_field_offset size_chunk]; lia.
Qed.

Theorem descriptor_reads bit h m :
  put_fields bit descriptor_fields h = Some m -> forall f, scalar_read bit m f.
Proof.
  intros stores f. eapply put_fields_read; [exact stores |left].
  destruct f; cbn; auto 7.
Qed.

Lemma coordinate h m f :
  descriptor_stores h m -> f <> Layout.WritePermissionField -> field_read m f.
Proof.
  intros [bit stores] fixed. pose proof (descriptor_reads _ _ _ stores f) as value.
  destruct f; try contradiction; exact value.
Qed.

Lemma put_fields_ready write_bit fs h :
  (forall f, Mem.valid_access h (field_chunk f) s (field_address off f) Writable cp) ->
  exists m, put_fields write_bit fs h = Some m.
Proof.
  revert h. induction fs as [|f rest IH]; intros h access.
  - now exists h.
  - destruct (Mem.valid_access_store _ _ _ _ _ (packet_field span write_bit f) (access f)) as [next put].
    cbn [put_fields]. rewrite put. apply IH.
    intro g. apply (Mem.store_valid_access_1 _ _ _ _ _ _ _ put). apply access.
Qed.

End Descriptor.

(* A fresh 40-byte descriptor can be initialized for every input span.
   No field has a scalar value before the corresponding stores. *)
Theorem descriptor_fresh cp s span h fresh bit :
  Mem.alloc h cp 0 40 = (fresh, s) ->
  (forall f, ~ scalar_read cp s Ptrofs.zero span bit fresh f) /\
  exists m, put_fields cp s Ptrofs.zero span bit descriptor_fields fresh = Some m /\
    Mem.load Mint32 m s 32 cp = Some (Vint (if bit then Int.one else Int.zero)) /\
    ~ scalar_read cp s Ptrofs.zero span (negb bit) m Layout.WritePermissionField.
Proof.
  intro allocated. split.
  - intros f loaded.
    pose proof (Mem.load_alloc_same _ _ _ _ _ _ allocated _ _ _ _ loaded) as undef.
    destruct f; discriminate.
  - destruct (put_fields_ready cp s Ptrofs.zero span bit descriptor_fields fresh) as [m stored].
    { intro f. apply Mem.valid_access_freeable_any.
    apply (Mem.valid_access_alloc_same _ _ _ _ _ _ allocated);
      unfold field_address; rewrite Ptrofs.unsigned_zero;
      destruct f; cbn; try lia; apply Z.mod_divide; solve [lia | reflexivity]. }
    exists m. split; [exact stored|].
    pose proof (descriptor_reads _ _ _ _ _ _ _ stored Layout.WritePermissionField) as flag.
    unfold scalar_read, field_address in flag |- *. rewrite Ptrofs.unsigned_zero in flag |- *.
    split; [exact flag|]. intro wrong. rewrite flag in wrong. destruct bit; discriminate.
Qed.

Theorem descriptor_cursor cp s off span h m :
  descriptor_stores cp s off span h m ->
  Mem.loadv Mint64 m (Vptr s off) cp = Some (Vlong (word (N.to_nat (Layout.cursor span)))).
Proof.
  intro written.
  pose proof (coordinate cp s off span h m Layout.CursorField written ltac:(discriminate)) as loaded.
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
  intros [bit stores]. revert stores. generalize descriptor_fields.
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
