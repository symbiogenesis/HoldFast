(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool NArith.NArith Lia.

Open Scope N_scope.

(* The byte extent relation from [Foreign entry](../../docs/language/first-release.md#foreign-entry).
   The caller supplies the arena, descriptor authority, and decoded fields. *)
Module PacketSpanLayout.

Inductive DescriptorField :=
  | CursorField | LogicalBaseField | LengthField
  | TagField | ReadPermissionField | WritePermissionField.

Definition descriptor_field_offset (field : DescriptorField) : N :=
  match field with
  | CursorField => 0
  | LogicalBaseField => 8
  | LengthField => 16
  | TagField => 24
  | ReadPermissionField => 28
  | WritePermissionField => 32
  end.

Definition descriptor_field_width (field : DescriptorField) : N :=
  match field with
  | CursorField | LogicalBaseField | LengthField => 8
  | TagField | ReadPermissionField | WritePermissionField => 4
  end.

Record DescriptorCapability := descriptor_capability {
  descriptor_cap_base : N;
  descriptor_address : N;
  descriptor_cap_end : N;
  descriptor_live : Prop;
  descriptor_can_read : Prop;
}.

Definition aligned (address width : N) : Prop :=
  exists slot, address = width * slot.

Definition descriptor_covers (cap : DescriptorCapability) (offset width : N) : Prop :=
  descriptor_cap_base cap <= descriptor_address cap + offset /\
  descriptor_address cap + offset + width <= descriptor_cap_end cap /\
  descriptor_cap_end cap <= 2 ^ 36.

Definition descriptor_entry_valid (cap : DescriptorCapability) (initialized : N -> Prop) : Prop :=
  descriptor_live cap /\ descriptor_can_read cap /\
  aligned (descriptor_address cap) 8 /\ descriptor_covers cap 0 40 /\
  forall index, index < 36 -> initialized (descriptor_address cap + index).

Definition descriptor_field_readable (cap : DescriptorCapability) (initialized : N -> Prop)
    (field : DescriptorField) : Prop :=
  let offset := descriptor_field_offset field in
  let width := descriptor_field_width field in
  descriptor_live cap /\ descriptor_can_read cap /\
  aligned (descriptor_address cap + offset) width /\ descriptor_covers cap offset width /\
  forall index, index < width -> initialized (descriptor_address cap + offset + index).

Theorem pre_metadata_descriptor_fields_readable : forall cap initialized field,
  descriptor_entry_valid cap initialized -> descriptor_field_readable cap initialized field.
Proof.
  intros cap initialized field
    [Hlive [Hread [[slot Haligned] [[Hbase [Hend Hlimit]] Hinitialized]]]].
  assert (Hfield : descriptor_field_offset field + descriptor_field_width field <= 36).
  { destruct field; vm_compute; discriminate. }
  unfold descriptor_field_readable, descriptor_covers.
  split; [exact Hlive |].
  split; [exact Hread |].
  split.
  - unfold aligned. destruct field; cbn [descriptor_field_offset descriptor_field_width];
      [exists slot | exists (slot + 1) | exists (slot + 2) |
       exists (2 * slot + 6) | exists (2 * slot + 7) | exists (2 * slot + 8)]; lia.
  - split.
    + repeat split; lia.
    + intros index Hindex.
      replace (descriptor_address cap + descriptor_field_offset field + index)
        with (descriptor_address cap + (descriptor_field_offset field + index)) by lia.
      apply Hinitialized. lia.
Qed.

Example truncated_descriptor_bounds_refuse :
  let initialized := fun address => 64 <= address < 100 in
  descriptor_entry_valid (descriptor_capability 64 64 104 True True) initialized /\
  ~ descriptor_entry_valid (descriptor_capability 64 64 100 True True) initialized /\
  ~ descriptor_entry_valid (descriptor_capability 64 64 96 True True) initialized /\
  ~ descriptor_field_readable (descriptor_capability 64 64 96 True True) initialized WritePermissionField.
Proof.
  unfold descriptor_entry_valid, descriptor_field_readable, descriptor_covers, aligned.
  cbn [descriptor_cap_base descriptor_address descriptor_cap_end descriptor_live descriptor_can_read
       descriptor_field_offset descriptor_field_width].
  split.
  - split; [exact I |]. split; [exact I |].
    split; [exists 8; reflexivity |].
    split; [repeat split; lia |].
    intros index Hindex. lia.
  - split; [| split]; intros [_ [_ [_ [[_ [Hsize _]] _]]]]; lia.
Qed.

Record Span := span {
  cursor : N;
  logical_base : N;
  length : N;
}.

Definition represents (arena_length : N) (s : Span) : Prop :=
  cursor s = logical_base s /\ cursor s + length s <= arena_length.

Definition disjoint_test (dst pkt : Span) : bool :=
  if (length dst =? 0) || (length pkt =? 0) then true
  else if logical_base dst <=? logical_base pkt
       then length dst <=? logical_base pkt - logical_base dst
       else length pkt <=? logical_base dst - logical_base pkt.

Definition framing_test (dst pkt : Span) : bool :=
  (8 <=? length dst) && (4 <=? length pkt) && disjoint_test dst pkt.

Definition backing_byte (arena : N) (s : Span) (address : N) : Prop :=
  arena + cursor s <= address < arena + cursor s + length s.

Theorem represented_backing_byte : forall arena arena_length s index,
  represents arena_length s -> arena + arena_length <= 2 ^ 36 -> index < length s ->
  arena + cursor s + index = arena + logical_base s + index /\
  arena <= arena + cursor s + index < arena + arena_length /\
  arena + cursor s + index < 2 ^ 36.
Proof.
  intros arena arena_length [cursor base len] index [Hcursor Hfit] Harena Hindex.
  cbn in *. subst base. split; [reflexivity | lia].
Qed.

Theorem represented_fill_byte : forall arena arena_length s off count i,
  represents arena_length s -> arena + arena_length <= 2 ^ 36 ->
  off + count <= length s -> i < count ->
  backing_byte arena s (arena + cursor s + off + i) /\
  arena + cursor s + off + i = arena + logical_base s + off + i /\
  arena + cursor s + off + i < arena + arena_length /\
  arena + cursor s + off + i < 2 ^ 36.
Proof.
  intros arena arena_length s off count i Hrep Hlimit Hrange Hi.
  pose proof (represented_backing_byte arena arena_length s (off + i)
    Hrep Hlimit ltac:(lia)) as Hbyte.
  unfold backing_byte. lia.
Qed.

Theorem represented_slice : forall arena arena_length s off count,
  represents arena_length s -> off + count <= length s ->
  let sub := span (cursor s + off) (logical_base s + off) count in
  represents arena_length sub /\
  forall address, backing_byte arena sub address -> backing_byte arena s address.
Proof.
  intros arena arena_length s off count [Hcursor Hfit] Hrange.
  unfold represents, backing_byte. cbn [cursor logical_base length].
  split; [lia | intros address Haddress; lia].
Qed.

Record SpanMetadata := span_metadata {
  extent : Span;
  tagged : bool;
  read_bit : bool;
  write_bit : bool;
}.

Definition restrict_metadata (s : SpanMetadata) (invalidate : bool) :=
  span_metadata (extent s) (tagged s && negb invalidate) (read_bit s && negb invalidate) false.

Theorem restricted_metadata_authority : forall arena s invalidate,
  let restricted := restrict_metadata s invalidate in
  write_bit restricted = false /\
  tagged restricted = (if invalidate then false else tagged s) /\
  read_bit restricted = (if invalidate then false else read_bit s) /\
  (tagged restricted && read_bit restricted) = (tagged s && read_bit s && negb invalidate) /\
  forall address, backing_byte arena (extent restricted) address <-> backing_byte arena (extent s) address.
Proof.
  intros arena [region [] [] writable] []; cbn; intuition.
Qed.

Theorem logical_disjoint_matches_backing : forall arena arena_length dst pkt,
  represents arena_length dst -> represents arena_length pkt ->
  disjoint_test dst pkt = true <->
  forall address, backing_byte arena dst address -> ~ backing_byte arena pkt address.
Proof.
  intros arena arena_length [dc db dl] [pc pb pl] [Hdst _] [Hpkt _].
  cbn in Hdst, Hpkt. subst db pb.
  unfold disjoint_test, backing_byte.
  cbn [cursor logical_base length].
  destruct ((dl =? 0) || (pl =? 0)) eqn:empty.
  { apply orb_true_iff in empty as [empty | empty]; apply N.eqb_eq in empty;
      split; intros; try reflexivity; lia. }
  apply orb_false_iff in empty as [Hd Hp].
  apply N.eqb_neq in Hd, Hp.
  destruct (dc <=? pc) eqn:order.
  - apply N.leb_le in order. rewrite N.leb_le.
    split; [intros H address Hdst Hpkt; lia |].
    intros disjoint. destruct (N.le_gt_cases dl (pc - dc)) as [H | H]; [exact H |].
    exfalso. apply (disjoint (arena + pc)); lia.
  - apply N.leb_gt in order. rewrite N.leb_le.
    split; [intros H address Hdst Hpkt; lia |].
    intros disjoint. destruct (N.le_gt_cases pl (dc - pc)) as [H | H]; [exact H |].
    exfalso. apply (disjoint (arena + dc)); lia.
Qed.

Theorem framing_accepts_disjoint_backing : forall arena arena_length dst pkt,
  represents arena_length dst -> represents arena_length pkt ->
  framing_test dst pkt = true ->
  8 <= length dst /\ 4 <= length pkt /\
  forall address, backing_byte arena dst address -> ~ backing_byte arena pkt address.
Proof.
  intros arena arena_length dst pkt Hdst Hpkt Hframe.
  unfold framing_test in Hframe.
  apply andb_true_iff in Hframe as [Hsize Hdisjoint].
  apply andb_true_iff in Hsize as [Hlen_dst Hlen_pkt].
  apply N.leb_le in Hlen_dst, Hlen_pkt.
  split; [exact Hlen_dst | split; [exact Hlen_pkt |]].
  apply (proj1 (logical_disjoint_matches_backing arena arena_length dst pkt Hdst Hpkt)).
  exact Hdisjoint.
Qed.

Example valid_short_reaches_framing_refusal :
  represents 136 (span 64 64 8) /\ represents 136 (span 128 128 3) /\
  framing_test (span 64 64 8) (span 128 128 3) = false.
Proof. vm_compute. repeat split; discriminate || reflexivity. Qed.

Example valid_overlap_reaches_framing_refusal :
  represents 136 (span 64 64 8) /\ represents 136 (span 68 68 8) /\
  framing_test (span 64 64 8) (span 68 68 8) = false.
Proof. vm_compute. repeat split; discriminate || reflexivity. Qed.

Example mismatched_cursor_breaks_the_representation :
  ~ represents 136 (span 68 128 8) /\
  framing_test (span 64 64 8) (span 68 128 8) = true /\
  backing_byte 0 (span 64 64 8) 68 /\ backing_byte 0 (span 68 128 8) 68.
Proof. vm_compute. repeat split; try (intros [H _]; discriminate); discriminate || reflexivity. Qed.

(* The four call objects in [Foreign entry](../../docs/language/first-release.md#foreign-entry).
   Installation supplies these premises for each admitted caller before control reaches the validator. *)
Record CallArgument := call_argument {
  argument_capability : DescriptorCapability;
  argument_can_write : Prop; (* Store authority available through the caller loan. *)
}.

Record PacketCall := packet_call {
  arena_argument : CallArgument;
  result_argument : CallArgument;
  destination_argument : CallArgument;
  packet_argument : CallArgument;
  arena_length : N;
}.

Definition argument_address (arg : CallArgument) : N :=
  descriptor_address (argument_capability arg).

Definition separate_objects (left : CallArgument) (left_size : N)
    (right : CallArgument) (right_size : N) : Prop :=
  argument_address left + left_size <= argument_address right \/
  argument_address right + right_size <= argument_address left.

Definition separate_call_objects (call : PacketCall) : Prop :=
  separate_objects (arena_argument call) (arena_length call) (result_argument call) 56 /\
  separate_objects (arena_argument call) (arena_length call) (destination_argument call) 40 /\
  separate_objects (arena_argument call) (arena_length call) (packet_argument call) 40 /\
  separate_objects (result_argument call) 56 (destination_argument call) 40 /\
  separate_objects (result_argument call) 56 (packet_argument call) 40 /\
  separate_objects (destination_argument call) 40 (packet_argument call) 40.

Record protected_entry_inputs (call : PacketCall) (initialized : N -> Prop) (dst pkt : Span) : Prop := {
  arena_live : descriptor_live (argument_capability (arena_argument call));
  arena_readable : descriptor_can_read (argument_capability (arena_argument call));
  arena_writable : argument_can_write (arena_argument call);
  arena_object_bounds : descriptor_covers (argument_capability (arena_argument call)) 0 (arena_length call);
  result_live : descriptor_live (argument_capability (result_argument call));
  result_writable : argument_can_write (result_argument call);
  result_aligned : aligned (argument_address (result_argument call)) 8;
  result_object_bounds : descriptor_covers (argument_capability (result_argument call)) 0 56;
  destination_descriptor_valid : descriptor_entry_valid (argument_capability (destination_argument call)) initialized;
  destination_descriptor_writable : argument_can_write (destination_argument call);
  packet_descriptor_valid : descriptor_entry_valid (argument_capability (packet_argument call)) initialized;
  packet_descriptor_read_only : ~ argument_can_write (packet_argument call);
  call_objects_separate : separate_call_objects call;
  destination_representation : represents (arena_length call) dst;
  packet_representation : represents (arena_length call) pkt;
}.

Definition guard_precedes (left : CallArgument) (size : N) (right : CallArgument) : Prop :=
  (argument_address left + size) mod (2 ^ 64) <= argument_address right.

(* Abstract facts for the [development guard](../toolchain/packet_protected.py).
   The target interpretation must supply live authority and address-space bounds
   when relating the recorded capability checks to these facts. *)
Record guarded_object (arg : CallArgument) (size : N) : Prop := {
  guard_live : descriptor_live (argument_capability arg);
  guard_read : descriptor_can_read (argument_capability arg);
  guard_aligned : aligned (argument_address arg) 8;
  guard_base : descriptor_cap_base (argument_capability arg) = argument_address arg;
  guard_extent : descriptor_cap_end (argument_capability arg) = argument_address arg + size;
  guard_address_limit : descriptor_cap_end (argument_capability arg) <= 2 ^ 36;
}.

Lemma guard_extent_covers : forall arg size,
  guarded_object arg size -> descriptor_covers (argument_capability arg) 0 size.
Proof.
  intros arg size [_ _ _ Hbase Hend Hlimit].
  unfold descriptor_covers, argument_address in *. repeat split; lia.
Qed.

Lemma guard_precedes_without_wrap : forall left size right,
  guarded_object left size -> guard_precedes left size right ->
  argument_address left + size <= argument_address right.
Proof.
  intros left size right [_ _ _ _ Hend Hlimit] Horder.
  unfold guard_precedes in Horder.
  assert (Hwidth : (2 ^ 36 < 2 ^ 64)) by (vm_compute; reflexivity).
  rewrite N.mod_small in Horder by lia.
  exact Horder.
Qed.

Lemma guarded_descriptor_valid : forall arg initialized,
  guarded_object arg 40 ->
  (forall index, index < 36 -> initialized (argument_address arg + index)) ->
  descriptor_entry_valid (argument_capability arg) initialized.
Proof.
  intros arg initialized Hguard Hinitialized.
  pose proof (guard_extent_covers _ _ Hguard) as Hcovers.
  destruct Hguard as [Hlive Hread Haligned _ _ _].
  exact (conj Hlive (conj Hread (conj Haligned (conj Hcovers Hinitialized)))).
Qed.

Theorem development_guard_establishes_entry : forall call initialized dst pkt,
  guarded_object (arena_argument call) (arena_length call) ->
  guarded_object (result_argument call) 56 ->
  guarded_object (destination_argument call) 40 ->
  guarded_object (packet_argument call) 40 ->
  guard_precedes (arena_argument call) (arena_length call) (result_argument call) ->
  guard_precedes (result_argument call) 56 (destination_argument call) ->
  guard_precedes (destination_argument call) 40 (packet_argument call) ->
  argument_can_write (arena_argument call) ->
  argument_can_write (result_argument call) ->
  argument_can_write (destination_argument call) ->
  ~ argument_can_write (packet_argument call) ->
  (forall index, index < 36 -> initialized (argument_address (destination_argument call) + index)) ->
  (forall index, index < 36 -> initialized (argument_address (packet_argument call) + index)) ->
  represents (arena_length call) dst -> represents (arena_length call) pkt ->
  protected_entry_inputs call initialized dst pkt.
Proof.
  intros call initialized dst pkt Harena Hresult Hdst Hpkt Har Hrd Hdp
    Haw Hrw Hdw Hpw Hdi Hpi Hdr Hpr.
  constructor; try assumption.
  - exact (guard_live _ _ Harena).
  - exact (guard_read _ _ Harena).
  - exact (guard_extent_covers _ _ Harena).
  - exact (guard_live _ _ Hresult).
  - exact (guard_aligned _ _ Hresult).
  - exact (guard_extent_covers _ _ Hresult).
  - exact (guarded_descriptor_valid _ _ Hdst Hdi).
  - exact (guarded_descriptor_valid _ _ Hpkt Hpi).
  - apply (guard_precedes_without_wrap _ _ _ Harena) in Har.
    apply (guard_precedes_without_wrap _ _ _ Hresult) in Hrd.
    apply (guard_precedes_without_wrap _ _ _ Hdst) in Hdp.
    unfold separate_call_objects, separate_objects. repeat split; left; lia.
Qed.

Example wrapped_guard_order_allows_overlap_without_address_limit :
  let address := 2 ^ 64 - 32 in
  let arg := call_argument (descriptor_capability address address (address + 40) True True) True in
  guard_precedes arg 40 arg /\ ~ separate_objects arg 40 arg 40.
Proof.
  vm_compute. split; [discriminate | intros [H | H]; exact (H eq_refl)].
Qed.

Definition backing_access_in_bounds (call : PacketCall) (s : Span) : Prop :=
  forall index, index < length s ->
  descriptor_covers (argument_capability (arena_argument call)) (cursor s + index) 1.

Theorem protected_entry_metadata_and_backing : forall call initialized dst pkt,
  protected_entry_inputs call initialized dst pkt ->
  (forall field,
    descriptor_field_readable (argument_capability (destination_argument call)) initialized field /\
    descriptor_field_readable (argument_capability (packet_argument call)) initialized field) /\
  backing_access_in_bounds call dst /\ backing_access_in_bounds call pkt.
Proof.
  intros call initialized dst pkt Hentry.
  assert (Hfits : forall s, represents (arena_length call) s -> backing_access_in_bounds call s).
  {
    intros s [_ Hextent] index Hindex.
    pose proof (arena_object_bounds _ _ _ _ Hentry) as [Hbase [Hbound Hlimit]].
    unfold descriptor_covers.
    repeat split; lia.
  }
  split.
  - intro field. split; apply pre_metadata_descriptor_fields_readable.
    + exact (destination_descriptor_valid _ _ _ _ Hentry).
    + exact (packet_descriptor_valid _ _ _ _ Hentry).
  - split; apply Hfits.
    + exact (destination_representation _ _ _ _ Hentry).
    + exact (packet_representation _ _ _ _ Hentry).
Qed.

Definition example_call_argument (address cap_end : N) (writable : Prop) : CallArgument :=
  call_argument (descriptor_capability address address cap_end True True) writable.

Lemma example_guarded_argument : forall address size writable,
  aligned address 8 -> address + size <= 2 ^ 36 ->
  guarded_object (example_call_argument address (address + size) writable) size.
Proof.
  intros address size writable Haligned Hend.
  constructor; cbn [example_call_argument argument_address argument_capability
    descriptor_live descriptor_can_read descriptor_cap_base descriptor_address descriptor_cap_end];
    try reflexivity; assumption || exact I.
Qed.

Definition example_call (dst_address pkt_cap_end : N) (result_write : Prop) : PacketCall :=
  packet_call (example_call_argument 0 136 True) (example_call_argument 160 216 result_write)
    (example_call_argument dst_address (dst_address + 40) True)
    (example_call_argument 256 pkt_cap_end False) 136.

Definition example_metadata_initialized (dst_address address : N) : Prop :=
  dst_address <= address < dst_address + 36 \/ 256 <= address < 292.

Example protected_entry_short_and_overlap_reach_framing :
  let call := example_call 216 296 True in
  let dst := span 64 64 8 in
  let short := span 128 128 3 in
  let overlap := span 68 68 8 in
  (protected_entry_inputs call (example_metadata_initialized 216) dst short /\ framing_test dst short = false) /\
  (protected_entry_inputs call (example_metadata_initialized 216) dst overlap /\ framing_test dst overlap = false).
Proof.
  cbn.
  assert (Hentry : forall pkt, represents 136 pkt ->
    protected_entry_inputs (example_call 216 296 True) (example_metadata_initialized 216) (span 64 64 8) pkt).
  {
    intros pkt Hpkt.
    apply development_guard_establishes_entry.
    - apply (example_guarded_argument 0 136 True); [exists 0; reflexivity | vm_compute; discriminate].
    - apply (example_guarded_argument 160 56 True); [exists 20; reflexivity | vm_compute; discriminate].
    - apply (example_guarded_argument 216 40 True); [exists 27; reflexivity | vm_compute; discriminate].
    - apply (example_guarded_argument 256 40 False); [exists 32; reflexivity | vm_compute; discriminate].
    - vm_compute. discriminate.
    - vm_compute. discriminate.
    - vm_compute. discriminate.
    - exact I.
    - exact I.
    - exact I.
    - exact (fun impossible : False => impossible).
    - intros index Hindex. left.
      cbv [argument_address example_call_argument example_call destination_argument
        argument_capability descriptor_address]. lia.
    - intros index Hindex. right.
      cbv [argument_address example_call_argument example_call packet_argument
        argument_capability descriptor_address]. lia.
    - vm_compute. split; discriminate || reflexivity.
    - exact Hpkt.
  }
  split; split; try reflexivity; apply Hentry; vm_compute; split; discriminate || reflexivity.
Qed.

Example protected_entry_objects_refuse :
  let dst := span 64 64 8 in
  let pkt := span 128 128 3 in
  ~ protected_entry_inputs (example_call 216 288 True) (example_metadata_initialized 216) dst pkt /\
  ~ protected_entry_inputs (example_call 208 296 True) (example_metadata_initialized 208) dst pkt /\
  ~ protected_entry_inputs (example_call 216 296 False) (example_metadata_initialized 216) dst pkt /\
  ~ protected_entry_inputs (example_call 216 296 True)
      (fun address => example_metadata_initialized 216 address /\ address <> 291) dst pkt.
Proof.
  cbn. split; [| split; [| split]]; intro Hentry.
  - pose proof (packet_descriptor_valid _ _ _ _ Hentry) as [_ [_ [_ [[_ [Hend _]] _]]]].
    cbn in Hend. lia.
  - pose proof (call_objects_separate _ _ _ _ Hentry) as [_ [_ [_ [Haligned _]]]].
    cbn in Haligned. unfold separate_objects, argument_address in Haligned. cbn in Haligned. lia.
  - exact (result_writable _ _ _ _ Hentry).
  - pose proof (packet_descriptor_valid _ _ _ _ Hentry) as [_ [_ [_ [_ Hinitialized]]]].
    specialize (Hinitialized 35 ltac:(lia)).
    destruct Hinitialized as [_ Hmissing]. apply Hmissing. reflexivity.
Qed.

Inductive ResultField :=
  | ResultOkFlag
  | ResultErrorCode
  | ResultCopiedBytes
  | ResultViewField (field : DescriptorField).

Definition result_field_offset (field : ResultField) : N :=
  match field with
  | ResultOkFlag => 0
  | ResultErrorCode => 4
  | ResultCopiedBytes => 8
  | ResultViewField f => 16 + descriptor_field_offset f
  end.

Definition result_field_width (field : ResultField) : N :=
  match field with
  | ResultOkFlag | ResultErrorCode => 4
  | ResultCopiedBytes => 8
  | ResultViewField f => descriptor_field_width f
  end.

Definition result_field_writable (call : PacketCall) (field : ResultField) : Prop :=
  let offset := result_field_offset field in
  let width := result_field_width field in
  descriptor_live (argument_capability (result_argument call)) /\
  argument_can_write (result_argument call) /\
  aligned (argument_address (result_argument call) + offset) width /\
  descriptor_covers (argument_capability (result_argument call)) offset width.

Definition result_byte (call : PacketCall) (address : N) : Prop :=
  argument_address (result_argument call) <= address < argument_address (result_argument call) + 52.

Theorem result_fields_writable_and_disjoint : forall call initialized dst pkt,
  protected_entry_inputs call initialized dst pkt ->
  (forall field, result_field_writable call field) /\
  forall address, result_byte call address ->
    ~ (argument_address (arena_argument call) <= address <
       argument_address (arena_argument call) + arena_length call) /\
    ~ (argument_address (destination_argument call) <= address <
       argument_address (destination_argument call) + 40) /\
    ~ (argument_address (packet_argument call) <= address <
       argument_address (packet_argument call) + 40).
Proof.
  intros call initialized dst pkt Hentry.
  split.
  - intro field.
    pose proof (result_live _ _ _ _ Hentry) as Hlive.
    pose proof (result_writable _ _ _ _ Hentry) as Hwrite.
    pose proof (result_aligned _ _ _ _ Hentry) as [slot Haligned].
    pose proof (result_object_bounds _ _ _ _ Hentry) as [Hbase [Hend Hlimit]].
    assert (Hbound : result_field_offset field + result_field_width field <= 52).
    { destruct field as [| | | []]; vm_compute; discriminate. }
    unfold result_field_writable, descriptor_covers, argument_address in *.
    split; [exact Hlive |].
    split; [exact Hwrite |].
    split.
    + unfold aligned.
      destruct field as [| | | []];
        cbn [result_field_offset result_field_width descriptor_field_offset descriptor_field_width];
        [exists (2 * slot) | exists (2 * slot + 1) | exists (slot + 1) |
         exists (slot + 2) | exists (slot + 3) | exists (slot + 4) |
         exists (2 * slot + 10) | exists (2 * slot + 11) | exists (2 * slot + 12)]; lia.
    + repeat split; lia.
  - intros address [Hlo Hhi].
    pose proof (call_objects_separate _ _ _ _ Hentry) as [Har [_ [_ [Hrd [Hrp _]]]]].
    unfold separate_objects in Har, Hrd, Hrp.
    repeat split; lia.
Qed.

Example truncated_result_bounds_refuse :
  let dst := span 64 64 8 in
  let pkt := span 128 128 3 in
  let bad_result := call_argument (descriptor_capability 160 160 212 True True) True in
  let bad_call := packet_call (example_call_argument 0 136 True) bad_result
    (example_call_argument 216 256 True) (example_call_argument 256 296 False) 136 in
  let short_result := call_argument (descriptor_capability 160 160 208 True True) True in
  let short_call := packet_call (example_call_argument 0 136 True) short_result
    (example_call_argument 216 256 True) (example_call_argument 256 296 False) 136 in
  ~ protected_entry_inputs bad_call (example_metadata_initialized 216) dst pkt /\
  ~ result_field_writable short_call (ResultViewField WritePermissionField).
Proof.
  split.
  - intro Hentry.
    pose proof (result_object_bounds _ _ _ _ Hentry) as [_ [Hend _]].
    cbn in Hend. lia.
  - intros [_ [_ [_ [_ [Hend _]]]]].
    cbn in Hend. lia.
Qed.

Definition returned_payload_view (dst : Span) (payload_len : N) : Span :=
  span (cursor dst + 4) (logical_base dst + 4) payload_len.

Definition returned_view_authority (call : PacketCall) (dst pkt view : Span)
    (view_can_read view_can_write : Prop) : Prop :=
  view_can_read /\ ~ view_can_write /\
  represents (arena_length call) view /\
  backing_access_in_bounds call view /\
  (forall addr, backing_byte (argument_address (arena_argument call)) view addr ->
    backing_byte (argument_address (arena_argument call)) dst addr /\
    argument_address (arena_argument call) + cursor dst + 4 <= addr) /\
  (forall addr, backing_byte (argument_address (arena_argument call)) view addr ->
    ~ backing_byte (argument_address (arena_argument call)) pkt addr).

Theorem returned_view_narrowing_sound : forall call initialized dst pkt payload_len,
  protected_entry_inputs call initialized dst pkt ->
  framing_test dst pkt = true ->
  payload_len <= 4 ->
  4 + payload_len <= length dst ->
  returned_view_authority call dst pkt (returned_payload_view dst payload_len) True False.
Proof.
  intros call initialized dst pkt payload_len Hentry Hframe Hmax Hfit.
  pose proof (destination_representation _ _ _ _ Hentry) as [Hcur_dst Hlen_dst].
  pose proof (packet_representation _ _ _ _ Hentry) as Hpkt_rep.
  pose proof (arena_object_bounds _ _ _ _ Hentry) as [Hbase [Hend Hlimit]].
  pose proof (framing_accepts_disjoint_backing
    (argument_address (arena_argument call)) (arena_length call) dst pkt
    (conj Hcur_dst Hlen_dst) Hpkt_rep Hframe) as [_ [_ Hdisj]].
  assert (Hview_rep : represents (arena_length call) (returned_payload_view dst payload_len)).
  { unfold represents, returned_payload_view. cbn [cursor logical_base length]. lia. }
  unfold returned_view_authority.
  split; [exact I |].
  split; [exact (fun impossible : False => impossible) |].
  split; [exact Hview_rep |].
  split.
  - intros index Hindex.
    unfold returned_payload_view in Hindex. cbn [length] in Hindex.
    unfold descriptor_covers, returned_payload_view. cbn [cursor].
    repeat split; lia.
  - split.
    + intros addr Haddr.
      unfold backing_byte, returned_payload_view in Haddr. cbn [cursor length] in Haddr.
      unfold backing_byte. lia.
    + intros addr Haddr.
      unfold backing_byte, returned_payload_view in Haddr. cbn [cursor length] in Haddr.
      apply Hdisj. unfold backing_byte. lia.
Qed.

Example returned_view_refuses_write_or_packet_origin :
  let call := example_call 216 296 True in
  let dst := span 64 64 8 in
  let pkt := span 128 128 8 in
  ~ returned_view_authority call dst pkt (returned_payload_view dst 4) True True /\
  ~ returned_view_authority call dst pkt (span 132 132 4) True False.
Proof.
  cbn. split.
  - intros [_ [Hno_write _]]. apply Hno_write. exact I.
  - intros [_ [_ [_ [_ [Hin_dst _]]]]].
    specialize (Hin_dst 132).
    assert (Hbyte : backing_byte 0 (span 132 132 4) 132) by (unfold backing_byte; cbn; lia).
    destruct (Hin_dst Hbyte) as [[_ Hout] _].
    cbn in Hout. lia.
Qed.

Example guard_refuses_writable_packet_and_misaligned_or_shifted_cursor :
  let dst := span 64 64 8 in
  let pkt := span 128 128 3 in
  let writable_pkt := call_argument (descriptor_capability 256 256 296 True True) True in
  let writable_pkt_call := packet_call (example_call_argument 0 136 True)
    (example_call_argument 160 216 True) (example_call_argument 216 256 True) writable_pkt 136 in
  let misaligned_arg := call_argument (descriptor_capability 260 260 300 True True) False in
  let shifted_arg := call_argument (descriptor_capability 256 264 296 True True) False in
  ~ protected_entry_inputs writable_pkt_call (example_metadata_initialized 216) dst pkt /\
  ~ guarded_object misaligned_arg 40 /\
  ~ guarded_object shifted_arg 40 /\
  ~ guard_precedes (example_call_argument 256 296 True) 40 (example_call_argument 216 256 False).
Proof.
  cbn. split; [| split; [| split]].
  - intro Hentry. apply (packet_descriptor_read_only _ _ _ _ Hentry). exact I.
  - intros [_ _ [slot Haligned] _ _ _].
    cbv zeta iota beta delta [argument_address argument_capability descriptor_address] in Haligned.
    destruct (N.le_gt_cases slot 32); lia.
  - intros [_ _ _ Hbase _ _]. cbn in Hbase. discriminate.
  - intro Horder. apply Horder. vm_compute. reflexivity.
Qed.

Theorem packet_usize_add_no_overflow : forall x,
  x <= 4 -> 4 + x <= 8 /\ 4 + x < 2 ^ 64.
Proof.
  intros x Hx.
  assert (Hpow : 8 < 2 ^ 64) by (vm_compute; reflexivity).
  lia.
Qed.

End PacketSpanLayout.
