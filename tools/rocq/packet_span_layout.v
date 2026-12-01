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
    constructor; cbv [example_call example_call_argument argument_address arena_argument result_argument
      destination_argument packet_argument arena_length argument_capability argument_can_write descriptor_entry_valid
      descriptor_cap_base descriptor_address descriptor_cap_end descriptor_live descriptor_can_read descriptor_covers
      separate_call_objects separate_objects example_metadata_initialized represents cursor logical_base length aligned].
    all: try exact I; try exact Hpkt; try exact (fun impossible : False => impossible).
    all: repeat split; try lia; try (first [left | right]; lia).
    all: try (intros; [left | right]; lia).
    - exists 20. reflexivity.
    - exists 27. reflexivity.
    - exists 32. reflexivity.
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


End PacketSpanLayout.
