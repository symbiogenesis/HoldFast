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

End PacketSpanLayout.
