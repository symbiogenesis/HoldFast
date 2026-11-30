(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool NArith.NArith Lia.

Open Scope N_scope.

(* The byte extent relation from [Foreign entry](../../docs/language/first-release.md#foreign-entry).
   The caller supplies the arena and the decoded descriptor fields. *)
Module PacketSpanLayout.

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
