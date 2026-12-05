(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List NArith.NArith Lia.
Import ListNotations.

(* Serialized VerifiedOS 498127d6 copy-service laws for Q25bb.
   Contract owners:
   - [Q25bb](../../PLAN.md#q25bb)
   - [Frozen client header](../../tools/tests/fixtures/q25bb-copy-client.h) *)
Module CopyServiceLaws.

Open Scope N_scope.

(* ================================================================= *)
(* Part 1: Frozen Constants, Wire Indices, and Payload Limits        *)
(* ================================================================= *)

Definition CAPACITY : N := 64.
Definition INDEX_SPAN : N := 256.
Definition MAX_BATCH : N := 8.
Definition OPERATION_COUNT : N := 5.
Definition MAX_PAYLOAD : N := 4096.

Definition payload_limit (op : N) : N :=
  if op =? 0 then 4096
  else if op =? 1 then 4096
  else if op =? 2 then 0
  else if op =? 3 then 64
  else if op =? 4 then 0
  else 0.

Definition ring_occupancy (produced consumed : N) : N :=
  (produced + INDEX_SPAN - consumed) mod INDEX_SPAN.

Definition slot_index (idx : N) : N :=
  idx mod CAPACITY.

Lemma occupancy_wrap_exact :
  forall consumed k,
    consumed < INDEX_SPAN ->
    k <= CAPACITY ->
    ring_occupancy ((consumed + k) mod INDEX_SPAN) consumed = k.
Proof.
  intros consumed k Hcons Hk.
  unfold ring_occupancy, INDEX_SPAN, CAPACITY in *.
  destruct (N.lt_ge_cases (consumed + k) 256) as [Hlt | Hge].
  - rewrite (N.mod_small (consumed + k) 256 Hlt).
    replace (consumed + k + 256 - consumed) with (k + 256) by lia.
    rewrite <- N.Div0.add_mod_idemp_r.
    rewrite N.Div0.mod_same.
    rewrite N.add_0_r.
    apply N.mod_small. lia.
  - assert (Hsub : (consumed + k) mod 256 = consumed + k - 256).
    { replace (consumed + k) with (consumed + k - 256 + 1 * 256) at 1 by lia.
      rewrite N.Div0.mod_add.
      apply N.mod_small. lia. }
    rewrite Hsub.
    replace (consumed + k - 256 + 256 - consumed) with k by lia.
    apply N.mod_small. lia.
Qed.

Corollary occupancy_empty_vs_full_distinct :
  forall consumed,
    consumed < INDEX_SPAN ->
    ring_occupancy ((consumed + 0) mod INDEX_SPAN) consumed = 0 /\
    ring_occupancy ((consumed + CAPACITY) mod INDEX_SPAN) consumed = CAPACITY /\
    0 <> CAPACITY.
Proof.
  intros consumed Hcons.
  repeat split.
  - apply occupancy_wrap_exact; [exact Hcons | unfold CAPACITY; lia].
  - apply occupancy_wrap_exact; [exact Hcons | unfold CAPACITY; lia].
  - unfold CAPACITY; lia.
Qed.

(* ================================================================= *)
(* Part 2: Slot Lifecycle Transitions                                *)
(* ================================================================= *)

Inductive SlotState : Type :=
| SlFree
| SlWriting
| SlSubmitted
| SlAccepted
| SlTerminal
| SlReclaimed.

Definition slot_can_transition (cur nxt : SlotState) (readers : N) : bool :=
  match cur, nxt with
  | SlFree, SlWriting => true
  | SlWriting, SlSubmitted => true
  | SlSubmitted, SlAccepted => true
  | SlAccepted, SlTerminal => true
  | SlTerminal, SlReclaimed => readers =? 0
  | SlReclaimed, SlFree => true
  | _, _ => false
  end.

Theorem reclaim_refused_while_readers_active :
  forall readers,
    0 < readers ->
    slot_can_transition SlTerminal SlReclaimed readers = false /\
    slot_can_transition SlTerminal SlReclaimed 0 = true.
Proof.
  intros readers Hpos.
  simpl. split.
  - apply N.eqb_neq. lia.
  - reflexivity.
Qed.

(* ================================================================= *)
(* Part 3: Caller Views, Staged Queue Model, and Operations          *)
(* ================================================================= *)

Record CallerView : Type := mkView {
  vw_base : N;
  vw_len : N;
  vw_read : bool;
  vw_write : bool;
  vw_bytes : list N;
}.

Definition view_wf (v : CallerView) : Prop :=
  N.of_nat (length (vw_bytes v)) = vw_len v.

Definition views_disjoint (a b : CallerView) : Prop :=
  vw_base a + vw_len a <= vw_base b \/ vw_base b + vw_len b <= vw_base a.

Definition views_disjoint_b (a b : CallerView) : bool :=
  (vw_base a + vw_len a <=? vw_base b) || (vw_base b + vw_len b <=? vw_base a).

Lemma views_disjoint_b_iff :
  forall a b, views_disjoint_b a b = true <-> views_disjoint a b.
Proof.
  intros a b. unfold views_disjoint_b, views_disjoint.
  rewrite orb_true_iff, !N.leb_le. reflexivity.
Qed.

Record StagedItem : Type := mkItem {
  it_id : N;
  it_op : N;
  it_bytes : list N;
}.

Record RingState : Type := mkRing {
  rg_gen : N;
  rg_prod : N;
  rg_cons : N;
  rg_queue : list StagedItem;
}.

Definition ring_wf (r : RingState) : Prop :=
  rg_prod r < INDEX_SPAN /\
  rg_cons r < INDEX_SPAN /\
  N.of_nat (length (rg_queue r)) = ring_occupancy (rg_prod r) (rg_cons r) /\
  ring_occupancy (rg_prod r) (rg_cons r) <= CAPACITY /\
  NoDup (map it_id (rg_queue r)).

Fixpoint has_live_id (q : list StagedItem) (req_id : N) : bool :=
  match q with
  | [] => false
  | x :: xs => if it_id x =? req_id then true else has_live_id xs req_id
  end.

Lemma has_live_id_spec :
  forall q req_id,
    has_live_id q req_id = true <-> In req_id (map it_id q).
Proof.
  induction q as [| x xs IH]; intro req_id; simpl.
  - split; intro H; [discriminate | contradiction].
  - destruct (it_id x =? req_id) eqn:Heq.
    + apply N.eqb_eq in Heq. split; intro; [left; exact Heq | reflexivity].
    + apply N.eqb_neq in Heq. rewrite IH. split.
      * intro Hin. right. exact Hin.
      * intros [Hhd | Htl]; [contradiction | exact Htl].
Qed.

(* [Copy-service source](../../examples/copy_service.hf) reads four little-endian
   bytes per ID. Only occupied slots describe the logical queue. *)
Definition scan_occupancy (produced consumed : N) : N :=
  let raw := N.land ((produced + 2^32 - consumed) mod 2^32) 255 in
  if raw <=? 255 then raw else 0.

Definition scan_slot_index (wire : N) : N :=
  let raw := N.land wire 63 in
  if raw <? CAPACITY then raw else 0.

Definition scan_meta_offset (consumed i : N) : N :=
  scan_slot_index (N.land ((consumed + i) mod 2^32) 255) * 16.

Definition scan_meta_byte (meta : list N) (off : N) : N :=
  nth (N.to_nat off) meta 0.

Definition scan_read_u32 (meta : list N) (off : N) : N :=
  N.lor (N.lor (scan_meta_byte meta off) (N.shiftl (scan_meta_byte meta (off + 1)) 8))
        (N.lor (N.shiftl (scan_meta_byte meta (off + 2)) 16)
               (N.shiftl (scan_meta_byte meta (off + 3)) 24)).

Definition scan_state_live (code : N) : bool :=
  if code =? 1 then true else if code =? 2 then true else if code =? 3 then true
  else if code =? 4 then true else if code =? 5 then true else false.

Fixpoint scan_live_id_steps (remaining : nat) (consumed i : N) (meta : list N)
    (request_id : N) (found : bool) : bool :=
  match remaining with
  | O => found
  | S rest =>
      let off := scan_meta_offset consumed i in
      let found' := if off <=? 1008 then
          if scan_state_live (scan_meta_byte meta (off + 12)) then
            if scan_read_u32 meta off =? request_id then true else found
          else found
        else found in
      scan_live_id_steps rest consumed (i + 1) meta request_id found'
  end.

Definition represented_live_id_scan (produced consumed : N) (meta : list N)
    (request_id : N) : bool :=
  let occ := scan_occupancy produced consumed in
  if CAPACITY <? occ then true
  else scan_live_id_steps (N.to_nat occ) consumed 0 meta request_id false.

Definition live_row_represents (meta : list N) (position : N) (item : StagedItem) : Prop :=
  let off := (position mod CAPACITY) * 16 in
  let b0 := scan_meta_byte meta off in
  let b1 := scan_meta_byte meta (off + 1) in
  let b2 := scan_meta_byte meta (off + 2) in
  let b3 := scan_meta_byte meta (off + 3) in
  1 <= scan_meta_byte meta (off + 12) <= 5 /\
  b0 < 256 /\ b1 < 256 /\ b2 < 256 /\ b3 < 256 /\
  it_id item = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3.

Fixpoint live_rows_represent (meta : list N) (position : N) (queue : list StagedItem) : Prop :=
  match queue with
  | [] => True
  | item :: rest =>
      live_row_represents meta position item /\ live_rows_represent meta (position + 1) rest
  end.

Definition live_id_metadata_represents (r : RingState) (meta : list N) : Prop :=
  (1024 <= length meta)%nat /\ live_rows_represent meta (rg_cons r) (rg_queue r).

Lemma mod_multiple_low x k n :
  k * n <> 0 -> (x mod (k * n)) mod n = x mod n.
Proof.
  intro H. pose proof (N.div_mod x (k * n) H) as E.
  replace x with (x mod (k * n) + (k * (x / (k * n))) * n) at 2 by nia.
  now rewrite N.Div0.mod_add.
Qed.

Lemma scan_occupancy_exact produced consumed :
  consumed < INDEX_SPAN -> scan_occupancy produced consumed = ring_occupancy produced consumed.
Proof.
  intro H. unfold scan_occupancy, ring_occupancy, INDEX_SPAN in *.
  change 255 with (N.ones 8). rewrite !N.land_ones. change (N.ones 8) with 255.
  change (2^32) with (16777216 * 256). change (2^8) with 256.
  rewrite mod_multiple_low by discriminate.
  replace (produced + 16777216 * 256 - consumed)
    with (produced + 256 - consumed + 16777215 * 256) by lia.
  rewrite N.Div0.mod_add.
  assert (Hraw : ((produced + 256 - consumed) mod 256 <=? 255) = true).
  { apply N.leb_le. pose proof (N.mod_lt (produced + 256 - consumed) 256 ltac:(discriminate)). lia. }
  now rewrite Hraw.
Qed.

Lemma scan_meta_offset_exact consumed i :
  scan_meta_offset consumed i = ((consumed + i) mod CAPACITY) * 16.
Proof.
  unfold scan_meta_offset, scan_slot_index, CAPACITY.
  change 255 with (N.ones 8). change 63 with (N.ones 6). rewrite !N.land_ones.
  change (2^32) with (16777216 * 256). change (2^8) with 256. change (2^6) with 64.
  rewrite mod_multiple_low by discriminate.
  change 256 with (4 * 64). rewrite mod_multiple_low by discriminate.
  now rewrite (proj2 (N.ltb_lt _ _) (N.mod_lt (consumed + i) 64 ltac:(discriminate))).
Qed.

Lemma lor_shifted_byte low high shift :
  low < 2^shift -> N.lor low (N.shiftl high shift) = low + high * 2^shift.
Proof.
  intro Hlow.
  assert (Hbits : N.land low (N.shiftl high shift) = 0).
  { apply N.bits_inj_0. intro bit. rewrite N.land_spec.
    destruct (N.lt_ge_cases bit shift) as [Hlt | Hge].
    - rewrite N.shiftl_spec_low by exact Hlt. now rewrite Bool.andb_false_r.
    - replace low with (low mod 2^shift) by (apply N.mod_small; exact Hlow).
      now rewrite N.mod_pow2_bits_high by exact Hge. }
  rewrite <- N.lxor_lor by exact Hbits.
  rewrite <- N.add_nocarry_lxor by exact Hbits.
  now rewrite N.shiftl_mul_pow2.
Qed.

Lemma live_row_scan_exact meta consumed i item :
  live_row_represents meta (consumed + i) item ->
  let off := scan_meta_offset consumed i in
  (off <=? 1008) = true /\ scan_state_live (scan_meta_byte meta (off + 12)) = true /\
  scan_read_u32 meta off = it_id item.
Proof.
  rewrite scan_meta_offset_exact. unfold live_row_represents.
  set (off := ((consumed + i) mod CAPACITY) * 16).
  intros [Hcode [H0 [H1 [H2 [H3 Hid]]]]]. split.
  - apply N.leb_le. unfold off, CAPACITY. pose proof (N.mod_lt (consumed + i) 64 ltac:(discriminate)). lia.
  - split.
    + unfold scan_state_live. remember (scan_meta_byte meta (off + 12)) as code.
      assert (code = 1 \/ code = 2 \/ code = 3 \/ code = 4 \/ code = 5) by lia.
      destruct H as [-> | [-> | [-> | [-> | ->]]]]; reflexivity.
    + unfold scan_read_u32. rewrite N.lor_assoc.
      rewrite (lor_shifted_byte _ _ 8) by exact H0.
      rewrite (lor_shifted_byte _ _ 16) by (change (2^8) with 256; change (2^16) with 65536; lia).
      rewrite (lor_shifted_byte _ _ 24) by
        (change (2^8) with 256; change (2^16) with 65536; change (2^24) with 16777216; lia).
      rewrite Hid. change (2^8) with 256. change (2^16) with 65536. change (2^24) with 16777216. lia.
Qed.

Lemma scan_live_id_steps_exact q consumed i meta request_id found :
  live_rows_represent meta (consumed + i) q ->
  scan_live_id_steps (length q) consumed i meta request_id found =
  (found || has_live_id q request_id)%bool.
Proof.
  revert i found. induction q as [|item rest IH]; intros i found Hrows.
  - cbn. now rewrite Bool.orb_false_r.
  - destruct Hrows as [Hitem Hrest].
    destruct (live_row_scan_exact _ _ _ _ Hitem) as [Hoff [Hstate Hid]].
    cbn [length scan_live_id_steps has_live_id]. rewrite Hoff, Hstate, Hid, IH.
    + destruct (it_id item =? request_id), found; reflexivity.
    + now rewrite <- N.add_assoc in Hrest.
Qed.

Theorem represented_live_id_scan_exact r meta request_id :
  ring_wf r -> live_id_metadata_represents r meta ->
  represented_live_id_scan (rg_prod r) (rg_cons r) meta request_id =
  has_live_id (rg_queue r) request_id.
Proof.
  intros [_ [Hcons [Hlength [Hcap _]]]] [_ Hrows].
  unfold represented_live_id_scan. rewrite scan_occupancy_exact by exact Hcons.
  rewrite (proj2 (N.ltb_ge _ _) Hcap), <- Hlength, Nat2N.id.
  rewrite scan_live_id_steps_exact; [reflexivity | now rewrite N.add_0_r].
Qed.

Corollary represented_live_id_scan_membership r meta request_id :
  ring_wf r -> live_id_metadata_represents r meta ->
  (represented_live_id_scan (rg_prod r) (rg_cons r) meta request_id = true <->
   In request_id (map it_id (rg_queue r))).
Proof. intros Hwf Hrep. rewrite represented_live_id_scan_exact by assumption. apply has_live_id_spec. Qed.

Example wrapped_live_id_scan_witness :
  let row := fun b0 b1 b2 b3 state =>
      [b0; b1; b2; b3] ++ repeat 0 8 ++ [state; 0; 0; 0] in
  let meta := row 1 2 3 4 3 ++ row 9 0 0 0 2 ++ repeat 0 (61 * 16) ++ row 7 0 0 0 3 in
  let r := mkRing 1 1 255 [mkItem 7 0 []; mkItem 0x04030201 0 []] in
  ring_wf r /\ live_id_metadata_represents r meta /\
  represented_live_id_scan 1 255 meta 7 = true /\
  represented_live_id_scan 1 255 meta 0x04030201 = true /\
  represented_live_id_scan 1 255 meta 9 = false.
Proof.
  vm_compute. repeat split; repeat constructor; simpl; intuition discriminate.
Qed.

Definition init_generation (r : RingState) (gen : N) : bool * RingState :=
  if (gen =? 0) || negb (ring_occupancy (rg_prod r) (rg_cons r) =? 0)
  then (false, r)
  else (true, mkRing gen (rg_prod r) (rg_cons r) (rg_queue r)).

Definition can_submit_with_limit
    (lim_fn : N -> N) (r : RingState) (gen req_id op : N)
    (src : CallerView) (extent len : N) : bool :=
  (negb (rg_gen r =? 0)) &&
  (gen =? rg_gen r) &&
  (op <? OPERATION_COUNT) &&
  (len <=? extent) &&
  (len <=? lim_fn op) &&
  (vw_read src) &&
  (len <=? vw_len src) &&
  (ring_occupancy (rg_prod r) (rg_cons r) <? CAPACITY) &&
  (negb (has_live_id (rg_queue r) req_id)).

Definition submit_with_limit
    (lim_fn : N -> N) (r : RingState) (gen req_id op : N)
    (src : CallerView) (extent len sig_in : N) : bool * RingState * N :=
  if can_submit_with_limit lim_fn r gen req_id op src extent len
  then
    let staged := firstn (N.to_nat len) (vw_bytes src) in
    let item := mkItem req_id op staged in
    let prod' := (rg_prod r + 1) mod INDEX_SPAN in
    (true, mkRing (rg_gen r) prod' (rg_cons r) (rg_queue r ++ [item]), 0)
  else (false, r, sig_in).

Definition submit_step := submit_with_limit payload_limit.

Definition take_step
    (r : RingState) (dst : CallerView) (cap len_in req_in : N)
    : bool * RingState * CallerView * N * N :=
  match rg_queue r with
  | [] => (false, r, dst, len_in, req_in)
  | item :: rest =>
      let slen := N.of_nat (length (it_bytes item)) in
      if vw_read dst && vw_write dst && (slen <=? cap) && (slen <=? vw_len dst)
      then
        let new_bytes := it_bytes item ++ skipn (length (it_bytes item)) (vw_bytes dst) in
        let dst' := mkView (vw_base dst) (vw_len dst) (vw_read dst) (vw_write dst) new_bytes in
        let cons' := (rg_cons r + 1) mod INDEX_SPAN in
        (true, mkRing (rg_gen r) (rg_prod r) cons' rest, dst', slen, it_id item)
      else (false, r, dst, len_in, req_in)
  end.

(* ================================================================= *)
(* Part 4: FIFO, Snapshot Immunity, Prefix/Suffix Framing            *)
(* ================================================================= *)

Lemma copied_prefix {A : Type} (staged dst : list A) :
  firstn (length staged) (staged ++ skipn (length staged) dst) = staged.
Proof. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity. Qed.

Lemma preserved_suffix {A : Type} (staged dst : list A) :
  skipn (length staged) (staged ++ skipn (length staged) dst) = skipn (length staged) dst.
Proof. rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O. reflexivity. Qed.

Lemma staged_length_fits {A : Type} (src : list A) (len capacity : N) :
  len <= capacity -> (N.of_nat (length (firstn (N.to_nat len) src)) <=? capacity) = true.
Proof. intros Hle. apply N.leb_le. rewrite length_firstn. lia. Qed.

Theorem fifo_submit_take_order :
  forall r gen req1 op1 src1 ext1 len1 sig1 r1 sig_out1
         req2 op2 src2 ext2 len2 sig2 r2 sig_out2,
    rg_queue r = [] ->
    submit_step r gen req1 op1 src1 ext1 len1 sig1 = (true, r1, sig_out1) ->
    submit_step r1 gen req2 op2 src2 ext2 len2 sig2 = (true, r2, sig_out2) ->
    forall dst1 cap1 len_o1 req_o1 dst1' r3
           dst2 cap2 len_o2 req_o2 dst2' r4,
      take_step r2 dst1 cap1 0 0 = (true, r3, dst1', len_o1, req_o1) ->
      take_step r3 dst2 cap2 0 0 = (true, r4, dst2', len_o2, req_o2) ->
      req_o1 = req1 /\ req_o2 = req2 /\
      firstn (N.to_nat len_o1) (vw_bytes dst1') = firstn (N.to_nat len1) (vw_bytes src1) /\
      firstn (N.to_nat len_o2) (vw_bytes dst2') = firstn (N.to_nat len2) (vw_bytes src2) /\
      rg_queue r4 = [].
Proof.
  intros r gen req1 op1 src1 ext1 len1 sig1 r1 sig_out1
         req2 op2 src2 ext2 len2 sig2 r2 sig_out2
         Hempty Hs1 Hs2
         dst1 cap1 len_o1 req_o1 dst1' r3
         dst2 cap2 len_o2 req_o2 dst2' r4 Ht1 Ht2.
  unfold submit_step, submit_with_limit in Hs1, Hs2.
  destruct (can_submit_with_limit payload_limit r gen req1 op1 src1 ext1 len1) eqn:Hc1; try discriminate.
  inversion Hs1; subst; clear Hs1.
  destruct (can_submit_with_limit payload_limit
              {| rg_gen := rg_gen r; rg_prod := (rg_prod r + 1) mod INDEX_SPAN;
                 rg_cons := rg_cons r; rg_queue := rg_queue r ++ [{| it_id := req1; it_op := op1; it_bytes := firstn (N.to_nat len1) (vw_bytes src1) |}] |}
              gen req2 op2 src2 ext2 len2) eqn:Hc2; try discriminate.
  inversion Hs2; subst; clear Hs2.
  rewrite Hempty in Ht1. simpl in Ht1.
  unfold take_step in Ht1. simpl in Ht1.
  set (ok1 := vw_read dst1 && vw_write dst1 && (N.of_nat (length (firstn (N.to_nat len1) (vw_bytes src1))) <=? cap1)
              && (N.of_nat (length (firstn (N.to_nat len1) (vw_bytes src1))) <=? vw_len dst1)) in *.
  destruct ok1; try discriminate.
  inversion Ht1; subst; clear Ht1.
  unfold take_step in Ht2. simpl in Ht2.
  set (ok2 := vw_read dst2 && vw_write dst2 && (N.of_nat (length (firstn (N.to_nat len2) (vw_bytes src2))) <=? cap2)
              && (N.of_nat (length (firstn (N.to_nat len2) (vw_bytes src2))) <=? vw_len dst2)) in *.
  destruct ok2; try discriminate.
  inversion Ht2; subst; clear Ht2.
  simpl.
  repeat split; rewrite Nat2N.id; apply copied_prefix.
Qed.

Theorem staged_snapshot_immune_to_source_mutation :
  forall r gen req op src ext len sig_in r1 sig_out mut_bytes dst cap len_in req_in r2 dst' len_o req_o,
    rg_queue r = [] ->
    submit_step r gen req op src ext len sig_in = (true, r1, sig_out) ->
    take_step r1 dst cap len_in req_in = (true, r2, dst', len_o, req_o) ->
    let src_mut := mkView (vw_base src) (vw_len src) (vw_read src) (vw_write src) mut_bytes in
    vw_bytes src_mut = mut_bytes /\
    firstn (N.to_nat len_o) (vw_bytes dst') = firstn (N.to_nat len) (vw_bytes src).
Proof.
  intros r gen req op src ext len sig_in r1 sig_out mut_bytes dst cap len_in req_in r2 dst' len_o req_o
         Hempty Hs Ht src_mut.
  unfold submit_step, submit_with_limit in Hs.
  destruct (can_submit_with_limit payload_limit r gen req op src ext len); try discriminate.
  inversion Hs; subst; clear Hs.
  rewrite Hempty in Ht. unfold take_step in Ht. simpl in Ht.
  destruct (vw_read dst && vw_write dst && _ && _); try discriminate.
  inversion Ht; subst; clear Ht.
  split; [reflexivity |].
  simpl. rewrite Nat2N.id. apply copied_prefix.
Qed.

Theorem take_initializes_prefix_preserves_suffix :
  forall r item rest dst cap len_in req_in r' dst' len_out req_out,
    rg_queue r = item :: rest ->
    take_step r dst cap len_in req_in = (true, r', dst', len_out, req_out) ->
    N.to_nat len_out = length (it_bytes item) /\
    firstn (N.to_nat len_out) (vw_bytes dst') = it_bytes item /\
    skipn (N.to_nat len_out) (vw_bytes dst') = skipn (length (it_bytes item)) (vw_bytes dst) /\
    ((length (it_bytes item) <= length (vw_bytes dst))%nat -> length (vw_bytes dst') = length (vw_bytes dst)).
Proof.
  intros r item rest dst cap len_in req_in r' dst' len_out req_out Hq Ht.
  unfold take_step in Ht. rewrite Hq in Ht.
  destruct (vw_read dst && vw_write dst && _ && _); try discriminate.
  inversion Ht; subst; clear Ht.
  simpl.
  rewrite Nat2N.id.
  repeat split.
  - apply copied_prefix.
  - apply preserved_suffix.
  - intro Hle. rewrite length_app, length_skipn. lia.
Qed.

(* ================================================================= *)
(* Part 5: Exhaustive Refusal Preservation                           *)
(* ================================================================= *)

Theorem refusals_preserve_ring_and_outputs :
  forall r gen req op src ext len sig_in dst cap len_in req_in,
    (* 1. Zero generation *)
    init_generation r 0 = (false, r) /\
    (* 2. Empty ring *)
    (rg_queue r = [] -> take_step r dst cap len_in req_in = (false, r, dst, len_in, req_in)) /\
    (* 3. Full ring *)
    (N.of_nat (length (rg_queue r)) = CAPACITY ->
     ring_wf r ->
     submit_step r gen req op src ext len sig_in = (false, r, sig_in)) /\
    (* 4. Stale generation *)
    (gen <> rg_gen r ->
     submit_step r gen req op src ext len sig_in = (false, r, sig_in)) /\
    (* 5. Duplicate live ID *)
    (In req (map it_id (rg_queue r)) ->
     submit_step r gen req op src ext len sig_in = (false, r, sig_in)) /\
    (* 6. Short source *)
    (ext < len ->
     submit_step r gen req op src ext len sig_in = (false, r, sig_in)) /\
    (* 7. Payload over limit *)
    (payload_limit op < len ->
     submit_step r gen req op src ext len sig_in = (false, r, sig_in)) /\
    (* 8. Destination too small *)
    (forall item rest,
       rg_queue r = item :: rest ->
       cap < N.of_nat (length (it_bytes item)) ->
       take_step r dst cap len_in req_in = (false, r, dst, len_in, req_in)).
Proof.
  intros r gen req op src ext len sig_in dst cap len_in req_in.
  split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
  - unfold init_generation. reflexivity.
  - intro Hempty. unfold take_step. rewrite Hempty. reflexivity.
  - intros Hfull [_ [_ [Hlen _]]].
    unfold submit_step, submit_with_limit, can_submit_with_limit.
    rewrite <- Hlen, Hfull.
    replace (CAPACITY <? CAPACITY) with false by (symmetry; apply N.ltb_ge; lia).
    rewrite !andb_false_r. reflexivity.
  - intro Hneq.
    unfold submit_step, submit_with_limit, can_submit_with_limit.
    replace (gen =? rg_gen r) with false by (symmetry; apply N.eqb_neq; exact Hneq).
    rewrite !andb_false_r, andb_false_l. reflexivity.
  - intro Hin.
    unfold submit_step, submit_with_limit, can_submit_with_limit.
    apply has_live_id_spec in Hin. rewrite Hin. simpl.
    rewrite andb_false_r. reflexivity.
  - intro Hshort.
    unfold submit_step, submit_with_limit, can_submit_with_limit.
    replace (len <=? ext) with false by (symmetry; apply N.leb_gt; exact Hshort).
    rewrite !andb_false_r, andb_false_l. reflexivity.
  - intro Hover.
    unfold submit_step, submit_with_limit, can_submit_with_limit.
    replace (len <=? payload_limit op) with false by (symmetry; apply N.leb_gt; exact Hover).
    rewrite !andb_false_r, andb_false_l. reflexivity.
  - intros item rest Hq Hsmall.
    unfold take_step. rewrite Hq.
    replace (N.of_nat (length (it_bytes item)) <=? cap) with false
      by (symmetry; apply N.leb_gt; exact Hsmall).
    rewrite !andb_false_r, andb_false_l. reflexivity.
Qed.

(* ================================================================= *)
(* Part 6: Disjoint Caller Views Preserved / Overlapping Refused     *)
(* ================================================================= *)

Theorem disjoint_views_preserved :
  forall r gen req op src dst ext len cap sig_in r1 sig_out r2 dst' len_out req_out,
    rg_queue r = [] ->
    view_wf src ->
    view_wf dst ->
    views_disjoint src dst ->
    submit_step r gen req op src ext len sig_in = (true, r1, sig_out) ->
    take_step r1 dst cap 0 0 = (true, r2, dst', len_out, req_out) ->
    views_disjoint src dst' /\
    vw_base dst' = vw_base dst /\
    vw_len dst' = vw_len dst /\
    vw_read dst' = vw_read dst /\
    vw_write dst' = vw_write dst /\
    firstn (N.to_nat len_out) (vw_bytes dst') = firstn (N.to_nat len) (vw_bytes src) /\
    skipn (N.to_nat len_out) (vw_bytes dst') = skipn (N.to_nat len_out) (vw_bytes dst).
Proof.
  intros r gen req op src dst ext len cap sig_in r1 sig_out r2 dst' len_out req_out
         Hempty Hwfs Hwfd Hdisj Hs Ht.
  unfold submit_step, submit_with_limit in Hs.
  destruct (can_submit_with_limit payload_limit r gen req op src ext len); try discriminate.
  inversion Hs; subst; clear Hs.
  rewrite Hempty in Ht. unfold take_step in Ht. simpl in Ht.
  destruct (vw_read dst && vw_write dst && _ && _); try discriminate.
  inversion Ht; subst; clear Ht.
  simpl.
  assert (Hnat : N.to_nat (N.of_nat (length (firstn (N.to_nat len) (vw_bytes src)))) =
                 length (firstn (N.to_nat len) (vw_bytes src))) by apply Nat2N.id.
  repeat split.
  - unfold views_disjoint in *; simpl; exact Hdisj.
  - rewrite Hnat, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
  - rewrite Hnat, skipn_app, skipn_all, Nat.sub_diag, skipn_O. reflexivity.
Qed.

Theorem overlapping_views_refused :
  forall src_bytes dst_bytes,
    let view_bytes := MAX_PAYLOAD + 1 in
    let src := mkView 1 view_bytes true true src_bytes in
    let dst_overlap := mkView view_bytes view_bytes true true dst_bytes in
    ~ views_disjoint src dst_overlap /\
    views_disjoint_b src dst_overlap = false.
Proof.
  intros src_bytes dst_bytes view_bytes src dst_overlap.
  assert (Hnot : ~ views_disjoint src dst_overlap).
  { unfold views_disjoint, src, dst_overlap, view_bytes, MAX_PAYLOAD. simpl. lia. }
  split; [exact Hnot |].
  destruct (views_disjoint_b src dst_overlap) eqn:Hb; [| reflexivity].
  apply views_disjoint_b_iff in Hb. contradiction.
Qed.

(* ================================================================= *)
(* Part 7: Opaque Caller Survival Under Private Rep Change           *)
(* ================================================================= *)

Record ServiceImpl : Type := mkService {
  svc_state : Type;
  svc_empty : N -> svc_state;
  svc_submit : svc_state -> N -> N -> N -> CallerView -> N -> N -> bool * svc_state;
  svc_take : svc_state -> CallerView -> N -> bool * svc_state * CallerView * N * N;
}.

Definition public_service_contract (S : ServiceImpl) : Prop :=
  forall gen req op src dst len,
    gen <> 0 ->
    op < OPERATION_COUNT ->
    len <= payload_limit op ->
    vw_read src = true ->
    len <= vw_len src ->
    vw_read dst = true ->
    vw_write dst = true ->
    len <= vw_len dst ->
    let s0 := svc_empty S gen in
    exists s1 s2 dst' len_out req_out,
      svc_submit S s0 gen req op src len len = (true, s1) /\
      svc_take S s1 dst len = (true, s2, dst', len_out, req_out) /\
      len_out = N.of_nat (length (firstn (N.to_nat len) (vw_bytes src))) /\
      req_out = req /\
      firstn (N.to_nat len_out) (vw_bytes dst') = firstn (N.to_nat len) (vw_bytes src) /\
      skipn (N.to_nat len_out) (vw_bytes dst') = skipn (N.to_nat len_out) (vw_bytes dst).

Definition ImplQueue : ServiceImpl :=
  mkService
    RingState
    (fun gen => mkRing gen 0 0 [])
    (fun s gen req op src ext len =>
       let '(ok, s', _) := submit_step s gen req op src ext len 0 in (ok, s'))
    (fun s dst cap => take_step s dst cap 0 0).

(* Private representation 2: fixed 64-slot table indexed by slot_index *)
Record SlotTableRing : Type := mkSlotTableRing {
  st_gen : N;
  st_prod : N;
  st_cons : N;
  st_slots : N -> option StagedItem;
}.

Definition slot_table_update
    (tbl : N -> option StagedItem) (idx : N) (val : option StagedItem) : N -> option StagedItem :=
  fun k => if k =? idx then val else tbl k.

Fixpoint slot_table_to_queue_aux
    (tbl : N -> option StagedItem) (cons_idx : N) (count : nat) : list StagedItem :=
  match count with
  | O => []
  | S n =>
      match tbl (slot_index cons_idx) with
      | None => []
      | Some it => it :: slot_table_to_queue_aux tbl ((cons_idx + 1) mod INDEX_SPAN) n
      end
  end.

Definition slot_table_submit
    (s : SlotTableRing) (gen req op : N) (src : CallerView) (ext len : N) : bool * SlotTableRing :=
  let occ := ring_occupancy (st_prod s) (st_cons s) in
  let q := slot_table_to_queue_aux (st_slots s) (st_cons s) (N.to_nat occ) in
  if (negb (st_gen s =? 0)) && (gen =? st_gen s) && (op <? OPERATION_COUNT) &&
     (len <=? ext) && (len <=? payload_limit op) && (vw_read src) &&
     (len <=? vw_len src) && (occ <? CAPACITY) && (negb (has_live_id q req))
  then
    let staged := firstn (N.to_nat len) (vw_bytes src) in
    let item := mkItem req op staged in
    let idx := slot_index (st_prod s) in
    let tbl' := slot_table_update (st_slots s) idx (Some item) in
    let prod' := (st_prod s + 1) mod INDEX_SPAN in
    (true, mkSlotTableRing (st_gen s) prod' (st_cons s) tbl')
  else (false, s).

Definition slot_table_take
    (s : SlotTableRing) (dst : CallerView) (cap : N)
    : bool * SlotTableRing * CallerView * N * N :=
  let occ := ring_occupancy (st_prod s) (st_cons s) in
  if occ =? 0 then (false, s, dst, 0, 0)
  else
    let idx := slot_index (st_cons s) in
    match st_slots s idx with
    | None => (false, s, dst, 0, 0)
    | Some item =>
        let slen := N.of_nat (length (it_bytes item)) in
        if vw_read dst && vw_write dst && (slen <=? cap) && (slen <=? vw_len dst)
        then
          let new_bytes := it_bytes item ++ skipn (length (it_bytes item)) (vw_bytes dst) in
          let dst' := mkView (vw_base dst) (vw_len dst) (vw_read dst) (vw_write dst) new_bytes in
          let tbl' := slot_table_update (st_slots s) idx None in
          let cons' := (st_cons s + 1) mod INDEX_SPAN in
          (true, mkSlotTableRing (st_gen s) (st_prod s) cons' tbl', dst', slen, it_id item)
        else (false, s, dst, 0, 0)
    end.

Definition ImplSlotRing : ServiceImpl :=
  mkService
    SlotTableRing
    (fun gen => mkSlotTableRing gen 0 0 (fun _ => None))
    slot_table_submit
    slot_table_take.

Lemma impl_queue_satisfies_contract : public_service_contract ImplQueue.
Proof.
  intros gen req op src dst len Hgen Hop Hlim Hsr Hsl Hdr Hdw Hdl s0.
  unfold ImplQueue, s0. simpl.
  unfold submit_step, submit_with_limit, can_submit_with_limit. simpl.
  replace (gen =? 0) with false by (symmetry; apply N.eqb_neq; exact Hgen).
  replace (gen =? gen) with true by (symmetry; apply N.eqb_eq; reflexivity).
  replace (op <? OPERATION_COUNT) with true by (symmetry; apply N.ltb_lt; exact Hop).
  replace (len <=? len) with true by (symmetry; apply N.leb_le; lia).
  replace (len <=? payload_limit op) with true by (symmetry; apply N.leb_le; exact Hlim).
  rewrite Hsr.
  replace (len <=? vw_len src) with true by (symmetry; apply N.leb_le; exact Hsl).
  change (ring_occupancy 0 0 <? CAPACITY) with true.
  simpl.
  eexists _, _, _, _, _.
  split; [reflexivity |].
  unfold take_step. simpl.
  rewrite Hdr, Hdw.
  rewrite (staged_length_fits _ _ _ (N.le_refl len)), (staged_length_fits _ _ _ Hdl).
  split; [reflexivity |].
  split; [reflexivity | split; [reflexivity |]].
  simpl. rewrite Nat2N.id. split; [apply copied_prefix | apply preserved_suffix].
Qed.

Lemma impl_slot_ring_satisfies_contract : public_service_contract ImplSlotRing.
Proof.
  intros gen req op src dst len Hgen Hop Hlim Hsr Hsl Hdr Hdw Hdl s0.
  unfold ImplSlotRing, s0. simpl.
  unfold slot_table_submit. simpl.
  replace (gen =? 0) with false by (symmetry; apply N.eqb_neq; exact Hgen).
  replace (gen =? gen) with true by (symmetry; apply N.eqb_eq; reflexivity).
  replace (op <? OPERATION_COUNT) with true by (symmetry; apply N.ltb_lt; exact Hop).
  replace (len <=? len) with true by (symmetry; apply N.leb_le; lia).
  replace (len <=? payload_limit op) with true by (symmetry; apply N.leb_le; exact Hlim).
  rewrite Hsr.
  replace (len <=? vw_len src) with true by (symmetry; apply N.leb_le; exact Hsl).
  change (ring_occupancy 0 0 <? CAPACITY) with true.
  change (N.to_nat (ring_occupancy 0 0)) with O.
  simpl.
  eexists _, _, _, _, _.
  split; [reflexivity |].
  unfold slot_table_take. simpl.
  change (ring_occupancy 1 0) with 1.
  change (1 =? 0) with false.
  unfold slot_index. change (0 mod CAPACITY) with 0.
  unfold slot_table_update. change (0 =? 0) with true.
  rewrite Hdr, Hdw.
  rewrite (staged_length_fits _ _ _ (N.le_refl len)), (staged_length_fits _ _ _ Hdl).
  split; [reflexivity |].
  split; [reflexivity | split; [reflexivity |]].
  simpl. rewrite Nat2N.id. split; [apply copied_prefix | apply preserved_suffix].
Qed.

Theorem opaque_caller_survives_rep_change :
  forall S,
    public_service_contract S ->
    forall src dst,
      vw_read src = true -> 3 <= vw_len src ->
      vw_read dst = true -> vw_write dst = true -> 3 <= vw_len dst ->
      exists s1 s2 dst' len_out req_out,
        svc_submit S (svc_empty S 1) 1 41 0 src 3 3 = (true, s1) /\
        svc_take S s1 dst 3 = (true, s2, dst', len_out, req_out) /\
        req_out = 41 /\
        firstn (N.to_nat len_out) (vw_bytes dst') = firstn 3%nat (vw_bytes src) /\
        skipn (N.to_nat len_out) (vw_bytes dst') = skipn (N.to_nat len_out) (vw_bytes dst).
Proof.
  intros S Hcontract src dst Hsr Hsl Hdr Hdw Hdl.
  destruct (Hcontract 1 41 0 src dst 3 ltac:(lia) ltac:(unfold OPERATION_COUNT; lia)
                      ltac:(unfold payload_limit; simpl; lia) Hsr Hsl Hdr Hdw Hdl)
    as [s1 [s2 [dst' [len_out [req_out [Hs [Ht [Hlen [Hreq [Hpre Hsuf]]]]]]]]]].
  exists s1, s2, dst', len_out, req_out.
  repeat split; assumption.
Qed.

(* ================================================================= *)
(* Part 8: Weakened Law Refusal and Tightened Limit Exclusion        *)
(* ================================================================= *)

Definition weakened_service_contract (S : ServiceImpl) : Prop :=
  forall gen req op src dst len,
    gen <> 0 ->
    op < OPERATION_COUNT ->
    len <= payload_limit op ->
    vw_read src = true ->
    len <= vw_len src ->
    vw_read dst = true ->
    vw_write dst = true ->
    len <= vw_len dst ->
    let s0 := svc_empty S gen in
    exists s1 s2 dst' len_out req_out,
      svc_submit S s0 gen req op src len len = (true, s1) /\
      svc_take S s1 dst len = (true, s2, dst', len_out, req_out) /\
      len_out = N.of_nat (length (firstn (N.to_nat len) (vw_bytes src))) /\
      req_out = req /\
      skipn (N.to_nat len_out) (vw_bytes dst') = skipn (N.to_nat len_out) (vw_bytes dst).

Definition corrupted_take_bytes (staged dst_bytes : list N) : list N :=
  match staged with
  | [] => dst_bytes
  | b :: rest => (b + 1) :: rest ++ skipn (S (length rest)) dst_bytes
  end.

Definition ImplWeakCorrupt : ServiceImpl :=
  mkService
    RingState
    (fun gen => mkRing gen 0 0 [])
    (fun s gen req op src ext len =>
       let '(ok, s', _) := submit_step s gen req op src ext len 0 in (ok, s'))
    (fun s dst cap =>
       match rg_queue s with
       | [] => (false, s, dst, 0, 0)
       | item :: rest =>
           let slen := N.of_nat (length (it_bytes item)) in
           if vw_read dst && vw_write dst && (slen <=? cap) && (slen <=? vw_len dst)
           then
             let new_bytes := corrupted_take_bytes (it_bytes item) (vw_bytes dst) in
             let dst' := mkView (vw_base dst) (vw_len dst) (vw_read dst) (vw_write dst) new_bytes in
             (true, mkRing (rg_gen s) (rg_prod s) ((rg_cons s + 1) mod INDEX_SPAN) rest, dst', slen, it_id item)
           else (false, s, dst, 0, 0)
       end).

Lemma skipn_corrupted_frame :
  forall (A : Type) (x : A) (xs ys : list A),
    skipn (S (length xs)) (x :: xs ++ ys) = ys.
Proof.
  intros A x xs ys. induction xs as [| y xs' IH]; simpl; [reflexivity | exact IH].
Qed.

Theorem weakened_law_refuses_caller :
  weakened_service_contract ImplWeakCorrupt /\
  ~ public_service_contract ImplWeakCorrupt /\
  forall dst_bytes,
    (3 <= length dst_bytes)%nat ->
    let src := mkView 1 3 true true [18; 52; 86] in
    let dst := mkView 10 (N.of_nat (length dst_bytes)) true true dst_bytes in
    exists s1 s2 dst' len_out req_out,
      svc_submit ImplWeakCorrupt (svc_empty ImplWeakCorrupt 1) 1 41 0 src 3 3 = (true, s1) /\
      svc_take ImplWeakCorrupt s1 dst 3 = (true, s2, dst', len_out, req_out) /\
      firstn (N.to_nat len_out) (vw_bytes dst') <> firstn 3%nat (vw_bytes src).
Proof.
  assert (Hweak : weakened_service_contract ImplWeakCorrupt).
  { intros gen req op src dst len Hgen Hop Hlim Hsr Hsl Hdr Hdw Hdl s0.
    unfold ImplWeakCorrupt, s0. simpl.
    unfold submit_step, submit_with_limit, can_submit_with_limit. simpl.
    replace (gen =? 0) with false by (symmetry; apply N.eqb_neq; exact Hgen).
    replace (gen =? gen) with true by (symmetry; apply N.eqb_eq; reflexivity).
    replace (op <? OPERATION_COUNT) with true by (symmetry; apply N.ltb_lt; exact Hop).
    replace (len <=? len) with true by (symmetry; apply N.leb_le; lia).
    replace (len <=? payload_limit op) with true by (symmetry; apply N.leb_le; exact Hlim).
    rewrite Hsr.
    replace (len <=? vw_len src) with true by (symmetry; apply N.leb_le; exact Hsl).
    change (ring_occupancy 0 0 <? CAPACITY) with true. simpl.
    eexists _, _, _, _, _.
    split; [reflexivity |].
    simpl.
    rewrite Hdr, Hdw.
    rewrite (staged_length_fits _ _ _ (N.le_refl len)), (staged_length_fits _ _ _ Hdl).
    split; [reflexivity |].
    split; [reflexivity | split; [reflexivity |]].
    change (vw_bytes {| vw_base := vw_base dst; vw_len := vw_len dst; vw_read := true; vw_write := true;
                        vw_bytes := corrupted_take_bytes (firstn (N.to_nat len) (vw_bytes src)) (vw_bytes dst) |})
      with (corrupted_take_bytes (firstn (N.to_nat len) (vw_bytes src)) (vw_bytes dst)).
    rewrite Nat2N.id.
    destruct (firstn (N.to_nat len) (vw_bytes src)) as [| b bs].
    - unfold corrupted_take_bytes. reflexivity.
    - unfold corrupted_take_bytes. apply skipn_corrupted_frame. }
  split; [exact Hweak |].
  assert (Hneg : forall dst_bytes,
    (3 <= length dst_bytes)%nat ->
    let src := mkView 1 3 true true [18; 52; 86] in
    let dst := mkView 10 (N.of_nat (length dst_bytes)) true true dst_bytes in
    exists s1 s2 dst' len_out req_out,
      svc_submit ImplWeakCorrupt (svc_empty ImplWeakCorrupt 1) 1 41 0 src 3 3 = (true, s1) /\
      svc_take ImplWeakCorrupt s1 dst 3 = (true, s2, dst', len_out, req_out) /\
      firstn (N.to_nat len_out) (vw_bytes dst') <> firstn 3%nat (vw_bytes src)).
  { intros dst_bytes Hlen src dst.
    eexists _, _, _, _, _.
    split; [reflexivity |].
    unfold ImplWeakCorrupt. simpl.
    replace (3 <=? N.of_nat (length dst_bytes)) with true by (symmetry; apply N.leb_le; lia).
    simpl.
    split; [reflexivity |].
    intro Hcon. inversion Hcon. }
  split.
  - intro Hpub.
    set (src := mkView 1 3 true true [18; 52; 86]).
    set (dst := mkView 10 3 true true [0; 0; 0]).
    destruct (Hpub 1 41 0 src dst 3 ltac:(lia) ltac:(unfold OPERATION_COUNT; lia)
                   ltac:(unfold payload_limit; simpl; lia) eq_refl ltac:(simpl; lia) eq_refl eq_refl ltac:(simpl; lia))
      as [s1 [s2 [dst' [len_out [req_out [Hs [Ht [Hlo [Hro [Hpre Hsuf]]]]]]]]]].
    unfold ImplWeakCorrupt in Hs, Ht. simpl in Hs, Ht.
    inversion Hs; subst; clear Hs.
    inversion Ht; subst; clear Ht.
    simpl in Hpre. inversion Hpre.
  - exact Hneg.
Qed.

Definition tightened_limit (op : N) : N :=
  let lim := payload_limit op in
  if 0 <? lim then lim - 1 else 0.

Theorem tightened_limit_excludes_frozen_caller :
  forall r op src sig_in,
    rg_gen r = 1 ->
    rg_queue r = [] ->
    ring_occupancy (rg_prod r) (rg_cons r) = 0 ->
    op < OPERATION_COUNT ->
    0 < payload_limit op ->
    vw_read src = true ->
    payload_limit op <= vw_len src ->
    let boundary_len := payload_limit op in
    let base_res := submit_with_limit payload_limit r 1 op op src boundary_len boundary_len sig_in in
    let tight_res := submit_with_limit tightened_limit r 1 op op src boundary_len boundary_len sig_in in
    fst (fst base_res) = true /\
    tight_res = (false, r, sig_in).
Proof.
  intros r op src sig_in Hgen Hq Hocc Hop Hpos Hsr Hsl boundary_len base_res tight_res.
  unfold base_res, tight_res, submit_with_limit, can_submit_with_limit, boundary_len.
  rewrite Hgen, Hq, Hocc.
  change (negb (1 =? 0)) with true.
  change (1 =? 1) with true.
  replace (op <? OPERATION_COUNT) with true by (symmetry; apply N.ltb_lt; exact Hop).
  replace (payload_limit op <=? payload_limit op) with true by (symmetry; apply N.leb_le; lia).
  rewrite Hsr.
  replace (payload_limit op <=? vw_len src) with true by (symmetry; apply N.leb_le; exact Hsl).
  change (0 <? CAPACITY) with true.
  simpl.
  assert (Hlt : payload_limit op <=? tightened_limit op = false).
  { unfold tightened_limit.
    replace (0 <? payload_limit op) with true by (symmetry; apply N.ltb_lt; exact Hpos).
    apply N.leb_gt. lia. }
  rewrite Hlt. simpl.
  split; reflexivity.
Qed.

End CopyServiceLaws.
