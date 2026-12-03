(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith Lia.
Import ListNotations.

(* Sealed-sentry export exclusion, 8-predicate capability entry guard, and
   image-wide scalar-profile auditing for protected foreign entry
   ([Q25ap](../../PLAN.md#q25ap), [Q25aq](../../PLAN.md#q25aq)). *)
Module PacketEntryExclusion.

Open Scope N_scope.

(* ================================================================= *)
(* Part 1: Sealed-Sentry Export Table and Adversarial Derivation     *)
(* ================================================================= *)

Inductive SymbolVisibility : Type :=
| VisLocal
| VisGlobalExport.

Inductive CapKind : Type :=
| CapData
| CapSealedSentry
| CapRawCode.

Record ExportEntry : Type := mkExportEntry {
  exp_addr : N;
  exp_vis : SymbolVisibility;
  exp_kind : CapKind;
}.

Record LinkImage : Type := mkLinkImage {
  img_guard_pc : N;
  img_raw_pc : N;
  img_exports : list ExportEntry;
}.

Record CapValue : Type := mkCapValue {
  cv_kind : CapKind;
  cv_addr : N;
  cv_tag : bool;
  cv_sealed : bool;
}.

Inductive CallerDerivable (img : LinkImage) : CapValue -> Prop :=
| CDExport : forall e,
    In e (img_exports img) ->
    exp_vis e = VisGlobalExport ->
    CallerDerivable img
      (mkCapValue (exp_kind e) (exp_addr e) true
        (match exp_kind e with
         | CapSealedSentry => true
         | CapData | CapRawCode => false
         end))
| CDSealSentry : forall a,
    CallerDerivable img (mkCapValue CapRawCode a true false) ->
    CallerDerivable img (mkCapValue CapSealedSentry a true true)
| CDAdjustRawCode : forall a a',
    CallerDerivable img (mkCapValue CapRawCode a true false) ->
    CallerDerivable img (mkCapValue CapRawCode a' true false)
| CDAdjustData : forall a a',
    CallerDerivable img (mkCapValue CapData a true false) ->
    CallerDerivable img (mkCapValue CapData a' true false)
| CDUntag : forall k a s,
    CallerDerivable img (mkCapValue k a true s) ->
    CallerDerivable img (mkCapValue k a false s).

Definition CanJumpTo (c : CapValue) (target : N) : Prop :=
  cv_tag c = true /\
  cv_addr c = target /\
  (cv_kind c = CapSealedSentry \/ cv_kind c = CapRawCode).

Definition image_exports_only_sealed_guard (img : LinkImage) : Prop :=
  img_guard_pc img <> img_raw_pc img /\
  (forall e,
     In e (img_exports img) ->
     exp_vis e = VisGlobalExport ->
     exp_kind e = CapData \/
     (exp_kind e = CapSealedSentry /\ exp_addr e = img_guard_pc img)).

Lemma caller_derivable_sealed_guard_inv : forall img c,
  image_exports_only_sealed_guard img ->
  CallerDerivable img c ->
  cv_kind c <> CapRawCode /\
  (cv_kind c = CapSealedSentry -> cv_addr c = img_guard_pc img).
Proof.
  intros img c [_ Hexports] Hder.
  induction Hder; simpl in *.
  - specialize (Hexports e H H0).
    destruct Hexports as [Hdata | [Hsentry Haddr]].
    + rewrite Hdata. split; discriminate.
    + rewrite Hsentry. split; [discriminate | intros _; exact Haddr].
  - destruct IHHder as [Hnotraw _]. exfalso. apply Hnotraw. reflexivity.
  - destruct IHHder as [Hnotraw _]. exfalso. apply Hnotraw. reflexivity.
  - split; discriminate.
  - exact IHHder.
Qed.

Theorem sealed_sentry_excludes_raw_entry : forall img c,
  image_exports_only_sealed_guard img ->
  CallerDerivable img c ->
  ~ CanJumpTo c (img_raw_pc img).
Proof.
  intros img c Himg Hder [_ [Haddr [Hsentry | Hraw]]].
  - destruct (caller_derivable_sealed_guard_inv img c Himg Hder) as [_ Hguard].
    destruct Himg as [Hneq _].
    apply Hneq. rewrite <- (Hguard Hsentry), Haddr. reflexivity.
  - destruct (caller_derivable_sealed_guard_inv img c Himg Hder) as [Hnotraw _].
    apply Hnotraw. exact Hraw.
Qed.

Theorem exported_raw_symbol_allows_bypass : forall img a,
  In (mkExportEntry a VisGlobalExport CapRawCode) (img_exports img) ->
  exists c, CallerDerivable img c /\ CanJumpTo c (img_raw_pc img).
Proof.
  intros img a Hin.
  exists (mkCapValue CapRawCode (img_raw_pc img) true false).
  split.
  - apply (CDAdjustRawCode img a (img_raw_pc img)).
    exact (CDExport img (mkExportEntry a VisGlobalExport CapRawCode) Hin eq_refl).
  - repeat split; try reflexivity. right. reflexivity.
Qed.

(* ================================================================= *)
(* Part 2: Concrete Four-Argument Guard and Malformed Predicates     *)
(* ================================================================= *)

Definition PERM_LOAD : N := 2.
Definition PERM_STORE : N := 4.
Definition PERM_LOAD_STORE : N := 6.

Definition ARENA_SIZE : N := 136.
Definition RESULT_SIZE : N := 56.
Definition DST_DESC_SIZE : N := 40.
Definition PKT_DESC_SIZE : N := 40.

Record CapArg : Type := mkCapArg {
  arg_tag : N;
  arg_sealed : N;
  arg_base : N;
  arg_addr : N;
  arg_len : N;
  arg_perm : N;
}.

Record EntryArgs : Type := mkEntryArgs {
  ea_arena : CapArg;
  ea_result : CapArg;
  ea_dst : CapArg;
  ea_pkt : CapArg;
}.

Definition guard_arg_ok (expected_len expected_perm : N) (c : CapArg) : bool :=
  negb (arg_tag c =? 0) &&
  (arg_sealed c =? 0) &&
  (arg_addr c =? arg_base c) &&
  (arg_base c mod 8 =? 0) &&
  (arg_len c =? expected_len) &&
  (arg_perm c =? expected_perm).

Definition guard_args_nonoverlapping (args : EntryArgs) : bool :=
  (arg_base (ea_arena args) + ARENA_SIZE <=? arg_base (ea_result args)) &&
  (arg_base (ea_result args) + RESULT_SIZE <=? arg_base (ea_dst args)) &&
  (arg_base (ea_dst args) + DST_DESC_SIZE <=? arg_base (ea_pkt args)).

Inductive GuardOutcome : Type :=
| ReachRaw
| ExitRefuse (rc : N).

Definition run_entry_guard (args : EntryArgs) : GuardOutcome :=
  if guard_arg_ok ARENA_SIZE PERM_LOAD_STORE (ea_arena args) &&
     guard_arg_ok RESULT_SIZE PERM_LOAD_STORE (ea_result args) &&
     guard_arg_ok DST_DESC_SIZE PERM_LOAD_STORE (ea_dst args) &&
     guard_arg_ok PKT_DESC_SIZE PERM_LOAD (ea_pkt args) &&
     guard_args_nonoverlapping args
  then ReachRaw
  else ExitRefuse 1.

Definition malformed_untagged (c : CapArg) : Prop := arg_tag c = 0.
Definition malformed_sealed (c : CapArg) : Prop := arg_sealed c <> 0.
Definition malformed_shifted_cursor (c : CapArg) : Prop := arg_addr c <> arg_base c.
Definition malformed_misaligned_base (c : CapArg) : Prop := arg_base c mod 8 <> 0.
Definition malformed_packet_len (c : CapArg) : Prop := arg_len c <> PKT_DESC_SIZE.
Definition malformed_result_len (c : CapArg) : Prop := arg_len c <> RESULT_SIZE.
Definition malformed_packet_perm (c : CapArg) : Prop := arg_perm c <> PERM_LOAD.

Definition malformed_overlapping_args (args : EntryArgs) : Prop :=
  arg_base (ea_result args) < arg_base (ea_arena args) + ARENA_SIZE \/
  arg_base (ea_dst args) < arg_base (ea_result args) + RESULT_SIZE \/
  arg_base (ea_pkt args) < arg_base (ea_dst args) + DST_DESC_SIZE.

Lemma guard_arg_ok_true : forall elen eperm c,
  guard_arg_ok elen eperm c = true ->
  arg_tag c <> 0 /\
  arg_sealed c = 0 /\
  arg_addr c = arg_base c /\
  arg_base c mod 8 = 0 /\
  arg_len c = elen /\
  arg_perm c = eperm.
Proof.
  intros elen eperm c Hok.
  unfold guard_arg_ok in Hok.
  repeat rewrite andb_true_iff in Hok.
  destruct Hok as [[[[[Htag Hseal] Haddr] Halign] Hlen] Hperm].
  rewrite negb_true_iff in Htag.
  apply N.eqb_neq in Htag.
  apply N.eqb_eq in Hseal, Haddr, Halign, Hlen, Hperm.
  repeat split; assumption.
Qed.

Lemma guard_args_nonoverlapping_true : forall args,
  guard_args_nonoverlapping args = true ->
  arg_base (ea_arena args) + ARENA_SIZE <= arg_base (ea_result args) /\
  arg_base (ea_result args) + RESULT_SIZE <= arg_base (ea_dst args) /\
  arg_base (ea_dst args) + DST_DESC_SIZE <= arg_base (ea_pkt args).
Proof.
  intros args Hok.
  unfold guard_args_nonoverlapping in Hok.
  repeat rewrite andb_true_iff in Hok.
  destruct Hok as [[H01 H12] H23].
  apply N.leb_le in H01, H12, H23.
  repeat split; assumption.
Qed.

Lemma guard_cond_false_refuses : forall b,
  b = false -> (if b then ReachRaw else ExitRefuse 1) = ExitRefuse 1.
Proof.
  intros b Hb. rewrite Hb. reflexivity.
Qed.

Ltac refuse_from_cond :=
  unfold run_entry_guard;
  let Hcond := fresh "Hcond" in
  match goal with
  | |- (if ?c then ReachRaw else ExitRefuse 1) = ExitRefuse 1 =>
      destruct c eqn:Hcond; [exfalso | reflexivity]
  end;
  repeat rewrite andb_true_iff in Hcond;
  destruct Hcond as [[[[Ha Hr] Hd] Hp] Hov];
  apply guard_arg_ok_true in Ha, Hr, Hd, Hp;
  apply guard_args_nonoverlapping_true in Hov;
  lia.

Theorem guard_refuses_untagged_or_sealed : forall args,
  (malformed_untagged (ea_arena args) \/ malformed_untagged (ea_result args) \/
   malformed_untagged (ea_dst args) \/ malformed_untagged (ea_pkt args) \/
   malformed_sealed (ea_arena args) \/ malformed_sealed (ea_result args) \/
   malformed_sealed (ea_dst args) \/ malformed_sealed (ea_pkt args)) ->
  run_entry_guard args = ExitRefuse 1.
Proof.
  intros args Hbad.
  unfold malformed_untagged, malformed_sealed in Hbad.
  refuse_from_cond.
Qed.

Theorem guard_refuses_shifted_or_misaligned : forall args,
  (malformed_shifted_cursor (ea_arena args) \/ malformed_shifted_cursor (ea_result args) \/
   malformed_shifted_cursor (ea_dst args) \/ malformed_shifted_cursor (ea_pkt args) \/
   malformed_misaligned_base (ea_arena args) \/ malformed_misaligned_base (ea_result args) \/
   malformed_misaligned_base (ea_dst args) \/ malformed_misaligned_base (ea_pkt args)) ->
  run_entry_guard args = ExitRefuse 1.
Proof.
  intros args Hbad.
  unfold malformed_shifted_cursor, malformed_misaligned_base in Hbad.
  refuse_from_cond.
Qed.

Theorem guard_refuses_truncated_packet_or_result : forall args,
  (malformed_packet_len (ea_pkt args) \/ malformed_result_len (ea_result args)) ->
  run_entry_guard args = ExitRefuse 1.
Proof.
  intros args Hbad.
  unfold malformed_packet_len, malformed_result_len in Hbad.
  refuse_from_cond.
Qed.

Theorem guard_refuses_writable_packet_descriptor : forall args,
  malformed_packet_perm (ea_pkt args) ->
  run_entry_guard args = ExitRefuse 1.
Proof.
  intros args Hbad.
  unfold malformed_packet_perm in Hbad.
  refuse_from_cond.
Qed.

Theorem guard_refuses_overlapping_arguments : forall args,
  malformed_overlapping_args args ->
  run_entry_guard args = ExitRefuse 1.
Proof.
  intros args Hbad.
  unfold malformed_overlapping_args in Hbad.
  refuse_from_cond.
Qed.

Definition valid_entry_args (frame : N) : EntryArgs :=
  mkEntryArgs
    (mkCapArg 1 0 frame frame ARENA_SIZE PERM_LOAD_STORE)
    (mkCapArg 1 0 (frame + 136) (frame + 136) RESULT_SIZE PERM_LOAD_STORE)
    (mkCapArg 1 0 (frame + 192) (frame + 192) DST_DESC_SIZE PERM_LOAD_STORE)
    (mkCapArg 1 0 (frame + 232) (frame + 232) PKT_DESC_SIZE PERM_LOAD).

Lemma aligned8_shift : forall frame k,
  frame mod 8 = 0 -> (frame + 8 * k) mod 8 = 0.
Proof.
  intros frame k Hmod.
  rewrite N.Div0.add_mod.
  rewrite Hmod, N.add_0_l, N.mul_comm, N.Div0.mod_mul.
  reflexivity.
Qed.

Theorem valid_short_or_overlap_reaches_raw : forall frame,
  frame mod 8 = 0 ->
  run_entry_guard (valid_entry_args frame) = ReachRaw.
Proof.
  intros frame Hmod.
  assert (H136 : (frame + 136) mod 8 = 0) by (replace 136 with (8 * 17) by lia; apply aligned8_shift; exact Hmod).
  assert (H192 : (frame + 192) mod 8 = 0) by (replace 192 with (8 * 24) by lia; apply aligned8_shift; exact Hmod).
  assert (H232 : (frame + 232) mod 8 = 0) by (replace 232 with (8 * 29) by lia; apply aligned8_shift; exact Hmod).
  unfold run_entry_guard, valid_entry_args, guard_arg_ok, guard_args_nonoverlapping; simpl.
  rewrite Hmod, H136, H192, H232.
  repeat rewrite N.eqb_refl.
  assert (Hle1 : (frame + ARENA_SIZE <=? frame + 136) = true) by (apply N.leb_le; unfold ARENA_SIZE; lia).
  assert (Hle2 : (frame + 136 + RESULT_SIZE <=? frame + 192) = true) by (apply N.leb_le; unfold RESULT_SIZE; lia).
  assert (Hle3 : (frame + 192 + DST_DESC_SIZE <=? frame + 232) = true) by (apply N.leb_le; unfold DST_DESC_SIZE; lia).
  rewrite Hle1, Hle2, Hle3.
  reflexivity.
Qed.

(* ================================================================= *)
(* Part 3: Whole-Image Scalar-Profile Audit (Q25aq)                  *)
(* ================================================================= *)

Definition SCALAR_COLD_BRANCH_WORD : N := 35750103. (* 0x022180D7: vadd.vv v1,v2,v3 *)

Record Instruction : Type := mkInstruction {
  insn_pc : N;
  insn_word : N;
  insn_executed_on_pass : bool;
}.

Definition word_in_scalar_profile (word : N) : bool :=
  negb ((word mod 128) =? 87).

Definition profile_accepts_image (insns : list Instruction) : bool :=
  forallb (fun insn => word_in_scalar_profile (insn_word insn)) insns.

Theorem cold_branch_out_of_profile_detected : forall prefix pc suffix,
  let cold_insn := mkInstruction pc SCALAR_COLD_BRANCH_WORD false in
  profile_accepts_image (prefix ++ cold_insn :: suffix) = false.
Proof.
  intros prefix pc suffix.
  unfold profile_accepts_image.
  rewrite forallb_app.
  simpl.
  replace (word_in_scalar_profile SCALAR_COLD_BRANCH_WORD) with false by (vm_compute; reflexivity).
  rewrite andb_false_r.
  reflexivity.
Qed.

End PacketEntryExclusion.
