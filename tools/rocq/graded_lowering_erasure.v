(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool.
Require Import graded_pure graded_domains graded_domain_exprs graded_cbv graded_cbv_span_carrier
  graded_cbv_span graded_modal graded_modal_cbv graded_cbv_erasure.
Import ListNotations GradedPure GradedDomains GradedDomainExprs GradedCbv GradedCbvSpan
  GradedModal GradedModalCbv GradedCbvErasure.

(* Q25be graded lowering and erasure onto concrete byte/record runtime
   representations, symbolic grade-indexed type conversion and weakening,
   and generic record field allowance substitution.

   Contract owners:
   - [Q25be](../../PLAN.md#q25be)
   - [Dimensions and lawful domains](../../docs/extensions/graded-foundation.md#dimensions-and-lawful-domains)
   - [Evidence for each deployed claim](../../docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim) *)
Module GradedLoweringErasure.

(* ================================================================= *)
(* Part 1: Concrete Byte/Record Runtime State and Zero-Byte Erasure  *)
(* ================================================================= *)

Record source_record := {
  src_erased_binder : nat;
  src_box0_payload : nat;
  src_type_only_extent : nat;
  src_retained_byte : span_byte;
  src_retained_count : nat;
}.

Record runtime_record := {
  rec_retained_byte : span_byte;
  rec_retained_count : nat;
}.

Definition lower_record (s : source_record) : runtime_record :=
  {| rec_retained_byte := src_retained_byte s;
     rec_retained_count := src_retained_count s |}.

Record layout_field := {
  field_bytes : nat;
  field_computation_grade : nat;
  field_is_type_only : bool;
}.

Definition lowered_field_bytes (f : layout_field) : nat :=
  if Nat.eqb (field_computation_grade f) 0 then 0 else field_bytes f.

Definition lowered_record_bytes (fields : list layout_field) : nat :=
  fold_right (fun f acc => lowered_field_bytes f + acc) 0 fields.

Definition erased_arg_bytes (allowance width : nat) : nat :=
  if Nat.eqb allowance 0 then 0 else width.

Definition erased_box_bytes (box_grade width : nat) : nat :=
  if Nat.eqb box_grade 0 then 0 else width.

Theorem erased_components_occupy_zero_bytes : forall width fields,
  erased_arg_bytes 0 width = 0 /\
  erased_box_bytes 0 width = 0 /\
  lowered_field_bytes {| field_bytes := width; field_computation_grade := 0; field_is_type_only := true |} = 0 /\
  lowered_record_bytes ({| field_bytes := width; field_computation_grade := 0; field_is_type_only := true |} :: fields) =
    lowered_record_bytes fields.
Proof.
  intros width fields. repeat split; reflexivity.
Qed.

Lemma lowered_record_ignores_erased_fields : forall s1 s2,
  src_retained_byte s1 = src_retained_byte s2 ->
  src_retained_count s1 = src_retained_count s2 ->
  lower_record s1 = lower_record s2.
Proof.
  intros s1 s2 same_byte same_count.
  unfold lower_record. rewrite same_byte, same_count. reflexivity.
Qed.

(* ================================================================= *)
(* Part 2: NatExact and NatBound CBV Lowering and Erasure Simulation *)
(* ================================================================= *)

Record graded_lowering_arg := {
  arg_slice : slice_argument;
  arg_box0_payload : nat;
  arg_type_only_extent : nat;
}.

Record runtime_lowering_execution := {
  rt_span_exec : execution byte_span (observation span_event);
  rt_record : runtime_record;
}.

Definition source_values_with_record (values : nat -> nat) (srec : source_record) : nat -> nat :=
  extend_values (extend_values (extend_values values 900 (src_erased_binder srec))
    901 (src_box0_payload srec)) 902 (src_type_only_extent srec).

Definition run_source_lowering_cbv (args : list graded_lowering_arg) (values : nat -> nat)
    (body : index) (owner : byte_span) (srec : source_record) : runtime_lowering_execution :=
  {| rt_span_exec :=
       evaluate_span_sequence (map arg_slice args) (source_values_with_record values srec) body owner;
     rt_record := lower_record srec |}.

Definition run_lowered_cbv (args : list graded_lowering_arg) (values : nat -> nat)
    (body : index) (owner : byte_span) (srec : source_record) : runtime_lowering_execution :=
  {| rt_span_exec :=
       evaluate_erased_span_sequence (map arg_slice args) values body owner;
     rt_record := lower_record srec |}.

Definition zero_binder_absent (body : index) : Prop :=
  ~ In 900 (index_reads body) /\ ~ In 901 (index_reads body) /\ ~ In 902 (index_reads body).

Lemma source_values_agree_outside_erased : forall values srec body,
  zero_binder_absent body ->
  forall name, In name (index_reads body) ->
    values name = source_values_with_record values srec name.
Proof.
  intros values srec body [no900 [no901 no902]] name present.
  unfold source_values_with_record, extend_values.
  destruct (Nat.eqb name 902) eqn:e902.
  - apply Nat.eqb_eq in e902. subst name. contradiction.
  - destruct (Nat.eqb name 901) eqn:e901.
    + apply Nat.eqb_eq in e901. subst name. contradiction.
    + destruct (Nat.eqb name 900) eqn:e900; [| reflexivity].
      apply Nat.eqb_eq in e900. subst name. contradiction.
Qed.

Theorem cbv_lowering_erasure_simulation : forall mode
    (args : list graded_lowering_arg) env body checked values owner srec,
  infer_with (mode_allowsb mode) env
    (natural_telescope (map binder_grade (map arg_slice args)) body) = Some checked ->
  zero_binder_absent body ->
  run_lowered_cbv args values body owner srec =
    run_source_lowering_cbv args values body owner srec.
Proof.
  intros mode args env body checked values owner srec checked_ok absent.
  unfold run_lowered_cbv, run_source_lowering_cbv. f_equal.
  unfold evaluate_erased_span_sequence, evaluate_span_sequence.
  assert (params : map parameter (map scoped_argument (map arg_slice args)) =
                   map binder_grade (map arg_slice args)).
  { rewrite map_map. reflexivity. }
  rewrite <- params in checked_ok.
  apply (infer_with_sound (mode_allows mode) (mode_allowsb mode) (mode_allows_sound mode)) in checked_ok.
  eapply erased_sequence_agrees_derives with (allows := mode_allows mode).
  - exact (mode_allows_zero mode).
  - exact checked_ok.
  - intros name present. symmetry.
    exact (source_values_agree_outside_erased values srec body absent name present).
Qed.

Theorem cbv_lowering_preserves_order_and_writeback : forall mode
    (args : list graded_lowering_arg) env body checked values owner srec
    prefix argument suffix ready after prefix_effects,
  infer_with (mode_allowsb mode) env
    (natural_telescope (map binder_grade (map arg_slice args)) body) = Some checked ->
  zero_binder_absent body ->
  map arg_slice args = prefix ++ argument :: suffix ->
  ArgumentsReturned (map scoped_argument prefix) values owner ready after prefix_effects ->
  usable_slice argument after = true ->
  (forall later, In later suffix ->
    holdfast_int_ne 4 (owner_index later) (owner_index argument) = true) ->
  let executed := rt_span_exec (run_lowered_cbv args values body owner srec) in
  span_descriptor (final_state executed) = span_descriptor owner /\
  span_read (final_state executed) (owner_index argument) = replacement argument.
Proof.
  intros mode args env body checked values owner srec
    prefix argument suffix ready after prefix_effects
    checked_ok absent split_eq returned usable disjoint.
  cbn zeta.
  unfold run_lowered_cbv. cbn [rt_span_exec].
  destruct (cbv_span_erasure_preserves_owner_and_frame mode (map arg_slice args)
    env body checked values owner checked_ok) as [_ [desc [_ [writeback _]]]].
  split; [exact desc |].
  eapply writeback; eassumption.
Qed.

Theorem cbv_lowering_preserves_frame : forall mode
    (args : list graded_lowering_arg) env body checked values owner srec idx,
  infer_with (mode_allowsb mode) env
    (natural_telescope (map binder_grade (map arg_slice args)) body) = Some checked ->
  (forall argument, In argument (map arg_slice args) ->
    holdfast_int_ne 4 (owner_index argument) idx = true) ->
  let executed := rt_span_exec (run_lowered_cbv args values body owner srec) in
  span_descriptor (final_state executed) = span_descriptor owner /\
  span_read (final_state executed) idx = span_read owner idx.
Proof.
  intros mode args env body checked values owner srec idx checked_ok outside.
  cbn zeta. unfold run_lowered_cbv. cbn [rt_span_exec].
  destruct (cbv_span_erasure_preserves_owner_and_frame mode (map arg_slice args)
    env body checked values owner checked_ok) as [_ [desc [frame _]]].
  split; [exact desc |].
  now apply frame.
Qed.

Theorem cbv_lowering_preserves_failure_prefix : forall mode
    (args : list graded_lowering_arg) env body checked values owner srec
    prefix failed suffix ready after prefix_effects final failure_effects reason,
  infer_with (mode_allowsb mode) env
    (natural_telescope (map binder_grade (map arg_slice args)) body) = Some checked ->
  map arg_slice args = prefix ++ failed :: suffix ->
  ArgumentsReturned (map scoped_argument prefix) values owner ready after prefix_effects ->
  run_slice_argument failed after =
    {| final_state := final; trace := failure_effects; result := Failed reason |} ->
  let executed := rt_span_exec (run_lowered_cbv args values body owner srec) in
  executed =
    {| final_state := final;
       trace := prefix_effects ++ map ArgumentEvent failure_effects;
       result := Failed reason |} /\
  span_descriptor final = span_descriptor owner /\
  (forall idx,
    (forall argument, In argument (prefix ++ [failed]) ->
      holdfast_int_ne 4 (owner_index argument) idx = true) ->
    span_read final idx = span_read owner idx).
Proof.
  intros mode args env body checked values owner srec
    prefix failed suffix ready after prefix_effects final failure_effects reason
    checked_ok split_eq returned failure.
  cbn zeta. unfold run_lowered_cbv. cbn [rt_span_exec].
  destruct (cbv_span_erasure_preserves_owner_and_frame mode (map arg_slice args)
    env body checked values owner checked_ok) as [_ [_ [_ [_ fail_prop]]]].
  eapply fail_prop; eassumption.
Qed.

Theorem erased_witness_noninterference : forall mode
    (args1 args2 : list graded_lowering_arg) env body checked values owner srec1 srec2,
  map arg_slice args1 = map arg_slice args2 ->
  src_retained_byte srec1 = src_retained_byte srec2 ->
  src_retained_count srec1 = src_retained_count srec2 ->
  infer_with (mode_allowsb mode) env
    (natural_telescope (map binder_grade (map arg_slice args1)) body) = Some checked ->
  zero_binder_absent body ->
  run_lowered_cbv args1 values body owner srec1 =
    run_lowered_cbv args2 values body owner srec2 /\
  run_source_lowering_cbv args1 values body owner srec1 =
    run_source_lowering_cbv args2 values body owner srec2.
Proof.
  intros mode args1 args2 env body checked values owner srec1 srec2
    same_slices same_byte same_count checked_ok absent.
  assert (same_rec : lower_record srec1 = lower_record srec2).
  { now apply lowered_record_ignores_erased_fields. }
  assert (lowered_eq : run_lowered_cbv args1 values body owner srec1 =
                       run_lowered_cbv args2 values body owner srec2).
  { unfold run_lowered_cbv. now rewrite same_slices, same_rec. }
  split; [exact lowered_eq |].
  rewrite <- (cbv_lowering_erasure_simulation mode args1 env body checked values owner srec1 checked_ok absent).
  rewrite same_slices in checked_ok.
  rewrite <- (cbv_lowering_erasure_simulation mode args2 env body checked values owner srec2 checked_ok absent).
  exact lowered_eq.
Qed.

Definition apply_erased_box0 {State Event : Type} (values : nat -> nat)
    (body : index) (argument : State -> execution State Event)
    (initial : State) : execution State (observation Event) :=
  let evaluated := argument initial in
  let effects := map ArgumentEvent (trace evaluated) in
  match result evaluated with
  | Failed reason =>
      {| final_state := final_state evaluated; trace := effects; result := Failed reason |}
  | Returned _ =>
      let next := evaluate_natural_body values body (final_state evaluated) in
      {| final_state := final_state next;
         trace := effects ++ ArgumentReturned 0 :: trace next;
         result := result next |}
  end.

Theorem box0_payload_erased_in_modal_cbv : forall scope name motive_name body checked
    (payload1 payload2 : nat) (argument1 argument2 : nat -> execution nat nat) initial after effects,
  find_kind scope name = None ->
  check_modal (mode_allowsb BoundMode) false scope
    (open_box name motive_name 0 (PromoteNat 0 (IndexLit payload1)) body) = Some checked ->
  argument1 initial = {| final_state := after; trace := effects; result := Returned payload1 |} ->
  argument2 initial = {| final_state := after; trace := effects; result := Returned payload2 |} ->
  erased_box_bytes 0 8 = 0 /\
  forall values,
    final_state (apply_natural_lambda values name body argument1 initial) =
      final_state (apply_natural_lambda values name body argument2 initial) /\
    result (apply_natural_lambda values name body argument1 initial) =
      result (apply_natural_lambda values name body argument2 initial) /\
    apply_erased_box0 values body argument1 initial =
      apply_erased_box0 values body argument2 initial /\
    final_state (apply_erased_box0 values body argument1 initial) =
      final_state (apply_natural_lambda values name body argument1 initial) /\
    result (apply_erased_box0 values body argument1 initial) =
      result (apply_natural_lambda values name body argument1 initial).
Proof.
  intros scope name motive_name body checked payload1 payload2 argument1 argument2
    initial after effects _ checked_ok eval1 eval2.
  split; [reflexivity |].
  intro values.
  pose proof (GradedModalCbv.checked_box_open_preserves_argument_with
    (mode_allows BoundMode) (mode_allowsb BoundMode) false (mode_allows_sound BoundMode)
    nat nat scope name motive_name (PromoteNat 0 (IndexLit payload1)) 0 body checked values
    argument1 initial after effects payload1 checked_ok eval1)
    as (box_grade & source_uses & contents & ret1 & reads1 & box_derives & _ & body_eval1 & app1 & allowed1).
  inversion box_derives; subst box_grade.
  unfold apply_natural_lambda, apply_erased_box0, sequence_argument.
  rewrite eval1, eval2. cbn [final_state trace result].
  unfold evaluate_natural_body.
  cbn in allowed1. apply Nat.le_0_r in allowed1.
  apply (count_occ_not_In Nat.eq_dec) in allowed1.
  pose proof (evaluate_index_reads (extend_values values name payload1) body) as reads_eq.
  rewrite body_eval1 in reads_eq. cbn [snd] in reads_eq. subst reads1.
  assert (ext12 : evaluate_index (extend_values values name payload2) body =
                  evaluate_index (extend_values values name payload1) body).
  { apply evaluate_index_extensional. intros x present.
    unfold extend_values. destruct (Nat.eqb x name) eqn:eq_x.
    - apply Nat.eqb_eq in eq_x. subst x. contradiction.
    - reflexivity. }
  assert (ext0 : evaluate_index values body =
                 evaluate_index (extend_values values name payload1) body).
  { apply evaluate_index_extensional. intros x present.
    unfold extend_values. destruct (Nat.eqb x name) eqn:eq_x.
    - apply Nat.eqb_eq in eq_x. subst x. contradiction.
    - reflexivity. }
  rewrite ext12, ext0, body_eval1.
  repeat split; reflexivity.
Qed.

(* ================================================================= *)
(* Part 3: Symbolic Grade-Indexed Type Conversion and Weakening      *)
(* ================================================================= *)

Inductive indexed_ty (D : Domain) : Type :=
| ITNat
| ITVec (len : GradeExpr D)
| ITBox (q : GradeExpr D) (inner : indexed_ty D)
| ITPi (dom cod : indexed_ty D).

Arguments ITNat {D}.
Arguments ITVec {D} _.
Arguments ITBox {D} _ _.
Arguments ITPi {D} _ _.

Fixpoint grade_ty_sub_dir {D : Domain} (rev : bool) (A B : indexed_ty D) {struct A} : Prop :=
  match A, B with
  | ITNat, ITNat => True
  | ITVec l1, ITVec l2 => gexpr_allows l1 l2 /\ gexpr_allows l2 l1
  | ITBox q1 a1, ITBox q2 a2 =>
      (if rev then gexpr_allows q2 q1 else gexpr_allows q1 q2) /\
      grade_ty_sub_dir rev a1 a2
  | ITPi dom1 cod1, ITPi dom2 cod2 =>
      grade_ty_sub_dir (negb rev) dom1 dom2 /\ grade_ty_sub_dir rev cod1 cod2
  | _, _ => False
  end.

Definition grade_ty_convertible {D : Domain} (A B : indexed_ty D) : Prop :=
  grade_ty_sub_dir false A B.

Fixpoint grade_ty_sub_dir_b {D : Domain} (rev : bool) (A B : indexed_ty D) {struct A} : bool :=
  match A, B with
  | ITNat, ITNat => true
  | ITVec l1, ITVec l2 => gexpr_allowsb l1 l2 && gexpr_allowsb l2 l1
  | ITBox q1 a1, ITBox q2 a2 =>
      (if rev then gexpr_allowsb q2 q1 else gexpr_allowsb q1 q2) &&
      grade_ty_sub_dir_b rev a1 a2
  | ITPi dom1 cod1, ITPi dom2 cod2 =>
      grade_ty_sub_dir_b (negb rev) dom1 dom2 && grade_ty_sub_dir_b rev cod1 cod2
  | _, _ => false
  end.

Definition grade_ty_convertible_b {D : Domain} (A B : indexed_ty D) : bool :=
  grade_ty_sub_dir_b false A B.

Lemma grade_ty_sub_dir_sound : forall (D : Domain) (A B : indexed_ty D) rev,
  grade_ty_sub_dir_b rev A B = true -> grade_ty_sub_dir rev A B.
Proof.
  intros D A. induction A as [| l1 | q1 a1 IHa1 | dom1 IHdom1 cod1 IHcod1];
    intros [| l2 | q2 a2 | dom2 cod2] rev checked; cbn in *; try discriminate; try exact I.
  - apply andb_true_iff in checked as [h1 h2].
    split; now apply gexpr_allows_sound.
  - apply andb_true_iff in checked as [hq ha].
    split; [destruct rev; now apply gexpr_allows_sound | now apply IHa1].
  - apply andb_true_iff in checked as [hd hc].
    split; [now apply IHdom1 | now apply IHcod1].
Qed.

Theorem grade_ty_convertible_sound : forall (D : Domain) (A B : indexed_ty D),
  grade_ty_convertible_b A B = true -> grade_ty_convertible A B.
Proof.
  intros D A B. apply grade_ty_sub_dir_sound.
Qed.

Theorem natbound_grade_monotonicity : forall (q1 q2 : GradeExpr NatBound) A,
  gexpr_allowsb (D := NatBound) q1 q2 = true ->
  grade_ty_convertible (D := NatBound) (ITBox q1 A) (ITBox q2 A) /\
  grade_ty_convertible (D := NatBound)
    (ITBox (D := NatBound) (GVar 0) ITNat)
    (ITBox (D := NatBound) (GAdd (GVar 0) (@GLit NatBound 1)) ITNat) /\
  grade_ty_convertible_b (D := NatBound)
    (ITBox (D := NatBound) (@GLit NatBound 1) ITNat)
    (ITBox (D := NatBound) (@GLit NatBound 3) ITNat) = true.
Proof.
  intros q1 q2 A allowed.
  assert (refl_sub : forall T rev, grade_ty_sub_dir (D := NatBound) rev T T).
  { induction T; intro rev; cbn; repeat split; try intro rho; try apply allows_refl;
      try destruct rev; try intro rho; try apply allows_refl; auto. }
  split; [cbn; split; [now apply gexpr_allows_sound | apply refl_sub] |].
  split; [cbn; split; [intro rho; cbn; apply Nat.le_add_r | exact I] |].
  reflexivity.
Qed.

Theorem natexact_mismatched_grade_refused : forall (q1 q2 : GradeExpr NatExact) A rho,
  eval_gexpr (D := NatExact) rho q1 <> eval_gexpr (D := NatExact) rho q2 ->
  ~ grade_ty_convertible (D := NatExact) (ITBox q1 A) (ITBox q2 A) /\
  grade_ty_convertible_b (D := NatExact)
    (ITBox (D := NatExact) (@GLit NatExact 1) ITNat)
    (ITBox (D := NatExact) (@GLit NatExact 2) ITNat) = false /\
  grade_ty_convertible_b (D := NatExact)
    (ITBox (D := NatExact) (GVar 0) ITNat)
    (ITBox (D := NatExact) (GAdd (GVar 0) (@GLit NatExact 1)) ITNat) = false.
Proof.
  intros q1 q2 A rho neq.
  split; [intros [h _]; apply neq; exact (h rho) |].
  split; reflexivity.
Qed.

Theorem unrelated_box_grade_return_refused :
  check [(0, BoxNat 1)] (BoxValue (BoxName 0)) = Some (used (BoxNat 1) [(0, 1)] []) /\
  grade_ty_convertible_b (D := NatExact)
    (ITBox (D := NatExact) (@GLit NatExact 1) ITNat)
    (ITBox (D := NatExact) (@GLit NatExact 2) ITNat) = false /\
  grade_ty_convertible_b (D := NatBound)
    (ITBox (D := NatBound) (@GLit NatBound 3) ITNat)
    (ITBox (D := NatBound) (@GLit NatBound 2) ITNat) = false /\
  ~ grade_ty_convertible (D := NatExact)
    (ITBox (D := NatExact) (@GLit NatExact 1) ITNat)
    (ITBox (D := NatExact) (@GLit NatExact 2) ITNat) /\
  ~ grade_ty_convertible (D := NatBound)
    (ITBox (D := NatBound) (@GLit NatBound 3) ITNat)
    (ITBox (D := NatBound) (@GLit NatBound 2) ITNat).
Proof.
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split.
  - intros [h _]. specialize (h (fun _ => 0)). cbn in h. discriminate.
  - intros [h _]. specialize (h (fun _ => 0)). cbn in h. apply Nat.leb_le in h. discriminate h.
Qed.

(* ================================================================= *)
(* Part 4: Generic Record Field Allowance Substitution & Soundness   *)
(* ================================================================= *)

Fixpoint subst_gexpr {D : Domain} (sigma : nat -> GradeExpr D) (e : GradeExpr D) : GradeExpr D :=
  match e with
  | GLit q => GLit q
  | GVar x => sigma x
  | GAdd l r => GAdd (subst_gexpr sigma l) (subst_gexpr sigma r)
  | GMul l r => GMul (subst_gexpr sigma l) (subst_gexpr sigma r)
  end.

Theorem eval_gexpr_subst : forall (D : Domain) (sigma : nat -> GradeExpr D) rho (e : GradeExpr D),
  eval_gexpr rho (subst_gexpr sigma e) =
  eval_gexpr (fun x => eval_gexpr rho (sigma x)) e.
Proof.
  intros D sigma rho e. induction e as [q | x | l IHl r IHr | l IHl r IHr]; cbn.
  - reflexivity.
  - reflexivity.
  - now rewrite IHl, IHr.
  - now rewrite IHl, IHr.
Qed.

Record generic_record_field (D : Domain) := {
  gf_name : nat;
  gf_allowance : GradeExpr D;
  gf_byte_width : nat;
}.

Arguments gf_name {D} _.
Arguments gf_allowance {D} _.
Arguments gf_byte_width {D} _.

Definition subst_record_fields {D : Domain} (sigma : nat -> GradeExpr D)
    (fields : list (generic_record_field D)) : list (generic_record_field D) :=
  map (fun f => {| gf_name := gf_name f;
                   gf_allowance := subst_gexpr sigma (gf_allowance f);
                   gf_byte_width := gf_byte_width f |}) fields.

Fixpoint pattern_demands_admitted {D : Domain}
    (fields : list (generic_record_field D)) (demands : list (GradeExpr D)) : Prop :=
  match fields, demands with
  | [], [] => True
  | f :: fs, d :: ds => gexpr_allows d (gf_allowance f) /\ pattern_demands_admitted fs ds
  | _, _ => False
  end.

Fixpoint pattern_demands_admitted_b {D : Domain}
    (fields : list (generic_record_field D)) (demands : list (GradeExpr D)) : bool :=
  match fields, demands with
  | [], [] => true
  | f :: fs, d :: ds => gexpr_allowsb d (gf_allowance f) && pattern_demands_admitted_b fs ds
  | _, _ => false
  end.

Lemma pattern_demands_admitted_sound : forall (D : Domain)
    (fields : list (generic_record_field D)) demands,
  pattern_demands_admitted_b fields demands = true ->
  pattern_demands_admitted fields demands.
Proof.
  intros D fields. induction fields as [| f fs IH]; intros [| d ds] checked; cbn in *;
    try discriminate; try exact I.
  apply andb_true_iff in checked as [hd hds].
  split; [now apply gexpr_allows_sound | now apply IH].
Qed.

Theorem generic_record_subst_preserves_soundness : forall (D : Domain)
    (fields : list (generic_record_field D)) demands sigma,
  pattern_demands_admitted_b fields demands = true ->
  pattern_demands_admitted (subst_record_fields sigma fields) (map (subst_gexpr sigma) demands).
Proof.
  intros D fields demands sigma checked.
  apply pattern_demands_admitted_sound in checked.
  revert demands checked.
  induction fields as [| f fs IH]; intros [| d ds] checked; cbn in *;
    try contradiction; try exact I.
  destruct checked as [hd hds]. split.
  - intro rho. rewrite !eval_gexpr_subst. apply hd.
  - now apply IH.
Qed.

Theorem generic_record_underprovisioned_pattern_refused :
  forall (sigma_exact : nat -> GradeExpr NatExact) (sigma_bound : nat -> GradeExpr NatBound),
    let generic_field_exact := [{| gf_name := 0; gf_allowance := @GVar NatExact 0; gf_byte_width := 1 |}] in
    let generic_field_bound := [{| gf_name := 0; gf_allowance := @GVar NatBound 0; gf_byte_width := 1 |}] in
    sigma_exact 0 = @GLit NatExact 2 ->
    sigma_bound 0 = @GLit NatBound 2 ->
    pattern_demands_admitted_b (subst_record_fields sigma_exact generic_field_exact) [@GLit NatExact 1] = false /\
    pattern_demands_admitted_b (subst_record_fields sigma_bound generic_field_bound) [@GLit NatBound 3] = false /\
    ~ pattern_demands_admitted (subst_record_fields sigma_exact generic_field_exact) [@GLit NatExact 1] /\
    ~ pattern_demands_admitted (subst_record_fields sigma_bound generic_field_bound) [@GLit NatBound 3].
Proof.
  intros sigma_exact sigma_bound generic_field_exact generic_field_bound eq_e eq_b.
  cbn in *. rewrite eq_e, eq_b.
  repeat split; try reflexivity.
  - intros [h _]. specialize (h (fun _ => 0)). cbn in h. discriminate.
  - intros [h _]. specialize (h (fun _ => 0)). cbn in h. apply Nat.leb_le in h. discriminate h.
Qed.

Theorem stale_type_use_demand_row_refused :
  GradedPure.check [natural_binding 0; dependent_entry 2 (twice 0) [(0, 1)]] (Var 2) = None /\
  substitute_telescope [natural_binding 0] 1 (twice 0)
    [dependent_entry 2 (IndexVar 1) [(1, 1)]; dependent_entry 3 (twice 1) [(1, 1)]] = None.
Proof.
  split; reflexivity.
Qed.

(* Concrete executable examples bridging NatExact and NatBound Span erasure. *)

Example exact_lowering_erasure_example :
  let a1 := {| arg_slice := store_at 1 0 9 1 0 None; arg_box0_payload := 17; arg_type_only_extent := 4 |} in
  let a2 := {| arg_slice := store_at 1 1 15 2 2 None; arg_box0_payload := 42; arg_type_only_extent := 8 |} in
  let srec1 := {| src_erased_binder := 11; src_box0_payload := 22; src_type_only_extent := 33;
                  src_retained_byte := byte 7; src_retained_count := 2 |} in
  let srec2 := {| src_erased_binder := 999; src_box0_payload := 888; src_type_only_extent := 777;
                  src_retained_byte := byte 7; src_retained_count := 2 |} in
  let args := [a1; a2] in
  let body := twice 2 in
  (exists checked, infer [] (natural_telescope (map binder_grade (map arg_slice args)) body) = Some checked) /\
  run_lowered_cbv args (fun _ => 0) body initial_owner srec1 =
    run_source_lowering_cbv args (fun _ => 0) body initial_owner srec1 /\
  run_lowered_cbv args (fun _ => 0) body initial_owner srec1 =
    run_lowered_cbv args (fun _ => 0) body initial_owner srec2 /\
  span_read (final_state (rt_span_exec (run_lowered_cbv args (fun _ => 0) body initial_owner srec1))) (at_index 1) = byte 9 /\
  span_read (final_state (rt_span_exec (run_lowered_cbv args (fun _ => 0) body initial_owner srec1))) (at_index 2) = byte 15 /\
  span_read (final_state (rt_span_exec (run_lowered_cbv args (fun _ => 0) body initial_owner srec1))) (at_index 3) = byte 21.
Proof. cbn zeta. split; [eexists; reflexivity | vm_compute; repeat split]. Qed.

Example bound_lowering_erasure_failure_example :
  let a1 := {| arg_slice := store_prefix; arg_box0_payload := 5; arg_type_only_extent := 2 |} in
  let a2 := {| arg_slice := store_failing; arg_box0_payload := 6; arg_type_only_extent := 3 |} in
  let a3 := {| arg_slice := store_suffix; arg_box0_payload := 7; arg_type_only_extent := 4 |} in
  let srec := {| src_erased_binder := 55; src_box0_payload := 66; src_type_only_extent := 77;
                 src_retained_byte := byte 3; src_retained_count := 1 |} in
  let args := [a1; a2; a3] in
  let executed := rt_span_exec (run_lowered_cbv args (fun _ => 0) (twice 2) initial_owner srec) in
  (exists checked, infer_bounded [] (natural_telescope (map binder_grade (map arg_slice args)) (twice 2)) = Some checked) /\
  result executed = Failed 9 /\
  trace executed = slice_events store_prefix ++ [ArgumentReturned 0] ++ slice_events store_failing /\
  span_read (final_state executed) (at_index 0) = byte 0 /\
  span_read (final_state executed) (at_index 1) = byte 9 /\
  span_read (final_state executed) (at_index 2) = byte 15 /\
  span_read (final_state executed) (at_index 3) = byte 21.
Proof. cbn zeta. split; [eexists; reflexivity | vm_compute; repeat split]. Qed.

End GradedLoweringErasure.
