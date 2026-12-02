(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List NArith.NArith ZArith.ZArith Lia.
Import ListNotations.

(* Checked synchronous frontend correspondence for Q25at:
   - SourcePackage digest binding and stale-source refusal;
   - Explicit-vs-inferred term equivalence preserving interpretation and erased projection;
   - Proof and assertion erasure commuting with scalar/record runtime execution;
   - Partial word-operation guard binding and unguarded-site refusal;
   - Exhausted analysis budget leaving an explicit unresolved obligation.

   Contract owners:
   - [Compiler route comparison](../../docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
   - [Contextual inference](../../docs/language/first-release.md#contextual-inference)
   - [Primitive semantics](../../docs/language/first-release.md#primitive-semantics)
   - [Source package](../../docs/assurance/verification-strategy.md#mechanically-produced-evidence)
   - [Q25at](../../PLAN.md#q25at) *)
Module FrontendCorrespondence.

(* ================================================================= *)
(* Part 1: SourcePackage Digest Binding and Stale-Source Refusal     *)
(* ================================================================= *)

Open Scope N_scope.

Record SourcePackage : Type := mkSourcePackage {
  pkg_source_digest : N;
  pkg_syntax_digest : N;
  pkg_core_digest : N;
  pkg_proof_digest : N;
  pkg_erased_digest : N;
}.

Definition pkg_binds_source (src_d syn_d : N) (pkg : SourcePackage) : bool :=
  N.eqb src_d (pkg_source_digest pkg) && N.eqb syn_d (pkg_syntax_digest pkg).

Definition pkg_binds_pipeline (core_d proof_d erased_d : N) (pkg : SourcePackage) : bool :=
  N.eqb core_d (pkg_core_digest pkg)
  && N.eqb proof_d (pkg_proof_digest pkg)
  && N.eqb erased_d (pkg_erased_digest pkg).

Definition admit_source_package
  (src_d syn_d core_d proof_d erased_d : N) (pkg : SourcePackage) : bool :=
  pkg_binds_source src_d syn_d pkg && pkg_binds_pipeline core_d proof_d erased_d pkg.

Theorem source_package_accepts_exact_binding : forall pkg,
  admit_source_package
    (pkg_source_digest pkg)
    (pkg_syntax_digest pkg)
    (pkg_core_digest pkg)
    (pkg_proof_digest pkg)
    (pkg_erased_digest pkg)
    pkg = true.
Proof.
  intro pkg.
  unfold admit_source_package, pkg_binds_source, pkg_binds_pipeline.
  rewrite !N.eqb_refl. reflexivity.
Qed.

Theorem stale_source_digest_refused : forall src_d syn_d core_d proof_d erased_d pkg,
  src_d <> pkg_source_digest pkg \/ syn_d <> pkg_syntax_digest pkg ->
  admit_source_package src_d syn_d core_d proof_d erased_d pkg = false.
Proof.
  intros src_d syn_d core_d proof_d erased_d pkg [Hsrc | Hsyn].
  - unfold admit_source_package, pkg_binds_source.
    destruct (N.eqb src_d (pkg_source_digest pkg)) eqn:Heq.
    + apply N.eqb_eq in Heq. contradiction.
    + reflexivity.
  - unfold admit_source_package, pkg_binds_source.
    destruct (N.eqb syn_d (pkg_syntax_digest pkg)) eqn:Heq.
    + apply N.eqb_eq in Heq. contradiction.
    + rewrite andb_false_r. reflexivity.
Qed.

(* ================================================================= *)
(* Part 2: Fixed-Width Representations and Partial Word Guards       *)
(* ================================================================= *)

Close Scope N_scope.
Open Scope Z_scope.

Inductive IntWidth : Type :=
| W_u8
| W_u16
| W_u32
| W_u64
| W_usize
| W_i8
| W_i16
| W_i32
| W_i64.

Definition width_eqb (w1 w2 : IntWidth) : bool :=
  match w1, w2 with
  | W_u8, W_u8 => true
  | W_u16, W_u16 => true
  | W_u32, W_u32 => true
  | W_u64, W_u64 => true
  | W_usize, W_usize => true
  | W_i8, W_i8 => true
  | W_i16, W_i16 => true
  | W_i32, W_i32 => true
  | W_i64, W_i64 => true
  | _, _ => false
  end.

Lemma width_eqb_refl : forall w, width_eqb w w = true.
Proof.
  destruct w; reflexivity.
Qed.

Lemma width_eqb_eq : forall w1 w2, width_eqb w1 w2 = true <-> w1 = w2.
Proof.
  intros w1 w2. split; intro H.
  - destruct w1, w2; try reflexivity; discriminate.
  - subst w2. apply width_eqb_refl.
Qed.

Definition width_bits (w : IntWidth) : Z :=
  match w with
  | W_u8 => 8
  | W_u16 => 16
  | W_u32 => 32
  | W_u64 => 64
  | W_usize => 64
  | W_i8 => 8
  | W_i16 => 16
  | W_i32 => 32
  | W_i64 => 64
  end.

Definition width_signed (w : IntWidth) : bool :=
  match w with
  | W_i8 | W_i16 | W_i32 | W_i64 => true
  | _ => false
  end.

Definition width_lo (w : IntWidth) : Z :=
  match w with
  | W_u8 | W_u16 | W_u32 | W_u64 | W_usize => 0
  | W_i8 => -128
  | W_i16 => -32768
  | W_i32 => -2147483648
  | W_i64 => -9223372036854775808
  end.

Definition width_hi (w : IntWidth) : Z :=
  match w with
  | W_u8 => 255
  | W_u16 => 65535
  | W_u32 => 4294967295
  | W_u64 => 18446744073709551615
  | W_usize => 18446744073709551615
  | W_i8 => 127
  | W_i16 => 32767
  | W_i32 => 2147483647
  | W_i64 => 9223372036854775807
  end.

Definition in_width_range (w : IntWidth) (z : Z) : bool :=
  (width_lo w <=? z) && (z <=? width_hi w).

Lemma in_width_range_iff : forall w z,
  in_width_range w z = true <-> width_lo w <= z <= width_hi w.
Proof.
  intros w z. unfold in_width_range.
  rewrite andb_true_iff, !Z.leb_le. reflexivity.
Qed.

Lemma width_lo_le_0_le_hi : forall w,
  width_lo w <= 0 <= width_hi w.
Proof.
  destruct w; unfold width_lo, width_hi; lia.
Qed.

Inductive PartialOp : Type :=
| OpAdd
| OpSub
| OpMul
| OpDiv
| OpRem
| OpShl
| OpShr.

Definition partial_op_exact (op : PartialOp) (a b : Z) : Z :=
  match op with
  | OpAdd => a + b
  | OpSub => a - b
  | OpMul => a * b
  | OpDiv => Z.quot a b
  | OpRem => Z.rem a b
  | OpShl => a * Z.pow 2 b
  | OpShr => Z.div a (Z.pow 2 b)
  end.

Definition partial_guard_holds (w : IntWidth) (op : PartialOp) (a b : Z) : bool :=
  match op with
  | OpAdd | OpSub | OpMul => in_width_range w (partial_op_exact op a b)
  | OpDiv => negb (Z.eqb b 0) && in_width_range w (Z.quot a b)
  | OpRem => negb (Z.eqb b 0)
  | OpShl => (0 <=? b) && (b <? width_bits w) && in_width_range w (a * Z.pow 2 b)
  | OpShr => (0 <=? b) && (b <? width_bits w)
  end.

Inductive EmittedPrimitive : Type :=
| PrimExactOp (w : IntWidth) (op : PartialOp)
| PrimCheckedShiftRight (w : IntWidth)
| PrimWrappingShiftLeft (w : IntWidth).

Definition expected_primitive (w : IntWidth) (op : PartialOp) : EmittedPrimitive :=
  match op with
  | OpShr => PrimCheckedShiftRight w
  | OpShl => PrimWrappingShiftLeft w
  | _ => PrimExactOp w op
  end.

Record PartialOpSite : Type := mkPartialOpSite {
  site_span_start : nat;
  site_span_end : nat;
  site_op : PartialOp;
  site_width : IntWidth;
  site_guard_proved : bool;
  site_primitive : EmittedPrimitive;
}.

Definition lower_partial_site (s : PartialOpSite) : option EmittedPrimitive :=
  if site_guard_proved s then Some (site_primitive s) else None.

Lemma rem_in_width_range : forall w a b,
  in_width_range w a = true ->
  b <> 0 ->
  in_width_range w (Z.rem a b) = true.
Proof.
  intros w a b Ha Hb.
  apply in_width_range_iff in Ha.
  apply in_width_range_iff.
  pose proof (width_lo_le_0_le_hi w) as H0.
  pose proof (Z.quot_rem' a b) as Hqr.
  pose proof (Z.rem_bound_abs a b Hb) as Hrem_abs.
  destruct (Z.lt_trichotomy a 0) as [Hneg | [Hzero | Hpos]].
  - assert (Hrem_nonpos : Z.rem a b <= 0) by (apply Z.rem_nonpos; lia).
    assert (Hq_nonpos : b * Z.quot a b <= 0).
    { destruct (Z.eq_dec (Z.quot a b) 0) as [Hq0 | Hqnz].
      - rewrite Hq0. lia.
      - assert (Hprod : Z.abs b <= Z.abs (b * Z.quot a b)).
        { rewrite Z.abs_mul.
          assert (1 <= Z.abs (Z.quot a b)) by lia.
          nia. }
        lia. }
    lia.
  - subst a. rewrite Z.rem_0_l by exact Hb. lia.
  - assert (Hrem_nonneg : 0 <= Z.rem a b) by (apply Z.rem_nonneg; lia).
    assert (Hq_nonneg : 0 <= b * Z.quot a b).
    { destruct (Z.eq_dec (Z.quot a b) 0) as [Hq0 | Hqnz].
      - rewrite Hq0. lia.
      - assert (Hprod : Z.abs b <= Z.abs (b * Z.quot a b)).
        { rewrite Z.abs_mul.
          assert (1 <= Z.abs (Z.quot a b)) by lia.
          nia. }
        lia. }
    lia.
Qed.

Lemma div_pow2_in_width_range : forall w a k,
  in_width_range w a = true ->
  0 <= k ->
  in_width_range w (Z.div a (Z.pow 2 k)) = true.
Proof.
  intros w a k Ha Hk.
  apply in_width_range_iff in Ha.
  apply in_width_range_iff.
  pose proof (width_lo_le_0_le_hi w) as H0.
  assert (Hp : 1 <= Z.pow 2 k).
  { replace 1 with (Z.pow 2 0) by reflexivity.
    apply Z.pow_le_mono_r; lia. }
  pose proof (Z.div_mod a (Z.pow 2 k) ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound a (Z.pow 2 k) ltac:(lia)) as Hmb.
  destruct (Z_le_gt_dec 0 a) as [Hnonneg | Hneg].
  - assert (0 <= Z.div a (Z.pow 2 k)) by (apply Z.div_pos; lia).
    assert (Z.div a (Z.pow 2 k) <= a) by nia.
    lia.
  - assert (Z.div a (Z.pow 2 k) <= 0) by nia.
    assert (a <= Z.div a (Z.pow 2 k)) by nia.
    lia.
Qed.

Theorem guarded_partial_op_binds_primitive_and_in_range : forall w op a b s,
  in_width_range w a = true ->
  in_width_range w b = true ->
  partial_guard_holds w op a b = true ->
  site_op s = op ->
  site_width s = w ->
  site_guard_proved s = true ->
  site_primitive s = expected_primitive w op ->
  lower_partial_site s = Some (expected_primitive w op) /\
  in_width_range w (partial_op_exact op a b) = true.
Proof.
  intros w op a b s Ha Hb Hg Hop Hw Hproved Hprim.
  split.
  - unfold lower_partial_site. rewrite Hproved, Hprim. reflexivity.
  - destruct op; simpl in Hg; simpl.
    + exact Hg.
    + exact Hg.
    + exact Hg.
    + apply andb_true_iff in Hg. destruct Hg as [_ Hq]. exact Hq.
    + apply negb_true_iff in Hg. apply Z.eqb_neq in Hg.
      apply rem_in_width_range; assumption.
    + apply andb_true_iff in Hg. destruct Hg as [_ Hshl]. exact Hshl.
    + apply andb_true_iff in Hg. destruct Hg as [Hk0 _].
      apply Z.leb_le in Hk0.
      apply div_pow2_in_width_range; assumption.
Qed.

Theorem unguarded_partial_op_refused : forall s,
  site_guard_proved s = false ->
  lower_partial_site s = None.
Proof.
  intros s Hfalse.
  unfold lower_partial_site. rewrite Hfalse. reflexivity.
Qed.

(* ================================================================= *)
(* Part 3: Contextual Inference Equivalence and Erasure              *)
(* ================================================================= *)

Inductive Val : Type :=
| VInt (w : IntWidth) (v : Z)
| VBool (b : bool)
| VRange (w : IntWidth) (lo hi : Z)
| VRec (fields : list Val).

Inductive SurfaceExpr : Type :=
| SLit (ann : option IntWidth) (v : Z)
| SBool (b : bool)
| SVar (x : nat)
| SLet (x : nat) (ann : option IntWidth) (rhs body : SurfaceExpr)
| SRange (lo hi : SurfaceExpr)
| SRec (fields : list SurfaceExpr)
| SProj (idx : nat) (rec : SurfaceExpr)
| SAssert (ok : bool) (body : SurfaceExpr).

Inductive CoreExpr : Type :=
| CLit (w : IntWidth) (v : Z)
| CBool (b : bool)
| CVar (w : IntWidth) (x : nat)
| CLet (w : IntWidth) (x : nat) (rhs body : CoreExpr)
| CRange (w : IntWidth) (lo hi : CoreExpr)
| CRec (fields : list CoreExpr)
| CProj (idx : nat) (rec : CoreExpr)
| CProof (ok : bool) (body : CoreExpr).

Inductive ErasedExpr : Type :=
| ELit (w : IntWidth) (v : Z)
| EBool (b : bool)
| EVar (x : nat)
| ELet (x : nat) (rhs body : ErasedExpr)
| ERange (w : IntWidth) (lo hi : ErasedExpr)
| ERec (fields : list ErasedExpr)
| EProj (idx : nat) (rec : ErasedExpr).

Definition ctx_extend (ctx : nat -> option IntWidth) (x : nat) (w : IntWidth)
  : nat -> option IntWidth :=
  fun y => if Nat.eqb y x then Some w else ctx y.

Definition core_int_width (c : CoreExpr) : option IntWidth :=
  match c with
  | CLit w _ => Some w
  | CVar w _ => Some w
  | _ => None
  end.

Fixpoint elab_list
  (f : (nat -> option IntWidth) -> option IntWidth -> SurfaceExpr -> option CoreExpr)
  (ctx : nat -> option IntWidth) (es : list SurfaceExpr) : option (list CoreExpr) :=
  match es with
  | [] => Some []
  | e :: rest =>
      match f ctx None e, elab_list f ctx rest with
      | Some ce, Some crest => Some (ce :: crest)
      | _, _ => None
      end
  end.

Fixpoint elab (ctx : nat -> option IntWidth) (expected : option IntWidth) (e : SurfaceExpr)
  : option CoreExpr :=
  match e with
  | SLit (Some w) v =>
      if in_width_range w v then
        match expected with
        | None => Some (CLit w v)
        | Some exp_w => if width_eqb w exp_w then Some (CLit w v) else None
        end
      else None
  | SLit None v =>
      match expected with
      | Some exp_w => if in_width_range exp_w v then Some (CLit exp_w v) else None
      | None => None
      end
  | SBool b => Some (CBool b)
  | SVar x =>
      match ctx x with
      | Some w =>
          match expected with
          | None => Some (CVar w x)
          | Some exp_w => if width_eqb w exp_w then Some (CVar w x) else None
          end
      | None => None
      end
  | SLet x (Some w) rhs body =>
      match elab ctx (Some w) rhs with
      | Some crhs =>
          match elab (ctx_extend ctx x w) expected body with
          | Some cbody => Some (CLet w x crhs cbody)
          | None => None
          end
      | None => None
      end
  | SLet x None rhs body =>
      match elab ctx None rhs with
      | Some crhs =>
          match core_int_width crhs with
          | Some w =>
              match elab (ctx_extend ctx x w) expected body with
              | Some cbody => Some (CLet w x crhs cbody)
              | None => None
              end
          | None => None
          end
      | None => None
      end
  | SRange lo hi =>
      match elab ctx None hi with
      | Some chi =>
          match core_int_width chi with
          | Some w =>
              match elab ctx (Some w) lo with
              | Some clo => Some (CRange w clo chi)
              | None => None
              end
          | None => None
          end
      | None => None
      end
  | SRec fields =>
      match elab_list elab ctx fields with
      | Some cfields => Some (CRec cfields)
      | None => None
      end
  | SProj idx rec =>
      match elab ctx None rec with
      | Some crec => Some (CProj idx crec)
      | None => None
      end
  | SAssert ok body =>
      if ok then
        match elab ctx expected body with
        | Some cbody => Some (CProof true cbody)
        | None => None
        end
      else None
  end.

Fixpoint erase (c : CoreExpr) : ErasedExpr :=
  match c with
  | CLit w v => ELit w v
  | CBool b => EBool b
  | CVar _ x => EVar x
  | CLet _ x rhs body => ELet x (erase rhs) (erase body)
  | CRange w lo hi => ERange w (erase lo) (erase hi)
  | CRec fields => ERec (map erase fields)
  | CProj idx rec => EProj idx (erase rec)
  | CProof _ body => erase body
  end.

Theorem explicit_inferred_literal_equiv : forall ctx w v,
  in_width_range w v = true ->
  elab ctx (Some w) (SLit None v) = elab ctx (Some w) (SLit (Some w) v) /\
  elab ctx (Some w) (SLit None v) = Some (CLit w v) /\
  erase (CLit w v) = ELit w v.
Proof.
  intros ctx w v Hrange.
  simpl. rewrite Hrange, width_eqb_refl.
  repeat split; reflexivity.
Qed.

Theorem explicit_inferred_range_and_let_equiv : forall ctx len_var x body,
  ctx len_var = Some W_usize ->
  elab ctx None (SRange (SLit None 0) (SVar len_var)) =
  elab ctx None (SRange (SLit (Some W_usize) 0) (SVar len_var)) /\
  elab ctx None (SLet x (Some W_usize) (SLit None 0) body) =
  elab ctx None (SLet x None (SLit (Some W_usize) 0) body) /\
  elab ctx None (SLet x None (SLit None 0) body) = None.
Proof.
  intros ctx len_var x body Hlen.
  split.
  - simpl. rewrite Hlen. reflexivity.
  - split; simpl; reflexivity.
Qed.

Theorem conflicting_width_suffix_and_oob_refused : forall ctx w1 w2 v,
  (w1 <> w2 \/ in_width_range w1 v = false) ->
  elab ctx (Some w2) (SLit (Some w1) v) = None.
Proof.
  intros ctx w1 w2 v [Hneq | Hoob].
  - simpl. destruct (in_width_range w1 v); [| reflexivity].
    destruct (width_eqb w1 w2) eqn:Heq; [| reflexivity].
    apply width_eqb_eq in Heq. contradiction.
  - simpl. rewrite Hoob. reflexivity.
Qed.

(* ================================================================= *)
(* Part 4: Proof Erasure Commutes with Scalar and Record Execution   *)
(* ================================================================= *)

Definition env_extend (env : nat -> option Val) (x : nat) (v : Val) : nat -> option Val :=
  fun y => if Nat.eqb y x then Some v else env y.

Fixpoint eval_core_list
  (f : (nat -> option Val) -> CoreExpr -> option Val)
  (env : nat -> option Val) (cs : list CoreExpr) : option (list Val) :=
  match cs with
  | [] => Some []
  | c :: rest =>
      match f env c, eval_core_list f env rest with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
  end.

Fixpoint eval_core (env : nat -> option Val) (c : CoreExpr) : option Val :=
  match c with
  | CLit w v => Some (VInt w v)
  | CBool b => Some (VBool b)
  | CVar _ x => env x
  | CLet _ x rhs body =>
      match eval_core env rhs with
      | Some rv => eval_core (env_extend env x rv) body
      | None => None
      end
  | CRange w lo hi =>
      match eval_core env lo, eval_core env hi with
      | Some (VInt w1 vlo), Some (VInt w2 vhi) =>
          if width_eqb w w1 && width_eqb w w2 then Some (VRange w vlo vhi) else None
      | _, _ => None
      end
  | CRec fields =>
      match eval_core_list eval_core env fields with
      | Some vs => Some (VRec vs)
      | None => None
      end
  | CProj idx rec =>
      match eval_core env rec with
      | Some (VRec vs) => nth_error vs idx
      | _ => None
      end
  | CProof ok body =>
      if ok then eval_core env body else None
  end.

Fixpoint eval_erased_list
  (f : (nat -> option Val) -> ErasedExpr -> option Val)
  (env : nat -> option Val) (es : list ErasedExpr) : option (list Val) :=
  match es with
  | [] => Some []
  | e :: rest =>
      match f env e, eval_erased_list f env rest with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
  end.

Fixpoint eval_erased (env : nat -> option Val) (e : ErasedExpr) : option Val :=
  match e with
  | ELit w v => Some (VInt w v)
  | EBool b => Some (VBool b)
  | EVar x => env x
  | ELet x rhs body =>
      match eval_erased env rhs with
      | Some rv => eval_erased (env_extend env x rv) body
      | None => None
      end
  | ERange w lo hi =>
      match eval_erased env lo, eval_erased env hi with
      | Some (VInt w1 vlo), Some (VInt w2 vhi) =>
          if width_eqb w w1 && width_eqb w w2 then Some (VRange w vlo vhi) else None
      | _, _ => None
      end
  | ERec fields =>
      match eval_erased_list eval_erased env fields with
      | Some vs => Some (VRec vs)
      | None => None
      end
  | EProj idx rec =>
      match eval_erased env rec with
      | Some (VRec vs) => nth_error vs idx
      | _ => None
      end
  end.

Fixpoint core_proofs_valid_list
  (f : CoreExpr -> bool) (cs : list CoreExpr) : bool :=
  match cs with
  | [] => true
  | c :: rest => f c && core_proofs_valid_list f rest
  end.

Fixpoint core_proofs_valid (c : CoreExpr) : bool :=
  match c with
  | CLit _ _ | CBool _ | CVar _ _ => true
  | CLet _ _ rhs body => core_proofs_valid rhs && core_proofs_valid body
  | CRange _ lo hi => core_proofs_valid lo && core_proofs_valid hi
  | CRec fields => core_proofs_valid_list core_proofs_valid fields
  | CProj _ rec => core_proofs_valid rec
  | CProof ok body => ok && core_proofs_valid body
  end.

Lemma core_expr_ind_mutual :
  forall (P : CoreExpr -> Prop),
    (forall w v, P (CLit w v)) ->
    (forall b, P (CBool b)) ->
    (forall w x, P (CVar w x)) ->
    (forall w x rhs body, P rhs -> P body -> P (CLet w x rhs body)) ->
    (forall w lo hi, P lo -> P hi -> P (CRange w lo hi)) ->
    (forall fields, Forall P fields -> P (CRec fields)) ->
    (forall idx rec, P rec -> P (CProj idx rec)) ->
    (forall ok body, P body -> P (CProof ok body)) ->
    forall c, P c.
Proof.
  intros P Hlit Hbool Hvar Hlet Hrange Hrec Hproj Hproof.
  fix IH 1.
  intro c. destruct c.
  - apply Hlit.
  - apply Hbool.
  - apply Hvar.
  - apply Hlet; apply IH.
  - apply Hrange; apply IH.
  - apply Hrec. induction fields as [| f fs Hfs].
    + constructor.
    + constructor; [apply IH | exact Hfs].
  - apply Hproj. apply IH.
  - apply Hproof. apply IH.
Qed.

Theorem proof_erasure_commutes_with_eval : forall c env,
  core_proofs_valid c = true ->
  eval_erased env (erase c) = eval_core env c.
Proof.
  intro c.
  induction c as
    [w v | b | w x | w x rhs body IHrhs IHbody | w lo hi IHlo IHhi
    | fields Hfields | idx rec IHrec | ok body IHbody]
    using core_expr_ind_mutual;
    intros env Hvalid.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - simpl in *. apply andb_true_iff in Hvalid. destruct Hvalid as [Hrhs Hbody].
    rewrite (IHrhs env Hrhs).
    destruct (eval_core env rhs) as [rv |]; [| reflexivity].
    apply IHbody. exact Hbody.
  - simpl in *. apply andb_true_iff in Hvalid. destruct Hvalid as [Hlo Hhi].
    rewrite (IHlo env Hlo), (IHhi env Hhi). reflexivity.
  - simpl in *.
    assert (Hlist :
      eval_erased_list eval_erased env (map erase fields) =
      eval_core_list eval_core env fields).
    { induction fields as [| f fs Hfs].
      - reflexivity.
      - simpl in *. apply andb_true_iff in Hvalid. destruct Hvalid as [Hf Hfs_v].
        inversion Hfields as [| ? ? IHf IHfs]; subst.
        rewrite (IHf env Hf), (Hfs IHfs Hfs_v). reflexivity. }
    rewrite Hlist. reflexivity.
  - simpl in *. rewrite (IHrec env Hvalid). reflexivity.
  - simpl in *. apply andb_true_iff in Hvalid. destruct Hvalid as [Hok Hbody].
    rewrite Hok. apply IHbody. exact Hbody.
Qed.

Theorem proof_insertion_preserves_erased_projection : forall body env,
  core_proofs_valid body = true ->
  erase (CProof true body) = erase body /\
  eval_erased env (erase (CProof true body)) = eval_core env (CProof true body).
Proof.
  intros body env Hvalid.
  split.
  - reflexivity.
  - apply proof_erasure_commutes_with_eval. simpl. exact Hvalid.
Qed.

(* ================================================================= *)
(* Part 5: Exhausted Analysis Budget Leaves Unresolved Obligation    *)
(* ================================================================= *)

Close Scope Z_scope.

Inductive ObligationReason : Type :=
| BudgetExhausted
| UnknownFact
| UnprovedOverflow.

Inductive AnalysisOutcome : Type :=
| Discharged (steps_used : nat)
| Unresolved (reason : ObligationReason).

Record Goal : Type := mkGoal {
  goal_valid : bool;
  goal_needed_steps : nat;
}.

Fixpoint step_solve (budget remaining : nat) (valid : bool) : AnalysisOutcome :=
  match budget with
  | O => Unresolved BudgetExhausted
  | S b' =>
      match remaining with
      | O => if valid then Discharged O else Unresolved UnknownFact
      | S r' =>
          match step_solve b' r' valid with
          | Discharged k => Discharged (S k)
          | Unresolved reason => Unresolved reason
          end
      end
  end.

Definition solve_with_budget (budget : nat) (g : Goal) : AnalysisOutcome :=
  step_solve budget (goal_needed_steps g) (goal_valid g).

Theorem exhausted_budget_never_discharges : forall budget g,
  (budget <= goal_needed_steps g)%nat ->
  solve_with_budget budget g = Unresolved BudgetExhausted.
Proof.
  intros budget g Hle.
  unfold solve_with_budget.
  revert budget Hle.
  induction (goal_needed_steps g) as [| r IH]; intros budget Hle.
  - assert (budget = O) by lia. subst. reflexivity.
  - destruct budget as [| b']; [reflexivity |].
    simpl. rewrite IH by lia. reflexivity.
Qed.

Theorem discharged_goal_implies_valid : forall budget g k,
  solve_with_budget budget g = Discharged k ->
  goal_valid g = true /\
  k = goal_needed_steps g /\
  (goal_needed_steps g < budget)%nat.
Proof.
  intros budget g k Hdis.
  unfold solve_with_budget in Hdis.
  revert budget k Hdis.
  induction (goal_needed_steps g) as [| r IH]; intros budget k Hdis.
  - destruct budget as [| b']; [discriminate |].
    simpl in Hdis. destruct (goal_valid g) eqn:Hv; [| discriminate].
    inversion Hdis; subst. repeat split; lia.
  - destruct budget as [| b']; [discriminate |].
    simpl in Hdis.
    destruct (step_solve b' r (goal_valid g)) as [k' | reason] eqn:Hsub; [| discriminate].
    inversion Hdis; subst.
    destruct (IH b' k' Hsub) as [Hv [Hk Hlt]].
    repeat split; [exact Hv | lia | lia].
Qed.

End FrontendCorrespondence.
