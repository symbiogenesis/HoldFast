(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.

(* Two-level staged polymorphism for [modal-staged-polymorphism](../../docs/extensions/modal-staged-polymorphism.md#two-level-staged-polymorphism). *)
Module StagedPolymorphism.

(* ================================================================= *)
(* Part 1: Stage-Level Modes, Effect Rows, and Object-Level Targets  *)
(* ================================================================= *)

Inductive ObjMode : Type :=
| ObjIn
| ObjRef
| ObjOwned.

Inductive StageMode : Type :=
| SMConst (m : ObjMode)
| SMVar (v : nat).

Inductive EffLabel : Type :=
| EffRead
| EffWrite
| EffCall.

Definition eff_eqb (a b : EffLabel) : bool :=
  match a, b with
  | EffRead, EffRead => true
  | EffWrite, EffWrite => true
  | EffCall, EffCall => true
  | _, _ => false
  end.

Definition EffSet := list EffLabel.

Definition eff_mem (e : EffLabel) (s : EffSet) : bool :=
  existsb (eff_eqb e) s.

Definition eff_sub (a b : EffSet) : Prop :=
  forall e, eff_mem e a = true -> eff_mem e b = true.

Inductive StageEff : Type :=
| SEConst (es : EffSet)
| SEVar (v : nat)
| SEUnion (a b : StageEff).

Record StageEnv : Type := mkStageEnv {
  se_modes : nat -> ObjMode;
  se_effs : nat -> EffSet;
}.

Definition subst_mode (env : StageEnv) (sm : StageMode) : ObjMode :=
  match sm with
  | SMConst m => m
  | SMVar v => se_modes env v
  end.

Fixpoint subst_eff (env : StageEnv) (se : StageEff) : EffSet :=
  match se with
  | SEConst es => es
  | SEVar v => se_effs env v
  | SEUnion a b => subst_eff env a ++ subst_eff env b
  end.

(* ================================================================= *)
(* Part 2: 2LTT Template vs Monomorphic Object ASTs                  *)
(* ================================================================= *)

Inductive BaseTy : Type :=
| TyUnit
| TyWord
| TyBuf.

Inductive StageTy : Type :=
| STBase (b : BaseTy)
| STRef (m : StageMode) (b : BaseTy)
| STArrow (arg : StageTy) (eff : StageEff) (ret : StageTy).

Inductive ObjTy : Type :=
| OTBase (b : BaseTy)
| OTRef (m : ObjMode) (b : BaseTy)
| OTArrow (arg : ObjTy) (eff : EffSet) (ret : ObjTy).

Fixpoint specialize_ty (env : StageEnv) (ty : StageTy) : ObjTy :=
  match ty with
  | STBase b => OTBase b
  | STRef sm b => OTRef (subst_mode env sm) b
  | STArrow a se r => OTArrow (specialize_ty env a) (subst_eff env se) (specialize_ty env r)
  end.

Inductive StageExpr : Type :=
| SEUnit
| SEWord (n : nat)
| SERead (sm : StageMode)
| SEMutWrite (sm : StageMode)
| SEPureOp (e1 e2 : StageExpr)
| SEEffOp (eff : EffLabel) (body : StageExpr).

Inductive ObjExpr : Type :=
| OEUnit
| OEWord (n : nat)
| OERead (m : ObjMode)
| OEMutWrite (m : ObjMode)
| OEPureOp (e1 e2 : ObjExpr)
| OEEffOp (eff : EffLabel) (body : ObjExpr).

Fixpoint specialize_expr (env : StageEnv) (e : StageExpr) : ObjExpr :=
  match e with
  | SEUnit => OEUnit
  | SEWord n => OEWord n
  | SERead sm => OERead (subst_mode env sm)
  | SEMutWrite sm => OEMutWrite (subst_mode env sm)
  | SEPureOp a b => OEPureOp (specialize_expr env a) (specialize_expr env b)
  | SEEffOp eff body => OEEffOp eff (specialize_expr env body)
  end.

Definition obj_mode_allows_mut (m : ObjMode) : bool :=
  match m with
  | ObjRef => true
  | ObjOwned => true
  | ObjIn => false
  end.

Definition stage_mode_allows_mut (allowed : nat -> list ObjMode) (sm : StageMode) : Prop :=
  match sm with
  | SMConst m => obj_mode_allows_mut m = true
  | SMVar v => forall m, In m (allowed v) -> obj_mode_allows_mut m = true
  end.

Definition stage_mode_is_const (sm : StageMode) : bool :=
  match sm with
  | SMConst _ => true
  | SMVar _ => false
  end.

Fixpoint stage_eff_is_const (se : StageEff) : bool :=
  match se with
  | SEConst _ => true
  | SEVar _ => false
  | SEUnion a b => stage_eff_is_const a && stage_eff_is_const b
  end.

Fixpoint stage_ty_stage_free (ty : StageTy) : bool :=
  match ty with
  | STBase _ => true
  | STRef sm _ => stage_mode_is_const sm
  | STArrow a se r => stage_ty_stage_free a && stage_eff_is_const se && stage_ty_stage_free r
  end.

Fixpoint stage_expr_stage_free (e : StageExpr) : bool :=
  match e with
  | SEUnit => true
  | SEWord _ => true
  | SERead sm => stage_mode_is_const sm
  | SEMutWrite sm => stage_mode_is_const sm
  | SEPureOp a b => stage_expr_stage_free a && stage_expr_stage_free b
  | SEEffOp _ body => stage_expr_stage_free body
  end.

Fixpoint embed_obj_ty (ty : ObjTy) : StageTy :=
  match ty with
  | OTBase b => STBase b
  | OTRef m b => STRef (SMConst m) b
  | OTArrow a es r => STArrow (embed_obj_ty a) (SEConst es) (embed_obj_ty r)
  end.

Fixpoint embed_obj_expr (e : ObjExpr) : StageExpr :=
  match e with
  | OEUnit => SEUnit
  | OEWord n => SEWord n
  | OERead m => SERead (SMConst m)
  | OEMutWrite m => SEMutWrite (SMConst m)
  | OEPureOp a b => SEPureOp (embed_obj_expr a) (embed_obj_expr b)
  | OEEffOp eff body => SEEffOp eff (embed_obj_expr body)
  end.

(* ================================================================= *)
(* Part 3: Symbolic Template Typing & Object Typing (with Types!)    *)
(* ================================================================= *)

Inductive TemplateTyped (allowed : nat -> list ObjMode) (max_eff : EffSet) :
    StageExpr -> StageTy -> EffSet -> Prop :=
| TT_Unit : TemplateTyped allowed max_eff SEUnit (STBase TyUnit) []
| TT_Word : forall n, TemplateTyped allowed max_eff (SEWord n) (STBase TyWord) []
| TT_Read : forall sm,
    eff_mem EffRead max_eff = true ->
    TemplateTyped allowed max_eff (SERead sm) (STRef sm TyBuf) [EffRead]
| TT_MutWrite : forall sm,
    stage_mode_allows_mut allowed sm ->
    eff_mem EffWrite max_eff = true ->
    TemplateTyped allowed max_eff (SEMutWrite sm) (STBase TyUnit) [EffWrite]
| TT_PureOp : forall a b ea eb,
    TemplateTyped allowed max_eff a (STBase TyWord) ea ->
    TemplateTyped allowed max_eff b (STBase TyWord) eb ->
    TemplateTyped allowed max_eff (SEPureOp a b) (STBase TyWord) (ea ++ eb)
| TT_EffOp : forall eff body ty eb,
    eff_mem eff max_eff = true ->
    TemplateTyped allowed max_eff body ty eb ->
    TemplateTyped allowed max_eff (SEEffOp eff body) ty (eff :: eb).

Inductive ObjectTyped (eff_bound : EffSet) : ObjExpr -> ObjTy -> EffSet -> Prop :=
| OT_Unit : ObjectTyped eff_bound OEUnit (OTBase TyUnit) []
| OT_Word : forall n, ObjectTyped eff_bound (OEWord n) (OTBase TyWord) []
| OT_Read : forall m,
    eff_mem EffRead eff_bound = true ->
    ObjectTyped eff_bound (OERead m) (OTRef m TyBuf) [EffRead]
| OT_MutWrite : forall m,
    obj_mode_allows_mut m = true ->
    eff_mem EffWrite eff_bound = true ->
    ObjectTyped eff_bound (OEMutWrite m) (OTBase TyUnit) [EffWrite]
| OT_PureOp : forall a b ea eb,
    ObjectTyped eff_bound a (OTBase TyWord) ea ->
    ObjectTyped eff_bound b (OTBase TyWord) eb ->
    ObjectTyped eff_bound (OEPureOp a b) (OTBase TyWord) (ea ++ eb)
| OT_EffOp : forall eff body ty eb,
    eff_mem eff eff_bound = true ->
    ObjectTyped eff_bound body ty eb ->
    ObjectTyped eff_bound (OEEffOp eff body) ty (eff :: eb).

Definition EnvRespects (allowed : nat -> list ObjMode) (env : StageEnv) : Prop :=
  forall v, In (se_modes env v) (allowed v).

(* ================================================================= *)
(* Part 4: Stage Specialization & Erasure Safety Theorems            *)
(* ================================================================= *)

Theorem stage_var_not_stage_free : forall v,
  stage_expr_stage_free (SERead (SMVar v)) = false /\
  stage_eff_is_const (SEVar v) = false.
Proof.
  intro v. split; reflexivity.
Qed.

Theorem specialize_ty_stage_free : forall env ty,
  stage_ty_stage_free (embed_obj_ty (specialize_ty env ty)) = true.
Proof.
  intros env ty.
  induction ty as [b | sm b | a IHa se r IHr]; cbn.
  - reflexivity.
  - reflexivity.
  - rewrite IHa, IHr. reflexivity.
Qed.

Theorem erased_object_stage_free : forall env e,
  stage_expr_stage_free (embed_obj_expr (specialize_expr env e)) = true.
Proof.
  intros env e.
  induction e as [| n | sm | sm | a IHa b IHb | eff body IHb]; cbn.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - exact IHb.
Qed.

Theorem instantiate_preserves_typing :
  forall allowed max_eff env e ty used_eff,
    EnvRespects allowed env ->
    TemplateTyped allowed max_eff e ty used_eff ->
    ObjectTyped max_eff (specialize_expr env e) (specialize_ty env ty) used_eff.
Proof.
  intros allowed max_eff env e ty used_eff Henv HT.
  induction HT; cbn.
  - constructor.
  - constructor.
  - constructor. exact H.
  - constructor.
    + destruct sm as [m | v]; cbn in *.
      * exact H.
      * apply H. apply Henv.
    + exact H0.
  - constructor; assumption.
  - constructor; assumption.
Qed.

Theorem effect_row_sub_monotonic : forall a b e ty used,
  eff_sub a b ->
  ObjectTyped a e ty used ->
  ObjectTyped b e ty used.
Proof.
  intros a b e ty used Hsub HT.
  induction HT; constructor; try assumption.
  - apply Hsub. exact H.
  - apply Hsub. exact H0.
  - apply Hsub. exact H.
Qed.

Lemma retype_at_used_effects : forall bound e ty used,
  ObjectTyped bound e ty used ->
  forall selected, eff_sub used selected -> ObjectTyped selected e ty used.
Proof.
  intros bound e ty used HT.
  induction HT; intros selected Hrow; constructor.
  - apply Hrow. reflexivity.
  - exact H.
  - apply Hrow. reflexivity.
  - apply IHHT1. intros effect Hused. apply Hrow.
    unfold eff_mem in *. rewrite existsb_app, Hused. reflexivity.
  - apply IHHT2. intros effect Hused. apply Hrow.
    unfold eff_mem in *. rewrite existsb_app, Hused, Bool.orb_true_r. reflexivity.
  - apply Hrow. destruct eff; reflexivity.
  - apply IHHT. intros effect Hused. apply Hrow.
    unfold eff_mem in *. cbn. rewrite Hused, Bool.orb_true_r. reflexivity.
Qed.

Lemma typed_effects_bounded : forall bound e ty used,
  ObjectTyped bound e ty used -> eff_sub used bound.
Proof.
  intros bound e ty used HT.
  induction HT; intros effect Hused; try discriminate.
  - destruct effect; cbn in Hused; try discriminate; assumption.
  - destruct effect; cbn in Hused; try discriminate; assumption.
  - unfold eff_mem in Hused. rewrite existsb_app, Bool.orb_true_iff in Hused.
    destruct Hused as [Hleft | Hright]; [apply IHHT1 | apply IHHT2]; assumption.
  - unfold eff_mem in Hused. cbn in Hused. apply Bool.orb_true_iff in Hused.
    destruct Hused as [Hhead | Htail].
    + destruct effect, eff; cbn in Hhead; try discriminate; assumption.
    + apply IHHT. exact Htail.
Qed.

Theorem instantiated_effect_row_accounts_for_body : forall allowed bound env e ty used row,
  EnvRespects allowed env ->
  TemplateTyped allowed bound e ty used ->
  ObjectTyped (subst_eff env row) (specialize_expr env e) (specialize_ty env ty) used <->
  eff_sub used (subst_eff env row).
Proof.
  intros allowed bound env e ty used row Henv Htemplate.
  split.
  - apply typed_effects_bounded.
  - apply retype_at_used_effects with (bound := bound).
    eapply instantiate_preserves_typing; eassumption.
Qed.

Theorem unconstrained_mode_cannot_mutate : forall allowed max_eff v,
  In ObjIn (allowed v) ->
  ~ TemplateTyped allowed max_eff (SEMutWrite (SMVar v)) (STBase TyUnit) [EffWrite].
Proof.
  intros allowed max_eff v HIn HT.
  inversion HT as [| | | sm Hallow Heff | |]; subst.
  cbn in Hallow.
  pose proof (Hallow ObjIn HIn) as Hmut.
  discriminate.
Qed.

Theorem pure_instantiation_has_no_effects : forall e ty used,
  ObjectTyped [] e ty used ->
  used = [].
Proof.
  intros e ty used HT.
  induction HT; cbn in *.
  - reflexivity.
  - reflexivity.
  - discriminate.
  - discriminate.
  - subst. reflexivity.
  - destruct eff; discriminate.
Qed.

End StagedPolymorphism.
