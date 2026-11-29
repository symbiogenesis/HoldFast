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

Definition obj_expr_stage_free (e : ObjExpr) : Prop :=
  match e with
  | OEUnit => True
  | OEWord _ => True
  | OERead _ => True
  | OEMutWrite _ => True
  | OEPureOp _ _ => True
  | OEEffOp _ _ => True
  end.

(* ================================================================= *)
(* Part 3: Symbolic Template Typing & Object Typing                  *)
(* ================================================================= *)

Inductive TemplateTyped (allowed : nat -> list ObjMode) (max_eff : EffSet) :
    StageExpr -> EffSet -> Prop :=
| TT_Unit : TemplateTyped allowed max_eff SEUnit []
| TT_Word : forall n, TemplateTyped allowed max_eff (SEWord n) []
| TT_Read : forall sm,
    eff_mem EffRead max_eff = true ->
    TemplateTyped allowed max_eff (SERead sm) [EffRead]
| TT_MutWrite : forall sm,
    stage_mode_allows_mut allowed sm ->
    eff_mem EffWrite max_eff = true ->
    TemplateTyped allowed max_eff (SEMutWrite sm) [EffWrite]
| TT_PureOp : forall a b ea eb,
    TemplateTyped allowed max_eff a ea ->
    TemplateTyped allowed max_eff b eb ->
    TemplateTyped allowed max_eff (SEPureOp a b) (ea ++ eb)
| TT_EffOp : forall eff body eb,
    eff_mem eff max_eff = true ->
    TemplateTyped allowed max_eff body eb ->
    TemplateTyped allowed max_eff (SEEffOp eff body) (eff :: eb).

Inductive ObjectTyped (eff_bound : EffSet) : ObjExpr -> EffSet -> Prop :=
| OT_Unit : ObjectTyped eff_bound OEUnit []
| OT_Word : forall n, ObjectTyped eff_bound (OEWord n) []
| OT_Read : forall m,
    eff_mem EffRead eff_bound = true ->
    ObjectTyped eff_bound (OERead m) [EffRead]
| OT_MutWrite : forall m,
    obj_mode_allows_mut m = true ->
    eff_mem EffWrite eff_bound = true ->
    ObjectTyped eff_bound (OEMutWrite m) [EffWrite]
| OT_PureOp : forall a b ea eb,
    ObjectTyped eff_bound a ea ->
    ObjectTyped eff_bound b eb ->
    ObjectTyped eff_bound (OEPureOp a b) (ea ++ eb)
| OT_EffOp : forall eff body eb,
    eff_mem eff eff_bound = true ->
    ObjectTyped eff_bound body eb ->
    ObjectTyped eff_bound (OEEffOp eff body) (eff :: eb).

Definition EnvRespects (allowed : nat -> list ObjMode) (env : StageEnv) : Prop :=
  forall v, In (se_modes env v) (allowed v).

(* ================================================================= *)
(* Part 4: Stage Specialization & Erasure Safety Theorems            *)
(* ================================================================= *)

Theorem specialize_mode_closed : forall env sm,
  exists m : ObjMode, subst_mode env sm = m.
Proof.
  intros env sm. exists (subst_mode env sm). reflexivity.
Qed.

Theorem specialize_eff_closed : forall env se,
  exists es : EffSet, subst_eff env se = es.
Proof.
  intros env se. exists (subst_eff env se). reflexivity.
Qed.

Theorem erased_object_stage_free : forall env e,
  obj_expr_stage_free (specialize_expr env e).
Proof.
  intros env e. destruct (specialize_expr env e); exact I.
Qed.

Theorem instantiate_preserves_typing :
  forall allowed max_eff env e used_eff,
    EnvRespects allowed env ->
    TemplateTyped allowed max_eff e used_eff ->
    ObjectTyped max_eff (specialize_expr env e) used_eff.
Proof.
  intros allowed max_eff env e used_eff Henv HT.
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

Theorem effect_row_sub_monotonic : forall a b e used,
  eff_sub a b ->
  ObjectTyped a e used ->
  ObjectTyped b e used.
Proof.
  intros a b e used Hsub HT.
  induction HT; constructor; try assumption.
  - apply Hsub. exact H.
  - apply Hsub. exact H0.
  - apply Hsub. exact H.
Qed.

Theorem unconstrained_mode_cannot_mutate : forall allowed max_eff v,
  In ObjIn (allowed v) ->
  ~ TemplateTyped allowed max_eff (SEMutWrite (SMVar v)) [EffWrite].
Proof.
  intros allowed max_eff v HIn HT.
  inversion HT as [| | | sm Hallow Heff | |]; subst.
  cbn in Hallow.
  pose proof (Hallow ObjIn HIn) as Hmut.
  discriminate.
Qed.

Theorem pure_instantiation_has_no_effects : forall e used,
  ObjectTyped [] e used ->
  used = [].
Proof.
  intros e used HT.
  induction HT; cbn in *.
  - reflexivity.
  - reflexivity.
  - discriminate.
  - discriminate.
  - subst. reflexivity.
  - destruct eff; discriminate.
Qed.

End StagedPolymorphism.
