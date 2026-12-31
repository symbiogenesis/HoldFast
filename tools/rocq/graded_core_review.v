(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat.
Require Import graded_pure graded_domains graded_core graded_core_source graded_core_reconstruction.
Import ListNotations GradedDomains GradedCore GradedCoreSource CoreReconstruction.

(* [Graded source replay](../../docs/tooling/elaboration-prototype.md#pure-graded-source-replay).
   The left sides use the entry points emitted by the certificate producer. *)
Module GradedReplayAudit.

Theorem exact : forall (D : JoinDomain) (env : cenv D) term expected rows,
  source_check_core env term expected = Ok rows <->
  exists j v, CEnvWf env /\ CoreDerives env term j /\ CTypeDemand env expected v /\
    cty_alpha_eq (cresult_type j) expected /\
    rows = ccomp_demand j :: ctype_demand_row j :: v :: map ctype_uses env.
Proof. intros. apply (reconstruction false). Qed.

Theorem subgraded : forall (D : JoinDomain) (env : cenv D) term expected rows,
  source_check_core_sub env term expected = Ok rows <->
  exists j v, CEnvWf env /\ CoreDerives env term j /\ CTypeDemand env expected v /\
    Subty env (cresult_type j) expected /\
    rows = ccomp_demand j :: ctype_demand_row j :: v :: map ctype_uses env.
Proof. intros. apply (reconstruction true). Qed.

Theorem open_binders : forall (D : JoinDomain) (env : cenv D) term expected comp typ (sub : bool),
  check_open_with_top env comp typ
    (if sub then source_check_core_sub env term expected else source_check_core env term expected)
    = Ok [[]; []; []] <->
  exists j v, CEnvWf env /\ CoreDerives env term j /\ CTypeDemand env expected v /\
    (if sub then Subty env (cresult_type j) expected
     else cty_alpha_eq (cresult_type j) expected) /\
    length env = length (ccomp_demand j) /\ Forall2 (@allows D) (ccomp_demand j) comp /\
    length env = length (ctype_demand_row j) /\
    Forall2 (fun a e => match e with Some bound => allows a bound | None => True end)
            (type_totals env (ctype_demand_row j) []) typ.
Proof. intros. apply (open_reconstruction sub). Qed.

Theorem telescope_columns : forall (D : JoinDomain) (env : cenv D) body i,
  i < length env -> i < length body ->
  nth i (type_totals env body []) zero = add (nth i body zero) (later env i).
Proof. intros. now apply total. Qed.

Definition extent {D : JoinDomain} n : cty D :=
  CVec CNat (CIdxAdd (CIdxVar n) (CIdxVar n)).
Definition bindings (D : JoinDomain) (uses : grade D) : cenv D :=
  [{| cbinder := 1; cannotation := extent 0; ctype_uses := [uses] |};
   {| cbinder := 0; cannotation := CNat; ctype_uses := [] |}].
Definition telescope := bindings NatExactJoin 2.
Definition report := source_check_core telescope (CVar 0) (extent 1).

Example later_type_only :
  report = Ok [[1;0]; [0;2]; [0;2]; [2]; []] /\
  check_open_with_top telescope [1;0] [None; Some 4] report = Ok [[]; []; []] /\
  check_open_with_top telescope [1;0] [None; Some 2] report = Err (ErrBinderTypeMismatch (D:=NatExactJoin) 0 4 2) /\
  check_open_with_top telescope [1;0] [None; Some 6] report = Err (ErrBinderTypeMismatch (D:=NatExactJoin) 0 4 6) /\
  check_open_with_top telescope [1;1] [None; Some 4] report = Err (ErrBinderCompMismatch (D:=NatExactJoin) 0 0 1).
Proof. vm_compute. repeat split. Qed.

Example controls :
  check_open_with_top telescope [1] [None; Some 4] report = Err (ErrBranchMismatch 7) /\
  check_open_with_top telescope [1;0] [None] report = Err (ErrBranchMismatch 7) /\
  apply_top_checks (D:=NatExactJoin) [] [report] = [Err (ErrBranchMismatch 7)] /\
  apply_top_checks [(telescope, [1;0], [None; Some 4])] [] = [Err (ErrBranchMismatch 7)] /\
  source_check_core_sub (bindings NatBoundJoin 3) (CVar 0) (extent 1) =
    Err (ErrTypeMismatch (extent 0) (extent 0)) /\
  source_check_core (D:=NatExactJoin) [] (CLam (D:=NatExactJoin) 3 2 0 CNat (CVar 0)) (CPi (D:=NatExactJoin) 5 2 0 CNat CNat) =
    Err (ErrBinderCompMismatch (D:=NatExactJoin) 3 1 2) /\
  source_check_core_sub (D:=NatBoundJoin) [] (CLam (D:=NatBoundJoin) 3 2 0 CNat (CVar 0)) (CPi (D:=NatBoundJoin) 5 2 0 CNat CNat) =
    Ok [[]; []; []] /\
  source_check_core_sub (D:=NatBoundJoin) [] (CLam (D:=NatBoundJoin) 3 0 0 CNat (CVar 0)) (CPi (D:=NatBoundJoin) 5 0 0 CNat CNat) =
    Err (ErrBinderCompMismatch (D:=NatBoundJoin) 3 1 0).
Proof. vm_compute. repeat split. Qed.

End GradedReplayAudit.
