(* SPDX-License-Identifier: Apache-2.0 *)

From Corelib Require Import Init.Datatypes.
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import graded_pure graded_domains graded_core.
Import ListNotations GradedDomains GradedCore.

Module GradedCoreSource.

Definition source_check_core {D : JoinDomain} (env : cenv D) (subject : cterm D) (expected : cty D)
  : result (list (list (grade D))) (grade_error D) :=
  let* _ := check_cenv env in
  let* j := core_infer env subject in
  let* exp_row := ctype_demand env expected in
  if cty_alpha_eqb (cresult_type j) expected then
    Ok (ccomp_demand j :: ctype_demand_row j :: exp_row :: map ctype_uses env)
  else Err (ErrTypeMismatch (cresult_type j) expected).

Theorem source_check_core_sound : forall (D : JoinDomain) (env : cenv D) subject expected rows,
  source_check_core env subject expected = Ok rows ->
  exists j exp_row,
    CEnvWf env /\
    CoreDerives env subject j /\
    CTypeDemand env expected exp_row /\
    cty_alpha_eq (cresult_type j) expected /\
    rows = ccomp_demand j :: ctype_demand_row j :: exp_row :: map ctype_uses env.
Proof.
  intros D env subject expected rows Hchk. unfold source_check_core in Hchk.
  destruct (check_cenv env) as [[] |] eqn:Hwf; [| discriminate].
  cbn in Hchk. destruct (core_infer env subject) as [j |] eqn:Hj; [| discriminate].
  cbn in Hchk. destruct (ctype_demand env expected) as [exp_row |] eqn:Hexp; [| discriminate].
  cbn in Hchk. destruct (cty_alpha_eqb (cresult_type j) expected) eqn:Heq; inversion Hchk; subst.
  exists j, exp_row. repeat split.
  - apply check_cenv_sound; exact Hwf.
  - apply core_infer_sound; exact Hj.
  - apply ctype_demand_sound; exact Hexp.
  - apply cty_alpha_eqb_sound; exact Heq.
Qed.

Definition source_check_core_sub {D : JoinDomain} (env : cenv D) (subject : cterm D) (expected : cty D)
  : result (list (list (grade D))) (grade_error D) :=
  let* _ := check_cenv env in
  let* j := core_infer env subject in
  let* exp_row := ctype_demand env expected in
  if subtyb env (cresult_type j) expected then
    Ok (ccomp_demand j :: ctype_demand_row j :: exp_row :: map ctype_uses env)
  else Err (ErrSubgradeFailed (cresult_type j) expected).

Theorem source_check_core_sub_sound : forall (D : JoinDomain) (env : cenv D) subject expected rows,
  source_check_core_sub env subject expected = Ok rows ->
  exists j exp_row,
    CEnvWf env /\
    CoreDerives env subject j /\
    CTypeDemand env expected exp_row /\
    Subty env (cresult_type j) expected /\
    rows = ccomp_demand j :: ctype_demand_row j :: exp_row :: map ctype_uses env.
Proof.
  intros D env subject expected rows Hchk. unfold source_check_core_sub in Hchk.
  destruct (check_cenv env) as [[] |] eqn:Hwf; [| discriminate].
  cbn in Hchk. destruct (core_infer env subject) as [j |] eqn:Hj; [| discriminate].
  cbn in Hchk. destruct (ctype_demand env expected) as [exp_row |] eqn:Hexp; [| discriminate].
  cbn in Hchk.
  match type of Hchk with
  | (if ?s then _ else _) = Ok rows => destruct s eqn:Hsub
  end; inversion Hchk; subst.
  fold (subtyb env (cresult_type j) expected) in Hsub.
  exists j, exp_row. repeat split.
  - apply check_cenv_sound; exact Hwf.
  - apply core_infer_sound; exact Hj.
  - apply ctype_demand_sound; exact Hexp.
  - apply subtyb_sound; exact Hsub.
Qed.

Definition source_check_closed {D : JoinDomain} (subject : cterm D) (expected : cty D)
  : result (list (list (grade D))) (grade_error D) :=
  source_check_core [] subject expected.

Theorem source_check_closed_sound : forall (D : JoinDomain) subject expected rows,
  source_check_closed (D := D) subject expected = Ok rows ->
  exists j exp_row,
    CoreDerives [] subject j /\
    CTypeDemand [] expected exp_row /\
    cty_alpha_eq (cresult_type j) expected /\
    rows = [ccomp_demand j; ctype_demand_row j; exp_row].
Proof.
  intros D subject expected rows H.
  apply source_check_core_sound in H as [j [exp_row [_ [Hd [Ht [Heq ->]]]]]].
  exists j, exp_row. repeat split; assumption.
Qed.

Fixpoint source_capture_rows {D : JoinDomain} (env : cenv D) (subject : cterm D)
  {struct subject} : result (list (list (grade D))) (grade_error D) :=
  match subject with
  | CLet x _ _ ann (CLam _ _ _ _ _ as rhs) body =>
      let* j := core_infer env rhs in
      let* a := ctype_demand env ann in
      let* rows := source_capture_rows ({| cbinder := x; cannotation := ann; ctype_uses := a |} :: env) body in
      Ok (ccomp_demand j :: rows)
  | _ =>
      let* j := core_infer env subject in
      Ok [ccomp_demand j]
  end.

(* Final [open telescope checks](../../docs/tooling/elaboration-prototype.md#pure-graded-source-replay).
   Rows run from the newest binder to the oldest. An omitted type allowance
   skips just that comparison, leaving its annotation in all earlier totals. *)
Section Open.
Context {D : JoinDomain}.

Fixpoint add_annotations (xs ys : list (grade D)) : list (grade D) :=
  match xs, ys with
  | [], _ => ys
  | _, [] => xs
  | x :: xs', y :: ys' => add x y :: add_annotations xs' ys'
  end.

Fixpoint type_totals (env : cenv D) (acts acc : list (grade D)) :=
  match env, acts with
  | b :: rest, a :: more =>
      add a (hd zero acc) :: type_totals rest more (add_annotations (tl acc) (ctype_uses b))
  | _, _ => []
  end.

Fixpoint check_top_comp (env : cenv D) (acts exps : list (grade D)) :
  result unit (grade_error D) :=
  match env, acts, exps with
  | [], [], [] => Ok tt
  | b :: rest, a :: more, e :: tail =>
      if allowsb a e then check_top_comp rest more tail
      else Err (ErrBinderCompMismatch (cbinder b) a e)
  | _, _, _ => Err (ErrBranchMismatch 7)
  end.

Fixpoint check_top_type (env : cenv D) (acts acc : list (grade D))
    (exps : list (option (grade D))) : result unit (grade_error D) :=
  match env, acts, exps with
  | [], [], [] => Ok tt
  | b :: rest, a :: more, e :: tail =>
      let next := add_annotations (tl acc) (ctype_uses b) in
      match e with
      | Some expected =>
          let total := add a (hd zero acc) in
          if allowsb total expected then check_top_type rest more next tail
          else Err (ErrBinderTypeMismatch (cbinder b) total expected)
      | None => check_top_type rest more next tail
      end
  | _, _, _ => Err (ErrBranchMismatch 7)
  end.

Definition check_open_with_top (env : cenv D) (comp : list (grade D))
    (typ : list (option (grade D)))
    (report : result (list (list (grade D))) (grade_error D)) :=
  let* rows := report in
  match rows with
  | u :: v :: _ :: _ =>
      let* _ := check_top_comp env u comp in
      let* _ := check_top_type env v [] typ in
      Ok ([[]; []; []] : list (list (grade D)))
  | _ => Err (ErrBranchMismatch 7)
  end.

Fixpoint apply_top_checks
    (specs : list (cenv D * list (grade D) * list (option (grade D))))
    (reports : list (result (list (list (grade D))) (grade_error D))) :=
  match specs, reports with
  | [], [] => []
  | (env, comp, typ) :: rest, report :: more =>
      check_open_with_top env comp typ report :: apply_top_checks rest more
  | _, _ => [Err (ErrBranchMismatch 7)]
  end.

End Open.
End GradedCoreSource.
