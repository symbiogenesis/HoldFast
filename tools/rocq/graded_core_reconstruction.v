(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import graded_pure graded_domains graded_core graded_core_meta_base graded_core_source.
Import ListNotations GradedDomains GradedCore GradedCoreMetaBase GradedCoreSource.

(* Reconstruction for the [unified graded core](../../docs/extensions/graded-foundation.md#mechanized-core-review).
   Every type-use row in the input telescope is checked for equality,
   even in a domain which permits unused computation allowance. *)
Module CoreReconstruction.
Section Domain.
Context {D : JoinDomain}.

Lemma allows_true (x y : grade D) : allows x y -> allowsb x y = true.
Proof. destruct (allows_reflect D x y); tauto. Qed.

Lemma nonzero (s : grade D) : s <> zero -> grade_eqb (D:=D) s zero = false.
Proof. destruct (grade_eqb_spec D s zero); intuition. Qed.

Lemma branch tag (a b c : list (grade D)) :
  BranchVec (D:=D) a b c -> branch_vec (D:=D) tag a b = Ok c.
Proof.
  unfold BranchVec, branch_vec. destruct (grade_join D).
  - now intros ->.
  - intros [eq ->]. subst. now rewrite vec_eqb_refl.
Qed.

Lemma erased (a b : cty D) :
  cty_alpha_eqb (erase_hints a) (erase_hints b) = cty_alpha_eqb a b.
Proof.
  revert b. induction a using cty_ind_nested; intros other; destruct other;
    cbn [erase_hints cty_alpha_eqb]; try reflexivity; try now rewrite ?IHa, ?IHa1, ?IHa2.
  f_equal. revert fields0.
  induction fields as [|[[n q] t] fields ih]; intros [|[[m p] u] rest]; cbn; try reflexivity.
  inversion H; subst. cbn [snd] in H2. now rewrite H2, (ih H3).
Qed.

Lemma alpha (a b : cty D) : cty_alpha_eq a b -> cty_alpha_eqb a b = true.
Proof. unfold cty_alpha_eq. intros same. now rewrite <- erased, same, cty_alpha_eqb_refl. Qed.

Lemma indices (i : cidx D) env d : CIdxDemand env i d -> cidx_demand env i = Ok d.
Proof.
  revert env d. induction i; intros env d deriv; inversion deriv; subst; cbn [cidx_demand].
  all: try match goal with H : clookup _ _ = _ |- _ => rewrite H end.
  all: try match goal with H : cty_alpha_eq _ CNat |- _ => now rewrite (alpha _ _ H) end.
  all: try reflexivity.
  all: try match goal with
    | H : CIdxDemand _ ?i _, K : CIdxDemand _ ?j _,
      I : forall _ _, CIdxDemand _ ?i _ -> _, J : forall _ _, CIdxDemand _ ?j _ -> _ |- _ =>
      now rewrite (I _ _ H), (J _ _ K)
    | H : CIdxDemand _ ?i _, I : forall _ _, CIdxDemand _ ?i _ -> _ |- _ =>
      now rewrite (I _ _ H)
    end.
  all: unfold cty_alpha_eq in *.
  - destruct (cannotation e) as [| | | | | | | | |q' t| | |]; try discriminate.
    destruct t; try discriminate; reflexivity.
  - destruct (cannotation e) as [| | | | | | | |z' r' u v| | | |]; try discriminate.
    destruct u; try discriminate; reflexivity.
  - destruct (cannotation e) as [| | | | | | | |z' r' u v| | | |]; try discriminate.
    destruct v; try discriminate; reflexivity.
  - destruct (ren_cty (plus (S s)) (cannotation e)) as [| | | | | | | | | |u v| |]; try discriminate.
    cbn [erase_hints] in H3. injection H3 as left right.
    assert (dl_ok : CIdxDemand
      ({| cbinder := 0; cannotation := u; ctype_uses := vec_zero (length env) |} :: env) i1 dl).
    { eapply CIdxDemand_alpha_env; [|exact H4]. constructor; [apply cty_alpha_eq_sym; exact left|apply cenv_alpha_eq_refl]. }
    assert (dr_ok : CIdxDemand
      ({| cbinder := 0; cannotation := v; ctype_uses := vec_zero (length env) |} :: env) i2 dr).
    { eapply CIdxDemand_alpha_env; [|exact H6]. constructor; [apply cty_alpha_eq_sym; exact right|apply cenv_alpha_eq_refl]. }
    rewrite (IHi1 _ _ dl_ok), (IHi2 _ _ dr_ok). cbn [bind_res]. now rewrite (branch 3 _ _ _ H7).
Qed.

Lemma vector (env : cenv D) items d :
  CIdxListDemand env items d -> cidx_list_demand env items = Ok d.
Proof.
  induction 1; [reflexivity|]. cbn [cidx_list_demand]. now rewrite (indices _ _ _ H), IHCIdxListDemand.
Qed.

Lemma universe (T : cty D) n :
  cty_alpha_eq T (CUniv n) -> T = CUniv n.
Proof. unfold cty_alpha_eq. destruct T; try discriminate. now injection 1 as ->. Qed.

Lemma unbox (T : cty D) q n :
  cty_alpha_eq T (CBox q (CUniv n)) -> T = CBox q (CUniv n).
Proof.
  unfold cty_alpha_eq. destruct T; try discriminate. destruct T; try discriminate.
  now injection 1 as -> ->.
Qed.

Ltac resolve_lookup :=
  match goal with
  | H : clookup _ _ = _, E : cty_alpha_eq _ (CUniv _) |- _ =>
      now rewrite H, (universe _ _ E)
  | H : clookup _ _ = _, E : cty_alpha_eq _ (CBox _ (CUniv _)) |- _ =>
      now rewrite H, (unbox _ _ _ E)
  end.

Lemma types (env : cenv D) T d : CTypeDemand env T d -> ctype_demand env T = Ok d.
Proof.
  intro deriv.
  induction deriv using CTypeDemand_ind_mut with
    (P := fun env T d _ => ctype_demand env T = Ok d)
    (P0 := fun env fields d _ => ctype_demand env (CRecord 0 fields) = Ok d)
    (P1 := fun env items d _ => cidx_list_demand env items = Ok d);
    cbn [ctype_demand cidx_list_demand] in *; try reflexivity; try assumption; try resolve_lookup.
  all: try match goal with H : CIdxDemand _ _ _ |- _ => rewrite (indices _ _ _ H) end.
  all: repeat match goal with
    | H : _ = Ok _ |- _ => progress rewrite H; cbn [bind_res]
    | H : allows _ _ |- _ => progress rewrite (allows_true _ _ H)
    end; try reflexivity.
Qed.

Lemma levels (env : cenv D) T n : CUniverseLevel env T n -> cuniverse_level env T = Ok n.
Proof.
  intro deriv.
  induction deriv using CUniverseLevel_ind_mut with
    (P := fun env T n _ => cuniverse_level env T = Ok n)
    (P0 := fun env fields n _ => cuniverse_level env (CRecord 0 fields) = Ok n);
    cbn [cuniverse_level] in *; try reflexivity; try assumption; try resolve_lookup.
  all: repeat match goal with H : _ = Ok _ |- _ => progress rewrite H; cbn [bind_res] end; try reflexivity.
Qed.

Lemma telescope (env : cenv D) : CEnvWf env -> check_cenv env = Ok tt.
Proof.
  induction 1; [reflexivity|].
  cbn [check_cenv cannotation ctype_uses].
  rewrite IHCEnvWf, (types _ _ _ H0). cbn [bind_res]. now rewrite vec_eqb_refl.
Qed.

Lemma binding (env : cenv D) x e : CEnvWf env -> clookup env x = Some e ->
  CTypeDemand (skipn (S x) env) (cannotation e) (ctype_uses e).
Proof.
  intros wf. revert x. induction wf; intros [|i] hit; try discriminate.
  - inversion hit; subst. assumption.
  - apply IHwf. exact hit.
Qed.

Lemma subtyping (env : cenv D) A B :
  Subty env A B -> forall n, cty_size A + cty_size B <= n ->
  subtyb_fuel n env A B = true.
Proof.
  induction 1; intros [|n] enough; cbn [cty_size] in enough; try lia.
  1,2: cbn [subtyb_fuel]; now rewrite (alpha _ _ H).
  all: cbn [subtyb_fuel]; match goal with |- context[if ?b then _ else _] => destruct b; [reflexivity|] end.
  all: rewrite !andb_true_iff; repeat split; try assumption; try (apply allows_true; assumption).
  all: match goal with I : forall n, _ <= n -> subtyb_fuel _ _ _ _ = true |- _ => apply I; lia end.
Qed.

Lemma subtype (env : cenv D) A B : Subty env A B -> subtyb env A B = true.
Proof. intro H. apply subtyping; [assumption|lia]. Qed.

Lemma extend (env : cenv D) bs fields out :
  CRecordExtendEnv env bs fields out ->
  extend_record_env env bs fields = Ok out /\ (CEnvWf env -> CEnvWf out).
Proof.
  induction 1 as [|env b bs fn fg ft rest row ext typed grow [eq wf]]; [auto|].
  split.
  - cbn [extend_record_env]. now rewrite (types _ _ _ typed).
  - intros valid. apply wf. now constructor.
Qed.

Lemma fields_fit (q : grade D) fields u :
  CRecordFieldAllows (D:=D) q fields u -> check_record_allows (D:=D) q fields u = Ok tt.
Proof.
  induction 1; [reflexivity|]. cbn [check_record_allows]. now rewrite (allows_true _ _ H).
Qed.

Lemma recurrence (s : grade D) u :
  fix_recurrence_ok (D:=D) s u -> fix_recurrence_okb (D:=D) s u = true.
Proof.
  unfold fix_recurrence_ok, fix_recurrence_okb. destruct (vec_is_zero u); [reflexivity|].
  intros [one [sum product]]. now rewrite (allows_true _ _ one),(allows_true _ _ sum),(allows_true _ _ product).
Qed.

Definition field_rows (env : cenv D) :=
  fix go (fs : list (nat * grade D * cty D * cterm D))
    : result (list (grade D) * list (grade D)) (grade_error D) :=
  match fs with
  | [] => Ok (vec_zero (length env), vec_zero (length env))
  | (_, fg, ft, fv) :: rest =>
      let* jv := core_infer env fv in
      if cty_alpha_eqb (cresult_type jv) ft then
        let* dt := ctype_demand env ft in
        let* uv_r := go rest in
        let '(ur, vr) := uv_r in
        Ok (vec_add (vec_scale fg (ccomp_demand jv)) ur, vec_add dt vr)
      else Err (ErrTypeMismatch (cresult_type jv) ft)
  end.

Ltac simplify := cbn [bind_res cresult_type ccomp_demand ctype_demand_row].
Ltac environment :=
  first [assumption | apply CEnvCons; [environment|first [assumption|apply CTypeNat]]
        | match goal with
          H : CRecordExtendEnv _ _ _ _ |- _ => apply (proj2 (extend _ _ _ _ H)); assumption
          end].
Ltac derive :=
  repeat (simplify; match goal with
  | H : CEnvWf _ -> _ = Ok _ |- _ => progress rewrite H by environment
  | H : CTypeDemand _ _ _ |- _ => progress rewrite (types _ _ _ H)
  | H : CIdxDemand _ _ _ |- _ => progress rewrite (indices _ _ _ H)
  | H : CUniverseLevel _ _ _ |- _ => progress rewrite (levels _ _ _ H)
  | H : cty_alpha_eq _ _ |- _ => progress rewrite (alpha _ _ H)
  | H : allows _ _ |- _ => progress rewrite (allows_true _ _ H)
  | H : _ <> zero |- _ => progress rewrite (nonzero _ H)
  | H : Subty _ _ _ |- _ => progress rewrite (subtype _ _ _ H)
  | H : app_result_ty _ _ _ = _ |- _ => progress rewrite H
  | H : cty_uses_var _ _ = false |- _ => progress rewrite H
  | H : CRecordExtendEnv _ _ _ _ |- _ => progress rewrite (proj1 (extend _ _ _ _ H))
  | H : CRecordFieldAllows _ _ _ |- _ => progress rewrite (fields_fit _ _ _ H)
  | H : BranchVec _ _ _ |- context[branch_vec ?tag _ _] => progress rewrite (branch tag _ _ _ H)
  | H : fix_recurrence_ok _ _ |- _ => progress rewrite (recurrence _ _ H)
  | |- context[Nat.eqb ?n ?n] => rewrite (Nat.eqb_refl n)
  end); simplify; try reflexivity.

Ltac motive :=
  match goal with
  | |- (if ?guard then _ else _) = _ => assert (ready : guard = true); [|now rewrite ready]
  end;
  repeat first [reflexivity
    | match goal with H : cty_uses_var _ _ = false |- _ => now rewrite H end
    | match goal with |- (match ?x with _ => _ end) = true => destruct x end].

Theorem infer (env : cenv D) t j :
  CoreDerives env t j -> CEnvWf env -> core_infer env t = Ok j.
Proof.
  intro deriv.
  induction deriv using CoreDerives_ind_mut with
    (P := fun env t j _ => CEnvWf env -> core_infer env t = Ok j)
    (P0 := fun env fs u v _ => CEnvWf env -> field_rows env fs = Ok (u,v));
    intros wf; subst; cbn [core_infer field_rows]; derive.
  - rewrite e0, (types _ _ _ (binding _ _ _ wf e0)). simplify. now rewrite vec_eqb_refl.
  - match goal with |- bind_res ?guard _ = _ => assert (ok : guard = Ok tt); [|now rewrite ok] end.
    match goal with H : forall _ _, dom = _ -> _ -> _ |- _ => rename H into valid end.
    destruct dom; try reflexivity. destruct arg; try reflexivity.
    + match goal with |- context[cuniverse_level env (CTVar ?x)] =>
        rewrite (levels _ _ _ (valid _ (CTVar x) eq_refl
                   (or_intror (ex_intro _ x (conj eq_refl eq_refl)))))
      end. simplify. now rewrite Nat.eqb_refl.
    + rewrite (levels _ _ _ (valid _ _ eq_refl (or_introl eq_refl))).
      simplify. now rewrite Nat.eqb_refl.
  - motive.
  - motive.
  - motive.
  - match goal with H : CEnvWf env -> field_rows _ _ = _ |- _ =>
      unfold field_rows in H; now rewrite (H wf)
    end.
  - motive.
Qed.

Definition licensed (sub : bool) (env : cenv D) subject expected rows :=
  exists j v, CEnvWf env /\ CoreDerives env subject j /\ CTypeDemand env expected v /\
    (if sub then Subty env (cresult_type j) expected
     else cty_alpha_eq (cresult_type j) expected) /\
    rows = ccomp_demand j :: ctype_demand_row j :: v :: map ctype_uses env.

Definition replay (sub : bool) (env : cenv D) subject expected :=
  if sub then source_check_core_sub env subject expected
  else source_check_core env subject expected.

Theorem reconstruction sub env subject expected rows :
  replay sub env subject expected = Ok rows <-> licensed sub env subject expected rows.
Proof.
  split.
  - destruct sub; [apply source_check_core_sub_sound|apply source_check_core_sound].
  - intros (j & v & wf & typed & valid & ok & ->).
    destruct sub; cbn [replay] in *; unfold source_check_core_sub, source_check_core;
      rewrite (telescope _ wf), (infer _ _ _ typed wf), (types _ _ _ valid);
      simplify; [rewrite (subtype _ _ _ ok)|rewrite (alpha _ _ ok)]; reflexivity.
Qed.

Theorem rejection sub env subject expected :
  (exists e, replay sub env subject expected = Err e) <->
  ~ exists rows, licensed sub env subject expected rows.
Proof.
  split.
  - intros [e bad] [rows ok]. apply reconstruction in ok. congruence.
  - intro none. destruct (replay sub env subject expected) eqn:H; [|eauto].
    exfalso. apply none. eexists. apply reconstruction. exact H.
Qed.

Theorem unique sub env subject expected rows rows' :
  licensed sub env subject expected rows -> licensed sub env subject expected rows' -> rows = rows'.
Proof. rewrite <- !reconstruction. congruence. Qed.

Lemma computation env acts exps :
  check_top_comp (D:=D) env acts exps = Ok tt <->
  length env = length acts /\ Forall2 (@allows D) acts exps.
Proof.
  revert acts exps. induction env as [|b rest IHenv]; intros [|a acts] [|e exps]; cbn [check_top_comp length].
  all: try (split; [discriminate|intros [H K]; inversion K; discriminate]).
  - split; [intro; split; constructor|reflexivity].
  - destruct (allows_reflect D a e).
    + rewrite IHenv. split; intros [H K].
      * split; [congruence|now constructor].
      * inversion K; subst. split; [congruence|assumption].
    + split; [discriminate|intros [_ K]; inversion K; subst; contradiction].
Qed.

Definition fits (a : grade D) (e : option (grade D)) :=
  match e with Some bound => allows a bound | None => True end.

Lemma annotation env acts acc exps :
  check_top_type (D:=D) env acts acc exps = Ok tt <->
  length env = length acts /\ Forall2 fits (type_totals env acts acc) exps.
Proof.
  revert acts acc exps. induction env as [|b rest IH]; intros [|a acts] acc [|e exps];
    cbn [check_top_type type_totals length].
  all: try (split; [discriminate|intros [H K]; inversion K; discriminate]).
  - split; [intro; split; constructor|reflexivity].
  - destruct e as [e|].
    + destruct (allows_reflect D (add a (hd zero acc)) e).
      * rewrite IH. split; intros [H K].
        -- split; [congruence|now constructor].
        -- inversion K; subst. split; [congruence|assumption].
      * split; [discriminate|intros [_ K]; inversion K; subst; unfold fits in *; contradiction].
    + rewrite IH. split; intros [H K].
      * split; [congruence|constructor; [exact I|assumption]].
      * inversion K; subst. split; [congruence|assumption].
Qed.

Definition open_license (sub : bool) (env : cenv D) subject expected comp typ :=
  exists j v, CEnvWf env /\ CoreDerives env subject j /\ CTypeDemand env expected v /\
    (if sub then Subty env (cresult_type j) expected
     else cty_alpha_eq (cresult_type j) expected) /\
    length env = length (ccomp_demand j) /\ Forall2 (@allows D) (ccomp_demand j) comp /\
    length env = length (ctype_demand_row j) /\
    Forall2 fits (type_totals env (ctype_demand_row j) []) typ.

Theorem open_reconstruction sub env subject expected comp typ :
  check_open_with_top env comp typ (replay sub env subject expected) = Ok [[]; []; []] <->
  open_license sub env subject expected comp typ.
Proof.
  split.
  - destruct (replay sub env subject expected) as [rows|err] eqn:rep; [|discriminate].
    apply reconstruction in rep as (j & v & wf & typed & valid & ok & ->).
    unfold check_open_with_top. simplify.
    destruct (check_top_comp env (ccomp_demand j) comp) as [[]|] eqn:cs; [|discriminate].
    destruct (check_top_type env (ctype_demand_row j) [] typ) as [[]|] eqn:ts; [|discriminate].
    apply computation in cs. apply annotation in ts. intro.
    exists j,v. tauto.
  - intros (j & v & wf & typed & valid & ok & lc & cs & lt & ts).
    assert (rep : licensed sub env subject expected
      (ccomp_demand j :: ctype_demand_row j :: v :: map ctype_uses env)).
    { exists j,v. tauto. }
    apply reconstruction in rep. rewrite rep. unfold check_open_with_top. simplify.
    rewrite (proj2 (computation _ _ _) (conj lc cs)), (proj2 (annotation _ _ _ _) (conj lt ts)).
    reflexivity.
Qed.

Definition matches_report
    (spec : cenv D * list (grade D) * list (option (grade D))) report :=
  let '(env, comp, typ) := spec in check_open_with_top env comp typ report = Ok [[]; []; []].

Theorem batch specs reports :
  Forall (fun row => row = Ok [[]; []; []]) (apply_top_checks (D:=D) specs reports) <->
  Forall2 matches_report specs reports.
Proof.
  revert reports. induction specs as [|[[env comp] typ] specs ih]; intros [|report reports];
    cbn [apply_top_checks].
  - split; constructor.
  - split; inversion 1; discriminate.
  - split; inversion 1; discriminate.
  - split; inversion 1; subst; constructor; try assumption; apply ih; assumption.
Qed.

(* A later declaration b contributes its annotation's column k-1 to
   binder k. Each step drops the newest binder, shifting that column. *)
Fixpoint later (env : cenv D) (k : nat) :=
  match env, k with
  | b :: rest, S i => add (nth i (ctype_uses b) zero) (later rest i)
  | _, _ => zero
  end.

Lemma column (u v : list (grade D)) k :
  nth k (add_annotations u v) zero = add (nth k u zero) (nth k v zero).
Proof.
  revert u v. induction k; intros [|x xs] [|y ys]; cbn [add_annotations nth];
    try reflexivity; try apply IHk; now rewrite ?add_zero, ?add_zero_r.
Qed.

Lemma columns env acts acc i :
  i < length env -> i < length acts ->
  nth i (type_totals env acts acc) zero =
  add (nth i acts zero) (add (nth i acc zero) (later env i)).
Proof.
  revert env acts acc. induction i; intros [|b rest] [|a acts] acc small fits;
    cbn [length] in small, fits; try lia.
  - cbn [type_totals nth later]. rewrite add_zero_r. now destruct acc.
  - cbn [type_totals nth later]. rewrite IHi by lia. rewrite column, <- add_assoc.
    destruct acc; cbn [tl nth]; [now destruct i|reflexivity].
Qed.

Theorem total env acts i :
  i < length env -> i < length acts ->
  nth i (type_totals env acts []) zero = add (nth i acts zero) (later env i).
Proof.
  intros small fits. rewrite columns by assumption.
  assert (z : nth i [] (@zero D) = zero) by now destruct i. now rewrite z, add_zero.
Qed.

End Domain.
End CoreReconstruction.
