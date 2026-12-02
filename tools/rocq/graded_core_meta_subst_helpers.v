(* SPDX-License-Identifier: Apache-2.0 *)

From Corelib Require Import Init.Datatypes.
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Bool.Bool Lia.
Require Import graded_pure graded_domains graded_core graded_core_meta_base.
Import ListNotations GradedDomains GradedCore GradedCoreMetaBase.
Local Arguments Nat.ltb !_ !_ : simpl nomatch.
Local Arguments Nat.eqb !_ !_ : simpl nomatch.

Module GradedCoreMetaSubstHelpers.

Local Ltac lia := first [ fast_nat | Lia.lia ].

(* ================================================================= *)
(* Part 3: Value Substitution and Type Substitution                  *)
(* ================================================================= *)

Lemma vec_scale_add_l : forall (D : JoinDomain) (q r : grade D) (u : list (grade D)),
  vec_scale (add q r) u = vec_add (vec_scale q u) (vec_scale r u).
Proof.
  intros D q r u. unfold vec_scale. induction u as [| a u IH]; cbn; [reflexivity |].
  rewrite mul_add_r, IH. reflexivity.
Qed.

Lemma vec_allows_join_least : forall (D : JoinDomain) j (u1 u2 w : list (grade D)),
  grade_join D = Some j ->
  vec_allows u1 w ->
  vec_allows u2 w ->
  vec_allows (vec_join j u1 u2) w.
Proof.
  intros D j u1 u2 w Hj H1. revert u2.
  induction H1; intros u2 H2; inversion H2; subst; cbn; constructor;
    [apply (join_least D j Hj); assumption | apply IHForall2; assumption].
Qed.

Lemma vec_allows_join_left : forall (D : JoinDomain) j (u1 u2 : list (grade D)),
  grade_join D = Some j ->
  length u1 = length u2 ->
  vec_allows u1 (vec_join j u1 u2).
Proof.
  intros D j u1. induction u1 as [| a u1 IH]; intros [| b u2] Hj Hlen; cbn in *; try lia;
    constructor; [apply (join_left D j Hj) | apply IH; [exact Hj | lia]].
Qed.

Lemma vec_allows_join_right : forall (D : JoinDomain) j (u1 u2 : list (grade D)),
  grade_join D = Some j ->
  length u1 = length u2 ->
  vec_allows u2 (vec_join j u1 u2).
Proof.
  intros D j u1. induction u1 as [| a u1 IH]; intros [| b u2] Hj Hlen; cbn in *; try lia;
    constructor; [apply (join_right D j Hj) | apply IH; [exact Hj | lia]].
Qed.

Definition branch_rel {D : JoinDomain} (u v : list (grade D)) : Prop :=
  match grade_join D with
  | Some _ => vec_allows u v
  | None => u = v
  end.

Lemma branch_rel_refl : forall (D : JoinDomain) (u : list (grade D)),
  branch_rel u u.
Proof.
  intros D u. unfold branch_rel. destruct (grade_join D); [apply vec_allows_refl | reflexivity].
Qed.

Lemma branch_rel_trans : forall (D : JoinDomain) (u v w : list (grade D)),
  branch_rel u v -> branch_rel v w -> branch_rel u w.
Proof.
  intros D u v w H1 H2. unfold branch_rel in *.
  destruct (grade_join D); [eapply vec_allows_trans; eassumption | congruence].
Qed.

Lemma branch_rel_allows : forall (D : JoinDomain) (u v : list (grade D)),
  branch_rel u v -> vec_allows u v.
Proof.
  intros D u v H. unfold branch_rel in H.
  destruct (grade_join D); [exact H | subst; apply vec_allows_refl].
Qed.

Lemma branch_rel_length : forall (D : JoinDomain) (u v : list (grade D)),
  branch_rel u v -> length u = length v.
Proof.
  intros D u v H. apply branch_rel_allows in H. apply vec_allows_length in H; exact H.
Qed.

Lemma branch_rel_add : forall (D : JoinDomain) (u1 u2 v1 v2 : list (grade D)),
  branch_rel u1 u2 -> branch_rel v1 v2 -> branch_rel (vec_add u1 v1) (vec_add u2 v2).
Proof.
  intros D u1 u2 v1 v2 H1 H2. unfold branch_rel in *.
  destruct (grade_join D); [apply vec_allows_add; assumption | congruence].
Qed.

Lemma branch_rel_scale : forall (D : JoinDomain) (q : grade D) (u1 u2 : list (grade D)),
  branch_rel u1 u2 -> branch_rel (vec_scale q u1) (vec_scale q u2).
Proof.
  intros D q u1 u2 H. unfold branch_rel in *.
  destruct (grade_join D); [apply vec_allows_scale; [apply allows_refl | exact H] | congruence].
Qed.

Lemma branch_rel_tl : forall (D : JoinDomain) (u v : list (grade D)),
  branch_rel u v -> branch_rel (tl u) (tl v).
Proof.
  intros D u v H. unfold branch_rel in *.
  destruct (grade_join D); [apply vec_allows_tl; exact H | congruence].
Qed.

Lemma branch_rel_nth : forall (D : JoinDomain) (u v : list (grade D)) i,
  branch_rel u v -> allows (nth_grade u i) (nth_grade v i).
Proof.
  intros D u v i H. apply vec_allows_nth. apply branch_rel_allows; exact H.
Qed.

Fixpoint vec_subst {D : JoinDomain} (k : nat) (z u : list (grade D)) : list (grade D) :=
  match k, u with
  | 0, q :: u_b => vec_add u_b (vec_scale q z)
  | 0, [] => []
  | S k', a :: u' => a :: vec_subst k' z u'
  | S _, [] => []
  end.

Lemma vec_subst_length : forall (D : JoinDomain) k (z u : list (grade D)) n_b,
  length z = n_b ->
  length u = S (k + n_b) ->
  length (vec_subst k z u) = k + n_b.
Proof.
  intros D k. induction k as [| k IH]; intros z [| a u'] n_b Hz Hu; cbn in *; try lia.
  - rewrite vec_add_length; [lia | rewrite vec_scale_length; lia].
  - f_equal. apply IH; [exact Hz | lia].
Qed.

Lemma vec_subst_zero : forall (D : JoinDomain) k (z : list (grade D)) n_b,
  length z = n_b ->
  vec_subst k z (vec_zero (S (k + n_b))) = vec_zero (k + n_b).
Proof.
  intros D k. induction k as [| k IH]; intros z n_b Hz; unfold vec_zero in *; cbn.
  - rewrite vec_scale_zero, Hz.
    rewrite <- (repeat_length (@zero D) n_b) at 1. apply vec_add_zero_l.
  - f_equal. apply (IH z n_b Hz).
Qed.

Lemma vec_subst_single_lt : forall (D : JoinDomain) k (z : list (grade D)) n_b x q,
  length z = n_b ->
  x < k ->
  vec_subst k z (vec_single (S (k + n_b)) x q) = vec_single (k + n_b) x q.
Proof.
  intros D k. induction k as [| k IH]; intros z n_b [| x'] q Hz Hlt; cbn in *; try lia.
  - f_equal. apply vec_subst_zero; exact Hz.
  - f_equal. apply IH; [exact Hz | lia].
Qed.

Lemma vec_subst_single_eq : forall (D : JoinDomain) k (z : list (grade D)) n_b q,
  length z = n_b ->
  vec_subst k z (vec_single (S (k + n_b)) k q) = vec_zero k ++ vec_scale q z.
Proof.
  intros D k. induction k as [| k IH]; intros z n_b q Hz; cbn.
  - change (repeat (@zero D) n_b) with (vec_zero (D := D) n_b).
    rewrite <- Hz, <- (vec_scale_length D q z) at 1. apply vec_add_zero_l.
  - f_equal. apply IH; exact Hz.
Qed.

Lemma vec_subst_single_gt : forall (D : JoinDomain) k (z : list (grade D)) n_b x q,
  length z = n_b ->
  x > k -> x < S (k + n_b) ->
  vec_subst k z (vec_single (S (k + n_b)) x q) = vec_single (k + n_b) (x - 1) q.
Proof.
  intros D k. induction k as [| k IH]; intros z n_b [| x'] q Hz Hgt Hlt; cbn in *; try lia.
  - rewrite vec_scale_zero, Hz, Nat.sub_0_r.
    change (vec_zero n_b) with (vec_zero (D := D) n_b).
    rewrite <- (vec_single_length D n_b x' q) at 2. apply vec_add_zero_r.
  - rewrite (IH z n_b x' q Hz ltac:(lia) ltac:(lia)).
    destruct x'; [lia | cbn; rewrite !Nat.sub_0_r; reflexivity].
Qed.

Lemma vec_subst_add : forall (D : JoinDomain) k (z u v : list (grade D)) n_b,
  length z = n_b ->
  length u = S (k + n_b) ->
  length v = S (k + n_b) ->
  vec_subst k z (vec_add u v) = vec_add (vec_subst k z u) (vec_subst k z v).
Proof.
  intros D k. induction k as [| k IH]; intros z [| a u'] [| b v'] n_b Hz Hu Hv; cbn in *; try lia.
  - rewrite vec_scale_add_l.
    rewrite !vec_add_assoc. f_equal.
    rewrite <- !vec_add_assoc. f_equal. apply vec_add_comm.
  - f_equal. apply (IH z u' v' n_b Hz ltac:(lia) ltac:(lia)).
Qed.

Lemma vec_subst_scale : forall (D : JoinDomain) k (z u : list (grade D)) q,
  vec_subst k z (vec_scale q u) = vec_scale q (vec_subst k z u).
Proof.
  intros D k. induction k as [| k IH]; intros z [| a u'] q.
  - cbn. unfold vec_scale. cbn. reflexivity.
  - cbn [vec_subst]. unfold vec_scale at 1. cbn [map].
    change (map (mul q) u') with (vec_scale (D := D) q u').
    cbn [vec_subst]. rewrite vec_scale_add, vec_scale_mul. reflexivity.
  - cbn. unfold vec_scale. cbn. reflexivity.
  - unfold vec_scale at 1. cbn [map].
    change (map (mul q) u') with (vec_scale (D := D) q u').
    cbn [vec_subst]. rewrite IH.
    change (vec_scale q (a :: vec_subst k z u')) with (mul q a :: vec_scale (D := D) q (vec_subst k z u')).
    reflexivity.
Qed.

Lemma vec_subst_allows : forall (D : JoinDomain) k (z u v : list (grade D)),
  vec_allows u v ->
  vec_allows (vec_subst k z u) (vec_subst k z v).
Proof.
  intros D k. induction k as [| k IH]; intros z u v H; cbn.
  - inversion H; subst; cbn; [constructor |].
    apply vec_allows_add; [assumption | apply vec_allows_scale; [assumption | apply vec_allows_refl]].
  - inversion H; subst; cbn; [constructor | constructor; [assumption | apply IH; assumption]].
Qed.

Lemma branch_rel_subst : forall (D : JoinDomain) k (z u v : list (grade D)),
  branch_rel u v ->
  branch_rel (vec_subst k z u) (vec_subst k z v).
Proof.
  intros D k z u v H. unfold branch_rel in *.
  destruct (grade_join D); [apply vec_subst_allows; exact H | subst; reflexivity].
Qed.

Lemma vec_subst_tl : forall (D : JoinDomain) k (z u : list (grade D)),
  vec_subst k z (tl u) = tl (vec_subst (S k) z u).
Proof.
  intros D k z [| a u']; [destruct k; reflexivity | cbn; reflexivity].
Qed.

Lemma vec_subst_nth_lt : forall (D : JoinDomain) k (z u : list (grade D)) i,
  i < k -> k < length u ->
  nth_grade (vec_subst k z u) i = nth_grade u i.
Proof.
  intros D k. induction k as [| k IH]; intros z [| a u'] [| i'] Hi Hk;
    unfold nth_grade, nth_default in *; cbn in *; try lia; try reflexivity.
  apply IH; lia.
Qed.

Lemma vec_subst_zero_prefix : forall (D : JoinDomain) k (z a : list (grade D)),
  length z = length a ->
  vec_subst k z (vec_zero (S k) ++ a) = vec_zero k ++ a.
Proof.
  intros D k. induction k as [| k IH]; intros z a Hz; cbn.
  - rewrite vec_scale_zero, Hz. apply vec_add_zero_r.
  - f_equal. apply IH; exact Hz.
Qed.

Lemma vec_subst_zero_app : forall (D : JoinDomain) m k (z a : list (grade D)) n_b,
  length z = n_b ->
  length a = S (k + n_b) ->
  vec_zero m ++ vec_subst k z a = vec_subst (m + k) z (vec_zero m ++ a).
Proof.
  intros D m. induction m as [| m IH]; intros k z a n_b Hz Ha; cbn; [reflexivity |].
  f_equal. apply (IH k z a n_b Hz Ha).
Qed.

Lemma vec_subst_allows_join : forall (D : JoinDomain) j k (z u v : list (grade D)) n_b,
  grade_join D = Some j ->
  length z = n_b ->
  length u = S (k + n_b) ->
  length v = S (k + n_b) ->
  vec_allows (vec_join j (vec_subst k z u) (vec_subst k z v)) (vec_subst k z (vec_join j u v)).
Proof.
  intros D j k z u v n_b Hj Hz Hu Hv.
  eapply vec_allows_join_least; [exact Hj | |].
  - apply vec_subst_allows. apply (vec_allows_join_left D j); [exact Hj | lia].
  - apply vec_subst_allows. apply (vec_allows_join_right D j); [exact Hj | lia].
Qed.

Lemma BranchVec_subst : forall (D : JoinDomain) k (z u1 u2 u u1' u2' : list (grade D)) n_b,
  length z = n_b ->
  length u1 = S (k + n_b) ->
  length u2 = S (k + n_b) ->
  BranchVec u1 u2 u ->
  branch_rel u1' (vec_subst k z u1) ->
  branch_rel u2' (vec_subst k z u2) ->
  exists u', BranchVec u1' u2' u' /\ branch_rel u' (vec_subst k z u).
Proof.
  intros D k z u1 u2 u u1' u2' n_b Hz Hu1 Hu2 Hbr H1 H2.
  unfold BranchVec, branch_rel in *.
  destruct (grade_join D) as [j |] eqn:Hj.
  - subst u. exists (vec_join j u1' u2'). split; [reflexivity |].
    eapply vec_allows_trans.
    + eapply vec_allows_join_mono; [exact Hj | exact H1 | exact H2].
    + apply (vec_subst_allows_join D j k z u1 u2 n_b Hj Hz Hu1 Hu2).
  - destruct Hbr as [-> ->]. subst. exists (vec_subst k z u2). split; [split; reflexivity | reflexivity].
Qed.

Lemma vec_subst_firstn : forall (D : JoinDomain) m k (z u : list (grade D)),
  firstn m (vec_subst (m + k) z u) = firstn m u.
Proof.
  intros D m. induction m as [| m IH]; intros k z [| a u']; cbn; try reflexivity.
  f_equal. apply IH.
Qed.

Lemma vec_subst_skipn : forall (D : JoinDomain) m k (z u : list (grade D)),
  skipn m (vec_subst (m + k) z u) = vec_subst k z (skipn m u).
Proof.
  intros D m. induction m as [| m IH]; intros k z [| a u']; cbn; try reflexivity.
  - destruct k; reflexivity.
  - apply IH.
Qed.

Lemma branch_rel_is_zero : forall (D : JoinDomain),
  (forall a : grade D, allows a zero -> a = zero) ->
  forall (u v : list (grade D)), branch_rel u v -> vec_is_zero v = true -> vec_is_zero u = true.
Proof.
  intros D Haz u v Hbr Hz. apply vec_is_zero_spec. apply vec_is_zero_spec in Hz.
  apply branch_rel_allows in Hbr.
  assert (Hlen : length u = length v) by (apply vec_allows_length in Hbr; exact Hbr).
  rewrite Hz in Hbr.
  rewrite <- Hlen in Hbr. clear Hz Hlen v.
  unfold vec_zero in *. induction u as [| a u IH]; cbn in *; [reflexivity |].
  inversion Hbr as [| ? ? ? ? Ha Hrest]; subst. apply Haz in Ha. subst a. f_equal. apply IH; exact Hrest.
Qed.

(* Uniqueness of CIdxDemand and CTypeDemand up to cenv_alpha_eq *)

Lemma BranchVec_alpha_det : forall (D : JoinDomain) (u1 u2 u v1 v2 v : list (grade D)),
  u1 = v1 -> u2 = v2 -> BranchVec u1 u2 u -> BranchVec v1 v2 v -> u = v.
Proof.
  intros D u1 u2 u v1 v2 v -> -> H1 H2. unfold BranchVec in *.
  destruct (grade_join D); [congruence | destruct H1 as [_ ->]; destruct H2 as [_ ->]; reflexivity].
Qed.

Lemma cidx_demand_unique : forall (D : JoinDomain) (env1 env2 : cenv D) i d1 d2,
  cenv_alpha_eq env1 env2 ->
  CIdxDemand env1 i d1 ->
  CIdxDemand env2 i d2 ->
  d1 = d2.
Proof.
  intros D env1 env2 i d1 d2 Henv H1. revert env2 d2 Henv.
  induction H1; intros env2 d2 Henv H2; inversion H2; subst;
    try rewrite (cenv_alpha_eq_length _ _ _ Henv); try reflexivity.
  - f_equal; [eapply IHCIdxDemand1; eassumption | eapply IHCIdxDemand2; eassumption].
  - f_equal; eapply IHCIdxDemand; eassumption.
  - match goal with
    | Hl : clookup env s = Some e, Hlk2 : clookup env2 s = Some _,
      Ha1 : cty_alpha_eq (ren_cty (plus (S s)) (cannotation e)) (CSum A B),
      Ha2 : cty_alpha_eq (ren_cty (plus (S s)) _) (CSum ?A2 ?B2),
      Hd2 : CIdxDemand ({| cbinder := 0; cannotation := ?A2; ctype_uses := _ |} :: env2) l _,
      Hd4 : CIdxDemand ({| cbinder := 0; cannotation := ?B2; ctype_uses := _ |} :: env2) r _,
      Hb1 : BranchVec (tl dl) (tl dr) d_br, Hb2 : BranchVec (tl _) (tl _) _ |- _ =>
        rename Hl into Hl1; rename Hlk2 into Hlk2';
        rename Ha1 into Ha1'; rename Ha2 into Ha2';
        rename Hd2 into Hd2'; rename Hd4 into Hd4';
        rename Hb1 into Hb1'; rename Hb2 into Hb2'
    end.
    destruct (cenv_alpha_eq_lookup _ _ _ s e Henv Hl1) as [e' [Hl' Heq]].
    rewrite Hlk2' in Hl'; inversion Hl'; subst e'.
    match type of Ha2' with cty_alpha_eq _ (CSum ?A2 ?B2) =>
      assert (Hsum : cty_alpha_eq (CSum A B) (CSum A2 B2)) by
        (eapply cty_alpha_eq_trans; [apply cty_alpha_eq_sym; exact Ha1' |];
         eapply cty_alpha_eq_trans; [apply ren_cty_alpha_eq; exact Heq | exact Ha2']);
      unfold cty_alpha_eq in Hsum; cbn in Hsum; inversion Hsum as [[HeqA HeqB]];
      match type of Hd2' with CIdxDemand _ _ ?dl2 =>
      match type of Hd4' with CIdxDemand _ _ ?dr2 =>
        assert (Hdl : dl = dl2) by
          (refine (IHCIdxDemand1 _ _ _ Hd2'); constructor; [cbn; exact HeqA | exact Henv]);
        assert (Hdr : dr = dr2) by
          (refine (IHCIdxDemand2 _ _ _ Hd4'); constructor; [cbn; exact HeqB | exact Henv]);
        subst dl2 dr2
      end end
    end.
    f_equal. eapply BranchVec_alpha_det; [reflexivity | reflexivity | exact Hb1' | exact Hb2'].
Qed.

Lemma ctype_demand_unique : forall (D : JoinDomain) (env1 env2 : cenv D) T d1 d2,
  cenv_alpha_eq env1 env2 ->
  CTypeDemand env1 T d1 ->
  CTypeDemand env2 T d2 ->
  d1 = d2.
Proof.
  intros D env1 env2 T d1 d2 Henv H1. revert env2 d2 Henv.
  induction H1 using CTypeDemand_ind_mut with
    (P := fun env1 T d1 _ => forall env2 d2, cenv_alpha_eq env1 env2 -> CTypeDemand env2 T d2 -> d1 = d2)
    (P0 := fun env1 fs df1 _ => forall env2 df2, cenv_alpha_eq env1 env2 -> CRecordFieldDemand env2 fs df2 -> df1 = df2)
    (P1 := fun env1 ls dl1 _ => forall env2 dl2, cenv_alpha_eq env1 env2 -> CIdxListDemand env2 ls dl2 -> dl1 = dl2);
    intros env2 d2 Henv H2; inversion H2; subst;
    try rewrite (cenv_alpha_eq_length _ _ _ Henv); try reflexivity.
  - f_equal; [eapply IHCTypeDemand; eassumption |].
    match goal with
    | Hc1 : CIdxDemand _ len _, Hc2 : CIdxDemand env2 len _ |- _ =>
        exact (cidx_demand_unique D _ _ _ _ _ Henv Hc1 Hc2)
    end.
  - f_equal; eapply IHCTypeDemand; eassumption.
  - match goal with
    | Hda : CTypeDemand env2 dom _, Hdb : CTypeDemand (_ :: env2) cod _ |- _ =>
        rename Hda into Hda'; rename Hdb into Hdb'
    end.
    match type of Hda' with CTypeDemand _ _ ?a' =>
      assert (Ha : a = a') by (eapply IHCTypeDemand1; eassumption); subst a'
    end.
    match type of Hdb' with CTypeDemand _ _ ?b' =>
      assert (Hb : b = b') by (refine (IHCTypeDemand2 _ _ _ Hdb'); constructor; [cbn; apply cty_alpha_eq_refl | exact Henv]);
      subst b'
    end.
    reflexivity.
  - match goal with
    | Hda : CTypeDemand env2 f _, Hdb : CTypeDemand (_ :: env2) s _ |- _ =>
        rename Hda into Hda'; rename Hdb into Hdb'
    end.
    match type of Hda' with CTypeDemand _ _ ?a' =>
      assert (Ha : a = a') by (eapply IHCTypeDemand1; eassumption); subst a'
    end.
    match type of Hdb' with CTypeDemand _ _ ?b' =>
      assert (Hb : b = b') by (refine (IHCTypeDemand2 _ _ _ Hdb'); constructor; [cbn; apply cty_alpha_eq_refl | exact Henv]);
      subst b'
    end.
    reflexivity.
  - eapply IHCTypeDemand; eassumption.
  - f_equal; [eapply IHCTypeDemand1; eassumption | eapply IHCTypeDemand2; eassumption].
  - eapply IHCTypeDemand; eassumption.
  - eapply IHCTypeDemand; eassumption.
  - f_equal; [eapply IHCTypeDemand; eassumption | eapply IHCTypeDemand0; eassumption].
  - f_equal; [match goal with Hc1 : CIdxDemand _ idx _, Hc2 : CIdxDemand env2 idx _ |- _ => exact (cidx_demand_unique D _ _ _ _ _ Henv Hc1 Hc2) end
             |eapply IHCTypeDemand; eassumption].
Qed.

(* Lifting and Index Substitution Commutation Lemmas *)

Lemma lift_cidx_add : forall (D : JoinDomain) a b (i : cidx D),
  lift_cidx 0 a (lift_cidx 0 b i) = lift_cidx 0 (a + b) i.
Proof.
  intros D a b i. unfold lift_cidx. rewrite ren_cidx_comp.
  apply ren_cidx_ext. intro x. unfold ren_lift. rw_nat_bool. lia.
Qed.

Lemma lift_cty_add : forall (D : JoinDomain) a b (T : cty D),
  lift_cty 0 a (lift_cty 0 b T) = lift_cty 0 (a + b) T.
Proof.
  intros D a b T. unfold lift_cty. rewrite ren_cty_comp.
  apply ren_cty_ext. intro x. unfold ren_lift. rw_nat_bool. lia.
Qed.

Lemma erase_hints_subst_cidx_in_cty : forall (D : JoinDomain) k (val : cidx D) (T : cty D),
  erase_hints (subst_cidx_in_cty k val T) = subst_cidx_in_cty k val (erase_hints T).
Proof.
  intros D k val T. revert k val.
  induction T using cty_ind_nested; intros k val; cbn; f_equal; auto.
  induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
  inversion H; subst; cbn in H2. rewrite H2, (IHf H3). reflexivity.
Qed.

Lemma subst_cidx_alpha_eq : forall (D : JoinDomain) k (val : cidx D) (T1 T2 : cty D),
  cty_alpha_eq T1 T2 ->
  cty_alpha_eq (subst_cidx_in_cty k val T1) (subst_cidx_in_cty k val T2).
Proof.
  intros D k val T1 T2 H. unfold cty_alpha_eq in *.
  rewrite !erase_hints_subst_cidx_in_cty, H. reflexivity.
Qed.

Lemma subst_cidx_eqb : forall (D : JoinDomain) k (val : cidx D) i1 i2,
  cidx_eqb i1 i2 = true ->
  cidx_eqb (subst_cidx k val i1) (subst_cidx k val i2) = true.
Proof.
  intros D k val i1 i2 H. apply cidx_eqb_sound in H. subst i2. apply cidx_eqb_refl.
Qed.

Lemma unshift_cidx_as_ren : forall (D : JoinDomain) (i : cidx D) j,
  unshift_cidx j i = ren_cidx (Nat.iter j ren_shift (fun n => match n with 0 => 0 | S n' => n' end)) i.
Proof. reflexivity. Qed.

Lemma iter_unshift_lt : forall j x,
  x < j -> Nat.iter j ren_shift (fun n => match n with 0 => 0 | S n' => n' end) x = x.
Proof.
  induction j as [| j IH]; intros [| x] H; try lia.
  - reflexivity.
  - change (Nat.iter (S j) ren_shift (fun n => match n with 0 => 0 | S n' => n' end) (S x))
      with (ren_shift (Nat.iter j ren_shift (fun n => match n with 0 => 0 | S n' => n' end)) (S x)).
    cbn [ren_shift]. f_equal. apply IH; lia.
Qed.

Lemma iter_unshift_gt : forall j x,
  x > j -> Nat.iter j ren_shift (fun n => match n with 0 => 0 | S n' => n' end) x = x - 1.
Proof.
  induction j as [| j IH]; intros [| x] H; try lia.
  - cbn. rewrite Nat.sub_0_r. reflexivity.
  - change (Nat.iter (S j) ren_shift (fun n => match n with 0 => 0 | S n' => n' end) (S x))
      with (ren_shift (Nat.iter j ren_shift (fun n => match n with 0 => 0 | S n' => n' end)) (S x)).
    cbn [ren_shift]. rewrite IH by lia. lia.
Qed.

Lemma iter_unshift_eq : forall j,
  Nat.iter j ren_shift (fun n => match n with 0 => 0 | S n' => n' end) j = j.
Proof.
  induction j as [| j IH]; cbn; [reflexivity |].
  change (Nat.iter (S j) ren_shift (fun n => match n with 0 => 0 | S n' => n' end) (S j))
    with (ren_shift (Nat.iter j ren_shift (fun n => match n with 0 => 0 | S n' => n' end)) (S j)).
  cbn [ren_shift]. f_equal. exact IH.
Qed.

Lemma unshift_lift_cancel : forall (D : JoinDomain) (v : cidx D) j,
  unshift_cidx j (lift_cidx j 1 v) = v.
Proof.
  intros D v j. unfold unshift_cidx, lift_cidx. rewrite ren_cidx_comp.
  transitivity (ren_cidx (fun x => x) v); [| apply ren_cidx_id].
  apply ren_cidx_ext. intro x. unfold ren_lift. destruct (x <? j) eqn:Exj; nat_bool_hyps.
  - apply iter_unshift_lt. exact Exj.
  - rewrite iter_unshift_gt by lia. lia.
Qed.

Lemma ren_lift_comm_0_1 : forall (D : JoinDomain) k (v : cidx D),
  lift_cidx 0 1 (lift_cidx k 1 v) = lift_cidx (S k) 1 (lift_cidx 0 1 v).
Proof.
  intros D k v. unfold lift_cidx. rewrite !ren_cidx_comp.
  apply ren_cidx_ext. intro x. unfold ren_lift.
  destruct (x <? k) eqn:E1; destruct (x <? 0) eqn:E2; nat_bool_hyps; try lia; rw_nat_bool; lia.
Qed.

Lemma subst_cidx_unshift_gen : forall (D : JoinDomain) (i val : cidx D) j k,
  j <= k ->
  cidx_uses_kinds true false false false false (S k) i = false ->
  cidx_uses_kinds false false false false false j i = false ->
  unshift_cidx j (subst_cidx (S k) (lift_cidx j 1 val) i) = subst_cidx k val (unshift_cidx j i).
Proof.
  intros D i. induction i; intros val j k Hjk Huk Hu0; cbn in *; try reflexivity;
    try (apply orb_false_iff in Huk as [Hk1 Hk2]; apply orb_false_iff in Hu0 as [Hu1 Hu2];
         rewrite (IHi1 _ _ _ Hjk Hk1 Hu1), (IHi2 _ _ _ Hjk Hk2 Hu2); reflexivity).
  - nat_bool_hyps.
    destruct (Nat.eq_dec x (S k)) as [-> | Hnek].
    + rw_nat_bool. rewrite unshift_lift_cancel.
      unfold unshift_cidx. cbn [ren_cidx]. rewrite iter_unshift_gt by lia.
      cbn. replace (S k - 1) with k by lia. rw_nat_bool. reflexivity.
    + destruct (le_lt_dec j x) as [Hjle | Hjgt]; [| rw_nat_bool; unfold unshift_cidx; cbn; rewrite !iter_unshift_lt by lia; rw_nat_bool; reflexivity].
      destruct (Nat.eq_dec x j) as [-> | Hnej]; [exfalso; lia |].
      destruct (le_lt_dec (S k) x) as [Hkle | Hkgt]; rw_nat_bool;
        unfold unshift_cidx; cbn [ren_cidx]; rewrite !iter_unshift_gt by lia; cbn; rw_nat_bool; f_equal; lia.
  - f_equal; apply IHi; assumption.
  - nat_bool_hyps.
    destruct (le_lt_dec j b) as [Hjle | Hjgt]; [| rw_nat_bool; unfold unshift_cidx; cbn; rewrite !iter_unshift_lt by lia; rw_nat_bool; reflexivity].
    destruct (Nat.eq_dec b j) as [-> | Hnej]; [exfalso; lia |].
    destruct (Nat.eq_dec b (S k)) as [-> | Hnek]; [exfalso; lia |].
    destruct (le_lt_dec (S k) b) as [Hkle | Hkgt]; rw_nat_bool;
      unfold unshift_cidx; cbn [ren_cidx]; rewrite !iter_unshift_gt by lia; cbn; rw_nat_bool; f_equal; lia.
  - nat_bool_hyps.
    destruct (le_lt_dec j p) as [Hjle | Hjgt]; [| rw_nat_bool; unfold unshift_cidx; cbn; rewrite !iter_unshift_lt by lia; rw_nat_bool; reflexivity].
    destruct (Nat.eq_dec p j) as [-> | Hnej]; [exfalso; lia |].
    destruct (Nat.eq_dec p (S k)) as [-> | Hnek]; [exfalso; lia |].
    destruct (le_lt_dec (S k) p) as [Hkle | Hkgt]; rw_nat_bool;
      unfold unshift_cidx; cbn [ren_cidx]; rewrite !iter_unshift_gt by lia; cbn; rw_nat_bool; f_equal; lia.
  - nat_bool_hyps.
    destruct (le_lt_dec j p) as [Hjle | Hjgt]; [| rw_nat_bool; unfold unshift_cidx; cbn; rewrite !iter_unshift_lt by lia; rw_nat_bool; reflexivity].
    destruct (Nat.eq_dec p j) as [-> | Hnej]; [exfalso; lia |].
    destruct (Nat.eq_dec p (S k)) as [-> | Hnek]; [exfalso; lia |].
    destruct (le_lt_dec (S k) p) as [Hkle | Hkgt]; rw_nat_bool;
      unfold unshift_cidx; cbn [ren_cidx]; rewrite !iter_unshift_gt by lia; cbn; rw_nat_bool; f_equal; lia.
  - apply orb_false_iff in Huk as [Hk12 Hk3]. apply orb_false_iff in Hk12 as [Hk1 Hk2].
    apply orb_false_iff in Hu0 as [Hu12 Hu3]. apply orb_false_iff in Hu12 as [Hu1 Hu2].
    nat_bool_hyps. f_equal.
    + destruct (le_lt_dec j s) as [Hjle | Hjgt]; [| rw_nat_bool; unfold unshift_cidx; cbn; rewrite !iter_unshift_lt by lia; rw_nat_bool; reflexivity].
      destruct (Nat.eq_dec s j) as [-> | Hnej]; [exfalso; lia |].
      destruct (Nat.eq_dec s (S k)) as [-> | Hnek]; [exfalso; lia |].
      destruct (le_lt_dec (S k) s) as [Hkle | Hkgt]; rw_nat_bool;
        unfold unshift_cidx; cbn [ren_cidx]; rewrite !iter_unshift_gt by lia; cbn; rw_nat_bool; lia.
    + change (ren_cidx (ren_shift (Nat.iter j ren_shift (fun n => match n with 0 => 0 | S n' => n' end))) ?e)
        with (unshift_cidx (S j) e).
      rewrite ren_lift_comm_0_1.
      apply (IHi1 (lift_cidx 0 1 val) (S j) (S k) ltac:(lia) Hk2 Hu2).
    + change (ren_cidx (ren_shift (Nat.iter j ren_shift (fun n => match n with 0 => 0 | S n' => n' end))) ?e)
        with (unshift_cidx (S j) e).
      rewrite ren_lift_comm_0_1.
      apply (IHi2 (lift_cidx 0 1 val) (S j) (S k) ltac:(lia) Hk3 Hu3).
Qed.

Lemma subst_cidx_unshift_0 : forall (D : JoinDomain) (i val : cidx D) k,
  cidx_uses_kinds true false false false false (S k) i = false ->
  cidx_uses_kinds false false false false false 0 i = false ->
  unshift_cidx 0 (subst_cidx (S k) (lift_cidx 0 1 val) i) = subst_cidx k val (unshift_cidx 0 i).
Proof.
  intros D i val k Huk Hu0. apply subst_cidx_unshift_gen; [lia | exact Huk | exact Hu0].
Qed.

Lemma subst_cidx_unshift_cty_gen : forall (D : JoinDomain) (T : cty D) (val : cidx D) j k,
  j <= k ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_kinds false false false false false false false j T = false ->
  unshift_cty j (subst_cidx_in_cty (S k) (lift_cidx j 1 val) T) = subst_cidx_in_cty k val (unshift_cty j T).
Proof.
  intros D T. induction T using cty_ind_nested; intros val j k Hjk Huk Hu0; cbn in *; try reflexivity;
    try (f_equal; apply IHT; assumption);
    try (apply orb_false_iff in Huk as [Hk1 Hk2]; apply orb_false_iff in Hu0 as [Hu1 Hu2];
         f_equal; [apply IHT1 | apply IHT2]; assumption).
  - apply orb_false_iff in Huk as [Hk1 Hk2]. apply orb_false_iff in Hu0 as [Hu1 Hu2].
    f_equal; [apply IHT; assumption | apply subst_cidx_unshift_gen; assumption].
  - nat_bool_hyps.
    destruct (le_lt_dec j x) as [Hjle | Hjgt]; [| rw_nat_bool; unfold unshift_cty; cbn; rewrite !iter_unshift_lt by lia; rw_nat_bool; reflexivity].
    destruct (Nat.eq_dec x j) as [-> | Hnej]; [exfalso; lia |].
    destruct (Nat.eq_dec x (S k)) as [-> | Hnek]; [exfalso; lia |].
    destruct (le_lt_dec (S k) x) as [Hkle | Hkgt]; rw_nat_bool;
      unfold unshift_cty; cbn [ren_cty]; rewrite !iter_unshift_gt by lia; cbn; rw_nat_bool; f_equal; lia.
  - nat_bool_hyps.
    destruct (le_lt_dec j b) as [Hjle | Hjgt]; [| rw_nat_bool; unfold unshift_cty; cbn; rewrite !iter_unshift_lt by lia; rw_nat_bool; reflexivity].
    destruct (Nat.eq_dec b j) as [-> | Hnej]; [exfalso; lia |].
    destruct (Nat.eq_dec b (S k)) as [-> | Hnek]; [exfalso; lia |].
    destruct (le_lt_dec (S k) b) as [Hkle | Hkgt]; rw_nat_bool;
      unfold unshift_cty; cbn [ren_cty]; rewrite !iter_unshift_gt by lia; cbn; rw_nat_bool; f_equal; lia.
  - apply orb_false_iff in Huk as [Hk1 Hk2]. apply orb_false_iff in Hu0 as [Hu1 Hu2].
    f_equal; [apply IHT1; assumption |].
    change (ren_cty (ren_shift (Nat.iter j ren_shift (fun n => match n with 0 => 0 | S n' => n' end))) ?e)
      with (unshift_cty (S j) e).
    rewrite ren_lift_comm_0_1.
    apply (IHT2 (lift_cidx 0 1 val) (S j) (S k) ltac:(lia) Hk2 Hu2).
  - apply orb_false_iff in Huk as [Hk1 Hk2]. apply orb_false_iff in Hu0 as [Hu1 Hu2].
    f_equal; [apply IHT1; assumption |].
    change (ren_cty (ren_shift (Nat.iter j ren_shift (fun n => match n with 0 => 0 | S n' => n' end))) ?e)
      with (unshift_cty (S j) e).
    rewrite ren_lift_comm_0_1.
    apply (IHT2 (lift_cidx 0 1 val) (S j) (S k) ltac:(lia) Hk2 Hu2).
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2.
    apply orb_false_iff in Huk as [Hk1 Hk_r]. apply orb_false_iff in Hu0 as [Hu1 Hu_r].
    rewrite (H2 _ _ _ Hjk Hk1 Hu1), (IHf H3 Hk_r Hu_r). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huk as [Hk1 Hk2]. apply orb_false_iff in Hu0 as [Hu1 Hu2].
    f_equal; [apply subst_cidx_unshift_gen; assumption | apply IH; assumption].
Qed.

Lemma subst_cidx_unshift_cty_0 : forall (D : JoinDomain) (T : cty D) (val : cidx D) k,
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_kinds false false false false false false false 0 T = false ->
  unshift_cty 0 (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) T) = subst_cidx_in_cty k val (unshift_cty 0 T).
Proof.
  intros D T val k Huk Hu0. apply subst_cidx_unshift_cty_gen; [lia | exact Huk | exact Hu0].
Qed.

Lemma cidx_uses_kinds_ren_gen : forall (D : JoinDomain) (i : cidx D) k k' r,
  (forall x, x <> k -> r x <> k') ->
  cidx_uses_kinds true false false false false k i = false ->
  cidx_uses_kinds true false false false false k' (ren_cidx r i) = false.
Proof.
  intros D i. induction i; intros k k' r Hr Hu; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hu as [H1 H2]; rewrite (IHi1 _ _ _ Hr H1), (IHi2 _ _ _ Hr H2); reflexivity).
  - apply IHi with (k := k); assumption.
  - nat_bool_hyps. apply Nat.eqb_neq, Hr; exact Hu.
  - nat_bool_hyps. apply Nat.eqb_neq, Hr; exact Hu.
  - nat_bool_hyps. apply Nat.eqb_neq, Hr; exact Hu.
  - apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2].
    nat_bool_hyps. rewrite (proj2 (Nat.eqb_neq _ _) (Hr _ H1)). cbn.
    assert (Hr' : forall x, x <> S k -> ren_shift r x <> S k').
    { intros [| y] Hy; cbn; [lia |]. pose proof (Hr y ltac:(lia)); lia. }
    rewrite (IHi1 _ _ _ Hr' H2), (IHi2 _ _ _ Hr' H3). reflexivity.
Qed.

Lemma cty_uses_kinds_ren_gen : forall (D : JoinDomain) (T : cty D) k k' rn,
  (forall x, x <> k -> rn x <> k') ->
  cty_uses_kinds true false false false false false false k T = false ->
  cty_uses_kinds true false false false false false false k' (ren_cty rn T) = false.
Proof.
  intros D T. induction T using cty_ind_nested; intros k k' rn Hr Hu; cbn in *; try reflexivity;
    try (apply IHT with (k := k); assumption);
    try (apply orb_false_iff in Hu as [H1 H2]; rewrite (IHT1 _ _ _ Hr H1), (IHT2 _ _ _ Hr H2); reflexivity).
  - apply orb_false_iff in Hu as [H1 H2].
    rewrite (IHT _ _ _ Hr H1), (cidx_uses_kinds_ren_gen D len _ _ _ Hr H2). reflexivity.
  - nat_bool_hyps. apply Nat.eqb_neq, Hr; exact Hu.
  - nat_bool_hyps. apply Nat.eqb_neq, Hr; exact Hu.
  - apply orb_false_iff in Hu as [H1 H2]. rewrite (IHT1 _ _ _ Hr H1).
    assert (Hr' : forall x, x <> S k -> ren_shift rn x <> S k').
    { intros [| y] Hy; cbn; [lia |]. pose proof (Hr y ltac:(lia)); lia. }
    rewrite (IHT2 _ _ _ Hr' H2). reflexivity.
  - apply orb_false_iff in Hu as [H1 H2]. rewrite (IHT1 _ _ _ Hr H1).
    assert (Hr' : forall x, x <> S k -> ren_shift rn x <> S k').
    { intros [| y] Hy; cbn; [lia |]. pose proof (Hr y ltac:(lia)); lia. }
    rewrite (IHT2 _ _ _ Hr' H2). reflexivity.
  - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Hu as [H1 H3_r].
    rewrite (H2 _ _ _ Hr H1), (IHf H3 H3_r). reflexivity.
  - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Hu as [H1 H2].
    rewrite (cidx_uses_kinds_ren_gen D idx _ _ _ Hr H1), (IH H2). reflexivity.
Qed.

Lemma cty_uses_kinds_lift_shift : forall (D : JoinDomain) (T : cty D) d,
  cty_uses_kinds true false false false false false false d T = false ->
  cty_uses_kinds true false false false false false false (S d) (lift_cty 0 1 T) = false.
Proof.
  intros D T d Hu. unfold lift_cty. eapply cty_uses_kinds_ren_gen; [| exact Hu].
  intros x Hne. unfold ren_lift. destruct (x <? 0) eqn:E; nat_bool_hyps; lia.
Qed.

Lemma subst_cidx_lift_cidx_ge : forall (D : JoinDomain) (i val : cidx D) c k,
  c <= k ->
  cidx_uses_kinds true false false false false k i = false ->
  subst_cidx (S k) (lift_cidx c 1 val) (lift_cidx c 1 i) = lift_cidx c 1 (subst_cidx k val i).
Proof.
  intros D i. induction i; intros val c k Hck Huk; cbn in *; try reflexivity;
    try (apply orb_false_iff in Huk as [Hk1 Hk2]; rewrite (IHi1 _ _ _ Hck Hk1), (IHi2 _ _ _ Hck Hk2); reflexivity).
  - unfold ren_lift. destruct (x <? c) eqn:Exc; cbv iota;
      destruct (x =? k) eqn:Exk, (x <? k) eqn:Exlk; cbv iota; nat_bool_hyps; try lia;
      repeat (rw_nat_bool; cbv iota); try reflexivity; unfold lift_cidx, ren_lift; cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - rewrite (IHi _ _ _ Hck Huk). reflexivity.
  - nat_bool_hyps. unfold ren_lift. destruct (b <? c) eqn:Ebc; cbv iota;
      destruct (b =? k) eqn:Ebk, (b <? k) eqn:Eblk; cbv iota; nat_bool_hyps; try lia;
      repeat (rw_nat_bool; cbv iota); unfold lift_cidx, ren_lift; cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - nat_bool_hyps. unfold ren_lift. destruct (p <? c) eqn:Epc; cbv iota;
      destruct (p =? k) eqn:Epk, (p <? k) eqn:Eplk; cbv iota; nat_bool_hyps; try lia;
      repeat (rw_nat_bool; cbv iota); unfold lift_cidx, ren_lift; cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - nat_bool_hyps. unfold ren_lift. destruct (p <? c) eqn:Epc; cbv iota;
      destruct (p =? k) eqn:Epk, (p <? k) eqn:Eplk; cbv iota; nat_bool_hyps; try lia;
      repeat (rw_nat_bool; cbv iota); unfold lift_cidx, ren_lift; cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - apply orb_false_iff in Huk as [Hk12 Hk3]. apply orb_false_iff in Hk12 as [Hk1 Hk2]. nat_bool_hyps.
    f_equal.
    + unfold ren_lift. destruct (s <? c) eqn:Esc; cbv iota;
        destruct (s =? k) eqn:Esk, (s <? k) eqn:Eslk; cbv iota; nat_bool_hyps; try lia;
        repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); lia.
    + replace (ren_cidx (ren_shift (ren_lift c 1)) i1) with (lift_cidx (S c) 1 i1)
        by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (y <? c) eqn:Ey; rw_nat_bool; reflexivity]).
      rewrite ren_lift_comm_0_1.
      rewrite (IHi1 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk2).
      unfold lift_cidx. apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (y <? c) eqn:Ey; rw_nat_bool; reflexivity].
    + replace (ren_cidx (ren_shift (ren_lift c 1)) i2) with (lift_cidx (S c) 1 i2)
        by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (y <? c) eqn:Ey; rw_nat_bool; reflexivity]).
      rewrite ren_lift_comm_0_1.
      rewrite (IHi2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk3).
      unfold lift_cidx. apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (y <? c) eqn:Ey; rw_nat_bool; reflexivity].
Qed.

Lemma subst_cidx_lift_cancel : forall (D : JoinDomain) (v w : cidx D) c,
  subst_cidx c w (lift_cidx c 1 v) = v.
Proof.
  intros D v. induction v; intros w c; cbn; try reflexivity;
    try (rewrite IHv1, IHv2; reflexivity).
  - unfold ren_lift. destruct (x <? c) eqn:Exc; nat_bool_hyps; rw_nat_bool; cbn; f_equal; lia.
  - rewrite IHv; reflexivity.
  - unfold ren_lift. destruct (b <? c) eqn:Ebc; nat_bool_hyps; rw_nat_bool; cbn; f_equal; lia.
  - unfold ren_lift. destruct (p <? c) eqn:Epc; nat_bool_hyps; rw_nat_bool; cbn; f_equal; lia.
  - unfold ren_lift. destruct (p <? c) eqn:Epc; nat_bool_hyps; rw_nat_bool; cbn; f_equal; lia.
  - f_equal.
    + unfold ren_lift. destruct (s <? c) eqn:Esc; nat_bool_hyps; rw_nat_bool; cbn; lia.
    + replace (ren_cidx (ren_shift (ren_lift c 1)) v1) with (lift_cidx (S c) 1 v1)
        by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (y <? c) eqn:Ey; rw_nat_bool; reflexivity]).
      apply IHv1.
    + replace (ren_cidx (ren_shift (ren_lift c 1)) v2) with (lift_cidx (S c) 1 v2)
        by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (y <? c) eqn:Ey; rw_nat_bool; reflexivity]).
      apply IHv2.
Qed.

Lemma subst_cidx_subst_cidx_gen : forall (D : JoinDomain) (i v1 v2 : cidx D) k1 k2,
  k1 <= k2 ->
  cidx_uses_kinds true false false false false k2 v1 = false ->
  cidx_uses_kinds true false false false false (S k2) i = false ->
  subst_cidx k2 v2 (subst_cidx k1 v1 i) =
  subst_cidx k1 (subst_cidx k2 v2 v1) (subst_cidx (S k2) (lift_cidx k1 1 v2) i).
Proof.
  intros D i. induction i; intros v1 v2 k1 k2 Hle Hv1 Huk; cbn in *; try reflexivity;
    try (apply orb_false_iff in Huk as [H1 H2];
         rewrite (IHi1 _ _ _ _ Hle Hv1 H1), (IHi2 _ _ _ _ Hle Hv1 H2); reflexivity).
  - destruct (Nat.eq_dec x k1) as [-> | Hne1].
    + repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); reflexivity.
    + destruct (Nat.eq_dec x (S k2)) as [-> | Hne2].
      * repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); rewrite subst_cidx_lift_cancel; reflexivity.
      * destruct (le_lt_dec k1 x), (le_lt_dec (S k2) x); try lia;
          repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - rewrite (IHi _ _ _ _ Hle Hv1 Huk). reflexivity.
  - destruct (Nat.eq_dec b (S k2)) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in Huk; discriminate |].
    destruct (Nat.eq_dec b k1) as [-> | Hne1].
    + repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); destruct k1, k2; cbn; reflexivity.
    + destruct (le_lt_dec k1 b), (le_lt_dec (S k2) b); try lia;
        repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - destruct (Nat.eq_dec p (S k2)) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in Huk; discriminate |].
    destruct (Nat.eq_dec p k1) as [-> | Hne1].
    + repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); destruct k1, k2; cbn; reflexivity.
    + destruct (le_lt_dec k1 p), (le_lt_dec (S k2) p); try lia;
        repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - destruct (Nat.eq_dec p (S k2)) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in Huk; discriminate |].
    destruct (Nat.eq_dec p k1) as [-> | Hne1].
    + repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); destruct k1, k2; cbn; reflexivity.
    + destruct (le_lt_dec k1 p), (le_lt_dec (S k2) p); try lia;
        repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - apply orb_false_iff in Huk as [H12 H3]. apply orb_false_iff in H12 as [Hs H2].
    f_equal.
    + destruct (Nat.eq_dec s (S k2)) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in Hs; discriminate |].
      destruct (Nat.eq_dec s k1) as [-> | Hne1].
      * repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); destruct k1, k2; cbn; reflexivity.
      * destruct (le_lt_dec k1 s), (le_lt_dec (S k2) s); try lia;
          repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); lia.
    + pose proof (cidx_uses_kinds_lift_shift D v1 k2 Hv1) as Hv1'.
      rewrite (IHi1 (lift_cidx 0 1 v1) (lift_cidx 0 1 v2) (S k1) (S k2) ltac:(lia) Hv1' H2).
      rewrite (subst_cidx_lift_cidx_ge D v1 v2 0 k2 ltac:(lia) Hv1).
      rewrite ren_lift_comm_0_1. reflexivity.
    + pose proof (cidx_uses_kinds_lift_shift D v1 k2 Hv1) as Hv1'.
      rewrite (IHi2 (lift_cidx 0 1 v1) (lift_cidx 0 1 v2) (S k1) (S k2) ltac:(lia) Hv1' H3).
      rewrite (subst_cidx_lift_cidx_ge D v1 v2 0 k2 ltac:(lia) Hv1).
      rewrite ren_lift_comm_0_1. reflexivity.
Qed.

Lemma subst_cidx_in_cty_lift_ge : forall (D : JoinDomain) (T : cty D) (val : cidx D) c k,
  c <= k ->
  cty_uses_kinds true false false false false false false k T = false ->
  subst_cidx_in_cty (S k) (lift_cidx c 1 val) (lift_cty c 1 T) = lift_cty c 1 (subst_cidx_in_cty k val T).
Proof.
  intros D T. induction T using cty_ind_nested; intros val c k Hck Huk; cbn in *; try reflexivity;
    try (f_equal; apply IHT; assumption);
    try (apply orb_false_iff in Huk as [Hk1 Hk2]; f_equal; [apply IHT1 | apply IHT2]; assumption).
  - apply orb_false_iff in Huk as [Hk1 Hk2].
    f_equal; [apply IHT; assumption | apply subst_cidx_lift_cidx_ge; assumption].
  - nat_bool_hyps. unfold ren_lift. destruct (x <? c) eqn:Exc; cbv iota;
      destruct (x =? k) eqn:Exk, (x <? k) eqn:Exlk; cbv iota; nat_bool_hyps; try lia;
      repeat (rw_nat_bool; cbv iota); unfold lift_cty, ren_lift; cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - nat_bool_hyps. unfold ren_lift. destruct (b <? c) eqn:Ebc; cbv iota;
      destruct (b =? k) eqn:Ebk, (b <? k) eqn:Eblk; cbv iota; nat_bool_hyps; try lia;
      repeat (rw_nat_bool; cbv iota); unfold lift_cty, ren_lift; cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - apply orb_false_iff in Huk as [Hk1 Hk2].
    f_equal; [apply IHT1; assumption |].
    replace (ren_cty (ren_shift (ren_lift c 1)) T2) with (lift_cty (S c) 1 T2)
      by (unfold lift_cty; apply ren_cty_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (y <? c) eqn:Ey; rw_nat_bool; reflexivity]).
    rewrite ren_lift_comm_0_1, (IHT2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk2).
    unfold lift_cty. apply ren_cty_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (y <? c) eqn:Ey; rw_nat_bool; reflexivity].
  - apply orb_false_iff in Huk as [Hk1 Hk2].
    f_equal; [apply IHT1; assumption |].
    replace (ren_cty (ren_shift (ren_lift c 1)) T2) with (lift_cty (S c) 1 T2)
      by (unfold lift_cty; apply ren_cty_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (y <? c) eqn:Ey; rw_nat_bool; reflexivity]).
    rewrite ren_lift_comm_0_1, (IHT2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk2).
    unfold lift_cty. apply ren_cty_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (y <? c) eqn:Ey; rw_nat_bool; reflexivity].
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Huk as [Hk1 Hkr].
    rewrite (H2 _ _ _ Hck Hk1), (IHf H3 Hkr). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huk as [Hk1 Hk2].
    f_equal; [apply subst_cidx_lift_cidx_ge; assumption | apply IH; assumption].
Qed.

Lemma subst_cidx_in_cty_subst_cidx : forall (D : JoinDomain) (T : cty D) (v1 v2 : cidx D) k1 k2,
  k1 <= k2 ->
  cidx_uses_kinds true false false false false k2 v1 = false ->
  cty_uses_kinds true false false false false false false (S k2) T = false ->
  subst_cidx_in_cty k2 v2 (subst_cidx_in_cty k1 v1 T) =
  subst_cidx_in_cty k1 (subst_cidx k2 v2 v1) (subst_cidx_in_cty (S k2) (lift_cidx k1 1 v2) T).
Proof.
  intros D T. induction T using cty_ind_nested; intros v1 v2 k1 k2 Hle Hv1 Huk; cbn in *; try reflexivity;
    try (f_equal; apply IHT; assumption);
    try (apply orb_false_iff in Huk as [H1 H2]; f_equal; [apply IHT1 | apply IHT2]; assumption).
  - apply orb_false_iff in Huk as [H1 H2].
    rewrite (IHT _ _ _ _ Hle Hv1 H1), (subst_cidx_subst_cidx_gen D len v1 v2 k1 k2 Hle Hv1 H2). reflexivity.
  - destruct (Nat.eq_dec x (S k2)) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in Huk; discriminate |].
    destruct (Nat.eq_dec x k1) as [-> | Hne1].
    + repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); destruct k1, k2; cbn; reflexivity.
    + destruct (le_lt_dec k1 x), (le_lt_dec (S k2) x); try lia;
        repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - destruct (Nat.eq_dec b (S k2)) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in Huk; discriminate |].
    destruct (Nat.eq_dec b k1) as [-> | Hne1].
    + repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); destruct k1, k2; cbn; reflexivity.
    + destruct (le_lt_dec k1 b), (le_lt_dec (S k2) b); try lia;
        repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - apply orb_false_iff in Huk as [H1 H2]. f_equal; [apply IHT1; assumption |].
    pose proof (cidx_uses_kinds_lift_shift D v1 k2 Hv1) as Hv1'.
    rewrite (IHT2 (lift_cidx 0 1 v1) (lift_cidx 0 1 v2) (S k1) (S k2) ltac:(lia) Hv1' H2).
    rewrite (subst_cidx_lift_cidx_ge D v1 v2 0 k2 ltac:(lia) Hv1), ren_lift_comm_0_1. reflexivity.
  - apply orb_false_iff in Huk as [H1 H2]. f_equal; [apply IHT1; assumption |].
    pose proof (cidx_uses_kinds_lift_shift D v1 k2 Hv1) as Hv1'.
    rewrite (IHT2 (lift_cidx 0 1 v1) (lift_cidx 0 1 v2) (S k1) (S k2) ltac:(lia) Hv1' H2).
    rewrite (subst_cidx_lift_cidx_ge D v1 v2 0 k2 ltac:(lia) Hv1), ren_lift_comm_0_1. reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Huk as [H1 H3_k].
    rewrite (H2 _ _ _ _ Hle Hv1 H1), (IHf H3 H3_k). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huk as [H1 H2].
    rewrite (subst_cidx_subst_cidx_gen D idx v1 v2 k1 k2 Hle Hv1 H1), (IH H2). reflexivity.
Qed.

Lemma subst_tvar_in_cidx_as_unshift : forall (D : JoinDomain) d (j : cidx D),
  cidx_uses_kinds false false false false false d j = false ->
  subst_tvar_in_cidx d j = unshift_cidx d j.
Proof.
  intros D d j. revert d. induction j; intros d Hu; unfold unshift_cidx in *; cbn in *;
    try reflexivity.
  - nat_bool_hyps. destruct (x <? d) eqn:E1; nat_bool_hyps; [rewrite iter_unshift_lt by lia; reflexivity |].
    destruct (x =? d) eqn:E2; nat_bool_hyps; [exfalso; lia | rewrite iter_unshift_gt by lia; reflexivity].
  - apply orb_false_iff in Hu as [Hu1 Hu2]. rewrite (IHj1 _ Hu1), (IHj2 _ Hu2). reflexivity.
  - rewrite (IHj _ Hu). reflexivity.
  - nat_bool_hyps. destruct (b <? d) eqn:E1; nat_bool_hyps; [rewrite iter_unshift_lt by lia; reflexivity |].
    destruct (b =? d) eqn:E2; nat_bool_hyps; [exfalso; lia | rewrite iter_unshift_gt by lia; reflexivity].
  - nat_bool_hyps. destruct (p <? d) eqn:E1; nat_bool_hyps; [rewrite iter_unshift_lt by lia; reflexivity |].
    destruct (p =? d) eqn:E2; nat_bool_hyps; [exfalso; lia | rewrite iter_unshift_gt by lia; reflexivity].
  - nat_bool_hyps. destruct (p <? d) eqn:E1; nat_bool_hyps; [rewrite iter_unshift_lt by lia; reflexivity |].
    destruct (p =? d) eqn:E2; nat_bool_hyps; [exfalso; lia | rewrite iter_unshift_gt by lia; reflexivity].
  - apply orb_false_iff in Hu as [H12 Hu3]; apply orb_false_iff in H12 as [Hu1 Hu2]; nat_bool_hyps.
    f_equal.
    + destruct (s <? d) eqn:E1; nat_bool_hyps; [rewrite iter_unshift_lt by lia; reflexivity |].
      destruct (s =? d) eqn:E2; nat_bool_hyps; [exfalso; lia | rewrite iter_unshift_gt by lia; reflexivity].
    + apply (IHj1 (S d) Hu2).
    + apply (IHj2 (S d) Hu3).
Qed.

Lemma cidx_uses_kinds_0_subst : forall (D : JoinDomain) (j val : cidx D) c k,
  c < k ->
  cidx_uses_kinds true false false false false k j = false ->
  cidx_uses_kinds false false false false false c val = false ->
  cidx_uses_kinds false false false false false c j = false ->
  cidx_uses_kinds false false false false false c (subst_cidx k val j) = false.
Proof.
  intros D j. induction j; intros val c k Hck Hk Hval Hc; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hk as [Hk1 Hk2]; apply orb_false_iff in Hc as [Hc1 Hc2];
         rewrite (IHj1 _ _ _ Hck Hk1 Hval Hc1), (IHj2 _ _ _ Hck Hk2 Hval Hc2); reflexivity).
  - nat_bool_hyps. destruct (x =? k) eqn:Exk; nat_bool_hyps; [exact Hval |].
    destruct (x <? k) eqn:Exlk; nat_bool_hyps; cbn; repeat (rw_nat_bool; cbv iota); try reflexivity; apply Nat.eqb_neq; lia.
  - apply (IHj _ _ _ Hck Hk Hval Hc).
  - nat_bool_hyps. destruct (b <? k) eqn:Eblk; cbv iota; nat_bool_hyps; repeat (rw_nat_bool; cbv iota); try reflexivity; apply Nat.eqb_neq; lia.
  - nat_bool_hyps. destruct (p <? k) eqn:Eplk; cbv iota; nat_bool_hyps; repeat (rw_nat_bool; cbv iota); try reflexivity; apply Nat.eqb_neq; lia.
  - nat_bool_hyps. destruct (p <? k) eqn:Eplk; cbv iota; nat_bool_hyps; repeat (rw_nat_bool; cbv iota); try reflexivity; apply Nat.eqb_neq; lia.
  - apply orb_false_iff in Hk as [Hk12 Hk3]; apply orb_false_iff in Hk12 as [Hk1 Hk2].
    apply orb_false_iff in Hc as [Hc12 Hc3]; apply orb_false_iff in Hc12 as [Hc1 Hc2].
    nat_bool_hyps.
    assert (Hs : ((if s <? k then s else if s =? k then 0 else s - 1) =? c) = false) by
      (destruct (s <? k) eqn:Eslk; cbv iota; nat_bool_hyps; repeat (rw_nat_bool; cbv iota); try reflexivity; apply Nat.eqb_neq; lia).
    rewrite Hs. cbn.
    assert (Hval' : cidx_uses_kinds false false false false false (S c) (lift_cidx 0 1 val) = false).
    { unfold lift_cidx.
      assert (Hren : forall (u : cidx D) d d' rn,
        (forall y, y <> d -> rn y <> d') ->
        cidx_uses_kinds false false false false false d u = false ->
        cidx_uses_kinds false false false false false d' (ren_cidx rn u) = false).
      { clear; induction u; intros d d' rn Hrn Hu; cbn in *; try reflexivity;
          try (apply orb_false_iff in Hu as [H1 H2]; rewrite (IHu1 _ _ _ Hrn H1), (IHu2 _ _ _ Hrn H2); reflexivity);
          try (apply IHu with (d := d); assumption);
          try (nat_bool_hyps; apply Nat.eqb_neq, Hrn; exact Hu).
        apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
        rewrite (proj2 (Nat.eqb_neq _ _) (Hrn _ H1)). cbn.
        assert (Hrn' : forall y, y <> S d -> ren_shift rn y <> S d') by (intros [| y] Hy; cbn; [lia |]; pose proof (Hrn y ltac:(lia)); lia).
        rewrite (IHu1 _ _ _ Hrn' H2), (IHu2 _ _ _ Hrn' H3); reflexivity. }
      eapply Hren; [| exact Hval]. intros y Hy; unfold ren_lift; destruct (y <? 0) eqn:Ey; nat_bool_hyps; lia. }
    rewrite (IHj1 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk2 Hval' Hc2),
            (IHj2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk3 Hval' Hc3). reflexivity.
Qed.

Lemma cidx_uses_kinds_lift_j : forall (D : JoinDomain) (i : cidx D) j,
  cidx_uses_kinds false false false false false j (lift_cidx j 1 i) = false.
Proof.
  intros D i. induction i; intros j; cbn; try reflexivity;
    try (rewrite (IHi1 j), (IHi2 j); reflexivity);
    try (apply (IHi j));
    try (unfold ren_lift; destruct (Nat.ltb_spec x j); apply Nat.eqb_neq; lia);
    try (unfold ren_lift; destruct (Nat.ltb_spec b j); apply Nat.eqb_neq; lia);
    try (unfold ren_lift; destruct (Nat.ltb_spec p j); apply Nat.eqb_neq; lia).
  - assert (Hs : (ren_lift j 1 s =? j) = false) by (unfold ren_lift; destruct (Nat.ltb_spec s j); apply Nat.eqb_neq; lia).
    rewrite Hs.
    replace (ren_cidx (ren_shift (ren_lift j 1)) i1) with (lift_cidx (S j) 1 i1)
      by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (Nat.ltb_spec y j); rw_nat_bool; lia]).
    replace (ren_cidx (ren_shift (ren_lift j 1)) i2) with (lift_cidx (S j) 1 i2)
      by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (Nat.ltb_spec y j); rw_nat_bool; lia]).
    rewrite (IHi1 (S j)), (IHi2 (S j)). reflexivity.
Qed.

Lemma subst_cidx_tvar_in_cty_gen : forall (D : JoinDomain) (T U : cty D) (val : cidx D) j k,
  j <= k ->
  cty_uses_kinds true false false false false false false k U = false ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_kinds false true false false false false false j T = false ->
  subst_cidx_in_cty k val (subst_tvar_in_cty j U T) =
  subst_tvar_in_cty j (subst_cidx_in_cty k val U) (subst_cidx_in_cty (S k) (lift_cidx j 1 val) T).
Proof.
  intros D T. induction T using cty_ind_nested; intros U val j k Hjk HU Huk Hu0; cbn in *; try reflexivity;
    try (f_equal; apply IHT; assumption);
    try (apply orb_false_iff in Huk as [H1 H2]; apply orb_false_iff in Hu0 as [Hu1 Hu2];
         f_equal; [apply IHT1 | apply IHT2]; assumption).
  - apply orb_false_iff in Huk as [H1 H2]. apply orb_false_iff in Hu0 as [Hu1 Hu2].
    rewrite (IHT _ _ _ _ Hjk HU H1 Hu1). f_equal.
    assert (Hs0 : cidx_uses_kinds false false false false false j (subst_cidx (S k) (lift_cidx j 1 val) len) = false).
    { apply cidx_uses_kinds_0_subst; [lia | exact H2 | apply cidx_uses_kinds_lift_j | exact Hu2]. }
    rewrite (subst_tvar_in_cidx_as_unshift D j len Hu2), (subst_tvar_in_cidx_as_unshift D j _ Hs0).
    symmetry. apply subst_cidx_unshift_gen; assumption.
  - nat_bool_hyps. destruct (Nat.eq_dec x (S k)) as [-> | Hnek]; [exfalso; lia |].
    destruct (Nat.eq_dec x j) as [-> | Hnej].
    + repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); reflexivity.
    + destruct (le_lt_dec j x), (le_lt_dec (S k) x); try lia;
        repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - nat_bool_hyps. destruct (Nat.eq_dec b j) as [-> | Hnej]; [exfalso; lia |].
    destruct (Nat.eq_dec b (S k)) as [-> | Hnek]; [exfalso; lia |].
    destruct (le_lt_dec j b), (le_lt_dec (S k) b); try lia;
      repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - apply orb_false_iff in Huk as [H1 H2]. apply orb_false_iff in Hu0 as [Hu1 Hu2].
    f_equal; [apply IHT1; assumption |].
    pose proof (cty_uses_kinds_lift_shift D U k HU) as HU'.
    rewrite ren_lift_comm_0_1.
    rewrite (IHT2 (lift_cty 0 1 U) (lift_cidx 0 1 val) (S j) (S k) ltac:(lia) HU' H2 Hu2).
    rewrite (subst_cidx_in_cty_lift_ge D U val 0 k ltac:(lia) HU). reflexivity.
  - apply orb_false_iff in Huk as [H1 H2]. apply orb_false_iff in Hu0 as [Hu1 Hu2].
    f_equal; [apply IHT1; assumption |].
    pose proof (cty_uses_kinds_lift_shift D U k HU) as HU'.
    rewrite ren_lift_comm_0_1.
    rewrite (IHT2 (lift_cty 0 1 U) (lift_cidx 0 1 val) (S j) (S k) ltac:(lia) HU' H2 Hu2).
    rewrite (subst_cidx_in_cty_lift_ge D U val 0 k ltac:(lia) HU). reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2.
    apply orb_false_iff in Huk as [H1 Hk_r]. apply orb_false_iff in Hu0 as [Hu1 Hu_r].
    rewrite (H2 _ _ _ _ Hjk HU H1 Hu1), (IHf H3 Hk_r Hu_r). reflexivity.
  - f_equal.
    induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huk as [H1 H2]. apply orb_false_iff in Hu0 as [Hu1 Hu2].
    assert (Hs0 : cidx_uses_kinds false false false false false j (subst_cidx (S k) (lift_cidx j 1 val) idx) = false).
    { apply cidx_uses_kinds_0_subst; [lia | exact H1 | apply cidx_uses_kinds_lift_j | exact Hu1]. }
    rewrite (subst_tvar_in_cidx_as_unshift D j idx Hu1), (subst_tvar_in_cidx_as_unshift D j _ Hs0).
    f_equal; [symmetry; apply subst_cidx_unshift_gen; assumption | apply IH; assumption].
Qed.

Lemma subst_cidx_tvar_in_cty : forall (D : JoinDomain) (T U : cty D) (val : cidx D) k,
  cty_uses_kinds true false false false false false false k U = false ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_kinds false true false false false false false 0 T = false ->
  subst_cidx_in_cty k val (subst_tvar_in_cty 0 U T) =
  subst_tvar_in_cty 0 (subst_cidx_in_cty k val U) (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) T).
Proof.
  intros D T U val k HU Huk Hu0. apply subst_cidx_tvar_in_cty_gen; [lia | exact HU | exact Huk | exact Hu0].
Qed.

Lemma cidx_uses_var_lift_shift : forall (D : JoinDomain) (i : cidx D) c,
  cidx_uses_var c i = false ->
  cidx_uses_var (S c) (lift_cidx 0 1 i) = false.
Proof.
  intros D i c Hi. unfold lift_cidx.
  assert (Hren : forall (u : cidx D) d d' rn,
    (forall y, y <> d -> rn y <> d') ->
    cidx_uses_var d u = false ->
    cidx_uses_var d' (ren_cidx rn u) = false).
  { induction u; intros d d' rn Hrn Hu; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hu as [H1 H2]; rewrite (IHu1 _ _ _ Hrn H1), (IHu2 _ _ _ Hrn H2); reflexivity);
      try (apply (IHu _ _ _ Hrn Hu));
      try (nat_bool_hyps; apply Nat.eqb_neq, Hrn; exact Hu).
    apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
    rewrite (proj2 (Nat.eqb_neq _ _) (Hrn _ H1)). cbn.
    assert (Hrn' : forall y, y <> S d -> ren_shift rn y <> S d') by (intros [| y] Hy; cbn; [lia |]; pose proof (Hrn y ltac:(lia)); lia).
    rewrite (IHu1 _ _ _ Hrn' H2), (IHu2 _ _ _ Hrn' H3); reflexivity. }
  eapply Hren; [| exact Hi]. intros y Hy; unfold ren_lift; destruct (y <? 0) eqn:Ey; nat_bool_hyps; lia.
Qed.

Lemma cidx_uses_var_subst_cidx_0 : forall (D : JoinDomain) (i val : cidx D) c k,
  c < k ->
  cidx_uses_kinds true false false false false k i = false ->
  cidx_uses_var c val = false ->
  cidx_uses_var c i = false ->
  cidx_uses_var c (subst_cidx k val i) = false.
Proof.
  intros D i. induction i; intros val c k Hck Huk Hv Hi; cbn in *; try reflexivity;
    try (apply orb_false_iff in Huk as [Hk1 Hk2]; apply orb_false_iff in Hi as [H1 H2];
         rewrite (IHi1 _ _ _ Hck Hk1 Hv H1), (IHi2 _ _ _ Hck Hk2 Hv H2); reflexivity).
  - destruct (Nat.eq_dec x k) as [-> | Hne]; [rw_nat_bool; exact Hv |].
    destruct (x <? k) eqn:Exk; nat_bool_hyps; cbn; repeat (rw_nat_bool; cbv iota); try reflexivity; apply Nat.eqb_neq; lia.
  - apply (IHi _ _ _ Hck Huk Hv Hi).
  - nat_bool_hyps. destruct (b <? k) eqn:E; cbv iota; nat_bool_hyps; cbn; repeat (rw_nat_bool; cbv iota); try reflexivity; apply Nat.eqb_neq; lia.
  - nat_bool_hyps. destruct (p <? k) eqn:E; cbv iota; nat_bool_hyps; cbn; repeat (rw_nat_bool; cbv iota); try reflexivity; apply Nat.eqb_neq; lia.
  - nat_bool_hyps. destruct (p <? k) eqn:E; cbv iota; nat_bool_hyps; cbn; repeat (rw_nat_bool; cbv iota); try reflexivity; apply Nat.eqb_neq; lia.
  - apply orb_false_iff in Huk as [Hk12 Hk3]; apply orb_false_iff in Hk12 as [Hk1 Hk2].
    apply orb_false_iff in Hi as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]. nat_bool_hyps.
    assert (Hs : ((if s <? k then s else if s =? k then 0 else s - 1) =? c) = false) by
      (destruct (s <? k) eqn:E; cbv iota; nat_bool_hyps; repeat (rw_nat_bool; cbv iota); try reflexivity; apply Nat.eqb_neq; lia).
    rewrite Hs.
    pose proof (cidx_uses_var_lift_shift D val c Hv) as Hv'.
    rewrite (IHi1 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk2 Hv' H2),
            (IHi2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk3 Hv' H3). reflexivity.
Qed.

Lemma cty_uses_var_subst_cidx_0 : forall (D : JoinDomain) (T : cty D) (val : cidx D) c k,
  c < k ->
  cty_uses_kinds true false false false false false false k T = false ->
  cidx_uses_var c val = false ->
  cty_uses_var c T = false ->
  cty_uses_var c (subst_cidx_in_cty k val T) = false.
Proof.
  intros D T. induction T using cty_ind_nested; intros val c k Hck Huk Hv HT; cbn in *; try reflexivity;
    try (apply (IHT _ _ _ Hck Huk Hv HT));
    try (apply orb_false_iff in Huk as [Hk1 Hk2]; apply orb_false_iff in HT as [H1 H2];
         rewrite (IHT1 _ _ _ Hck Hk1 Hv H1), (IHT2 _ _ _ Hck Hk2 Hv H2); reflexivity).
  - apply orb_false_iff in Huk as [Hk1 Hk2]; apply orb_false_iff in HT as [H1 H2].
    rewrite (IHT _ _ _ Hck Hk1 Hv H1), (cidx_uses_var_subst_cidx_0 D len val c k Hck Hk2 Hv H2). reflexivity.
  - nat_bool_hyps. destruct (x <? k) eqn:E; cbv iota; nat_bool_hyps; repeat (rw_nat_bool; cbv iota); try reflexivity; apply Nat.eqb_neq; lia.
  - nat_bool_hyps. destruct (b <? k) eqn:E; cbv iota; nat_bool_hyps; repeat (rw_nat_bool; cbv iota); try reflexivity; apply Nat.eqb_neq; lia.
  - apply orb_false_iff in Huk as [Hk1 Hk2]; apply orb_false_iff in HT as [H1 H2].
    rewrite (IHT1 _ _ _ Hck Hk1 Hv H1).
    pose proof (cidx_uses_var_lift_shift D val c Hv) as Hv'.
    rewrite (IHT2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk2 Hv' H2). reflexivity.
  - apply orb_false_iff in Huk as [Hk1 Hk2]; apply orb_false_iff in HT as [H1 H2].
    rewrite (IHT1 _ _ _ Hck Hk1 Hv H1).
    pose proof (cidx_uses_var_lift_shift D val c Hv) as Hv'.
    rewrite (IHT2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk2 Hv' H2). reflexivity.
  - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2.
    apply orb_false_iff in Huk as [Hk1 Hk_r]; apply orb_false_iff in HT as [H1 H3_r].
    rewrite (H2 _ _ _ Hck Hk1 Hv H1), (IHf H3 Hk_r H3_r). reflexivity.
  - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huk as [Hk1 Hk2]; apply orb_false_iff in HT as [H1 H2].
    rewrite (cidx_uses_var_subst_cidx_0 D idx val c k Hck Hk1 Hv H1), (IH Hk2 H2). reflexivity.
Qed.

Lemma lift_cidx_uses_var_0 : forall (D : JoinDomain) (v : cidx D),
  cidx_uses_var 0 (lift_cidx 0 1 v) = false.
Proof.
  intros D v.
  assert (Hgen : forall (i : cidx D) c, cidx_uses_var c (lift_cidx c 1 i) = false).
  { induction i; intros c; cbn; try reflexivity;
      try (rewrite IHi1, IHi2; reflexivity);
      try (apply IHi);
      try (unfold ren_lift; destruct (Nat.ltb_spec x c); apply Nat.eqb_neq; lia);
      try (unfold ren_lift; destruct (Nat.ltb_spec b c); apply Nat.eqb_neq; lia);
      try (unfold ren_lift; destruct (Nat.ltb_spec p c); apply Nat.eqb_neq; lia).
    - assert (Hs : (ren_lift c 1 s =? c) = false) by (unfold ren_lift; destruct (Nat.ltb_spec s c); apply Nat.eqb_neq; lia).
      rewrite Hs.
      replace (ren_cidx (ren_shift (ren_lift c 1)) i1) with (lift_cidx (S c) 1 i1)
        by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (Nat.ltb_spec y c); rw_nat_bool; lia]).
      replace (ren_cidx (ren_shift (ren_lift c 1)) i2) with (lift_cidx (S c) 1 i2)
        by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (Nat.ltb_spec y c); rw_nat_bool; lia]).
      rewrite (IHi1 (S c)), (IHi2 (S c)). reflexivity. }
  apply Hgen.
Qed.

(* Environment and Term Substitution for Dependent Nat Index *)

Fixpoint subst_cidx_cenv {D : JoinDomain} (idx : cidx D) (z : list (grade D)) (env_a : cenv D) : cenv D :=
  match env_a with
  | [] => []
  | e :: rest =>
      {| cbinder := cbinder e;
         cannotation := subst_cidx_in_cty (length rest) (lift_cidx 0 (length rest) idx) (cannotation e);
         ctype_uses := vec_subst (length rest) z (ctype_uses e) |} :: subst_cidx_cenv idx z rest
  end.

Lemma subst_cidx_cenv_length : forall (D : JoinDomain) (idx : cidx D) z env_a,
  length (subst_cidx_cenv idx z env_a) = length env_a.
Proof.
  intros D idx z env_a. induction env_a as [| e rest IH]; cbn; [reflexivity | congruence].
Qed.

Lemma subst_cidx_cenv_nth_error : forall (D : JoinDomain) (idx : cidx D) z env_a x e,
  nth_error env_a x = Some e ->
  nth_error (subst_cidx_cenv idx z env_a) x =
  Some {| cbinder := cbinder e;
          cannotation := subst_cidx_in_cty (length env_a - S x) (lift_cidx 0 (length env_a - S x) idx) (cannotation e);
          ctype_uses := vec_subst (length env_a - S x) z (ctype_uses e) |}.
Proof.
  intros D idx z env_a. induction env_a as [| eh rest IH]; intros x e Hlk; cbn in *;
    [destruct x; discriminate |].
  destruct x as [| x']; cbn in *.
  - inversion Hlk; subst; rewrite Nat.sub_0_r; reflexivity.
  - apply IH; exact Hlk.
Qed.

Fixpoint subst_cidx_in_cterm {D : JoinDomain} (k : nat) (val : cidx D) (t : cterm D) : cterm D :=
  match t with
  | CVar x =>
      if x =? k then CNatVal val
      else if x <? k then CVar x
      else CVar (x - 1)
  | CNatVal i => CNatVal (subst_cidx k val i)
  | CBoolVal b => CBoolVal b
  | CTypeVal T => CTypeVal (subst_cidx_in_cty k val T)
  | CLam x s r dom body =>
      CLam x s r (subst_cidx_in_cty k val dom) (subst_cidx_in_cterm (S k) (lift_cidx 0 1 val) body)
  | CApp fn arg => CApp (subst_cidx_in_cterm k val fn) (subst_cidx_in_cterm k val arg)
  | CLet x s r ann rhs body =>
      CLet x s r (subst_cidx_in_cty k val ann)
        (subst_cidx_in_cterm k val rhs) (subst_cidx_in_cterm (S k) (lift_cidx 0 1 val) body)
  | CPair x r fst_ty snd_ty fst_val snd_val =>
      CPair x r (subst_cidx_in_cty k val fst_ty) (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) snd_ty)
        (subst_cidx_in_cterm k val fst_val) (subst_cidx_in_cterm k val snd_val)
  | CLetPair x y s kappa mot pr body =>
      CLetPair x y s kappa (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) mot)
        (subst_cidx_in_cterm k val pr) (subst_cidx_in_cterm (S (S k)) (lift_cidx 0 2 val) body)
  | CPromote q v => CPromote q (subst_cidx_in_cterm k val v)
  | CLetBox x kappa mot bx body =>
      CLetBox x kappa (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) mot)
        (subst_cidx_in_cterm k val bx) (subst_cidx_in_cterm (S k) (lift_cidx 0 1 val) body)
  | CInl rt v => CInl (subst_cidx_in_cty k val rt) (subst_cidx_in_cterm k val v)
  | CInr lt v => CInr (subst_cidx_in_cty k val lt) (subst_cidx_in_cterm k val v)
  | CMatchSum x y s kappa mot scrut lb rb =>
      CMatchSum x y s kappa (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) mot)
        (subst_cidx_in_cterm k val scrut)
        (subst_cidx_in_cterm (S k) (lift_cidx 0 1 val) lb)
        (subst_cidx_in_cterm (S k) (lift_cidx 0 1 val) rb)
  | CIf c th el =>
      CIf (subst_cidx_in_cterm k val c) (subst_cidx_in_cterm k val th) (subst_cidx_in_cterm k val el)
  | CRecordMk id fields =>
      CRecordMk id (map (fun '(fn, fg, ft, fv) =>
        (fn, fg, subst_cidx_in_cty k val ft, subst_cidx_in_cterm k val fv)) fields)
  | CMatchRecord id s mot scrut bs body =>
      CMatchRecord id s (subst_cidx_in_cty k val mot) (subst_cidx_in_cterm k val scrut) bs
        (subst_cidx_in_cterm (length bs + k) (lift_cidx 0 (length bs) val) body)
  | CSubgrade target body => CSubgrade (subst_cidx_in_cty k val target) (subst_cidx_in_cterm k val body)
  | CFix xn xr sr mot scrut base step =>
      CFix xn xr sr (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) mot)
        (subst_cidx_in_cterm k val scrut)
        (subst_cidx_in_cterm k val base)
        (subst_cidx_in_cterm (S (S k)) (lift_cidx 0 2 val) step)
  end.

Lemma ren_plus_1_as_lift : forall (D : JoinDomain) (T : cty D),
  ren_cty S T = lift_cty 0 1 T.
Proof.
  intros D T. unfold lift_cty. apply ren_cty_ext; intro y; unfold ren_lift; destruct (y <? 0) eqn:Ey; nat_bool_hyps; lia.
Qed.

Lemma ren_plus_1_cidx_as_lift : forall (D : JoinDomain) (i : cidx D),
  ren_cidx S i = lift_cidx 0 1 i.
Proof.
  intros D i. unfold lift_cidx. apply ren_cidx_ext; intro y; unfold ren_lift; destruct (y <? 0) eqn:Ey; nat_bool_hyps; lia.
Qed.

Lemma cidx_uses_kinds_erase_hints : forall (D : JoinDomain) idx tvar tunbox unbox fst snd scase k (T : cty D),
  cty_uses_kinds idx tvar tunbox unbox fst snd scase k (erase_hints T) =
  cty_uses_kinds idx tvar tunbox unbox fst snd scase k T.
Proof.
  intros D idx tvar tunbox unbox fst snd scase k T. revert k.
  induction T using cty_ind_nested; intro k; cbn; try reflexivity;
    try (apply IHT); try (rewrite IHT1, IHT2; reflexivity).
  - rewrite IHT. reflexivity.
  - induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
    inversion H; subst; cbn in H2. rewrite H2, (IHf H3). reflexivity.
Qed.

Lemma cty_uses_kinds_alpha : forall (D : JoinDomain) idx tvar tunbox unbox fst snd scase k (T1 T2 : cty D),
  cty_alpha_eq T1 T2 ->
  cty_uses_kinds idx tvar tunbox unbox fst snd scase k T1 =
  cty_uses_kinds idx tvar tunbox unbox fst snd scase k T2.
Proof.
  intros D idx tvar tunbox unbox fst snd scase k T1 T2 Ha.
  rewrite <- (cidx_uses_kinds_erase_hints D _ _ _ _ _ _ _ k T1).
  rewrite <- (cidx_uses_kinds_erase_hints D _ _ _ _ _ _ _ k T2).
  unfold cty_alpha_eq in Ha; rewrite Ha; reflexivity.
Qed.

Lemma cty_uses_kinds_ren_plus : forall (D : JoinDomain) (T : cty D) d k,
  cty_uses_kinds true false false false false false false k T = false ->
  cty_uses_kinds true false false false false false false (d + k) (ren_cty (plus d) T) = false.
Proof.
  intros D T d k Hu. eapply cty_uses_kinds_ren_gen; [| exact Hu].
  intros x Hne. lia.
Qed.

Lemma cidx_uses_kinds_ren_gt_gen : forall (D : JoinDomain) (j : cidx D) rn k,
  (forall x, rn x <> k) ->
  cidx_uses_kinds true false false false false k (ren_cidx rn j) = false.
Proof.
  intros D j. induction j; intros rn k Hr; cbn; try reflexivity;
    try (rewrite (IHj1 _ _ Hr), (IHj2 _ _ Hr); reflexivity);
    try (apply IHj; exact Hr).
  - apply Nat.eqb_neq; apply Hr.
  - apply Nat.eqb_neq; apply Hr.
  - apply Nat.eqb_neq; apply Hr.
  - assert (Hs : (rn s =? k) = false) by (apply Nat.eqb_neq, Hr).
    rewrite Hs; cbn.
    rewrite (IHj1 (ren_shift rn) (S k)), (IHj2 (ren_shift rn) (S k));
      [reflexivity | intros [| y]; cbn; [lia | pose proof (Hr y); lia]
                   | intros [| y]; cbn; [lia | pose proof (Hr y); lia]].
Qed.

Lemma cty_uses_kinds_ren_gt : forall (D : JoinDomain) (T : cty D) d k,
  k < d ->
  cty_uses_kinds true false false false false false false k (ren_cty (plus d) T) = false.
Proof.
  intros D T.
  assert (Hgen : forall (T0 : cty D) rn k,
    (forall x, rn x <> k) ->
    cty_uses_kinds true false false false false false false k (ren_cty rn T0) = false).
  { clear T. intros T0. induction T0 using cty_ind_nested; intros rn k Hr; cbn; try reflexivity;
      try (apply IHT0; exact Hr);
      try (rewrite (IHT0_1 _ _ Hr), (IHT0_2 _ _ Hr); reflexivity).
    - rewrite (IHT0 _ _ Hr), (cidx_uses_kinds_ren_gt_gen D len rn k Hr). reflexivity.
    - apply Nat.eqb_neq; apply Hr.
    - apply Nat.eqb_neq; apply Hr.
    - rewrite (IHT0_1 _ _ Hr), (IHT0_2 (ren_shift rn) (S k)); [reflexivity | intros [| y]; cbn; [lia | pose proof (Hr y); lia]].
    - rewrite (IHT0_1 _ _ Hr), (IHT0_2 (ren_shift rn) (S k)); [reflexivity | intros [| y]; cbn; [lia | pose proof (Hr y); lia]].
    - induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
      inversion H; subst; cbn in H2. rewrite (H2 _ _ Hr), (IHf H3). reflexivity.
    - induction indices as [| idx rest IH]; cbn; [reflexivity |].
      rewrite (cidx_uses_kinds_ren_gt_gen D idx rn k Hr), IH. reflexivity. }
  intros d k Hkd. apply Hgen. intro x; lia.
Qed.

Definition cenv_nat_safe {D : JoinDomain} (env_a : cenv D) (k : nat) : Prop :=
  forall x e, x < length env_a -> clookup env_a x = Some e ->
    cty_uses_kinds true false false false false false false (k - S x) (cannotation e) = false.

Lemma cenv_nat_safe_cons : forall (D : JoinDomain) e0 (env_a : cenv D),
  cty_uses_kinds true false false false false false false (length env_a) (cannotation e0) = false ->
  cenv_nat_safe env_a (length env_a) ->
  cenv_nat_safe (e0 :: env_a) (S (length env_a)).
Proof.
  intros D e0 env_a He0 Hsafe [| x'] e Hlt Hl; cbn in *.
  - inversion Hl; subst. rewrite Nat.sub_0_r. exact He0.
  - apply (Hsafe x' e ltac:(lia) Hl).
Qed.

Lemma subst_cidx_lookup_lt : forall (D : JoinDomain) (idx : cidx D) z env_a (b : cbinding D) env_b x e,
  x < length env_a ->
  cenv_nat_safe env_a (length env_a) ->
  clookup (env_a ++ b :: env_b) x = Some e ->
  exists e',
    clookup (subst_cidx_cenv idx z env_a ++ env_b) x = Some e' /\
    ren_cty (plus (S x)) (cannotation e') =
      subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) (ren_cty (plus (S x)) (cannotation e)) /\
    vec_zero (S x) ++ ctype_uses e' = vec_subst (length env_a) z (vec_zero (S x) ++ ctype_uses e) /\
    skipn (S x) (subst_cidx_cenv idx z env_a ++ env_b) =
      subst_cidx_cenv idx z (skipn (S x) env_a) ++ env_b /\
    skipn (S x) (env_a ++ b :: env_b) = skipn (S x) env_a ++ b :: env_b.
Proof.
  intros D idx z env_a. induction env_a as [| e0 rest IH]; intros b env_b [| x'] e Hlt Hsafe Hl; cbn in *; try lia.
  - inversion Hl; subst; cbn.
    exists {| cbinder := cbinder e;
              cannotation := subst_cidx_in_cty (length rest) (lift_cidx 0 (length rest) idx) (cannotation e);
              ctype_uses := vec_subst (length rest) z (ctype_uses e) |}.
    repeat split; try reflexivity.
    cbn [cannotation].
    pose proof (Hsafe 0 e ltac:(cbn; lia) eq_refl) as He_safe.
    cbn [length] in He_safe. replace (S (length rest) - 1) with (length rest) in He_safe by lia.
    rewrite ren_plus_1_as_lift, <- (subst_cidx_in_cty_lift_ge D (cannotation e) (lift_cidx 0 (length rest) idx) 0 (length rest) ltac:(lia) He_safe).
    rewrite lift_cidx_add, <- ren_plus_1_as_lift. reflexivity.
  - assert (Hsafe_r : cenv_nat_safe rest (length rest)).
    { intros y ey Hy Hly. exact (Hsafe (S y) ey ltac:(cbn; lia) Hly). }
    destruct (IH b env_b x' e ltac:(lia) Hsafe_r Hl) as [e' [Hl' [Heq [Hvec [Hsk1 Hsk2]]]]].
    exists e'. repeat split; [exact Hl' | | | exact Hsk1 | exact Hsk2].
    + assert (He_safe : cty_uses_kinds true false false false false false false (length rest - S x') (cannotation e) = false).
      { apply (Hsafe (S x') e ltac:(cbn; lia)).
        clear -Hlt Hl. unfold clookup in *. rewrite nth_error_app1 in Hl by lia. exact Hl. }
      assert (He_safe_ren : cty_uses_kinds true false false false false false false (length rest) (ren_cty (fun m => S (x' + m)) (cannotation e)) = false).
      { replace (length rest) with (S x' + (length rest - S x')) by lia.
        apply cty_uses_kinds_ren_plus; exact He_safe. }
      transitivity (ren_cty S (ren_cty (fun m => S (x' + m)) (cannotation e')));
        [rewrite ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity
        |rewrite Heq, !ren_plus_1_as_lift, <- (subst_cidx_in_cty_lift_ge D _ _ 0 (length rest) ltac:(lia) He_safe_ren), lift_cidx_add;
         cbn [Nat.add]; rewrite <- ren_plus_1_as_lift, ren_cty_comp; f_equal; apply ren_cty_ext; intro y; cbn; reflexivity].
    + cbn [vec_zero vec_subst repeat app]; f_equal; exact Hvec.
Qed.

Lemma subst_cidx_ren_skip_gen : forall (D : JoinDomain) (i val : cidx D) k r1 r2,
  (forall x, (r1 x < k /\ r2 x = r1 x) \/ (r1 x > k /\ r2 x = r1 x - 1)) ->
  subst_cidx k val (ren_cidx r1 i) = ren_cidx r2 i.
Proof.
  intros D i. induction i; intros val k r1 r2 Hr; cbn; try reflexivity;
    try (rewrite (IHi1 _ _ _ _ Hr), (IHi2 _ _ _ _ Hr); reflexivity).
  - destruct (Hr x) as [[H1 H2] | [H1 H2]]; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - rewrite (IHi _ _ _ _ Hr). reflexivity.
  - destruct (Hr b) as [[H1 H2] | [H1 H2]]; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - destruct (Hr p) as [[H1 H2] | [H1 H2]]; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - destruct (Hr p) as [[H1 H2] | [H1 H2]]; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - f_equal.
    + destruct (Hr s) as [[H1 H2] | [H1 H2]]; repeat (rw_nat_bool; cbv iota); lia.
    + apply (IHi1 (lift_cidx 0 1 val) (S k)). intros [| y]; cbn; [left; lia | destruct (Hr y) as [[H1 H2] | [H1 H2]]; [left; lia | right; lia]].
    + apply (IHi2 (lift_cidx 0 1 val) (S k)). intros [| y]; cbn; [left; lia | destruct (Hr y) as [[H1 H2] | [H1 H2]]; [left; lia | right; lia]].
Qed.

Lemma subst_cidx_in_cty_ren_skip_gen : forall (D : JoinDomain) (T : cty D) (val : cidx D) k r1 r2,
  (forall x, (r1 x < k /\ r2 x = r1 x) \/ (r1 x > k /\ r2 x = r1 x - 1)) ->
  subst_cidx_in_cty k val (ren_cty r1 T) = ren_cty r2 T.
Proof.
  intros D T. induction T using cty_ind_nested; intros val k r1 r2 Hr; cbn; try reflexivity;
    try (f_equal; apply IHT; exact Hr);
    try (f_equal; [apply IHT1 | apply IHT2]; exact Hr).
  - f_equal; [apply IHT; exact Hr | apply subst_cidx_ren_skip_gen; exact Hr].
  - destruct (Hr x) as [[H1 H2] | [H1 H2]]; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - destruct (Hr b) as [[H1 H2] | [H1 H2]]; repeat (rw_nat_bool; cbv iota); f_equal; lia.
  - f_equal; [apply IHT1; exact Hr |].
    apply (IHT2 (lift_cidx 0 1 val) (S k)). intros [| y]; cbn; [left; lia | destruct (Hr y) as [[H1 H2] | [H1 H2]]; [left; lia | right; lia]].
  - f_equal; [apply IHT1; exact Hr |].
    apply (IHT2 (lift_cidx 0 1 val) (S k)). intros [| y]; cbn; [left; lia | destruct (Hr y) as [[H1 H2] | [H1 H2]]; [left; lia | right; lia]].
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
    inversion H; subst; cbn in H2. rewrite (H2 _ _ _ _ Hr), (IHf H3). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn; [reflexivity |].
    f_equal; [apply subst_cidx_ren_skip_gen; exact Hr | exact IH].
Qed.

Lemma vec_add_zero_len_le : forall (D : JoinDomain) (u : list (grade D)) n,
  length u = n ->
  vec_add u (vec_zero n) = u.
Proof.
  intros D u n <-. apply vec_add_zero_r.
Qed.

Lemma subst_cidx_lookup_gt : forall (D : JoinDomain) (idx : cidx D) z env_a (b : cbinding D) env_b x e,
  x > length env_a ->
  length z = length env_b ->
  length (vec_zero (S x) ++ ctype_uses e) = S (length env_a + length env_b) ->
  clookup (env_a ++ b :: env_b) x = Some e ->
  exists e',
    clookup (subst_cidx_cenv idx z env_a ++ env_b) (x - 1) = Some e' /\
    ren_cty (plus (S (x - 1))) (cannotation e') =
      subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) (ren_cty (plus (S x)) (cannotation e)) /\
    vec_zero (S (x - 1)) ++ ctype_uses e' = vec_subst (length env_a) z (vec_zero (S x) ++ ctype_uses e) /\
    skipn (S (x - 1)) (subst_cidx_cenv idx z env_a ++ env_b) = skipn (S x) (env_a ++ b :: env_b).
Proof.
  intros D idx z env_a b env_b x e Hgt Hz Hlen Hl.
  exists e.
  assert (Hl_b : clookup env_b (x - S (length env_a)) = Some e).
  { unfold clookup in *. rewrite nth_error_app2 in Hl by lia.
    destruct (x - length env_a) as [| k'] eqn:Ed; [lia |].
    cbn in Hl. replace (x - S (length env_a)) with k' by lia. exact Hl. }
  repeat split.
  - unfold clookup. rewrite nth_error_app2; [| rewrite subst_cidx_cenv_length; lia].
    rewrite subst_cidx_cenv_length. replace (x - 1 - length env_a) with (x - S (length env_a)) by lia. exact Hl_b.
  - symmetry. apply subst_cidx_in_cty_ren_skip_gen. intro y. right; lia.
  - clear Hl Hl_b. induction env_a as [| e0 rest IH] in x, Hgt, Hlen |- *.
    + destruct x as [| x']; [lia |].
      replace (S x' - 1) with x' by lia.
      change (vec_zero (S (S x'))) with (@zero D :: vec_zero (S x')).
      cbn [length app vec_subst]. rewrite vec_scale_zero, Hz.
      unfold vec_zero in Hlen. rewrite length_app, repeat_length in Hlen.
      symmetry. apply vec_add_zero_len_le. unfold vec_zero; rewrite length_app, repeat_length; cbn in Hlen; lia.
    + destruct x as [| x']; [lia |].
      cbn [length subst_cidx_cenv] in *.
      replace (S x' - 1) with (S (x' - 1)) by lia.
      cbn [app vec_zero vec_subst repeat]. f_equal.
      apply IH; [lia | unfold vec_zero in *; rewrite length_app, repeat_length in *; lia].
  - rewrite !skipn_app, !subst_cidx_cenv_length.
    rewrite (skipn_all2 (subst_cidx_cenv idx z env_a)) by (rewrite subst_cidx_cenv_length; lia).
    rewrite (skipn_all2 env_a) by lia.
    cbn [app]. replace (S (x - 1) - length env_a) with (S x - S (length env_a)) by lia.
    destruct (S x - length env_a) as [| m] eqn:Em; [lia |].
    cbn [skipn]. replace (S x - S (length env_a)) with m by lia. reflexivity.
Qed.

(* Clean helper for lifting env_b demands to env_a' ++ env_b *)

Lemma weaken_cidx_demand_app_left : forall (D : JoinDomain) env_b (i : cidx D) z,
  CIdxDemand env_b i z ->
  forall env_a',
  exists z', CIdxDemand (env_a' ++ env_b) (lift_cidx 0 (length env_a') i) z' /\
             branch_rel z' (vec_zero (length env_a') ++ z).
Proof.
  intros D env_b i z Hi env_a'.
  induction env_a' as [| e0 rest [z' [Hz' Hbr]]].
  - cbn. replace (lift_cidx 0 0 i) with i by (unfold lift_cidx; symmetry; transitivity (ren_cidx (fun x => x) i); [apply ren_cidx_ext; intro x; unfold ren_lift; destruct (x <? 0) eqn:Ex; nat_bool_hyps; lia | apply ren_cidx_id]).
    exists z; split; [exact Hi | apply branch_rel_refl].
  - cbn [app length]. rewrite <- lift_cidx_add with (a := 1) (b := length rest).
    rewrite lift_cidx_as_weaken. change (e0 :: rest ++ env_b) with (weaken_cenv e0 [] (rest ++ env_b)).
    destruct (grade_join D) as [j |] eqn:Hj.
    + destruct (weaken_cidx_demand_join D j e0 [] (rest ++ env_b) _ z' Hj Hz') as [z'' [Hz'' Hallow]].
      exists z''. split; [exact Hz'' |].
      unfold branch_rel in *. rewrite Hj in *.
      eapply vec_allows_trans; [exact Hallow |].
      cbn. constructor; [apply allows_refl | exact Hbr].
    + exists (zero :: z'). split.
      * replace (zero :: z') with (vec_insert_zero 0 z') by reflexivity.
        eapply ren_cidx_demand; [exact (re_type (weaken_RenEnv D e0 [] (rest ++ env_b) ltac:(intros j0 Hj0; rewrite Hj in Hj0; discriminate))) | exact Hz'].
      * unfold branch_rel in *. rewrite Hj in *. subst z'. reflexivity.
Qed.

Lemma weaken_ctype_demand_app_left : forall (D : JoinDomain) env_b (T : cty D) z,
  CTypeDemand env_b T z ->
  forall env_a',
  exists z', CTypeDemand (env_a' ++ env_b) (lift_cty 0 (length env_a') T) z' /\
             branch_rel z' (vec_zero (length env_a') ++ z).
Proof.
  intros D env_b T z HT env_a'.
  induction env_a' as [| e0 rest [z' [Hz' Hbr]]].
  - cbn. replace (lift_cty 0 0 T) with T by (unfold lift_cty; symmetry; transitivity (ren_cty (fun x => x) T); [apply ren_cty_ext; intro x; unfold ren_lift; destruct (x <? 0) eqn:Ex; nat_bool_hyps; lia | apply ren_cty_id]).
    exists z; split; [exact HT | apply branch_rel_refl].
  - cbn [app length]. rewrite <- lift_cty_add with (a := 1) (b := length rest).
    rewrite lift_as_weaken_rho. change (e0 :: rest ++ env_b) with (weaken_cenv e0 [] (rest ++ env_b)).
    destruct (grade_join D) as [j |] eqn:Hj.
    + destruct (weaken_ctype_demand_join D j e0 [] (rest ++ env_b) _ z' Hj Hz') as [z'' [Hz'' Hallow]].
      exists z''. split; [exact Hz'' |].
      unfold branch_rel in *. rewrite Hj in *.
      eapply vec_allows_trans; [exact Hallow |].
      cbn. constructor; [apply allows_refl | exact Hbr].
    + exists (zero :: z'). split.
      * replace (zero :: z') with (vec_insert_zero 0 z') by reflexivity.
        eapply ren_ctype_demand; [exact (re_type (weaken_RenEnv D e0 [] (rest ++ env_b) ltac:(intros j0 Hj0; rewrite Hj in Hj0; discriminate))) | exact Hz'].
      * unfold branch_rel in *. rewrite Hj in *. subst z'. reflexivity.
Qed.

Lemma ren_cuniverse_level_gen : forall (D : JoinDomain) (env1 env2 : cenv D) rho T lvl,
  (forall x e, clookup env1 x = Some e ->
     exists e', clookup env2 (rho x) = Some e' /\
       (forall lvl0, cty_alpha_eq (cannotation e) (CUniv lvl0) -> cty_alpha_eq (cannotation e') (CUniv lvl0)) /\
       (forall q0 lvl0, cty_alpha_eq (cannotation e) (CBox q0 (CUniv lvl0)) -> cty_alpha_eq (cannotation e') (CBox q0 (CUniv lvl0)))) ->
  CUniverseLevel env1 T lvl ->
  CUniverseLevel env2 (ren_cty rho T) lvl.
Proof.
  intros D env1 env2 rho T lvl Hlk H. revert env2 rho Hlk.
  induction H using CUniverseLevel_ind_mut with
    (P := fun env1 T lvl _ => forall env2 rho,
      (forall x e, clookup env1 x = Some e ->
         exists e', clookup env2 (rho x) = Some e' /\
           (forall lvl0, cty_alpha_eq (cannotation e) (CUniv lvl0) -> cty_alpha_eq (cannotation e') (CUniv lvl0)) /\
           (forall q0 lvl0, cty_alpha_eq (cannotation e) (CBox q0 (CUniv lvl0)) -> cty_alpha_eq (cannotation e') (CBox q0 (CUniv lvl0)))) ->
      CUniverseLevel env2 (ren_cty rho T) lvl)
    (P0 := fun env1 fs lvl _ => forall env2 rho,
      (forall x e, clookup env1 x = Some e ->
         exists e', clookup env2 (rho x) = Some e' /\
           (forall lvl0, cty_alpha_eq (cannotation e) (CUniv lvl0) -> cty_alpha_eq (cannotation e') (CUniv lvl0)) /\
           (forall q0 lvl0, cty_alpha_eq (cannotation e) (CBox q0 (CUniv lvl0)) -> cty_alpha_eq (cannotation e') (CBox q0 (CUniv lvl0)))) ->
      CRecordFieldLevel env2 (map (fun '(fn, fg, ft) => (fn, fg, ren_cty rho ft)) fs) lvl);
    intros env2 rho Hlk; cbn; try (constructor; eauto; fail).
  - match goal with
    | Hc : clookup _ _ = Some _, Ha : cty_alpha_eq _ (CUniv _) |- _ =>
        destruct (Hlk _ _ Hc) as [e' [Hl' [Hu _]]]; eapply CLevelTVar; [exact Hl' | exact (Hu _ Ha)]
    end.
  - match goal with
    | Hc : clookup _ _ = Some _, Ha : cty_alpha_eq _ (CBox _ (CUniv _)) |- _ =>
        destruct (Hlk _ _ Hc) as [e' [Hl' [_ Hb]]]; eapply CLevelTUnbox; [exact Hl' | exact (Hb _ _ Ha)]
    end.
  - econstructor; [apply IHCUniverseLevel1; exact Hlk |].
    apply IHCUniverseLevel2. intros [| x'] e0 Hl0; cbn in *.
    + inversion Hl0; subst. eexists; split; [reflexivity |].
      split; [intros lvl0 Ha; cbn [cannotation] in *; unfold cty_alpha_eq in *; rewrite erase_hints_ren, Ha; reflexivity
             |intros q0 lvl0 Ha; cbn [cannotation] in *; unfold cty_alpha_eq in *; rewrite erase_hints_ren, Ha; reflexivity].
    + destruct (Hlk x' e0 Hl0) as [e' [Hl' Hrest]]. exists e'; split; [exact Hl' | exact Hrest].
  - econstructor; [apply IHCUniverseLevel1; exact Hlk |].
    apply IHCUniverseLevel2. intros [| x'] e0 Hl0; cbn in *.
    + inversion Hl0; subst. eexists; split; [reflexivity |].
      split; [intros lvl0 Ha; cbn [cannotation] in *; unfold cty_alpha_eq in *; rewrite erase_hints_ren, Ha; reflexivity
             |intros q0 lvl0 Ha; cbn [cannotation] in *; unfold cty_alpha_eq in *; rewrite erase_hints_ren, Ha; reflexivity].
    + destruct (Hlk x' e0 Hl0) as [e' [Hl' Hrest]]. exists e'; split; [exact Hl' | exact Hrest].
Qed.

Lemma weaken_cuniverse_level_app_left : forall (D : JoinDomain) env_b (T : cty D) lvl,
  CUniverseLevel env_b T lvl ->
  forall env_a',
  CUniverseLevel (env_a' ++ env_b) (lift_cty 0 (length env_a') T) lvl.
Proof.
  intros D env_b T lvl HT env_a'.
  replace (lift_cty 0 (length env_a') T) with (ren_cty (plus (length env_a')) T)
    by (unfold lift_cty; apply ren_cty_ext; intro y; unfold ren_lift; destruct (y <? 0) eqn:Ey; nat_bool_hyps; lia).
  eapply ren_cuniverse_level_gen; [| exact HT].
  intros x e Hl. exists e; repeat split; auto.
  unfold clookup in *. rewrite nth_error_app2 by lia.
  replace (length env_a' + x - length env_a') with x by lia. exact Hl.
Qed.

Lemma subst_cidx_lookup_lt_ann_raw : forall (D : JoinDomain) (idx : cidx D) z env_a (b : cbinding D) env_b x e,
  x < length env_a ->
  clookup (env_a ++ b :: env_b) x = Some e ->
  exists e',
    clookup (subst_cidx_cenv idx z env_a ++ env_b) x = Some e' /\
    cannotation e' =
      subst_cidx_in_cty (length env_a - S x) (lift_cidx 0 (length env_a - S x) idx) (cannotation e) /\
    vec_zero (S x) ++ ctype_uses e' = vec_subst (length env_a) z (vec_zero (S x) ++ ctype_uses e) /\
    skipn (S x) (subst_cidx_cenv idx z env_a ++ env_b) =
      subst_cidx_cenv idx z (skipn (S x) env_a) ++ env_b /\
    skipn (S x) (env_a ++ b :: env_b) = skipn (S x) env_a ++ b :: env_b.
Proof.
  intros D idx z env_a. induction env_a as [| e0 rest IH]; intros b env_b [| x'] e Hlt Hl; cbn in *; try lia.
  - inversion Hl; subst; cbn.
    exists {| cbinder := cbinder e;
              cannotation := subst_cidx_in_cty (length rest) (lift_cidx 0 (length rest) idx) (cannotation e);
              ctype_uses := vec_subst (length rest) z (ctype_uses e) |}.
    repeat split; try reflexivity. cbn [cannotation]. replace (length rest - 0) with (length rest) by lia. reflexivity.
  - destruct (IH b env_b x' e ltac:(lia) Hl) as [e' [Hl' [Heq [Hvec [Hsk1 Hsk2]]]]].
    exists e'. repeat split; [exact Hl' | exact Heq | | exact Hsk1 | exact Hsk2].
    cbn [vec_zero vec_subst repeat app]; f_equal; exact Hvec.
Qed.

Lemma subst_cidx_lookup_gt_ann : forall (D : JoinDomain) (idx : cidx D) z env_a (b : cbinding D) env_b x e,
  x > length env_a ->
  clookup (env_a ++ b :: env_b) x = Some e ->
  exists e',
    clookup (subst_cidx_cenv idx z env_a ++ env_b) (x - 1) = Some e' /\
    cannotation e' = cannotation e /\
    ren_cty (plus (S (x - 1))) (cannotation e') =
      subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) (ren_cty (plus (S x)) (cannotation e)) /\
    skipn (S (x - 1)) (subst_cidx_cenv idx z env_a ++ env_b) = skipn (S x) (env_a ++ b :: env_b).
Proof.
  intros D idx z env_a b env_b x e Hgt Hl.
  exists e.
  assert (Hl_b : clookup env_b (x - S (length env_a)) = Some e).
  { unfold clookup in *. rewrite nth_error_app2 in Hl by lia.
    destruct (x - length env_a) as [| k'] eqn:Ed; [lia |].
    cbn in Hl. replace (x - S (length env_a)) with k' by lia. exact Hl. }
  repeat split.
  - unfold clookup. rewrite nth_error_app2; [| rewrite subst_cidx_cenv_length; lia].
    rewrite subst_cidx_cenv_length. replace (x - 1 - length env_a) with (x - S (length env_a)) by lia. exact Hl_b.
  - symmetry. apply subst_cidx_in_cty_ren_skip_gen. intro y. right; lia.
  - rewrite !skipn_app, !subst_cidx_cenv_length.
    rewrite (skipn_all2 (subst_cidx_cenv idx z env_a)) by (rewrite subst_cidx_cenv_length; lia).
    rewrite (skipn_all2 env_a) by lia.
    cbn [app]. replace (S (x - 1) - length env_a) with (S x - S (length env_a)) by lia.
    destruct (S x - length env_a) as [| m] eqn:Em; [lia |].
    cbn [skipn]. replace (S x - S (length env_a)) with m by lia. reflexivity.
Qed.

Lemma subst_cidx_demand : forall (D : JoinDomain) (idx : cidx D) z env_a (b : cbinding D) env_b i d,
  cannotation b = CNat ->
  cenv_nat_safe env_a (length env_a) ->
  CIdxDemand env_b idx z ->
  CIdxDemand (env_a ++ b :: env_b) i d ->
  exists d',
    CIdxDemand (subst_cidx_cenv idx z env_a ++ env_b) (subst_cidx (length env_a) (lift_cidx 0 (length env_a) idx) i) d' /\
    branch_rel d' (vec_subst (length env_a) z d).
Proof.
  intros D idx z env_a b env_b i d Hb Hsafe Hidx H.
  remember (env_a ++ b :: env_b) as env1 eqn:Henv1.
  revert env_a Henv1 Hsafe.
  induction H; intros env_a Henv1 Hsafe; subst env; cbn.
  - destruct (lt_eq_lt_dec x (length env_a)) as [[Hlt | Heq_x] | Hgt].
    + destruct (subst_cidx_lookup_lt_ann_raw D idx z env_a b env_b x e Hlt H) as [e' [Hl' [Heq _]]].
      repeat (rw_nat_bool; cbv iota).
      eexists; split.
      * eapply CIdxDemandVar; [exact Hl' |].
        rewrite Heq. exact (subst_cidx_alpha_eq D (length env_a - S x) (lift_cidx 0 (length env_a - S x) idx) _ _ H0).
      * rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_lt;
          [apply branch_rel_refl | eapply cidx_demand_length; exact Hidx | exact Hlt].
    + subst x. repeat (rw_nat_bool; cbv iota).
      assert (Heqb : e = b) by (unfold clookup in H; rewrite nth_error_app2 in H by lia; rewrite Nat.sub_diag in H; inversion H; reflexivity).
      subst e.
      destruct (weaken_cidx_demand_app_left D env_b idx z Hidx (subst_cidx_cenv idx z env_a)) as [z' [Hz' Hbr]].
      rewrite subst_cidx_cenv_length in Hz', Hbr.
      eexists; split; [exact Hz' |].
      rewrite length_app; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_eq; [| eapply cidx_demand_length; exact Hidx].
      cbn [length]. rewrite vec_scale_one. exact Hbr.
    + destruct (subst_cidx_lookup_gt_ann D idx z env_a b env_b x e Hgt H) as [e' [Hl' [Heq _]]].
      assert (Hx_len : x < length (env_a ++ b :: env_b)) by (eapply clookup_lt_length; exact H).
      rewrite length_app in Hx_len; cbn in Hx_len. repeat (rw_nat_bool; cbv iota).
      eexists; split.
      * eapply CIdxDemandVar; [exact Hl' | rewrite Heq; exact H0].
      * rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_gt; [apply branch_rel_refl | eapply cidx_demand_length; exact Hidx | lia | lia].
  - rewrite !length_app; cbn [length]; rewrite Nat.add_succ_r, vec_subst_zero; [eexists; split; [constructor | rewrite !length_app, subst_cidx_cenv_length; apply branch_rel_refl] | eapply cidx_demand_length; exact Hidx].
  - destruct (IHCIdxDemand1 env_a eq_refl Hsafe) as [dl' [Hdl' Hbrl]].
    destruct (IHCIdxDemand2 env_a eq_refl Hsafe) as [dr' [Hdr' Hbrr]].
    pose proof (cidx_demand_length D _ _ _ H) as Hlen1.
    pose proof (cidx_demand_length D _ _ _ H0) as Hlen2.
    rewrite length_app in Hlen1, Hlen2; cbn [length] in Hlen1, Hlen2.
    exists (vec_add dl' dr'); split; [constructor; assumption |].
    rewrite (vec_subst_add D (length env_a) z dl dr (length env_b)); [apply branch_rel_add; assumption | eapply cidx_demand_length; exact Hidx | lia | lia].
  - destruct (IHCIdxDemand env_a eq_refl Hsafe) as [d' [Hd' Hbr]].
    exists (vec_scale q d'); split; [constructor; assumption |].
    rewrite vec_subst_scale; apply branch_rel_scale; exact Hbr.
  - destruct (lt_eq_lt_dec b0 (length env_a)) as [[Hlt | Heq_b] | Hgt].
    + destruct (subst_cidx_lookup_lt_ann_raw D idx z env_a b env_b b0 e Hlt H) as [e' [Hl' [Heq _]]].
      repeat (rw_nat_bool; cbv iota).
      eexists; split.
      * eapply CIdxDemandUnbox; [exact Hl' |].
        rewrite Heq. exact (subst_cidx_alpha_eq D (length env_a - S b0) (lift_cidx 0 (length env_a - S b0) idx) _ _ H0).
      * rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_lt;
          [apply branch_rel_refl | eapply cidx_demand_length; exact Hidx | exact Hlt].
    + subst b0.
      assert (Heqb : e = b) by (unfold clookup in H; rewrite nth_error_app2 in H by lia; rewrite Nat.sub_diag in H; inversion H; reflexivity).
      subst e. exfalso. unfold cty_alpha_eq in H0. rewrite Hb in H0. cbn in H0. discriminate.
    + destruct (subst_cidx_lookup_gt_ann D idx z env_a b env_b b0 e Hgt H) as [e' [Hl' [Heq _]]].
      assert (Hb_len : b0 < length (env_a ++ b :: env_b)) by (eapply clookup_lt_length; exact H).
      rewrite length_app in Hb_len; cbn in Hb_len. repeat (rw_nat_bool; cbv iota).
      eexists; split.
      * eapply CIdxDemandUnbox; [exact Hl' | rewrite Heq; exact H0].
      * rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_gt; [apply branch_rel_refl | eapply cidx_demand_length; exact Hidx | lia | lia].
  - destruct (lt_eq_lt_dec p (length env_a)) as [[Hlt | Heq_p] | Hgt].
    + destruct (subst_cidx_lookup_lt_ann_raw D idx z env_a b env_b p e Hlt H) as [e' [Hl' [Heq _]]].
      repeat (rw_nat_bool; cbv iota).
      eexists; split.
      * eapply CIdxDemandFst; [exact Hl' |].
        rewrite Heq.
        pose proof (subst_cidx_alpha_eq D (length env_a - S p) (lift_cidx 0 (length env_a - S p) idx) _ _ H0) as Ha. cbn in Ha. exact Ha.
      * rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_lt;
          [apply branch_rel_refl | eapply cidx_demand_length; exact Hidx | exact Hlt].
    + subst p.
      assert (Heqb : e = b) by (unfold clookup in H; rewrite nth_error_app2 in H by lia; rewrite Nat.sub_diag in H; inversion H; reflexivity).
      subst e. exfalso. unfold cty_alpha_eq in H0. rewrite Hb in H0. cbn in H0. discriminate.
    + destruct (subst_cidx_lookup_gt_ann D idx z env_a b env_b p e Hgt H) as [e' [Hl' [Heq _]]].
      assert (Hp_len : p < length (env_a ++ b :: env_b)) by (eapply clookup_lt_length; exact H).
      rewrite length_app in Hp_len; cbn in Hp_len. repeat (rw_nat_bool; cbv iota).
      eexists; split.
      * eapply CIdxDemandFst; [exact Hl' | rewrite Heq; exact H0].
      * rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_gt; [apply branch_rel_refl | eapply cidx_demand_length; exact Hidx | lia | lia].
  - destruct (lt_eq_lt_dec p (length env_a)) as [[Hlt | Heq_p] | Hgt].
    + destruct (subst_cidx_lookup_lt_ann_raw D idx z env_a b env_b p e Hlt H) as [e' [Hl' [Heq _]]].
      repeat (rw_nat_bool; cbv iota).
      eexists; split.
      * eapply CIdxDemandSnd; [exact Hl' |].
        rewrite Heq.
        pose proof (subst_cidx_alpha_eq D (length env_a - S p) (lift_cidx 0 (length env_a - S p) idx) _ _ H0) as Ha. cbn in Ha. exact Ha.
      * rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_lt;
          [apply branch_rel_refl | eapply cidx_demand_length; exact Hidx | exact Hlt].
    + subst p.
      assert (Heqb : e = b) by (unfold clookup in H; rewrite nth_error_app2 in H by lia; rewrite Nat.sub_diag in H; inversion H; reflexivity).
      subst e. exfalso. unfold cty_alpha_eq in H0. rewrite Hb in H0. cbn in H0. discriminate.
    + destruct (subst_cidx_lookup_gt_ann D idx z env_a b env_b p e Hgt H) as [e' [Hl' [Heq _]]].
      assert (Hp_len : p < length (env_a ++ b :: env_b)) by (eapply clookup_lt_length; exact H).
      rewrite length_app in Hp_len; cbn in Hp_len. repeat (rw_nat_bool; cbv iota).
      eexists; split.
      * eapply CIdxDemandSnd; [exact Hl' | rewrite Heq; exact H0].
      * rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_gt; [apply branch_rel_refl | eapply cidx_demand_length; exact Hidx | lia | lia].
  - assert (Hnz : length z = length env_b) by (eapply cidx_demand_length; exact Hidx).
    pose proof (cidx_demand_length D _ _ _ H1) as Hdl. cbn in Hdl. rewrite length_app in Hdl; cbn in Hdl.
    pose proof (cidx_demand_length D _ _ _ H2) as Hdr. cbn in Hdr. rewrite length_app in Hdr; cbn in Hdr.
    assert (HAB_safe : cty_uses_kinds true false false false false false false (length env_a) (CSum A B) = false).
    { rewrite <- (cty_uses_kinds_alpha D _ _ _ _ _ _ _ (length env_a) _ _ H0).
      destruct (lt_eq_lt_dec s (length env_a)) as [[Hslt | Hseq] | Hsgt].
      - assert (Hs_e : clookup env_a s = Some e).
        { unfold clookup in *; rewrite nth_error_app1 in H by exact Hslt; exact H. }
        pose proof (Hsafe s e Hslt Hs_e) as Hes.
        replace (length env_a) with (S s + (length env_a - S s)) by lia.
        apply cty_uses_kinds_ren_plus; exact Hes.
      - subst s.
        assert (Heqb : e = b) by (unfold clookup in H; rewrite nth_error_app2 in H by lia; rewrite Nat.sub_diag in H; inversion H; reflexivity).
        subst e. exfalso. unfold cty_alpha_eq in H0. rewrite Hb, erase_hints_ren in H0. cbn in H0. discriminate.
      - apply cty_uses_kinds_ren_gt; lia. }
    cbn in HAB_safe. apply orb_false_iff in HAB_safe as [HA_safe HB_safe].
    destruct (IHCIdxDemand1 ({| cbinder := 0; cannotation := A; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) eq_refl (cenv_nat_safe_cons D {| cbinder := 0; cannotation := A; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} env_a HA_safe Hsafe))
      as [dl' [Hdl' Hbrl]].
    destruct (IHCIdxDemand2 ({| cbinder := 0; cannotation := B; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) eq_refl (cenv_nat_safe_cons D {| cbinder := 0; cannotation := B; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} env_a HB_safe Hsafe))
      as [dr' [Hdr' Hbrr]].
    cbn [length] in Hdl', Hdr', Hbrl, Hbrr.
    destruct (BranchVec_subst D (length env_a) z (tl dl) (tl dr) d_br (tl dl') (tl dr') (length env_b) Hnz)
      as [d_br' [Hbr' Hbrd]]; [destruct dl; cbn in *; lia | destruct dr; cbn in *; lia | exact H3 | rewrite vec_subst_tl; apply branch_rel_tl; exact Hbrl | rewrite vec_subst_tl; apply branch_rel_tl; exact Hbrr |].
    assert (Hdl'_a : CIdxDemand ({| cbinder := 0; cannotation := subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) A;
                                    ctype_uses := vec_zero (length (subst_cidx_cenv idx z env_a ++ env_b)) |} :: subst_cidx_cenv idx z env_a ++ env_b)
                                (subst_cidx (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) l) dl').
    { rewrite (lift_cidx_add D 1 (length env_a)).
      eapply CIdxDemand_alpha_env; [| exact Hdl'].
      cbn [subst_cidx_cenv]. constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]. }
    assert (Hdr'_a : CIdxDemand ({| cbinder := 0; cannotation := subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) B;
                                    ctype_uses := vec_zero (length (subst_cidx_cenv idx z env_a ++ env_b)) |} :: subst_cidx_cenv idx z env_a ++ env_b)
                                (subst_cidx (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) r) dr').
    { rewrite (lift_cidx_add D 1 (length env_a)).
      eapply CIdxDemand_alpha_env; [| exact Hdr'].
      cbn [subst_cidx_cenv]. constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]. }
    assert (Hdbr_len : length d_br = S (length env_a + length env_b)).
    { rewrite (BranchVec_length D (tl dl) (tl dr) d_br); [destruct dl; cbn in *; lia | destruct dl, dr; cbn in *; lia | exact H3]. }
    destruct (lt_eq_lt_dec s (length env_a)) as [[Hlt | Heq_s] | Hgt].
    + destruct (subst_cidx_lookup_lt D idx z env_a b env_b s e Hlt Hsafe H) as [e' [Hl' [Heq _]]].
      repeat (rw_nat_bool; cbv iota).
      eexists; split.
      * eapply CIdxDemandCase; [exact Hl' | rewrite Heq; exact (subst_cidx_alpha_eq D (length env_a) (lift_cidx 0 (length env_a) idx) _ _ H0)
                               | exact Hdl'_a | exact Hdr'_a | exact Hbr'].
      * rewrite (vec_subst_add D (length env_a) z _ d_br (length env_b)); [| exact Hnz | rewrite vec_single_length, length_app; cbn; lia | exact Hdbr_len].
        apply branch_rel_add; [| exact Hbrd].
        rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_lt; [apply branch_rel_refl | exact Hnz | exact Hlt].
    + subst s.
      assert (Heqb : e = b) by (unfold clookup in H; rewrite nth_error_app2 in H by lia; rewrite Nat.sub_diag in H; inversion H; reflexivity).
      subst e. exfalso. unfold cty_alpha_eq in H0. rewrite Hb, erase_hints_ren in H0. cbn in H0. discriminate.
    + destruct (subst_cidx_lookup_gt_ann D idx z env_a b env_b s e Hgt H) as [e' [Hl' [_ [Heq _]]]].
      assert (Hs_len : s < length (env_a ++ b :: env_b)) by (eapply clookup_lt_length; exact H).
      rewrite length_app in Hs_len; cbn in Hs_len. repeat (rw_nat_bool; cbv iota).
      eexists; split.
      * eapply CIdxDemandCase; [exact Hl' | rewrite Heq; exact (subst_cidx_alpha_eq D (length env_a) (lift_cidx 0 (length env_a) idx) _ _ H0)
                               | exact Hdl'_a | exact Hdr'_a | exact Hbr'].
      * rewrite (vec_subst_add D (length env_a) z _ d_br (length env_b)); [| exact Hnz | rewrite vec_single_length, length_app; cbn; lia | exact Hdbr_len].
        apply branch_rel_add; [| exact Hbrd].
        rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_gt; [apply branch_rel_refl | exact Hnz | lia | lia].
Qed.

Lemma subst_ctype_demand : forall (D : JoinDomain) (idx : cidx D) z env_a (b : cbinding D) env_b T d,
  cannotation b = CNat ->
  cenv_nat_safe env_a (length env_a) ->
  CIdxDemand env_b idx z ->
  CTypeDemand (env_a ++ b :: env_b) T d ->
  exists d',
    CTypeDemand (subst_cidx_cenv idx z env_a ++ env_b) (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) T) d' /\
    branch_rel d' (vec_subst (length env_a) z d).
Proof.
  intros D idx z env_a b env_b T d Hb Hsafe Hidx H.
  assert (Hnz : length z = length env_b) by (eapply cidx_demand_length; exact Hidx).
  remember (env_a ++ b :: env_b) as env1 eqn:Henv1.
  revert env_a Henv1 Hsafe.
  induction H using CTypeDemand_ind_mut with
    (P := fun env1 T d _ => forall env_a, env1 = env_a ++ b :: env_b ->
            cenv_nat_safe env_a (length env_a) ->
            exists d', CTypeDemand (subst_cidx_cenv idx z env_a ++ env_b)
                         (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) T) d' /\
                       branch_rel d' (vec_subst (length env_a) z d))
    (P0 := fun env1 fs df _ => forall env_a, env1 = env_a ++ b :: env_b ->
             cenv_nat_safe env_a (length env_a) ->
             exists df', CRecordFieldDemand (subst_cidx_cenv idx z env_a ++ env_b)
                           (map (fun '(fn, fg, ft) => (fn, fg, subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) ft)) fs) df' /\
                         branch_rel df' (vec_subst (length env_a) z df))
    (P1 := fun env1 ls dl _ => forall env_a, env1 = env_a ++ b :: env_b ->
             cenv_nat_safe env_a (length env_a) ->
             exists dl', CIdxListDemand (subst_cidx_cenv idx z env_a ++ env_b)
                           (map (subst_cidx (length env_a) (lift_cidx 0 (length env_a) idx)) ls) dl' /\
                         branch_rel dl' (vec_subst (length env_a) z dl));
    intros env_a Henv1 Hsafe; subst env; cbn.
  - rewrite !length_app; cbn [length]; rewrite Nat.add_succ_r, vec_subst_zero; [eexists; split; [constructor | rewrite !length_app, subst_cidx_cenv_length; apply branch_rel_refl] | exact Hnz].
  - rewrite !length_app; cbn [length]; rewrite Nat.add_succ_r, vec_subst_zero; [eexists; split; [constructor | rewrite !length_app, subst_cidx_cenv_length; apply branch_rel_refl] | exact Hnz].
  - destruct (IHCTypeDemand env_a eq_refl Hsafe) as [de' [Hde' Hbre]].
    match goal with
    | Htd : CTypeDemand _ _ de, Hci : CIdxDemand _ _ dl |- _ =>
        destruct (subst_cidx_demand D idx z env_a b env_b len dl Hb Hsafe Hidx Hci) as [dl' [Hdl' Hbrl]];
        pose proof (ctype_demand_length D _ _ _ Htd) as Hlen1;
        pose proof (cidx_demand_length D _ _ _ Hci) as Hlen2;
        rewrite length_app in Hlen1, Hlen2; cbn [length] in Hlen1, Hlen2;
        exists (vec_add de' dl'); split; [constructor; assumption |];
        rewrite (vec_subst_add D (length env_a) z _ _ (length env_b)); [apply branch_rel_add; assumption | exact Hnz | lia | lia]
    end.
  - rewrite !length_app; cbn [length]; rewrite Nat.add_succ_r, vec_subst_zero; [eexists; split; [constructor | rewrite !length_app, subst_cidx_cenv_length; apply branch_rel_refl] | exact Hnz].
  - match goal with
    | Hl : clookup _ _ = Some _, Hc : cty_alpha_eq _ _ |- _ =>
        destruct (lt_eq_lt_dec x (length env_a)) as [[Hlt | Heq_x] | Hgt];
        [ destruct (subst_cidx_lookup_lt_ann_raw D idx z env_a b env_b x e Hlt Hl) as [e' [Hl' [Heq _]]];
          repeat (rw_nat_bool; cbv iota);
          eexists; split;
          [eapply CTypeTVar; [exact Hl' | rewrite Heq; exact (subst_cidx_alpha_eq D (length env_a - S x) (lift_cidx 0 (length env_a - S x) idx) _ _ Hc)]
          |rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_lt; [apply branch_rel_refl | exact Hnz | exact Hlt]]
        | subst x;
          assert (Heqb : e = b) by (unfold clookup in Hl; rewrite nth_error_app2 in Hl by lia; rewrite Nat.sub_diag in Hl; inversion Hl; reflexivity);
          subst e; exfalso; unfold cty_alpha_eq in Hc; rewrite Hb in Hc; cbn in Hc; discriminate
        | destruct (subst_cidx_lookup_gt_ann D idx z env_a b env_b x e Hgt Hl) as [e' [Hl' [Heq _]]];
          assert (Hx_len : x < length (env_a ++ b :: env_b)) by (eapply clookup_lt_length; exact Hl);
          rewrite length_app in Hx_len; cbn in Hx_len; repeat (rw_nat_bool; cbv iota);
          eexists; split;
          [eapply CTypeTVar; [exact Hl' | rewrite Heq; exact Hc]
          |rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_gt; [apply branch_rel_refl | exact Hnz | lia | lia]] ]
    end.
  - destruct (IHCTypeDemand env_a eq_refl Hsafe) as [di' [Hdi' Hbr]].
    exists (vec_scale q di'); split; [constructor; assumption |].
    rewrite vec_subst_scale; apply branch_rel_scale; exact Hbr.
  - match goal with
    | Hl : clookup _ _ = Some _, Hc : cty_alpha_eq _ _ |- _ =>
        destruct (lt_eq_lt_dec b0 (length env_a)) as [[Hlt | Heq_b] | Hgt];
        [ destruct (subst_cidx_lookup_lt_ann_raw D idx z env_a b env_b b0 e Hlt Hl) as [e' [Hl' [Heq _]]];
          repeat (rw_nat_bool; cbv iota);
          eexists; split;
          [eapply CTypeTUnbox; [exact Hl' | rewrite Heq; exact (subst_cidx_alpha_eq D (length env_a - S b0) (lift_cidx 0 (length env_a - S b0) idx) _ _ Hc)]
          |rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_lt; [apply branch_rel_refl | exact Hnz | exact Hlt]]
        | subst b0;
          assert (Heqb : e = b) by (unfold clookup in Hl; rewrite nth_error_app2 in Hl by lia; rewrite Nat.sub_diag in Hl; inversion Hl; reflexivity);
          subst e; exfalso; unfold cty_alpha_eq in Hc; rewrite Hb in Hc; cbn in Hc; discriminate
        | destruct (subst_cidx_lookup_gt_ann D idx z env_a b env_b b0 e Hgt Hl) as [e' [Hl' [Heq _]]];
          assert (Hb_len : b0 < length (env_a ++ b :: env_b)) by (eapply clookup_lt_length; exact Hl);
          rewrite length_app in Hb_len; cbn in Hb_len; repeat (rw_nat_bool; cbv iota);
          eexists; split;
          [eapply CTypeTUnbox; [exact Hl' | rewrite Heq; exact Hc]
          |rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_gt; [apply branch_rel_refl | exact Hnz | lia | lia]] ]
    end.
  - destruct (IHCTypeDemand1 env_a eq_refl Hsafe) as [a' [Ha' Hbra]].
    assert (Hdom_safe : cty_uses_kinds true false false false false false false (length env_a) dom = false).
    { match goal with
      | Htd1 : CTypeDemand _ dom a |- _ =>
          eapply ctype_demand_uses_kinds; [exact Htd1 | unfold clookup; rewrite nth_error_app2 by lia; rewrite Nat.sub_diag; reflexivity |];
          unfold flags_allow; rewrite erase_hints_ren, Hb; cbn; reflexivity
      end. }
    destruct (IHCTypeDemand2 ({| cbinder := x; cannotation := dom; ctype_uses := a |} :: env_a) eq_refl (cenv_nat_safe_cons D {| cbinder := x; cannotation := dom; ctype_uses := a |} env_a Hdom_safe Hsafe)) as [b' [Hb' Hbrb]].
    cbn [length] in Hb', Hbrb.
    assert (Hb'' : CTypeDemand ({| cbinder := x; cannotation := subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) dom;
                                   ctype_uses := a' |} :: subst_cidx_cenv idx z env_a ++ env_b)
                               (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) cod) b').
    { rewrite (lift_cidx_add D 1 (length env_a)).
      eapply CTypeDemand_alpha_env; [| exact Hb'].
      cbn [subst_cidx_cenv]. constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]. }
    match goal with
    | H1 : CTypeDemand (env_a ++ b :: env_b) dom _,
      H2 : CTypeDemand (_ :: env_a ++ b :: env_b) cod _,
      H3 : allows _ _ |- _ =>
        rename H1 into Htd1; rename H2 into Htd2; rename H3 into Hal
    end.
    pose proof (ctype_demand_length D _ _ _ Htd1) as Hla.
    pose proof (ctype_demand_length D _ _ _ Htd2) as Hlb.
    cbn [length] in Hlb. rewrite length_app in Hla, Hlb.
    match type of Htd2 with CTypeDemand _ _ ?vb =>
      destruct vb as [| b0_hd b0_tl]; cbn in Hla, Hlb; [lia |]
    end.
    cbn in Hal.
    exists (vec_add a' (tl b')); split.
    + eapply CTypePi; [exact Ha' | exact Hb'' | eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hbrb) | cbn; exact Hal]].
    + rewrite (vec_subst_add D (length env_a) z _ b0_tl (length env_b)); [| exact Hnz | lia | lia].
      apply branch_rel_add; [exact Hbra |].
      change b0_tl with (tl (b0_hd :: b0_tl)). rewrite vec_subst_tl. apply branch_rel_tl; exact Hbrb.
  - destruct (IHCTypeDemand1 env_a eq_refl Hsafe) as [a' [Ha' Hbra]].
    assert (Hf_safe : cty_uses_kinds true false false false false false false (length env_a) f = false).
    { match goal with
      | Htd1 : CTypeDemand _ f a |- _ =>
          eapply ctype_demand_uses_kinds; [exact Htd1 | unfold clookup; rewrite nth_error_app2 by lia; rewrite Nat.sub_diag; reflexivity |];
          unfold flags_allow; rewrite erase_hints_ren, Hb; cbn; reflexivity
      end. }
    destruct (IHCTypeDemand2 ({| cbinder := x; cannotation := f; ctype_uses := a |} :: env_a) eq_refl (cenv_nat_safe_cons D {| cbinder := x; cannotation := f; ctype_uses := a |} env_a Hf_safe Hsafe)) as [b' [Hb' Hbrb]].
    cbn [length] in Hb', Hbrb.
    assert (Hb'' : CTypeDemand ({| cbinder := x; cannotation := subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) f;
                                   ctype_uses := a' |} :: subst_cidx_cenv idx z env_a ++ env_b)
                               (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) s) b').
    { rewrite (lift_cidx_add D 1 (length env_a)).
      eapply CTypeDemand_alpha_env; [| exact Hb'].
      cbn [subst_cidx_cenv]. constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]. }
    match goal with
    | H1 : CTypeDemand (env_a ++ b :: env_b) f _,
      H2 : CTypeDemand (_ :: env_a ++ b :: env_b) s _,
      H3 : allows _ _ |- _ =>
        rename H1 into Htd1; rename H2 into Htd2; rename H3 into Hal
    end.
    pose proof (ctype_demand_length D _ _ _ Htd1) as Hla.
    pose proof (ctype_demand_length D _ _ _ Htd2) as Hlb.
    cbn [length] in Hlb. rewrite length_app in Hla, Hlb.
    match type of Htd2 with CTypeDemand _ _ ?vb =>
      destruct vb as [| b0_hd b0_tl]; cbn in Hla, Hlb; [lia |]
    end.
    cbn in Hal.
    exists (vec_add a' (tl b')); split.
    + eapply CTypeSigma; [exact Ha' | exact Hb'' | eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hbrb) | cbn; exact Hal]].
    + rewrite (vec_subst_add D (length env_a) z _ b0_tl (length env_b)); [| exact Hnz | lia | lia].
      apply branch_rel_add; [exact Hbra |].
      change b0_tl with (tl (b0_hd :: b0_tl)). rewrite vec_subst_tl. apply branch_rel_tl; exact Hbrb.
  - destruct (IHCTypeDemand env_a eq_refl Hsafe) as [d' [Hd' Hbr]].
    exists d'; split; [constructor; exact Hd' | exact Hbr].
  - destruct (IHCTypeDemand1 env_a eq_refl Hsafe) as [dl' [Hdl' Hbrl]].
    destruct (IHCTypeDemand2 env_a eq_refl Hsafe) as [dr' [Hdr' Hbrr]].
    match goal with
    | H1 : CTypeDemand _ _ dl, H2 : CTypeDemand _ _ dr |- _ =>
        pose proof (ctype_demand_length D _ _ _ H1) as Hlen1;
        pose proof (ctype_demand_length D _ _ _ H2) as Hlen2;
        rewrite length_app in Hlen1, Hlen2; cbn in Hlen1, Hlen2;
        exists (vec_add dl' dr'); split; [constructor; assumption |];
        rewrite (vec_subst_add D (length env_a) z _ _ (length env_b)); [apply branch_rel_add; assumption | exact Hnz | lia | lia]
    end.
  - destruct (IHCTypeDemand env_a eq_refl Hsafe) as [df' [Hdf' Hbr]].
    exists df'; split; [constructor; exact Hdf' | exact Hbr].
  - destruct (IHCTypeDemand env_a eq_refl Hsafe) as [di' [Hdi' Hbr]].
    exists di'; split; [constructor; exact Hdi' | exact Hbr].
  - rewrite !length_app; cbn [length]; rewrite Nat.add_succ_r, vec_subst_zero; [eexists; split; [constructor | rewrite !length_app, subst_cidx_cenv_length; apply branch_rel_refl] | exact Hnz].
  - destruct (IHCTypeDemand env_a eq_refl Hsafe) as [dt' [Hdt' Hbrt]].
    destruct (IHCTypeDemand0 env_a eq_refl Hsafe) as [dr' [Hdr' Hbrr]].
    match goal with
    | Htd : CTypeDemand _ _ dt, Hrec : CRecordFieldDemand _ _ drest |- _ =>
        pose proof (ctype_demand_length D _ _ _ Htd) as Hlen1;
        pose proof (proj1 (record_field_and_idx_list_demand_length D) _ _ _ Hrec) as Hlen2;
        rewrite length_app in Hlen1, Hlen2; cbn in Hlen1, Hlen2;
        exists (vec_add dt' dr'); split; [constructor; assumption |];
        rewrite (vec_subst_add D (length env_a) z _ _ (length env_b)); [apply branch_rel_add; assumption | exact Hnz | lia | lia]
    end.
  - rewrite !length_app; cbn [length]; rewrite Nat.add_succ_r, vec_subst_zero; [eexists; split; [constructor | rewrite !length_app, subst_cidx_cenv_length; apply branch_rel_refl] | exact Hnz].
  - destruct (IHCTypeDemand env_a eq_refl Hsafe) as [dr' [Hdr' Hbrr]].
    match goal with
    | Hci : CIdxDemand _ _ di, Hrec : CIdxListDemand _ _ drest |- _ =>
        destruct (subst_cidx_demand D idx z env_a b env_b idx0 di Hb Hsafe Hidx Hci) as [di' [Hdi' Hbr_i]];
        pose proof (cidx_demand_length D _ _ _ Hci) as Hlen1;
        pose proof (proj2 (record_field_and_idx_list_demand_length D) _ _ _ Hrec) as Hlen2;
        rewrite length_app in Hlen1, Hlen2; cbn in Hlen1, Hlen2;
        exists (vec_add di' dr'); split; [constructor; assumption |];
        rewrite (vec_subst_add D (length env_a) z _ _ (length env_b)); [apply branch_rel_add; assumption | exact Hnz | lia | lia]
    end.
Qed.

(* Part 3B: Dependent Nat-Value Substitution Helpers, CEnv Demand Relation, *)
(* and core_value_substitution                                             *)

Lemma erase_hints_subst_cidx : forall (D : JoinDomain) k (val : cidx D) (T : cty D),
  erase_hints (subst_cidx_in_cty k val T) = subst_cidx_in_cty k val (erase_hints T).
Proof.
  intros D k val T. revert k val.
  induction T using cty_ind_nested; intros k val; cbn; try reflexivity;
    try (rewrite IHT; reflexivity);
    try (rewrite IHT1, IHT2; reflexivity).
  f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
  inversion H; subst; cbn in H2. rewrite H2, (IHf H3). reflexivity.
Qed.

Lemma cty_alpha_eq_subst_cidx_val : forall (D : JoinDomain) k (v1 v2 : cidx D) (T1 T2 : cty D),
  v1 = v2 -> cty_alpha_eq T1 T2 ->
  cty_alpha_eq (subst_cidx_in_cty k v1 T1) (subst_cidx_in_cty k v2 T2).
Proof.
  intros D k v1 v2 T1 T2 -> HT. unfold cty_alpha_eq in *.
  rewrite !erase_hints_subst_cidx, HT. reflexivity.
Qed.

Lemma cty_alpha_eq_unshift : forall (D : JoinDomain) k (T1 T2 : cty D),
  cty_alpha_eq T1 T2 -> cty_alpha_eq (unshift_cty k T1) (unshift_cty k T2).
Proof.
  intros D k T1 T2 H. unfold unshift_cty. apply ren_cty_alpha_eq; exact H.
Qed.

Lemma cty_alpha_eq_subst_tvar : forall (D : JoinDomain) k (U1 U2 T1 T2 : cty D),
  cty_alpha_eq U1 U2 -> cty_alpha_eq T1 T2 ->
  cty_alpha_eq (subst_tvar_in_cty k U1 T1) (subst_tvar_in_cty k U2 T2).
Proof.
  intros D k U1 U2 T1 T2 HU HT.
  assert (Heh : forall (T U : cty D) j, erase_hints (subst_tvar_in_cty j U T) = subst_tvar_in_cty j (erase_hints U) (erase_hints T)).
  { induction T using cty_ind_nested; intros U j; cbn; try reflexivity;
      try (rewrite IHT; reflexivity);
      try (rewrite IHT1, IHT2; reflexivity).
    - destruct (Nat.ltb_spec x j), (Nat.eqb_spec x j); reflexivity.
    - rewrite (IHT1 U j), (IHT2 (lift_cty 0 1 U) (S j)).
      unfold lift_cty. rewrite !erase_hints_ren. reflexivity.
    - rewrite (IHT1 U j), (IHT2 (lift_cty 0 1 U) (S j)).
      unfold lift_cty. rewrite !erase_hints_ren. reflexivity.
    - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
      inversion H; subst; cbn in H2. rewrite H2, (IHf H3). reflexivity. }
  unfold cty_alpha_eq in *. rewrite !Heh, HU, HT. reflexivity.
Qed.

Lemma cty_uses_var_alpha_eq : forall (D : JoinDomain) k (T1 T2 : cty D),
  cty_alpha_eq T1 T2 -> cty_uses_var k T1 = cty_uses_var k T2.
Proof.
  intros D k T1 T2 H.
  assert (Hu : forall (T : cty D) c, cty_uses_var c (erase_hints T) = cty_uses_var c T).
  { induction T using cty_ind_nested; intro c; cbn; try reflexivity;
      try (rewrite IHT; reflexivity); try (rewrite IHT1, IHT2; reflexivity).
    induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
    inversion H0; subst; cbn in H3. rewrite H3, (IHf H4). reflexivity. }
  unfold cty_alpha_eq in H. rewrite <- (Hu T1 k), <- (Hu T2 k), H. reflexivity.
Qed.

Lemma CUniverseLevel_alpha_env : forall (D : JoinDomain) (env1 env2 : cenv D) T lvl,
  cenv_alpha_eq env1 env2 ->
  CUniverseLevel env1 T lvl ->
  CUniverseLevel env2 T lvl.
Proof.
  intros D env1 env2 T lvl Ha H. revert env2 Ha.
  induction H using CUniverseLevel_ind_mut with
    (P := fun env1 T lvl _ => forall env2, cenv_alpha_eq env1 env2 -> CUniverseLevel env2 T lvl)
    (P0 := fun env1 fs lvl _ => forall env2, cenv_alpha_eq env1 env2 -> CRecordFieldLevel env2 fs lvl);
    intros env2 Ha; try solve [constructor; auto].
  - match goal with
    | Hl : clookup _ _ = Some _, Hc : cty_alpha_eq _ _ |- _ =>
        destruct (cenv_alpha_eq_lookup D _ _ _ _ Ha Hl) as [e2 [Hl2 He2]];
        eapply CLevelTVar; [exact Hl2 | eapply cty_alpha_eq_trans; [apply cty_alpha_eq_sym; exact He2 | exact Hc]]
    end.
  - match goal with
    | Hl : clookup _ _ = Some _, Hc : cty_alpha_eq _ _ |- _ =>
        destruct (cenv_alpha_eq_lookup D _ _ _ _ Ha Hl) as [e2 [Hl2 He2]];
        eapply CLevelTUnbox; [exact Hl2 | eapply cty_alpha_eq_trans; [apply cty_alpha_eq_sym; exact He2 | exact Hc]]
    end.
  - eapply CLevelPi; [apply IHCUniverseLevel1; exact Ha |].
    apply IHCUniverseLevel2; constructor; [apply cty_alpha_eq_refl | exact Ha].
  - eapply CLevelSigma; [apply IHCUniverseLevel1; exact Ha |].
    apply IHCUniverseLevel2; constructor; [apply cty_alpha_eq_refl | exact Ha].
Qed.

Lemma Subty_alpha_env : forall (D : JoinDomain) (env1 env2 : cenv D) A B,
  cenv_alpha_eq env1 env2 ->
  Subty env1 A B ->
  Subty env2 A B.
Proof.
  intros D env1 env2 A B Ha H. revert env2 Ha.
  induction H; intros env2 Ha; try solve [constructor; auto].
  - eapply SubPi; [exact H | exact H0 | apply IHSubty1; exact Ha |].
    apply IHSubty2; constructor; [apply cty_alpha_eq_refl | exact Ha].
  - eapply SubSigma; [exact H | apply IHSubty1; exact Ha |].
    apply IHSubty2; constructor; [apply cty_alpha_eq_refl | exact Ha].
Qed.

Lemma subst_cuniverse_level : forall (D : JoinDomain) (idx : cidx D) z env_a (b : cbinding D) env_b T lvl,
  cannotation b = CNat ->
  CUniverseLevel (env_a ++ b :: env_b) T lvl ->
  CUniverseLevel (subst_cidx_cenv idx z env_a ++ env_b)
    (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) T) lvl.
Proof.
  intros D idx z env_a b env_b T lvl Hb H.
  remember (env_a ++ b :: env_b) as env1 eqn:Eenv.
  revert env_a Eenv.
  induction H using CUniverseLevel_ind_mut with
    (P := fun env1 T lvl _ => forall env_a, env1 = env_a ++ b :: env_b ->
            CUniverseLevel (subst_cidx_cenv idx z env_a ++ env_b)
              (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) T) lvl)
    (P0 := fun env1 fs lvl _ => forall env_a, env1 = env_a ++ b :: env_b ->
             CRecordFieldLevel (subst_cidx_cenv idx z env_a ++ env_b)
               (map (fun '(fn, fg, ft) => (fn, fg, subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) ft)) fs) lvl);
    intros env_a Eenv; subst env; cbn; try solve [constructor; auto].
  - match goal with
    | Hl : clookup _ _ = Some _, Hc : cty_alpha_eq _ _ |- _ =>
        destruct (lt_eq_lt_dec x (length env_a)) as [[Hlt | Heq_x] | Hgt];
        [ destruct (subst_cidx_lookup_lt_ann_raw D idx z env_a b env_b x e Hlt Hl) as [e' [Hl' [Heq _]]];
          repeat (rw_nat_bool; cbv iota);
          eapply CLevelTVar; [exact Hl' | rewrite Heq; exact (subst_cidx_alpha_eq D (length env_a - S x) (lift_cidx 0 (length env_a - S x) idx) _ _ Hc)]
        | subst x; assert (Heqb : e = b) by (unfold clookup in Hl; rewrite nth_error_app2 in Hl by lia; rewrite Nat.sub_diag in Hl; inversion Hl; reflexivity);
          subst e; exfalso; unfold cty_alpha_eq in Hc; rewrite Hb in Hc; cbn in Hc; discriminate
        | destruct (subst_cidx_lookup_gt_ann D idx z env_a b env_b x e Hgt Hl) as [e' [Hl' [Heq _]]];
          assert (Hx_len : x < length (env_a ++ b :: env_b)) by (eapply clookup_lt_length; exact Hl);
          rewrite length_app in Hx_len; cbn in Hx_len; repeat (rw_nat_bool; cbv iota);
          eapply CLevelTVar; [exact Hl' | rewrite Heq; exact Hc] ]
    end.
  - match goal with
    | Hl : clookup _ _ = Some _, Hc : cty_alpha_eq _ _ |- _ =>
        destruct (lt_eq_lt_dec b0 (length env_a)) as [[Hlt | Heq_b] | Hgt];
        [ destruct (subst_cidx_lookup_lt_ann_raw D idx z env_a b env_b b0 e Hlt Hl) as [e' [Hl' [Heq _]]];
          repeat (rw_nat_bool; cbv iota);
          eapply CLevelTUnbox; [exact Hl' | rewrite Heq; exact (subst_cidx_alpha_eq D (length env_a - S b0) (lift_cidx 0 (length env_a - S b0) idx) _ _ Hc)]
        | subst b0; assert (Heqb : e = b) by (unfold clookup in Hl; rewrite nth_error_app2 in Hl by lia; rewrite Nat.sub_diag in Hl; inversion Hl; reflexivity);
          subst e; exfalso; unfold cty_alpha_eq in Hc; rewrite Hb in Hc; cbn in Hc; discriminate
        | destruct (subst_cidx_lookup_gt_ann D idx z env_a b env_b b0 e Hgt Hl) as [e' [Hl' [Heq _]]];
          assert (Hb_len : b0 < length (env_a ++ b :: env_b)) by (eapply clookup_lt_length; exact Hl);
          rewrite length_app in Hb_len; cbn in Hb_len; repeat (rw_nat_bool; cbv iota);
          eapply CLevelTUnbox; [exact Hl' | rewrite Heq; exact Hc] ]
    end.
  - eapply CLevelPi; [apply IHCUniverseLevel1; reflexivity |].
    match type of IHCUniverseLevel2 with
    | forall _, ?hd :: _ = _ -> _ =>
        specialize (IHCUniverseLevel2 (hd :: env_a) eq_refl);
        cbn [length subst_cidx_cenv] in IHCUniverseLevel2;
        rewrite (lift_cidx_add D 1 (length env_a));
        eapply CUniverseLevel_alpha_env; [| exact IHCUniverseLevel2];
        constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]
    end.
  - eapply CLevelSigma; [apply IHCUniverseLevel1; reflexivity |].
    match type of IHCUniverseLevel2 with
    | forall _, ?hd :: _ = _ -> _ =>
        specialize (IHCUniverseLevel2 (hd :: env_a) eq_refl);
        cbn [length subst_cidx_cenv] in IHCUniverseLevel2;
        rewrite (lift_cidx_add D 1 (length env_a));
        eapply CUniverseLevel_alpha_env; [| exact IHCUniverseLevel2];
        constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]
    end.
Qed.

Lemma subst_subty : forall (D : JoinDomain) (idx : cidx D) z env_a (b : cbinding D) env_b A B,
  cannotation b = CNat ->
  Subty (env_a ++ b :: env_b) A B ->
  Subty (subst_cidx_cenv idx z env_a ++ env_b)
    (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) A)
    (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) B).
Proof.
  intros D idx z env_a b env_b A B Hb H.
  remember (env_a ++ b :: env_b) as env1 eqn:Eenv.
  revert env_a Eenv.
  induction H; intros env_a Eenv; subst env; cbn.
  - apply SubRefl. apply cty_alpha_eq_subst_cidx_val; [reflexivity | exact H].
  - apply SubBox; [exact H | apply IHSubty; reflexivity].
  - eapply SubPi; [exact H | exact H0 | apply IHSubty1; reflexivity |].
    match type of IHSubty2 with
    | forall _, ?hd :: _ = _ -> _ =>
        specialize (IHSubty2 (hd :: env_a) eq_refl);
        cbn [length subst_cidx_cenv] in IHSubty2;
        rewrite (lift_cidx_add D 1 (length env_a));
        eapply Subty_alpha_env; [| exact IHSubty2];
        constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]
    end.
  - eapply SubSigma; [exact H | apply IHSubty1; reflexivity |].
    match type of IHSubty2 with
    | forall _, ?hd :: _ = _ -> _ =>
        specialize (IHSubty2 (hd :: env_a) eq_refl);
        cbn [length subst_cidx_cenv] in IHSubty2;
        rewrite (lift_cidx_add D 1 (length env_a));
        eapply Subty_alpha_env; [| exact IHSubty2];
        constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]
    end.
  - apply SubSum; [apply IHSubty1 | apply IHSubty2]; reflexivity.
  - apply SubVec; [apply subst_cidx_eqb; exact H | apply IHSubty; reflexivity].
Qed.

Lemma cty_uses_var_as_kinds : forall (D : JoinDomain) (T : cty D) c,
  cty_uses_kinds false false false false false false false c T = cty_uses_var c T.
Proof.
  intros D T.
  assert (Hci : forall (i : cidx D) c, cidx_uses_kinds false false false false false c i = cidx_uses_var c i) by
    (induction i; intro c; cbn; try reflexivity; try (rewrite IHi1, IHi2; reflexivity); apply IHi).
  induction T using cty_ind_nested; intro c; cbn; try reflexivity;
    try (apply IHT);
    try (rewrite IHT1, IHT2; reflexivity).
  - rewrite IHT, Hci; reflexivity.
  - induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
    inversion H; subst; cbn in H2. rewrite H2, (IHf H3). reflexivity.
  - induction indices as [| idx rest IH]; cbn; [reflexivity |].
    rewrite Hci, IH. reflexivity.
Qed.

Lemma subst_cidx_in_cty_uses_var_0 : forall (D : JoinDomain) (T : cty D) (val : cidx D) k,
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_var 0 T = false ->
  cty_uses_var 0 (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) T) = false /\
  unshift_cty 0 (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) T) = subst_cidx_in_cty k val (unshift_cty 0 T).
Proof.
  intros D T val k Huk Hu0. split.
  - eapply cty_uses_var_subst_cidx_0; [lia | exact Huk | apply lift_cidx_uses_var_0 | exact Hu0].
  - rewrite subst_cidx_unshift_cty_0; [reflexivity | exact Huk | rewrite cty_uses_var_as_kinds; exact Hu0].
Qed.

Lemma lift_cidx_comm_01 : forall {D : JoinDomain} c (v : cidx D),
  lift_cidx 0 1 (lift_cidx c 1 v) = lift_cidx (S c) 1 (lift_cidx 0 1 v).
Proof.
  intros D c v. unfold lift_cidx. rewrite !ren_cidx_comp.
  apply ren_cidx_ext. intro y. unfold ren_lift.
  destruct (Nat.ltb_spec y 0), (Nat.ltb_spec y c); try lia;
    repeat (rw_nat_bool; cbv iota); try lia; reflexivity.
Qed.

Lemma lift_cty_comm_01 : forall {D : JoinDomain} c (T : cty D),
  lift_cty 0 1 (lift_cty c 1 T) = lift_cty (S c) 1 (lift_cty 0 1 T).
Proof.
  intros D c T. unfold lift_cty. rewrite !ren_cty_comp.
  apply ren_cty_ext. intro y. unfold ren_lift.
  destruct (Nat.ltb_spec y 0), (Nat.ltb_spec y c); try lia;
    repeat (rw_nat_bool; cbv iota); try lia; reflexivity.
Qed.

Lemma subst_cidx_lift_1_comm_gen : forall (D : JoinDomain) (i val : cidx D) c k,
  c <= k ->
  cidx_uses_kinds true false false false false k i = false ->
  subst_cidx (S k) (lift_cidx c 1 val) (lift_cidx c 1 i) =
  lift_cidx c 1 (subst_cidx k val i).
Proof.
  intros D i. induction i; intros val c k Hck Hk; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hk as [Hk1 Hk2]; rewrite (IHi1 _ _ _ Hck Hk1), (IHi2 _ _ _ Hck Hk2); reflexivity);
    try (f_equal; apply (IHi _ _ _ Hck Hk)).
  - unfold lift_cidx, ren_lift. cbn [ren_cidx]. destruct (Nat.ltb_spec x c).
    + repeat (rw_nat_bool; cbv iota); cbn; rw_nat_bool; reflexivity.
    + destruct (lt_eq_lt_dec x k) as [[Hlt | ->] | Hgt]; repeat (rw_nat_bool; cbv iota); try reflexivity;
        cbn; rw_nat_bool; f_equal; lia.
  - nat_bool_hyps. unfold lift_cidx, ren_lift. cbn [ren_cidx].
    destruct (Nat.ltb_spec b c); [repeat (rw_nat_bool; cbv iota); cbn; rw_nat_bool; reflexivity |].
    destruct (lt_eq_lt_dec b k) as [[Hlt | ->] | Hgt]; [| exfalso; lia |];
      repeat (rw_nat_bool; cbv iota); cbn; rw_nat_bool; f_equal; lia.
  - nat_bool_hyps. unfold lift_cidx, ren_lift. cbn [ren_cidx].
    destruct (Nat.ltb_spec p c); [repeat (rw_nat_bool; cbv iota); cbn; rw_nat_bool; reflexivity |].
    destruct (lt_eq_lt_dec p k) as [[Hlt | ->] | Hgt]; [| exfalso; lia |];
      repeat (rw_nat_bool; cbv iota); cbn; rw_nat_bool; f_equal; lia.
  - nat_bool_hyps. unfold lift_cidx, ren_lift. cbn [ren_cidx].
    destruct (Nat.ltb_spec p c); [repeat (rw_nat_bool; cbv iota); cbn; rw_nat_bool; reflexivity |].
    destruct (lt_eq_lt_dec p k) as [[Hlt | ->] | Hgt]; [| exfalso; lia |];
      repeat (rw_nat_bool; cbv iota); cbn; rw_nat_bool; f_equal; lia.
  - apply orb_false_iff in Hk as [Hk12 Hk3]; apply orb_false_iff in Hk12 as [Hk1 Hk2]; nat_bool_hyps.
    assert (Hren : forall (u : cidx D), ren_cidx (ren_shift (ren_lift c 1)) u = lift_cidx (S c) 1 u).
    { intro u. unfold lift_cidx. apply ren_cidx_ext. intros [| y]; unfold ren_lift; cbn; rw_nat_bool; try reflexivity; destruct (Nat.ltb_spec y c); rw_nat_bool; reflexivity. }
    rewrite !Hren. rewrite lift_cidx_comm_01.
    rewrite (IHi1 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk2), (IHi2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk3).
    unfold ren_lift at 1 3. destruct (Nat.ltb_spec s c);
      [repeat (rw_nat_bool; cbv iota); unfold ren_lift; rw_nat_bool; reflexivity |].
    destruct (lt_eq_lt_dec s k) as [[Hlt | ->] | Hgt]; [| exfalso; lia |];
      repeat (rw_nat_bool; cbv iota); unfold ren_lift; repeat (rw_nat_bool; cbv iota); f_equal; lia.
Qed.

Lemma subst_cidx_in_cty_lift_1_comm_gen : forall (D : JoinDomain) (T : cty D) (val : cidx D) c k,
  c <= k ->
  cty_uses_kinds true false false false false false false k T = false ->
  subst_cidx_in_cty (S k) (lift_cidx c 1 val) (lift_cty c 1 T) =
  lift_cty c 1 (subst_cidx_in_cty k val T).
Proof.
  intros D T. induction T using cty_ind_nested; intros val c k Hck Hk; cbn in *; try reflexivity;
    try (f_equal; apply (IHT _ _ _ Hck Hk));
    try (apply orb_false_iff in Hk as [Hk1 Hk2]; rewrite (IHT1 _ _ _ Hck Hk1), (IHT2 _ _ _ Hck Hk2); reflexivity).
  - apply orb_false_iff in Hk as [Hk1 Hk2].
    repeat match goal with |- context [ren_cidx (ren_lift c 1) ?u] => change (ren_cidx (ren_lift c 1) u) with (lift_cidx c 1 u) end.
    rewrite (IHT _ _ _ Hck Hk1), (subst_cidx_lift_1_comm_gen D len val c k Hck Hk2). reflexivity.
  - nat_bool_hyps. try unfold lift_cty; unfold ren_lift. cbn [ren_cty].
    destruct (Nat.ltb_spec x c); [repeat (rw_nat_bool; cbv iota); cbn; rw_nat_bool; reflexivity |].
    destruct (lt_eq_lt_dec x k) as [[Hlt | ->] | Hgt]; [| exfalso; lia |];
      repeat (rw_nat_bool; cbv iota); cbn; rw_nat_bool; f_equal; lia.
  - nat_bool_hyps. try unfold lift_cty; unfold ren_lift. cbn [ren_cty].
    destruct (Nat.ltb_spec b c); [repeat (rw_nat_bool; cbv iota); cbn; rw_nat_bool; reflexivity |].
    destruct (lt_eq_lt_dec b k) as [[Hlt | ->] | Hgt]; [| exfalso; lia |];
      repeat (rw_nat_bool; cbv iota); cbn; rw_nat_bool; f_equal; lia.
  - apply orb_false_iff in Hk as [Hk1 Hk2]. rewrite (IHT1 _ _ _ Hck Hk1).
    assert (Hren : forall (U : cty D), ren_cty (ren_shift (ren_lift c 1)) U = lift_cty (S c) 1 U).
    { intro U. unfold lift_cty. apply ren_cty_ext. intros [| y]; unfold ren_lift; cbn; rw_nat_bool; try reflexivity; destruct (Nat.ltb_spec y c); rw_nat_bool; reflexivity. }
    rewrite !Hren, lift_cidx_comm_01.
    rewrite (IHT2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk2). reflexivity.
  - apply orb_false_iff in Hk as [Hk1 Hk2]. rewrite (IHT1 _ _ _ Hck Hk1).
    assert (Hren : forall (U : cty D), ren_cty (ren_shift (ren_lift c 1)) U = lift_cty (S c) 1 U).
    { intro U. unfold lift_cty. apply ren_cty_ext. intros [| y]; unfold ren_lift; cbn; rw_nat_bool; try reflexivity; destruct (Nat.ltb_spec y c); rw_nat_bool; reflexivity. }
    rewrite !Hren, lift_cidx_comm_01.
    rewrite (IHT2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hk2). reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Hk as [Hk1 Hkr].
    rewrite (H2 _ _ _ Hck Hk1), (IHf H3 Hkr). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Hk as [Hk1 Hk2].
    repeat match goal with |- context [ren_cidx (ren_lift c 1) ?u] => change (ren_cidx (ren_lift c 1) u) with (lift_cidx c 1 u) end.
    rewrite (subst_cidx_lift_1_comm_gen D idx val c k Hck Hk1), (IH Hk2). reflexivity.
Qed.

Lemma lift_cidx_0_0 : forall {D : JoinDomain} (i : cidx D), lift_cidx 0 0 i = i.
Proof.
  intros D i. unfold lift_cidx. transitivity (ren_cidx (fun x => x) i);
    [apply ren_cidx_ext; intro y; unfold ren_lift; destruct (y <? 0) eqn:E; nat_bool_hyps; lia | apply ren_cidx_id].
Qed.

Lemma lift_cty_0_0 : forall {D : JoinDomain} (T : cty D), lift_cty 0 0 T = T.
Proof.
  intros D T. unfold lift_cty. transitivity (ren_cty (fun x => x) T);
    [apply ren_cty_ext; intro y; unfold ren_lift; destruct (y <? 0) eqn:E; nat_bool_hyps; lia | apply ren_cty_id].
Qed.

Lemma subst_cidx_lift_cty_comm : forall (D : JoinDomain) m k (val : cidx D) (T : cty D),
  cty_uses_kinds true false false false false false false k T = false ->
  subst_cidx_in_cty (m + k) (lift_cidx 0 m val) (lift_cty 0 m T) =
  lift_cty 0 m (subst_cidx_in_cty k val T).
Proof.
  intros D m. induction m as [| m IH]; intros k val T HT.
  - cbn. rewrite !lift_cidx_0_0, !lift_cty_0_0. reflexivity.
  - change (S m + k) with (S (m + k)).
    rewrite <- lift_cidx_add with (a := 1) (b := m).
    rewrite <- lift_cty_add with (a := 1) (b := m).
    assert (HTm : cty_uses_kinds true false false false false false false (m + k) (lift_cty 0 m T) = false).
    { unfold lift_cty. eapply cty_uses_kinds_ren_gen; [| exact HT].
      intro y. unfold ren_lift. destruct (y <? 0) eqn:Ey; nat_bool_hyps; lia. }
    rewrite (subst_cidx_in_cty_lift_1_comm_gen D (lift_cty 0 m T) (lift_cidx 0 m val) 0 (m + k) ltac:(lia) HTm).
    rewrite (IH k val T HT), lift_cty_add. reflexivity.
Qed.

(* Commutation of subst_cidx with dependent specialization functions *)

Lemma spec_pair_body_cidx_as_lift : forall (D : JoinDomain) (u : cidx D) c,
  cidx_uses_kinds true true false false true c u = false ->
  spec_pair_body_cidx c u = lift_cidx c 1 u.
Proof.
  intros D u. induction u; intros c Hu; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hu as [H1 H2]; rewrite (IHu1 _ H1), (IHu2 _ H2); reflexivity);
    try (f_equal; apply (IHu _ Hu)).
  - unfold lift_cidx, ren_lift. cbn. destruct (x <? c); [reflexivity | f_equal; lia].
  - unfold lift_cidx, ren_lift. cbn. destruct (b <? c); [reflexivity | f_equal; lia].
  - nat_bool_hyps. unfold lift_cidx, ren_lift. cbn. rewrite (proj2 (Nat.eqb_neq _ _) Hu). destruct (p <? c); [reflexivity | f_equal; lia].
  - nat_bool_hyps. unfold lift_cidx, ren_lift. cbn. rewrite (proj2 (Nat.eqb_neq _ _) Hu). destruct (p <? c); [reflexivity | f_equal; lia].
  - apply orb_false_iff in Hu as [H2 H3].
    assert (Hren : forall (w : cidx D), ren_cidx (ren_shift (ren_lift c 1)) w = lift_cidx (S c) 1 w).
    { intro w. unfold lift_cidx. apply ren_cidx_ext. intros [| y]; unfold ren_lift; cbn; rw_nat_bool; try reflexivity;
        destruct (Nat.ltb_spec y c); rw_nat_bool; reflexivity. }
    unfold lift_cidx; cbn. rewrite !Hren, (IHu1 (S c) H2), (IHu2 (S c) H3).
    f_equal; unfold ren_lift; destruct (s <? c); [reflexivity | lia].
Qed.

Lemma cidx_uses_kinds_ren_any : forall (D : JoinDomain) b1 b2 b3 b4 b5 (i : cidx D) k k' r,
  (forall x, r x = k' -> x = k) ->
  cidx_uses_kinds b1 b2 b3 b4 b5 k i = false ->
  cidx_uses_kinds b1 b2 b3 b4 b5 k' (ren_cidx r i) = false.
Proof.
  intros D b1 b2 b3 b4 b5 i.
  induction i; intros k k' r Hr Hu; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hu as [H1 H2]; rewrite (IHi1 _ _ _ Hr H1), (IHi2 _ _ _ Hr H2); reflexivity);
    try (apply IHi with (k := k); [exact Hr | exact Hu]).
  - destruct b1; [reflexivity |]. destruct (r x =? k') eqn:Heq; [apply Nat.eqb_eq, Hr in Heq; nat_bool_hyps; contradiction | reflexivity].
  - destruct b2; [reflexivity |]. destruct (r b =? k') eqn:Heq; [apply Nat.eqb_eq, Hr in Heq; nat_bool_hyps; contradiction | reflexivity].
  - destruct b3; [reflexivity |]. destruct (r p =? k') eqn:Heq; [apply Nat.eqb_eq, Hr in Heq; nat_bool_hyps; contradiction | reflexivity].
  - destruct b4; [reflexivity |]. destruct (r p =? k') eqn:Heq; [apply Nat.eqb_eq, Hr in Heq; nat_bool_hyps; contradiction | reflexivity].
  - apply orb_false_iff in Hu as [Hu12 Hu3]. apply orb_false_iff in Hu12 as [Hu1 Hu2].
    assert (Hs : (if b5 then false else r s =? k') = false).
    { destruct b5; [reflexivity |]. destruct (r s =? k') eqn:Heq; [apply Nat.eqb_eq, Hr in Heq; nat_bool_hyps; contradiction | reflexivity]. }
    assert (Hrs : forall x, ren_shift r x = S k' -> x = S k).
    { intros [| y] Hy; cbn in Hy; [discriminate | f_equal; apply Hr; lia]. }
    rewrite Hs, (IHi1 _ _ _ Hrs Hu2), (IHi2 _ _ _ Hrs Hu3). reflexivity.
Qed.

Lemma subst_cidx_spec_pair_body : forall (D : JoinDomain) (T : cty D) (val : cidx D) c k,
  S c <= k ->
  cidx_uses_kinds true true false false true c val = false ->
  cty_uses_kinds true false false false false false false k T = false ->
  subst_cidx_in_cty (S k) (lift_cidx c 1 val) (spec_pair_body_cty c T) =
  spec_pair_body_cty c (subst_cidx_in_cty k val T).
Proof.
  intros D T.
  assert (Hci : forall (i : cidx D) val c k, S c <= k ->
    cidx_uses_kinds true true false false true c val = false ->
    cidx_uses_kinds true false false false false k i = false ->
    subst_cidx (S k) (lift_cidx c 1 val) (spec_pair_body_cidx c i) =
    spec_pair_body_cidx c (subst_cidx k val i)).
  { induction i; intros val c k Hck Hv Hk; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hk as [Hk1 Hk2]; rewrite (IHi1 _ _ _ Hck Hv Hk1), (IHi2 _ _ _ Hck Hv Hk2); reflexivity);
      try (f_equal; apply (IHi _ _ _ Hck Hv Hk)).
    - destruct (Nat.ltb_spec x c), (lt_eq_lt_dec x k) as [[Hlt | ->] | Hgt];
        repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota);
        try reflexivity; try (symmetry; apply spec_pair_body_cidx_as_lift; exact Hv);
        try (exfalso; lia); unfold lift_cidx, ren_lift; rw_nat_bool; f_equal; lia.
    - nat_bool_hyps. destruct (Nat.ltb_spec b c), (lt_eq_lt_dec b k) as [[Hlt | ->] | Hgt];
        repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota);
        try (destruct (Nat.ltb_spec (_ - 1) c); [lia |]);
        try (destruct (Nat.eqb_spec (_ - 1) c); [lia |]);
        repeat (rw_nat_bool; cbv iota);
        try reflexivity; try (exfalso; lia); f_equal; lia.
    - nat_bool_hyps. destruct (Nat.eq_dec p c) as [-> | Hne];
        [repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); reflexivity |].
      destruct (Nat.ltb_spec p c), (lt_eq_lt_dec p k) as [[Hlt | ->] | Hgt];
        repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota);
        try (destruct (Nat.ltb_spec (_ - 1) c); [lia |]);
        try (destruct (Nat.eqb_spec (_ - 1) c); [lia |]);
        repeat (rw_nat_bool; cbv iota);
        try reflexivity; try (exfalso; lia); f_equal; lia.
    - nat_bool_hyps. destruct (Nat.eq_dec p c) as [-> | Hne];
        [repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); reflexivity |].
      destruct (Nat.ltb_spec p c), (lt_eq_lt_dec p k) as [[Hlt | ->] | Hgt];
        repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota);
        try (destruct (Nat.ltb_spec (_ - 1) c); [lia |]);
        try (destruct (Nat.eqb_spec (_ - 1) c); [lia |]);
        repeat (rw_nat_bool; cbv iota);
        try reflexivity; try (exfalso; lia); f_equal; lia.
    - apply orb_false_iff in Hk as [Hk12 Hk3]; apply orb_false_iff in Hk12 as [Hk1 Hk2]; nat_bool_hyps.
      rewrite lift_cidx_comm_01.
      assert (Hv' : cidx_uses_kinds true true false false true (S c) (lift_cidx 0 1 val) = false).
      { unfold lift_cidx. eapply cidx_uses_kinds_ren_any; [| exact Hv].
        intro y. unfold ren_lift. destruct (y <? 0) eqn:Ey; nat_bool_hyps; lia. }
      rewrite (IHi1 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hv' Hk2),
              (IHi2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hv' Hk3).
      destruct (Nat.ltb_spec s c), (lt_eq_lt_dec s k) as [[Hlt | ->] | Hgt];
        repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota);
        try (destruct (Nat.ltb_spec (_ - 1) c); [lia |]);
        try (destruct (Nat.eqb_spec (_ - 1) c); [lia |]);
        repeat (rw_nat_bool; cbv iota);
        try reflexivity; try (exfalso; lia); f_equal; lia. }
  induction T using cty_ind_nested; intros val c k Hck Hv Hk; cbn in *; try reflexivity;
    try (f_equal; apply (IHT _ _ _ Hck Hv Hk));
    try (apply orb_false_iff in Hk as [Hk1 Hk2]; rewrite (IHT1 _ _ _ Hck Hv Hk1), (IHT2 _ _ _ Hck Hv Hk2); reflexivity).
  - apply orb_false_iff in Hk as [Hk1 Hk2]. rewrite (IHT _ _ _ Hck Hv Hk1), (Hci len val c k Hck Hv Hk2). reflexivity.
  - nat_bool_hyps. destruct (Nat.ltb_spec x c), (lt_eq_lt_dec x k) as [[Hlt | ->] | Hgt];
      repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota);
      try (destruct (Nat.ltb_spec (_ - 1) c); [lia |]);
      try (destruct (Nat.eqb_spec (_ - 1) c); [lia |]);
      repeat (rw_nat_bool; cbv iota);
      try reflexivity; try (exfalso; lia); f_equal; lia.
  - nat_bool_hyps. destruct (Nat.ltb_spec b c), (lt_eq_lt_dec b k) as [[Hlt | ->] | Hgt];
      repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota);
      try (destruct (Nat.ltb_spec (_ - 1) c); [lia |]);
      try (destruct (Nat.eqb_spec (_ - 1) c); [lia |]);
      repeat (rw_nat_bool; cbv iota);
      try reflexivity; try (exfalso; lia); f_equal; lia.
  - apply orb_false_iff in Hk as [Hk1 Hk2].
    assert (Hv' : cidx_uses_kinds true true false false true (S c) (lift_cidx 0 1 val) = false).
    { unfold lift_cidx. eapply cidx_uses_kinds_ren_any; [| exact Hv].
      intro y. unfold ren_lift. destruct (y <? 0) eqn:Ey; nat_bool_hyps; lia. }
    rewrite (IHT1 _ _ _ Hck Hv Hk1), lift_cidx_comm_01, (IHT2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hv' Hk2). reflexivity.
  - apply orb_false_iff in Hk as [Hk1 Hk2].
    assert (Hv' : cidx_uses_kinds true true false false true (S c) (lift_cidx 0 1 val) = false).
    { unfold lift_cidx. eapply cidx_uses_kinds_ren_any; [| exact Hv].
      intro y. unfold ren_lift. destruct (y <? 0) eqn:Ey; nat_bool_hyps; lia. }
    rewrite (IHT1 _ _ _ Hck Hv Hk1), lift_cidx_comm_01, (IHT2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) Hv' Hk2). reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Hk as [Hk1 Hkr]. rewrite (H2 _ _ _ Hck Hv Hk1), (IHf H3 Hkr). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Hk as [Hk1 Hk2]. rewrite (Hci idx val c k Hck Hv Hk1), (IH Hk2). reflexivity.
Qed.

Definition r_var (c y x : nat) : nat :=
  Nat.iter c ren_shift (fun i => match i with 0 => y | S i' => i' end) x.

Lemma r_var_spec : forall c y x,
  (x < c -> r_var c y x = x) /\
  (x = c -> r_var c y x = c + y) /\
  (x > c -> r_var c y x = x - 1).
Proof.
  intros c y. induction c as [| c IH]; intros x; unfold r_var in *.
  - cbn. repeat split; [lia | intros ->; reflexivity | destruct x; lia].
  - change (Nat.iter (S c) ren_shift (fun i => match i with 0 => y | S i' => i' end) x)
      with (ren_shift (Nat.iter c ren_shift (fun i => match i with 0 => y | S i' => i' end)) x).
    destruct x as [| x']; cbn; [repeat split; lia |].
    destruct (IH x') as [H1 [H2 H3]].
    repeat split; intro H; [f_equal; apply H1; lia | rewrite H2; lia | pose proof (H3 ltac:(lia)); lia].
Qed.

Lemma r_var_lt : forall c y x, x < c -> r_var c y x = x.
Proof. intros c y x H. exact (proj1 (r_var_spec c y x) H). Qed.

Lemma r_var_eq : forall c y, r_var c y c = c + y.
Proof. intros c y. exact (proj1 (proj2 (r_var_spec c y c)) eq_refl). Qed.

Lemma r_var_gt : forall c y x, x > c -> r_var c y x = x - 1.
Proof. intros c y x H. exact (proj2 (proj2 (r_var_spec c y x)) H). Qed.

Lemma subst_cidx_r_var_comm_gen : forall (D : JoinDomain) (i val : cidx D) c y k,
  y <> k ->
  cidx_uses_kinds true false false false false (c + S k) i = false ->
  subst_cidx (c + k) (lift_cidx 0 c val) (ren_cidx (r_var c y) i) =
  ren_cidx (r_var c (if y <? k then y else y - 1)) (subst_cidx (c + S k) (lift_cidx 0 (S c) val) i).
Proof.
  intros D i. induction i; intros val c y k Hne Hu; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hu as [Hu1 Hu2]; rewrite (IHi1 _ _ _ _ Hne Hu1), (IHi2 _ _ _ _ Hne Hu2); reflexivity);
    try (f_equal; apply (IHi _ _ _ _ Hne Hu)).
  - destruct (lt_eq_lt_dec x c) as [[Hlt | ->] | Hgt].
    + rewrite r_var_lt by exact Hlt. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_lt by exact Hlt. reflexivity.
    + rewrite r_var_eq. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_eq.
      destruct (Nat.ltb_spec y k); rw_nat_bool; [reflexivity | f_equal; lia].
    + rewrite r_var_gt by exact Hgt.
      destruct (lt_eq_lt_dec x (c + S k)) as [[Hlt' | ->] | Hgt'].
      * repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_gt by exact Hgt. reflexivity.
      * replace (c + S k - 1) with (c + k) by lia. repeat (rw_nat_bool; cbv iota).
        unfold lift_cidx. rewrite ren_cidx_comp. apply ren_cidx_ext.
        intro w. unfold ren_lift. destruct (w <? 0) eqn:Ew; nat_bool_hyps; [lia |].
        rewrite r_var_gt by lia. lia.
      * repeat (rw_nat_bool; cbv iota). cbn. rewrite !r_var_gt by lia. f_equal; lia.
  - nat_bool_hyps. destruct (lt_eq_lt_dec b c) as [[Hlt | ->] | Hgt].
    + rewrite r_var_lt by exact Hlt. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_lt by exact Hlt. reflexivity.
    + rewrite r_var_eq. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_eq.
      destruct (Nat.ltb_spec y k); rw_nat_bool; [reflexivity | f_equal; lia].
    + rewrite r_var_gt by exact Hgt.
      destruct (lt_eq_lt_dec b (c + S k)) as [[Hlt' | ->] | Hgt']; try lia.
      * repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_gt by exact Hgt. reflexivity.
      * repeat (rw_nat_bool; cbv iota). cbn. rewrite !r_var_gt by lia. f_equal; lia.
  - nat_bool_hyps. destruct (lt_eq_lt_dec p c) as [[Hlt | ->] | Hgt].
    + rewrite r_var_lt by exact Hlt. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_lt by exact Hlt. reflexivity.
    + rewrite r_var_eq. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_eq.
      destruct (Nat.ltb_spec y k); rw_nat_bool; [reflexivity | f_equal; lia].
    + rewrite r_var_gt by exact Hgt.
      destruct (lt_eq_lt_dec p (c + S k)) as [[Hlt' | ->] | Hgt']; try lia.
      * repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_gt by exact Hgt. reflexivity.
      * repeat (rw_nat_bool; cbv iota). cbn. rewrite !r_var_gt by lia. f_equal; lia.
  - nat_bool_hyps. destruct (lt_eq_lt_dec p c) as [[Hlt | ->] | Hgt].
    + rewrite r_var_lt by exact Hlt. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_lt by exact Hlt. reflexivity.
    + rewrite r_var_eq. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_eq.
      destruct (Nat.ltb_spec y k); rw_nat_bool; [reflexivity | f_equal; lia].
    + rewrite r_var_gt by exact Hgt.
      destruct (lt_eq_lt_dec p (c + S k)) as [[Hlt' | ->] | Hgt']; try lia.
      * repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_gt by exact Hgt. reflexivity.
      * repeat (rw_nat_bool; cbv iota). cbn. rewrite !r_var_gt by lia. f_equal; lia.
  - apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
    assert (Hc1 : lift_cidx 0 1 (lift_cidx 0 c val) = lift_cidx 0 (S c) val) by (rewrite lift_cidx_add; reflexivity).
    assert (Hc2 : lift_cidx 0 1 (lift_cidx 0 (S c) val) = lift_cidx 0 (S (S c)) val) by (rewrite lift_cidx_add; reflexivity).
    change (ren_shift (r_var c y)) with (r_var (S c) y).
    change (ren_shift (r_var c (if y <? k then y else y - 1))) with (r_var (S c) (if y <? k then y else y - 1)).
    replace (S (c + S k)) with (S c + S k) in H2, H3 by lia.
    destruct (lt_eq_lt_dec s c) as [[Hlt | ->] | Hgt].
    + rewrite r_var_lt by exact Hlt. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_lt by exact Hlt.
      f_equal; [rewrite Hc1, Hc2; apply (IHi1 val (S c) y k Hne H2) | rewrite Hc1, Hc2; apply (IHi2 val (S c) y k Hne H3)].
    + rewrite r_var_eq. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_eq.
      f_equal; [destruct (Nat.eqb_spec (c + y) (c + k)); [lia |];
                destruct (Nat.ltb_spec (c + y) (c + k)), (Nat.ltb_spec y k);
                repeat (rw_nat_bool; cbv iota); try reflexivity; lia |
                rewrite Hc1, Hc2; apply (IHi1 val (S c) y k Hne H2) |
                rewrite Hc1, Hc2; apply (IHi2 val (S c) y k Hne H3)].
    + rewrite r_var_gt by exact Hgt.
      destruct (lt_eq_lt_dec s (c + S k)) as [[Hlt' | ->] | Hgt']; try lia.
      * repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_gt by exact Hgt.
        f_equal; [rewrite Hc1, Hc2; apply (IHi1 val (S c) y k Hne H2) | rewrite Hc1, Hc2; apply (IHi2 val (S c) y k Hne H3)].
      * destruct (Nat.ltb_spec s (c + S k)), (Nat.eqb_spec s (c + S k)); [lia | lia | lia |].
        destruct (Nat.ltb_spec (s - 1) (c + k)), (Nat.eqb_spec (s - 1) (c + k)); [lia | lia | lia |].
        repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_gt by lia.
        f_equal; [rewrite Hc1, Hc2; apply (IHi1 val (S c) y k Hne H2) | rewrite Hc1, Hc2; apply (IHi2 val (S c) y k Hne H3)].
Qed.

Lemma subst_cidx_ren_var_comm : forall (D : JoinDomain) (T : cty D) (val : cidx D) y k,
  y <> k ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  subst_cidx_in_cty k val (subst_var_in_cty 0 y T) =
  subst_var_in_cty 0 (if y <? k then y else y - 1) (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) T).
Proof.
  intros D T val y k Hne Hu.
  assert (Hgen : forall (T0 : cty D) c val0 y0 k0, y0 <> k0 ->
    cty_uses_kinds true false false false false false false (c + S k0) T0 = false ->
    subst_cidx_in_cty (c + k0) (lift_cidx 0 c val0) (ren_cty (r_var c y0) T0) =
    ren_cty (r_var c (if y0 <? k0 then y0 else y0 - 1))
            (subst_cidx_in_cty (c + S k0) (lift_cidx 0 (S c) val0) T0)).
  { induction T0 using cty_ind_nested; intros c val0 y0 k0 Hnk Htk; cbn in *; try reflexivity;
      try (f_equal; apply (IHT0 _ _ _ _ Hnk Htk));
      try (apply orb_false_iff in Htk as [H1 H2]; rewrite (IHT0_1 _ _ _ _ Hnk H1), (IHT0_2 _ _ _ _ Hnk H2); reflexivity).
    - apply orb_false_iff in Htk as [H1 H2].
      rewrite (IHT0 _ _ _ _ Hnk H1), (subst_cidx_r_var_comm_gen D len val0 c y0 k0 Hnk H2). reflexivity.
    - nat_bool_hyps. destruct (lt_eq_lt_dec x c) as [[Hlt | ->] | Hgt].
      + rewrite r_var_lt by exact Hlt. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_lt by exact Hlt. reflexivity.
      + rewrite r_var_eq. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_eq.
        destruct (Nat.ltb_spec y0 k0); rw_nat_bool; [reflexivity | f_equal; lia].
      + rewrite r_var_gt by exact Hgt.
        destruct (lt_eq_lt_dec x (c + S k0)) as [[Hlt' | ->] | Hgt']; try lia;
          repeat (rw_nat_bool; cbv iota); cbn; rewrite !r_var_gt by lia; f_equal; lia.
    - nat_bool_hyps. destruct (lt_eq_lt_dec b c) as [[Hlt | ->] | Hgt].
      + rewrite r_var_lt by exact Hlt. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_lt by exact Hlt. reflexivity.
      + rewrite r_var_eq. repeat (rw_nat_bool; cbv iota). cbn. rewrite r_var_eq.
        destruct (Nat.ltb_spec y0 k0); rw_nat_bool; [reflexivity | f_equal; lia].
      + rewrite r_var_gt by exact Hgt.
        destruct (lt_eq_lt_dec b (c + S k0)) as [[Hlt' | ->] | Hgt']; try lia;
          repeat (rw_nat_bool; cbv iota); cbn; rewrite !r_var_gt by lia; f_equal; lia.
    - apply orb_false_iff in Htk as [H1 H2]. rewrite (IHT0_1 _ _ _ _ Hnk H1).
      change (ren_shift (r_var c y0)) with (r_var (S c) y0).
      change (ren_shift (r_var c (if y0 <? k0 then y0 else y0 - 1))) with (r_var (S c) (if y0 <? k0 then y0 else y0 - 1)).
      rewrite !lift_cidx_add. replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
      replace (S (c + k0)) with (S c + k0) by lia.
      replace (S (c + S k0)) with (S c + S k0) in H2 |- * by lia.
      rewrite (IHT0_2 (S c) val0 y0 k0 Hnk H2). reflexivity.
    - apply orb_false_iff in Htk as [H1 H2]. rewrite (IHT0_1 _ _ _ _ Hnk H1).
      change (ren_shift (r_var c y0)) with (r_var (S c) y0).
      change (ren_shift (r_var c (if y0 <? k0 then y0 else y0 - 1))) with (r_var (S c) (if y0 <? k0 then y0 else y0 - 1)).
      rewrite !lift_cidx_add. replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
      replace (S (c + k0)) with (S c + k0) by lia.
      replace (S (c + S k0)) with (S c + S k0) in H2 |- * by lia.
      rewrite (IHT0_2 (S c) val0 y0 k0 Hnk H2). reflexivity.
    - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
      inversion H; subst; cbn in H2. apply orb_false_iff in Htk as [H1 Hkr]. rewrite (H2 _ _ _ _ Hnk H1), (IHf H3 Hkr). reflexivity.
    - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
      apply orb_false_iff in Htk as [H1 H2]. rewrite (subst_cidx_r_var_comm_gen D idx val0 c y0 k0 Hnk H1), (IH H2). reflexivity. }
  pose proof (Hgen T 0 val y k Hne Hu) as Hres.
  cbn in Hres. rewrite lift_cidx_0_0 in Hres. exact Hres.
Qed.

Lemma subst_cidx_lift_cidx_comm : forall (D : JoinDomain) m k (val i : cidx D),
  cidx_uses_kinds true false false false false k i = false ->
  subst_cidx (m + k) (lift_cidx 0 m val) (lift_cidx 0 m i) =
  lift_cidx 0 m (subst_cidx k val i).
Proof.
  intros D m. induction m as [| m IH]; intros k val i Hi.
  - cbn. rewrite !lift_cidx_0_0. reflexivity.
  - change (S m + k) with (S (m + k)).
    do 2 rewrite <- lift_cidx_add with (a := 1) (b := m).
    assert (Him : cidx_uses_kinds true false false false false (m + k) (lift_cidx 0 m i) = false).
    { unfold lift_cidx. eapply cidx_uses_kinds_ren_gen; [| exact Hi].
      intro y. unfold ren_lift. destruct (y <? 0) eqn:Ey; nat_bool_hyps; lia. }
    rewrite (subst_cidx_lift_1_comm_gen D (lift_cidx 0 m i) (lift_cidx 0 m val) 0 (m + k) ltac:(lia) Him).
    rewrite (IH k val i Hi), lift_cidx_add. reflexivity.
Qed.

Lemma cidx_ren_above_rel : forall c0 (r1 r2 : nat -> nat),
  (forall y, (r1 y < c0 /\ r2 y = r1 y) \/ (r1 y > c0 /\ r2 y = r1 y - 1)) ->
  forall y, (ren_shift r1 y < S c0 /\ ren_shift r2 y = ren_shift r1 y) \/ (ren_shift r1 y > S c0 /\ ren_shift r2 y = ren_shift r1 y - 1).
Proof.
  intros c0 r1 r2 H [| y]; cbn; [left; split; lia |].
  destruct (H y) as [[Hlt Heq] | [Hgt Heq]]; [left; split; lia | right; split; lia].
Qed.

Lemma ren_lift_S_shift : forall c0 y,
  (ren_lift 0 (S c0) y < c0 /\ ren_lift 0 c0 y = ren_lift 0 (S c0) y) \/
  (ren_lift 0 (S c0) y > c0 /\ ren_lift 0 c0 y = ren_lift 0 (S c0) y - 1).
Proof.
  intros c0 y. unfold ren_lift. destruct (y <? 0) eqn:Ey; nat_bool_hyps; [lia | right; split; lia].
Qed.

Lemma subst_pair_cidx_lift_cancel : forall (D : JoinDomain) c0 (fi si v : cidx D),
  subst_pair_cidx c0 fi si (lift_cidx 0 (S c0) v) = lift_cidx 0 c0 v.
Proof.
  intros D c0 fi si v.
  assert (Hgen : forall (u fi0 si0 : cidx D) c r1 r2,
    (forall y, (r1 y < c /\ r2 y = r1 y) \/ (r1 y > c /\ r2 y = r1 y - 1)) ->
    subst_pair_cidx c fi0 si0 (ren_cidx r1 u) = ren_cidx r2 u).
  { induction u; intros fi0 si0 c r1 r2 H; cbn in *; try reflexivity;
      try (rewrite (IHu1 _ _ _ _ _ H), (IHu2 _ _ _ _ _ H); reflexivity);
      try (f_equal; apply (IHu _ _ _ _ _ H));
      try (destruct (H x) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota); f_equal; lia);
      try (destruct (H b) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota); f_equal; lia);
      try (destruct (H p) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota); f_equal; lia).
    destruct (H s) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota);
      rewrite (IHu1 (lift_cidx 0 1 fi0) (lift_cidx 0 1 si0) (S c) _ _ (cidx_ren_above_rel c r1 r2 H)),
              (IHu2 (lift_cidx 0 1 fi0) (lift_cidx 0 1 si0) (S c) _ _ (cidx_ren_above_rel c r1 r2 H));
      f_equal; lia. }
  apply (Hgen v fi si c0 _ _ (ren_lift_S_shift c0)).
Qed.

Lemma subst_box_nat_cidx_lift_cancel : forall (D : JoinDomain) c0 q (bi v : cidx D),
  subst_box_nat_cidx c0 q bi (lift_cidx 0 (S c0) v) = lift_cidx 0 c0 v.
Proof.
  intros D c0 q bi v.
  assert (Hgen : forall (u bi0 : cidx D) c r1 r2,
    (forall y, (r1 y < c /\ r2 y = r1 y) \/ (r1 y > c /\ r2 y = r1 y - 1)) ->
    subst_box_nat_cidx c q bi0 (ren_cidx r1 u) = ren_cidx r2 u).
  { induction u; intros bi0 c r1 r2 H; cbn in *; try reflexivity;
      try (rewrite (IHu1 _ _ _ _ H), (IHu2 _ _ _ _ H); reflexivity);
      try (f_equal; apply (IHu _ _ _ _ H));
      try (destruct (H x) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota); f_equal; lia);
      try (destruct (H b) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota); f_equal; lia);
      try (destruct (H p) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota); f_equal; lia).
    destruct (H s) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota);
      rewrite (IHu1 (lift_cidx 0 1 bi0) (S c) _ _ (cidx_ren_above_rel c r1 r2 H)),
              (IHu2 (lift_cidx 0 1 bi0) (S c) _ _ (cidx_ren_above_rel c r1 r2 H));
      f_equal; lia. }
  apply (Hgen v bi c0 _ _ (ren_lift_S_shift c0)).
Qed.

Lemma subst_tvar_in_cidx_lift_cancel : forall (D : JoinDomain) c0 (v : cidx D),
  subst_tvar_in_cidx c0 (lift_cidx 0 (S c0) v) = lift_cidx 0 c0 v.
Proof.
  intros D c0 v.
  assert (Hgen : forall (u : cidx D) c r1 r2,
    (forall y, (r1 y < c /\ r2 y = r1 y) \/ (r1 y > c /\ r2 y = r1 y - 1)) ->
    subst_tvar_in_cidx c (ren_cidx r1 u) = ren_cidx r2 u).
  { induction u; intros c r1 r2 H; cbn in *; try reflexivity;
      try (rewrite (IHu1 _ _ _ H), (IHu2 _ _ _ H); reflexivity);
      try (f_equal; apply (IHu _ _ _ H));
      try (destruct (H x) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota); f_equal; lia);
      try (destruct (H b) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota); f_equal; lia);
      try (destruct (H p) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota); f_equal; lia).
    destruct (H s) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota);
      rewrite (IHu1 (S c) _ _ (cidx_ren_above_rel c r1 r2 H)),
              (IHu2 (S c) _ _ (cidx_ren_above_rel c r1 r2 H));
      f_equal; lia. }
  apply (Hgen v c0 _ _ (ren_lift_S_shift c0)).
Qed.

Lemma subst_sum_cidx_lift_cancel : forall (D : JoinDomain) is_left c0 (vi v : cidx D),
  subst_sum_cidx is_left c0 vi (lift_cidx 0 (S c0) v) = lift_cidx 0 c0 v.
Proof.
  intros D is_left c0 vi v.
  assert (Hgen : forall (u vi0 : cidx D) c r1 r2,
    (forall y, (r1 y < c /\ r2 y = r1 y) \/ (r1 y > c /\ r2 y = r1 y - 1)) ->
    subst_sum_cidx is_left c vi0 (ren_cidx r1 u) = ren_cidx r2 u).
  { induction u; intros vi0 c r1 r2 H; cbn in *; try reflexivity;
      try (rewrite (IHu1 _ _ _ _ H), (IHu2 _ _ _ _ H); reflexivity);
      try (f_equal; apply (IHu _ _ _ _ H));
      try (destruct (H x) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota); f_equal; lia);
      try (destruct (H b) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota); f_equal; lia);
      try (destruct (H p) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota); f_equal; lia).
    destruct (H s) as [[Hlt Heq] | [Hgt Heq]]; repeat (rw_nat_bool; cbv iota);
      rewrite (IHu1 (lift_cidx 0 1 vi0) (S c) _ _ (cidx_ren_above_rel c r1 r2 H)),
              (IHu2 (lift_cidx 0 1 vi0) (S c) _ _ (cidx_ren_above_rel c r1 r2 H));
      f_equal; lia. }
  apply (Hgen v vi c0 _ _ (ren_lift_S_shift c0)).
Qed.

Lemma subst_sum_cidx_ext_scase : forall (D : JoinDomain) is_left b1 b2 b3 b4 (w vi1 vi2 : cidx D) c,
  cidx_uses_kinds b1 b2 b3 b4 false c w = false ->
  subst_sum_cidx is_left c vi1 w = subst_sum_cidx is_left c vi2 w.
Proof.
  intros D is_left b1 b2 b3 b4 w. induction w; intros vi1 vi2 c Hu; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hu as [H1 H2]; rewrite (IHw1 vi1 vi2 c H1), (IHw2 vi1 vi2 c H2); reflexivity);
    try (f_equal; apply (IHw vi1 vi2 c Hu)).
  apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
  destruct (Nat.eq_dec s c) as [-> | Hne]; [exfalso; lia |].
  rw_nat_bool. rewrite (IHw1 (lift_cidx 0 1 vi1) (lift_cidx 0 1 vi2) (S c) H2), (IHw2 (lift_cidx 0 1 vi1) (lift_cidx 0 1 vi2) (S c) H3). reflexivity.
Qed.

Lemma spec_sum_branch_cidx_no_scase : forall (D : JoinDomain) is_left c0 (w : cidx D),
  cidx_uses_kinds true true true true false c0 w = false ->
  spec_sum_branch_cidx is_left c0 w = w.
Proof.
  intros D is_left c0 w. revert c0. induction w; intros c0 Hu; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hu as [H1 H2]; rewrite (IHw1 _ H1), (IHw2 _ H2); reflexivity);
    try (f_equal; apply (IHw _ Hu)).
  apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
  destruct (Nat.eq_dec s c0) as [-> | Hne]; [exfalso; lia |].
  rw_nat_bool. rewrite (IHw1 _ H2), (IHw2 _ H3). reflexivity.
Qed.

Ltac no_if t :=
  match t with
  | context [if _ then _ else _] => fail 1
  | _ => idtac
  end.

Ltac split_nat_cmp :=
  repeat (
    cbv iota in *;
    match goal with
    | |- context [?a <? ?b] => no_if a; no_if b; destruct (Nat.ltb_spec a b); [try lia | try lia]
    | |- context [?a =? ?b] => no_if a; no_if b; destruct (Nat.eqb_spec a b); [try lia | try lia]
    end
  ).

Ltac solve_pair_var v c k :=
  destruct (lt_eq_lt_dec v c) as [[Hlt | Heq] | Hgt];
  [ repeat (rw_nat_bool; cbv iota); split_nat_cmp; cbn; split_nat_cmp;
    repeat (rw_nat_bool; cbv iota); try lia; try reflexivity; f_equal; lia
  | try (subst v || rewrite Heq in * );
    repeat (rw_nat_bool; cbv iota); split_nat_cmp; cbn; split_nat_cmp;
    repeat (rw_nat_bool; cbv iota); try lia; try reflexivity; f_equal; lia
  | repeat (rw_nat_bool; cbv iota); split_nat_cmp; cbn; split_nat_cmp;
    repeat (rw_nat_bool; cbv iota); try lia; try reflexivity; f_equal; lia ].

Lemma subst_cidx_subst_pair_comm_gen : forall (D : JoinDomain) (T : cty D) (fi si val : cidx D) c k,
  (c + k > 0 \/ cty_uses_kinds false true true true true true true c T = false) ->
  cidx_uses_kinds true false false false false k fi = false ->
  cidx_uses_kinds true false false false false k si = false ->
  cty_uses_kinds true false false false false false false (c + S k) T = false ->
  subst_cidx_in_cty (c + k) (lift_cidx 0 c val) (subst_pair_cty c (lift_cidx 0 c fi) (lift_cidx 0 c si) T) =
  subst_pair_cty c (lift_cidx 0 c (subst_cidx k val fi)) (lift_cidx 0 c (subst_cidx k val si))
    (subst_cidx_in_cty (c + S k) (lift_cidx 0 (S c) val) T).
Proof.
  intros D T fi si val c k Hpos Hfi Hsi Huk.
  assert (Hci : forall (i : cidx D) fi0 si0 val0 c0 k0,
    (c0 + k0 > 0 \/ cidx_uses_kinds false true true true true c0 i = false) ->
    cidx_uses_kinds true false false false false k0 fi0 = false ->
    cidx_uses_kinds true false false false false k0 si0 = false ->
    cidx_uses_kinds true false false false false (c0 + S k0) i = false ->
    subst_cidx (c0 + k0) (lift_cidx 0 c0 val0) (subst_pair_cidx c0 (lift_cidx 0 c0 fi0) (lift_cidx 0 c0 si0) i) =
    subst_pair_cidx c0 (lift_cidx 0 c0 (subst_cidx k0 val0 fi0)) (lift_cidx 0 c0 (subst_cidx k0 val0 si0))
      (subst_cidx (c0 + S k0) (lift_cidx 0 (S c0) val0) i)).
  { induction i; intros fi0 si0 val0 c0 k0 Hnz Hf Hs Hu; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hu as [Hu1 Hu2];
           assert (Hnz1 : c0 + k0 > 0 \/ cidx_uses_kinds false true true true true c0 i1 = false)
             by (destruct Hnz as [Hgt | H0]; [left; exact Hgt | right; apply orb_false_iff in H0 as [? ?]; assumption]);
           assert (Hnz2 : c0 + k0 > 0 \/ cidx_uses_kinds false true true true true c0 i2 = false)
             by (destruct Hnz as [Hgt | H0]; [left; exact Hgt | right; apply orb_false_iff in H0 as [? ?]; assumption]);
           rewrite (IHi1 _ _ _ _ _ Hnz1 Hf Hs Hu1), (IHi2 _ _ _ _ _ Hnz2 Hf Hs Hu2); reflexivity);
      try (rewrite (IHi _ _ _ _ _ Hnz Hf Hs Hu); reflexivity).
    - destruct (Nat.eq_dec x (c0 + S k0)) as [-> | Hne];
        [repeat (rw_nat_bool; cbv iota); symmetry; apply subst_pair_cidx_lift_cancel |].
      destruct (Nat.eq_dec x c0) as [-> | Hnec].
      + destruct Hnz as [Hnz | H0]; [| rewrite Nat.eqb_refl in H0; discriminate].
        repeat (rw_nat_bool; cbv iota); split_nat_cmp; cbn; split_nat_cmp;
          repeat (rw_nat_bool; cbv iota); try lia; reflexivity.
      + solve_pair_var x c0 k0.
    - nat_bool_hyps; solve_pair_var b c0 k0.
    - nat_bool_hyps. destruct (Nat.eq_dec p c0) as [-> | Hne].
      + repeat (rw_nat_bool; cbv iota). apply subst_cidx_lift_cidx_comm; exact Hf.
      + solve_pair_var p c0 k0.
    - nat_bool_hyps. destruct (Nat.eq_dec p c0) as [-> | Hne].
      + repeat (rw_nat_bool; cbv iota). apply subst_cidx_lift_cidx_comm; exact Hs.
      + solve_pair_var p c0 k0.
    - apply orb_false_iff in Hu as [Hu12 Hu3]; apply orb_false_iff in Hu12 as [Hu1 Hu2]; nat_bool_hyps.
      rewrite !lift_cidx_add. replace (1 + c0) with (S c0) by lia. replace (1 + S c0) with (S (S c0)) by lia.
      replace (S (c0 + k0)) with (S c0 + k0) by lia.
      replace (S (c0 + S k0)) with (S c0 + S k0) in Hu2, Hu3 |- * by lia.
      rewrite (IHi1 fi0 si0 val0 (S c0) k0 ltac:(left; lia) Hf Hs Hu2),
              (IHi2 fi0 si0 val0 (S c0) k0 ltac:(left; lia) Hf Hs Hu3).
      solve_pair_var s c0 k0. }
  revert fi si val c k Hpos Hfi Hsi Huk.
  induction T using cty_ind_nested; intros fi si val c k Hpos Hfi Hsi Huk; cbn in *; try reflexivity;
    try (f_equal; apply (IHT _ _ _ _ _ Hpos Hfi Hsi Huk));
    try (apply orb_false_iff in Huk as [H1 H2];
         assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T1 = false)
           by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]);
         assert (Hp2 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T2 = false)
           by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]);
         rewrite (IHT1 _ _ _ _ _ Hp1 Hfi Hsi H1), (IHT2 _ _ _ _ _ Hp2 Hfi Hsi H2); reflexivity).
  - apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    assert (Hp2 : c + k > 0 \/ cidx_uses_kinds false true true true true c len = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (IHT _ _ _ _ _ Hp1 Hfi Hsi H1), (Hci len fi si val c k Hp2 Hfi Hsi H2). reflexivity.
  - nat_bool_hyps. solve_pair_var x c k.
  - nat_bool_hyps. solve_pair_var b c k.
  - apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T1 = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (IHT1 _ _ _ _ _ Hp1 Hfi Hsi H1).
    rewrite !lift_cidx_add. replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
    replace (S (c + k)) with (S c + k) by lia.
    replace (S (c + S k)) with (S c + S k) in H2 |- * by lia.
    rewrite (IHT2 fi si val (S c) k ltac:(left; lia) Hfi Hsi H2). reflexivity.
  - apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T1 = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (IHT1 _ _ _ _ _ Hp1 Hfi Hsi H1).
    rewrite !lift_cidx_add. replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
    replace (S (c + k)) with (S c + k) by lia.
    replace (S (c + S k)) with (S c + S k) in H2 |- * by lia.
    rewrite (IHT2 fi si val (S c) k ltac:(left; lia) Hfi Hsi H2). reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Huk as [H1 H3_k].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c ft = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    assert (Hpr : c + k > 0 \/ cty_uses_kinds false true true true true true true c (CRecord id rest) = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (H2 _ _ _ _ _ Hp1 Hfi Hsi H1).
    rewrite (IHf H3 Hpr H3_k). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cidx_uses_kinds false true true true true c idx = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    assert (Hpr : c + k > 0 \/ cty_uses_kinds false true true true true true true c (CInd id rest) = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (Hci idx fi si val c k Hp1 Hfi Hsi H1), (IH Hpr H2). reflexivity.
Qed.

Lemma spec_box_body_cidx_no_unbox : forall (D : JoinDomain) q c0 (w : cidx D),
  cidx_uses_kinds true false true true true c0 w = false ->
  spec_box_body_cidx q c0 w = w.
Proof.
  intros D q c0 w. revert c0. induction w; intros c0 Hu; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hu as [H1 H2]; rewrite (IHw1 _ H1), (IHw2 _ H2); reflexivity);
    try (f_equal; apply (IHw _ Hu)).
  - nat_bool_hyps. destruct (Nat.eq_dec b c0) as [-> | Hne]; [exfalso; lia | rw_nat_bool; reflexivity].
Qed.

Lemma subst_cidx_spec_box_body : forall (D : JoinDomain) (T : cty D) q (val : cidx D) c k,
  c <= k ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  subst_cidx_in_cty (S k) (lift_cidx c 1 val) (spec_box_body_cty q c T) =
  spec_box_body_cty q c (subst_cidx_in_cty (S k) (lift_cidx c 1 val) T).
Proof.
  intros D T q val c k Hck Huk.
  assert (Hci : forall (i : cidx D) val0 c0 k0, c0 <= k0 ->
    cidx_uses_kinds true false false false false (S k0) i = false ->
    subst_cidx (S k0) (lift_cidx c0 1 val0) (spec_box_body_cidx q c0 i) =
    spec_box_body_cidx q c0 (subst_cidx (S k0) (lift_cidx c0 1 val0) i)).
  { induction i; intros val0 c0 k0 Hle Hu; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hu as [H1 H2]; rewrite (IHi1 _ _ _ Hle H1), (IHi2 _ _ _ Hle H2); reflexivity);
      try (f_equal; apply (IHi _ _ _ Hle Hu)).
    - destruct (lt_eq_lt_dec x (S k0)) as [[Hlt | ->] | Hgt]; repeat (rw_nat_bool; cbv iota); try reflexivity.
      symmetry; apply spec_box_body_cidx_no_unbox; apply cidx_uses_kinds_lift_c.
    - nat_bool_hyps. destruct (Nat.eq_dec b c0) as [-> | Hne].
      + destruct (Nat.ltb_spec c0 (S k0)), (Nat.eqb_spec c0 (S k0)); try lia; repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); reflexivity.
      + destruct (lt_eq_lt_dec b (S k0)) as [[Hlt | ?] | Hgt]; try lia; repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); reflexivity.
    - apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
      rewrite lift_cidx_comm_01.
      rewrite (IHi1 (lift_cidx 0 1 val0) (S c0) (S k0) ltac:(lia) H2),
              (IHi2 (lift_cidx 0 1 val0) (S c0) (S k0) ltac:(lia) H3). reflexivity. }
  revert val c k Hck Huk.
  induction T using cty_ind_nested; intros val c k Hck Huk; cbn in *; try reflexivity;
    try (f_equal; apply (IHT _ _ _ Hck Huk));
    try (apply orb_false_iff in Huk as [H1 H2]; rewrite (IHT1 _ _ _ Hck H1), (IHT2 _ _ _ Hck H2); reflexivity).
  - apply orb_false_iff in Huk as [H1 H2]. rewrite (IHT _ _ _ Hck H1), (Hci len val c k Hck H2). reflexivity.
  - nat_bool_hyps. destruct (Nat.eq_dec b c) as [-> | Hne].
    + destruct (Nat.ltb_spec c (S k)), (Nat.eqb_spec c (S k)); try lia; repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); reflexivity.
    + destruct (lt_eq_lt_dec b (S k)) as [[Hlt | ?] | Hgt]; try lia; repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); reflexivity.
  - apply orb_false_iff in Huk as [H1 H2]. rewrite (IHT1 _ _ _ Hck H1), lift_cidx_comm_01, (IHT2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) H2). reflexivity.
  - apply orb_false_iff in Huk as [H1 H2]. rewrite (IHT1 _ _ _ Hck H1), lift_cidx_comm_01, (IHT2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) H2). reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Huk as [H1 H3_k].
    rewrite (H2 _ _ _ Hck H1), (IHf H3 H3_k). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huk as [H1 H2]. rewrite (Hci idx val c k Hck H1), (IH H2). reflexivity.
Qed.

Lemma subst_cidx_subst_box_nat_comm_gen : forall (D : JoinDomain) (T : cty D) q (bi val : cidx D) c k,
  (c + k > 0 \/ cty_uses_kinds false true true true true true true c T = false) ->
  cidx_uses_kinds true false false false false k bi = false ->
  cty_uses_kinds true false false false false false false (c + S k) T = false ->
  subst_cidx_in_cty (c + k) (lift_cidx 0 c val) (subst_box_nat_cty c q (lift_cidx 0 c bi) T) =
  subst_box_nat_cty c q (lift_cidx 0 c (subst_cidx k val bi))
    (subst_cidx_in_cty (c + S k) (lift_cidx 0 (S c) val) T).
Proof.
  intros D T q bi val c k Hpos Hbi Huk.
  assert (Hci : forall (i : cidx D) bi0 val0 c0 k0,
    (c0 + k0 > 0 \/ cidx_uses_kinds false true true true true c0 i = false) ->
    cidx_uses_kinds true false false false false k0 bi0 = false ->
    cidx_uses_kinds true false false false false (c0 + S k0) i = false ->
    subst_cidx (c0 + k0) (lift_cidx 0 c0 val0) (subst_box_nat_cidx c0 q (lift_cidx 0 c0 bi0) i) =
    subst_box_nat_cidx c0 q (lift_cidx 0 c0 (subst_cidx k0 val0 bi0))
      (subst_cidx (c0 + S k0) (lift_cidx 0 (S c0) val0) i)).
  { induction i; intros bi0 val0 c0 k0 Hnz Hb Hu; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hu as [H1 H2];
           assert (Hnz1 : c0 + k0 > 0 \/ cidx_uses_kinds false true true true true c0 i1 = false)
             by (destruct Hnz as [Hgt | H0]; [left; exact Hgt | right; apply orb_false_iff in H0 as [? ?]; assumption]);
           assert (Hnz2 : c0 + k0 > 0 \/ cidx_uses_kinds false true true true true c0 i2 = false)
             by (destruct Hnz as [Hgt | H0]; [left; exact Hgt | right; apply orb_false_iff in H0 as [? ?]; assumption]);
           rewrite (IHi1 _ _ _ _ Hnz1 Hb H1), (IHi2 _ _ _ _ Hnz2 Hb H2); reflexivity);
      try (f_equal; apply (IHi _ _ _ _ Hnz Hb Hu)).
    - destruct (Nat.eq_dec x (c0 + S k0)) as [-> | Hne];
        [repeat (rw_nat_bool; cbv iota); symmetry; apply subst_box_nat_cidx_lift_cancel |].
      destruct (Nat.eq_dec x c0) as [-> | Hnec].
      + destruct Hnz as [Hnz | H0]; [| rewrite Nat.eqb_refl in H0; discriminate].
        repeat (rw_nat_bool; cbv iota); split_nat_cmp; cbn; split_nat_cmp;
          repeat (rw_nat_bool; cbv iota); try lia; reflexivity.
      + solve_pair_var x c0 k0.
    - nat_bool_hyps. destruct (Nat.eq_dec b c0) as [-> | Hne]; repeat (rw_nat_bool; cbv iota);
        [cbn; f_equal; apply subst_cidx_lift_cidx_comm; exact Hb |].
      solve_pair_var b c0 k0.
    - nat_bool_hyps; solve_pair_var p c0 k0.
    - nat_bool_hyps; solve_pair_var p c0 k0.
    - apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
      rewrite !lift_cidx_add. replace (1 + c0) with (S c0) by lia. replace (1 + S c0) with (S (S c0)) by lia.
      replace (S (c0 + k0)) with (S c0 + k0) by lia.
      replace (S (c0 + S k0)) with (S c0 + S k0) in H2, H3 |- * by lia.
      rewrite (IHi1 bi0 val0 (S c0) k0 ltac:(left; lia) Hb H2),
              (IHi2 bi0 val0 (S c0) k0 ltac:(left; lia) Hb H3).
      solve_pair_var s c0 k0. }
  revert bi val c k Hpos Hbi Huk.
  induction T using cty_ind_nested; intros bi val c k Hpos Hbi Huk; cbn in *; try reflexivity;
    try (f_equal; apply (IHT _ _ _ _ Hpos Hbi Huk));
    try (apply orb_false_iff in Huk as [H1 H2];
         assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T1 = false)
           by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]);
         assert (Hp2 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T2 = false)
           by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]);
         rewrite (IHT1 _ _ _ _ Hp1 Hbi H1), (IHT2 _ _ _ _ Hp2 Hbi H2); reflexivity).
  - apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    assert (Hp2 : c + k > 0 \/ cidx_uses_kinds false true true true true c len = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (IHT _ _ _ _ Hp1 Hbi H1), (Hci len bi val c k Hp2 Hbi H2). reflexivity.
  - nat_bool_hyps; solve_pair_var x c k.
  - nat_bool_hyps; solve_pair_var b c k.
  - apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T1 = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (IHT1 _ _ _ _ Hp1 Hbi H1).
    rewrite !lift_cidx_add. replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
    replace (S (c + k)) with (S c + k) by lia.
    replace (S (c + S k)) with (S c + S k) in H2 |- * by lia.
    rewrite (IHT2 bi val (S c) k ltac:(left; lia) Hbi H2). reflexivity.
  - apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T1 = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (IHT1 _ _ _ _ Hp1 Hbi H1).
    rewrite !lift_cidx_add. replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
    replace (S (c + k)) with (S c + k) by lia.
    replace (S (c + S k)) with (S c + S k) in H2 |- * by lia.
    rewrite (IHT2 bi val (S c) k ltac:(left; lia) Hbi H2). reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Huk as [H1 H3_k].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c ft = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    assert (Hpr : c + k > 0 \/ cty_uses_kinds false true true true true true true c (CRecord id rest) = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (H2 _ _ _ _ Hp1 Hbi H1).
    rewrite (IHf H3 Hpr H3_k). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cidx_uses_kinds false true true true true c idx = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    assert (Hpr : c + k > 0 \/ cty_uses_kinds false true true true true true true c (CInd id rest) = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (Hci idx bi val c k Hp1 Hbi H1), (IH Hpr H2). reflexivity.
Qed.

Lemma subst_cidx_subst_box_ty_comm_gen : forall (D : JoinDomain) (T U : cty D) q (val : cidx D) c k,
  (c + k > 0 \/ cty_uses_kinds false true true true true true true c T = false) ->
  cty_uses_kinds true false false false false false false k U = false ->
  cty_uses_kinds true false false false false false false (c + S k) T = false ->
  subst_cidx_in_cty (c + k) (lift_cidx 0 c val) (subst_box_ty_cty c q (lift_cty 0 c U) T) =
  subst_box_ty_cty c q (lift_cty 0 c (subst_cidx_in_cty k val U))
    (subst_cidx_in_cty (c + S k) (lift_cidx 0 (S c) val) T).
Proof.
  intros D T U q val c k Hpos HU Huk.
  assert (Hci : forall (i : cidx D) val0 c0 k0,
    (c0 + k0 > 0 \/ cidx_uses_kinds false true true true true c0 i = false) ->
    cidx_uses_kinds true false false false false (c0 + S k0) i = false ->
    subst_cidx (c0 + k0) (lift_cidx 0 c0 val0) (subst_tvar_in_cidx c0 i) =
    subst_tvar_in_cidx c0 (subst_cidx (c0 + S k0) (lift_cidx 0 (S c0) val0) i)).
  { induction i; intros val0 c0 k0 Hnz Hu; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hu as [H1 H2];
           assert (Hnz1 : c0 + k0 > 0 \/ cidx_uses_kinds false true true true true c0 i1 = false)
             by (destruct Hnz as [Hgt | H0]; [left; exact Hgt | right; apply orb_false_iff in H0 as [? ?]; assumption]);
           assert (Hnz2 : c0 + k0 > 0 \/ cidx_uses_kinds false true true true true c0 i2 = false)
             by (destruct Hnz as [Hgt | H0]; [left; exact Hgt | right; apply orb_false_iff in H0 as [? ?]; assumption]);
           rewrite (IHi1 _ _ _ Hnz1 H1), (IHi2 _ _ _ Hnz2 H2); reflexivity);
      try (f_equal; apply (IHi _ _ _ Hnz Hu)).
    - destruct (Nat.eq_dec x (c0 + S k0)) as [-> | Hne];
        [repeat (rw_nat_bool; cbv iota); symmetry; apply subst_tvar_in_cidx_lift_cancel |].
      destruct (Nat.eq_dec x c0) as [-> | Hnec].
      + destruct Hnz as [Hnz | H0]; [| rewrite Nat.eqb_refl in H0; discriminate].
        repeat (rw_nat_bool; cbv iota); split_nat_cmp; cbn; split_nat_cmp;
          repeat (rw_nat_bool; cbv iota); try lia; reflexivity.
      + solve_pair_var x c0 k0.
    - nat_bool_hyps; solve_pair_var b c0 k0.
    - nat_bool_hyps; solve_pair_var p c0 k0.
    - nat_bool_hyps; solve_pair_var p c0 k0.
    - apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
      rewrite !lift_cidx_add. replace (1 + c0) with (S c0) by lia. replace (1 + S c0) with (S (S c0)) by lia.
      replace (S (c0 + k0)) with (S c0 + k0) by lia.
      replace (S (c0 + S k0)) with (S c0 + S k0) in H2, H3 |- * by lia.
      rewrite (IHi1 val0 (S c0) k0 ltac:(left; lia) H2), (IHi2 val0 (S c0) k0 ltac:(left; lia) H3).
      solve_pair_var s c0 k0. }
  revert U val c k Hpos HU Huk.
  induction T using cty_ind_nested; intros U val c k Hpos HU Huk; cbn in *; try reflexivity;
    try (f_equal; apply (IHT _ _ _ _ Hpos HU Huk));
    try (apply orb_false_iff in Huk as [H1 H2];
         assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T1 = false)
           by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]);
         assert (Hp2 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T2 = false)
           by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]);
         rewrite (IHT1 _ _ _ _ Hp1 HU H1), (IHT2 _ _ _ _ Hp2 HU H2); reflexivity).
  - apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    assert (Hp2 : c + k > 0 \/ cidx_uses_kinds false true true true true c len = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (IHT _ _ _ _ Hp1 HU H1), (Hci len val c k Hp2 H2). reflexivity.
  - nat_bool_hyps; solve_pair_var x c k.
  - nat_bool_hyps. destruct (Nat.eq_dec b c) as [-> | Hne]; repeat (rw_nat_bool; cbv iota);
      [cbn; f_equal; rewrite (subst_cidx_lift_cty_comm D c k val U HU); reflexivity |].
    solve_pair_var b c k.
  - apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T1 = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (IHT1 _ _ _ _ Hp1 HU H1).
    rewrite !lift_cidx_add, !lift_cty_add.
    replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
    replace (S (c + k)) with (S c + k) by lia.
    replace (S (c + S k)) with (S c + S k) in H2 |- * by lia.
    rewrite (IHT2 U val (S c) k ltac:(left; lia) HU H2). reflexivity.
  - apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T1 = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (IHT1 _ _ _ _ Hp1 HU H1).
    rewrite !lift_cidx_add, !lift_cty_add.
    replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
    replace (S (c + k)) with (S c + k) by lia.
    replace (S (c + S k)) with (S c + S k) in H2 |- * by lia.
    rewrite (IHT2 U val (S c) k ltac:(left; lia) HU H2). reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Huk as [H1 H3_k].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c ft = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    assert (Hpr : c + k > 0 \/ cty_uses_kinds false true true true true true true c (CRecord id rest) = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (H2 _ _ _ _ Hp1 HU H1).
    rewrite (IHf H3 Hpr H3_k). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cidx_uses_kinds false true true true true c idx = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    assert (Hpr : c + k > 0 \/ cty_uses_kinds false true true true true true true c (CInd id rest) = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (Hci idx val c k Hp1 H1), (IH Hpr H2). reflexivity.
Qed.

Ltac solve_rvar_box v c k :=
  repeat (rw_nat_bool; cbv iota); cbn [ren_cidx ren_cty];
  destruct (lt_eq_lt_dec v c) as [[Hlt_v | Heq_v] | Hgt_v]; try lia;
  [ rewrite r_var_lt by exact Hlt_v;
    repeat (rw_nat_bool; cbv iota); split_nat_cmp; cbn; split_nat_cmp;
    repeat (rw_nat_bool; cbv iota); try lia; reflexivity
  | rewrite r_var_gt by exact Hgt_v;
    repeat (rw_nat_bool; cbv iota); split_nat_cmp; cbn; split_nat_cmp;
    repeat (rw_nat_bool; cbv iota); try lia; try reflexivity; f_equal; lia ].

Lemma subst_cidx_box_var_to_nat_gen : forall (D : JoinDomain) (T : cty D) q (val : cidx D) c k,
  cty_uses_kinds false false false true false false false c T = false ->
  cty_uses_kinds true false false false false false false (c + S k) T = false ->
  subst_cidx_in_cty (c + k) (lift_cidx 0 c val) (ren_cty (r_var c k) (spec_box_body_cty q c T)) =
  subst_box_nat_cty c q (lift_cidx 0 c val) (subst_cidx_in_cty (c + S k) (lift_cidx 0 (S c) val) T).
Proof.
  intros D T q val c k Hc Hk.
  assert (Hci : forall (i : cidx D) val0 c0 k0,
    cidx_uses_kinds false true false false false c0 i = false ->
    cidx_uses_kinds true false false false false (c0 + S k0) i = false ->
    subst_cidx (c0 + k0) (lift_cidx 0 c0 val0) (ren_cidx (r_var c0 k0) (spec_box_body_cidx q c0 i)) =
    subst_box_nat_cidx c0 q (lift_cidx 0 c0 val0) (subst_cidx (c0 + S k0) (lift_cidx 0 (S c0) val0) i)).
  { induction i; intros val0 c0 k0 H0 Hsk; cbn in *; try reflexivity;
      try (apply orb_false_iff in H0 as [H01 H02]; apply orb_false_iff in Hsk as [Hs1 Hs2];
           rewrite (IHi1 _ _ _ H01 Hs1), (IHi2 _ _ _ H02 Hs2); reflexivity);
      try (f_equal; apply (IHi _ _ _ H0 Hsk)).
    - destruct (Nat.eq_dec x c0) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in H0; discriminate |].
      destruct (Nat.eq_dec x (c0 + S k0)) as [-> | Hne'];
        [repeat (rw_nat_bool; cbv iota); rewrite r_var_gt by lia;
         replace (c0 + S k0 - 1) with (c0 + k0) by lia; repeat (rw_nat_bool; cbv iota);
         symmetry; apply subst_box_nat_cidx_lift_cancel |].
      solve_rvar_box x c0 k0.
    - destruct (Nat.eq_dec b c0) as [-> | Hne].
      + destruct (Nat.ltb_spec c0 (c0 + S k0)), (Nat.eqb_spec c0 (c0 + S k0)); try lia.
        repeat (rw_nat_bool; cbv iota); cbn [ren_cidx]; rewrite r_var_eq; cbn; repeat (rw_nat_bool; cbv iota); reflexivity.
      + apply Nat.eqb_neq in Hsk; solve_rvar_box b c0 k0.
    - destruct (Nat.eq_dec p c0) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in H0; discriminate |].
      apply Nat.eqb_neq in Hsk; solve_rvar_box p c0 k0.
    - destruct (Nat.eq_dec p c0) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in H0; discriminate |].
      apply Nat.eqb_neq in Hsk; solve_rvar_box p c0 k0.
    - apply orb_false_iff in H0 as [H012 H03]; apply orb_false_iff in H012 as [H01 H02]; nat_bool_hyps.
      apply orb_false_iff in Hsk as [Hs12 Hs3]; apply orb_false_iff in Hs12 as [Hs1 Hs2]; nat_bool_hyps.
      change (ren_shift (r_var c0 k0)) with (r_var (S c0) k0).
      rewrite !lift_cidx_add. replace (1 + c0) with (S c0) by lia. replace (1 + S c0) with (S (S c0)) by lia.
      replace (S (c0 + k0)) with (S c0 + k0) by lia.
      replace (S (c0 + S k0)) with (S c0 + S k0) in Hs2, Hs3 |- * by lia.
      rewrite (IHi1 val0 (S c0) k0 H02 Hs2), (IHi2 val0 (S c0) k0 H03 Hs3).
      solve_rvar_box s c0 k0. }
  revert val c k Hc Hk.
  induction T using cty_ind_nested; intros val c k Hc Hk; cbn in *; try reflexivity;
    try (f_equal; apply (IHT _ _ _ Hc Hk));
    try (apply orb_false_iff in Hc as [H01 H02]; apply orb_false_iff in Hk as [Hs1 Hs2];
         rewrite (IHT1 _ _ _ H01 Hs1), (IHT2 _ _ _ H02 Hs2); reflexivity).
  - apply orb_false_iff in Hc as [H01 H02]; apply orb_false_iff in Hk as [Hs1 Hs2].
    rewrite (IHT _ _ _ H01 Hs1), (Hci len val c k H02 Hs2). reflexivity.
  - nat_bool_hyps; solve_rvar_box x c k.
  - nat_bool_hyps; solve_rvar_box b c k.
  - apply orb_false_iff in Hc as [H01 H02]; apply orb_false_iff in Hk as [Hs1 Hs2].
    rewrite (IHT1 _ _ _ H01 Hs1).
    change (ren_shift (r_var c k)) with (r_var (S c) k).
    rewrite !lift_cidx_add. replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
    replace (S (c + k)) with (S c + k) by lia.
    replace (S (c + S k)) with (S c + S k) in Hs2 |- * by lia.
    rewrite (IHT2 val (S c) k H02 Hs2). reflexivity.
  - apply orb_false_iff in Hc as [H01 H02]; apply orb_false_iff in Hk as [Hs1 Hs2].
    rewrite (IHT1 _ _ _ H01 Hs1).
    change (ren_shift (r_var c k)) with (r_var (S c) k).
    rewrite !lift_cidx_add. replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
    replace (S (c + k)) with (S c + k) by lia.
    replace (S (c + S k)) with (S c + S k) in Hs2 |- * by lia.
    rewrite (IHT2 val (S c) k H02 Hs2). reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Hc as [Hc1 Hcr]; apply orb_false_iff in Hk as [Hk1 Hkr].
    rewrite (H2 _ _ _ Hc1 Hk1), (IHf H3 Hcr Hkr). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Hc as [Hc1 Hc2]; apply orb_false_iff in Hk as [Hk1 Hk2].
    rewrite (Hci idx val c k Hc1 Hk1), (IH Hc2 Hk2). reflexivity.
Qed.

Lemma cidx_uses_kinds_subst_sum_cidx : forall (D : JoinDomain) is_left (i vi : cidx D) c k,
  c + k > 0 ->
  cidx_uses_kinds true false false false false (c + k) vi = false ->
  cidx_uses_kinds true false false false false (c + S k) i = false ->
  cidx_uses_kinds true false false false false (c + k) (subst_sum_cidx is_left c vi i) = false.
Proof.
  intros D is_left i. induction i; intros vi c k Hpos Hvi Hu; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hu as [Hu1 Hu2]; rewrite (IHi1 _ _ _ Hpos Hvi Hu1), (IHi2 _ _ _ Hpos Hvi Hu2); reflexivity);
    try (apply (IHi _ _ _ Hpos Hvi Hu)).
  - nat_bool_hyps. destruct (Nat.ltb_spec b c), (Nat.eqb_spec b c); cbn; apply Nat.eqb_neq; lia.
  - nat_bool_hyps. destruct (Nat.ltb_spec p c), (Nat.eqb_spec p c); cbn; apply Nat.eqb_neq; lia.
  - nat_bool_hyps. destruct (Nat.ltb_spec p c), (Nat.eqb_spec p c); cbn; apply Nat.eqb_neq; lia.
  - apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
    pose proof (cidx_uses_kinds_lift_shift D vi (c + k) Hvi) as Hvi'.
    destruct (Nat.eq_dec s c) as [-> | Hne].
    + rw_nat_bool.
      assert (Hbr : cidx_uses_kinds true false false false false (S (c + k))
                      (subst_sum_cidx is_left (S c) (lift_cidx 0 1 vi) (if is_left then i1 else i2)) = false).
      { replace (S (c + k)) with (S c + k) by lia.
        replace (S (c + S k)) with (S c + S k) in H2, H3 by lia.
        destruct is_left; [apply (IHi1 (lift_cidx 0 1 vi) (S c) k ltac:(lia) Hvi' H2) | apply (IHi2 (lift_cidx 0 1 vi) (S c) k ltac:(lia) Hvi' H3)]. }
      clear IHi1 IHi2.
      (* subst_cidx c0 vi' preserves non-occurrence at S (c + k) *)
      assert (Hsub : forall (u : cidx D) v' c0 m,
        c0 <= m -> m > 0 ->
        cidx_uses_kinds true false false false false m v' = false ->
        cidx_uses_kinds true false false false false (S m) u = false ->
        cidx_uses_kinds true false false false false m (subst_cidx c0 v' u) = false).
      { induction u; intros v' c0 m Hcm Hm Hv' Hu'; cbn in *; try reflexivity;
          try (apply orb_false_iff in Hu' as [Ua Ub]; rewrite (IHu1 _ _ _ Hcm Hm Hv' Ua), (IHu2 _ _ _ Hcm Hm Hv' Ub); reflexivity);
          try (apply (IHu _ _ _ Hcm Hm Hv' Hu')).
        - destruct (Nat.eqb_spec x c0); [exact Hv' | destruct (Nat.ltb_spec x c0); reflexivity].
        - nat_bool_hyps. destruct (Nat.ltb_spec b c0), (Nat.eqb_spec b c0); cbn; apply Nat.eqb_neq; lia.
        - nat_bool_hyps. destruct (Nat.ltb_spec p c0), (Nat.eqb_spec p c0); cbn; apply Nat.eqb_neq; lia.
        - nat_bool_hyps. destruct (Nat.ltb_spec p c0), (Nat.eqb_spec p c0); cbn; apply Nat.eqb_neq; lia.
        - apply orb_false_iff in Hu' as [Ua12 Ua3]; apply orb_false_iff in Ua12 as [Ua1 Ua2]; nat_bool_hyps.
          destruct (Nat.ltb_spec s c0), (Nat.eqb_spec s c0); cbn;
            try (rewrite (proj2 (Nat.eqb_neq _ m)) by lia); cbn;
            rewrite (IHu1 (lift_cidx 0 1 v') (S c0) (S m) ltac:(lia) ltac:(lia) (cidx_uses_kinds_lift_shift D v' m Hv') Ua2),
                    (IHu2 (lift_cidx 0 1 v') (S c0) (S m) ltac:(lia) ltac:(lia) (cidx_uses_kinds_lift_shift D v' m Hv') Ua3); reflexivity. }
      exact (Hsub _ _ 0 (c + k) ltac:(lia) Hpos Hvi Hbr).
    + rw_nat_bool. cbn.
      try (rewrite (proj2 (Nat.eqb_neq _ (c + k))) by (destruct (Nat.ltb_spec s c); lia)). cbn.
      replace (S (c + k)) with (S c + k) by lia.
      replace (S (c + S k)) with (S c + S k) in H2, H3 by lia.
      rewrite (IHi1 (lift_cidx 0 1 vi) (S c) k ltac:(lia) Hvi' H2), (IHi2 (lift_cidx 0 1 vi) (S c) k ltac:(lia) Hvi' H3). reflexivity.
Qed.

Lemma cidx_uses_kinds_subst_sum_cidx_all : forall (D : JoinDomain) is_left (i vi : cidx D) c k,
  c + k > 0 ->
  cidx_uses_kinds true false false false false (c + k) vi = false ->
  cidx_uses_kinds true false false false false (c + S k) i = false ->
  cidx_uses_kinds true false false false false (c + k) (subst_sum_cidx is_left c vi i) = false.
Proof.
  exact cidx_uses_kinds_subst_sum_cidx.
Qed.

Lemma subst_cidx_ren_above : forall (D : JoinDomain) (u w1 w2 : cidx D) rn k,
  (forall x, x < k -> rn x < k) ->
  (forall x, x >= k -> rn x = x) ->
  ren_cidx rn w2 = w1 ->
  cidx_uses_kinds true false false false false k u = false ->
  subst_cidx k w1 (ren_cidx rn u) = ren_cidx rn (subst_cidx k w2 u).
Proof.
  intros D u. induction u; intros w1 w2 rn k Hlt Hge Hw Hu; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hu as [Hu1 Hu2]; rewrite (IHu1 _ _ _ _ Hlt Hge Hw Hu1), (IHu2 _ _ _ _ Hlt Hge Hw Hu2); reflexivity);
    try (f_equal; apply (IHu _ _ _ _ Hlt Hge Hw Hu)).
  - destruct (lt_eq_lt_dec x k) as [[Hxlt | ->] | Hxgt].
    + pose proof (Hlt x Hxlt). repeat (rw_nat_bool; cbv iota); reflexivity.
    + rewrite Hge by lia. repeat (rw_nat_bool; cbv iota). symmetry; exact Hw.
    + rewrite Hge by lia. repeat (rw_nat_bool; cbv iota); cbn; rewrite Hge by lia; reflexivity.
  - nat_bool_hyps. destruct (Nat.ltb_spec b k); [pose proof (Hlt b ltac:(lia)) | rewrite Hge by lia];
      repeat (rw_nat_bool; cbv iota); cbn; try rewrite Hge by lia; reflexivity.
  - nat_bool_hyps. destruct (Nat.ltb_spec p k); [pose proof (Hlt p ltac:(lia)) | rewrite Hge by lia];
      repeat (rw_nat_bool; cbv iota); cbn; try rewrite Hge by lia; reflexivity.
  - nat_bool_hyps. destruct (Nat.ltb_spec p k); [pose proof (Hlt p ltac:(lia)) | rewrite Hge by lia];
      repeat (rw_nat_bool; cbv iota); cbn; try rewrite Hge by lia; reflexivity.
  - apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
    assert (Hlt' : forall y, y < S k -> ren_shift rn y < S k) by (intros [| y] Hy; cbn; [lia | pose proof (Hlt y ltac:(lia)); lia]).
    assert (Hge' : forall y, y >= S k -> ren_shift rn y = y) by (intros [| y] Hy; cbn; [lia | rewrite Hge by lia; reflexivity]).
    assert (Hw' : ren_cidx (ren_shift rn) (lift_cidx 0 1 w2) = lift_cidx 0 1 w1).
    { unfold lift_cidx. rewrite <- Hw, !ren_cidx_comp.
      apply ren_cidx_ext; intro y; unfold ren_lift; destruct (y <? 0) eqn:Ey, (rn y <? 0) eqn:Ery; nat_bool_hyps; try lia; replace (y + 1) with (S y) by lia; cbn; lia. }
    rewrite (IHu1 _ _ _ _ Hlt' Hge' Hw' H2), (IHu2 _ _ _ _ Hlt' Hge' Hw' H3).
    destruct (Nat.ltb_spec s k); [pose proof (Hlt s ltac:(lia)) | rewrite Hge by lia];
      repeat (rw_nat_bool; cbv iota); cbn; try rewrite Hge by lia; reflexivity.
Qed.

Lemma cidx_uses_kinds_ren_shift_preserve : forall (D : JoinDomain) (w : cidx D) c,
  cidx_uses_kinds true false false false false c w = false ->
  cidx_uses_kinds true false false false false (S c) (lift_cidx 0 1 w) = false.
Proof.
  intros D w c H. apply cidx_uses_kinds_lift_shift; exact H.
Qed.

Lemma subst_sum_cidx_lift_m1 : forall (D : JoinDomain) is_left (w vi : cidx D) m c,
  m <= c ->
  cidx_uses_kinds false false false false false c w = false ->
  subst_sum_cidx is_left (S c) (lift_cidx m 1 vi) (lift_cidx m 1 w) =
  lift_cidx m 1 (subst_sum_cidx is_left c vi w).
Proof.
  intros D is_left w. induction w; intros vi m c Hmc Hw; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hw as [H1 H2]; rewrite (IHw1 _ _ _ Hmc H1), (IHw2 _ _ _ Hmc H2); reflexivity);
    try (f_equal; apply (IHw _ _ _ Hmc Hw)).
  - nat_bool_hyps. unfold lift_cidx, ren_lift. destruct (Nat.ltb_spec x m), (Nat.ltb_spec x c), (Nat.eqb_spec x c);
      repeat (rw_nat_bool; cbv iota); cbn; try lia; try reflexivity; f_equal; lia.
  - nat_bool_hyps. unfold lift_cidx, ren_lift. destruct (Nat.ltb_spec b m), (Nat.ltb_spec b c);
      repeat (rw_nat_bool; cbv iota); cbn; try lia; try reflexivity; f_equal; lia.
  - nat_bool_hyps. unfold lift_cidx, ren_lift. destruct (Nat.ltb_spec p m), (Nat.ltb_spec p c);
      repeat (rw_nat_bool; cbv iota); cbn; try lia; try reflexivity; f_equal; lia.
  - nat_bool_hyps. unfold lift_cidx, ren_lift. destruct (Nat.ltb_spec p m), (Nat.ltb_spec p c);
      repeat (rw_nat_bool; cbv iota); cbn; try lia; try reflexivity; f_equal; lia.
  - apply orb_false_iff in Hw as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
    assert (Hren : forall (u : cidx D), ren_cidx (ren_shift (ren_lift m 1)) u = lift_cidx (S m) 1 u).
    { intro u. unfold lift_cidx. apply ren_cidx_ext. intros [| y]; unfold ren_lift; cbn; rw_nat_bool; try reflexivity; destruct (Nat.ltb_spec y m); rw_nat_bool; reflexivity. }
    assert (Hlift_case : forall s' a b,
      lift_cidx m 1 (@CIdxCase D s' a b) = CIdxCase (ren_lift m 1 s') (lift_cidx (S m) 1 a) (lift_cidx (S m) 1 b))
      by (intros; unfold lift_cidx at 1; cbn [ren_cidx]; rewrite !Hren; reflexivity).
    rewrite !Hren, lift_cidx_comm_01. rw_nat_bool. rewrite Hlift_case.
    rewrite (IHw1 (lift_cidx 0 1 vi) (S m) (S c) ltac:(lia) H2), (IHw2 (lift_cidx 0 1 vi) (S m) (S c) ltac:(lia) H3).
    destruct (Nat.ltb_spec s m), (Nat.ltb_spec s c); unfold ren_lift; repeat (rw_nat_bool; cbv iota); try lia.
    + destruct (Nat.ltb_spec s (S c)), (Nat.eqb_spec s (S c)); repeat (rw_nat_bool; cbv iota); try lia; reflexivity.
    + destruct (Nat.ltb_spec (s + 1) (S c)), (Nat.eqb_spec (s + 1) (S c)); repeat (rw_nat_bool; cbv iota); try lia; f_equal; lia.
    + destruct (Nat.ltb_spec (s + 1) (S c)), (Nat.eqb_spec (s + 1) (S c)), (Nat.ltb_spec (s - 1) m);
        repeat (rw_nat_bool; cbv iota); try lia; f_equal; lia.
Qed.

Lemma subst_sum_cidx_lift_01 : forall (D : JoinDomain) is_left (w vi : cidx D) c,
  cidx_uses_kinds false false false false false c w = false ->
  subst_sum_cidx is_left (S c) (lift_cidx 0 1 vi) (lift_cidx 0 1 w) =
  lift_cidx 0 1 (subst_sum_cidx is_left c vi w).
Proof.
  intros D is_left w vi c Hw. apply subst_sum_cidx_lift_m1; [lia | exact Hw].
Qed.

Lemma subst_cidx_subst_sum_w : forall (D : JoinDomain) is_left (i vi w1 w2 : cidx D) c k,
  (c + k > 0 \/ cidx_uses_kinds false true true true true c i = false) ->
  cidx_uses_kinds true false false false false (c + k) vi = false ->
  cidx_uses_kinds true false false false false (c + S k) i = false ->
  cidx_uses_kinds false false false false false c w2 = false ->
  subst_sum_cidx is_left c vi w2 = w1 ->
  subst_cidx (c + k) w1 (subst_sum_cidx is_left c vi i) =
  subst_sum_cidx is_left c (subst_cidx (c + k) w1 vi) (subst_cidx (c + S k) w2 i).
Proof.
  intros D is_left i. induction i; intros vi w1 w2 c k Hnz Hvi Hu Hw2 Hw1; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hu as [Hu1 Hu2];
         assert (Hnz1 : c + k > 0 \/ cidx_uses_kinds false true true true true c i1 = false)
           by (destruct Hnz as [Hgt | H0]; [left; exact Hgt | right; apply orb_false_iff in H0 as [? ?]; assumption]);
         assert (Hnz2 : c + k > 0 \/ cidx_uses_kinds false true true true true c i2 = false)
           by (destruct Hnz as [Hgt | H0]; [left; exact Hgt | right; apply orb_false_iff in H0 as [? ?]; assumption]);
         rewrite (IHi1 _ _ _ _ _ Hnz1 Hvi Hu1 Hw2 Hw1), (IHi2 _ _ _ _ _ Hnz2 Hvi Hu2 Hw2 Hw1); reflexivity);
    try (f_equal; apply (IHi _ _ _ _ _ Hnz Hvi Hu Hw2 Hw1)).
  - destruct (Nat.eq_dec x (c + S k)) as [-> | Hne].
    + repeat (rw_nat_bool; cbv iota). rewrite (subst_sum_cidx_ext_scase D is_left false false false false w2 (subst_cidx (c + k) w1 vi) vi c Hw2).
      symmetry; exact Hw1.
    + destruct (Nat.eq_dec x c) as [-> | Hnec].
      * destruct Hnz as [Hnz | H0]; [| rewrite Nat.eqb_refl in H0; discriminate].
        repeat (rw_nat_bool; cbv iota); split_nat_cmp; cbn; split_nat_cmp;
          repeat (rw_nat_bool; cbv iota); try lia; reflexivity.
      * solve_pair_var x c k.
  - nat_bool_hyps; solve_pair_var b c k.
  - nat_bool_hyps; solve_pair_var p c k.
  - nat_bool_hyps; solve_pair_var p c k.
  - apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
    pose proof (cidx_uses_kinds_lift_shift D vi (c + k) Hvi) as Hvi'.
    assert (Hw2' : cidx_uses_kinds false false false false false (S c) (lift_cidx 0 1 w2) = false).
    { unfold lift_cidx. eapply cidx_uses_kinds_ren_any; [| exact Hw2].
      intro y. unfold ren_lift. destruct (y <? 0) eqn:Ey; nat_bool_hyps; lia. }
    assert (Hw1' : subst_sum_cidx is_left (S c) (lift_cidx 0 1 vi) (lift_cidx 0 1 w2) = lift_cidx 0 1 w1)
      by (rewrite subst_sum_cidx_lift_01, Hw1; [reflexivity | exact Hw2]).
    destruct (Nat.eq_dec s c) as [-> | Hne].
    + repeat (rw_nat_bool; cbv iota).
      assert (Hbr : cidx_uses_kinds true false false false false (S (c + k))
                      (subst_sum_cidx is_left (S c) (lift_cidx 0 1 vi) (if is_left then i1 else i2)) = false).
      { replace (S (c + k)) with (S c + k) by lia.
        replace (S (c + S k)) with (S c + S k) in H2, H3 by lia.
        destruct is_left; [apply (cidx_uses_kinds_subst_sum_cidx D true i1 (lift_cidx 0 1 vi) (S c) k ltac:(lia) Hvi' H2)
                           | apply (cidx_uses_kinds_subst_sum_cidx D false i2 (lift_cidx 0 1 vi) (S c) k ltac:(lia) Hvi' H3)]. }
      rewrite (subst_cidx_subst_cidx_gen D _ vi w1 0 (c + k) ltac:(lia) Hvi Hbr).
      rewrite <- (subst_cidx_lift_1_comm_gen D vi w1 0 (c + k) ltac:(lia) Hvi).
      destruct is_left.
      * replace (S (c + k)) with (S c + k) by lia. replace (S (c + S k)) with (S c + S k) in H2 |- * by lia.
        rewrite (IHi1 (lift_cidx 0 1 vi) (lift_cidx 0 1 w1) (lift_cidx 0 1 w2) (S c) k ltac:(left; lia) Hvi' H2 Hw2' Hw1'). reflexivity.
      * replace (S (c + k)) with (S c + k) by lia. replace (S (c + S k)) with (S c + S k) in H3 |- * by lia.
        rewrite (IHi2 (lift_cidx 0 1 vi) (lift_cidx 0 1 w1) (lift_cidx 0 1 w2) (S c) k ltac:(left; lia) Hvi' H3 Hw2' Hw1'). reflexivity.
    + repeat (rw_nat_bool; cbv iota). cbn.
      rewrite <- (subst_cidx_lift_1_comm_gen D vi w1 0 (c + k) ltac:(lia) Hvi).
      replace (S (c + k)) with (S c + k) by lia.
      replace (S (c + S k)) with (S c + S k) in H2, H3 |- * by lia.
      rewrite (IHi1 (lift_cidx 0 1 vi) (lift_cidx 0 1 w1) (lift_cidx 0 1 w2) (S c) k ltac:(left; lia) Hvi' H2 Hw2' Hw1'),
              (IHi2 (lift_cidx 0 1 vi) (lift_cidx 0 1 w1) (lift_cidx 0 1 w2) (S c) k ltac:(left; lia) Hvi' H3 Hw2' Hw1').
      solve_pair_var s c k.
Qed.

Lemma cidx_uses_var_as_kinds : forall (D : JoinDomain) (i : cidx D) c,
  cidx_uses_kinds false false false false false c i = cidx_uses_var c i.
Proof.
  intros D i. induction i; intro c; cbn; try reflexivity;
    try (rewrite IHi1, IHi2; reflexivity); apply IHi.
Qed.

Lemma subst_sum_cidx_no_use : forall (D : JoinDomain) is_left (u v : cidx D) m,
  cidx_uses_kinds false false false false false m u = false ->
  subst_sum_cidx is_left m v u = ren_cidx (fun x => if x <? m then x else x - 1) u.
Proof.
  intros D is_left u. induction u; intros v m Hmu; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hmu as [Ha Hb]; rewrite (IHu1 _ _ Ha), (IHu2 _ _ Hb); reflexivity);
    try (f_equal; apply (IHu _ _ Hmu)).
  - nat_bool_hyps. destruct (Nat.ltb_spec x m), (Nat.eqb_spec x m); reflexivity || lia.
  - nat_bool_hyps. destruct (Nat.ltb_spec b m), (Nat.eqb_spec b m); reflexivity || lia.
  - nat_bool_hyps. destruct (Nat.ltb_spec p m), (Nat.eqb_spec p m); reflexivity || lia.
  - nat_bool_hyps. destruct (Nat.ltb_spec p m), (Nat.eqb_spec p m); reflexivity || lia.
  - apply orb_false_iff in Hmu as [Ha12 Ha3]; apply orb_false_iff in Ha12 as [Ha1 Ha2]; nat_bool_hyps.
    destruct (Nat.eqb_spec s m); [lia |].
    rewrite (IHu1 _ _ Ha2), (IHu2 _ _ Ha3).
    assert (Hext1 : ren_cidx (fun x => if x <? S m then x else x - 1) u1 =
                    ren_cidx (ren_shift (fun x => if x <? m then x else x - 1)) u1).
    { apply ren_cidx_ext_except with (k := S m); [rewrite <- cidx_uses_var_as_kinds; exact Ha2 |].
      intros [| y] Hne; cbn; [reflexivity |].
      destruct (Nat.ltb_spec (S y) (S m)), (Nat.ltb_spec y m); lia. }
    assert (Hext2 : ren_cidx (fun x => if x <? S m then x else x - 1) u2 =
                    ren_cidx (ren_shift (fun x => if x <? m then x else x - 1)) u2).
    { apply ren_cidx_ext_except with (k := S m); [rewrite <- cidx_uses_var_as_kinds; exact Ha3 |].
      intros [| y] Hne; cbn; [reflexivity |].
      destruct (Nat.ltb_spec (S y) (S m)), (Nat.ltb_spec y m); lia. }
    destruct (Nat.ltb_spec s m); f_equal; assumption.
Qed.

Lemma subst_cidx_spec_sum_branch : forall (D : JoinDomain) (T : cty D) is_left (val : cidx D) c k,
  c <= k ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  subst_cidx_in_cty (S k) (lift_cidx c 1 val) (spec_sum_branch_cty is_left c T) =
  spec_sum_branch_cty is_left c (subst_cidx_in_cty (S k) (lift_cidx c 1 val) T).
Proof.
  intros D T is_left val c k Hck Huk.
  assert (Hsum_rot : forall (i : cidx D) (val0 : cidx D) c0 k0,
    c0 <= k0 ->
    cidx_uses_kinds true false false false false (S (S k0)) i = false ->
    subst_cidx (S k0) (lift_cidx c0 1 val0)
      (ren_cidx (sum_branch_rot c0) (subst_sum_cidx is_left (S c0) (CIdxVar 0) i)) =
    ren_cidx (sum_branch_rot c0)
      (subst_sum_cidx is_left (S c0) (CIdxVar 0)
        (subst_cidx (S (S k0)) (lift_cidx 0 1 (lift_cidx c0 1 val0)) i))).
  { intros i val0 c0 k0 Hle Hu.
    assert (Hk_eq : S c0 + (k0 - c0) = S k0) by lia.
    assert (Hci0 : cidx_uses_kinds true false false false false (S c0 + (k0 - c0)) (@CIdxVar D 0) = false) by (cbn; lia || reflexivity).
    assert (Hbr : cidx_uses_kinds true false false false false (S k0) (subst_sum_cidx is_left (S c0) (CIdxVar 0) i) = false).
    { replace (S k0) with (S c0 + (k0 - c0)) by exact Hk_eq.
      apply cidx_uses_kinds_subst_sum_cidx; [lia | exact Hci0 | replace (S c0 + S (k0 - c0)) with (S (S k0)) by lia; exact Hu]. }
    assert (Hlt : forall x, x < S k0 -> sum_branch_rot c0 x < S k0).
    { intros x Hx. unfold sum_branch_rot. destruct (Nat.eqb_spec x 0), (Nat.leb_spec x c0); lia. }
    assert (Hge : forall x, x >= S k0 -> sum_branch_rot c0 x = x).
    { intros x Hx. unfold sum_branch_rot. destruct (Nat.eqb_spec x 0), (Nat.leb_spec x c0); try lia; reflexivity. }
    assert (Hrot_w : ren_cidx (sum_branch_rot c0) (lift_cidx 0 1 val0) = lift_cidx c0 1 val0).
    { unfold lift_cidx. rewrite ren_cidx_comp. apply ren_cidx_ext. intro y.
      unfold ren_lift, sum_branch_rot. destruct (y <? 0) eqn:Ey; nat_bool_hyps; [lia |].
      destruct (Nat.ltb_spec y c0), (Nat.eqb_spec (y + 1) 0), (Nat.leb_spec (y + 1) c0);
        repeat (rw_nat_bool; cbv iota); lia. }
    rewrite (subst_cidx_ren_above D _ (lift_cidx c0 1 val0) (lift_cidx 0 1 val0) (sum_branch_rot c0) (S k0) Hlt Hge Hrot_w Hbr).
    f_equal.
    assert (Hw2_no : cidx_uses_kinds false false false false false (S c0) (lift_cidx 0 1 (lift_cidx c0 1 val0)) = false).
    { unfold lift_cidx. eapply cidx_uses_kinds_ren_any; [| apply cidx_uses_kinds_lift_c].
      intro y. unfold ren_lift. destruct (y <? 0) eqn:Ey; nat_bool_hyps; [lia |].
      destruct (Nat.ltb_spec y c0); lia. }
    assert (Hw2_sub : subst_sum_cidx is_left (S c0) (CIdxVar 0) (lift_cidx 0 1 (lift_cidx c0 1 val0)) = lift_cidx 0 1 val0).
    { rewrite (subst_sum_cidx_no_use D is_left _ (CIdxVar 0) (S c0) Hw2_no). unfold lift_cidx. rewrite !ren_cidx_comp.
      apply ren_cidx_ext; intro y; unfold ren_lift; destruct (y <? 0) eqn:Ey; nat_bool_hyps; [lia |].
      destruct (Nat.ltb_spec y c0), (Nat.ltb_spec (y + 1) (S c0)), (Nat.ltb_spec (y + 1 + 1) (S c0));
        repeat (rw_nat_bool; cbv iota); try lia; f_equal; lia. }
    replace (S k0) with (S c0 + (k0 - c0)) by exact Hk_eq.
    replace (S (S k0)) with (S c0 + S (k0 - c0)) by lia.
    rewrite (subst_cidx_subst_sum_w D is_left i (CIdxVar 0) (lift_cidx 0 1 val0) (lift_cidx 0 1 (lift_cidx c0 1 val0)) (S c0) (k0 - c0)
               ltac:(left; lia) Hci0 ltac:(replace (S c0 + S (k0 - c0)) with (S (S k0)) by lia; exact Hu) Hw2_no Hw2_sub).
    replace (subst_cidx (S c0 + (k0 - c0)) (lift_cidx 0 1 val0) (CIdxVar 0)) with (@CIdxVar D 0) by (cbn; rw_nat_bool; reflexivity).
    replace (S c0 + S (k0 - c0)) with (S (S c0 + (k0 - c0))) by lia.
    reflexivity. }
  assert (Hci : forall (i : cidx D) val0 c0 k0, c0 <= k0 ->
    cidx_uses_kinds true false false false false (S k0) i = false ->
    subst_cidx (S k0) (lift_cidx c0 1 val0) (spec_sum_branch_cidx is_left c0 i) =
    spec_sum_branch_cidx is_left c0 (subst_cidx (S k0) (lift_cidx c0 1 val0) i)).
  { induction i; intros val0 c0 k0 Hle Hu; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hu as [H1 H2]; rewrite (IHi1 _ _ _ Hle H1), (IHi2 _ _ _ Hle H2); reflexivity);
      try (f_equal; apply (IHi _ _ _ Hle Hu)).
    - destruct (Nat.eq_dec x (S k0)) as [-> | Hne];
        [repeat (rw_nat_bool; cbv iota); symmetry; apply spec_sum_branch_cidx_no_scase;
         apply cidx_uses_kinds_lift_c
        | destruct (Nat.ltb_spec x (S k0)); repeat (rw_nat_bool; cbv iota); cbn; reflexivity].
    - apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
      destruct (Nat.eq_dec s c0) as [-> | Hne].
      + repeat (rw_nat_bool; cbv iota).
        destruct is_left; [apply (Hsum_rot i1 val0 c0 k0 Hle H2) | apply (Hsum_rot i2 val0 c0 k0 Hle H3)].
      + repeat (rw_nat_bool; cbv iota).
        destruct (lt_eq_lt_dec s (S k0)) as [[Hlt | ?] | Hgt]; try lia;
          repeat (rw_nat_bool; cbv iota); cbn;
          destruct (Nat.ltb_spec s (S k0)), (Nat.eqb_spec s (S k0)); try lia;
          repeat (rw_nat_bool; cbv iota); cbn;
          try (destruct (Nat.eqb_spec (s - 1) c0); [lia |]);
          repeat (rw_nat_bool; cbv iota); cbn;
          rewrite lift_cidx_comm_01, (IHi1 (lift_cidx 0 1 val0) (S c0) (S k0) ltac:(lia) H2),
                  (IHi2 (lift_cidx 0 1 val0) (S c0) (S k0) ltac:(lia) H3); reflexivity. }
  revert val c k Hck Huk.
  induction T using cty_ind_nested; intros val c k Hck Huk; cbn in *; try reflexivity;
    try (f_equal; apply (IHT _ _ _ Hck Huk));
    try (apply orb_false_iff in Huk as [H1 H2]; rewrite (IHT1 _ _ _ Hck H1), (IHT2 _ _ _ Hck H2); reflexivity).
  - apply orb_false_iff in Huk as [H1 H2]. rewrite (IHT _ _ _ Hck H1), (Hci len val c k Hck H2). reflexivity.
  - apply orb_false_iff in Huk as [H1 H2]. rewrite (IHT1 _ _ _ Hck H1), lift_cidx_comm_01, (IHT2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) H2). reflexivity.
  - apply orb_false_iff in Huk as [H1 H2]. rewrite (IHT1 _ _ _ Hck H1), lift_cidx_comm_01, (IHT2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) H2). reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Huk as [H1 H3_k].
    rewrite (H2 _ _ _ Hck H1), (IHf H3 H3_k). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huk as [H1 H2]. rewrite (Hci idx val c k Hck H1), (IH H2). reflexivity.
Qed.

Lemma subst_cidx_subst_sum_comm_gen : forall (D : JoinDomain) (T : cty D) is_left (vi val : cidx D) c k,
  (c + k > 0 \/ cty_uses_kinds false true true true true true true c T = false) ->
  cidx_uses_kinds true false false false false k vi = false ->
  cty_uses_kinds true false false false false false false (c + S k) T = false ->
  subst_cidx_in_cty (c + k) (lift_cidx 0 c val) (subst_sum_cty is_left c (lift_cidx 0 c vi) T) =
  subst_sum_cty is_left c (lift_cidx 0 c (subst_cidx k val vi))
    (subst_cidx_in_cty (c + S k) (lift_cidx 0 (S c) val) T).
Proof.
  intros D T is_left vi val c k Hpos Hvi Huk.
  assert (Hvi_c : forall c0, cidx_uses_kinds true false false false false (c0 + k) (lift_cidx 0 c0 vi) = false).
  { induction c0 as [| c0 IH]; cbn; [rewrite lift_cidx_0_0; exact Hvi |].
    replace (S c0 + k) with (S (c0 + k)) by lia.
    rewrite <- lift_cidx_add with (a := 1) (b := c0). apply cidx_uses_kinds_lift_shift; exact IH. }
  assert (Hval_no : forall c0, cidx_uses_kinds false false false false false c0 (lift_cidx 0 (S c0) val) = false).
  { assert (Hgen : forall (u : cidx D) r c0, (forall y, r y <> c0) ->
      cidx_uses_kinds false false false false false c0 (ren_cidx r u) = false).
    { induction u; intros r c0 Hr; cbn; try reflexivity;
        try (rewrite (IHu1 _ _ Hr), (IHu2 _ _ Hr); reflexivity);
        try (apply (IHu _ _ Hr));
        try (apply Nat.eqb_neq; apply Hr).
      - assert (Hs : (r s =? c0) = false) by (apply Nat.eqb_neq, Hr).
        assert (Hrs : forall y, ren_shift r y <> S c0)
          by (intros [| y]; cbn; [discriminate | pose proof (Hr y); lia]).
        rewrite Hs, (IHu1 _ _ Hrs), (IHu2 _ _ Hrs). reflexivity. }
    intro c0; unfold lift_cidx; apply Hgen; intro y; unfold ren_lift; destruct (y <? 0) eqn:Ey; nat_bool_hyps; lia. }
  assert (Hci : forall (i : cidx D) c0,
    (c0 + k > 0 \/ cidx_uses_kinds false true true true true c0 i = false) ->
    cidx_uses_kinds true false false false false (c0 + S k) i = false ->
    subst_cidx (c0 + k) (lift_cidx 0 c0 val) (subst_sum_cidx is_left c0 (lift_cidx 0 c0 vi) i) =
    subst_sum_cidx is_left c0 (lift_cidx 0 c0 (subst_cidx k val vi))
      (subst_cidx (c0 + S k) (lift_cidx 0 (S c0) val) i)).
  { intros i c0 Hnz Hu.
    rewrite <- (subst_cidx_lift_cidx_comm D c0 k val vi Hvi).
    rewrite (subst_cidx_subst_sum_w D is_left i (lift_cidx 0 c0 vi) (lift_cidx 0 c0 val) (lift_cidx 0 (S c0) val) c0 k Hnz (Hvi_c c0) Hu (Hval_no c0)).
    - reflexivity.
    - rewrite (subst_sum_cidx_no_use D is_left _ (lift_cidx 0 c0 vi) c0 (Hval_no c0)). unfold lift_cidx. rewrite ren_cidx_comp.
      apply ren_cidx_ext. intro y. unfold ren_lift. destruct (y <? 0) eqn:Ey; nat_bool_hyps; [lia |].
      destruct (Nat.ltb_spec (y + S c0) c0); repeat (rw_nat_bool; cbv iota); try lia; f_equal; lia. }
  revert c Hpos Huk.
  induction T using cty_ind_nested; intros c Hpos Huk; cbn in *; try reflexivity;
    try (f_equal; apply (IHT c Hpos Huk));
    try (apply orb_false_iff in Huk as [H1 H2];
         assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T1 = false)
           by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]);
         assert (Hp2 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T2 = false)
           by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]);
         rewrite (IHT1 c Hp1 H1), (IHT2 c Hp2 H2); reflexivity).
  - apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    assert (Hp2 : c + k > 0 \/ cidx_uses_kinds false true true true true c len = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (IHT c Hp1 H1), (Hci len c Hp2 H2). reflexivity.
  - nat_bool_hyps; solve_pair_var x c k.
  - nat_bool_hyps; solve_pair_var b c k.
  - apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T1 = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (IHT1 c Hp1 H1).
    rewrite !lift_cidx_add. replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
    replace (S (c + k)) with (S c + k) by lia.
    replace (S (c + S k)) with (S c + S k) in H2 |- * by lia.
    rewrite (IHT2 (S c) ltac:(left; lia) H2). reflexivity.
  - apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c T1 = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (IHT1 c Hp1 H1).
    rewrite !lift_cidx_add. replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
    replace (S (c + k)) with (S c + k) by lia.
    replace (S (c + S k)) with (S c + S k) in H2 |- * by lia.
    rewrite (IHT2 (S c) ltac:(left; lia) H2). reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Huk as [H1 H3_k].
    assert (Hp1 : c + k > 0 \/ cty_uses_kinds false true true true true true true c ft = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    assert (Hpr : c + k > 0 \/ cty_uses_kinds false true true true true true true c (CRecord id rest) = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (H2 c Hp1 H1).
    rewrite (IHf H3 Hpr H3_k). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huk as [H1 H2].
    assert (Hp1 : c + k > 0 \/ cidx_uses_kinds false true true true true c idx = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    assert (Hpr : c + k > 0 \/ cty_uses_kinds false true true true true true true c (CInd id rest) = false)
      by (destruct Hpos as [? | H0]; [left; lia | right; cbn in H0; apply orb_false_iff in H0 as [? ?]; assumption]).
    rewrite (Hci idx c Hp1 H1), (IH Hpr H2). reflexivity.
Qed.

Lemma subst_cidx_sum_var_to_nat_gen : forall (D : JoinDomain) (T : cty D) is_left (val : cidx D) c k,
  cty_uses_kinds false false false false false false true c T = false ->
  cty_uses_kinds true false false false false false false (c + S k) T = false ->
  subst_cidx_in_cty (c + k) (lift_cidx 0 c val) (subst_sum_cty is_left c (CIdxVar (c + k)) T) =
  subst_sum_cty is_left c (lift_cidx 0 c val) (subst_cidx_in_cty (c + S k) (lift_cidx 0 (S c) val) T).
Proof.
  intros D T is_left val c k Hc Hk.
  Ltac solve_h0k_var v d m j :=
    repeat (rw_nat_bool; cbv iota); split_nat_cmp; cbn; split_nat_cmp;
      repeat (rw_nat_bool; cbv iota);
      try lia; try reflexivity; f_equal; lia.
  assert (H0k : forall (u : cidx D) v0 d m j,
    d <= m ->
    subst_cidx (m + j) (lift_cidx 0 m v0) (subst_cidx d (CIdxVar (m + j)) u) =
    subst_cidx d (lift_cidx 0 m v0) (subst_cidx (m + S j) (lift_cidx 0 (S m) v0) u)).
  { induction u; intros v0 d m j Hdm; cbn [subst_cidx] in *; try reflexivity;
      try (rewrite (IHu1 v0 d m j Hdm), (IHu2 v0 d m j Hdm); reflexivity);
      try (f_equal; apply (IHu v0 d m j Hdm)).
    - destruct (Nat.eq_dec x (m + S j)) as [-> | Hne].
      + repeat (rw_nat_bool; cbv iota). replace (m + S j - 1) with (m + j) by lia.
        cbn. rw_nat_bool.
        unfold lift_cidx. rewrite (subst_cidx_ren_skip_gen D v0 _ d (ren_lift 0 (S m)) (ren_lift 0 m));
          [reflexivity | intro y; unfold ren_lift; rw_nat_bool; right; lia].
      + destruct (Nat.eq_dec x d) as [-> | Hxd].
        * repeat (rw_nat_bool; cbv iota). cbn. rw_nat_bool. reflexivity.
        * destruct (Nat.ltb_spec x d).
          { repeat (rw_nat_bool; cbv iota); cbn; repeat (rw_nat_bool; cbv iota); try lia; reflexivity. }
          { destruct (Nat.ltb_spec x (m + S j)); repeat (rw_nat_bool; cbv iota); split_nat_cmp; cbn;
              split_nat_cmp;
              repeat (rw_nat_bool; cbv iota); try lia; f_equal; lia. }
    - solve_h0k_var b d m j.
    - solve_h0k_var p d m j.
    - solve_h0k_var p d m j.
    - assert (Hlv : lift_cidx 0 1 (CIdxVar (m + j)) = @CIdxVar D (S m + j))
        by (unfold lift_cidx; cbn; unfold ren_lift; rw_nat_bool; f_equal; lia).
      rewrite Hlv.
      rewrite !lift_cidx_add. replace (1 + m) with (S m) by lia. replace (1 + S m) with (S (S m)) by lia.
      replace (S (m + S j)) with (S m + S j) by lia.
      replace (S (m + j)) with (S m + j) by lia.
      rewrite (IHu1 v0 (S d) (S m) j ltac:(lia)), (IHu2 v0 (S d) (S m) j ltac:(lia)).
      solve_h0k_var s d m j. }
  assert (Hci : forall (i : cidx D) v0 c0 k0,
    cidx_uses_kinds false false false false true c0 i = false ->
    cidx_uses_kinds true false false false false (c0 + S k0) i = false ->
    subst_cidx (c0 + k0) (lift_cidx 0 c0 v0) (subst_sum_cidx is_left c0 (CIdxVar (c0 + k0)) i) =
    subst_sum_cidx is_left c0 (lift_cidx 0 c0 v0) (subst_cidx (c0 + S k0) (lift_cidx 0 (S c0) v0) i)).
  { induction i; intros v0 c0 k0 Hc0 Hsk0; cbn [subst_cidx subst_sum_cidx cidx_uses_kinds orb] in *; try reflexivity;
      try (apply orb_false_iff in Hc0 as [H01 H02]; apply orb_false_iff in Hsk0 as [Hs1 Hs2];
           rewrite (IHi1 _ _ _ H01 Hs1), (IHi2 _ _ _ H02 Hs2); reflexivity);
      try (f_equal; apply (IHi _ _ _ Hc0 Hsk0)).
    - destruct (Nat.eq_dec x c0) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in Hc0; discriminate |].
      destruct (Nat.eq_dec x (c0 + S k0)) as [-> | Hne'];
        [repeat (rw_nat_bool; cbv iota); symmetry; apply subst_sum_cidx_lift_cancel |].
      solve_pair_var x c0 k0.
    - nat_bool_hyps. destruct (Nat.eq_dec b c0) as [-> | Hne]; [exfalso; lia |].
      solve_pair_var b c0 k0.
    - nat_bool_hyps. destruct (Nat.eq_dec p c0) as [-> | Hne]; [exfalso; lia |].
      solve_pair_var p c0 k0.
    - nat_bool_hyps. destruct (Nat.eq_dec p c0) as [-> | Hne]; [exfalso; lia |].
      solve_pair_var p c0 k0.
    - apply orb_false_iff in Hc0 as [H02 H03].
      apply orb_false_iff in Hsk0 as [Hs12 Hs3]; apply orb_false_iff in Hs12 as [Hs1 Hs2]; nat_bool_hyps.
      rewrite !lift_cidx_add. replace (1 + c0) with (S c0) by lia. replace (1 + S c0) with (S (S c0)) by lia.
      replace (S (c0 + S k0)) with (S c0 + S k0) in Hs2, Hs3 by lia.
      assert (Hlv : lift_cidx 0 1 (CIdxVar (c0 + k0)) = @CIdxVar D (S c0 + k0))
        by (unfold lift_cidx; cbn; unfold ren_lift; rw_nat_bool; f_equal; lia).
      destruct (Nat.eq_dec s c0) as [-> | Hne].
      + repeat (rw_nat_bool; cbv iota). cbn [subst_cidx subst_sum_cidx].
        rewrite Hlv.
        rewrite (H0k _ v0 0 c0 k0 ltac:(lia)).
        replace (c0 + S k0) with (S c0 + k0) by lia.
        replace (S (c0 + S k0)) with (S c0 + S k0) in Hs2, Hs3 |- * by lia.
        replace (S (S c0 + k0)) with (S c0 + S k0) by lia.
        destruct is_left;
          [rewrite (IHi1 v0 (S c0) k0 H02 Hs2); reflexivity
          | rewrite (IHi2 v0 (S c0) k0 H03 Hs3); reflexivity].
      + repeat (rw_nat_bool; cbv iota).
        try (rewrite (proj2 (Nat.eqb_neq _ c0)) by (destruct (Nat.ltb_spec s (c0 + S k0)); repeat (rw_nat_bool; cbv iota); lia)).
        cbn [subst_cidx subst_sum_cidx].
        rewrite Hlv. rewrite ?lift_cidx_add.
        try replace (1 + c0) with (S c0) by lia.
        try replace (1 + S c0) with (S (S c0)) by lia.
        replace (S (c0 + k0)) with (S c0 + k0) by lia.
        replace (S (c0 + S k0)) with (S c0 + S k0) in Hs2, Hs3 |- * by lia.
        try replace (S (S c0 + k0)) with (S c0 + S k0) by lia.
        rewrite (IHi1 v0 (S c0) k0 H02 Hs2), (IHi2 v0 (S c0) k0 H03 Hs3).
        destruct (Nat.ltb_spec s c0), (Nat.ltb_spec s (c0 + S k0));
          repeat (rw_nat_bool; cbv iota); try lia;
          destruct (Nat.ltb_spec (s - 1) (c0 + k0)), (Nat.eqb_spec (s - 1) (c0 + k0)), (Nat.ltb_spec (s - 1) c0);
          repeat (rw_nat_bool; cbv iota); try lia; f_equal; lia. }
  revert val c k Hc Hk.
  induction T using cty_ind_nested; intros val c k Hc Hk; cbn [subst_cidx_in_cty subst_sum_cty cty_uses_kinds] in *; try reflexivity;
    try (f_equal; apply (IHT _ _ _ Hc Hk));
    try (apply orb_false_iff in Hc as [H01 H02]; apply orb_false_iff in Hk as [Hs1 Hs2];
         rewrite (IHT1 _ _ _ H01 Hs1), (IHT2 _ _ _ H02 Hs2); reflexivity).
  - apply orb_false_iff in Hc as [H01 H02]; apply orb_false_iff in Hk as [Hs1 Hs2].
    rewrite (IHT _ _ _ H01 Hs1), (Hci len val c k H02 Hs2). reflexivity.
  - nat_bool_hyps; destruct (Nat.eq_dec x c) as [-> | Hne]; [exfalso; lia | solve_pair_var x c k].
  - nat_bool_hyps; destruct (Nat.eq_dec b c) as [-> | Hne]; [exfalso; lia | solve_pair_var b c k].
  - apply orb_false_iff in Hc as [H01 H02]; apply orb_false_iff in Hk as [Hs1 Hs2].
    assert (Hlv : lift_cidx 0 1 (CIdxVar (c + k)) = @CIdxVar D (S c + k))
      by (unfold lift_cidx; cbn; unfold ren_lift; rw_nat_bool; f_equal; lia).
    rewrite (IHT1 _ _ _ H01 Hs1), Hlv, !lift_cidx_add. replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
    replace (S (c + k)) with (S c + k) by lia.
    replace (S (c + S k)) with (S c + S k) in Hs2 |- * by lia. rewrite (IHT2 val (S c) k H02 Hs2). reflexivity.
  - apply orb_false_iff in Hc as [H01 H02]; apply orb_false_iff in Hk as [Hs1 Hs2].
    assert (Hlv : lift_cidx 0 1 (CIdxVar (c + k)) = @CIdxVar D (S c + k))
      by (unfold lift_cidx; cbn; unfold ren_lift; rw_nat_bool; f_equal; lia).
    rewrite (IHT1 _ _ _ H01 Hs1), Hlv, !lift_cidx_add. replace (1 + c) with (S c) by lia. replace (1 + S c) with (S (S c)) by lia.
    replace (S (c + k)) with (S c + k) by lia.
    replace (S (c + S k)) with (S c + S k) in Hs2 |- * by lia. rewrite (IHT2 val (S c) k H02 Hs2). reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Hc as [Hc1 Hcr]; apply orb_false_iff in Hk as [Hk1 Hkr].
    rewrite (H2 _ _ _ Hc1 Hk1), (IHf H3 Hcr Hkr). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Hc as [Hc1 Hc2]; apply orb_false_iff in Hk as [Hk1 Hk2].
    rewrite (Hci idx val c k Hc1 Hk1), (IH Hc2 Hk2). reflexivity.
Qed.

Lemma subst_cidx_spec_fix_step : forall (D : JoinDomain) (mot : cty D) (val : cidx D) k,
  cty_uses_kinds true false false false false false false (S k) mot = false ->
  subst_cidx_in_cty (S (S k)) (lift_cidx 0 2 val) (spec_fix_step_cty mot) =
  spec_fix_step_cty (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) mot).
Proof.
  intros D mot val k Hmot. unfold spec_fix_step_cty.
  assert (Hren : forall (T : cty D) k0 (v0 : cidx D),
    cty_uses_kinds true false false false false false false (S k0) T = false ->
    subst_cidx_in_cty (S (S (S k0))) (lift_cidx 0 3 v0) (ren_cty (ren_lift 1 2) T) =
    ren_cty (ren_lift 1 2) (subst_cidx_in_cty (S k0) (lift_cidx 0 1 v0) T)).
  { Ltac solve_fix_ren v c k0 :=
      unfold ren_lift; cbn [subst_cidx subst_cidx_in_cty ren_cidx ren_cty];
      destruct (Nat.ltb_spec v (S c)); repeat (cbn [subst_cidx subst_cidx_in_cty ren_cidx ren_cty]; repeat (rw_nat_bool; cbv iota));
      [ destruct (Nat.ltb_spec v (S (c + k0))),
                 (Nat.ltb_spec v (S (S (S (c + k0))))), (Nat.eqb_spec v (S (S (S (c + k0)))));
          repeat (cbn [subst_cidx subst_cidx_in_cty ren_cidx ren_cty]; repeat (rw_nat_bool; cbv iota));
          try reflexivity; f_equal; lia
      | destruct (Nat.ltb_spec v (S (c + k0))), (Nat.eqb_spec v (S (c + k0)));
          repeat (cbn [subst_cidx subst_cidx_in_cty ren_cidx ren_cty]; repeat (rw_nat_bool; cbv iota)); try lia;
          destruct (Nat.ltb_spec (v + 2) (S (S (S (c + k0))))), (Nat.eqb_spec (v + 2) (S (S (S (c + k0)))));
          repeat (cbn [subst_cidx subst_cidx_in_cty ren_cidx ren_cty]; repeat (rw_nat_bool; cbv iota));
          try lia; try reflexivity;
          destruct (Nat.ltb_spec (v - 1) (S c));
          repeat (cbn [subst_cidx subst_cidx_in_cty ren_cidx ren_cty]; repeat (rw_nat_bool; cbv iota));
          try lia; try reflexivity; f_equal; lia ].
    assert (Hci : forall (i : cidx D) c k0 (v0 : cidx D),
      cidx_uses_kinds true false false false false (S (c + k0)) i = false ->
      subst_cidx (S (S (S (c + k0)))) (lift_cidx 0 (S (S (S c))) v0) (ren_cidx (ren_lift (S c) 2) i) =
      ren_cidx (ren_lift (S c) 2) (subst_cidx (S (c + k0)) (lift_cidx 0 (S c) v0) i)).
    { induction i; intros c k0 v0 Hu; cbn [subst_cidx ren_cidx cidx_uses_kinds orb] in *; try reflexivity;
        try (apply orb_false_iff in Hu as [Hu1 Hu2]; rewrite (IHi1 _ _ _ Hu1), (IHi2 _ _ _ Hu2); reflexivity);
        try (f_equal; apply (IHi _ _ _ Hu)).
      - destruct (Nat.eq_dec x (S (c + k0))) as [-> | Hne].
        + unfold ren_lift at 1 3. rw_nat_bool.
          destruct (Nat.ltb_spec (S (c + k0)) (S c)); [lia |].
          repeat (rw_nat_bool; cbv iota).
          destruct (Nat.ltb_spec (S (c + k0) + 2) (S (S (S (c + k0))))); [lia |].
          destruct (Nat.eqb_spec (S (c + k0) + 2) (S (S (S (c + k0))))); [| lia].
          unfold lift_cidx. rewrite ren_cidx_comp. apply ren_cidx_ext.
          intro y. unfold ren_lift. rw_nat_bool.
          destruct (Nat.ltb_spec (y + S c) (S c)); lia.
        + solve_fix_ren x c k0.
      - nat_bool_hyps; destruct (Nat.eqb_spec b (S (c + k0))) as [Heq | Hne];
          [lia | solve_fix_ren b c k0].
      - nat_bool_hyps; destruct (Nat.eqb_spec p (S (c + k0))) as [Heq | Hne];
          [lia | solve_fix_ren p c k0].
      - nat_bool_hyps; destruct (Nat.eqb_spec p (S (c + k0))) as [Heq | Hne];
          [lia | solve_fix_ren p c k0].
      - apply orb_false_iff in Hu as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
        assert (Hsh : forall y, ren_shift (ren_lift (S c) 2) y = ren_lift (S (S c)) 2 y).
        { intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity |].
          destruct (Nat.leb_spec y c), (Nat.leb_spec y (S c)); repeat (rw_nat_bool; cbv iota); lia. }
        repeat erewrite (ren_cidx_ext _ (ren_shift (ren_lift (S c) 2)) (ren_lift (S (S c)) 2) _ Hsh).
        rewrite !lift_cidx_add.
        replace (1 + S (S (S c))) with (S (S (S (S c)))) by lia.
        replace (1 + S c) with (S (S c)) by lia.
        replace (S (S (S (S (c + k0))))) with (S (S (S (S c + k0)))) by lia.
        replace (S (S (c + k0))) with (S (S c + k0)) by lia.
        replace (S (S (c + k0))) with (S (S c + k0)) in H2, H3 by lia.
        rewrite (IHi1 (S c) k0 v0 H2), (IHi2 (S c) k0 v0 H3).
        destruct (Nat.eqb_spec s (S (c + k0))) as [Heq | Hne];
          [lia | solve_fix_ren s c k0]. }
    assert (Hct : forall (T0 : cty D) c k0 (v0 : cidx D),
      cty_uses_kinds true false false false false false false (S (c + k0)) T0 = false ->
      subst_cidx_in_cty (S (S (S (c + k0)))) (lift_cidx 0 (S (S (S c))) v0) (ren_cty (ren_lift (S c) 2) T0) =
      ren_cty (ren_lift (S c) 2) (subst_cidx_in_cty (S (c + k0)) (lift_cidx 0 (S c) v0) T0)).
    { induction T0 using cty_ind_nested; intros c k0 v0 Hu; cbn [subst_cidx_in_cty ren_cty cty_uses_kinds map orb] in *; try reflexivity;
        try (f_equal; apply (IHT0 _ _ _ Hu));
        try (apply orb_false_iff in Hu as [Hu1 Hu2]; rewrite (IHT0_1 _ _ _ Hu1), (IHT0_2 _ _ _ Hu2); reflexivity).
      - apply orb_false_iff in Hu as [Hu1 Hu2]. rewrite (IHT0 _ _ _ Hu1), (Hci _ _ _ _ Hu2). reflexivity.
      - nat_bool_hyps; destruct (Nat.eqb_spec x (S (c + k0))) as [Heq | Hne];
          [lia | solve_fix_ren x c k0].
      - nat_bool_hyps; destruct (Nat.eqb_spec b (S (c + k0))) as [Heq | Hne];
          [lia | solve_fix_ren b c k0].
      - apply orb_false_iff in Hu as [Hu1 Hu2]. rewrite (IHT0_1 _ _ _ Hu1).
        assert (Hsh : forall y, ren_shift (ren_lift (S c) 2) y = ren_lift (S (S c)) 2 y).
        { intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity |].
          destruct (Nat.leb_spec y c), (Nat.leb_spec y (S c)); repeat (rw_nat_bool; cbv iota); lia. }
        erewrite (ren_cty_ext _ (ren_shift (ren_lift (S c) 2)) (ren_lift (S (S c)) 2) _ Hsh).
        erewrite (ren_cty_ext _ (ren_shift (ren_lift (S c) 2)) (ren_lift (S (S c)) 2) _ Hsh).
        rewrite !lift_cidx_add.
        replace (1 + S (S (S c))) with (S (S (S (S c)))) by lia.
        replace (1 + S c) with (S (S c)) by lia.
        replace (S (S (S (S (c + k0))))) with (S (S (S (S c + k0)))) by lia.
        replace (S (S (c + k0))) with (S (S c + k0)) by lia.
        replace (S (S (c + k0))) with (S (S c + k0)) in Hu2 by lia.
        rewrite (IHT0_2 (S c) k0 v0 Hu2). reflexivity.
      - apply orb_false_iff in Hu as [Hu1 Hu2]. rewrite (IHT0_1 _ _ _ Hu1).
        assert (Hsh : forall y, ren_shift (ren_lift (S c) 2) y = ren_lift (S (S c)) 2 y).
        { intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity |].
          destruct (Nat.leb_spec y c), (Nat.leb_spec y (S c)); repeat (rw_nat_bool; cbv iota); lia. }
        erewrite (ren_cty_ext _ (ren_shift (ren_lift (S c) 2)) (ren_lift (S (S c)) 2) _ Hsh).
        erewrite (ren_cty_ext _ (ren_shift (ren_lift (S c) 2)) (ren_lift (S (S c)) 2) _ Hsh).
        rewrite !lift_cidx_add.
        replace (1 + S (S (S c))) with (S (S (S (S c)))) by lia.
        replace (1 + S c) with (S (S c)) by lia.
        replace (S (S (S (S (c + k0))))) with (S (S (S (S c + k0)))) by lia.
        replace (S (S (c + k0))) with (S (S c + k0)) by lia.
        replace (S (S (c + k0))) with (S (S c + k0)) in Hu2 by lia.
        rewrite (IHT0_2 (S c) k0 v0 Hu2). reflexivity.
      - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
        inversion H; subst; cbn in H2. apply orb_false_iff in Hu as [Hu1 Hur]. rewrite (H2 _ _ _ Hu1), (IHf H3 Hur). reflexivity.
      - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
        apply orb_false_iff in Hu as [Hu1 Hu2]. rewrite (Hci _ _ _ _ Hu1), (IH Hu2). reflexivity. }
    intros T k0 v0 HT. exact (Hct T 0 k0 v0 HT). }
  assert (Hren_use : cty_uses_kinds true false false false false false false (S (S (S k))) (ren_cty (ren_lift 1 2) mot) = false).
  { eapply cty_uses_kinds_ren_gen; [| exact Hmot].
    intro y. unfold ren_lift. destruct (Nat.ltb_spec y 1); lia. }
  assert (Hlift_23 : lift_cidx 0 1 (lift_cidx 0 2 val) = lift_cidx 0 3 val) by (rewrite lift_cidx_add; reflexivity).
  rewrite (subst_cidx_in_cty_subst_cidx D (ren_cty (ren_lift 1 2) mot) (CIdxAdd (CIdxVar 1) (CIdxLit 1)) (lift_cidx 0 2 val) 0 (S (S k)) ltac:(lia) ltac:(cbn; reflexivity) Hren_use).
  rewrite Hlift_23, (Hren mot k val Hmot). cbn [subst_cidx]. rw_nat_bool. reflexivity.
Qed.

(* Environment demand relation for shrinking ctype_uses along branch_rel *)

Definition cbinding_demand_rel {D : JoinDomain} (env1 : cenv D) (x : nat) (e1 e2 : cbinding D) : Prop :=
  cbinder e1 = cbinder e2 /\
  cty_alpha_eq (cannotation e1) (cannotation e2) /\
  branch_rel (ctype_uses e1) (ctype_uses e2) /\
  (forall row, CTypeDemand (skipn (S x) env1) (cannotation e1) row -> vec_allows row (ctype_uses e2) -> vec_allows row (ctype_uses e1)).

Definition cenv_demand_rel {D : JoinDomain} (env1 env2 : cenv D) : Prop :=
  length env1 = length env2 /\
  forall x e2, clookup env2 x = Some e2 ->
    exists e1, clookup env1 x = Some e1 /\ cbinding_demand_rel env1 x e1 e2.

Lemma cenv_demand_rel_alpha : forall (D : JoinDomain) (env1 env2 : cenv D),
  cenv_demand_rel env1 env2 -> cenv_alpha_eq env1 env2.
Proof.
  intros D env1. induction env1 as [| e1 rest1 IH]; intros [| e2 rest2] [Hlen Hlk];
    cbn in Hlen; try discriminate; [constructor |].
  destruct (Hlk 0 e2 eq_refl) as [e1' [He1' [_ [Ha _]]]].
  cbn in He1'; inversion He1'; subst e1'. constructor; [exact Ha |].
  apply IH; split; [lia |].
  intros x e' Hl. destruct (Hlk (S x) e' Hl) as [e1'' [Hl1 Hbd]].
  exists e1''; split; [exact Hl1 | exact Hbd].
Qed.

Lemma cenv_demand_rel_cons : forall (D : JoinDomain) (env1 env2 : cenv D) xb ann1 ann2 a1 a2,
  cenv_demand_rel env1 env2 ->
  cty_alpha_eq ann1 ann2 ->
  CTypeDemand env1 ann1 a1 ->
  branch_rel a1 a2 ->
  cenv_demand_rel
    ({| cbinder := xb; cannotation := ann1; ctype_uses := a1 |} :: env1)
    ({| cbinder := xb; cannotation := ann2; ctype_uses := a2 |} :: env2).
Proof.
  intros D env1 env2 xb ann1 ann2 a1 a2 [Hlen Hlk] Hann Ha1 Hbr.
  split; [cbn; congruence |].
  intros [| x'] e2 Hl; cbn in Hl.
  - inversion Hl; subst e2.
    eexists; split; [reflexivity |].
    cbn. repeat split; [exact Hann | exact Hbr |].
    intros row Hrow _.
    rewrite (ctype_demand_unique D _ _ _ row a1 (cenv_alpha_eq_refl D env1) Hrow Ha1).
    apply vec_allows_refl.
  - destruct (Hlk x' e2 Hl) as [e1 [Hl1 [Hb [Ha [Hbr' Hrow]]]]].
    exists e1; split; [exact Hl1 |].
    repeat split; [exact Hb | exact Ha | exact Hbr' | exact Hrow].
Qed.

Lemma cenv_demand_rel_cons_same : forall (D : JoinDomain) (env1 env2 : cenv D) xb ann1 ann2 a,
  cenv_demand_rel env1 env2 ->
  cty_alpha_eq ann1 ann2 ->
  CTypeDemand env1 ann1 a ->
  cenv_demand_rel
    ({| cbinder := xb; cannotation := ann1; ctype_uses := a |} :: env1)
    ({| cbinder := xb; cannotation := ann2; ctype_uses := a |} :: env2).
Proof.
  intros D env1 env2 xb ann1 ann2 a Hrel Hann Ha.
  apply cenv_demand_rel_cons; [exact Hrel | exact Hann | exact Ha | apply branch_rel_refl].
Qed.

Lemma cenv_demand_rel_refl : forall (D : JoinDomain) (env : cenv D),
  cenv_demand_rel env env.
Proof.
  intros D env. split; [reflexivity |].
  intros x e Hl. exists e; split; [exact Hl |].
  split; [reflexivity | split; [apply cty_alpha_eq_refl | split; [apply branch_rel_refl | intros row _ Hva; exact Hva]]].
Qed.

Lemma CTypeDemand_alpha_ty : forall (D : JoinDomain) (env : cenv D) (T1 : cty D) d,
  CTypeDemand env T1 d ->
  forall T2, cty_alpha_eq T1 T2 -> CTypeDemand env T2 d.
Proof.
  intros D env T1 d H.
  induction H using CTypeDemand_ind_mut with
    (P := fun env T1 d _ => forall T2, cty_alpha_eq T1 T2 -> CTypeDemand env T2 d)
    (P0 := fun env fs1 df _ => forall fs2,
             Forall2 (fun '(n1, g1, t1) '(n2, g2, t2) => n1 = n2 /\ g1 = g2 /\ cty_alpha_eq t1 t2) fs1 fs2 ->
             CRecordFieldDemand env fs2 df)
    (P1 := fun env ls1 dl _ => forall ls2, ls1 = ls2 -> CIdxListDemand env ls2 dl);
    intros T2 Halpha;
    try solve [destruct T2; unfold cty_alpha_eq in Halpha; cbn in Halpha; try discriminate;
               inversion Halpha; subst; constructor;
               try (apply IHCTypeDemand; assumption);
               try (apply IHCTypeDemand1; assumption);
               try (apply IHCTypeDemand2; assumption);
               try assumption].
  - destruct T2; unfold cty_alpha_eq in Halpha; cbn in Halpha; try discriminate.
    inversion Halpha; subst. eapply CTypeTVar; eassumption.
  - destruct T2; unfold cty_alpha_eq in Halpha; cbn in Halpha; try discriminate.
    inversion Halpha; subst. eapply CTypeTUnbox; eassumption.
  - destruct T2; unfold cty_alpha_eq in Halpha; cbn in Halpha; try discriminate.
    inversion Halpha as [[Hs Hr Hdom Hcod]]. subst.
    eapply CTypePi; [apply IHCTypeDemand1; exact Hdom | | assumption].
    eapply CTypeDemand_alpha_env;
      [| apply IHCTypeDemand2; exact Hcod]; constructor; [cbn; exact Hdom | apply cenv_alpha_eq_refl].
  - destruct T2; unfold cty_alpha_eq in Halpha; cbn in Halpha; try discriminate.
    inversion Halpha as [[Hr Hf Hs]]. subst.
    eapply CTypeSigma; [apply IHCTypeDemand1; exact Hf | | assumption].
    eapply CTypeDemand_alpha_env;
      [| apply IHCTypeDemand2; exact Hs]; constructor; [cbn; exact Hf | apply cenv_alpha_eq_refl].
  - destruct T2; unfold cty_alpha_eq in Halpha; cbn in Halpha; try discriminate.
    inversion Halpha as [[Hid Hfs]]. subst.
    constructor. apply IHCTypeDemand.
    clear - Hfs. revert fields0 Hfs.
    induction fields as [| [[n1 g1] t1] r1 IH]; intros [| [[n2 g2] t2] r2] Hfs; cbn in *;
      try discriminate; [constructor |].
    inversion Hfs; constructor; [repeat split; unfold cty_alpha_eq; congruence | apply IH; congruence].
  - inversion Halpha as [| ? y ? lrest Hy Hrest]; subst.
    destruct y as [[n2 g2] t2], Hy as [<- [<- Hft]].
    constructor; [apply IHCTypeDemand; exact Hft | apply IHCTypeDemand0; exact Hrest].
Qed.

Lemma CTypeDemand_alpha : forall (D : JoinDomain) (T1 T2 : cty D) (env1 env2 : cenv D) d,
  cty_alpha_eq T1 T2 ->
  cenv_alpha_eq env1 env2 ->
  CTypeDemand env1 T1 d ->
  CTypeDemand env2 T2 d.
Proof.
  intros D T1 T2 env1 env2 d HT He H.
  eapply CTypeDemand_alpha_env; [exact He | eapply CTypeDemand_alpha_ty; [exact H | exact HT]].
Qed.

Lemma cenv_alpha_eq_sym : forall (D : JoinDomain) (env1 env2 : cenv D),
  cenv_alpha_eq env1 env2 -> cenv_alpha_eq env2 env1.
Proof.
  intros D env1 env2 H. induction H; constructor; [apply cty_alpha_eq_sym; exact H | exact IHForall2].
Qed.

Lemma record_extend_demand_rel : forall (D : JoinDomain) (env2 : cenv D) bs fields ext2 env1 fields1,
  CRecordExtendEnv env2 bs fields ext2 ->
  cenv_demand_rel env1 env2 ->
  Forall2 (fun '(n1, g1, t1) '(n2, g2, t2) => n1 = n2 /\ g1 = g2 /\ cty_alpha_eq t1 t2) fields1 fields ->
  exists ext1, CRecordExtendEnv env1 bs fields1 ext1 /\ cenv_demand_rel ext1 ext2.
Proof.
  intros D env2 bs fields ext2 env1 fields1 Hext. revert env1 fields1.
  induction Hext; intros env1 fields1 Hrel Hfs; inversion Hfs as [| [[fn1 fg1] ft1] [[fn2 fg2] ft2] fs1' fs2' [Hn [Hg Hft]] Hrest]; subst.
  - exists env1; split; [constructor | exact Hrel].
  - assert (Hrow : CTypeDemand env1 ft1 row) by
      (eapply CTypeDemand_alpha; [apply cty_alpha_eq_sym; exact Hft | apply cenv_alpha_eq_sym, cenv_demand_rel_alpha; exact Hrel | exact H]).
    assert (Hrel' : cenv_demand_rel ({| cbinder := b; cannotation := ft1; ctype_uses := row |} :: env1)
                                    ({| cbinder := b; cannotation := ft; ctype_uses := row |} :: env)).
    { apply cenv_demand_rel_cons_same; [exact Hrel | exact Hft | exact Hrow]. }
    assert (Hfs' : Forall2 (fun '(n1, g1, t1) '(n2, g2, t2) => n1 = n2 /\ g1 = g2 /\ cty_alpha_eq t1 t2)
                     (map (fun '(n0, g0, t0) => (n0, g0, lift_cty 0 1 t0)) fs1')
                     (map (fun '(n0, g0, t0) => (n0, g0, lift_cty 0 1 t0)) rest)).
    { clear - Hrest. induction Hrest; constructor; [| exact IHHrest].
      destruct x as [[n1 g1] t1], y as [[n2 g2] t2], H as [-> [-> Ht]].
      repeat split; apply ren_cty_alpha_eq; exact Ht. }
    destruct (IHHext _ _ Hrel' Hfs') as [ext1 [Hext1 Hrel_ext]].
    exists ext1; split; [eapply CRecordExtCons; [exact Hrow | exact Hext1] | exact Hrel_ext].
Qed.

Lemma branch_vec_mono : forall (D : JoinDomain) (u1 u2 u v1 v2 : list (grade D)),
  BranchVec u1 u2 u ->
  branch_rel v1 u1 ->
  branch_rel v2 u2 ->
  exists v, BranchVec v1 v2 v /\ branch_rel v u.
Proof.
  intros D u1 u2 u v1 v2 Hbr H1 H2. unfold BranchVec, branch_rel in *.
  destruct (grade_join D) as [j |] eqn:Hj.
  - subst u. exists (vec_join j v1 v2); split; [reflexivity |].
    apply vec_allows_join_mono; [exact Hj | exact H1 | exact H2].
  - destruct Hbr as [-> ->]. subst. exists u2; split; [split; reflexivity | reflexivity].
Qed.

Lemma app_result_ty_alpha : forall (D : JoinDomain) (dom1 dom2 cod1 cod2 : cty D) arg res,
  cty_alpha_eq dom1 dom2 ->
  cty_alpha_eq cod1 cod2 ->
  app_result_ty dom2 cod2 arg = Some res ->
  exists res1, app_result_ty dom1 cod1 arg = Some res1 /\ cty_alpha_eq res1 res.
Proof.
  intros D dom1 dom2 cod1 cod2 arg res Hdom Hcod Happ.
  unfold app_result_ty in *.
  assert (Heq_dom : erase_hints dom1 = erase_hints dom2) by exact Hdom.
  destruct dom1, dom2; cbn in Heq_dom; try discriminate;
    try (destruct (cty_uses_var 0 cod2) eqn:E2; [discriminate |];
         rewrite (cty_uses_var_alpha_eq D 0 cod1 cod2 Hcod), E2;
         inversion Happ; subst; eexists; split; [reflexivity | apply cty_alpha_eq_unshift; exact Hcod]).
  - destruct (term_as_cidx arg) as [idx |].
    + inversion Happ; subst. eexists; split; [reflexivity | apply subst_cidx_alpha_eq; exact Hcod].
    + destruct (cty_uses_var 0 cod2) eqn:E2; [discriminate |].
      rewrite (cty_uses_var_alpha_eq D 0 cod1 cod2 Hcod), E2.
      inversion Happ; subst. eexists; split; [reflexivity | apply cty_alpha_eq_unshift; exact Hcod].
  - destruct (term_as_cidx arg), arg;
      try (inversion Happ; subst; eexists; split;
           [reflexivity | apply cty_alpha_eq_subst_tvar; [apply cty_alpha_eq_refl | exact Hcod]]).
    all: destruct (cty_uses_var 0 cod2) eqn:E2; [discriminate |];
         rewrite (cty_uses_var_alpha_eq D 0 cod1 cod2 Hcod), E2;
         inversion Happ; subst; eexists; split; [reflexivity | apply cty_alpha_eq_unshift; exact Hcod].
Qed.

Lemma branch_rel_scale_grade : forall (D : JoinDomain) (q1 q2 : grade D) (u1 u2 : list (grade D)),
  allows q1 q2 ->
  (grade_join D = None -> q1 = q2) ->
  branch_rel u1 u2 ->
  branch_rel (vec_scale q1 u1) (vec_scale q2 u2).
Proof.
  intros D q1 q2 u1 u2 Hq Hnone Hu. unfold branch_rel in *.
  destruct (grade_join D).
  - apply vec_allows_scale; assumption.
  - rewrite (Hnone eq_refl), Hu. reflexivity.
Qed.

Lemma cenv_alpha_eq_skipn : forall (D : JoinDomain) (env1 env2 : cenv D) n,
  cenv_alpha_eq env1 env2 -> cenv_alpha_eq (skipn n env1) (skipn n env2).
Proof.
  intros D env1 env2 n H. revert n.
  induction H; intros [| n]; cbn; try apply Forall2_nil; try exact H; try apply IHForall2.
  constructor; [exact H | exact H0].
Qed.

Lemma Forall2_rev_preserves {A B : Type} (R : A -> B -> Prop) xs ys :
  Forall2 R xs ys -> Forall2 R (rev xs) (rev ys).
Proof.
  intro H. induction H; cbn; [constructor |].
  apply Forall2_app; [exact IHForall2 | repeat constructor; assumption].
Qed.

Lemma record_allows_mono : forall (D : JoinDomain) (s : grade D) fields fields1 us1 us2,
  CRecordFieldAllows s fields us2 ->
  Forall2 (@allows D) us1 us2 ->
  Forall2 (fun '(n1, g1, t1) '(n2, g2, t2) => n1 = n2 /\ g1 = g2 /\ cty_alpha_eq t1 t2) fields1 fields ->
  CRecordFieldAllows s fields1 us1.
Proof.
  intros D s fields fields1 us1 us2 Hfa_rec Hfa Hfs_a.
  revert fields1 us1 Hfa Hfs_a.
  induction Hfa_rec; intros [| [[n1 g1] t1] r1] [| u1 us1] Hfa Hfs; inversion Hfs; subst;
    [ apply CRecordAllowsNil
    | inversion Hfa
    | inversion Hfa
    | inversion Hfa; subst;
      match goal with
      | Ha1 : allows ?a ?b, Ha2 : allows ?b ?c, Hn : context [cty_alpha_eq] |- _ =>
          cbn in Hn; destruct Hn as [<- [<- _]]; apply CRecordAllowsCons;
          [ eapply allows_trans; [exact Ha1 | exact Ha2] | eapply IHHfa_rec; eassumption ]
      end ].
Qed.

Lemma Subty_alpha : forall (D : JoinDomain) (env1 : cenv D) A1 B1,
  Subty env1 A1 B1 ->
  forall env2 A2 B2,
  cenv_alpha_eq env1 env2 ->
  cty_alpha_eq A1 A2 ->
  cty_alpha_eq B1 B2 ->
  Subty env2 A2 B2.
Proof.
  intros D env1 A1 B1 H.
  induction H; intros env2 A2 B2 He HA HB.
  - apply SubRefl. eapply cty_alpha_eq_trans; [apply cty_alpha_eq_sym; exact HA | eapply cty_alpha_eq_trans; [exact H | exact HB]].
  - destruct A2, B2; unfold cty_alpha_eq in HA, HB; cbn in HA, HB; try discriminate;
      inversion HA as [[Hq1 HA1]]; inversion HB as [[Hq2 HB1]]; subst;
      apply SubBox; [assumption | apply IHSubty; [exact He | exact HA1 | exact HB1]].
  - destruct A2, B2; unfold cty_alpha_eq in HA, HB; cbn in HA, HB; try discriminate;
      inversion HA as [[Hs1 Hr1 HA1 HB1]]; inversion HB as [[Hs2 Hr2 HA2 HB2]]; subst;
      eapply SubPi; [assumption | assumption | apply IHSubty1; [exact He | exact HA2 | exact HA1] |].
    apply IHSubty2; [constructor; [cbn; exact HA2 | exact He] | exact HB1 | exact HB2].
  - destruct A2, B2; unfold cty_alpha_eq in HA, HB; cbn in HA, HB; try discriminate;
      inversion HA as [[Hr1 HA1 HB1]]; inversion HB as [[Hr2 HA2 HB2]]; subst;
      eapply SubSigma; [assumption | apply IHSubty1; [exact He | exact HA1 | exact HA2] |].
    apply IHSubty2; [constructor; [cbn; exact HA1 | exact He] | exact HB1 | exact HB2].
  - destruct A2, B2; unfold cty_alpha_eq in HA, HB; cbn in HA, HB; try discriminate;
      inversion HA as [[HA1 HB1]]; inversion HB as [[HA2 HB2]]; subst;
      apply SubSum; [apply IHSubty1; [exact He | exact HA1 | exact HA2] | apply IHSubty2; [exact He | exact HB1 | exact HB2]].
  - destruct A2, B2; unfold cty_alpha_eq in HA, HB; cbn in HA, HB; try discriminate;
      inversion HA as [[HA1 Hl1]]; inversion HB as [[HA2 Hl2]]; subst;
      apply SubVec; [assumption | apply IHSubty; [exact He | exact HA1 | exact HA2]].
Qed.

Lemma core_derives_cenv_rel : forall (D : JoinDomain),
  ErasureDomain D ->
  forall (env2 : cenv D) t j2,
  CoreDerives env2 t j2 ->
  forall env1, cenv_demand_rel env1 env2 ->
  exists j1,
    CoreDerives env1 t j1 /\
    cty_alpha_eq (cresult_type j1) (cresult_type j2) /\
    branch_rel (ccomp_demand j1) (ccomp_demand j2) /\
    branch_rel (ctype_demand_row j1) (ctype_demand_row j2).
Proof.
  intros D ED env2 t j2 H.
  induction H using CoreDerives_ind_mut with
    (P := fun env2 t j2 _ => forall env1, cenv_demand_rel env1 env2 ->
            exists j1, CoreDerives env1 t j1 /\
              cty_alpha_eq (cresult_type j1) (cresult_type j2) /\
              branch_rel (ccomp_demand j1) (ccomp_demand j2) /\
              branch_rel (ctype_demand_row j1) (ctype_demand_row j2))
    (P0 := fun env2 fs u2 v2 _ => forall env1, cenv_demand_rel env1 env2 ->
             exists u1 v1, CRecordElemDerives env1 fs u1 v1 /\
               branch_rel u1 u2 /\ branch_rel v1 v2);
    intros env1 Hrel; pose proof (cenv_demand_rel_alpha D env1 _ Hrel) as Halpha;
    pose proof (proj1 Hrel) as Hlen.
  - (* CoreVar *)
    lazymatch goal with
    | Hl : clookup _ x = Some e, Htd : CTypeDemand _ _ row, Hva : vec_allows row _ |- _ =>
        destruct Hrel as [Hl_len Hlk];
        destruct (Hlk x e Hl) as [e1 [Hl1 [Hb [Ha [Hbr Hrow_fn]]]]];
        assert (Hsk_alpha : cenv_alpha_eq (skipn (S x) env1) (skipn (S x) env)) by
          (apply cenv_alpha_eq_skipn; exact Halpha);
        assert (Hrow1 : CTypeDemand (skipn (S x) env1) (cannotation e1) row) by
          (eapply CTypeDemand_alpha; [apply cty_alpha_eq_sym; exact Ha | apply cenv_alpha_eq_sym; exact Hsk_alpha | exact Htd]);
        eexists; split; [| split; [| split]]; cbn [cresult_type ccomp_demand ctype_demand_row];
        [ eapply CoreVar; [exact Hl1 | exact Hrow1 | exact (Hrow_fn row Hrow1 Hva)]
        | apply ren_cty_alpha_eq; exact Ha
        | rewrite Hl_len; apply branch_rel_refl
        | unfold branch_rel in *; destruct (grade_join D); [| cbn [ctype_demand_row]; rewrite Hbr; reflexivity];
          cbn [ctype_demand_row]; apply Forall2_app; [apply vec_allows_refl | exact Hbr] ]
    end.
  - (* CoreNatVal *)
    lazymatch goal with
    | Hd : CIdxDemand env i d |- _ =>
        assert (Hd1 : CIdxDemand env1 i d) by (eapply CIdxDemand_alpha_env; [apply cenv_alpha_eq_sym; exact Halpha | exact Hd]);
        eexists; split; [| split; [| split]];
        [ apply CoreNatVal; exact Hd1
        | apply cty_alpha_eq_refl
        | cbn [ccomp_demand]; apply branch_rel_refl
        | cbn [ctype_demand_row]; rewrite Hlen; apply branch_rel_refl ]
    end.
  - (* CoreBoolVal *)
    eexists; split; [| split; [| split]];
    [ apply CoreBoolVal
    | apply cty_alpha_eq_refl
    | cbn [ccomp_demand]; rewrite Hlen; apply branch_rel_refl
    | cbn [ctype_demand_row]; rewrite Hlen; apply branch_rel_refl ].
  - (* CoreTypeVal *)
    lazymatch goal with
    | Hd : CTypeDemand env T v, Hlv : CUniverseLevel env T lvl |- _ =>
        assert (Hv1 : CTypeDemand env1 T v) by (eapply CTypeDemand_alpha_env; [apply cenv_alpha_eq_sym; exact Halpha | exact Hd]);
        assert (Hlv1 : CUniverseLevel env1 T lvl) by (eapply CUniverseLevel_alpha_env; [apply cenv_alpha_eq_sym; exact Halpha | exact Hlv]);
        eexists; split; [| split; [| split]];
        [ eapply CoreTypeVal; [exact Hv1 | exact Hlv1]
        | apply cty_alpha_eq_refl
        | cbn [ccomp_demand]; rewrite Hlen; apply branch_rel_refl
        | cbn [ctype_demand_row]; apply branch_rel_refl ]
    end.
  - (* CoreLam *)
    lazymatch goal with
    | Ha : CTypeDemand env dom a, Hs : allows (nth_grade u 0) s, Hr : allows (nth_grade v 0) r |- _ =>
        assert (Ha1 : CTypeDemand env1 dom a) by (eapply CTypeDemand_alpha_env; [apply cenv_alpha_eq_sym; exact Halpha | exact Ha]);
        destruct (IHCoreDerives _ (cenv_demand_rel_cons_same D env1 env x dom dom a Hrel (cty_alpha_eq_refl D dom) Ha1))
          as [[cod1 u1 v1] [Hb1 [Hcod [Hu Hv]]]];
        cbn in Hcod, Hu, Hv;
        eexists; split; [| split; [| split]];
        [ eapply CoreLam; [exact Ha1 | exact Hb1 | eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hu) | exact Hs]
                          | eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hv) | exact Hr]]
        | cbn [cresult_type]; unfold cty_alpha_eq in *; cbn; congruence
        | cbn [ccomp_demand]; apply branch_rel_tl; exact Hu
        | cbn [ctype_demand_row]; apply branch_rel_add; [apply branch_rel_refl | apply branch_rel_tl; exact Hv] ]
    end.
  - (* CoreApp *)
    lazymatch goal with
    | Hka_eq : cty_alpha_eq kind dom,
      Ha_dom : CTypeDemand env dom a_dom,
      Hb_cod : CTypeDemand _ cod b,
      Hnb : allows (nth_grade b 0) r,
      Huniv : forall lvl arg_ty, dom = CUniv lvl -> _,
      Hres : app_result_ty dom cod arg = Some res_ty,
      Hz_eq : z_type = app_type_arg_demand dom arg u_arg v_arg |- _ =>
        destruct (IHCoreDerives1 _ Hrel) as [[tf1 w1 v_fn1] [Hfn1 [Htf [Hw Hvfn]]]];
        destruct (IHCoreDerives2 _ Hrel) as [[ka1 u_arg1 v_arg1] [Harg1 [Hka [Huarg Hvarg]]]];
        cbn in Htf, Hka, Hw, Hvfn, Huarg, Hvarg;
        destruct tf1 as [| | | | | | | x1 s1 r1 dom1 cod1 | | | | |]; unfold cty_alpha_eq in Htf; cbn in Htf; try discriminate;
        inversion Htf as [[Hs_eq Hr_eq Hdom_eq Hcod_eq]]; subst s1 r1;
        assert (Hdom_a : cty_alpha_eq dom1 dom) by exact Hdom_eq;
        assert (Hcod_a : cty_alpha_eq cod1 cod) by exact Hcod_eq;
        assert (Ha_dom1 : CTypeDemand env1 dom1 a_dom) by
          (eapply CTypeDemand_alpha; [apply cty_alpha_eq_sym; exact Hdom_a | apply cenv_alpha_eq_sym; exact Halpha | exact Ha_dom]);
        assert (Hb1 : CTypeDemand ({| cbinder := x1; cannotation := dom1; ctype_uses := a_dom |} :: env1) cod1 b) by
          (eapply CTypeDemand_alpha; [apply cty_alpha_eq_sym; exact Hcod_a | | exact Hb_cod]; constructor; [cbn; apply cty_alpha_eq_sym; exact Hdom_a | apply cenv_alpha_eq_sym; exact Halpha]);
        assert (Hka1 : cty_alpha_eq ka1 dom1) by (eapply cty_alpha_eq_trans; [exact Hka | eapply cty_alpha_eq_trans; [exact Hka_eq | apply cty_alpha_eq_sym; exact Hdom_a]]);
        assert (Huniv1 : forall lvl arg_ty, dom1 = CUniv lvl ->
                  (arg = CTypeVal arg_ty \/ (exists y, arg = CVar y /\ arg_ty = CTVar y)) ->
                  CUniverseLevel env1 arg_ty lvl) by
          (intros lvl arg_ty Hdom1 Hcase;
           assert (Hdom_u : dom = CUniv lvl) by
             (unfold cty_alpha_eq in Hdom_a; rewrite Hdom1 in Hdom_a; cbn in Hdom_a; destruct dom; cbn in Hdom_a; try discriminate; congruence);
           eapply CUniverseLevel_alpha_env; [apply cenv_alpha_eq_sym; exact Halpha | exact (Huniv lvl arg_ty Hdom_u Hcase)]);
        destruct (app_result_ty_alpha D dom1 dom cod1 cod arg res_ty Hdom_a Hcod_a Hres) as [res1 [Hres1 Hres_a]];
        assert (Hz1 : branch_rel (app_type_arg_demand dom1 arg u_arg1 v_arg1) z_type) by
          (rewrite Hz_eq; unfold app_type_arg_demand;
           assert (Heq_u : erase_hints dom1 = erase_hints dom) by exact Hdom_a;
           destruct dom1, dom; cbn in Heq_u; try discriminate; try exact Huarg;
           destruct arg; try exact Huarg; exact Hvarg);
        eexists; split; [| split; [| split]];
        [ eapply CoreApp; [exact Hfn1 | exact Harg1 | exact Hka1 | exact Ha_dom1 | exact Hb1 | exact Hnb | exact Huniv1 | exact Hres1 | reflexivity]
        | cbn [cresult_type]; exact Hres_a
        | cbn [ccomp_demand]; apply branch_rel_add; [exact Hw | apply branch_rel_scale; exact Huarg]
        | cbn [ctype_demand_row]; apply branch_rel_add; [apply branch_rel_refl | apply branch_rel_scale; exact Hz1] ]
    end.
  - (* CoreLet *)
    lazymatch goal with
    | Ha : CTypeDemand env ann a_ann,
      Hrt_eq : cty_alpha_eq rhs_ty ann,
      Hs : allows (nth_grade u_bod 0) s,
      Hr : allows (nth_grade v_bod 0) r,
      Hu_free : cty_uses_var 0 bod_ty = false |- _ =>
        assert (Ha1 : CTypeDemand env1 ann a_ann) by (eapply CTypeDemand_alpha_env; [apply cenv_alpha_eq_sym; exact Halpha | exact Ha]);
        destruct (IHCoreDerives1 _ Hrel) as [[rt1 ur1 vr1] [Hrhs1 [Hrt [Hur Hvr]]]];
        destruct (IHCoreDerives2 _ (cenv_demand_rel_cons_same D env1 env x ann ann a_ann Hrel (cty_alpha_eq_refl D ann) Ha1))
          as [[bt1 ub1 vb1] [Hbod1 [Hbt [Hub Hvb]]]];
        cbn in Hrt, Hur, Hvr, Hbt, Hub, Hvb;
        eexists; split; [| split; [| split]];
        [ eapply CoreLet; [exact Ha1 | exact Hrhs1 | eapply cty_alpha_eq_trans; [exact Hrt | exact Hrt_eq] | exact Hbod1
                          | eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hub) | exact Hs]
                          | eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hvb) | exact Hr]
                          | rewrite (cty_uses_var_alpha_eq D 0 bt1 bod_ty Hbt); exact Hu_free]
        | cbn [cresult_type]; apply cty_alpha_eq_unshift; exact Hbt
        | cbn [ccomp_demand]; apply branch_rel_add; [apply branch_rel_tl; exact Hub | apply branch_rel_scale; exact Hur]
        | cbn [ctype_demand_row]; apply branch_rel_add; [apply branch_rel_tl; exact Hvb | apply branch_rel_scale; unfold app_type_arg_demand; destruct ann, rhs; try exact Hur; exact Hvr] ]
    end.
  - (* CorePair *)
    lazymatch goal with
    | Ha : CTypeDemand env fst_ty a,
      Hb : CTypeDemand _ snd_ty b,
      Hnb : allows (nth_grade b 0) r,
      Hfa_eq : cty_alpha_eq fst_act fst_ty,
      Hexp : app_result_ty fst_ty snd_ty fst_val = Some exp_snd,
      Hsa_eq : cty_alpha_eq snd_act exp_snd |- _ =>
        assert (Ha1 : CTypeDemand env1 fst_ty a) by (eapply CTypeDemand_alpha_env; [apply cenv_alpha_eq_sym; exact Halpha | exact Ha]);
        assert (Hb1 : CTypeDemand ({| cbinder := x; cannotation := fst_ty; ctype_uses := a |} :: env1) snd_ty b) by
          (eapply CTypeDemand_alpha_env; [constructor; [apply cty_alpha_eq_refl | apply cenv_alpha_eq_sym; exact Halpha] | exact Hb]);
        destruct (IHCoreDerives1 _ Hrel) as [[fa1 ul1 vl1] [Hfst1 [Hfa [Hul Hvl]]]];
        destruct (IHCoreDerives2 _ Hrel) as [[sa1 ur1 vr1] [Hsnd1 [Hsa [Hur Hvr]]]];
        cbn in Hfa, Hul, Hvl, Hsa, Hur, Hvr;
        eexists; split; [| split; [| split]];
        [ eapply CorePair; [exact Ha1 | exact Hb1 | exact Hnb | exact Hfst1 | eapply cty_alpha_eq_trans; [exact Hfa | exact Hfa_eq]
                           | exact Hsnd1 | exact Hexp | eapply cty_alpha_eq_trans; [exact Hsa | exact Hsa_eq]]
        | cbn [cresult_type]; apply cty_alpha_eq_refl
        | cbn [ccomp_demand]; apply branch_rel_add; [exact Hul | exact Hur]
        | cbn [ctype_demand_row]; apply branch_rel_refl ]
    end.
  - (* CoreLetPair *)
    lazymatch goal with
    | Ha : CTypeDemand env A a,
      Hb : CTypeDemand _ B b,
      Hmot : CTypeDemand _ mot v_mot,
      Hkap : allows (nth_grade v_mot 0) kappa,
      Hexp : exp_mot = spec_pair_body_cty 0 mot,
      Hact_eq : cty_alpha_eq act_mot exp_mot,
      Hx_s : allows (nth_grade u_b 1) s,
      Hy_s : allows (nth_grade u_b 0) s,
      Hcond : match pr with | CPair _ _ _ _ fv sv => _ | CVar _ => True | _ => _ end,
      Hres : res_ty = spec_pair_subj_cty pr mot |- _ =>
        destruct (IHCoreDerives1 _ Hrel) as [[tp1 w1 vp1] [Hpr1 [Htp [Hw Hvp]]]];
        cbn in Htp, Hw, Hvp;
        destruct tp1 as [| | | | | | | | z1 r1 A1 B1 | | | |]; unfold cty_alpha_eq in Htp; cbn in Htp; try discriminate;
        inversion Htp as [[Hr_eq HA_eq HB_eq]]; subst r1;
        assert (HA_a : cty_alpha_eq A1 A) by exact HA_eq;
        assert (HB_a : cty_alpha_eq B1 B) by exact HB_eq;
        assert (Ha1 : CTypeDemand env1 A1 a) by (eapply CTypeDemand_alpha; [apply cty_alpha_eq_sym; exact HA_a | apply cenv_alpha_eq_sym; exact Halpha | exact Ha]);
        assert (Hb1 : CTypeDemand ({| cbinder := x; cannotation := A1; ctype_uses := a |} :: env1) B1 b) by
          (eapply CTypeDemand_alpha; [apply cty_alpha_eq_sym; exact HB_a | | exact Hb]; constructor; [cbn; apply cty_alpha_eq_sym; exact HA_a | apply cenv_alpha_eq_sym; exact Halpha]);
        assert (Hmot1 : CTypeDemand ({| cbinder := 0; cannotation := CSigma z1 r A1 B1; ctype_uses := vec_add a (tl b) |} :: env1) mot v_mot) by
          (eapply CTypeDemand_alpha; [apply cty_alpha_eq_refl | | exact Hmot]; constructor; [cbn; unfold cty_alpha_eq; cbn; rewrite HA_eq, HB_eq; reflexivity | apply cenv_alpha_eq_sym; exact Halpha]);
        assert (Hrel_x : cenv_demand_rel ({| cbinder := x; cannotation := A1; ctype_uses := a |} :: env1)
                                         ({| cbinder := x; cannotation := A; ctype_uses := a |} :: env)) by
          (apply cenv_demand_rel_cons_same; [exact Hrel | exact HA_a | exact Ha1]);
        assert (Hrel_xy : cenv_demand_rel ({| cbinder := y; cannotation := B1; ctype_uses := b |} :: {| cbinder := x; cannotation := A1; ctype_uses := a |} :: env1)
                                          ({| cbinder := y; cannotation := B; ctype_uses := b |} :: {| cbinder := x; cannotation := A; ctype_uses := a |} :: env)) by
          (apply cenv_demand_rel_cons_same; [exact Hrel_x | exact HB_a | exact Hb1]);
        destruct (IHCoreDerives2 _ Hrel_xy) as [[am1 ub1 vb1] [Hbod1 [Ham [Hub Hvb]]]];
        cbn in Ham, Hub, Hvb;
        eexists; split; [| split; [| split]];
        [ eapply CoreLetPair; [exact Hpr1 | exact Ha1 | exact Hb1 | exact Hmot1 | exact Hkap | exact Hbod1 | exact Hexp
                              | eapply cty_alpha_eq_trans; [exact Ham | exact Hact_eq]
                              | eapply allows_trans; [exact (branch_rel_nth D _ _ 1 Hub) | exact Hx_s]
                              | eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hub) | exact Hy_s]
                              | ltac:(destruct pr; cbn in Hcond |- *; try exact Hcond;
                                      destruct (term_as_cidx pr1), (term_as_cidx pr2); try exact Hcond;
                                      rewrite (cty_non_univ_alpha _ _ _ HA_a), (cty_non_univ_alpha _ _ _ HB_a);
                                      exact Hcond)
                              | exact Hres]
        | cbn [cresult_type]; apply cty_alpha_eq_refl
        | cbn [ccomp_demand]; apply branch_rel_add; [apply branch_rel_tl, branch_rel_tl; exact Hub | apply branch_rel_scale; exact Hw]
        | cbn [ctype_demand_row]; apply branch_rel_add; [apply branch_rel_refl | apply branch_rel_scale; exact Hw] ]
    end.
  - (* CorePromote *)
    destruct (IHCoreDerives _ Hrel) as [[A1 u1 v1] [Hval1 [HA [Hu Hv]]]].
    cbn in HA, Hu, Hv.
    eexists; split; [| split; [| split]];
    [ apply CorePromote; exact Hval1
    | cbn [cresult_type]; unfold cty_alpha_eq in *; cbn; congruence
    | cbn [ccomp_demand]; apply branch_rel_scale; exact Hu
    | cbn [ctype_demand_row]; exact Hv ].
  - (* CoreLetBox *)
    lazymatch goal with
    | Ha : CTypeDemand env A a,
      Hmot : CTypeDemand _ mot v_mot,
      Hkap : allows (nth_grade v_mot 0) kappa,
      Hexp : exp_mot = spec_box_body_cty q 0 mot,
      Hact_eq : cty_alpha_eq act_mot exp_mot,
      Hq_w : allows (nth_grade w 0) q,
      Hqk : allows (nth_grade bw 0) (mul q kappa),
      Hres : res_ty = spec_box_subj_cty box_term mot,
      Hz_eq : z_ty = _ |- _ =>
        destruct (IHCoreDerives1 _ Hrel) as [[tb1 zb1 vz1] [Hbt1 [Htb [Hzb Hvz]]]];
        cbn in Htb, Hzb, Hvz;
        destruct tb1 as [| | | | | | | | | q1 A1 | | |]; unfold cty_alpha_eq in Htb; cbn in Htb; try discriminate;
        inversion Htb as [[Hq_eq HA_eq]]; subst q1;
        assert (HA_a : cty_alpha_eq A1 A) by exact HA_eq;
        assert (Ha1 : CTypeDemand env1 A1 a) by (eapply CTypeDemand_alpha; [apply cty_alpha_eq_sym; exact HA_a | apply cenv_alpha_eq_sym; exact Halpha | exact Ha]);
        assert (Hmot1 : CTypeDemand ({| cbinder := 0; cannotation := CBox q A1; ctype_uses := a |} :: env1) mot v_mot) by
          (eapply CTypeDemand_alpha; [apply cty_alpha_eq_refl | | exact Hmot]; constructor; [cbn; unfold cty_alpha_eq; cbn; rewrite HA_eq; reflexivity | apply cenv_alpha_eq_sym; exact Halpha]);
        destruct (IHCoreDerives2 _ (cenv_demand_rel_cons_same D env1 env x A1 A a Hrel HA_a Ha1))
          as [[am1 w1 bw1] [Hbod1 [Ham [Hw Hbw]]]];
        cbn in Ham, Hw, Hbw;
        eexists; split; [| split; [| split]];
        [ eapply CoreLetBox; [exact Hbt1 | exact Ha1 | exact Hmot1 | exact Hkap | exact Hbod1 | exact Hexp
                             | eapply cty_alpha_eq_trans; [exact Ham | exact Hact_eq]
                             | eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hw) | exact Hq_w]
                             | eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hbw) | exact Hqk]
                             | assumption | exact Hres | reflexivity]
        | cbn [cresult_type]; apply cty_alpha_eq_refl
        | cbn [ccomp_demand]; apply branch_rel_add; [apply branch_rel_tl; exact Hw | exact Hzb]
        | cbn [ctype_demand_row]; apply branch_rel_add; [apply branch_rel_refl | apply branch_rel_scale; rewrite Hz_eq; destruct box_term; try exact Hzb; match goal with | |- branch_rel (match ?t0 with _ => _ end) _ => destruct t0; try exact Hzb; apply branch_rel_scale; exact Hvz end] ]
    end.
  - (* CoreInl *)
    lazymatch goal with
    | Hb : CTypeDemand env rhs_ty b |- _ =>
        destruct (IHCoreDerives _ Hrel) as [[A1 u1 a1] [Hv1 [HA [Hu Ha]]]];
        assert (Hb1 : CTypeDemand env1 rhs_ty b) by (eapply CTypeDemand_alpha_env; [apply cenv_alpha_eq_sym; exact Halpha | exact Hb]);
        cbn in HA, Hu, Ha;
        eexists; split; [| split; [| split]];
        [ eapply CoreInl; [exact Hv1 | exact Hb1]
        | cbn [cresult_type]; unfold cty_alpha_eq in *; cbn; congruence
        | cbn [ccomp_demand]; exact Hu
        | cbn [ctype_demand_row]; apply branch_rel_add; [exact Ha | apply branch_rel_refl] ]
    end.
  - (* CoreInr *)
    lazymatch goal with
    | Ha : CTypeDemand env lhs_ty a |- _ =>
        assert (Ha1 : CTypeDemand env1 lhs_ty a) by (eapply CTypeDemand_alpha_env; [apply cenv_alpha_eq_sym; exact Halpha | exact Ha]);
        destruct (IHCoreDerives _ Hrel) as [[B1 u1 b1] [Hv1 [HB [Hu Hb]]]];
        cbn in HB, Hu, Hb;
        eexists; split; [| split; [| split]];
        [ eapply CoreInr; [exact Ha1 | exact Hv1]
        | cbn [cresult_type]; unfold cty_alpha_eq in *; cbn; congruence
        | cbn [ccomp_demand]; exact Hu
        | cbn [ctype_demand_row]; apply branch_rel_add; [apply branch_rel_refl | exact Hb] ]
    end.
  - (* CoreMatchSum *)
    lazymatch goal with
    | Hsne : s <> zero,
      Ha : CTypeDemand env A a,
      Hb : CTypeDemand env B b,
      Hmot : CTypeDemand _ mot v_mot,
      Hkap : allows (nth_grade v_mot 0) kappa,
      Ht1_eq : cty_alpha_eq t1 (spec_sum_branch_cty true 0 mot),
      Ht2_eq : cty_alpha_eq t2 (spec_sum_branch_cty false 0 mot),
      Hs1 : allows (nth_grade u1 0) s,
      Hs2 : allows (nth_grade u2 0) s,
      Hbr : BranchVec (tl u1) (tl u2) u_br,
      Hres : res_ty = spec_sum_subj_cty scrut mot |- _ =>
        destruct (IHCoreDerives1 _ Hrel) as [[ts1 w1 vs1] [Hscr1 [Hts [Hw Hvs]]]];
        cbn in Hts, Hw, Hvs;
        destruct ts1 as [| | | | | | | | | | A1 B1 | |]; unfold cty_alpha_eq in Hts; cbn in Hts; try discriminate;
        inversion Hts as [[HA_eq HB_eq]];
        assert (HA_a : cty_alpha_eq A1 A) by exact HA_eq;
        assert (HB_a : cty_alpha_eq B1 B) by exact HB_eq;
        assert (Ha1 : CTypeDemand env1 A1 a) by (eapply CTypeDemand_alpha; [apply cty_alpha_eq_sym; exact HA_a | apply cenv_alpha_eq_sym; exact Halpha | exact Ha]);
        assert (Hb1 : CTypeDemand env1 B1 b) by (eapply CTypeDemand_alpha; [apply cty_alpha_eq_sym; exact HB_a | apply cenv_alpha_eq_sym; exact Halpha | exact Hb]);
        assert (Hmot1 : CTypeDemand ({| cbinder := 0; cannotation := CSum A1 B1; ctype_uses := vec_add a b |} :: env1) mot v_mot) by
          (eapply CTypeDemand_alpha; [apply cty_alpha_eq_refl | | exact Hmot]; constructor; [cbn; unfold cty_alpha_eq; cbn; rewrite HA_eq, HB_eq; reflexivity | apply cenv_alpha_eq_sym; exact Halpha]);
        destruct (IHCoreDerives2 _ (cenv_demand_rel_cons_same D env1 env x A1 A a Hrel HA_a Ha1)) as [[tl1 u1' b1'] [Hlb1 [Htl [Hu1 Hb1']]]];
        destruct (IHCoreDerives3 _ (cenv_demand_rel_cons_same D env1 env y B1 B b Hrel HB_a Hb1)) as [[tr1 u2' b2'] [Hrb1 [Htr [Hu2 Hb2']]]];
        cbn in Htl, Hu1, Hb1', Htr, Hu2, Hb2';
        destruct (branch_vec_mono D (tl u1) (tl u2) u_br (tl u1') (tl u2') Hbr (branch_rel_tl D _ _ Hu1) (branch_rel_tl D _ _ Hu2)) as [ubr1 [Hubr1 Hbru]];
        assert (Hcond1 : match scrut with
                         | CInl _ v => match term_as_cidx v, A1 with Some _, CNat => True | _, _ => cty_uses_var 0 mot = false end
                         | CInr _ v => match term_as_cidx v, B1 with Some _, CNat => True | _, _ => cty_uses_var 0 mot = false end
                         | CVar _ => True
                         | _ => cty_uses_var 0 mot = false
                         end) by
          (destruct scrut; try assumption;
           [ match goal with | |- context [term_as_cidx ?v0] => destruct (term_as_cidx v0) end; try assumption;
             assert (Ha' : erase_hints A1 = erase_hints A) by exact HA_a;
             destruct A1, A; cbn in Ha'; try discriminate; assumption
           | match goal with | |- context [term_as_cidx ?v0] => destruct (term_as_cidx v0) end; try assumption;
             assert (Hb' : erase_hints B1 = erase_hints B) by exact HB_a;
             destruct B1, B; cbn in Hb'; try discriminate; assumption ]);
        eexists; split; [| split; [| split]];
        [ eapply CoreMatchSum; [exact Hsne | exact Hscr1 | exact Ha1 | exact Hb1 | exact Hmot1 | exact Hkap | exact Hlb1 | exact Hrb1
                               | eapply cty_alpha_eq_trans; [exact Htl | exact Ht1_eq]
                               | eapply cty_alpha_eq_trans; [exact Htr | exact Ht2_eq]
                               | eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hu1) | exact Hs1]
                               | eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hu2) | exact Hs2]
                               | exact Hubr1 | exact Hcond1 | exact Hres]
        | cbn [cresult_type]; apply cty_alpha_eq_refl
        | cbn [ccomp_demand]; apply branch_rel_add; [apply branch_rel_scale; exact Hw | exact Hbru]
        | cbn [ctype_demand_row]; apply branch_rel_add; [apply branch_rel_refl | apply branch_rel_scale; exact Hw] ]
    end.
  - (* CoreIf *)
    lazymatch goal with
    | Heq : cty_alpha_eq t1 t2, Hbru_bv : BranchVec u1 u2 u_br, Hbrv_bv : BranchVec v1 v2 v_br |- _ =>
        destruct (IHCoreDerives1 _ Hrel) as [[tc1 uc1 vc1] [Hc1 [Htc [Huc Hvc]]]];
        destruct (IHCoreDerives2 _ Hrel) as [[t1' u1' v1'] [Hth1 [Ht1 [Hu1 Hv1]]]];
        destruct (IHCoreDerives3 _ Hrel) as [[t2' u2' v2'] [Hel1 [Ht2 [Hu2 Hv2]]]];
        cbn in Htc, Huc, Hvc, Ht1, Hu1, Hv1, Ht2, Hu2, Hv2;
        destruct tc1; unfold cty_alpha_eq in Htc; cbn in Htc; try discriminate;
        destruct (branch_vec_mono D u1 u2 u_br u1' u2' Hbru_bv Hu1 Hu2) as [ubr1 [Hubr1 Hbru]];
        destruct (branch_vec_mono D v1 v2 v_br v1' v2' Hbrv_bv Hv1 Hv2) as [vbr1 [Hvbr1 Hbrv]];
        eexists; split; [| split; [| split]];
        [ eapply CoreIf; [exact Hc1 | exact Hth1 | exact Hel1
                         | eapply cty_alpha_eq_trans; [exact Ht1 | eapply cty_alpha_eq_trans; [exact Heq | apply cty_alpha_eq_sym; exact Ht2]]
                         | exact Hubr1 | exact Hvbr1]
        | cbn [cresult_type]; exact Ht1
        | cbn [ccomp_demand]; apply branch_rel_add; [exact Huc | exact Hbru]
        | cbn [ctype_demand_row]; exact Hbrv ]
    end.
  - (* CoreRecordMk *)
    destruct (IHCoreDerives _ Hrel) as [u1 [v1 [Helems [Hu Hv]]]].
    eexists; split; [| split; [| split]];
    [ apply CoreRecordMk; exact Helems
    | apply cty_alpha_eq_refl
    | cbn [ccomp_demand]; exact Hu
    | cbn [ctype_demand_row]; exact Hv ].
  - (* CoreMatchRecord *)
    lazymatch goal with
    | Hsne : s <> zero,
      Hmot : CTypeDemand env mot v_mot,
      Hlen_fs_eq : length bs = length fields,
      Hext : CRecordExtendEnv env bs fields body_env,
      Htb_eq : cty_alpha_eq t_b (lift_cty 0 (length fields) mot),
      Hfa_rec : CRecordFieldAllows s (rev fields) (firstn (length fields) u_b) |- _ =>
        destruct (IHCoreDerives1 _ Hrel) as [[tr1 w1 vs1] [Hscr1 [Htr [Hw Hvs]]]];
        cbn in Htr, Hw, Hvs;
        destruct tr1 as [| | | | | | | | | | | id1 fields1 |]; unfold cty_alpha_eq in Htr; cbn in Htr; try discriminate;
        inversion Htr as [[Hid Hfs]]; subst id1;
        assert (Hfs_a : Forall2 (fun '(n1, g1, t1) '(n2, g2, t2) => n1 = n2 /\ g1 = g2 /\ cty_alpha_eq t1 t2) fields1 fields) by
          (clear - Hfs; revert fields Hfs; induction fields1 as [| [[n1 g1] t1] r1 IH]; intros [| [[n2 g2] t2] r2] Hfs; cbn in *; try discriminate;
           [apply Forall2_nil | inversion Hfs; apply Forall2_cons; [repeat split; unfold cty_alpha_eq; congruence | apply IH; congruence]]);
        assert (Hlen_fs : length bs = length fields1) by (rewrite Hlen_fs_eq; symmetry; apply Forall2_length in Hfs_a; exact Hfs_a);
        assert (Hmot1 : CTypeDemand env1 mot v_mot) by (eapply CTypeDemand_alpha_env; [apply cenv_alpha_eq_sym; exact Halpha | exact Hmot]);
        destruct (record_extend_demand_rel D env bs fields body_env env1 fields1 Hext Hrel Hfs_a) as [body_env1 [Hext1 Hrel_ext]];
        destruct (IHCoreDerives2 _ Hrel_ext) as [[tb1 ub1 vb1] [Hbod1 [Htb [Hub Hvb]]]];
        cbn in Htb, Hub, Hvb;
        assert (Hallows1 : CRecordFieldAllows s (rev fields1) (firstn (length fields1) ub1)) by
          (assert (Hfa : Forall2 (@allows D) (firstn (length fields) ub1) (firstn (length fields) u_b)) by
             (apply branch_rel_allows in Hub; clear - Hub; revert ub1 u_b Hub;
              induction (length fields) as [| n IH]; intros [| a u1] [| b u2] H; cbn;
              try apply Forall2_nil; inversion H; subst; apply Forall2_cons; [assumption | apply IH; assumption]);
           rewrite (Forall2_length Hfs_a);
           eapply record_allows_mono; [exact Hfa_rec | exact Hfa | apply Forall2_rev_preserves; exact Hfs_a]);
        eexists; split; [| split; [| split]];
        [ eapply CoreMatchRecord; [exact Hsne | exact Hscr1 | exact Hmot1 | exact Hlen_fs | exact Hext1 | exact Hbod1
                                  | eapply cty_alpha_eq_trans; [exact Htb | rewrite (Forall2_length Hfs_a); exact Htb_eq]
                                  | exact Hallows1]
        | apply cty_alpha_eq_refl
        | cbn [ccomp_demand]; apply branch_rel_add; [apply branch_rel_scale; exact Hw |];
          rewrite (Forall2_length Hfs_a); unfold branch_rel in *;
          destruct (grade_join D); [| rewrite Hub; reflexivity];
          (clear - Hub; revert ub1 u_b Hub; induction (length fields) as [| n IH]; intros [| a u1] [| b u2] H; cbn;
           try exact H; try apply Forall2_nil; inversion H; subst; apply IH; assumption)
        | cbn [ctype_demand_row]; apply branch_rel_refl ]
    end.
  - (* CoreSubgrade *)
    lazymatch goal with
    | Hsub : Subty env actual target, Hvt : CTypeDemand env target vt |- _ =>
        destruct (IHCoreDerives _ Hrel) as [[act1 u1 v1] [Hbod1 [Hact [Hu Hv]]]];
        cbn in Hact, Hu, Hv;
        assert (Hvt1 : CTypeDemand env1 target vt) by (eapply CTypeDemand_alpha_env; [apply cenv_alpha_eq_sym; exact Halpha | exact Hvt]);
        assert (Hsub1 : Subty env1 act1 target) by
          (eapply Subty_alpha; [exact Hsub | apply cenv_alpha_eq_sym; exact Halpha | apply cty_alpha_eq_sym; exact Hact | apply cty_alpha_eq_refl]);
        eexists; split; [| split; [| split]];
        [ eapply CoreSubgrade; [exact Hbod1 | exact Hsub1 | exact Hvt1]
        | apply cty_alpha_eq_refl
        | cbn [ccomp_demand]; exact Hu
        | cbn [ctype_demand_row]; apply branch_rel_refl ]
    end.
  - (* CoreFix *)
    lazymatch goal with
    | Hvmot : CTypeDemand _ mot v_mot,
      Htb_eq : cty_alpha_eq t_b (subst_cidx_in_cty 0 (CIdxLit 0) mot),
      Htst_eq : cty_alpha_eq t_st (spec_fix_step_cty mot),
      Hs0 : allows (nth_grade u_st 0) s_rec,
      Hs1 : allows (nth_grade u_st 1) s_rec,
      Hfix : fix_recurrence_ok s_rec (tl (tl u_st)),
      Hres : res_ty = spec_fix_subj_cty scrut mot |- _ =>
        destruct (IHCoreDerives1 _ Hrel) as [[ts1 us1 vs1] [Hscr1 [Hts [Hus Hvs]]]];
        cbn in Hts, Hus, Hvs; destruct ts1; unfold cty_alpha_eq in Hts; cbn in Hts; try discriminate;
        assert (Hvmot1 : CTypeDemand ({| cbinder := xn; cannotation := CNat; ctype_uses := vec_zero (length env1) |} :: env1) mot v_mot) by
          (eapply CTypeDemand_alpha; [apply cty_alpha_eq_refl | | exact Hvmot]; constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_sym; exact Halpha]);
        destruct (IHCoreDerives2 _ Hrel) as [[tb1 ub1 vb1] [Hbas1 [Htb [Hub Hvb]]]];
        cbn in Htb, Hub, Hvb;
        assert (Hrel_n : cenv_demand_rel
                           ({| cbinder := xn; cannotation := CNat; ctype_uses := vec_zero (length env1) |} :: env1)
                           ({| cbinder := xn; cannotation := CNat; ctype_uses := vec_zero (length env) |} :: env)) by
          (rewrite Hlen; apply cenv_demand_rel_cons_same; [exact Hrel | apply cty_alpha_eq_refl | rewrite <- Hlen; apply CTypeNat]);
        assert (Hrel_nr : cenv_demand_rel
                            ({| cbinder := xr; cannotation := mot; ctype_uses := v_mot |} ::
                             {| cbinder := xn; cannotation := CNat; ctype_uses := vec_zero (length env1) |} :: env1)
                            ({| cbinder := xr; cannotation := mot; ctype_uses := v_mot |} ::
                             {| cbinder := xn; cannotation := CNat; ctype_uses := vec_zero (length env) |} :: env)) by
          (apply cenv_demand_rel_cons_same; [exact Hrel_n | apply cty_alpha_eq_refl | exact Hvmot1]);
        destruct (IHCoreDerives3 _ Hrel_nr) as [[tst1 ust1 vst1] [Hst1 [Htst [Hust Hvst]]]];
        cbn in Htst, Hust, Hvst;
        assert (Hfix1 : fix_recurrence_ok s_rec (tl (tl ust1))) by
          (unfold fix_recurrence_ok in *;
           destruct (vec_is_zero (tl (tl u_st))) eqn:Ez;
           [ rewrite (branch_rel_is_zero D (erasure_allows_zero_eq D ED) (tl (tl ust1)) (tl (tl u_st)) (branch_rel_tl D _ _ (branch_rel_tl D _ _ Hust)) Ez); exact I
           | destruct (vec_is_zero (tl (tl ust1))); [exact I | exact Hfix] ]);
        eexists; split; [| split; [| split]];
        [ eapply CoreFix; [exact Hscr1 | exact Hvmot1 | exact Hbas1 | eapply cty_alpha_eq_trans; [exact Htb | exact Htb_eq]
                          | exact Hst1 | eapply cty_alpha_eq_trans; [exact Htst | exact Htst_eq]
                          | eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hust) | exact Hs0]
                          | eapply allows_trans; [exact (branch_rel_nth D _ _ 1 Hust) | exact Hs1]
                          | exact Hfix1 | assumption | exact Hres]
        | cbn [cresult_type]; apply cty_alpha_eq_refl
        | cbn [ccomp_demand]; apply branch_rel_add; [exact Hus | apply branch_rel_add; [exact Hub | apply branch_rel_scale; apply branch_rel_tl, branch_rel_tl; exact Hust]]
        | cbn [ctype_demand_row]; apply branch_rel_add; [apply branch_rel_refl | apply branch_rel_scale; exact Hus] ]
    end.
  - (* CRecordElemNil *)
    exists (vec_zero (length env1)), (vec_zero (length env1)); split; [| split];
    [ apply CRecordElemNil | rewrite Hlen; apply branch_rel_refl | rewrite Hlen; apply branch_rel_refl ].
  - (* CRecordElemCons *)
    lazymatch goal with
    | Htv_eq : cty_alpha_eq t_v ft, Hdt : CTypeDemand env ft dt |- _ =>
        destruct (IHCoreDerives _ Hrel) as [[tv1 uv1 vv1] [Hv1 [Htv [Huv Hvv]]]];
        assert (Hdt1 : CTypeDemand env1 ft dt) by (eapply CTypeDemand_alpha_env; [apply cenv_alpha_eq_sym; exact Halpha | exact Hdt]);
        destruct (IHCoreDerives0 _ Hrel) as [ur1 [vr1 [Hrest [Hur Hvr]]]];
        cbn in Htv, Huv, Hvv;
        eexists (vec_add (vec_scale fg uv1) ur1), (vec_add dt vr1); split; [| split];
        [ eapply CRecordElemCons; [exact Hv1 | eapply cty_alpha_eq_trans; [exact Htv | exact Htv_eq] | exact Hdt1 | exact Hrest]
        | apply branch_rel_add; [apply branch_rel_scale; exact Huv | exact Hur]
        | apply branch_rel_add; [apply branch_rel_refl | exact Hvr] ]
    end.
Qed.

Local Arguments Nat.ltb !_ !_ : simpl nomatch.
Local Arguments Nat.eqb !_ !_ : simpl nomatch.

Lemma cenv_nat_safe_tl : forall (D : JoinDomain) e (env_a : cenv D),
  cenv_nat_safe (e :: env_a) (S (length env_a)) ->
  cenv_nat_safe env_a (length env_a).
Proof.
  intros D e env_a H x ex Hlt Hl.
  exact (H (S x) ex ltac:(cbn; lia) Hl).
Qed.

Lemma cenv_nat_safe_skipn : forall (D : JoinDomain) n (env_a : cenv D),
  cenv_nat_safe env_a (length env_a) ->
  cenv_nat_safe (skipn n env_a) (length (skipn n env_a)).
Proof.
  intros D n. induction n as [| n IH]; intros [| e rest] Hsafe; cbn; try exact Hsafe.
  apply IH. apply cenv_nat_safe_tl in Hsafe. exact Hsafe.
Qed.

Lemma cdemand_nat_safe_erase : forall (D : JoinDomain) (b : cbinding D) env_b,
  erase_hints (cannotation b) = CNat ->
  (forall env i d, CIdxDemand env i d ->
     forall env_a, env = env_a ++ b :: env_b ->
       cidx_uses_kinds true false false false false (length env_a) i = false) /\
  (forall env T d, CTypeDemand env T d ->
     forall env_a, env = env_a ++ b :: env_b ->
       cty_uses_kinds true false false false false false false (length env_a) T = false).
Proof.
  intros D b env_b Hb.
  assert (Hidx : forall env i d, CIdxDemand env i d ->
    forall env_a, env = env_a ++ b :: env_b ->
      cidx_uses_kinds true false false false false (length env_a) i = false).
  { intros env i d H. induction H; intros env_a Henv; subst env; cbn; try reflexivity;
      try (rewrite (IHCIdxDemand1 _ eq_refl), (IHCIdxDemand2 _ eq_refl); reflexivity);
      try (apply (IHCIdxDemand _ eq_refl)).
    - destruct (Nat.eq_dec b0 (length env_a)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
      inversion H; subst e. unfold cty_alpha_eq in H0; rewrite Hb in H0; cbn in H0; discriminate.
    - destruct (Nat.eq_dec p (length env_a)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
      inversion H; subst e. unfold cty_alpha_eq in H0; rewrite Hb in H0; cbn in H0; discriminate.
    - destruct (Nat.eq_dec p (length env_a)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
      inversion H; subst e. unfold cty_alpha_eq in H0; rewrite Hb in H0; cbn in H0; discriminate.
    - destruct (Nat.eq_dec s (length env_a)) as [-> | Hne].
      + unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
        inversion H; subst e. unfold cty_alpha_eq in H0; rewrite erase_hints_ren, Hb in H0; cbn in H0; discriminate.
      + apply Nat.eqb_neq in Hne. rewrite Hne.
        pose proof (IHCIdxDemand1 ({| cbinder := 0; cannotation := A; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) eq_refl) as Hl1.
        pose proof (IHCIdxDemand2 ({| cbinder := 0; cannotation := B; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) eq_refl) as Hr1.
        cbn [length] in Hl1, Hr1. rewrite Hl1, Hr1. reflexivity. }
  split; [exact Hidx |].
  intros env T d HT.
  induction HT using CTypeDemand_ind_mut with
    (P := fun env T d _ => forall env_a, env = env_a ++ b :: env_b ->
      cty_uses_kinds true false false false false false false (length env_a) T = false)
    (P0 := fun env fs df _ => forall env_a, env = env_a ++ b :: env_b ->
      Forall (fun '(_, _, ft) => cty_uses_kinds true false false false false false false (length env_a) ft = false) fs)
    (P1 := fun env ls dl _ => forall env_a, env = env_a ++ b :: env_b ->
      Forall (fun i => cidx_uses_kinds true false false false false (length env_a) i = false) ls);
    intros env_a Henv; subst env; cbn; try reflexivity;
    try (apply IHHT; reflexivity);
    try (rewrite (IHHT1 _ eq_refl), (IHHT2 _ eq_refl); reflexivity);
    try apply Forall_nil.
  - rewrite (IHHT _ eq_refl), (Hidx _ _ _ c _ eq_refl). reflexivity.
  - destruct (Nat.eq_dec x (length env_a)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
    lazymatch goal with
    | Hlk : clookup _ _ = Some _, Ha : cty_alpha_eq _ _ |- _ =>
        unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia;
        inversion Hlk; subst; unfold cty_alpha_eq in Ha; try rewrite erase_hints_ren in Ha; rewrite Hb in Ha; cbn in Ha; discriminate
    end.
  - destruct (Nat.eq_dec b0 (length env_a)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
    lazymatch goal with
    | Hlk : clookup _ _ = Some _, Ha : cty_alpha_eq _ _ |- _ =>
        unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia;
        inversion Hlk; subst; unfold cty_alpha_eq in Ha; try rewrite erase_hints_ren in Ha; rewrite Hb in Ha; cbn in Ha; discriminate
    end.
  - rewrite (IHHT1 _ eq_refl).
    exact (IHHT2 (_ :: env_a) eq_refl).
  - rewrite (IHHT1 _ eq_refl).
    exact (IHHT2 (_ :: env_a) eq_refl).
  - pose proof (IHHT _ eq_refl) as Hf. clear - Hf. induction fields as [| [[? ?] ?] ? IH]; cbn; inversion Hf; subst; [reflexivity | rewrite H1, (IH H2); reflexivity].
  - pose proof (IHHT _ eq_refl) as Hl. clear - Hl. induction indices as [| ? ? IH]; cbn; inversion Hl; subst; [reflexivity | rewrite H1, (IH H2); reflexivity].
  - apply Forall_cons; [exact (IHHT _ eq_refl) | exact (IHHT0 _ eq_refl)].
  - apply Forall_cons; [exact (Hidx _ _ _ c _ eq_refl) | exact (IHHT _ eq_refl)].
Qed.

Lemma cdemand_nat_safe : forall (D : JoinDomain) (b : cbinding D) env_b,
  cannotation b = CNat ->
  (forall env i d, CIdxDemand env i d ->
     forall env_a, env = env_a ++ b :: env_b ->
       cidx_uses_kinds true false false false false (length env_a) i = false) /\
  (forall env T d, CTypeDemand env T d ->
     forall env_a, env = env_a ++ b :: env_b ->
       cty_uses_kinds true false false false false false false (length env_a) T = false).
Proof.
  intros D b env_b Hb. apply cdemand_nat_safe_erase. rewrite Hb. reflexivity.
Qed.

Lemma ren_cty_r_var_no_use : forall (D : JoinDomain) (T : cty D) c y1 y2,
  cty_uses_var c T = false ->
  ren_cty (r_var c y1) T = ren_cty (r_var c y2) T.
Proof.
  intros D T.
  Ltac solve_r_var_ne c :=
    nat_bool_hyps;
    lazymatch goal with
    | H : (?v =? c) = false |- _ =>
        apply Nat.eqb_neq in H; destruct (lt_eq_lt_dec v c) as [[Hlt | ->] | Hgt];
        [rewrite !r_var_lt by exact Hlt | contradiction | rewrite !r_var_gt by exact Hgt]; reflexivity
    | H : ?v <> c |- _ =>
        destruct (lt_eq_lt_dec v c) as [[Hlt | ->] | Hgt];
        [rewrite !r_var_lt by exact Hlt | contradiction | rewrite !r_var_gt by exact Hgt]; reflexivity
    end.
  assert (Hci : forall (i : cidx D) c y1 y2, cidx_uses_var c i = false -> ren_cidx (r_var c y1) i = ren_cidx (r_var c y2) i).
  { induction i; intros c y1 y2 Hi; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hi as [H1 H2]; rewrite (IHi1 c y1 y2 H1), (IHi2 c y1 y2 H2); reflexivity);
      try (f_equal; apply (IHi c y1 y2 Hi));
      try solve_r_var_ne c.
    - apply orb_false_iff in Hi as [H12 H3]; apply orb_false_iff in H12 as [H1 H2]; nat_bool_hyps.
      change (ren_shift (r_var c y1)) with (r_var (S c) y1).
      change (ren_shift (r_var c y2)) with (r_var (S c) y2).
      rewrite (IHi1 (S c) y1 y2 H2), (IHi2 (S c) y1 y2 H3).
      f_equal; solve_r_var_ne c. }
  induction T using cty_ind_nested; intros c y1 y2 HT; cbn in *; try reflexivity;
    try (f_equal; apply (IHT c y1 y2 HT));
    try (apply orb_false_iff in HT as [H1 H2]; rewrite (IHT1 c y1 y2 H1), (IHT2 c y1 y2 H2); reflexivity);
    try (f_equal; solve_r_var_ne c).
  - apply orb_false_iff in HT as [H1 H2]. rewrite (IHT c y1 y2 H1), (Hci len c y1 y2 H2). reflexivity.
  - apply orb_false_iff in HT as [H1 H2]. rewrite (IHT1 c y1 y2 H1).
    change (ren_shift (r_var c y1)) with (r_var (S c) y1).
    change (ren_shift (r_var c y2)) with (r_var (S c) y2).
    rewrite (IHT2 (S c) y1 y2 H2). reflexivity.
  - apply orb_false_iff in HT as [H1 H2]. rewrite (IHT1 c y1 y2 H1).
    change (ren_shift (r_var c y1)) with (r_var (S c) y1).
    change (ren_shift (r_var c y2)) with (r_var (S c) y2).
    rewrite (IHT2 (S c) y1 y2 H2). reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in HT as [H1 Hr]. rewrite (H2 c y1 y2 H1), (IHf H3 Hr). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in HT as [H1 Hr]. rewrite (Hci idx c y1 y2 H1), (IH Hr). reflexivity.
Qed.

Lemma cty_uses_kinds_subst_var_0 : forall (D : JoinDomain) (T : cty D) y k,
  y <> k ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_kinds true false false false false false false k (subst_var_in_cty 0 y T) = false.
Proof.
  intros D T y k Hne H. unfold subst_var_in_cty. eapply cty_uses_kinds_ren_gen; [| exact H].
  intros [| z] Hz; cbn; lia.
Qed.

Lemma cty_uses_kinds_unshift_0 : forall (D : JoinDomain) (T : cty D) k,
  cty_uses_var 0 T = false ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_kinds true false false false false false false k (unshift_cty 0 T) = false.
Proof.
  intros D T k H0 H. unfold unshift_cty.
  change (ren_cty (Nat.iter 0 ren_shift (fun i => match i with 0 => 0 | S i' => i' end)) T) with (ren_cty (r_var 0 0) T).
  rewrite (ren_cty_r_var_no_use D T 0 0 (S k) H0).
  exact (cty_uses_kinds_subst_var_0 D T (S k) k ltac:(lia) H).
Qed.

Ltac solve_elim_var v c k Hceq Hsk :=
  destruct (v <? c) eqn:Elt; [apply Nat.ltb_lt in Elt; apply Nat.eqb_neq; lia |];
  destruct (Nat.eq_dec v c) as [Heq_vc | Hne];
  [ rewrite Heq_vc, Nat.eqb_refl; cbn;
    destruct (Nat.eq_dec k 0) as [Hk0 | Hknz];
    [ assert (Hceq' : c = k) by lia;
      exfalso; pose proof (Hceq Hceq') as Hbad; rewrite Heq_vc, Nat.eqb_refl in Hbad; discriminate
    | apply Nat.eqb_neq; lia ]
  | rewrite (proj2 (Nat.eqb_neq _ _) Hne); apply Nat.eqb_neq;
    apply Nat.eqb_neq in Hsk; apply Nat.ltb_ge in Elt; lia ].

Lemma cty_uses_kinds_subst_cidx_0 : forall (D : JoinDomain) (T : cty D) (val : cidx D) k,
  cidx_uses_kinds true false false false false k val = false ->
  (k = 0 -> cty_uses_kinds true false false false false false false 0 T = false) ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_kinds true false false false false false false k (subst_cidx_in_cty 0 val T) = false.
Proof.
  intros D T.
  assert (Hgen : forall (T0 : cty D) (val : cidx D) c k,
    c <= k ->
    (c = k -> cty_uses_kinds true false false false false false false c T0 = false) ->
    cty_uses_kinds true false false false false false false (S k) T0 = false ->
    cidx_uses_kinds true false false false false k val = false ->
    cty_uses_kinds true false false false false false false k (subst_cidx_in_cty c val T0) = false).
  { induction T0 using cty_ind_nested; intros val c k Hck Hceq Hsk Hval; cbn in *; try reflexivity;
      try (apply (IHT0 _ _ _ Hck Hceq Hsk Hval));
      try (apply orb_false_iff in Hsk as [Hsk1 Hsk2];
           rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) Hsk1 Hval),
                   (IHT0_2 _ _ _ Hck (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) Hsk2 Hval); reflexivity).
    - apply orb_false_iff in Hsk as [Hsk1 Hsk2].
      rewrite (IHT0 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) Hsk1 Hval).
      rewrite (cidx_uses_kinds_subst_cidx_ge D len val c k Hck (fun Heq => match Heq in (_ = k') return cidx_uses_kinds true false false false false k' len = false with eq_refl => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq)) end) Hsk2 Hval).
      reflexivity.
    - solve_elim_var x c k Hceq Hsk.
    - solve_elim_var b c k Hceq Hsk.
    - apply orb_false_iff in Hsk as [Hsk1 Hsk2].
      rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) Hsk1 Hval).
      rewrite (IHT0_2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))) Hsk2 (cidx_uses_kinds_lift_shift D val k Hval)).
      reflexivity.
    - apply orb_false_iff in Hsk as [Hsk1 Hsk2].
      rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) Hsk1 Hval).
      rewrite (IHT0_2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia) (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))) Hsk2 (cidx_uses_kinds_lift_shift D val k Hval)).
      reflexivity.
    - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
      inversion H; subst; cbn in H2. apply orb_false_iff in Hsk as [Hsk1 Hsk2].
      rewrite (H2 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) Hsk1 Hval),
              (IHf H3 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) Hsk2). reflexivity.
    - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
      apply orb_false_iff in Hsk as [Hsk1 Hsk2].
      rewrite (cidx_uses_kinds_subst_cidx_ge D idx val c k Hck (fun Heq => match Heq in (_ = k') return cidx_uses_kinds true false false false false k' idx = false with eq_refl => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq)) end) Hsk1 Hval),
              (IH (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) Hsk2). reflexivity. }
  intros val k Hval H0 Hsk. exact (Hgen T val 0 k ltac:(lia) (fun Heq => H0 (eq_sym Heq)) Hsk Hval).
Qed.

Lemma cidx_uses_kinds_idx_true : forall (D : JoinDomain) (i : cidx D) u f s sc k,
  cidx_uses_kinds false u f s sc k i = false ->
  cidx_uses_kinds true u f s sc k i = false.
Proof.
  intros D i u f s sc. induction i; intros k H; cbn in *; try reflexivity; try assumption;
    try (apply orb_false_iff in H as [H1 H2]; rewrite (IHi1 _ H1), (IHi2 _ H2); reflexivity);
    try (apply (IHi _ H)).
  apply orb_false_iff in H as [H12 H3]; apply orb_false_iff in H12 as [H1 H2].
  rewrite H1, (IHi1 _ H2), (IHi2 _ H3). reflexivity.
Qed.

Lemma cidx_uses_kinds_subst_tvar_ge : forall (D : JoinDomain) (i : cidx D) c k,
  c <= k ->
  (c = k -> cidx_uses_kinds true false false false false c i = false) ->
  cidx_uses_kinds true false false false false (S k) i = false ->
  cidx_uses_kinds true false false false false k (subst_tvar_in_cidx c i) = false.
Proof.
  intros D i. induction i; intros c k Hck Hceq Hsk; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hsk as [H1 H2];
         rewrite (IHi1 _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1),
                 (IHi2 _ _ Hck (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2); reflexivity);
    try (apply (IHi _ _ Hck Hceq Hsk));
    try solve_elim_var b c k Hceq Hsk;
    try solve_elim_var p c k Hceq Hsk.
  apply orb_false_iff in Hsk as [H12 H3]; apply orb_false_iff in H12 as [H1 H2].
  assert (Hs : ((if s <? c then s else if s =? c then 0 else s - 1) =? k) = false) by
    solve_elim_var s c k (fun Heq => proj1 (proj1 (orb_false_iff _ _) (proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))))) H1.
  rewrite Hs.
  rewrite (IHi1 (S c) (S k) ltac:(lia) (fun Heq => proj2 (proj1 (orb_false_iff _ _) (proj1 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))))) H2),
          (IHi2 (S c) (S k) ltac:(lia) (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))) H3).
  reflexivity.
Qed.

Lemma cty_uses_kinds_subst_tvar_0 : forall (D : JoinDomain) (T U : cty D) k,
  cty_uses_kinds true false false false false false false k U = false ->
  (k = 0 -> cty_uses_kinds false true false false false false false 0 T = false) ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_kinds true false false false false false false k (subst_tvar_in_cty 0 U T) = false.
Proof.
  intros D T.
  assert (Hgen : forall (T0 U : cty D) c k,
    c <= k ->
    (c = k -> cty_uses_kinds false true false false false false false c T0 = false) ->
    cty_uses_kinds true false false false false false false (S k) T0 = false ->
    cty_uses_kinds true false false false false false false k U = false ->
    cty_uses_kinds true false false false false false false k (subst_tvar_in_cty c U T0) = false).
  { induction T0 using cty_ind_nested; intros U c k Hck Hceq Hsk HU; cbn in *; try reflexivity;
      try (apply (IHT0 _ _ _ Hck Hceq Hsk HU));
      try (apply orb_false_iff in Hsk as [H1 H2];
           rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 HU),
                   (IHT0_2 _ _ _ Hck (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2 HU); reflexivity).
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 HU),
              (cidx_uses_kinds_subst_tvar_ge D len c k Hck (fun Heq => cidx_uses_kinds_idx_true _ _ _ _ _ _ _ (proj2 (proj1 (orb_false_iff _ _) (Hceq Heq)))) H2).
      reflexivity.
    - destruct (Nat.eq_dec x c) as [-> | Hne]; [rewrite Nat.eqb_refl; exact HU |].
      rewrite (proj2 (Nat.eqb_neq _ _) Hne).
      destruct (x <? c) eqn:Elt; [apply Nat.ltb_lt in Elt; apply Nat.eqb_neq; lia |].
      apply Nat.ltb_ge in Elt; apply Nat.eqb_neq; apply Nat.eqb_neq in Hsk; lia.
    - solve_elim_var b c k Hceq Hsk.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 HU).
      rewrite (IHT0_2 (lift_cty 0 1 U) (S c) (S k) ltac:(lia) (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))) H2 (cty_uses_kinds_lift_shift D U k HU)).
      reflexivity.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 HU).
      rewrite (IHT0_2 (lift_cty 0 1 U) (S c) (S k) ltac:(lia) (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))) H2 (cty_uses_kinds_lift_shift D U k HU)).
      reflexivity.
    - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
      inversion H; subst; cbn in H2. apply orb_false_iff in Hsk as [H1 H2'].
      rewrite (H2 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 HU),
              (IHf H3 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2'). reflexivity.
    - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
      apply orb_false_iff in Hsk as [H1 H2].
      rewrite (cidx_uses_kinds_subst_tvar_ge D idx c k Hck (fun Heq => cidx_uses_kinds_idx_true _ _ _ _ _ _ _ (proj1 (proj1 (orb_false_iff _ _) (Hceq Heq)))) H1),
              (IH (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2). reflexivity. }
  intros U k HU H0 Hsk. exact (Hgen T U 0 k ltac:(lia) (fun Heq => H0 (eq_sym Heq)) Hsk HU).
Qed.

Lemma cty_uses_kinds_subst_pair_0 : forall (D : JoinDomain) (T : cty D) (fi si : cidx D) k,
  cidx_uses_kinds true false false false false k fi = false ->
  cidx_uses_kinds true false false false false k si = false ->
  (k = 0 -> cty_uses_kinds true false false false true true false 0 T = false) ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_kinds true false false false false false false k (subst_pair_cty 0 fi si T) = false.
Proof.
  intros D T.
  assert (Hci : forall (i fi si : cidx D) c k,
    c <= k ->
    (c = k -> cidx_uses_kinds true false true true false c i = false) ->
    cidx_uses_kinds true false false false false (S k) i = false ->
    cidx_uses_kinds true false false false false k fi = false ->
    cidx_uses_kinds true false false false false k si = false ->
    cidx_uses_kinds true false false false false k (subst_pair_cidx c fi si i) = false).
  { induction i; intros fi si c k Hck Hceq Hsk Hfi Hsi; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hsk as [H1 H2];
           rewrite (IHi1 _ _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hfi Hsi),
                   (IHi2 _ _ _ _ Hck (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2 Hfi Hsi); reflexivity);
      try (apply (IHi _ _ _ _ Hck Hceq Hsk Hfi Hsi));
      try solve_elim_var b c k Hceq Hsk.
    - destruct (Nat.eq_dec p c) as [-> | Hne]; [rewrite Nat.eqb_refl; exact Hfi |].
      rewrite (proj2 (Nat.eqb_neq _ _) Hne). cbn.
      destruct (p <? c) eqn:Elt; [apply Nat.ltb_lt in Elt; apply Nat.eqb_neq; lia |].
      apply Nat.ltb_ge in Elt; apply Nat.eqb_neq; apply Nat.eqb_neq in Hsk; lia.
    - destruct (Nat.eq_dec p c) as [-> | Hne]; [rewrite Nat.eqb_refl; exact Hsi |].
      rewrite (proj2 (Nat.eqb_neq _ _) Hne). cbn.
      destruct (p <? c) eqn:Elt; [apply Nat.ltb_lt in Elt; apply Nat.eqb_neq; lia |].
      apply Nat.ltb_ge in Elt; apply Nat.eqb_neq; apply Nat.eqb_neq in Hsk; lia.
    - apply orb_false_iff in Hsk as [H12 H3]; apply orb_false_iff in H12 as [H1 H2].
      assert (Hs : ((if s <? c then s else if s =? c then 0 else s - 1) =? k) = false) by
        solve_elim_var s c k (fun Heq => proj1 (proj1 (orb_false_iff _ _) (proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))))) H1.
      rewrite Hs.
      rewrite (IHi1 (lift_cidx 0 1 fi) (lift_cidx 0 1 si) (S c) (S k) ltac:(lia)
                 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (proj1 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))))) H2
                 (cidx_uses_kinds_lift_shift D fi k Hfi) (cidx_uses_kinds_lift_shift D si k Hsi)),
              (IHi2 (lift_cidx 0 1 fi) (lift_cidx 0 1 si) (S c) (S k) ltac:(lia)
                 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))) H3
                 (cidx_uses_kinds_lift_shift D fi k Hfi) (cidx_uses_kinds_lift_shift D si k Hsi)).
      reflexivity. }
  assert (Hgen : forall (T0 : cty D) (fi si : cidx D) c k,
    c <= k ->
    (c = k -> cty_uses_kinds true false false false true true false c T0 = false) ->
    cty_uses_kinds true false false false false false false (S k) T0 = false ->
    cidx_uses_kinds true false false false false k fi = false ->
    cidx_uses_kinds true false false false false k si = false ->
    cty_uses_kinds true false false false false false false k (subst_pair_cty c fi si T0) = false).
  { induction T0 using cty_ind_nested; intros fi si c k Hck Hceq Hsk Hfi Hsi; cbn in *; try reflexivity;
      try (apply (IHT0 _ _ _ _ Hck Hceq Hsk Hfi Hsi));
      try (apply orb_false_iff in Hsk as [H1 H2];
           rewrite (IHT0_1 _ _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hfi Hsi),
                   (IHT0_2 _ _ _ _ Hck (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2 Hfi Hsi); reflexivity);
      try solve_elim_var x c k Hceq Hsk;
      try solve_elim_var b c k Hceq Hsk.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0 _ _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hfi Hsi),
              (Hci len fi si c k Hck (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2 Hfi Hsi).
      reflexivity.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0_1 _ _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hfi Hsi),
              (IHT0_2 (lift_cidx 0 1 fi) (lift_cidx 0 1 si) (S c) (S k) ltac:(lia)
                 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))) H2
                 (cidx_uses_kinds_lift_shift D fi k Hfi) (cidx_uses_kinds_lift_shift D si k Hsi)).
      reflexivity.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0_1 _ _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hfi Hsi),
              (IHT0_2 (lift_cidx 0 1 fi) (lift_cidx 0 1 si) (S c) (S k) ltac:(lia)
                 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))) H2
                 (cidx_uses_kinds_lift_shift D fi k Hfi) (cidx_uses_kinds_lift_shift D si k Hsi)).
      reflexivity.
    - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
      inversion H; subst; cbn in H2. apply orb_false_iff in Hsk as [H1 H2'].
      rewrite (H2 _ _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hfi Hsi),
              (IHf H3 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2'). reflexivity.
    - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
      apply orb_false_iff in Hsk as [H1 H2].
      rewrite (Hci idx fi si c k Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hfi Hsi),
              (IH (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2). reflexivity. }
  intros fi si k Hfi Hsi H0 Hsk. exact (Hgen T fi si 0 k ltac:(lia) (fun Heq => H0 (eq_sym Heq)) Hsk Hfi Hsi).
Qed.

Lemma cty_uses_kinds_subst_box_nat_0 : forall (D : JoinDomain) (T : cty D) q (val : cidx D) k,
  cidx_uses_kinds true false false false false k val = false ->
  (k = 0 -> cty_uses_kinds true false false true false false false 0 T = false) ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_kinds true false false false false false false k (subst_box_nat_cty 0 q val T) = false.
Proof.
  intros D T q.
  assert (Hci : forall (i val : cidx D) c k,
    c <= k ->
    (c = k -> cidx_uses_kinds true true false false false c i = false) ->
    cidx_uses_kinds true false false false false (S k) i = false ->
    cidx_uses_kinds true false false false false k val = false ->
    cidx_uses_kinds true false false false false k (subst_box_nat_cidx c q val i) = false).
  { induction i; intros val c k Hck Hceq Hsk Hval; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hsk as [H1 H2];
           rewrite (IHi1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hval),
                   (IHi2 _ _ _ Hck (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2 Hval); reflexivity);
      try (apply (IHi _ _ _ Hck Hceq Hsk Hval));
      try solve_elim_var p c k Hceq Hsk.
    - destruct (Nat.eq_dec b c) as [-> | Hne]; [rewrite Nat.eqb_refl; cbn; exact Hval |].
      rewrite (proj2 (Nat.eqb_neq _ _) Hne).
      destruct (b <? c) eqn:Elt; cbn; [apply Nat.ltb_lt in Elt; apply Nat.eqb_neq; lia |].
      apply Nat.ltb_ge in Elt; apply Nat.eqb_neq; apply Nat.eqb_neq in Hsk; lia.
    - apply orb_false_iff in Hsk as [H12 H3]; apply orb_false_iff in H12 as [H1 H2].
      assert (Hs : ((if s <? c then s else if s =? c then 0 else s - 1) =? k) = false) by
        solve_elim_var s c k (fun Heq => proj1 (proj1 (orb_false_iff _ _) (proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))))) H1.
      rewrite Hs.
      rewrite (IHi1 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia)
                 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (proj1 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))))) H2
                 (cidx_uses_kinds_lift_shift D val k Hval)),
              (IHi2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia)
                 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))) H3
                 (cidx_uses_kinds_lift_shift D val k Hval)).
      reflexivity. }
  assert (Hgen : forall (T0 : cty D) (val : cidx D) c k,
    c <= k ->
    (c = k -> cty_uses_kinds true false false true false false false c T0 = false) ->
    cty_uses_kinds true false false false false false false (S k) T0 = false ->
    cidx_uses_kinds true false false false false k val = false ->
    cty_uses_kinds true false false false false false false k (subst_box_nat_cty c q val T0) = false).
  { induction T0 using cty_ind_nested; intros val c k Hck Hceq Hsk Hval; cbn in *; try reflexivity;
      try (apply (IHT0 _ _ _ Hck Hceq Hsk Hval));
      try (apply orb_false_iff in Hsk as [H1 H2];
           rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hval),
                   (IHT0_2 _ _ _ Hck (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2 Hval); reflexivity);
      try solve_elim_var x c k Hceq Hsk;
      try solve_elim_var b c k Hceq Hsk.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hval),
              (Hci len val c k Hck (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2 Hval).
      reflexivity.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hval),
              (IHT0_2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia)
                 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))) H2
                 (cidx_uses_kinds_lift_shift D val k Hval)).
      reflexivity.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hval),
              (IHT0_2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia)
                 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))) H2
                 (cidx_uses_kinds_lift_shift D val k Hval)).
      reflexivity.
    - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
      inversion H; subst; cbn in H2. apply orb_false_iff in Hsk as [H1 H2'].
      rewrite (H2 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hval),
              (IHf H3 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2'). reflexivity.
    - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
      apply orb_false_iff in Hsk as [H1 H2].
      rewrite (Hci idx val c k Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 Hval),
              (IH (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2). reflexivity. }
  intros val k Hval H0 Hsk. exact (Hgen T val 0 k ltac:(lia) (fun Heq => H0 (eq_sym Heq)) Hsk Hval).
Qed.

Lemma cty_uses_kinds_subst_box_ty_0 : forall (D : JoinDomain) (T U : cty D) q k,
  cty_uses_kinds true false false false false false false k U = false ->
  (k = 0 -> cty_uses_kinds true false true false false false false 0 T = false) ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_kinds true false false false false false false k (subst_box_ty_cty 0 q U T) = false.
Proof.
  intros D T U q.
  assert (Hgen : forall (T0 U0 : cty D) c k,
    c <= k ->
    (c = k -> cty_uses_kinds true false true false false false false c T0 = false) ->
    cty_uses_kinds true false false false false false false (S k) T0 = false ->
    cty_uses_kinds true false false false false false false k U0 = false ->
    cty_uses_kinds true false false false false false false k (subst_box_ty_cty c q U0 T0) = false).
  { induction T0 using cty_ind_nested; intros U0 c k Hck Hceq Hsk HU; cbn in *; try reflexivity;
      try (apply (IHT0 _ _ _ Hck Hceq Hsk HU));
      try (apply orb_false_iff in Hsk as [H1 H2];
           rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 HU),
                   (IHT0_2 _ _ _ Hck (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2 HU); reflexivity);
      try solve_elim_var x c k Hceq Hsk.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 HU),
              (cidx_uses_kinds_subst_tvar_ge D len c k Hck (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2).
      reflexivity.
    - destruct (Nat.eq_dec b c) as [-> | Hne]; [rewrite Nat.eqb_refl; cbn; exact HU |].
      rewrite (proj2 (Nat.eqb_neq _ _) Hne).
      destruct (b <? c) eqn:Elt; cbn; [apply Nat.ltb_lt in Elt; apply Nat.eqb_neq; lia |].
      apply Nat.ltb_ge in Elt; apply Nat.eqb_neq; apply Nat.eqb_neq in Hsk; lia.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 HU),
              (IHT0_2 (lift_cty 0 1 U0) (S c) (S k) ltac:(lia)
                 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))) H2
                 (cty_uses_kinds_lift_shift D U0 k HU)).
      reflexivity.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 HU),
              (IHT0_2 (lift_cty 0 1 U0) (S c) (S k) ltac:(lia)
                 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia)))) H2
                 (cty_uses_kinds_lift_shift D U0 k HU)).
      reflexivity.
    - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
      inversion H; subst; cbn in H2. apply orb_false_iff in Hsk as [H1 H2'].
      rewrite (H2 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1 HU),
              (IHf H3 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2'). reflexivity.
    - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
      apply orb_false_iff in Hsk as [H1 H2].
      rewrite (cidx_uses_kinds_subst_tvar_ge D idx c k Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) H1),
              (IH (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) H2). reflexivity. }
  intros k HU H0 Hsk. exact (Hgen T U 0 k ltac:(lia) (fun Heq => H0 (eq_sym Heq)) Hsk HU).
Qed.

Fixpoint cidx_case_branch_nat {D : JoinDomain} (is_left : bool) (k : nat) (i : cidx D) : bool :=
  match i with
  | CIdxVar _ | CIdxLit _ | CIdxUnbox _ | CIdxFst _ | CIdxSnd _ => true
  | CIdxAdd l r => cidx_case_branch_nat is_left k l && cidx_case_branch_nat is_left k r
  | CIdxProm _ i' => cidx_case_branch_nat is_left k i'
  | CIdxCase s l r =>
      (if s =? k then negb (cidx_uses_kinds true false false false false 0 (if is_left then l else r)) else true)
      && cidx_case_branch_nat is_left (S k) l && cidx_case_branch_nat is_left (S k) r
  end.

Fixpoint cty_case_branch_nat {D : JoinDomain} (is_left : bool) (k : nat) (T : cty D) : bool :=
  match T with
  | CNat | CBool | CUniv _ | CTVar _ | CTUnbox _ => true
  | CVec elem len => cty_case_branch_nat is_left k elem && cidx_case_branch_nat is_left k len
  | CTProm _ inner | CBox _ inner => cty_case_branch_nat is_left k inner
  | CPi _ _ _ dom cod | CSigma _ _ dom cod =>
      cty_case_branch_nat is_left k dom && cty_case_branch_nat is_left (S k) cod
  | CSum l r => cty_case_branch_nat is_left k l && cty_case_branch_nat is_left k r
  | CRecord _ fields =>
      (fix go_fs (fs : list (nat * grade D * cty D)) : bool :=
         match fs with
         | [] => true
         | (_, _, ft) :: rest => cty_case_branch_nat is_left k ft && go_fs rest
         end) fields
  | CInd _ indices =>
      (fix go_is (ls : list (cidx D)) : bool :=
         match ls with
         | [] => true
         | hd :: rest => cidx_case_branch_nat is_left k hd && go_is rest
         end) indices
  end.

Lemma cty_uses_var_case_branch_nat : forall (D : JoinDomain) (T : cty D) is_left k,
  cty_uses_var k T = false ->
  cty_case_branch_nat is_left k T = true.
Proof.
  intros D T is_left.
  assert (Hci : forall (i : cidx D) k, cidx_uses_var k i = false -> cidx_case_branch_nat is_left k i = true).
  { induction i; intros k Hi; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hi as [H1 H2]; rewrite (IHi1 _ H1), (IHi2 _ H2); reflexivity);
      try (apply (IHi _ Hi)).
    apply orb_false_iff in Hi as [H12 H3]; apply orb_false_iff in H12 as [H1 H2].
    rewrite H1, (IHi1 _ H2), (IHi2 _ H3). reflexivity. }
  induction T using cty_ind_nested; intros k HT; cbn in *; try reflexivity;
    try (apply (IHT _ HT));
    try (apply orb_false_iff in HT as [H1 H2]; rewrite (IHT1 _ H1), (IHT2 _ H2); reflexivity).
  - apply orb_false_iff in HT as [H1 H2]. rewrite (IHT _ H1), (Hci len _ H2). reflexivity.
  - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in HT as [H1 Hr].
    rewrite (H2 _ H1), (IHf H3 Hr). reflexivity.
  - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in HT as [H1 Hr].
    rewrite (Hci idx _ H1), (IH Hr). reflexivity.
Qed.

Lemma cdemand_case_branch_nat : forall (D : JoinDomain) (b : cbinding D) env_b (is_left : bool) A B,
  cty_alpha_eq (cannotation b) (CSum A B) ->
  (if is_left then erase_hints A = CNat else erase_hints B = CNat) ->
  (forall env i d, CIdxDemand env i d ->
     forall env_a, env = env_a ++ b :: env_b ->
       cidx_case_branch_nat is_left (length env_a) i = true) /\
  (forall env T d, CTypeDemand env T d ->
     forall env_a, env = env_a ++ b :: env_b ->
       cty_case_branch_nat is_left (length env_a) T = true).
Proof.
  intros D b env_b is_left A B Hb Hab.
  assert (Hidx : forall env i d, CIdxDemand env i d ->
    forall env_a, env = env_a ++ b :: env_b ->
      cidx_case_branch_nat is_left (length env_a) i = true).
  { intros env i d H. induction H; intros env_a Henv; subst env; cbn; try reflexivity;
      try (rewrite (IHCIdxDemand1 _ eq_refl), (IHCIdxDemand2 _ eq_refl); reflexivity);
      try (apply (IHCIdxDemand _ eq_refl)).
    destruct (Nat.eq_dec s (length env_a)) as [-> | Hne].
    - rewrite Nat.eqb_refl.
      unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
      inversion H; subst e. unfold cty_alpha_eq in H0, Hb.
      rewrite erase_hints_ren, Hb in H0; cbn in H0. inversion H0 as [[Ha_eq Hb_eq]].
      destruct is_left.
      + assert (Hc : cidx_uses_kinds true false false false false 0 l = false).
        { refine (proj1 (cdemand_nat_safe_erase D {| cbinder := 0; cannotation := A0; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} (env_a ++ b :: env_b) _) _ _ _ H1 [] eq_refl).
          cbn. rewrite <- Ha_eq, Hab. reflexivity. }
        rewrite Hc; cbn [negb andb].
        pose proof (IHCIdxDemand1 ({| cbinder := 0; cannotation := A0; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) eq_refl) as Hl1.
        pose proof (IHCIdxDemand2 ({| cbinder := 0; cannotation := B0; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) eq_refl) as Hr1.
        cbn [length] in Hl1, Hr1; rewrite Hl1, Hr1; reflexivity.
      + assert (Hc : cidx_uses_kinds true false false false false 0 r = false).
        { refine (proj1 (cdemand_nat_safe_erase D {| cbinder := 0; cannotation := B0; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} (env_a ++ b :: env_b) _) _ _ _ H2 [] eq_refl).
          cbn. rewrite <- Hb_eq, Hab. reflexivity. }
        rewrite Hc; cbn [negb andb].
        pose proof (IHCIdxDemand1 ({| cbinder := 0; cannotation := A0; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) eq_refl) as Hl1.
        pose proof (IHCIdxDemand2 ({| cbinder := 0; cannotation := B0; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) eq_refl) as Hr1.
        cbn [length] in Hl1, Hr1; rewrite Hl1, Hr1; reflexivity.
    - rewrite (proj2 (Nat.eqb_neq _ _) Hne).
      pose proof (IHCIdxDemand1 ({| cbinder := 0; cannotation := A0; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) eq_refl) as Hl1.
      pose proof (IHCIdxDemand2 ({| cbinder := 0; cannotation := B0; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) eq_refl) as Hr1.
      cbn [length] in Hl1, Hr1; rewrite Hl1, Hr1; reflexivity. }
  split; [exact Hidx |].
  intros env T d HT.
  induction HT using CTypeDemand_ind_mut with
    (P := fun env T d _ => forall env_a, env = env_a ++ b :: env_b ->
      cty_case_branch_nat is_left (length env_a) T = true)
    (P0 := fun env fs df _ => forall env_a, env = env_a ++ b :: env_b ->
      Forall (fun '(_, _, ft) => cty_case_branch_nat is_left (length env_a) ft = true) fs)
    (P1 := fun env ls dl _ => forall env_a, env = env_a ++ b :: env_b ->
      Forall (fun i => cidx_case_branch_nat is_left (length env_a) i = true) ls);
    intros env_a Henv; subst env; cbn; try reflexivity;
    try (apply IHHT; reflexivity);
    try (rewrite (IHHT1 _ eq_refl), (IHHT2 _ eq_refl); reflexivity);
    try apply Forall_nil.
  - rewrite (IHHT _ eq_refl), (Hidx _ _ _ c _ eq_refl); reflexivity.
  - rewrite (IHHT1 _ eq_refl); exact (IHHT2 (_ :: env_a) eq_refl).
  - rewrite (IHHT1 _ eq_refl); exact (IHHT2 (_ :: env_a) eq_refl).
  - pose proof (IHHT _ eq_refl) as Hf; clear - Hf; induction fields as [| [[? ?] ?] ? IH]; cbn; inversion Hf; subst; [reflexivity | rewrite H1, (IH H2); reflexivity].
  - pose proof (IHHT _ eq_refl) as Hl; clear - Hl; induction indices as [| ? ? IH]; cbn; inversion Hl; subst; [reflexivity | rewrite H1, (IH H2); reflexivity].
  - apply Forall_cons; [exact (IHHT _ eq_refl) | exact (IHHT0 _ eq_refl)].
  - apply Forall_cons; [exact (Hidx _ _ _ c _ eq_refl) | exact (IHHT _ eq_refl)].
Qed.

Lemma cty_uses_kinds_subst_sum_0 : forall (D : JoinDomain) (T : cty D) is_left (val : cidx D) k,
  cidx_uses_kinds true false false false false k val = false ->
  (k = 0 -> cty_uses_kinds true false false false false false true 0 T = false) ->
  (k = 0 -> cty_case_branch_nat is_left 0 T = true) ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_kinds true false false false false false false k (subst_sum_cty is_left 0 val T) = false.
Proof.
  intros D T is_left.
  assert (Hci : forall (i val : cidx D) c k,
    c <= k ->
    (c = k -> cidx_uses_kinds true false false false true c i = false) ->
    (c = k -> cidx_case_branch_nat is_left c i = true) ->
    cidx_uses_kinds true false false false false (S k) i = false ->
    cidx_uses_kinds true false false false false k val = false ->
    cidx_uses_kinds true false false false false k (subst_sum_cidx is_left c val i) = false).
  { intros i val c k Hck Hceq Hbr0 Hsk Hval.
    destruct (Nat.eq_dec (c + (k - c)) 0) as [Hz | Hnz].
    - assert (Hc0 : c = 0) by lia; assert (Hk0 : k = 0) by lia; subst c k.
      specialize (Hceq eq_refl); specialize (Hbr0 eq_refl). revert val Hceq Hbr0 Hsk Hval.
      induction i; intros val Hceq Hbr0 Hsk Hval; cbn in *; try reflexivity;
        try (apply orb_false_iff in Hceq as [Ha Hb]; apply andb_true_iff in Hbr0 as [Ba Bb];
             apply orb_false_iff in Hsk as [Sa Sb];
             rewrite (IHi1 val Ha Ba Sa Hval), (IHi2 val Hb Bb Sb Hval); reflexivity);
        try (apply (IHi val Hceq Hbr0 Hsk Hval));
        try (destruct (Nat.eqb_spec b 0) as [-> | Hne]; [cbn in Hceq; discriminate | rewrite (proj2 (Nat.ltb_ge b 0) ltac:(lia)); cbn; apply Nat.eqb_neq in Hsk; apply Nat.eqb_neq; lia]);
        try (destruct (Nat.eqb_spec p 0) as [-> | Hne]; [cbn in Hceq; discriminate | rewrite (proj2 (Nat.ltb_ge p 0) ltac:(lia)); cbn; apply Nat.eqb_neq in Hsk; apply Nat.eqb_neq; lia]).
      + apply orb_false_iff in Hceq as [H2 H3].
        apply andb_true_iff in Hbr0 as [B12 B3]; apply andb_true_iff in B12 as [B0 B2].
        apply orb_false_iff in Hsk as [S12 S3]; apply orb_false_iff in S12 as [S1 S2].
        destruct s; cbn in *.
        * assert (Hbr : cidx_uses_kinds true false false false false 1
                          (subst_sum_cidx is_left 1 (lift_cidx 0 1 val) (if is_left then i1 else i2)) = false).
          { destruct is_left;
              [apply (cidx_uses_kinds_subst_sum_cidx D true i1 (lift_cidx 0 1 val) 1 0 ltac:(lia) (cidx_uses_kinds_lift_shift D val 0 Hval) S2)
              |apply (cidx_uses_kinds_subst_sum_cidx D false i2 (lift_cidx 0 1 val) 1 0 ltac:(lia) (cidx_uses_kinds_lift_shift D val 0 Hval) S3)]. }
          eapply cidx_uses_kinds_subst_cidx_ge; [lia | | exact Hbr | exact Hval].
          intros _.
          assert (Hc : forall (u v : cidx D),
            cidx_uses_kinds true false false false false 0 u = false ->
            cidx_uses_kinds true false false false true 1 u = false ->
            cidx_case_branch_nat is_left 1 u = true ->
            cidx_uses_kinds true false false false false 0 v = false ->
            cidx_uses_kinds true false false false false 0 (subst_sum_cidx is_left 1 v u) = false).
          { intros u v Hu0 Hu1 Hbu Hv.
            assert (Hlift0 : forall (w : cidx D) (rho : nat -> nat) c, (forall y, rho y <> c) ->
              cidx_uses_kinds true false false false false c (ren_cidx rho w) = false).
            { induction w; intros rho c Hrho; cbn; try reflexivity;
                try (rewrite (IHw1 _ _ Hrho), (IHw2 _ _ Hrho); reflexivity);
                try (apply (IHw _ _ Hrho));
                try (apply Nat.eqb_neq; apply Hrho).
              rewrite (proj2 (Nat.eqb_neq _ _) (Hrho s)); cbn.
              assert (HrhoS : forall y, ren_shift rho y <> S c) by (intros [| y']; cbn; [lia | pose proof (Hrho y'); lia]).
              rewrite (IHw1 _ _ HrhoS), (IHw2 _ _ HrhoS); reflexivity. }
            assert (Hu : forall (u0 : cidx D) c0 (v0 : cidx D) k0,
              k0 < c0 ->
              cidx_uses_kinds true false false false false k0 u0 = false ->
              cidx_uses_kinds true false false false true c0 u0 = false ->
              cidx_case_branch_nat is_left c0 u0 = true ->
              cidx_uses_kinds true false false false false k0 v0 = false ->
              cidx_uses_kinds true false false false false k0 (subst_sum_cidx is_left c0 v0 u0) = false).
            { induction u0; intros c0 v0 k0 Hkc H0u Hcu Hbu0 Hv0; cbn in *; try reflexivity.
              - apply orb_false_iff in H0u as [A1 A2]; apply orb_false_iff in Hcu as [C1 C2];
                apply andb_true_iff in Hbu0 as [D1 D2];
                rewrite (IHu0_1 _ v0 k0 Hkc A1 C1 D1 Hv0), (IHu0_2 _ v0 k0 Hkc A2 C2 D2 Hv0); reflexivity.
              - apply (IHu0 _ v0 k0 Hkc H0u Hcu Hbu0 Hv0).
              - destruct (Nat.ltb_spec b c0); cbn; [exact H0u | destruct (Nat.eqb_spec b c0) as [-> | Hne]; [discriminate | cbn; apply Nat.eqb_neq; lia]].
              - destruct (Nat.ltb_spec p c0); cbn; [exact H0u | destruct (Nat.eqb_spec p c0) as [-> | Hne]; [discriminate | cbn; apply Nat.eqb_neq; lia]].
              - destruct (Nat.ltb_spec p c0); cbn; [exact H0u | destruct (Nat.eqb_spec p c0) as [-> | Hne]; [discriminate | cbn; apply Nat.eqb_neq; lia]].
              - apply orb_false_iff in H0u as [A12 A3]; apply orb_false_iff in A12 as [A1 A2].
                apply orb_false_iff in Hcu as [C2 C3].
                apply andb_true_iff in Hbu0 as [D12 D3]; apply andb_true_iff in D12 as [D0u D2'].
                destruct (Nat.eqb_spec s c0) as [-> | Hne]; cbn in *.
                + cbn in D0u; apply negb_true_iff in D0u.
                  assert (Hlift_0 : cidx_uses_kinds true false false false false 0 (lift_cidx 0 1 v0) = false) by
                    (unfold lift_cidx; apply Hlift0; intro y; unfold ren_lift; destruct (Nat.ltb_spec y 0); lia).
                  eapply cidx_uses_kinds_subst_cidx_ge; [lia | | | exact Hv0].
                  * intros Hk0_0; subst k0.
                    destruct is_left;
                      [apply (IHu0_1 (S c0) (lift_cidx 0 1 v0) 0 ltac:(lia) D0u C2 D2' Hlift_0)
                      |apply (IHu0_2 (S c0) (lift_cidx 0 1 v0) 0 ltac:(lia) D0u C3 D3 Hlift_0)].
                  * destruct is_left;
                      [apply (IHu0_1 (S c0) (lift_cidx 0 1 v0) (S k0) ltac:(lia) A2 C2 D2' (cidx_uses_kinds_lift_shift D v0 k0 Hv0))
                      |apply (IHu0_2 (S c0) (lift_cidx 0 1 v0) (S k0) ltac:(lia) A3 C3 D3 (cidx_uses_kinds_lift_shift D v0 k0 Hv0))].
                + destruct (Nat.ltb_spec s c0); cbn;
                    rewrite (IHu0_1 (S c0) (lift_cidx 0 1 v0) (S k0) ltac:(lia) A2 C2 D2' (cidx_uses_kinds_lift_shift D v0 k0 Hv0)),
                            (IHu0_2 (S c0) (lift_cidx 0 1 v0) (S k0) ltac:(lia) A3 C3 D3 (cidx_uses_kinds_lift_shift D v0 k0 Hv0));
                    [rewrite A1 | rewrite (proj2 (Nat.eqb_neq _ k0)) by lia]; reflexivity. }
            apply Hu; [lia | exact Hu0 | exact Hu1 | exact Hbu | exact Hv]. }
          apply negb_true_iff in B0.
          assert (Hlift_val : cidx_uses_kinds true false false false false 0 (lift_cidx 0 1 val) = false).
          { clear. assert (Hrho : forall (w : cidx D) rho c, (forall y, rho y <> c) -> cidx_uses_kinds true false false false false c (ren_cidx rho w) = false).
            { induction w; intros rho c Hrho; cbn; try reflexivity; try (rewrite (IHw1 _ _ Hrho), (IHw2 _ _ Hrho); reflexivity); try (apply (IHw _ _ Hrho)); try (apply Nat.eqb_neq; apply Hrho).
              rewrite (proj2 (Nat.eqb_neq _ _) (Hrho s)); cbn.
              assert (HrhoS : forall y, ren_shift rho y <> S c) by (intros [| y']; cbn; [lia | pose proof (Hrho y'); lia]).
              rewrite (IHw1 _ _ HrhoS), (IHw2 _ _ HrhoS); reflexivity. }
            unfold lift_cidx; apply Hrho; intro y; unfold ren_lift; destruct (Nat.ltb_spec y 0); lia. }
          destruct is_left; [apply Hc; [exact B0 | exact H2 | exact B2 | exact Hlift_val] | apply Hc; [exact B0 | exact H3 | exact B3 | exact Hlift_val]].
        * apply Nat.eqb_neq in S1. rewrite (proj2 (Nat.eqb_neq _ 0)) by lia; cbn.
          pose proof (cidx_uses_kinds_subst_sum_cidx D is_left i1 (lift_cidx 0 1 val) 1 0 ltac:(lia) (cidx_uses_kinds_lift_shift D val 0 Hval) S2) as Hs1.
          pose proof (cidx_uses_kinds_subst_sum_cidx D is_left i2 (lift_cidx 0 1 val) 1 0 ltac:(lia) (cidx_uses_kinds_lift_shift D val 0 Hval) S3) as Hs2.
          cbn [Nat.add] in Hs1, Hs2; rewrite Hs1, Hs2; reflexivity.
    - replace k with (c + (k - c)) in Hval |- * by lia.
      replace (S k) with (c + S (k - c)) in Hsk by lia.
      exact (cidx_uses_kinds_subst_sum_cidx D is_left i val c (k - c) ltac:(lia) Hval Hsk). }
  assert (Hgen : forall (T0 : cty D) (val : cidx D) c k,
    c <= k ->
    (c = k -> cty_uses_kinds true false false false false false true c T0 = false) ->
    (c = k -> cty_case_branch_nat is_left c T0 = true) ->
    cty_uses_kinds true false false false false false false (S k) T0 = false ->
    cidx_uses_kinds true false false false false k val = false ->
    cty_uses_kinds true false false false false false false k (subst_sum_cty is_left c val T0) = false).
  { induction T0 using cty_ind_nested; intros val c k Hck Hceq Hbr0 Hsk Hval; cbn in *; try reflexivity;
      try (apply (IHT0 _ _ _ Hck Hceq Hbr0 Hsk Hval));
      try (apply orb_false_iff in Hsk as [H1 H2];
           rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) (fun Heq => proj1 (proj1 (andb_true_iff _ _) (Hbr0 Heq))) H1 Hval),
                   (IHT0_2 _ _ _ Hck (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) (fun Heq => proj2 (proj1 (andb_true_iff _ _) (Hbr0 Heq))) H2 Hval); reflexivity);
      try solve_elim_var x c k Hceq Hsk;
      try solve_elim_var b c k Hceq Hsk.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) (fun Heq => proj1 (proj1 (andb_true_iff _ _) (Hbr0 Heq))) H1 Hval),
              (Hci len val c k Hck (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) (fun Heq => proj2 (proj1 (andb_true_iff _ _) (Hbr0 Heq))) H2 Hval).
      reflexivity.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) (fun Heq => proj1 (proj1 (andb_true_iff _ _) (Hbr0 Heq))) H1 Hval),
              (IHT0_2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia)
                 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia))))
                 (fun Heq => proj2 (proj1 (andb_true_iff _ _) (Hbr0 ltac:(lia)))) H2
                 (cidx_uses_kinds_lift_shift D val k Hval)).
      reflexivity.
    - apply orb_false_iff in Hsk as [H1 H2].
      rewrite (IHT0_1 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) (fun Heq => proj1 (proj1 (andb_true_iff _ _) (Hbr0 Heq))) H1 Hval),
              (IHT0_2 (lift_cidx 0 1 val) (S c) (S k) ltac:(lia)
                 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq ltac:(lia))))
                 (fun Heq => proj2 (proj1 (andb_true_iff _ _) (Hbr0 ltac:(lia)))) H2
                 (cidx_uses_kinds_lift_shift D val k Hval)).
      reflexivity.
    - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
      inversion H; subst; cbn in H2. apply orb_false_iff in Hsk as [H1 H2'].
      rewrite (H2 _ _ _ Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) (fun Heq => proj1 (proj1 (andb_true_iff _ _) (Hbr0 Heq))) H1 Hval),
              (IHf H3 (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) (fun Heq => proj2 (proj1 (andb_true_iff _ _) (Hbr0 Heq))) H2'). reflexivity.
    - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
      apply orb_false_iff in Hsk as [H1 H2].
      rewrite (Hci idx val c k Hck (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hceq Heq))) (fun Heq => proj1 (proj1 (andb_true_iff _ _) (Hbr0 Heq))) H1 Hval),
              (IH (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hceq Heq))) (fun Heq => proj2 (proj1 (andb_true_iff _ _) (Hbr0 Heq))) H2). reflexivity. }
  intros val k Hval H0 Hbr Hsk. exact (Hgen T val 0 k ltac:(lia) (fun Heq => H0 (eq_sym Heq)) (fun Heq => Hbr (eq_sym Heq)) Hsk Hval).
Qed.

Lemma spec_box_body_uses_kinds_nat : forall (D : JoinDomain) q c (T : cty D) k,
  c < k ->
  cty_uses_kinds true false false false false false false k T = false ->
  cty_uses_kinds true false false false false false false k (spec_box_body_cty q c T) = false.
Proof.
  intros D q c T.
  assert (Hci : forall (i : cidx D) c0 k0, c0 < k0 ->
    cidx_uses_kinds true false false false false k0 i = false ->
    cidx_uses_kinds true false false false false k0 (spec_box_body_cidx q c0 i) = false).
  { induction i; intros c0 k0 Hck Hi; cbn in *; try reflexivity; try assumption;
      try (apply orb_false_iff in Hi as [H1 H2]; rewrite (IHi1 _ _ Hck H1), (IHi2 _ _ Hck H2); reflexivity);
      try (apply (IHi _ _ Hck Hi)).
    - destruct (Nat.eqb_spec b c0); cbn; [reflexivity | exact Hi].
    - apply orb_false_iff in Hi as [H12 H3]; apply orb_false_iff in H12 as [H1 H2].
      rewrite H1, (IHi1 (S c0) (S k0) ltac:(lia) H2), (IHi2 (S c0) (S k0) ltac:(lia) H3). reflexivity. }
  revert c. induction T using cty_ind_nested; intros c k Hck HT; cbn in *; try reflexivity; try assumption;
    try (apply (IHT _ _ Hck HT));
    try (apply orb_false_iff in HT as [H1 H2]; rewrite (IHT1 _ _ Hck H1), (IHT2 _ _ Hck H2); reflexivity).
  - apply orb_false_iff in HT as [H1 H2]. rewrite (IHT _ _ Hck H1), (Hci len c k Hck H2). reflexivity.
  - destruct (Nat.eqb_spec b c); subst; cbn; [apply Nat.eqb_neq; lia | exact HT].
  - apply orb_false_iff in HT as [H1 H2]. rewrite (IHT1 _ _ Hck H1), (IHT2 (S c) (S k) ltac:(lia) H2). reflexivity.
  - apply orb_false_iff in HT as [H1 H2]. rewrite (IHT1 _ _ Hck H1), (IHT2 (S c) (S k) ltac:(lia) H2). reflexivity.
  - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in HT as [H1 Hr]. rewrite (H2 _ _ Hck H1), (IHf H3 Hr). reflexivity.
  - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in HT as [H1 Hr]. rewrite (Hci idx c k Hck H1), (IH Hr). reflexivity.
Qed.

Lemma spec_box_body_uses_kinds_0 : forall (D : JoinDomain) q (T : cty D),
  cty_uses_kinds true false false true false false false 0 T = false ->
  cty_uses_kinds true false false false false false false 0 (spec_box_body_cty q 0 T) = false.
Proof.
  intros D q T.
  assert (Hci : forall (i : cidx D) c,
    cidx_uses_kinds true true false false false c i = false ->
    cidx_uses_kinds true false false false false c (spec_box_body_cidx q c i) = false).
  { induction i; intro c; cbn; intro Hi; try reflexivity; try assumption;
      try (apply orb_false_iff in Hi as [H1 H2]; rewrite (IHi1 _ H1), (IHi2 _ H2); reflexivity);
      try (apply IHi; exact Hi).
    - destruct (Nat.eqb_spec b c) as [-> | Hne]; cbn; [reflexivity | apply Nat.eqb_neq; exact Hne].
    - apply orb_false_iff in Hi as [H12 H3]; apply orb_false_iff in H12 as [H1 H2].
      rewrite H1, (IHi1 (S c) H2), (IHi2 (S c) H3). reflexivity. }
  assert (Hgen : forall (T0 : cty D) c,
    cty_uses_kinds true false false true false false false c T0 = false ->
    cty_uses_kinds true false false false false false false c (spec_box_body_cty q c T0) = false).
  { induction T0 using cty_ind_nested; intro c; cbn; intro HT; try reflexivity; try assumption;
      try (apply IHT0; exact HT);
      try (apply orb_false_iff in HT as [H1 H2]; rewrite (IHT0_1 _ H1), (IHT0_2 _ H2); reflexivity).
    - apply orb_false_iff in HT as [H1 H2]. rewrite (IHT0 _ H1), (Hci len c H2). reflexivity.
    - destruct (Nat.eqb_spec b c) as [-> | Hne]; cbn; [discriminate | apply Nat.eqb_neq; exact Hne].
    - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
      inversion H; subst; cbn in H2. apply orb_false_iff in HT as [H1 Hr]. rewrite (H2 _ H1), (IHf H3 Hr). reflexivity.
    - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
      apply orb_false_iff in HT as [H1 Hr]. rewrite (Hci idx c H1), (IH Hr). reflexivity. }
  exact (Hgen T 0).
Qed.

Lemma cty_uses_kinds_subst_var_0_no0 : forall (D : JoinDomain) (T : cty D) y k,
  cty_uses_kinds true false false false false false false 0 T = false ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  cty_uses_kinds true false false false false false false k (subst_var_in_cty 0 y T) = false.
Proof.
  intros D T y k H0 Hsk. unfold subst_var_in_cty. cbn [Nat.iter].
  assert (Hren : forall (T0 : cty D) (rho : nat -> nat) c k0,
    (forall z, z <> c -> z <> S k0 -> rho z <> k0) ->
    cty_uses_kinds true false false false false false false c T0 = false ->
    cty_uses_kinds true false false false false false false (S k0) T0 = false ->
    cty_uses_kinds true false false false false false false k0 (ren_cty rho T0) = false).
  { assert (Hci : forall (i : cidx D) (rho : nat -> nat) c k0,
      (forall z, z <> c -> z <> S k0 -> rho z <> k0) ->
      cidx_uses_kinds true false false false false c i = false ->
      cidx_uses_kinds true false false false false (S k0) i = false ->
      cidx_uses_kinds true false false false false k0 (ren_cidx rho i) = false).
    { induction i; intros rho c k0 Hne Hi0 Hisk; cbn in *; try reflexivity;
        try (apply orb_false_iff in Hi0 as [A1 A2]; apply orb_false_iff in Hisk as [B1 B2];
             rewrite (IHi1 _ _ _ Hne A1 B1), (IHi2 _ _ _ Hne A2 B2); reflexivity);
        try (apply (IHi _ _ _ Hne Hi0 Hisk));
        try (apply Nat.eqb_neq in Hi0; apply Nat.eqb_neq in Hisk; apply Nat.eqb_neq; apply Hne; assumption).
      apply orb_false_iff in Hi0 as [A12 A3]; apply orb_false_iff in A12 as [A1 A2].
      apply orb_false_iff in Hisk as [B12 B3]; apply orb_false_iff in B12 as [B1 B2].
      apply Nat.eqb_neq in A1; apply Nat.eqb_neq in B1.
      rewrite (proj2 (Nat.eqb_neq _ _) (Hne s A1 B1)); cbn.
      assert (HneS : forall z, z <> S c -> z <> S (S k0) -> ren_shift rho z <> S k0) by
        (intros [| z'] Hz1 Hz2; cbn; [lia | pose proof (Hne z' ltac:(lia) ltac:(lia)); lia]).
      rewrite (IHi1 _ _ _ HneS A2 B2), (IHi2 _ _ _ HneS A3 B3). reflexivity. }
    induction T0 using cty_ind_nested; intros rho c k0 Hne HT0 HTsk; cbn in *; try reflexivity;
      try (apply (IHT0 _ _ _ Hne HT0 HTsk));
      try (apply orb_false_iff in HT0 as [A1 A2]; apply orb_false_iff in HTsk as [B1 B2];
           rewrite (IHT0_1 _ _ _ Hne A1 B1), (IHT0_2 _ _ _ Hne A2 B2); reflexivity);
      try (apply Nat.eqb_neq in HT0; apply Nat.eqb_neq in HTsk; apply Nat.eqb_neq; apply Hne; assumption).
    - apply orb_false_iff in HT0 as [A1 A2]; apply orb_false_iff in HTsk as [B1 B2].
      rewrite (IHT0 _ _ _ Hne A1 B1), (Hci len _ _ _ Hne A2 B2). reflexivity.
    - apply orb_false_iff in HT0 as [A1 A2]; apply orb_false_iff in HTsk as [B1 B2].
      assert (HneS : forall z, z <> S c -> z <> S (S k0) -> ren_shift rho z <> S k0) by
        (intros [| z'] Hz1 Hz2; cbn; [lia | pose proof (Hne z' ltac:(lia) ltac:(lia)); lia]).
      rewrite (IHT0_1 _ _ _ Hne A1 B1), (IHT0_2 _ _ _ HneS A2 B2). reflexivity.
    - apply orb_false_iff in HT0 as [A1 A2]; apply orb_false_iff in HTsk as [B1 B2].
      assert (HneS : forall z, z <> S c -> z <> S (S k0) -> ren_shift rho z <> S k0) by
        (intros [| z'] Hz1 Hz2; cbn; [lia | pose proof (Hne z' ltac:(lia) ltac:(lia)); lia]).
      rewrite (IHT0_1 _ _ _ Hne A1 B1), (IHT0_2 _ _ _ HneS A2 B2). reflexivity.
    - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
      inversion H as [| ? ? Hhd Htl]; subst; cbn in Hhd.
      apply orb_false_iff in HT0 as [A1 Ar]; apply orb_false_iff in HTsk as [B1 Br].
      rewrite (Hhd _ _ _ Hne A1 B1), (IHf Htl Ar Br). reflexivity.
    - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
      apply orb_false_iff in HT0 as [A1 Ar]; apply orb_false_iff in HTsk as [B1 Br].
      rewrite (Hci idx _ _ _ Hne A1 B1), (IH Ar Br). reflexivity. }
  apply (Hren T _ 0 k); [intros [| z'] Hz0 Hzsk; cbn; [lia | lia] | exact H0 | exact Hsk].
Qed.

Lemma core_derives_nat_safe : forall (D : JoinDomain) (b : cbinding D) env_b,
  cannotation b = CNat ->
  forall env t j, CoreDerives env t j ->
    forall env_a, env = env_a ++ b :: env_b ->
    cty_uses_kinds true false false false false false false (length env_a) (cresult_type j) = false.
Proof.
  intros D b env_b Hb env t j H.
  induction H using CoreDerives_ind_mut with
    (P := fun env t j _ => forall env_a, env = env_a ++ b :: env_b ->
      cty_uses_kinds true false false false false false false (length env_a) (cresult_type j) = false)
    (P0 := fun env fs u v _ => True);
    try (intros env_a Henv; subst env; cbn [cresult_type]); try reflexivity; try exact I.
  - (* CoreVar *)
    lazymatch goal with
    | Hl : clookup _ x = Some e, Htd : CTypeDemand _ (cannotation e) row |- _ =>
        destruct (lt_eq_lt_dec x (length env_a)) as [[Hlt | ->] | Hgt];
        [ rewrite skipn_app in Htd;
          replace (S x - length env_a) with 0 in Htd by lia; cbn [skipn] in Htd;
          pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Htd (skipn (S x) env_a) eq_refl) as He;
          rewrite length_skipn in He;
          replace (length env_a) with (S x + (length env_a - S x)) by lia;
          apply cty_uses_kinds_ren_plus; exact He
        | unfold clookup in Hl; rewrite nth_error_app2, Nat.sub_diag in Hl by lia;
          inversion Hl; subst e; rewrite Hb; cbn; reflexivity
        | apply cty_uses_kinds_ren_gt; lia ]
    end.
  - (* CoreLam *)
    lazymatch goal with
    | Ha : CTypeDemand _ dom a |- _ =>
        pose proof (IHCoreDerives ({| cbinder := x; cannotation := dom; ctype_uses := a |} :: env_a) eq_refl) as Hcod;
        cbn [length cresult_type] in Hcod;
        cbn; rewrite (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Ha env_a eq_refl), Hcod; reflexivity
    end.
  - (* CoreApp *)
    lazymatch goal with
    | Ha_dom : CTypeDemand _ dom a_dom, Hb_cod : CTypeDemand _ cod b0,
      Hdm_eq : cty_alpha_eq kind dom,
      Happ : app_result_ty dom cod arg = Some res_ty |- _ =>
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hb_cod ({| cbinder := x; cannotation := dom; ctype_uses := a_dom |} :: env_a) eq_refl) as Hcod_s;
        cbn [length] in Hcod_s;
        unfold app_result_ty in Happ;
        destruct dom;
        try (destruct (cty_uses_var 0 cod) eqn:Enf; [discriminate |]; inversion Happ; subst res_ty;
             apply cty_uses_kinds_unshift_0; assumption);
        [ destruct arg; cbn in Happ;
          try (destruct (cty_uses_var 0 cod) eqn:Enf; [discriminate |]; inversion Happ; subst res_ty;
               apply cty_uses_kinds_unshift_0; assumption);
          [ inversion Happ; subst res_ty;
            apply cty_uses_kinds_subst_cidx_0;
            [ cbn; reflexivity
            | intros Hk0; subst; eapply ctype_demand_uses_kinds; [exact Hb_cod | reflexivity | unfold flags_allow; rewrite erase_hints_ren; cbn; reflexivity]
            | exact Hcod_s ]
          | inversion Happ; subst res_ty;
            inversion H0; subst;
            apply cty_uses_kinds_subst_cidx_0;
            [ lazymatch goal with Hc : CIdxDemand _ _ _ |- _ => exact (proj1 (cdemand_nat_safe D b env_b Hb) _ _ _ Hc env_a eq_refl) end
            | intro Hk0; subst; eapply ctype_demand_uses_kinds; [exact Hb_cod | reflexivity | unfold flags_allow; rewrite erase_hints_ren; cbn; reflexivity]
            | exact Hcod_s ] ]
        | destruct arg; cbn in Happ;
          try (destruct (cty_uses_var 0 cod) eqn:Enf; [discriminate |]; inversion Happ; subst res_ty;
               apply cty_uses_kinds_unshift_0; assumption);
          [ inversion Happ; subst res_ty;
            apply cty_uses_kinds_subst_tvar_0;
            [ destruct (Nat.eq_dec x0 (length env_a)) as [-> | Hne];
              [ exfalso; inversion H0; subst;
                lazymatch goal with Hlk : clookup _ _ = Some ?ee |- _ =>
                  unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia;
                  inversion Hlk; subst ee; unfold cty_alpha_eq in Hdm_eq; rewrite erase_hints_ren, Hb in Hdm_eq; cbn in Hdm_eq; discriminate
                end
              | cbn; apply Nat.eqb_neq; exact Hne ]
            | intros _; eapply ctype_demand_uses_kinds; [exact Hb_cod | reflexivity | unfold flags_allow; rewrite erase_hints_ren; cbn; reflexivity]
            | exact Hcod_s ]
          | inversion Happ; subst res_ty;
            apply cty_uses_kinds_subst_tvar_0;
            [ inversion H0; subst;
              lazymatch goal with
              | _ : CoreDerives _ (CTypeVal ?T0) _, Htd : CTypeDemand _ ?T0 _ |- _ =>
                  exact (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Htd env_a eq_refl)
              end
            | intros _; eapply ctype_demand_uses_kinds; [exact Hb_cod | reflexivity | unfold flags_allow; rewrite erase_hints_ren; cbn; reflexivity]
            | exact Hcod_s ] ] ]
    end.
  - (* CLet *)
    lazymatch goal with
    | Hnf : cty_uses_var 0 bod_ty = false |- _ =>
        apply cty_uses_kinds_unshift_0; [exact Hnf | exact (IHCoreDerives2 (_ :: env_a) eq_refl)]
    end.
  - (* CPair *)
    lazymatch goal with
    | Ha : CTypeDemand _ fst_ty a, Hb_snd : CTypeDemand _ snd_ty b0 |- _ =>
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hb_snd ({| cbinder := x; cannotation := fst_ty; ctype_uses := a |} :: env_a) eq_refl) as Hsnd;
        cbn [length] in Hsnd;
        cbn; rewrite (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Ha env_a eq_refl), Hsnd;
        reflexivity
    end.
  - (* CLetPair *)
    lazymatch goal with
    | Hres : ?res_ty = spec_pair_subj_cty ?pr ?mot,
      Hmot : CTypeDemand (?hd :: _) ?mot ?v_mot |- _ =>
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hmot (hd :: env_a) eq_refl) as Hm_s;
        cbn [length] in Hm_s;
        rewrite Hres;
        pose proof Hmot as Hmot_saved;
        destruct pr; unfold spec_pair_subj_cty
    end;
    try (apply cty_uses_kinds_unshift_0; [assumption | exact Hm_s]);
    [ destruct (Nat.eq_dec x0 (length env_a)) as [-> | Hne];
      [ exfalso;
        lazymatch goal with Hdv : CoreDerives _ (CVar _) {| cresult_type := CSigma _ _ _ _; ccomp_demand := _; ctype_demand_row := _ |} |- _ =>
          inversion Hdv; subst;
          lazymatch goal with Hlk : clookup _ _ = Some ?ee, Heq : ren_cty _ (cannotation ?ee) = CSigma _ _ _ _ |- _ =>
            unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia;
            inversion Hlk; subst ee; rewrite Hb in Heq; cbn in Heq; discriminate
          end
        end
      | apply cty_uses_kinds_subst_var_0; [exact Hne | exact Hm_s] ]
    | destruct (term_as_cidx pr1) as [c1_idx |] eqn:E1; [destruct (term_as_cidx pr2) as [c2_idx |] eqn:E2 |];
      try (apply cty_uses_kinds_unshift_0; [assumption | exact Hm_s]);
      lazymatch goal with Hpr : CoreDerives _ (CPair _ _ _ _ _ _) _ |- _ => inversion Hpr; subst end;
      assert (Hc1 : cidx_uses_kinds true false false false false (length env_a) c1_idx = false) by
        (destruct pr1; cbn in E1; try discriminate; inversion E1; subst;
         [ cbn; reflexivity
         | lazymatch goal with Hdv : CoreDerives _ (CNatVal ?ii) _ |- _ =>
             inversion Hdv; subst;
             lazymatch goal with Hcd : CIdxDemand _ ?ii _ |- _ => exact (proj1 (cdemand_nat_safe D b env_b Hb) _ _ _ Hcd env_a eq_refl) end
           end ]);
      assert (Hc2 : cidx_uses_kinds true false false false false (length env_a) c2_idx = false) by
        (destruct pr2; cbn in E2; try discriminate; inversion E2; subst;
         [ cbn; reflexivity
         | lazymatch goal with Hdv : CoreDerives _ (CNatVal ?ii) _ |- _ =>
             inversion Hdv; subst;
             lazymatch goal with Hcd : CIdxDemand _ ?ii _ |- _ => exact (proj1 (cdemand_nat_safe D b env_b Hb) _ _ _ Hcd env_a eq_refl) end
           end ]);
      apply cty_uses_kinds_subst_pair_0;
      [ exact Hc1 | exact Hc2
      | intros _; eapply ctype_demand_uses_kinds; [exact Hmot_saved | reflexivity | eapply flags_allow_CSigma; [apply cty_alpha_eq_refl | reflexivity | reflexivity]]
      | exact Hm_s ] ].
  - (* CorePromote *)
    cbn; exact (IHCoreDerives env_a eq_refl).
  - (* CoreLetBox *)
    lazymatch goal with
    | Hres : ?res_ty = spec_box_subj_cty ?box_term ?mot,
      Hmot : CTypeDemand (?hd :: _) ?mot ?v_mot |- _ =>
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hmot (hd :: env_a) eq_refl) as Hm_s;
        cbn [length] in Hm_s;
        rewrite Hres; pose proof Hmot as Hmot_saved; destruct box_term; unfold spec_box_subj_cty
    end;
    try (apply cty_uses_kinds_unshift_0; [assumption | exact Hm_s]);
    [ destruct (Nat.eq_dec x0 (length env_a)) as [-> | Hne];
      [ exfalso;
        lazymatch goal with Hdv : CoreDerives _ (CVar _) {| cresult_type := CBox _ _; ccomp_demand := _; ctype_demand_row := _ |} |- _ =>
          inversion Hdv; subst;
          lazymatch goal with Hlk : clookup _ _ = Some ?ee, Heq : ren_cty _ (cannotation ?ee) = CBox _ _ |- _ =>
            unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia;
            inversion Hlk; subst ee; rewrite Hb in Heq; cbn in Heq; discriminate
          end
        end
      | apply cty_uses_kinds_subst_var_0; [exact Hne | exact Hm_s] ]
    | destruct box_term;
      try (apply cty_uses_kinds_unshift_0; [assumption | exact Hm_s]);
      [ destruct (Nat.eq_dec x0 (length env_a)) as [-> | Hne];
        [ apply cty_uses_kinds_subst_var_0_no0;
          [ apply spec_box_body_uses_kinds_0;
            eapply ctype_demand_uses_kinds; [exact Hmot_saved | reflexivity |];
            lazymatch goal with Hdp : CoreDerives _ (CPromote _ (CVar _)) {| cresult_type := CBox _ _; ccomp_demand := _; ctype_demand_row := _ |} |- _ =>
              inversion Hdp; subst;
              lazymatch goal with Hdv : CoreDerives _ (CVar _) _ |- _ =>
                inversion Hdv; subst;
                lazymatch goal with Hlk : clookup _ _ = Some ?ee |- _ =>
                  unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia;
                  inversion Hlk; subst ee;
                  rewrite Hb; unfold flags_allow; cbn; reflexivity
                end
              end
            end
          | apply spec_box_body_uses_kinds_nat; [lia | exact Hm_s] ]
        | apply cty_uses_kinds_subst_var_0; [exact Hne | apply spec_box_body_uses_kinds_nat; [lia | exact Hm_s]] ]
      | lazymatch goal with Hdp : CoreDerives _ (CPromote _ (CNatVal _)) _ |- _ =>
          inversion Hdp; subst;
          lazymatch goal with Hdv : CoreDerives _ (CNatVal ?ii) _ |- _ =>
            inversion Hdv; subst;
            apply cty_uses_kinds_subst_box_nat_0;
            [ lazymatch goal with Hcd : CIdxDemand _ ?ii _ |- _ => exact (proj1 (cdemand_nat_safe D b env_b Hb) _ _ _ Hcd env_a eq_refl) end
            | intros _; eapply ctype_demand_uses_kinds; [exact Hmot_saved | reflexivity | unfold flags_allow; cbn; reflexivity]
            | exact Hm_s ]
          end
        end
      | lazymatch goal with Hdp : CoreDerives _ (CPromote _ (CTypeVal _)) _ |- _ =>
          inversion Hdp; subst;
          lazymatch goal with Hdv : CoreDerives _ (CTypeVal ?tt) _ |- _ =>
            inversion Hdv; subst;
            apply cty_uses_kinds_subst_box_ty_0;
            [ lazymatch goal with Htd : CTypeDemand (env_a ++ b :: env_b) ?tt _ |- _ => exact (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Htd env_a eq_refl) end
            | intros _; eapply ctype_demand_uses_kinds; [exact Hmot_saved | reflexivity | unfold flags_allow; cbn; reflexivity]
            | exact Hm_s ]
          end
        end ] ].
  - (* CoreInl *)
    lazymatch goal with
    | Hrhs : CTypeDemand _ rhs_ty b0 |- _ =>
        pose proof (IHCoreDerives env_a eq_refl) as HA; cbn [cresult_type] in HA;
        cbn; rewrite HA, (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hrhs env_a eq_refl); reflexivity
    end.
  - (* CoreInr *)
    lazymatch goal with
    | Hlhs : CTypeDemand _ ?lhs_ty ?a0 |- _ =>
        pose proof (IHCoreDerives env_a eq_refl) as HB; cbn [cresult_type] in HB;
        cbn; rewrite (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hlhs env_a eq_refl), HB; reflexivity
    end.
  - (* CoreMatchSum *)
    lazymatch goal with
    | Hres : ?res_ty = spec_sum_subj_cty ?scrut ?mot,
      Hsc_t : CoreDerives _ ?scrut {| cresult_type := CSum ?A ?B; ccomp_demand := _; ctype_demand_row := _ |},
      Hmot : CTypeDemand (?hd :: _) ?mot ?v_mot |- _ =>
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hmot (hd :: env_a) eq_refl) as Hm_s;
        cbn [length] in Hm_s;
        rewrite Hres; pose proof Hmot as Hmot_saved; destruct scrut; unfold spec_sum_subj_cty
    end;
    try (apply cty_uses_kinds_unshift_0; [assumption | exact Hm_s]);
    [ destruct (Nat.eq_dec x0 (length env_a)) as [-> | Hne];
      [ exfalso;
        lazymatch goal with Hdv : CoreDerives _ (CVar _) {| cresult_type := CSum _ _; ccomp_demand := _; ctype_demand_row := _ |} |- _ =>
          inversion Hdv; subst;
          lazymatch goal with Hlk : clookup _ _ = Some ?ee, Heq : ren_cty _ (cannotation ?ee) = CSum _ _ |- _ =>
            unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia;
            inversion Hlk; subst ee; rewrite Hb in Heq; cbn in Heq; discriminate
          end
        end
      | apply cty_uses_kinds_subst_var_0; [exact Hne | exact Hm_s] ]
    | destruct (term_as_cidx scrut) as [c_idx |] eqn:Ev;
      try (apply cty_uses_kinds_unshift_0; [assumption | exact Hm_s]);
      lazymatch goal with Hsc : CoreDerives _ (CInl _ _) _ |- _ => inversion Hsc; subst end;
      assert (Hc : cidx_uses_kinds true false false false false (length env_a) c_idx = false) by
        (destruct scrut; cbn in Ev; try discriminate; inversion Ev; subst;
         [ cbn; reflexivity
         | lazymatch goal with Hdv : CoreDerives _ (CNatVal ?ii) _ |- _ =>
             inversion Hdv; subst;
             lazymatch goal with Hcd : CIdxDemand _ ?ii _ |- _ => exact (proj1 (cdemand_nat_safe D b env_b Hb) _ _ _ Hcd env_a eq_refl) end
           end ]);
      apply cty_uses_kinds_subst_sum_0;
      [ exact Hc
      | intros _; eapply ctype_demand_uses_kinds; [exact Hmot_saved | reflexivity | eapply flags_allow_CSum; [apply cty_alpha_eq_refl | reflexivity]]
      | intros _;
        lazymatch goal with
        | _ : CoreDerives _ (CInl _ _) {| cresult_type := CSum ?AA ?BB; ccomp_demand := _; ctype_demand_row := _ |} |- _ =>
            destruct AA eqn:EA;
            [ lazymatch type of Hmot_saved with CTypeDemand (?hd' :: _) _ _ =>
                refine (proj2 (cdemand_case_branch_nat D hd' (env_a ++ b :: env_b) true CNat BB _ _) _ _ _ Hmot_saved [] eq_refl);
                [unfold cty_alpha_eq; reflexivity | reflexivity]
              end
            | apply cty_uses_var_case_branch_nat; assumption .. ]
        end
      | exact Hm_s ]
    | destruct (term_as_cidx scrut) as [c_idx |] eqn:Ev;
      try (apply cty_uses_kinds_unshift_0; [assumption | exact Hm_s]);
      lazymatch goal with Hsc : CoreDerives _ (CInr _ _) _ |- _ => inversion Hsc; subst end;
      assert (Hc : cidx_uses_kinds true false false false false (length env_a) c_idx = false) by
        (destruct scrut; cbn in Ev; try discriminate; inversion Ev; subst;
         [ cbn; reflexivity
         | lazymatch goal with Hdv : CoreDerives _ (CNatVal ?ii) _ |- _ =>
             inversion Hdv; subst;
             lazymatch goal with Hcd : CIdxDemand _ ?ii _ |- _ => exact (proj1 (cdemand_nat_safe D b env_b Hb) _ _ _ Hcd env_a eq_refl) end
           end ]);
      apply cty_uses_kinds_subst_sum_0;
      [ exact Hc
      | intros _; eapply ctype_demand_uses_kinds; [exact Hmot_saved | reflexivity | eapply flags_allow_CSum; [apply cty_alpha_eq_refl | reflexivity]]
      | intros _;
        lazymatch goal with
        | _ : CoreDerives _ (CInr _ _) {| cresult_type := CSum ?AA ?BB; ccomp_demand := _; ctype_demand_row := _ |} |- _ =>
            destruct BB eqn:EB;
            [ lazymatch type of Hmot_saved with CTypeDemand (?hd' :: _) _ _ =>
                refine (proj2 (cdemand_case_branch_nat D hd' (env_a ++ b :: env_b) false AA CNat _ _) _ _ _ Hmot_saved [] eq_refl);
                [unfold cty_alpha_eq; reflexivity | reflexivity]
              end
            | apply cty_uses_var_case_branch_nat; assumption .. ]
        end
      | exact Hm_s ] ].
  - (* CoreIf *)
    cbn [cresult_type] in IHCoreDerives2; exact (IHCoreDerives2 env_a eq_refl).
  - (* CoreRecordMk *)
    cbn. clear IHCoreDerives.
    lazymatch goal with
    | Hrec : CRecordElemDerives _ ?fs _ _ |- _ =>
        assert (Hgo : forall env0 fs0 u0 v0, CRecordElemDerives env0 fs0 u0 v0 ->
          env0 = env_a ++ b :: env_b ->
          (fix go_fs (fs1 : list (nat * grade D * cty D)) : bool :=
             match fs1 with
             | [] => false
             | (_, _, ft) :: rest =>
                 cty_uses_kinds true false false false false false false (length env_a) ft || go_fs rest
             end) (map (fun '(fn, fg, ft, _) => (fn, fg, ft)) fs0) = false);
        [ intros env0 fs0 u0 v0 H0; induction H0; intro H0env; subst; cbn;
          [ reflexivity
          | lazymatch goal with Htd : CTypeDemand _ _ _ |- _ =>
              rewrite (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Htd env_a eq_refl), (IHCRecordElemDerives eq_refl); reflexivity
            end ]
        | exact (Hgo _ _ _ _ Hrec eq_refl) ]
    end.
  - (* CoreMatchRecord *)
    lazymatch goal with
    | Hmot : CTypeDemand _ ?mot _ |- cty_uses_kinds _ _ _ _ _ _ _ _ ?mot = false =>
        exact (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hmot env_a eq_refl)
    end.
  - (* CoreSubgrade *)
    lazymatch goal with
    | Hvt : CTypeDemand _ ?target _ |- cty_uses_kinds _ _ _ _ _ _ _ _ ?target = false =>
        exact (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hvt env_a eq_refl)
    end.
  - (* CoreFix *)
    lazymatch goal with
    | Hres : ?res_ty = spec_fix_subj_cty ?scrut ?mot,
      Hmot : CTypeDemand (?hd :: _) ?mot ?v_mot,
      Hdep : match term_as_cidx ?scrut with Some _ => True | None => cty_uses_var 0 ?mot = false end |- _ =>
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hmot (hd :: env_a) eq_refl) as Hm_s;
        cbn [length] in Hm_s;
        rewrite Hres; unfold spec_fix_subj_cty;
        destruct (term_as_cidx scrut) as [c_idx |] eqn:Es;
        [ assert (Hc : cidx_uses_kinds true false false false false (length env_a) c_idx = false) by
            (destruct scrut; cbn in Es; try discriminate; inversion Es; subst;
             [ cbn; reflexivity
             | lazymatch goal with Hdv : CoreDerives _ (CNatVal ?ii) _ |- _ =>
                 inversion Hdv; subst;
                 lazymatch goal with Hcd : CIdxDemand _ ?ii _ |- _ => exact (proj1 (cdemand_nat_safe D b env_b Hb) _ _ _ Hcd env_a eq_refl) end
               end ]);
          apply cty_uses_kinds_subst_cidx_0;
          [ exact Hc
          | intros _; eapply ctype_demand_uses_kinds; [exact Hmot | reflexivity | unfold flags_allow; cbn; reflexivity]
          | exact Hm_s ]
        | apply cty_uses_kinds_unshift_0; [exact Hdep | exact Hm_s] ]
    end.
Qed.
Definition spec_box_body_uses_kinds := spec_box_body_uses_kinds_nat.

Lemma cdemand_box_nat_safe : forall (D : JoinDomain) (q : grade D) (env : cenv D) e0 T d,
  cannotation e0 = CBox q CNat ->
  CTypeDemand (e0 :: env) T d ->
  cty_uses_kinds false false false true false false false 0 T = false.
Proof.
  intros D q env e0 T d He0 HT_orig.
  assert (Hidx : forall env1 i d0, CIdxDemand env1 i d0 ->
    forall env_p, env1 = env_p ++ [e0] ++ env ->
      cidx_uses_kinds false true false false false (length env_p) i = false).
  { intros env1 i d0 H. induction H; intros env_p Henv; try rewrite Henv in *; cbn; try reflexivity;
      try (rewrite (IHCIdxDemand1 _ eq_refl), (IHCIdxDemand2 _ eq_refl); reflexivity);
      try (apply (IHCIdxDemand _ eq_refl)).
    - destruct (Nat.eq_dec x (length env_p)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
      inversion H; subst e. unfold cty_alpha_eq in H0; rewrite He0 in H0; cbn in H0; discriminate.
    - destruct (Nat.eq_dec p (length env_p)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
      inversion H; subst e. unfold cty_alpha_eq in H0; rewrite He0 in H0; cbn in H0; discriminate.
    - destruct (Nat.eq_dec p (length env_p)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
      inversion H; subst e. unfold cty_alpha_eq in H0; rewrite He0 in H0; cbn in H0; discriminate.
    - destruct (Nat.eq_dec s (length env_p)) as [-> | Hne].
      + unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
        inversion H; subst e. unfold cty_alpha_eq in H0; rewrite He0, erase_hints_ren in H0; cbn in H0; discriminate.
      + apply Nat.eqb_neq in Hne. rewrite Hne.
        pose proof (IHCIdxDemand1 ({| cbinder := 0; cannotation := A; ctype_uses := vec_zero (length (env_p ++ [e0] ++ env)) |} :: env_p) eq_refl) as Hl1.
        pose proof (IHCIdxDemand2 ({| cbinder := 0; cannotation := B; ctype_uses := vec_zero (length (env_p ++ [e0] ++ env)) |} :: env_p) eq_refl) as Hr1.
        cbn [length] in Hl1, Hr1. rewrite Hl1, Hr1. reflexivity. }
  assert (Hgen : forall env1 T1 d1, CTypeDemand env1 T1 d1 ->
    forall env_p, env1 = env_p ++ [e0] ++ env ->
      cty_uses_kinds false false false true false false false (length env_p) T1 = false).
  { intros env1 T1 d1 HT.
    induction HT using CTypeDemand_ind_mut with
      (P := fun env1 T1 d1 _ => forall env_p, env1 = env_p ++ [e0] ++ env ->
        cty_uses_kinds false false false true false false false (length env_p) T1 = false)
      (P0 := fun env1 fs df _ => forall env_p, env1 = env_p ++ [e0] ++ env ->
        Forall (fun '(_, _, ft) => cty_uses_kinds false false false true false false false (length env_p) ft = false) fs)
      (P1 := fun env1 ls dl _ => forall env_p, env1 = env_p ++ [e0] ++ env ->
        Forall (fun i => cidx_uses_kinds false true false false false (length env_p) i = false) ls);
      intros env_p Henv; try rewrite Henv in *; cbn; try reflexivity;
      try (apply IHHT; reflexivity);
      try (rewrite (IHHT1 _ eq_refl), (IHHT2 _ eq_refl); reflexivity);
      try apply Forall_nil.
    - rewrite (IHHT _ eq_refl), (Hidx _ _ _ c _ eq_refl). reflexivity.
    - destruct (Nat.eq_dec x (length env_p)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      lazymatch goal with
      | Hlk : clookup _ _ = Some _, Ha : cty_alpha_eq _ _ |- _ =>
          unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia;
          inversion Hlk; subst; unfold cty_alpha_eq in Ha; rewrite He0 in Ha; try rewrite erase_hints_ren in Ha; cbn in Ha; discriminate
      end.
    - destruct (Nat.eq_dec b (length env_p)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      lazymatch goal with
      | Hlk : clookup _ _ = Some _, Ha : cty_alpha_eq _ _ |- _ =>
          unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia;
          inversion Hlk; subst; unfold cty_alpha_eq in Ha; rewrite He0 in Ha; try rewrite erase_hints_ren in Ha; cbn in Ha; discriminate
      end.
    - rewrite (IHHT1 _ eq_refl).
      exact (IHHT2 (_ :: env_p) eq_refl).
    - rewrite (IHHT1 _ eq_refl).
      exact (IHHT2 (_ :: env_p) eq_refl).
    - pose proof (IHHT _ eq_refl) as Hf. clear - Hf. induction fields as [| [[? ?] ?] ? IH]; cbn; inversion Hf; subst; [reflexivity | rewrite H1, (IH H2); reflexivity].
    - pose proof (IHHT _ eq_refl) as Hl. clear - Hl. induction indices as [| ? ? IH]; cbn; inversion Hl; subst; [reflexivity | rewrite H1, (IH H2); reflexivity].
    - apply Forall_cons; [exact (IHHT _ eq_refl) | exact (IHHT0 _ eq_refl)].
    - apply Forall_cons; [exact (Hidx _ _ _ c _ eq_refl) | exact (IHHT _ eq_refl)]. }
  exact (Hgen (e0 :: env) T d HT_orig [] eq_refl).
Qed.

Lemma cdemand_not_nat_idx0_safe : forall (D : JoinDomain) (env : cenv D) e0 T d,
  erase_hints (cannotation e0) <> CNat ->
  CTypeDemand (e0 :: env) T d ->
  cty_uses_kinds false true true true true true true 0 T = false.
Proof.
  intros D env e0 T d Hnn HT_orig.
  assert (Hidx : forall env1 i d0, CIdxDemand env1 i d0 ->
    forall env_p, env1 = env_p ++ [e0] ++ env ->
      cidx_uses_kinds false true true true true (length env_p) i = false).
  { intros env1 i d0 H. induction H; intros env_p Henv; try rewrite Henv in *; cbn; try reflexivity;
      try (rewrite (IHCIdxDemand1 _ eq_refl), (IHCIdxDemand2 _ eq_refl); reflexivity);
      try (apply (IHCIdxDemand _ eq_refl)).
    - destruct (Nat.eq_dec x (length env_p)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
      inversion H; subst e. unfold cty_alpha_eq in H0. cbn in H0. contradiction.
    - pose proof (IHCIdxDemand1 ({| cbinder := 0; cannotation := A; ctype_uses := vec_zero (length (env_p ++ [e0] ++ env)) |} :: env_p) eq_refl) as Hl1.
      pose proof (IHCIdxDemand2 ({| cbinder := 0; cannotation := B; ctype_uses := vec_zero (length (env_p ++ [e0] ++ env)) |} :: env_p) eq_refl) as Hr1.
      cbn [length] in Hl1, Hr1. rewrite Hl1, Hr1. reflexivity. }
  assert (Hgen : forall env1 T1 d1, CTypeDemand env1 T1 d1 ->
    forall env_p, env1 = env_p ++ [e0] ++ env ->
      cty_uses_kinds false true true true true true true (length env_p) T1 = false).
  { intros env1 T1 d1 HT.
    induction HT using CTypeDemand_ind_mut with
      (P := fun env1 T1 d1 _ => forall env_p, env1 = env_p ++ [e0] ++ env ->
        cty_uses_kinds false true true true true true true (length env_p) T1 = false)
      (P0 := fun env1 fs df _ => forall env_p, env1 = env_p ++ [e0] ++ env ->
        Forall (fun '(_, _, ft) => cty_uses_kinds false true true true true true true (length env_p) ft = false) fs)
      (P1 := fun env1 ls dl _ => forall env_p, env1 = env_p ++ [e0] ++ env ->
        Forall (fun i => cidx_uses_kinds false true true true true (length env_p) i = false) ls);
      intros env_p Henv; try rewrite Henv in *; cbn; try reflexivity;
      try (apply IHHT; reflexivity);
      try (rewrite (IHHT1 _ eq_refl), (IHHT2 _ eq_refl); reflexivity);
      try apply Forall_nil.
    - rewrite (IHHT _ eq_refl), (Hidx _ _ _ c _ eq_refl). reflexivity.
    - rewrite (IHHT1 _ eq_refl). exact (IHHT2 (_ :: env_p) eq_refl).
    - rewrite (IHHT1 _ eq_refl). exact (IHHT2 (_ :: env_p) eq_refl).
    - pose proof (IHHT _ eq_refl) as Hf. clear - Hf. induction fields as [| [[? ?] ?] ? IH]; cbn; inversion Hf; subst; [reflexivity | rewrite H1, (IH H2); reflexivity].
    - pose proof (IHHT _ eq_refl) as Hl. clear - Hl. induction indices as [| ? ? IH]; cbn; inversion Hl; subst; [reflexivity | rewrite H1, (IH H2); reflexivity].
    - apply Forall_cons; [exact (IHHT _ eq_refl) | exact (IHHT0 _ eq_refl)].
    - apply Forall_cons; [exact (Hidx _ _ _ c _ eq_refl) | exact (IHHT _ eq_refl)]. }
  exact (Hgen (e0 :: env) T d HT_orig [] eq_refl).
Qed.

Lemma cdemand_sum_nat_safe : forall (D : JoinDomain) (A B : cty D) (env : cenv D) e0 T d,
  cannotation e0 = CSum A B ->
  (A = CNat \/ B = CNat) ->
  CTypeDemand (e0 :: env) T d ->
  cty_uses_kinds false false false false false false true 0 T = false.
Proof.
  intros D A B env e0 T d He0 _ HT_orig.
  assert (Hidx : forall env1 i d0, CIdxDemand env1 i d0 ->
    forall env_p, env1 = env_p ++ [e0] ++ env ->
      cidx_uses_kinds false false false false true (length env_p) i = false).
  { intros env1 i d0 H. induction H; intros env_p Henv; try rewrite Henv in *; cbn; try reflexivity;
      try (rewrite (IHCIdxDemand1 _ eq_refl), (IHCIdxDemand2 _ eq_refl); reflexivity);
      try (apply (IHCIdxDemand _ eq_refl)).
    - destruct (Nat.eq_dec x (length env_p)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
      inversion H; subst e. unfold cty_alpha_eq in H0; rewrite He0 in H0; cbn in H0; discriminate.
    - destruct (Nat.eq_dec b (length env_p)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
      inversion H; subst e. unfold cty_alpha_eq in H0; rewrite He0 in H0; cbn in H0; discriminate.
    - destruct (Nat.eq_dec p (length env_p)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
      inversion H; subst e. unfold cty_alpha_eq in H0; rewrite He0 in H0; cbn in H0; discriminate.
    - destruct (Nat.eq_dec p (length env_p)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      unfold clookup in H. rewrite nth_error_app2, Nat.sub_diag in H by lia.
      inversion H; subst e. unfold cty_alpha_eq in H0; rewrite He0 in H0; cbn in H0; discriminate.
    - pose proof (IHCIdxDemand1 ({| cbinder := 0; cannotation := A0; ctype_uses := vec_zero (length (env_p ++ [e0] ++ env)) |} :: env_p) eq_refl) as Hl1.
      pose proof (IHCIdxDemand2 ({| cbinder := 0; cannotation := B0; ctype_uses := vec_zero (length (env_p ++ [e0] ++ env)) |} :: env_p) eq_refl) as Hr1.
      cbn [length] in Hl1, Hr1. rewrite Hl1, Hr1. reflexivity. }
  assert (Hgen : forall env1 T1 d1, CTypeDemand env1 T1 d1 ->
    forall env_p, env1 = env_p ++ [e0] ++ env ->
      cty_uses_kinds false false false false false false true (length env_p) T1 = false).
  { intros env1 T1 d1 HT.
    induction HT using CTypeDemand_ind_mut with
      (P := fun env1 T1 d1 _ => forall env_p, env1 = env_p ++ [e0] ++ env ->
        cty_uses_kinds false false false false false false true (length env_p) T1 = false)
      (P0 := fun env1 fs df _ => forall env_p, env1 = env_p ++ [e0] ++ env ->
        Forall (fun '(_, _, ft) => cty_uses_kinds false false false false false false true (length env_p) ft = false) fs)
      (P1 := fun env1 ls dl _ => forall env_p, env1 = env_p ++ [e0] ++ env ->
        Forall (fun i => cidx_uses_kinds false false false false true (length env_p) i = false) ls);
      intros env_p Henv; try rewrite Henv in *; cbn; try reflexivity;
      try (apply IHHT; reflexivity);
      try (rewrite (IHHT1 _ eq_refl), (IHHT2 _ eq_refl); reflexivity);
      try apply Forall_nil.
    - rewrite (IHHT _ eq_refl), (Hidx _ _ _ c _ eq_refl). reflexivity.
    - destruct (Nat.eq_dec x (length env_p)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      lazymatch goal with
      | Hlk : clookup _ _ = Some _, Ha : cty_alpha_eq _ _ |- _ =>
          unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia;
          inversion Hlk; subst; unfold cty_alpha_eq in Ha; rewrite He0 in Ha; try rewrite erase_hints_ren in Ha; cbn in Ha; discriminate
      end.
    - destruct (Nat.eq_dec b (length env_p)) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
      lazymatch goal with
      | Hlk : clookup _ _ = Some _, Ha : cty_alpha_eq _ _ |- _ =>
          unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia;
          inversion Hlk; subst; unfold cty_alpha_eq in Ha; rewrite He0 in Ha; try rewrite erase_hints_ren in Ha; cbn in Ha; discriminate
      end.
    - rewrite (IHHT1 _ eq_refl).
      exact (IHHT2 (_ :: env_p) eq_refl).
    - rewrite (IHHT1 _ eq_refl).
      exact (IHHT2 (_ :: env_p) eq_refl).
    - pose proof (IHHT _ eq_refl) as Hf. clear - Hf. induction fields as [| [[? ?] ?] ? IH]; cbn; inversion Hf; subst; [reflexivity | rewrite H1, (IH H2); reflexivity].
    - pose proof (IHHT _ eq_refl) as Hl. clear - Hl. induction indices as [| ? ? IH]; cbn; inversion Hl; subst; [reflexivity | rewrite H1, (IH H2); reflexivity].
    - apply Forall_cons; [exact (IHHT _ eq_refl) | exact (IHHT0 _ eq_refl)].
    - apply Forall_cons; [exact (Hidx _ _ _ c _ eq_refl) | exact (IHHT _ eq_refl)]. }
  exact (Hgen (e0 :: env) T d HT_orig [] eq_refl).
Qed.


Lemma vec_subst_skipn_prefix : forall (D : JoinDomain) p k z (v : list (grade D)),
  p <= k ->
  vec_subst (k - p) z (skipn p v) = skipn p (vec_subst k z v).
Proof.
  intros D p. induction p as [| p IH]; intros k z [| a v] Hpk; cbn.
  - rewrite Nat.sub_0_r. destruct k; reflexivity.
  - rewrite Nat.sub_0_r. reflexivity.
  - destruct k; cbn; [lia | destruct (k - p); reflexivity].
  - destruct k as [| k']; [lia |]. cbn. apply IH; lia.
Qed.

Lemma vec_subst_firstn_prefix : forall (D : JoinDomain) p k z (v : list (grade D)),
  p <= k ->
  firstn p (vec_subst k z v) = firstn p v.
Proof.
  intros D p. induction p as [| p IH]; intros k z v Hpk; [reflexivity |].
  destruct k as [| k'], v as [| a v]; cbn; try lia; try reflexivity.
  f_equal; apply IH; lia.
Qed.

Lemma branch_rel_vec_allows : forall (D : JoinDomain) (u v : list (grade D)),
  branch_rel u v -> vec_allows u v.
Proof.
  intros D u v H. unfold branch_rel in H. destruct (grade_join D); [exact H | subst; apply vec_allows_refl].
Qed.

Lemma branch_rel_allows_trans : forall (D : JoinDomain) (u v w : list (grade D)),
  branch_rel u v -> vec_allows v w -> vec_allows u w.
Proof.
  intros D u v w H1 H2. eapply vec_allows_trans; [apply branch_rel_vec_allows; exact H1 | exact H2].
Qed.

Lemma CTypeDemand_CNat_inv : forall (D : JoinDomain) (env : cenv D) d,
  CTypeDemand env CNat d -> d = vec_zero (length env).
Proof.
  intros D env d H. inversion H; reflexivity.
Qed.

Lemma vec_allows_zero_branch_rel : forall (D : JoinDomain) n (u : list (grade D)),
  (grade_join D = None -> forall (g : grade D), allows zero g -> g = zero) ->
  vec_allows (vec_zero n) u ->
  branch_rel (vec_zero n) u.
Proof.
  intros D n u Hz H. unfold branch_rel. destruct (grade_join D) eqn:Hj; [exact H |].
  pose proof (Hz eq_refl) as Hz0. clear Hz Hj.
  induction n as [| n IH] in u, H |- *; destruct u; inversion H; subst; cbn; [reflexivity |].
  f_equal; [symmetry; apply Hz0; assumption | apply IH; assumption].
Qed.

Lemma cty_alpha_eq_CPi_inv : forall (D : JoinDomain) (T : cty D) x s r dom cod,
  cty_alpha_eq T (CPi x s r dom cod) ->
  exists x0 dom0 cod0, T = CPi x0 s r dom0 cod0 /\ cty_alpha_eq dom0 dom /\ cty_alpha_eq cod0 cod.
Proof.
  intros D T x s r dom cod H. unfold cty_alpha_eq in H.
  destruct T; cbn in H; try discriminate.
  inversion H; subst. eexists _, _, _; split; [reflexivity | split; assumption].
Qed.

Lemma cty_alpha_eq_CSigma_inv : forall (D : JoinDomain) (T : cty D) x r A B,
  cty_alpha_eq T (CSigma x r A B) ->
  exists x0 A0 B0, T = CSigma x0 r A0 B0 /\ cty_alpha_eq A0 A /\ cty_alpha_eq B0 B.
Proof.
  intros D T x r A B H. unfold cty_alpha_eq in H.
  destruct T; cbn in H; try discriminate.
  inversion H; subst. eexists _, _, _; split; [reflexivity | split; assumption].
Qed.

Lemma cty_alpha_eq_CBox_inv : forall (D : JoinDomain) (T : cty D) q A,
  cty_alpha_eq T (CBox q A) ->
  exists A0, T = CBox q A0 /\ cty_alpha_eq A0 A.
Proof.
  intros D T q A H. unfold cty_alpha_eq in H.
  destruct T; cbn in H; try discriminate.
  inversion H; subst. exists T. split; [reflexivity | assumption].
Qed.

Lemma cty_alpha_eq_CSum_inv : forall (D : JoinDomain) (T : cty D) A B,
  cty_alpha_eq T (CSum A B) ->
  exists A0 B0, T = CSum A0 B0 /\ cty_alpha_eq A0 A /\ cty_alpha_eq B0 B.
Proof.
  intros D T A B H. unfold cty_alpha_eq in H.
  destruct T; cbn in H; try discriminate.
  inversion H; subst. exists T1, T2. split; [reflexivity | split; assumption].
Qed.

Lemma cty_alpha_eq_CRecord_inv : forall (D : JoinDomain) (T : cty D) id fs,
  cty_alpha_eq T (CRecord id fs) ->
  exists fs0, T = CRecord id fs0 /\
    Forall2 (fun '(n1, g1, t1) '(n2, g2, t2) => n1 = n2 /\ g1 = g2 /\ cty_alpha_eq t1 t2) fs0 fs.
Proof.
  intros D T id fs H. unfold cty_alpha_eq in H.
  destruct T; cbn in H; try discriminate.
  inversion H; subst. exists fields. split; [reflexivity |].
  clear H. revert fields H2. induction fs as [| [[fn fg] ft] rest IH]; intros [| [[fn0 fg0] ft0] rest0] H2; cbn in *; try discriminate.
  - apply Forall2_nil.
  - inversion H2; subst. apply Forall2_cons; [split; [reflexivity | split; [reflexivity | assumption]] | apply IH; assumption].
Qed.

Lemma cty_alpha_eq_CNat_inv : forall (D : JoinDomain) (T : cty D),
  cty_alpha_eq T CNat -> T = CNat.
Proof.
  intros D T H. unfold cty_alpha_eq in H. destruct T; cbn in H; try discriminate; reflexivity.
Qed.

Lemma cty_alpha_eq_CUniv_inv : forall (D : JoinDomain) (T : cty D) lvl,
  cty_alpha_eq T (CUniv lvl) -> T = CUniv lvl.
Proof.
  intros D T lvl H. unfold cty_alpha_eq in H. destruct T; cbn in H; try discriminate; inversion H; reflexivity.
Qed.

Lemma cty_alpha_eq_CBool_inv : forall (D : JoinDomain) (T : cty D),
  cty_alpha_eq T CBool -> T = CBool.
Proof.
  intros D T H. unfold cty_alpha_eq in H. destruct T; cbn in H; try discriminate; reflexivity.
Qed.

Lemma subst_cidx_in_cty_unshift_0 : forall (D : JoinDomain) (T : cty D) val k,
  cty_uses_var 0 T = false ->
  cty_uses_kinds true false false false false false false (S k) T = false ->
  subst_cidx_in_cty k val (unshift_cty 0 T) =
  unshift_cty 0 (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) T).
Proof.
  intros D T val k Hnf HT.
  unfold unshift_cty.
  change (ren_cty (Nat.iter 0 ren_shift (fun i => match i with 0 => 0 | S i' => i' end)) T) with (ren_cty (r_var 0 0) T).
  rewrite (ren_cty_r_var_no_use D T 0 0 (S k) Hnf).
  change (ren_cty (r_var 0 (S k)) T) with (subst_var_in_cty 0 (S k) T).
  rewrite (subst_cidx_ren_var_comm D T val (S k) k ltac:(lia) HT).
  destruct (Nat.ltb_spec (S k) k); [lia |].
  replace (S k - 1) with k by lia.
  unfold subst_var_in_cty.
  change (Nat.iter 0 ren_shift (fun i => match i with 0 => k | S i' => i' end)) with (r_var 0 k).
  change (Nat.iter 0 ren_shift (fun i => match i with 0 => 0 | S i' => i' end)) with (r_var 0 0).
  apply ren_cty_r_var_no_use.
  apply cty_uses_var_subst_cidx_0; [lia | exact HT | apply lift_cidx_uses_var_0 | exact Hnf].
Qed.

Lemma cty_uses_kinds_lift_inv : forall (D : JoinDomain) (T : cty D) k,
  cty_uses_kinds true false false false false false false (S k) (lift_cty 0 1 T) = false ->
  cty_uses_kinds true false false false false false false k T = false.
Proof.
  intros D T.
  assert (Hgen : forall (T0 : cty D) c k,
    cty_uses_kinds true false false false false false false (S (c + k)) (lift_cty c 1 T0) = false ->
    cty_uses_kinds true false false false false false false (c + k) T0 = false).
  { assert (Hci : forall (i : cidx D) c0 k0,
      cidx_uses_kinds true false false false false (S (c0 + k0)) (lift_cidx c0 1 i) = false ->
      cidx_uses_kinds true false false false false (c0 + k0) i = false).
    { induction i; intros c0 k0 Hi; cbn in *; try reflexivity;
        try solve [apply orb_false_iff in Hi as [Ha Hb]; rewrite (IHi1 c0 k0 Ha), (IHi2 c0 k0 Hb); reflexivity];
        try solve [apply (IHi c0 k0 Hi)];
        try solve [unfold ren_lift in Hi; destruct (b <? c0) eqn:Eb; [apply Nat.ltb_lt in Eb | apply Nat.ltb_ge in Eb]; apply Nat.eqb_neq in Hi; apply Nat.eqb_neq; lia];
        try solve [unfold ren_lift in Hi; destruct (p <? c0) eqn:Ep; [apply Nat.ltb_lt in Ep | apply Nat.ltb_ge in Ep]; apply Nat.eqb_neq in Hi; apply Nat.eqb_neq; lia].
      apply orb_false_iff in Hi as [H12 H3]; apply orb_false_iff in H12 as [Ha Hb].
      unfold ren_lift in Ha. assert (Hs : (s =? c0 + k0) = false) by (destruct (s <? c0) eqn:Es; [apply Nat.ltb_lt in Es | apply Nat.ltb_ge in Es]; apply Nat.eqb_neq in Ha; apply Nat.eqb_neq; lia).
      assert (Hs1 : ren_cidx (ren_shift (ren_lift c0 1)) i1 = lift_cidx (S c0) 1 i1)
        by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn [ren_shift];
            [destruct (0 <? S c0) eqn:E; [apply Nat.ltb_lt in E | apply Nat.ltb_ge in E]; lia
            | destruct (y <? c0) eqn:E1, (S y <? S c0) eqn:E2; [apply Nat.ltb_lt in E1, E2 | apply Nat.ltb_lt in E1; apply Nat.ltb_ge in E2 | apply Nat.ltb_ge in E1; apply Nat.ltb_lt in E2 | apply Nat.ltb_ge in E1, E2]; lia]).
      assert (Hs2 : ren_cidx (ren_shift (ren_lift c0 1)) i2 = lift_cidx (S c0) 1 i2)
        by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn [ren_shift];
            [destruct (0 <? S c0) eqn:E; [apply Nat.ltb_lt in E | apply Nat.ltb_ge in E]; lia
            | destruct (y <? c0) eqn:E1, (S y <? S c0) eqn:E2; [apply Nat.ltb_lt in E1, E2 | apply Nat.ltb_lt in E1; apply Nat.ltb_ge in E2 | apply Nat.ltb_ge in E1; apply Nat.ltb_lt in E2 | apply Nat.ltb_ge in E1, E2]; lia]).
      rewrite Hs1 in Hb; rewrite Hs2 in H3. replace (S (S (c0 + k0))) with (S (S c0 + k0)) in Hb, H3 by lia.
      replace (S (c0 + k0)) with (S c0 + k0) by lia.
      rewrite Hs, (IHi1 (S c0) k0 Hb), (IHi2 (S c0) k0 H3); reflexivity. }
    induction T0 using cty_ind_nested; intros c k Hu; cbn in *; try reflexivity;
      try solve [apply (IHT0 c k Hu)];
      try solve [apply orb_false_iff in Hu as [H1 H2]; rewrite (IHT0_1 c k H1), (IHT0_2 c k H2); reflexivity].
    - apply orb_false_iff in Hu as [H1 H2].
      change (ren_cidx (ren_lift c 1) len) with (lift_cidx c 1 len) in H2.
      rewrite (IHT0 c k H1), (Hci _ _ _ H2). reflexivity.
    - unfold ren_lift in Hu. destruct (x <? c) eqn:Ex; [apply Nat.ltb_lt in Ex | apply Nat.ltb_ge in Ex]; apply Nat.eqb_neq in Hu; apply Nat.eqb_neq; lia.
    - unfold ren_lift in Hu. destruct (b <? c) eqn:Eb; [apply Nat.ltb_lt in Eb | apply Nat.ltb_ge in Eb]; apply Nat.eqb_neq in Hu; apply Nat.eqb_neq; lia.
    - apply orb_false_iff in Hu as [H1 H2].
      assert (Hs : ren_cty (ren_shift (ren_lift c 1)) T0_2 = lift_cty (S c) 1 T0_2)
        by (unfold lift_cty; apply ren_cty_ext; intros [| y]; unfold ren_lift; cbn [ren_shift];
            [destruct (0 <? S c) eqn:E; [apply Nat.ltb_lt in E | apply Nat.ltb_ge in E]; lia
            | destruct (y <? c) eqn:E1, (S y <? S c) eqn:E2; [apply Nat.ltb_lt in E1, E2 | apply Nat.ltb_lt in E1; apply Nat.ltb_ge in E2 | apply Nat.ltb_ge in E1; apply Nat.ltb_lt in E2 | apply Nat.ltb_ge in E1, E2]; lia]).
      rewrite Hs in H2. replace (S (S (c + k))) with (S (S c + k)) in H2 by lia.
      replace (S (c + k)) with (S c + k) by lia.
      rewrite (IHT0_1 c k H1), (IHT0_2 (S c) k H2). reflexivity.
    - apply orb_false_iff in Hu as [H1 H2].
      assert (Hs : ren_cty (ren_shift (ren_lift c 1)) T0_2 = lift_cty (S c) 1 T0_2)
        by (unfold lift_cty; apply ren_cty_ext; intros [| y]; unfold ren_lift; cbn [ren_shift];
            [destruct (0 <? S c) eqn:E; [apply Nat.ltb_lt in E | apply Nat.ltb_ge in E]; lia
            | destruct (y <? c) eqn:E1, (S y <? S c) eqn:E2; [apply Nat.ltb_lt in E1, E2 | apply Nat.ltb_lt in E1; apply Nat.ltb_ge in E2 | apply Nat.ltb_ge in E1; apply Nat.ltb_lt in E2 | apply Nat.ltb_ge in E1, E2]; lia]).
      rewrite Hs in H2. replace (S (S (c + k))) with (S (S c + k)) in H2 by lia.
      replace (S (c + k)) with (S c + k) by lia.
      rewrite (IHT0_1 c k H1), (IHT0_2 (S c) k H2). reflexivity.
    - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
      inversion H; subst; cbn in H2. apply orb_false_iff in Hu as [H1 Hr]. rewrite (H2 c k H1), (IHf H3 Hr). reflexivity.
    - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
      apply orb_false_iff in Hu as [H1 Hr].
      change (ren_cidx (ren_lift c 1) idx) with (lift_cidx c 1 idx) in H1.
      rewrite (Hci _ _ _ H1), (IH Hr). reflexivity. }
  intros k H. exact (Hgen T 0 k H).
Qed.

Lemma subst_cidx_in_cty_lift_n_comm : forall (D : JoinDomain) n k (T : cty D) val,
  cty_uses_kinds true false false false false false false k T = false ->
  subst_cidx_in_cty (n + k) (lift_cidx 0 n val) (lift_cty 0 n T) =
  lift_cty 0 n (subst_cidx_in_cty k val T).
Proof.
  intros D n. induction n as [| n IH]; intros k T val Hk; cbn.
  - rewrite lift_cidx_0_0, !lift_cty_0_0; reflexivity.
  - rewrite <- lift_cty_add with (a := 1) (b := n).
    rewrite <- lift_cidx_add with (a := 1) (b := n).
    assert (Hn : cty_uses_kinds true false false false false false false (n + k) (lift_cty 0 n T) = false).
    { replace (lift_cty 0 n T) with (ren_cty (plus n) T)
        by (unfold lift_cty; apply ren_cty_ext; intro y; unfold ren_lift; destruct (y <? 0) eqn:E; nat_bool_hyps; lia).
      apply cty_uses_kinds_ren_plus; exact Hk. }
    replace (S n + k) with (S (n + k)) by lia.
    rewrite (subst_cidx_in_cty_lift_1_comm_gen D (lift_cty 0 n T) (lift_cidx 0 n val) 0 (n + k) ltac:(lia) Hn).
    rewrite (IH k T val Hk), lift_cty_add. reflexivity.
Qed.

Lemma cty_uses_kinds_lift_n_false : forall (D : JoinDomain) (T : cty D) n k,
  cty_uses_kinds true false false false false false false k T = false ->
  cty_uses_kinds true false false false false false false (n + k) (lift_cty 0 n T) = false.
Proof.
  intros D T n k H.
  replace (lift_cty 0 n T) with (ren_cty (plus n) T)
    by (unfold lift_cty; apply ren_cty_ext; intro y; unfold ren_lift; destruct (y <? 0) eqn:E; nat_bool_hyps; lia).
  apply cty_uses_kinds_ren_plus; exact H.
Qed.

Lemma branch_rel_firstn : forall (D : JoinDomain) n (u v : list (grade D)),
  branch_rel u v -> branch_rel (firstn n u) (firstn n v).
Proof.
  intros D n. induction n as [| n IH]; intros [| a u] [| b v] H; cbn in *; try apply branch_rel_refl;
    unfold branch_rel in *; destruct (grade_join D) eqn:Hj; try discriminate; try congruence;
    try solve [inversion H].
  inversion H as [| ? ? ? ? Ha Hrest]; subst; constructor; [assumption | apply (IH u v); exact Hrest].
Qed.

Lemma branch_rel_skipn : forall (D : JoinDomain) n (u v : list (grade D)),
  branch_rel u v -> branch_rel (skipn n u) (skipn n v).
Proof.
  intros D n. induction n as [| n IH]; intros [| a u] [| b v] H; cbn in *; try exact H;
    try apply branch_rel_refl; unfold branch_rel in *; destruct (grade_join D) eqn:Hj;
    try discriminate; try congruence; try solve [inversion H].
  inversion H as [| ? ? ? ? Ha Hrest]; subst; apply (IH u v); exact Hrest.
Qed.

Lemma vec_is_zero_iff : forall (D : JoinDomain) (u : list (grade D)),
  vec_is_zero u = true <-> u = vec_zero (length u).
Proof.
  intros D u. induction u as [| a u [IH1 IH2]]; cbn; [split; reflexivity |].
  split; intro H.
  - apply andb_true_iff in H as [Ha Hu]. destruct (grade_eqb_spec D a zero); [| discriminate].
    subst a; f_equal; apply IH1; exact Hu.
  - inversion H as [[H1 H2]]. destruct (grade_eqb_spec D zero zero); [| contradiction].
    apply andb_true_iff; split; [reflexivity | rewrite <- H2; apply IH2; exact H2].
Qed.

Lemma branch_rel_vec_is_zero : forall (D : JoinDomain),
  ErasureDomain D ->
  forall n (u : list (grade D)),
  branch_rel u (vec_zero n) ->
  vec_is_zero u = true.
Proof.
  intros D ED n u H. unfold branch_rel in H. destruct (grade_join D).
  - pose proof (vec_allows_length D u (vec_zero n) H) as Hlen.
    unfold vec_zero in Hlen; rewrite repeat_length in Hlen; subst n.
    rewrite (vec_allows_zero_eq D ED u H). apply vec_is_zero_iff; unfold vec_zero; rewrite repeat_length; reflexivity.
  - subst u. apply vec_is_zero_iff; unfold vec_zero; rewrite repeat_length; reflexivity.
Qed.

Lemma cenv_demand_rel_trans : forall (D : JoinDomain) (env1 env2 env3 : cenv D),
  cenv_demand_rel env1 env2 ->
  cenv_demand_rel env2 env3 ->
  cenv_demand_rel env1 env3.
Proof.
  intros D env1 env2 env3 [Hl12 H12] [Hl23 H23].
  pose proof (cenv_demand_rel_alpha D env1 env2 (conj Hl12 H12)) as Ha12.
  split; [lia |].
  intros x e3 Hl3.
  destruct (H23 x e3 Hl3) as [e2 [Hl2 [Hb2 [Ha2 [Hbr2 Hfn2]]]]].
  destruct (H12 x e2 Hl2) as [e1 [Hl1 [Hb1 [Ha1 [Hbr1 Hfn1]]]]].
  exists e1; split; [exact Hl1 |].
  split; [congruence | split; [eapply cty_alpha_eq_trans; eassumption | split; [eapply branch_rel_trans; eassumption |]]].
  intros row Hrow1 Hva3.
  assert (Hrow2 : CTypeDemand (skipn (S x) env2) (cannotation e2) row) by
    (eapply CTypeDemand_alpha; [exact Ha1 | apply cenv_alpha_eq_skipn; exact Ha12 | exact Hrow1]).
  apply (Hfn1 row Hrow1 (Hfn2 row Hrow2 Hva3)).
Qed.

Lemma CRecordExtendEnv_nat_safe : forall (D : JoinDomain) (b : cbinding D) env_b,
  cannotation b = CNat ->
  forall env1 bs fields body_env,
  CRecordExtendEnv env1 bs fields body_env ->
  forall env_a, env1 = env_a ++ b :: env_b ->
  Forall (fun '(_, _, ft) => cty_uses_kinds true false false false false false false (length env_a) ft = false) fields.
Proof.
  intros D b env_b Hb env1 bs fields body_env Hext.
  induction Hext; intros env_a Henv; subst env.
  - constructor.
  - constructor.
    + exact (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ H env_a eq_refl).
    + pose proof (IHHext ({| cbinder := b0; cannotation := ft; ctype_uses := row |} :: env_a) eq_refl) as Hrest.
      clear - Hrest. induction rest as [| [[n0 g0] t0] rs IH]; inversion Hrest; subst; constructor.
      * apply cty_uses_kinds_lift_inv; exact H1.
      * apply IH; exact H2.
Qed.

Lemma record_extend_subst_cidx : forall (D : JoinDomain) (idx : cidx D) z env_b (b : cbinding D),
  cannotation b = CNat ->
  CIdxDemand env_b idx z ->
  forall env1 bs fields body_env env_a fields',
  env1 = env_a ++ b :: env_b ->
  cenv_nat_safe env_a (length env_a) ->
  CRecordExtendEnv env1 bs fields body_env ->
  Forall2 (fun '(n1, g1, t1) '(n2, g2, t2) =>
    n1 = n2 /\ g1 = g2 /\
    cty_alpha_eq t1 (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) t2)) fields' fields ->
  exists ext_a body_env',
    body_env = ext_a ++ b :: env_b /\
    length ext_a = length fields + length env_a /\
    cenv_nat_safe ext_a (length ext_a) /\
    CRecordExtendEnv (subst_cidx_cenv idx z env_a ++ env_b) bs fields' body_env' /\
    cenv_demand_rel body_env' (subst_cidx_cenv idx z ext_a ++ env_b).
Proof.
  intros D idx z env_b b Hb Hidx env1 bs fields body_env env_a fields' Henv Hsafe Hext Hfs.
  pose proof (CRecordExtendEnv_nat_safe D b env_b Hb _ _ _ _ Hext env_a Henv) as Hnat_fs.
  revert env_a fields' Henv Hsafe Hfs Hnat_fs.
  induction Hext; intros env_a fields' Henv Hsafe Hfs Hnat_fs; subst env.
  - inversion Hfs; subst.
    exists env_a, (subst_cidx_cenv idx z env_a ++ env_b).
    split; [reflexivity | split; [reflexivity | split; [exact Hsafe | split; [constructor | apply cenv_demand_rel_refl]]]].
  - inversion Hfs as [| [[fn1 fg1] ft1] [[fn2 fg2] ft2] fs1' fs2' [Hn [Hg Hft]] Hrest]; subst.
    inversion Hnat_fs as [| ? ? Hft_safe Hrest_safe]; subst.
    destruct (subst_ctype_demand D idx z env_a b env_b ft row Hb Hsafe Hidx H) as [row' [Hrow' Hbr]].
    assert (Hrow1 : CTypeDemand (subst_cidx_cenv idx z env_a ++ env_b) ft1 row') by
      (eapply CTypeDemand_alpha_ty; [exact Hrow' | apply cty_alpha_eq_sym; exact Hft]).
    assert (Hsafe1 : cenv_nat_safe ({| cbinder := b0; cannotation := ft; ctype_uses := row |} :: env_a) (S (length env_a))) by
      (apply cenv_nat_safe_cons; [exact Hft_safe | exact Hsafe]).
    assert (Hfs1 : Forall2 (fun '(n1, g1, t1) '(n2, g2, t2) =>
      n1 = n2 /\ g1 = g2 /\
      cty_alpha_eq t1 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) t2))
      (map (fun '(n0, g0, t0) => (n0, g0, lift_cty 0 1 t0)) fs1')
      (map (fun '(n0, g0, t0) => (n0, g0, lift_cty 0 1 t0)) rest)).
    { clear - Hrest Hrest_safe.
      induction Hrest; inversion Hrest_safe; subst; constructor; [| apply IHHrest; exact H3].
      destruct x as [[n1 g1] t1], y as [[n2 g2] t2], H as [-> [-> Ht]].
      split; [reflexivity | split; [reflexivity |]].
      cbn [length] in *.
      eapply cty_alpha_eq_trans; [apply (ren_cty_alpha_eq D (ren_lift 0 1)); exact Ht |].
      replace (lift_cidx 0 (S (length env_a)) idx) with (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) by (rewrite lift_cidx_add; reflexivity).
      change (ren_cty (ren_lift 0 1) (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) t2))
        with (lift_cty 0 1 (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) t2)).
      rewrite <- (subst_cidx_in_cty_lift_1_comm_gen D t2 (lift_cidx 0 (length env_a) idx) 0 (length env_a) ltac:(lia) H2).
      apply cty_alpha_eq_refl. }
    assert (Hnat_rest : Forall (fun '(_, _, ft0) =>
      cty_uses_kinds true false false false false false false (S (length env_a)) ft0 = false)
      (map (fun '(n0, g0, t0) => (n0, g0, lift_cty 0 1 t0)) rest)).
    { clear - Hrest_safe. induction rest as [| [[n0 g0] t0] rs IH]; inversion Hrest_safe; subst; constructor; [| apply IH; exact H2].
      replace (S (length env_a)) with (1 + length env_a) by lia. apply cty_uses_kinds_lift_n_false; exact H1. }
    destruct (IHHext ({| cbinder := b0; cannotation := ft; ctype_uses := row |} :: env_a)
                (map (fun '(n0, g0, t0) => (n0, g0, lift_cty 0 1 t0)) fs1') eq_refl Hsafe1 Hfs1 Hnat_rest)
      as [ext_a [body_env_0 [Hbody [Hlen_ext [Hsafe_ext [Hext0 Hrel0]]]]]].
    assert (Hfs_id : Forall2 (fun '(n1, g1, t1) '(n2, g2, t2) => n1 = n2 /\ g1 = g2 /\ cty_alpha_eq t1 t2)
      (map (fun '(n0, g0, t0) => (n0, g0, lift_cty 0 1 t0)) fs1')
      (map (fun '(n0, g0, t0) => (n0, g0, lift_cty 0 1 t0)) fs1')).
    { clear. induction fs1' as [| [[n0 g0] t0] rs IH]; constructor; [split; [reflexivity | split; [reflexivity | apply cty_alpha_eq_refl]] | exact IH]. }
    assert (Hrel_head : cenv_demand_rel
      ({| cbinder := b0; cannotation := ft1; ctype_uses := row' |} :: subst_cidx_cenv idx z env_a ++ env_b)
      (subst_cidx_cenv idx z ({| cbinder := b0; cannotation := ft; ctype_uses := row |} :: env_a) ++ env_b)).
    { cbn [subst_cidx_cenv app]. apply cenv_demand_rel_cons;
        [apply cenv_demand_rel_refl | exact Hft | exact Hrow1 | exact Hbr]. }
    destruct (record_extend_demand_rel D _ bs _ body_env_0 _ _ Hext0 Hrel_head Hfs_id) as [body_env' [Hext_rest Hrel_rest]].
    exists ext_a, body_env'.
    split; [exact Hbody | split; [rewrite length_map in Hlen_ext; cbn [length] in *; lia | split; [exact Hsafe_ext | split]]].
    + eapply CRecordExtCons; [exact Hrow1 | exact Hext_rest].
    + eapply cenv_demand_rel_trans; [exact Hrel_rest | exact Hrel0].
Qed.

Lemma app_result_ty_subst_cidx : forall (D : JoinDomain) k (val : cidx D) dom cod arg res_ty dom0 cod0,
  cty_uses_kinds true false false false false false false k dom = false ->
  cty_uses_kinds true false false false false false false (S k) cod = false ->
  (match dom with CUniv _ => cty_uses_kinds false true false false false false false 0 cod = false | _ => True end) ->
  (match arg with CNatVal i => cidx_uses_kinds true false false false false k i = false | _ => True end) ->
  (match dom with CUniv _ => match arg with CTypeVal t => cty_uses_kinds true false false false false false false k t = false | _ => True end | _ => True end) ->
  (match dom with CUniv _ => match arg with CVar y => y <> k | _ => True end | _ => True end) ->
  cty_alpha_eq dom0 (subst_cidx_in_cty k val dom) ->
  cty_alpha_eq cod0 (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) cod) ->
  app_result_ty dom cod arg = Some res_ty ->
  exists res',
    app_result_ty dom0 cod0 (subst_cidx_in_cterm k val arg) = Some res' /\
    cty_alpha_eq res' (subst_cidx_in_cty k val res_ty).
Proof.
  intros D k val dom cod arg res_ty dom0 cod0 Hdom_safe Hcod_safe Hcod_tvar Harg_safe Ht_safe Hnvar Hdom0 Hcod0 Happ.
  assert (Hnone : match dom with CNat => term_as_cidx arg = None | CUniv _ => match arg with CTypeVal _ => False | CVar _ => False | _ => True end | _ => True end ->
    cty_uses_var 0 cod = false ->
    unshift_cty 0 cod = res_ty ->
    cty_uses_var 0 cod0 = false /\
    cty_alpha_eq (unshift_cty 0 cod0) (subst_cidx_in_cty k val res_ty)).
  { intros _ Hnf <-.
    assert (Hnv : cty_uses_var 0 (subst_cidx_in_cty (S k) (lift_cidx 0 1 val) cod) = false).
    { apply cty_uses_var_subst_cidx_0; [lia | exact Hcod_safe | apply lift_cidx_uses_var_0 | exact Hnf]. }
    split.
    - rewrite (cty_uses_var_alpha_eq D 0 cod0 _ Hcod0). exact Hnv.
    - eapply cty_alpha_eq_trans; [apply cty_alpha_eq_unshift; exact Hcod0 |].
      rewrite (subst_cidx_in_cty_unshift_0 D cod val k Hnf Hcod_safe). apply cty_alpha_eq_refl. }
  destruct dom; unfold app_result_ty in Happ |- *; cbn [subst_cidx_in_cty] in Hdom0;
    [
    | destruct dom0; unfold cty_alpha_eq in Hdom0; cbn in Hdom0; try discriminate;
      destruct (cty_uses_var 0 cod) eqn:Enf; [discriminate |]; inversion Happ; subst;
      destruct (Hnone I eq_refl eq_refl) as [Enf0 Ha0]; rewrite Enf0; eexists; split; [reflexivity | exact Ha0]
    | destruct dom0; unfold cty_alpha_eq in Hdom0; cbn in Hdom0; try discriminate;
      destruct (cty_uses_var 0 cod) eqn:Enf; [discriminate |]; inversion Happ; subst;
      destruct (Hnone I eq_refl eq_refl) as [Enf0 Ha0]; rewrite Enf0; eexists; split; [reflexivity | exact Ha0]
    |
    | destruct dom0; unfold cty_alpha_eq in Hdom0; cbn in Hdom0; try discriminate;
      destruct (cty_uses_var 0 cod) eqn:Enf; [discriminate |]; inversion Happ; subst;
      destruct (Hnone I eq_refl eq_refl) as [Enf0 Ha0]; rewrite Enf0; eexists; split; [reflexivity | exact Ha0] .. ].
  - apply cty_alpha_eq_CNat_inv in Hdom0; subst dom0.
    destruct arg; cbn [term_as_cidx subst_cidx_in_cterm] in *;
      [ | | destruct (cty_uses_var 0 cod) eqn:Enf; [discriminate |]; inversion Happ; subst;
              destruct (Hnone eq_refl eq_refl eq_refl) as [Enf0 Ha0]; rewrite Enf0; eexists; split; [reflexivity | exact Ha0] .. ].
    + destruct (lt_eq_lt_dec x k) as [[Hlt | ->] | Hgt]; repeat (rw_nat_bool; cbv iota); cbn [term_as_cidx];
        inversion Happ; subst;
        (eexists; split; [reflexivity |
          eapply cty_alpha_eq_trans; [apply subst_cidx_alpha_eq; exact Hcod0 |];
          rewrite (subst_cidx_in_cty_subst_cidx D cod (CIdxVar _) val 0 k ltac:(lia) ltac:(cbn; reflexivity) Hcod_safe);
          cbn [subst_cidx]; repeat (rw_nat_bool; cbv iota); apply cty_alpha_eq_refl]).
    + inversion Happ; subst. eexists; split; [reflexivity |].
      eapply cty_alpha_eq_trans; [apply subst_cidx_alpha_eq; exact Hcod0 |].
      rewrite (subst_cidx_in_cty_subst_cidx D cod i val 0 k ltac:(lia) Harg_safe Hcod_safe);
        apply cty_alpha_eq_refl.
  - apply cty_alpha_eq_CUniv_inv in Hdom0; subst dom0.
    destruct arg; cbn [term_as_cidx subst_cidx_in_cterm] in *;
      [ | destruct (cty_uses_var 0 cod) eqn:Enf; [discriminate |]; inversion Happ; subst;
          destruct (Hnone I eq_refl eq_refl) as [Enf0 Ha0]; rewrite Enf0; eexists; split; [reflexivity | exact Ha0]
      | destruct (cty_uses_var 0 cod) eqn:Enf; [discriminate |]; inversion Happ; subst;
        destruct (Hnone I eq_refl eq_refl) as [Enf0 Ha0]; rewrite Enf0; eexists; split; [reflexivity | exact Ha0]
      |
      | destruct (cty_uses_var 0 cod) eqn:Enf; [discriminate |]; inversion Happ; subst;
        destruct (Hnone I eq_refl eq_refl) as [Enf0 Ha0]; rewrite Enf0; eexists; split; [reflexivity | exact Ha0] .. ].
    + destruct (Nat.eq_dec x k) as [-> | Hne]; [exfalso; exact (Hnvar eq_refl) |].
      destruct (lt_eq_lt_dec x k) as [[Hlt | ->] | Hgt]; [| exfalso; exact (Hne eq_refl) |]; repeat (rw_nat_bool; cbv iota); cbn [term_as_cidx];
        inversion Happ; subst;
        (eexists; split; [reflexivity |
          eapply cty_alpha_eq_trans; [apply cty_alpha_eq_subst_tvar; [apply cty_alpha_eq_refl | exact Hcod0] |];
          pose proof (subst_cidx_tvar_in_cty D cod (CTVar x) val k ltac:(cbn; rw_nat_bool; reflexivity) Hcod_safe Hcod_tvar) as Hcm;
          cbn [Nat.add subst_cidx_in_cty] in Hcm;
          try (rewrite (proj2 (Nat.ltb_lt x k) ltac:(lia)) in Hcm);
          try (rewrite (proj2 (Nat.ltb_ge x k) ltac:(lia)) in Hcm);
          try (rewrite (proj2 (Nat.eqb_neq x k) ltac:(lia)) in Hcm);
          cbv iota in Hcm; rewrite Hcm; apply cty_alpha_eq_refl]).
    + inversion Happ; subst. eexists; split; [reflexivity |].
      eapply cty_alpha_eq_trans; [apply cty_alpha_eq_subst_tvar; [apply cty_alpha_eq_refl | exact Hcod0] |].
      pose proof (subst_cidx_tvar_in_cty D cod T val k Ht_safe Hcod_safe Hcod_tvar) as Hcm;
      rewrite Hcm; apply cty_alpha_eq_refl.
Qed.

Lemma term_as_cidx_subst_none : forall (D : JoinDomain) k (val : cidx D) t,
  term_as_cidx t = None ->
  term_as_cidx (subst_cidx_in_cterm k val t) = None.
Proof.
  intros D k val t H. destruct t; cbn in *; try discriminate; reflexivity.
Qed.

Lemma term_as_cidx_subst_some : forall (D : JoinDomain) (b : cbinding D) env_a env_b t j (i val : cidx D),
  cannotation b = CNat ->
  CoreDerives (env_a ++ b :: env_b) t j ->
  term_as_cidx t = Some i ->
  cidx_uses_kinds true false false false false (length env_a) i = false /\
  term_as_cidx (subst_cidx_in_cterm (length env_a) val t) =
    Some (subst_cidx (length env_a) val i).
Proof.
  intros D b env_a env_b t j i val Hb Hd Ht.
  destruct t; cbn in Ht; try discriminate; inversion Ht; subst i.
  - cbn [cidx_uses_kinds subst_cidx_in_cterm subst_cidx]. split; [reflexivity |]. destruct (lt_eq_lt_dec x (length env_a)) as [[Hlt | ->] | Hgt]; repeat (rw_nat_bool; cbv iota); cbn; reflexivity.
  - inversion Hd; subst.
    lazymatch goal with Hc : CIdxDemand _ _ _ |- _ => split; [exact (proj1 (cdemand_nat_safe D b env_b Hb) _ _ _ Hc env_a eq_refl) | cbn; reflexivity] end.
Qed.

Lemma skipn_vec_zero_app : forall (D : JoinDomain) n (l : list (grade D)),
  skipn n (vec_zero n ++ l) = l.
Proof.
  intros D n l. unfold vec_zero.
  rewrite skipn_app, repeat_length, Nat.sub_diag, skipn_all2 by (rewrite repeat_length; lia).
  reflexivity.
Qed.

Lemma branch_rel_app : forall (D : JoinDomain) (u1 u2 v1 v2 : list (grade D)),
  branch_rel u1 v1 -> branch_rel u2 v2 -> branch_rel (u1 ++ u2) (v1 ++ v2).
Proof.
  intros D u1 u2 v1 v2 H1 H2. unfold branch_rel in *.
  destruct (grade_join D); [apply Forall2_app; assumption | subst; reflexivity].
Qed.

Lemma lift_cidx_1_S : forall (D : JoinDomain) k (i : cidx D),
  lift_cidx 0 (S k) i = lift_cidx 0 1 (lift_cidx 0 k i).
Proof.
  intros D k i. symmetry. apply (lift_cidx_add D 1 k i).
Qed.

Lemma lift_cidx_2_SS : forall (D : JoinDomain) k (i : cidx D),
  lift_cidx 0 (S (S k)) i = lift_cidx 0 2 (lift_cidx 0 k i).
Proof.
  intros D k i. symmetry. apply (lift_cidx_add D 2 k i).
Qed.

Ltac rw_nat_bool_in H :=
  repeat match type of H with
  | context [?a <? ?b] =>
      first [ rewrite (proj2 (Nat.ltb_lt a b) ltac:(nat_bool_hyps; lia)) in H
            | rewrite (proj2 (Nat.ltb_ge a b) ltac:(nat_bool_hyps; lia)) in H ]
  | context [?a =? ?b] =>
      first [ rewrite (proj2 (Nat.eqb_eq a b) ltac:(nat_bool_hyps; lia)) in H
            | rewrite (proj2 (Nat.eqb_neq a b) ltac:(nat_bool_hyps; lia)) in H ]
  end; cbv iota in H.

Lemma app_type_arg_demand_length : forall (D : JoinDomain) (dom : cty D) (arg : cterm D) (u v : list (grade D)) n,
  length u = n -> length v = n -> length (app_type_arg_demand dom arg u v) = n.
Proof.
  intros D dom arg u v n Hu Hv. unfold app_type_arg_demand.
  destruct dom; try exact Hu. destruct arg; try exact Hu; exact Hv.
Qed.

Lemma branch_rel_app_type_arg_demand : forall (D : JoinDomain) k (val : cidx D) (z : list (grade D))
  (dom dom0 : cty D) (arg : cterm D) (u v u' v' : list (grade D)),
  cty_alpha_eq dom0 (subst_cidx_in_cty k val dom) ->
  branch_rel u' (vec_subst k z u) ->
  branch_rel v' (vec_subst k z v) ->
  branch_rel (app_type_arg_demand dom0 (subst_cidx_in_cterm k val arg) u' v')
             (vec_subst k z (app_type_arg_demand dom arg u v)).
Proof.
  intros D k val z dom dom0 arg u v u' v' Hdom Hu Hv.
  unfold app_type_arg_demand, cty_alpha_eq in *.
  destruct dom; cbn in Hdom; destruct dom0; cbn in Hdom; try discriminate; try exact Hu.
  destruct arg; cbn; try exact Hu;
    [destruct (lt_eq_lt_dec x k) as [[? | ?] | ?]; repeat (rw_nat_bool; cbv iota); exact Hu | exact Hv].
Qed.

End GradedCoreMetaSubstHelpers.
