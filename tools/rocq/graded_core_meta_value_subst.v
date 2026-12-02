(* SPDX-License-Identifier: Apache-2.0 *)

From Corelib Require Import Init.Datatypes.
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Bool.Bool Lia.
Require Import graded_pure graded_domains graded_core graded_core_meta_base graded_core_meta_subst_helpers.
Import ListNotations GradedDomains GradedCore GradedCoreMetaBase GradedCoreMetaSubstHelpers.
Local Arguments Nat.ltb !_ !_ : simpl nomatch.
Local Arguments Nat.eqb !_ !_ : simpl nomatch.

Module GradedCoreMetaValueSubst.

Local Ltac lia := first [ fast_nat | Lia.lia ].

Theorem core_value_substitution : forall (D : JoinDomain),
  ErasureDomain D ->
  (grade_join D = None -> forall g, @allows D zero g -> g = zero) ->
  forall (idx : cidx D) z env_a (b : cbinding D) env_b t j,
  cannotation b = CNat ->
  cenv_nat_safe env_a (length env_a) ->
  CIdxDemand env_b idx z ->
  CoreDerives (env_a ++ b :: env_b) t j ->
  exists j',
    CoreDerives (subst_cidx_cenv idx z env_a ++ env_b)
      (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) t) j' /\
    cty_alpha_eq (cresult_type j')
      (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) (cresult_type j)) /\
    branch_rel (ccomp_demand j') (vec_subst (length env_a) z (ccomp_demand j)) /\
    branch_rel (ctype_demand_row j') (vec_subst (length env_a) z (ctype_demand_row j)).
Proof.
  intros D ED Hz_join idx z env_a b env_b t j Hb Hsafe Hidx H.
  assert (Hz_len : length z = length env_b) by (eapply cidx_demand_length; exact Hidx).
  remember (env_a ++ b :: env_b) as env1 eqn:Henv1.
  revert env_a Henv1 Hsafe.
  induction H using CoreDerives_ind_mut with
    (P := fun env1 t j _ => forall env_a, env1 = env_a ++ b :: env_b ->
      cenv_nat_safe env_a (length env_a) ->
      exists j',
        CoreDerives (subst_cidx_cenv idx z env_a ++ env_b)
          (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) t) j' /\
        cty_alpha_eq (cresult_type j')
          (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) (cresult_type j)) /\
        branch_rel (ccomp_demand j') (vec_subst (length env_a) z (ccomp_demand j)) /\
        branch_rel (ctype_demand_row j') (vec_subst (length env_a) z (ctype_demand_row j)))
    (P0 := fun env1 fs u v _ => forall env_a, env1 = env_a ++ b :: env_b ->
      cenv_nat_safe env_a (length env_a) ->
      exists u' v',
        CRecordElemDerives (subst_cidx_cenv idx z env_a ++ env_b)
          (map (fun '(fn, fg, ft, fv) =>
             (fn, fg, subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) ft,
                      subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) fv)) fs)
          u' v' /\
        branch_rel u' (vec_subst (length env_a) z u) /\
        branch_rel v' (vec_subst (length env_a) z v));
    intros env_a Henv1 Hsafe; subst env; cbn [subst_cidx_in_cterm].
  - (* CoreVar *)
    lazymatch goal with
    | Hl : clookup _ x = Some e, Htd : CTypeDemand _ (cannotation e) row, Hva : vec_allows row (ctype_uses e) |- _ =>
        destruct (lt_eq_lt_dec x (length env_a)) as [[Hlt | Heq_x] | Hgt]; repeat (rw_nat_bool; cbv iota);
        [ destruct (subst_cidx_lookup_lt D idx z env_a b env_b x e Hlt Hsafe Hl) as [e' [Hl' [Hren [Hvec [Hsk1 Hsk2]]]]];
          destruct (subst_cidx_lookup_lt_ann_raw D idx z env_a b env_b x e Hlt Hl) as [e_raw [Hl_raw [Hann_raw [Hvec_raw [Hsk1_raw Hsk2_raw]]]]];
          assert (He'_eq : e' = e_raw) by (rewrite Hl' in Hl_raw; inversion Hl_raw; reflexivity); subst e_raw;
          rewrite Hsk2 in Htd;
          assert (Hsafe_sk : cenv_nat_safe (skipn (S x) env_a) (length (skipn (S x) env_a))) by (apply cenv_nat_safe_skipn; exact Hsafe);
          destruct (subst_ctype_demand D idx z (skipn (S x) env_a) b env_b (cannotation e) row Hb Hsafe_sk Hidx Htd) as [row' [Hrow' Hbr_row]];
          rewrite length_skipn in Hrow', Hbr_row;
          rewrite <- Hann_raw, <- Hsk1 in Hrow';
          assert (Huses' : ctype_uses e' = vec_subst (length env_a - S x) z (ctype_uses e)) by
            (pose proof (f_equal (skipn (S x)) Hvec) as Hsk_v;
             rewrite <- vec_subst_skipn_prefix in Hsk_v by lia;
             rewrite !skipn_vec_zero_app in Hsk_v;
             exact Hsk_v);
          assert (Hva' : vec_allows row' (ctype_uses e')) by
            (eapply branch_rel_allows_trans; [exact Hbr_row | rewrite Huses'; apply vec_subst_allows; exact Hva]);
          eexists; split; [| split; [| split]];
          [ eapply CoreVar; [exact Hl' | exact Hrow' | exact Hva']
          | cbn [cresult_type]; rewrite Hren; apply cty_alpha_eq_refl
          | cbn [ccomp_demand]; rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_lt;
            [apply branch_rel_refl | exact Hz_len | exact Hlt]
          | cbn [ctype_demand_row]; rewrite Hvec; apply branch_rel_refl ]
        | subst x;
          assert (Heqb : e = b) by (unfold clookup in Hl; rewrite nth_error_app2, Nat.sub_diag in Hl by lia; inversion Hl; reflexivity);
          subst e;
          rewrite skipn_app, Nat.sub_succ_l in Htd by lia;
          rewrite Nat.sub_diag, skipn_all2 in Htd by lia; cbn [app skipn] in Htd;
          rewrite Hb in Htd; apply CTypeDemand_CNat_inv in Htd; subst row;
          destruct (weaken_cidx_demand_app_left D env_b idx z Hidx (subst_cidx_cenv idx z env_a)) as [z' [Hz' Hbr_z]];
          rewrite subst_cidx_cenv_length in Hz', Hbr_z;
          eexists; split; [| split; [| split]];
          [ apply CoreNatVal; exact Hz'
          | cbn [cresult_type]; rewrite Hb; cbn; apply cty_alpha_eq_refl
          | cbn [ccomp_demand]; rewrite length_app; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_eq, vec_scale_one by exact Hz_len;
            exact Hbr_z
          | cbn [ctype_demand_row];
            rewrite length_app, subst_cidx_cenv_length;
            assert (Hlen_ub : length z = length (ctype_uses b)) by
              (rewrite <- (vec_allows_length D _ _ Hva), vec_zero_length; exact Hz_len);
            rewrite (vec_subst_zero_prefix D (length env_a) z (ctype_uses b) Hlen_ub);
            replace (vec_zero (D := D) (length env_a + length env_b))
              with (vec_zero (D := D) (length env_a) ++ vec_zero (D := D) (length env_b))
              by (unfold vec_zero; rewrite repeat_app; reflexivity);
            apply branch_rel_app; [apply branch_rel_refl | apply vec_allows_zero_branch_rel; assumption] ]
        | destruct (subst_cidx_lookup_gt_ann D idx z env_a b env_b x e Hgt Hl) as [e' [Hl' [Hann' [Hren Hsk]]]];
          assert (Hx_len : x < length (env_a ++ b :: env_b)) by (eapply clookup_lt_length; exact Hl);
          rewrite length_app in Hx_len; cbn [length] in Hx_len;
          assert (Hlen_e : length (vec_zero (S x) ++ ctype_uses e) = S (length env_a + length env_b)) by
            (rewrite length_app, vec_zero_length;
             rewrite <- (vec_allows_length D row (ctype_uses e) Hva);
             rewrite (ctype_demand_length D _ _ _ Htd), length_skipn, length_app; cbn [length]; lia);
          destruct (subst_cidx_lookup_gt D idx z env_a b env_b x e Hgt Hz_len Hlen_e Hl) as [e_gt [Hl0 [Hren0 [Hvec0 Hsk0]]]];
          assert (He_gt : e' = e_gt) by (rewrite Hl' in Hl0; inversion Hl0; reflexivity); subst e_gt;
          rewrite <- Hsk0 in Htd;
          assert (Huses' : ctype_uses e' = ctype_uses e) by
            (assert (Hvs : vec_subst (length env_a) z (vec_zero (S x) ++ ctype_uses e) =
                           vec_zero (S (x - 1)) ++ ctype_uses e) by
               (replace (vec_zero (D := D) (S x) ++ ctype_uses e)
                  with (vec_zero (D := D) (S (length env_a)) ++ (vec_zero (D := D) (x - length env_a) ++ ctype_uses e))
                  by (rewrite app_assoc; unfold vec_zero; rewrite <- repeat_app; f_equal; f_equal; lia);
                rewrite vec_subst_zero_prefix by (rewrite length_app, vec_zero_length; rewrite length_app, vec_zero_length in Hlen_e; lia);
                rewrite app_assoc; unfold vec_zero; rewrite <- repeat_app; f_equal; f_equal; lia);
             rewrite Hvs in Hvec0;
             pose proof (f_equal (skipn (S (x - 1))) Hvec0) as Hsk_u;
             rewrite !skipn_vec_zero_app in Hsk_u; exact Hsk_u);
          rewrite <- Hann' in Htd; rewrite <- Huses' in Hva;
          eexists; split; [| split; [| split]];
          [ eapply CoreVar; [exact Hl' | exact Htd | exact Hva]
          | cbn [cresult_type]; rewrite Hren0; apply cty_alpha_eq_refl
          | cbn [ccomp_demand]; rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_single_gt;
            [apply branch_rel_refl | exact Hz_len | exact Hgt | lia]
          | cbn [ctype_demand_row]; rewrite Hvec0; apply branch_rel_refl ] ]
    end.
  - (* CoreNatVal *)
    lazymatch goal with
    | Hd : CIdxDemand _ i d |- _ =>
        destruct (subst_cidx_demand D idx z env_a b env_b i d Hb Hsafe Hidx Hd) as [d' [Hd' Hbrd]];
        eexists; split; [| split; [| split]];
        [ apply CoreNatVal; exact Hd'
        | cbn [cresult_type subst_cidx_in_cty]; apply cty_alpha_eq_refl
        | cbn [ccomp_demand]; exact Hbrd
        | cbn [ctype_demand_row]; rewrite !length_app, subst_cidx_cenv_length; cbn [length];
          rewrite Nat.add_succ_r, vec_subst_zero by exact Hz_len; apply branch_rel_refl ]
    end.
  - (* CoreBoolVal *)
    eexists; split; [| split; [| split]];
    [ apply CoreBoolVal
    | cbn [cresult_type subst_cidx_in_cty]; apply cty_alpha_eq_refl
    | cbn [ccomp_demand]; rewrite !length_app, subst_cidx_cenv_length; cbn [length];
      rewrite Nat.add_succ_r, vec_subst_zero by exact Hz_len; apply branch_rel_refl
    | cbn [ctype_demand_row]; rewrite !length_app, subst_cidx_cenv_length; cbn [length];
      rewrite Nat.add_succ_r, vec_subst_zero by exact Hz_len; apply branch_rel_refl ].
  - (* CoreTypeVal *)
    lazymatch goal with
    | Hd : CTypeDemand _ T v, Hlv : CUniverseLevel _ T lvl |- _ =>
        destruct (subst_ctype_demand D idx z env_a b env_b T v Hb Hsafe Hidx Hd) as [v' [Hv' Hbrv]];
        pose proof (subst_cuniverse_level D idx z env_a b env_b T lvl Hb Hlv) as Hlv';
        eexists; split; [| split; [| split]];
        [ eapply CoreTypeVal; [exact Hv' | exact Hlv']
        | cbn [cresult_type subst_cidx_in_cty]; apply cty_alpha_eq_refl
        | cbn [ccomp_demand]; rewrite !length_app, subst_cidx_cenv_length; cbn [length];
          rewrite Nat.add_succ_r, vec_subst_zero by exact Hz_len; apply branch_rel_refl
        | cbn [ctype_demand_row]; exact Hbrv ]
    end.
  - (* CoreLam *)
    lazymatch goal with
    | Ha : CTypeDemand _ dom a, Hs : allows (nth_grade u 0) s, Hr : allows (nth_grade v 0) r |- _ =>
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Ha env_a eq_refl) as Hdom_safe;
        destruct (subst_ctype_demand D idx z env_a b env_b dom a Hb Hsafe Hidx Ha) as [a' [Ha' Hbra]];
        assert (Hsafe1 : cenv_nat_safe ({| cbinder := x; cannotation := dom; ctype_uses := a |} :: env_a) (S (length env_a))) by
          (apply cenv_nat_safe_cons; assumption);
        destruct (IHCoreDerives ({| cbinder := x; cannotation := dom; ctype_uses := a |} :: env_a) eq_refl Hsafe1)
          as [[cod1 u1 v1] [Hb1 [Hcod [Hu Hv]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in Hcod, Hu, Hv;
        cbn [subst_cidx_cenv length app] in Hb1, Hcod, Hu, Hv;
        rewrite (lift_cidx_1_S D (length env_a) idx) in Hb1, Hcod;
        assert (Hrel1 : cenv_demand_rel
          ({| cbinder := x; cannotation := subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) dom; ctype_uses := a' |}
           :: subst_cidx_cenv idx z env_a ++ env_b)
          ({| cbinder := x; cannotation := subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) dom;
              ctype_uses := vec_subst (length env_a) z a |}
           :: subst_cidx_cenv idx z env_a ++ env_b)) by
          (apply cenv_demand_rel_cons; [apply cenv_demand_rel_refl | apply cty_alpha_eq_refl | exact Ha' | exact Hbra]);
        destruct (core_derives_cenv_rel D ED _ _ _ Hb1 _ Hrel1) as [[cod2 u2 v2] [Hb2 [Hcod2 [Hu2 Hv2]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in Hcod2, Hu2, Hv2;
        lazymatch goal with
        | Hbd : CoreDerives (_ :: env_a ++ b :: env_b) _ _ |- _ =>
            pose proof (core_derives_lengths D _ _ _ Hbd) as [Hlen_u Hlen_v]
        end;
        cbn [ccomp_demand ctype_demand_row length] in Hlen_u, Hlen_v; rewrite length_app in Hlen_u, Hlen_v; cbn [ccomp_demand ctype_demand_row length] in Hlen_u, Hlen_v;
        assert (Hu_tr : branch_rel u2 (vec_subst (S (length env_a)) z u)) by (eapply branch_rel_trans; eassumption);
        assert (Hv_tr : branch_rel v2 (vec_subst (S (length env_a)) z v)) by (eapply branch_rel_trans; eassumption);
        assert (Hs2 : allows (nth_grade u2 0) s) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hu_tr) | rewrite vec_subst_nth_lt by lia; exact Hs]);
        assert (Hr2 : allows (nth_grade v2 0) r) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hv_tr) | rewrite vec_subst_nth_lt by lia; exact Hr]);
        eexists; split; [| split; [| split]];
        [ eapply CoreLam; [exact Ha' | exact Hb2 | exact Hs2 | exact Hr2]
        | cbn [cresult_type subst_cidx_in_cty];
          assert (Hcod_eq : cty_alpha_eq cod2 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) cod)) by
            (eapply cty_alpha_eq_trans; eassumption);
          unfold cty_alpha_eq in *; cbn; rewrite Hcod_eq; reflexivity
        | cbn [ccomp_demand]; rewrite vec_subst_tl by lia; apply branch_rel_tl; exact Hu_tr
        | cbn [ctype_demand_row];
          pose proof (ctype_demand_length D _ _ _ Ha) as Hlen_a;
          rewrite length_app in Hlen_a; cbn [ccomp_demand ctype_demand_row length] in Hlen_a;
          rewrite (vec_subst_add D (length env_a) z a (tl v) (length env_b)) by (try exact Hz_len; destruct v; cbn in *; lia);
          apply branch_rel_add; [exact Hbra | rewrite vec_subst_tl by lia; apply branch_rel_tl; exact Hv_tr] ]
    end.
  - (* CoreApp *)
    lazymatch goal with
    | Hdm_eq : cty_alpha_eq kind dom,
      Ha_dom : CTypeDemand _ dom a_dom,
      Hb_cod : CTypeDemand _ cod b0,
      Hbr_allow : allows (nth_grade b0 0) r,
      Huniv : forall lvl arg_ty, dom = CUniv lvl -> _,
      Happ : app_result_ty dom cod arg = Some res_ty,
      Hz_ty : z_type = app_type_arg_demand dom arg u_arg v_arg |- _ =>
        destruct (IHCoreDerives1 env_a eq_refl Hsafe) as [[rt_fn w' v_fn'] [Hfn' [Hrt_fn [Hw' Hv_fn']]]];
        destruct (IHCoreDerives2 env_a eq_refl Hsafe) as [[rt_arg u_arg' v_arg'] [Harg' [Hrt_arg [Hu_arg' Hv_arg']]]];
        cbn [cresult_type ccomp_demand ctype_demand_row subst_cidx_in_cty] in *;
        destruct (cty_alpha_eq_CPi_inv D rt_fn x s r
                    (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) dom)
                    (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) cod) Hrt_fn)
          as [x0 [dom0 [cod0 [-> [Hdom0 Hcod0]]]]];
        rewrite lift_cidx_add in Hcod0;
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Ha_dom env_a eq_refl) as Hdom_safe;
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hb_cod ({| cbinder := x; cannotation := dom; ctype_uses := a_dom |} :: env_a) eq_refl) as Hcod_safe;
        cbn [length] in Hcod_safe;
        destruct (subst_ctype_demand D idx z env_a b env_b dom a_dom Hb Hsafe Hidx Ha_dom) as [a_dom' [Ha_dom' Hbra]];
        assert (Ha_dom0 : CTypeDemand (subst_cidx_cenv idx z env_a ++ env_b) dom0 a_dom') by
          (eapply CTypeDemand_alpha_ty; [exact Ha_dom' | apply cty_alpha_eq_sym; exact Hdom0]);
        assert (Hsafe_x : cenv_nat_safe ({| cbinder := x; cannotation := dom; ctype_uses := a_dom |} :: env_a) (S (length env_a))) by
          (apply cenv_nat_safe_cons; assumption);
        destruct (subst_ctype_demand D idx z ({| cbinder := x; cannotation := dom; ctype_uses := a_dom |} :: env_a) b env_b cod b0 Hb Hsafe_x Hidx Hb_cod)
          as [b_cod' [Hb_cod' Hbrb]];
        cbn [subst_cidx_cenv length cbinder cannotation ctype_uses app] in Hb_cod', Hbrb;
        rewrite (lift_cidx_1_S D (length env_a) idx) in Hb_cod';
        rewrite <- (lift_cidx_add D 1 (length env_a) idx) in Hcod0;
        assert (Hb_cod0 : CTypeDemand ({| cbinder := x0; cannotation := dom0; ctype_uses := a_dom' |} :: subst_cidx_cenv idx z env_a ++ env_b) cod0 b_cod') by
          (eapply CTypeDemand_alpha_ty;
           [ eapply CTypeDemand_alpha_env; [| exact Hb_cod'];
             constructor; [cbn; apply cty_alpha_eq_sym; exact Hdom0 | apply cenv_alpha_eq_refl]
           | apply cty_alpha_eq_sym; exact Hcod0 ]);
        assert (Hdm_eq0 : cty_alpha_eq rt_arg dom0) by
          (eapply cty_alpha_eq_trans; [exact Hrt_arg | eapply cty_alpha_eq_trans; [apply subst_cidx_alpha_eq; exact Hdm_eq | apply cty_alpha_eq_sym; exact Hdom0]]);
        pose proof (ctype_demand_length D _ _ _ Hb_cod) as Hlen_b;
        cbn [ccomp_demand ctype_demand_row length] in Hlen_b; rewrite length_app in Hlen_b; cbn [ccomp_demand ctype_demand_row length] in Hlen_b;
        assert (Hbr_allow0 : allows (nth_grade b_cod' 0) r) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hbrb) | rewrite vec_subst_nth_lt by lia; exact Hbr_allow]);
        assert (Harg_safe : match arg with CNatVal i => cidx_uses_kinds true false false false false (length env_a) i = false | _ => True end) by
          (destruct arg; try exact I; inversion H0; subst;
           lazymatch goal with Hc : CIdxDemand _ _ _ |- _ => exact (proj1 (cdemand_nat_safe D b env_b Hb) _ _ _ Hc env_a eq_refl) end);
        assert (Hnvar : match dom, arg with CUniv _, CVar y => y <> length env_a | _, _ => True end) by
          (destruct dom, arg; try exact I;
           lazymatch goal with |- ?y <> length env_a =>
             destruct (Nat.eq_dec y (length env_a)) as [-> |]; try assumption;
             inversion H0; subst;
             lazymatch goal with Hlk : clookup _ (length env_a) = Some ?ee |- _ =>
               assert (Heqb : ee = b) by (unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia; inversion Hlk; reflexivity);
               subst ee; unfold cty_alpha_eq in Hdm_eq; rewrite erase_hints_ren, Hb in Hdm_eq; cbn in Hdm_eq; discriminate
             end
           end);
        assert (Hcod_tvar : match dom with CUniv _ => cty_uses_kinds false true false false false false false 0 cod = false | _ => True end) by
          (destruct dom; try exact I; eapply ctype_demand_uses_kinds; [exact Hb_cod | reflexivity | unfold flags_allow; rewrite erase_hints_ren; cbn; reflexivity]);
        assert (Ht_safe : match dom, arg with CUniv _, CTypeVal t => cty_uses_kinds true false false false false false false (length env_a) t = false | _, _ => True end) by
          (destruct dom, arg; try exact I; inversion H0; subst;
           lazymatch goal with |- cty_uses_kinds _ _ _ _ _ _ _ _ ?tt = false =>
             lazymatch goal with Htd : CTypeDemand (env_a ++ b :: env_b) tt _ |- _ =>
               exact (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Htd env_a eq_refl)
             end
           end);
        destruct (app_result_ty_subst_cidx D (length env_a) (lift_cidx 0 (length env_a) idx) dom cod arg res_ty dom0 cod0
                    Hdom_safe Hcod_safe Hcod_tvar Harg_safe Ht_safe Hnvar
                    Hdom0 Hcod0 Happ) as [res' [Hres' Hres_eq]];
        assert (Huniv0 : forall lvl arg_ty, dom0 = CUniv lvl ->
                  (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) arg = CTypeVal arg_ty \/
                   (exists y, subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) arg = CVar y /\ arg_ty = CTVar y)) ->
                  CUniverseLevel (subst_cidx_cenv idx z env_a ++ env_b) arg_ty lvl) by
          (intros lvl arg_ty Hdom0_u [Hctv | [y [Hcv ->]]];
           [ assert (Hdom_u : dom = CUniv lvl) by
               (subst dom0; unfold cty_alpha_eq in Hdom0; destruct dom; cbn in Hdom0; try discriminate; inversion Hdom0; reflexivity);
             destruct arg; cbn in Hctv; try discriminate;
             [ lazymatch type of Hctv with (if ?x0 =? _ then _ else _) = _ =>
                 destruct (Nat.eqb_spec x0 (length env_a)); [discriminate | destruct (Nat.ltb_spec x0 (length env_a)); discriminate]
               end
             | inversion Hctv; subst arg_ty;
               eapply subst_cuniverse_level; [exact Hb | apply Huniv with (lvl := lvl); [exact Hdom_u | left; reflexivity]] ]
           | assert (Hdom_u : dom = CUniv lvl) by
               (subst dom0; unfold cty_alpha_eq in Hdom0; destruct dom; cbn in Hdom0; try discriminate; inversion Hdom0; reflexivity);
             destruct arg; cbn in Hcv; try discriminate;
             lazymatch type of Hcv with (if ?y0 =? _ then _ else _) = _ =>
               destruct (lt_eq_lt_dec y0 (length env_a)) as [[Hlt | Heq_y] | Hgt];
               [ rewrite (proj2 (Nat.eqb_neq y0 (length env_a)) ltac:(lia)), (proj2 (Nat.ltb_lt y0 (length env_a)) Hlt) in Hcv;
                 inversion Hcv; subst y;
                 pose proof (subst_cuniverse_level D idx z env_a b env_b (CTVar y0) lvl Hb
                               (Huniv lvl (CTVar y0) Hdom_u (or_intror (ex_intro _ y0 (conj eq_refl eq_refl))))) as Hlv_s;
                 cbn [subst_cidx_in_cty] in Hlv_s;
                 rewrite (proj2 (Nat.ltb_lt y0 (length env_a)) Hlt) in Hlv_s; exact Hlv_s
               | subst y0; rewrite Nat.eqb_refl in Hcv; discriminate
               | rewrite (proj2 (Nat.eqb_neq y0 (length env_a)) ltac:(lia)), (proj2 (Nat.ltb_ge y0 (length env_a)) ltac:(lia)) in Hcv;
                 inversion Hcv; subst y;
                 pose proof (subst_cuniverse_level D idx z env_a b env_b (CTVar y0) lvl Hb
                               (Huniv lvl (CTVar y0) Hdom_u (or_intror (ex_intro _ y0 (conj eq_refl eq_refl))))) as Hlv_s;
                 cbn [subst_cidx_in_cty] in Hlv_s;
                 rewrite (proj2 (Nat.ltb_ge y0 (length env_a)) ltac:(lia)), (proj2 (Nat.eqb_neq y0 (length env_a)) ltac:(lia)) in Hlv_s;
                 exact Hlv_s ]
             end ]);
        eexists; split; [| split; [| split]];
        [ eapply CoreApp; [exact Hfn' | exact Harg' | exact Hdm_eq0 | exact Ha_dom0 | exact Hb_cod0 | exact Hbr_allow0
                          | exact Huniv0 | exact Hres' | reflexivity]
        | cbn [cresult_type]; exact Hres_eq
        | cbn [ccomp_demand];
          pose proof (core_derives_lengths D _ _ _ H) as [Hlen_w _];
          pose proof (core_derives_lengths D _ _ _ H0) as [Hlen_ua _];
          rewrite length_app in Hlen_w, Hlen_ua; cbn [ccomp_demand ctype_demand_row length] in Hlen_w, Hlen_ua;
          rewrite (vec_subst_add D (length env_a) z w (vec_scale s u_arg) (length env_b))
            by (try exact Hz_len; try rewrite vec_scale_length; lia);
          rewrite vec_subst_scale; apply branch_rel_add; [exact Hw' | apply branch_rel_scale; exact Hu_arg']
        | cbn [ctype_demand_row];
          pose proof (core_derives_lengths D _ _ _ H0) as [Hlen_ua Hlen_va];
          rewrite length_app in Hlen_ua, Hlen_va; cbn [ccomp_demand ctype_demand_row length] in Hlen_ua, Hlen_va;
          assert (Hbr_z : branch_rel (app_type_arg_demand dom0 (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) arg) u_arg' v_arg')
                            (vec_subst (length env_a) z (app_type_arg_demand dom arg u_arg v_arg))) by
            (eapply branch_rel_app_type_arg_demand; [exact Hdom0 | exact Hu_arg' | exact Hv_arg']);
          rewrite Hz_ty;
          rewrite (vec_subst_add D (length env_a) z (tl b0) (vec_scale r (app_type_arg_demand dom arg u_arg v_arg)) (length env_b));
          [ rewrite vec_subst_scale; apply branch_rel_add; [rewrite vec_subst_tl by lia; apply branch_rel_tl; exact Hbrb | apply branch_rel_scale; exact Hbr_z]
          | exact Hz_len
          | destruct b0; cbn in *; lia
          | rewrite vec_scale_length; eapply app_type_arg_demand_length; [lia | lia] ] ]
    end.
  - (* CLet *)
    lazymatch goal with
    | Hann : CTypeDemand _ ann a_ann, Hrhs_eq : cty_alpha_eq rhs_ty ann,
      Hs : allows (nth_grade u_bod 0) s, Hr : allows (nth_grade v_bod 0) r,
      Hnf : cty_uses_var 0 bod_ty = false |- _ =>
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hann env_a eq_refl) as Hann_safe;
        destruct (subst_ctype_demand D idx z env_a b env_b ann a_ann Hb Hsafe Hidx Hann) as [a_ann' [Ha_ann' Hbra]];
        destruct (IHCoreDerives1 env_a eq_refl Hsafe) as [[rhs_ty' u_rhs' v_rhs'] [Hrhs' [Hrt_rhs [Hu_rhs' Hv_rhs']]]];
        assert (Hsafe1 : cenv_nat_safe ({| cbinder := x; cannotation := ann; ctype_uses := a_ann |} :: env_a) (S (length env_a))) by
          (apply cenv_nat_safe_cons; assumption);
        destruct (IHCoreDerives2 ({| cbinder := x; cannotation := ann; ctype_uses := a_ann |} :: env_a) eq_refl Hsafe1)
          as [[bod_ty1 u_bod1 v_bod1] [Hbod1 [Hrt_bod1 [Hu_bod1 Hv_bod1]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row subst_cidx_cenv length cbinder cannotation ctype_uses app] in Hrt_rhs, Hu_rhs', Hv_rhs', Hrt_bod1, Hu_bod1, Hv_bod1, Hbod1;
        rewrite (lift_cidx_1_S D (length env_a) idx) in Hbod1, Hrt_bod1;
        assert (Hrel1 : cenv_demand_rel
          ({| cbinder := x; cannotation := subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) ann; ctype_uses := a_ann' |}
           :: subst_cidx_cenv idx z env_a ++ env_b)
          ({| cbinder := x; cannotation := subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) ann;
              ctype_uses := vec_subst (length env_a) z a_ann |}
           :: subst_cidx_cenv idx z env_a ++ env_b)) by
          (apply cenv_demand_rel_cons; [apply cenv_demand_rel_refl | apply cty_alpha_eq_refl | exact Ha_ann' | exact Hbra]);
        destruct (core_derives_cenv_rel D ED _ _ _ Hbod1 _ Hrel1) as [[bod_ty2 u_bod2 v_bod2] [Hbod2 [Hrt_bod2 [Hu_bod2 Hv_bod2]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in Hrt_bod2, Hu_bod2, Hv_bod2;
        assert (Hbod_eq : cty_alpha_eq bod_ty2 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) bod_ty)) by
          (eapply cty_alpha_eq_trans; [exact Hrt_bod2 | exact Hrt_bod1]);
        assert (Hcod_safe : cty_uses_kinds true false false false false false false (S (length env_a)) bod_ty = false) by
          (exact (core_derives_nat_safe D b env_b Hb _ _ _ H0 ({| cbinder := x; cannotation := ann; ctype_uses := a_ann |} :: env_a) eq_refl));
        assert (Hnf2 : cty_uses_var 0 bod_ty2 = false) by
          (rewrite (cty_uses_var_alpha_eq D 0 bod_ty2 _ Hbod_eq);
           apply cty_uses_var_subst_cidx_0; [lia | exact Hcod_safe | apply lift_cidx_uses_var_0 | exact Hnf]);
        assert (Hu_tr : branch_rel u_bod2 (vec_subst (S (length env_a)) z u_bod)) by (eapply branch_rel_trans; [exact Hu_bod2 | exact Hu_bod1]);
        assert (Hv_tr : branch_rel v_bod2 (vec_subst (S (length env_a)) z v_bod)) by (eapply branch_rel_trans; [exact Hv_bod2 | exact Hv_bod1]);
        pose proof (core_derives_lengths D _ _ _ H0) as [Hlen_u Hlen_v];
        pose proof (core_derives_lengths D _ _ _ H) as [Hlen_ur Hlen_vr];
        cbn [ccomp_demand ctype_demand_row length] in Hlen_u, Hlen_v, Hlen_ur, Hlen_vr;
        rewrite length_app in Hlen_u, Hlen_v, Hlen_ur, Hlen_vr; cbn [length] in Hlen_u, Hlen_v, Hlen_ur, Hlen_vr;
        assert (Hs2 : allows (nth_grade u_bod2 0) s) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hu_tr) | rewrite vec_subst_nth_lt by lia; exact Hs]);
        assert (Hr2 : allows (nth_grade v_bod2 0) r) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hv_tr) | rewrite vec_subst_nth_lt by lia; exact Hr]);
        eexists; split; [| split; [| split]];
        [ eapply CoreLet;
          [ exact Ha_ann' | exact Hrhs'
          | eapply cty_alpha_eq_trans; [exact Hrt_rhs | apply subst_cidx_alpha_eq; exact Hrhs_eq]
          | exact Hbod2 | exact Hs2 | exact Hr2 | exact Hnf2 ]
        | cbn [cresult_type];
          eapply cty_alpha_eq_trans; [apply cty_alpha_eq_unshift; exact Hbod_eq |];
          rewrite (subst_cidx_in_cty_unshift_0 D bod_ty (lift_cidx 0 (length env_a) idx) (length env_a) Hnf Hcod_safe);
          apply cty_alpha_eq_refl
        | cbn [ccomp_demand];
          rewrite (vec_subst_add D (length env_a) z (tl u_bod) (vec_scale s u_rhs) (length env_b))
            by (try exact Hz_len; try rewrite vec_scale_length; destruct u_bod; cbn in *; lia);
          rewrite vec_subst_scale; apply branch_rel_add; [rewrite vec_subst_tl by lia; apply branch_rel_tl; exact Hu_tr | apply branch_rel_scale; exact Hu_rhs']
        | cbn [ctype_demand_row];
          assert (Hbr_z : branch_rel (app_type_arg_demand (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) ann)
                                        (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) rhs) u_rhs' v_rhs')
                            (vec_subst (length env_a) z (app_type_arg_demand ann rhs u_rhs v_rhs))) by
            (eapply branch_rel_app_type_arg_demand; [apply cty_alpha_eq_refl | exact Hu_rhs' | exact Hv_rhs']);
          rewrite (vec_subst_add D (length env_a) z (tl v_bod) (vec_scale r (app_type_arg_demand ann rhs u_rhs v_rhs)) (length env_b));
          [ rewrite vec_subst_scale; apply branch_rel_add; [rewrite vec_subst_tl by lia; apply branch_rel_tl; exact Hv_tr | apply branch_rel_scale; exact Hbr_z]
          | exact Hz_len
          | destruct v_bod; cbn in *; lia
          | rewrite vec_scale_length; eapply app_type_arg_demand_length; [lia | lia] ] ]
    end.
  - (* CPair *)
    lazymatch goal with
    | Ha : CTypeDemand _ fst_ty a, Hb_snd : CTypeDemand _ snd_ty b0,
      Hr : allows (nth_grade b0 0) r,
      Hf_eq : cty_alpha_eq fst_act fst_ty,
      Happ : app_result_ty fst_ty snd_ty fst_val = Some exp_snd,
      Hs_eq : cty_alpha_eq snd_act exp_snd |- _ =>
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Ha env_a eq_refl) as Hfst_safe;
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hb_snd ({| cbinder := x; cannotation := fst_ty; ctype_uses := a |} :: env_a) eq_refl) as Hsnd_safe;
        cbn [length] in Hsnd_safe;
        destruct (subst_ctype_demand D idx z env_a b env_b fst_ty a Hb Hsafe Hidx Ha) as [a' [Ha' Hbra]];
        assert (Hsafe1 : cenv_nat_safe ({| cbinder := x; cannotation := fst_ty; ctype_uses := a |} :: env_a) (S (length env_a))) by
          (apply cenv_nat_safe_cons; assumption);
        destruct (subst_ctype_demand D idx z ({| cbinder := x; cannotation := fst_ty; ctype_uses := a |} :: env_a) b env_b snd_ty b0 Hb Hsafe1 Hidx Hb_snd)
          as [b' [Hb' Hbrb]];
        cbn [subst_cidx_cenv length cbinder cannotation ctype_uses app] in Hb', Hbrb;
        rewrite (lift_cidx_1_S D (length env_a) idx) in Hb';
        assert (Hb0' : CTypeDemand ({| cbinder := x; cannotation := subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) fst_ty; ctype_uses := a' |}
                                     :: subst_cidx_cenv idx z env_a ++ env_b)
                                   (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) snd_ty) b') by
          (eapply CTypeDemand_alpha_env;
           [| exact Hb']; constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]);
        destruct (IHCoreDerives1 env_a eq_refl Hsafe) as [[fst_act' u_l' v_l'] [Hl' [Hft' [Hu_l' Hv_l']]]];
        destruct (IHCoreDerives2 env_a eq_refl Hsafe) as [[snd_act' u_r' v_r'] [Hr' [Hsd' [Hu_r' Hv_r']]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in Hft', Hu_l', Hv_l', Hsd', Hu_r', Hv_r';
        assert (Hnvar : match fst_ty, fst_val with CUniv _, CVar y => y <> length env_a | _, _ => True end) by
          (destruct fst_ty, fst_val; try exact I;
           lazymatch goal with |- ?y <> _ => destruct (Nat.eq_dec y (length env_a)) as [-> |]; try assumption end;
           inversion H; subst;
           lazymatch goal with Hlk : clookup _ _ = Some ?ee |- _ =>
             assert (Heqb : ee = b) by (unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia; inversion Hlk; reflexivity);
             subst ee; unfold cty_alpha_eq in Hf_eq; rewrite erase_hints_ren, Hb in Hf_eq; cbn in Hf_eq; discriminate
           end);
        assert (Hsnd_tvar : match fst_ty with CUniv _ => cty_uses_kinds false true false false false false false 0 snd_ty = false | _ => True end) by
          (destruct fst_ty; try exact I; eapply ctype_demand_uses_kinds; [exact Hb_snd | reflexivity | unfold flags_allow; rewrite erase_hints_ren; cbn; reflexivity]);
        assert (Hfv_nat : match fst_val with CNatVal i => cidx_uses_kinds true false false false false (length env_a) i = false | _ => True end) by
          (destruct fst_val; try exact I; inversion H; subst;
           lazymatch goal with Hcd : CIdxDemand _ _ _ |- _ => exact (proj1 (cdemand_nat_safe D b env_b Hb) _ _ _ Hcd env_a eq_refl) end);
        assert (Hfv_t : match fst_ty, fst_val with CUniv _, CTypeVal t => cty_uses_kinds true false false false false false false (length env_a) t = false | _, _ => True end) by
          (destruct fst_ty, fst_val; try exact I; inversion H; subst;
           lazymatch goal with Htd : CTypeDemand (env_a ++ b :: env_b) _ _ |- _ => exact (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Htd env_a eq_refl) end);
        destruct (app_result_ty_subst_cidx D (length env_a) (lift_cidx 0 (length env_a) idx) fst_ty snd_ty fst_val exp_snd
                    (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) fst_ty)
                    (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) snd_ty)
                    Hfst_safe Hsnd_safe Hsnd_tvar Hfv_nat Hfv_t Hnvar (cty_alpha_eq_refl _ _) ltac:(rewrite lift_cidx_add; apply cty_alpha_eq_refl) Happ)
          as [exp_snd' [Happ' Hexp_eq]];
        pose proof (ctype_demand_length D _ _ _ Ha) as Hlen_a;
        pose proof (ctype_demand_length D _ _ _ Hb_snd) as Hlen_b;
        cbn [length] in Hlen_a, Hlen_b; rewrite length_app in Hlen_a, Hlen_b; cbn [length] in Hlen_a, Hlen_b;
        assert (Hr'0 : allows (nth_grade b' 0) r) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hbrb) | rewrite vec_subst_nth_lt by lia; exact Hr]);
        eexists; split; [| split; [| split]];
        [ eapply CorePair;
          [ exact Ha' | exact Hb0' | exact Hr'0 | exact Hl'
          | eapply cty_alpha_eq_trans; [exact Hft' | apply subst_cidx_alpha_eq; exact Hf_eq]
          | exact Hr' | exact Happ'
          | eapply cty_alpha_eq_trans; [exact Hsd' | eapply cty_alpha_eq_trans; [apply subst_cidx_alpha_eq; exact Hs_eq | apply cty_alpha_eq_sym; exact Hexp_eq]] ]
        | cbn [cresult_type subst_cidx_in_cty]; rewrite lift_cidx_add; apply cty_alpha_eq_refl
        | cbn [ccomp_demand];
          pose proof (core_derives_lengths D _ _ _ H) as [Hlen_l _];
          pose proof (core_derives_lengths D _ _ _ H0) as [Hlen_r _];
          rewrite length_app in Hlen_l, Hlen_r; cbn [ccomp_demand ctype_demand_row length] in Hlen_l, Hlen_r;
          rewrite (vec_subst_add D (length env_a) z u_l u_r (length env_b)) by lia;
          apply branch_rel_add; assumption
        | cbn [ctype_demand_row];
          rewrite (vec_subst_add D (length env_a) z a (tl b0) (length env_b)) by (destruct b0; cbn in *; lia);
          apply branch_rel_add; [exact Hbra | rewrite vec_subst_tl by lia; apply branch_rel_tl; exact Hbrb] ]
    end.
  - (* CLetPair *)
    lazymatch goal with
    | HA : CTypeDemand _ A a, HB : CTypeDemand _ B b0,
      Hmot : CTypeDemand _ mot v_mot, Hkap : allows (nth_grade v_mot 0) kappa,
      Hexp : exp_mot = spec_pair_body_cty 0 mot, Hmot_eq : cty_alpha_eq act_mot exp_mot,
      Hs1 : allows (nth_grade u_b 1) s, Hs0 : allows (nth_grade u_b 0) s,
      Hdep : match pr with CPair _ _ _ _ _ _ => _ | CVar _ => _ | _ => _ end,
      Hres : res_ty = spec_pair_subj_cty pr mot |- _ =>
        destruct (IHCoreDerives1 env_a eq_refl Hsafe) as [[prt' w' v_p'] [Hpr' [Hprt [Hw' Hv_p']]]];
        cbn [cresult_type ccomp_demand ctype_demand_row subst_cidx_in_cty] in Hprt, Hw', Hv_p';
        destruct (cty_alpha_eq_CSigma_inv D prt' z0 r
                    (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) A)
                    (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) B) Hprt)
          as [z1 [A0 [B0 [-> [HA0 HB0]]]]];
        rewrite <- (lift_cidx_1_S D (length env_a) idx) in HB0;
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ HA env_a eq_refl) as HA_safe;
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ HB ({| cbinder := x; cannotation := A; ctype_uses := a |} :: env_a) eq_refl) as HB_safe;
        cbn [length] in HB_safe;
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hmot ({| cbinder := 0; cannotation := CSigma z0 r A B; ctype_uses := vec_add a (tl b0) |} :: env_a) eq_refl) as Hmot_safe;
        cbn [length] in Hmot_safe;
        destruct (subst_ctype_demand D idx z env_a b env_b A a Hb Hsafe Hidx HA) as [a' [Ha' Hbra]];
        assert (HA0' : CTypeDemand (subst_cidx_cenv idx z env_a ++ env_b) A0 a') by
          (eapply CTypeDemand_alpha_ty; [exact Ha' | apply cty_alpha_eq_sym; exact HA0]);
        assert (Hsafe_A : cenv_nat_safe ({| cbinder := x; cannotation := A; ctype_uses := a |} :: env_a) (S (length env_a))) by
          (apply cenv_nat_safe_cons; assumption);
        destruct (subst_ctype_demand D idx z ({| cbinder := x; cannotation := A; ctype_uses := a |} :: env_a) b env_b B b0 Hb Hsafe_A Hidx HB)
          as [b' [Hb' Hbrb]];
        cbn [subst_cidx_cenv length cbinder cannotation ctype_uses app] in Hb', Hbrb;
        assert (HB0' : CTypeDemand ({| cbinder := x; cannotation := A0; ctype_uses := a' |} :: subst_cidx_cenv idx z env_a ++ env_b) B0 b') by
          (eapply CTypeDemand_alpha; cycle 2;
           [ exact Hb' | apply cty_alpha_eq_sym; exact HB0
           | constructor; [cbn; apply cty_alpha_eq_sym; exact HA0 | apply cenv_alpha_eq_refl] ]);
        assert (Hsafe_sig : cenv_nat_safe ({| cbinder := 0; cannotation := CSigma z0 r A B; ctype_uses := vec_add a (tl b0) |} :: env_a) (S (length env_a))) by
          (apply cenv_nat_safe_cons; [cbn; rewrite HA_safe, HB_safe; reflexivity | exact Hsafe]);
        destruct (subst_ctype_demand D idx z ({| cbinder := 0; cannotation := CSigma z0 r A B; ctype_uses := vec_add a (tl b0) |} :: env_a) b env_b mot v_mot Hb Hsafe_sig Hidx Hmot)
          as [v_mot' [Hv_mot' Hbr_mot]];
        cbn [subst_cidx_cenv length cbinder cannotation ctype_uses app] in Hv_mot', Hbr_mot;
        assert (Hv_mot0 : CTypeDemand ({| cbinder := 0; cannotation := CSigma z1 r A0 B0; ctype_uses := vec_add a' (tl b') |} :: subst_cidx_cenv idx z env_a ++ env_b)
                                      (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) v_mot') by
          (eapply CTypeDemand_alpha_env;
           [| exact Hv_mot'];
           constructor; [cbn; unfold cty_alpha_eq in *; cbn; rewrite <- (lift_cidx_1_S D (length env_a) idx); rewrite HA0, HB0; reflexivity | apply cenv_alpha_eq_refl]);
        assert (Hsafe_B : cenv_nat_safe ({| cbinder := y; cannotation := B; ctype_uses := b0 |} :: {| cbinder := x; cannotation := A; ctype_uses := a |} :: env_a) (S (S (length env_a)))) by
          (apply cenv_nat_safe_cons; [exact HB_safe | exact Hsafe_A]);
        destruct (IHCoreDerives2 ({| cbinder := y; cannotation := B; ctype_uses := b0 |} :: {| cbinder := x; cannotation := A; ctype_uses := a |} :: env_a) eq_refl Hsafe_B)
          as [[act_mot1 u_b1 v_b1] [Hb1 [Hact1 [Hu_b1 Hv_b1]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row subst_cidx_cenv length cbinder cannotation ctype_uses app] in Hb1, Hact1, Hu_b1, Hv_b1;
        rewrite (lift_cidx_2_SS D (length env_a) idx) in Hb1, Hact1;
        assert (Hrel_B : cenv_demand_rel
          ({| cbinder := y; cannotation := B0; ctype_uses := b' |} :: {| cbinder := x; cannotation := A0; ctype_uses := a' |} :: subst_cidx_cenv idx z env_a ++ env_b)
          ({| cbinder := y; cannotation := subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) B;
              ctype_uses := vec_subst (S (length env_a)) z b0 |}
           :: {| cbinder := x; cannotation := subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) A;
                 ctype_uses := vec_subst (length env_a) z a |}
           :: subst_cidx_cenv idx z env_a ++ env_b)) by
          (apply cenv_demand_rel_cons;
           [ apply cenv_demand_rel_cons; [apply cenv_demand_rel_refl | exact HA0 | exact HA0' | exact Hbra]
           | exact HB0
           | exact HB0'
           | exact Hbrb ]);
        destruct (core_derives_cenv_rel D ED _ _ _ Hb1 _ Hrel_B) as [[act_mot2 u_b2 v_b2] [Hb2 [Hact2 [Hu_b2 Hv_b2]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in Hact2, Hu_b2, Hv_b2;
        assert (Hu_tr : branch_rel u_b2 (vec_subst (S (S (length env_a))) z u_b)) by (eapply branch_rel_trans; [exact Hu_b2 | exact Hu_b1]);
        assert (Hact_tr : cty_alpha_eq act_mot2 (subst_cidx_in_cty (S (S (length env_a))) (lift_cidx 0 2 (lift_cidx 0 (length env_a) idx)) act_mot)) by
          (eapply cty_alpha_eq_trans; [exact Hact2 | exact Hact1]);
        assert (Hspec_body : subst_cidx_in_cty (S (S (length env_a))) (lift_cidx 0 2 (lift_cidx 0 (length env_a) idx)) (spec_pair_body_cty 0 mot) =
                             spec_pair_body_cty 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot)) by
          (rewrite <- (lift_cidx_2_SS D (length env_a) idx), (lift_cidx_1_S D (S (length env_a)) idx);
           apply subst_cidx_spec_pair_body; [lia | rewrite (lift_cidx_1_S D (length env_a) idx); apply cidx_uses_kinds_lift_c | exact Hmot_safe]);
        assert (Hmot_eq2 : cty_alpha_eq act_mot2 (spec_pair_body_cty 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot))) by
          (eapply cty_alpha_eq_trans; [exact Hact_tr |]; rewrite <- Hspec_body, <- Hexp; apply subst_cidx_alpha_eq; exact Hmot_eq);
        pose proof (ctype_demand_length D _ _ _ Hmot) as Hlen_vm;
        pose proof (core_derives_lengths D _ _ _ H) as [Hlen_w _];
        pose proof (core_derives_lengths D _ _ _ H0) as [Hlen_ub _];
        cbn [ccomp_demand ctype_demand_row length] in Hlen_vm, Hlen_w, Hlen_ub;
        rewrite length_app in Hlen_vm, Hlen_w, Hlen_ub; cbn [length] in Hlen_vm, Hlen_w, Hlen_ub;
        assert (Hkap2 : allows (nth_grade v_mot' 0) kappa) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hbr_mot) | rewrite vec_subst_nth_lt by lia; exact Hkap]);
        assert (Hs1_2 : allows (nth_grade u_b2 1) s) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 1 Hu_tr) | rewrite vec_subst_nth_lt by lia; exact Hs1]);
        assert (Hs0_2 : allows (nth_grade u_b2 0) s) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hu_tr) | rewrite vec_subst_nth_lt by lia; exact Hs0]);
        assert (Hmot_nf_fn : cty_uses_var 0 mot = false ->
                  cty_uses_var 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) = false) by
          (intro Hnf; apply cty_uses_var_subst_cidx_0; [lia | exact Hmot_safe | rewrite (lift_cidx_1_S D (length env_a) idx); apply lift_cidx_uses_var_0 | exact Hnf]);
        assert (Hdep2 : match subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) pr with
                        | CPair _ _ _ _ fv sv => match term_as_cidx fv, term_as_cidx sv, cty_non_univ A0, cty_non_univ B0 with Some _, Some _, true, true => True | _, _, _, _ => cty_uses_var 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) = false end
                        | CVar _ => True
                        | _ => cty_uses_var 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) = false
                        end) by
          (destruct pr; cbn [subst_cidx_in_cterm]; try (apply Hmot_nf_fn; exact Hdep);
           [ lazymatch goal with |- match (if ?nv =? _ then _ else _) with _ => _ end =>
               destruct (Nat.eq_dec nv (length env_a)) as [-> | Hne];
               [ exfalso; inversion H; subst;
                 lazymatch goal with Hlk : clookup _ _ = Some ?ee, Heq : ren_cty _ (cannotation ?ee) = CSigma _ _ _ _ |- _ =>
                   unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia;
                   inversion Hlk; subst ee; rewrite Hb in Heq; cbn in Heq; discriminate
                 end
               | rewrite (proj2 (Nat.eqb_neq _ _) Hne); destruct (Nat.ltb_spec nv (length env_a)); exact I ]
             end
           | destruct (term_as_cidx pr1) eqn:E1; [destruct (term_as_cidx pr2) eqn:E2;
               [ rewrite (cty_non_univ_alpha _ _ _ HA0), (cty_non_univ_alpha _ _ _ HB0), !cty_non_univ_subst_cidx;
                 destruct pr1, pr2; cbn in E1, E2 |- *; try discriminate;
                 repeat (destruct (_ =? _) || destruct (_ <? _)); cbn;
                 destruct (cty_non_univ A), (cty_non_univ B); try exact I; apply Hmot_nf_fn; exact Hdep
               | rewrite (term_as_cidx_subst_none _ _ _ _ E2); destruct (term_as_cidx (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) pr1)), (cty_non_univ A0), (cty_non_univ B0); apply Hmot_nf_fn; exact Hdep ]
               | rewrite (term_as_cidx_subst_none _ _ _ _ E1); destruct (term_as_cidx (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) pr2)), (cty_non_univ A0), (cty_non_univ B0); apply Hmot_nf_fn; exact Hdep ] ]);
        assert (Hres_eq : cty_alpha_eq (spec_pair_subj_cty (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) pr)
                                         (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot))
                            (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) res_ty)) by
          (rewrite Hres; destruct pr; unfold spec_pair_subj_cty; cbn [subst_cidx_in_cterm];
            try (rewrite (subst_cidx_in_cty_unshift_0 D mot (lift_cidx 0 (length env_a) idx) (length env_a) Hdep Hmot_safe), <- (lift_cidx_1_S D (length env_a) idx); apply cty_alpha_eq_refl);
           [ lazymatch goal with |- context [if ?nv =? _ then _ else _] =>
               destruct (Nat.eq_dec nv (length env_a)) as [-> | Hne];
               [ exfalso; inversion H; subst;
                 lazymatch goal with Hlk : clookup _ _ = Some ?ee, Heq : ren_cty _ (cannotation ?ee) = CSigma _ _ _ _ |- _ =>
                   unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia;
                   inversion Hlk; subst ee; rewrite Hb in Heq; cbn in Heq; discriminate
                 end
               | rewrite (proj2 (Nat.eqb_neq _ _) Hne);
                 destruct (Nat.ltb_spec nv (length env_a)) as [Hlt | Hge];
                 idtac;
                 idtac;
                 pose proof (subst_cidx_ren_var_comm D mot (lift_cidx 0 (length env_a) idx) nv (length env_a) Hne Hmot_safe) as Hrv;
                 rw_nat_bool_in Hrv; rewrite <- (lift_cidx_1_S D (length env_a) idx) in Hrv; rewrite Hrv; apply cty_alpha_eq_refl ]
             end
           | destruct (term_as_cidx pr1) eqn:E1; [destruct (term_as_cidx pr2) eqn:E2 |];
             [ inversion H; subst;
               lazymatch goal with
               | H_e1 : term_as_cidx ?p1 = Some ?cc1, H_e2 : term_as_cidx ?p2 = Some ?cc2,
                 Hdv1 : CoreDerives _ ?p1 _, Hdv2 : CoreDerives _ ?p2 _ |- _ =>
                   destruct (term_as_cidx_subst_some D b env_a env_b p1 _ cc1 (lift_cidx 0 (length env_a) idx) Hb Hdv1 H_e1) as [Hc1' ->];
                   destruct (term_as_cidx_subst_some D b env_a env_b p2 _ cc2 (lift_cidx 0 (length env_a) idx) Hb Hdv2 H_e2) as [Hc2' ->];
                   pose proof (subst_cidx_subst_pair_comm_gen D mot cc1 cc2 (lift_cidx 0 (length env_a) idx) 0 (length env_a)
                                 ltac:(right; eapply cdemand_not_nat_idx0_safe; cycle 1; [exact Hmot | cbn; discriminate]) Hc1' Hc2' ltac:(cbn; exact Hmot_safe)) as Hcm;
                   cbn [Nat.add subst_cidx_in_cty] in Hcm; rewrite ?lift_cidx_0_0, ?lift_cty_0_0, <- (lift_cidx_1_S D (length env_a) idx) in Hcm; rewrite Hcm; apply cty_alpha_eq_refl
               end
             | rewrite (term_as_cidx_subst_none _ _ _ _ E2); destruct (term_as_cidx (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) pr1));
               rewrite (subst_cidx_in_cty_unshift_0 D mot (lift_cidx 0 (length env_a) idx) (length env_a) Hdep Hmot_safe), <- (lift_cidx_1_S D (length env_a) idx); apply cty_alpha_eq_refl
             | rewrite (term_as_cidx_subst_none _ _ _ _ E1); destruct (term_as_cidx (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) pr2));
               rewrite (subst_cidx_in_cty_unshift_0 D mot (lift_cidx 0 (length env_a) idx) (length env_a) Hdep Hmot_safe), <- (lift_cidx_1_S D (length env_a) idx); apply cty_alpha_eq_refl ] ]);
        eexists; rewrite <- (lift_cidx_1_S D (length env_a) idx); split; [| split; [| split]];
        [ eapply CoreLetPair;
          [ exact Hpr' | exact HA0' | exact HB0' | exact Hv_mot0 | exact Hkap2 | exact Hb2
          | reflexivity | exact Hmot_eq2 | exact Hs1_2 | exact Hs0_2 | exact Hdep2 | reflexivity ]
        | cbn [cresult_type]; exact Hres_eq
        | cbn [ccomp_demand];
          rewrite (vec_subst_add D (length env_a) z (tl (tl u_b)) (vec_scale s w) (length env_b))
            by (try exact Hz_len; try rewrite vec_scale_length; destruct u_b as [| ? [| ? ?]]; cbn in *; lia);
          rewrite vec_subst_scale; apply branch_rel_add;
          [ rewrite !vec_subst_tl by (destruct u_b; cbn in *; lia); apply branch_rel_tl, branch_rel_tl; exact Hu_tr
          | apply branch_rel_scale; exact Hw' ]
        | cbn [ctype_demand_row];
          rewrite (vec_subst_add D (length env_a) z (tl v_mot) (vec_scale kappa w) (length env_b))
            by (try exact Hz_len; try rewrite vec_scale_length; destruct v_mot; cbn in *; lia);
          rewrite vec_subst_scale; apply branch_rel_add;
          [ rewrite vec_subst_tl by lia; apply branch_rel_tl; exact Hbr_mot | apply branch_rel_scale; exact Hw' ] ]
    end.
  - (* CorePromote *)
    destruct (IHCoreDerives env_a eq_refl Hsafe) as [[A' u' v'] [Hpv' [HA' [Hu' Hv']]]].
    cbn [cresult_type ccomp_demand ctype_demand_row] in HA', Hu', Hv'.
    eexists; split; [| split; [| split]];
    [ apply CorePromote; exact Hpv'
    | cbn [cresult_type subst_cidx_in_cty]; unfold cty_alpha_eq in *; cbn; rewrite HA'; reflexivity
    | cbn [ccomp_demand]; rewrite vec_subst_scale; apply branch_rel_scale; exact Hu'
    | cbn [ctype_demand_row]; exact Hv' ].
  - (* CoreLetBox *)
    lazymatch goal with
    | HA : CTypeDemand _ A a, Hmot : CTypeDemand _ mot v_mot, Hkap : allows (nth_grade v_mot 0) kappa,
      Hexp : exp_mot = spec_box_body_cty q 0 mot, Hmot_eq : cty_alpha_eq act_mot exp_mot,
      Hwq : allows (nth_grade w 0) q, Hbw : allows (nth_grade bw 0) (mul q kappa),
      Hdep : context [cty_uses_var 0 mot = false],
      Hres : res_ty = spec_box_subj_cty box_term mot,
      Hzty : ?z_ty = _ |- context [vec_scale _ ?z_ty] =>
        destruct (IHCoreDerives1 env_a eq_refl Hsafe) as [[bt' zb' vz'] [Hbx' [Hbt [Hzb' Hvz']]]];
        cbn [cresult_type ccomp_demand ctype_demand_row subst_cidx_in_cty] in Hbt, Hzb', Hvz';
        destruct (cty_alpha_eq_CBox_inv D bt' q (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) A) Hbt)
          as [A0 [-> HA0]];
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ HA env_a eq_refl) as HA_safe;
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hmot ({| cbinder := 0; cannotation := CBox q A; ctype_uses := a |} :: env_a) eq_refl) as Hmot_safe;
        cbn [length] in Hmot_safe;
        destruct (subst_ctype_demand D idx z env_a b env_b A a Hb Hsafe Hidx HA) as [a' [Ha' Hbra]];
        assert (HA0' : CTypeDemand (subst_cidx_cenv idx z env_a ++ env_b) A0 a') by
          (eapply CTypeDemand_alpha_ty; [exact Ha' | apply cty_alpha_eq_sym; exact HA0]);
        assert (Hsafe_box : cenv_nat_safe ({| cbinder := 0; cannotation := CBox q A; ctype_uses := a |} :: env_a) (S (length env_a))) by
          (apply cenv_nat_safe_cons; [cbn; exact HA_safe | exact Hsafe]);
        destruct (subst_ctype_demand D idx z ({| cbinder := 0; cannotation := CBox q A; ctype_uses := a |} :: env_a) b env_b mot v_mot Hb Hsafe_box Hidx Hmot)
          as [v_mot' [Hv_mot' Hbr_mot]];
        cbn [subst_cidx_cenv length cbinder cannotation ctype_uses app] in Hv_mot', Hbr_mot;
        assert (Hv_mot0 : CTypeDemand ({| cbinder := 0; cannotation := CBox q A0; ctype_uses := a' |} :: subst_cidx_cenv idx z env_a ++ env_b)
                                      (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) v_mot') by
          (eapply CTypeDemand_alpha_env;
           [| exact Hv_mot' ];
           constructor; [cbn; unfold cty_alpha_eq in *; cbn; rewrite HA0; reflexivity | apply cenv_alpha_eq_refl]);
        assert (Hsafe_A : cenv_nat_safe ({| cbinder := x; cannotation := A; ctype_uses := a |} :: env_a) (S (length env_a))) by
          (apply cenv_nat_safe_cons; assumption);
        destruct (IHCoreDerives2 ({| cbinder := x; cannotation := A; ctype_uses := a |} :: env_a) eq_refl Hsafe_A)
          as [[act_mot1 w1 bw1] [Hb1 [Hact1 [Hw1 Hbw1]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row subst_cidx_cenv length cbinder cannotation ctype_uses app] in Hb1, Hact1, Hw1, Hbw1;
        rewrite (lift_cidx_1_S D (length env_a) idx) in Hb1, Hact1;
        assert (Hrel_A : cenv_demand_rel
          ({| cbinder := x; cannotation := A0; ctype_uses := a' |} :: subst_cidx_cenv idx z env_a ++ env_b)
          ({| cbinder := x; cannotation := subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) A;
              ctype_uses := vec_subst (length env_a) z a |}
           :: subst_cidx_cenv idx z env_a ++ env_b)) by
          (apply cenv_demand_rel_cons; [apply cenv_demand_rel_refl | exact HA0 | exact HA0' | exact Hbra]);
        destruct (core_derives_cenv_rel D ED _ _ _ Hb1 _ Hrel_A) as [[act_mot2 w2 bw2] [Hb2 [Hact2 [Hw2 Hbw2]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in Hact2, Hw2, Hbw2;
        assert (Hw_tr : branch_rel w2 (vec_subst (S (length env_a)) z w)) by (eapply branch_rel_trans; [exact Hw2 | exact Hw1]);
        assert (Hbw_tr : branch_rel bw2 (vec_subst (S (length env_a)) z bw)) by (eapply branch_rel_trans; [exact Hbw2 | exact Hbw1]);
        assert (Hact_tr : cty_alpha_eq act_mot2 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) act_mot)) by
          (eapply cty_alpha_eq_trans; [exact Hact2 | exact Hact1]);
        assert (Hspec_body : subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) (spec_box_body_cty q 0 mot) =
                             spec_box_body_cty q 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot)) by
          (rewrite (lift_cidx_1_S D (length env_a) idx);
           apply subst_cidx_spec_box_body; [lia | exact Hmot_safe]);
        assert (Hmot_eq2 : cty_alpha_eq act_mot2 (spec_box_body_cty q 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot))) by
          (eapply cty_alpha_eq_trans; [exact Hact_tr |]; rewrite <- Hspec_body, <- Hexp; apply subst_cidx_alpha_eq; exact Hmot_eq);
        pose proof (ctype_demand_length D _ _ _ Hmot) as Hlen_vm;
        pose proof (core_derives_lengths D _ _ _ H) as [Hlen_zb Hlen_vz];
        pose proof (core_derives_lengths D _ _ _ H0) as [Hlen_w Hlen_bw];
        cbn [ccomp_demand ctype_demand_row length] in Hlen_vm, Hlen_zb, Hlen_vz, Hlen_w, Hlen_bw;
        rewrite length_app in Hlen_vm, Hlen_zb, Hlen_vz, Hlen_w, Hlen_bw; cbn [length] in Hlen_vm, Hlen_zb, Hlen_vz, Hlen_w, Hlen_bw;
        assert (Hkap2 : allows (nth_grade v_mot' 0) kappa) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hbr_mot) | rewrite vec_subst_nth_lt by lia; exact Hkap]);
        assert (Hwq2 : allows (nth_grade w2 0) q) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hw_tr) | rewrite vec_subst_nth_lt by lia; exact Hwq]);
        assert (Hbw2_a : allows (nth_grade bw2 0) (mul q kappa)) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hbw_tr) | rewrite vec_subst_nth_lt by lia; exact Hbw]);
        assert (Hmot_nf_fn : cty_uses_var 0 mot = false ->
                  cty_uses_var 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) = false) by
          (intro Hnf; apply cty_uses_var_subst_cidx_0; [lia | exact Hmot_safe | rewrite (lift_cidx_1_S D (length env_a) idx); apply lift_cidx_uses_var_0 | exact Hnf]);
        assert (Hbx_not_var : forall yb, box_term = CVar yb -> yb <> length env_a) by
          (intros yb -> ->; inversion H; subst;
           lazymatch goal with Hlk : clookup _ _ = Some ?ee, Heq : ren_cty _ (cannotation ?ee) = CBox _ _ |- _ =>
             assert (Heqb : ee = b) by (unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia; inversion Hlk; reflexivity);
             subst ee; rewrite Hb in Heq; cbn in Heq; discriminate
           end);
        assert (Hdep2 : match subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) box_term with
                        | CPromote _ (CNatVal _) | CPromote _ (CTypeVal _) | CPromote _ (CVar _) | CVar _ => True
                        | _ => cty_uses_var 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) = false
                        end) by
          (destruct box_term; cbn [subst_cidx_in_cterm]; try (apply Hmot_nf_fn; exact Hdep);
           [ lazymatch goal with |- match (if ?nv =? _ then _ else _) with _ => _ end =>
               destruct (Nat.eq_dec nv (length env_a)) as [Heqn | Hne];
               [ exfalso; exact (Hbx_not_var nv eq_refl Heqn)
               | rewrite (proj2 (Nat.eqb_neq _ _) Hne); destruct (Nat.ltb_spec nv (length env_a)); exact I ]
             end
           | destruct box_term; cbn [subst_cidx_in_cterm]; try (apply Hmot_nf_fn; exact Hdep); try exact I;
             repeat (destruct (_ =? _) || destruct (_ <? _)); exact I ]);
        assert (Hres_eq : cty_alpha_eq (spec_box_subj_cty (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) box_term)
                                         (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot))
                            (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) res_ty)) by
          (rewrite Hres; destruct box_term; unfold spec_box_subj_cty; cbn [subst_cidx_in_cterm];
            try (rewrite (subst_cidx_in_cty_unshift_0 D mot (lift_cidx 0 (length env_a) idx) (length env_a) Hdep Hmot_safe), <- (lift_cidx_1_S D (length env_a) idx); apply cty_alpha_eq_refl);
           [ lazymatch goal with |- context [if ?nv =? _ then _ else _] =>
               destruct (Nat.eq_dec nv (length env_a)) as [Heqn | Hne]; [exfalso; exact (Hbx_not_var nv eq_refl Heqn) |];
               rewrite (proj2 (Nat.eqb_neq _ _) Hne); destruct (Nat.ltb_spec nv (length env_a)) as [Hlt | Hge];
               idtac;
               idtac;
               pose proof (subst_cidx_ren_var_comm D mot (lift_cidx 0 (length env_a) idx) nv (length env_a) Hne Hmot_safe) as Hrv;
               rw_nat_bool_in Hrv; rewrite <- (lift_cidx_1_S D (length env_a) idx) in Hrv; rewrite Hrv; apply cty_alpha_eq_refl
             end
           | destruct box_term; cbn [subst_cidx_in_cterm];
             try (rewrite (subst_cidx_in_cty_unshift_0 D mot (lift_cidx 0 (length env_a) idx) (length env_a) Hdep Hmot_safe), <- (lift_cidx_1_S D (length env_a) idx); apply cty_alpha_eq_refl);
             [ inversion H; subst;
               lazymatch goal with Hdv : CoreDerives _ (CVar ?nv) _ |- _ =>
                 inversion Hdv; subst;
                 destruct (Nat.eq_dec nv (length env_a)) as [-> | Hne];
                 [ rewrite Nat.ltb_irrefl, Nat.eqb_refl; cbn [subst_cidx_in_cterm];
                   assert (Hm0 : cty_uses_kinds false false false true false false false 0 mot = false) by
                     (lazymatch goal with Hlk : clookup _ _ = Some ?ee |- _ =>
                        unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia; inversion Hlk; subst;
                        rewrite Hb in Hmot; cbn [cannotation ren_cty] in Hmot;
                        eapply cdemand_box_nat_safe; cycle 1; [exact Hmot | cbn; reflexivity]
                      end);
                   pose proof (subst_cidx_box_var_to_nat_gen D mot q (lift_cidx 0 (length env_a) idx) 0 (length env_a) Hm0 Hmot_safe) as Hbvn;
                   cbn in Hbvn; rewrite lift_cidx_0_0, <- (lift_cidx_1_S D (length env_a) idx) in Hbvn;
                   replace (r_var 0 (length env_a)) with (Nat.iter 0 ren_shift (fun i => match i with 0 => length env_a | S i' => i' end)) in Hbvn by reflexivity;
                   unfold subst_var_in_cty; rewrite Hbvn; apply cty_alpha_eq_refl
                 | rewrite (proj2 (Nat.eqb_neq _ _) Hne);
                   destruct (Nat.ltb_spec nv (length env_a)) as [Hlt | Hge];
                   idtac;
                   idtac;
                   pose proof (spec_box_body_uses_kinds D q 0 mot (S (length env_a)) ltac:(lia) Hmot_safe) as Hsb_safe;
                   pose proof (subst_cidx_ren_var_comm D (spec_box_body_cty q 0 mot) (lift_cidx 0 (length env_a) idx) nv (length env_a) Hne Hsb_safe) as Hrv;
                   rw_nat_bool_in Hrv; rewrite Hrv, <- (lift_cidx_1_S D (length env_a) idx) in *; rewrite Hspec_body; apply cty_alpha_eq_refl ]
               end
             | inversion H; subst;
               lazymatch goal with Hdv : CoreDerives _ (CNatVal ?ii) _ |- _ =>
                 inversion Hdv; subst;
                 lazymatch goal with Hcd : CIdxDemand _ ?ii _ |- _ =>
                   pose proof (proj1 (cdemand_nat_safe D b env_b Hb) _ _ _ Hcd env_a eq_refl) as Hi_safe;
                   pose proof (subst_cidx_subst_box_nat_comm_gen D mot q ii (lift_cidx 0 (length env_a) idx) 0 (length env_a) ltac:(right; eapply cdemand_not_nat_idx0_safe; cycle 1; [exact Hmot | cbn; discriminate]) Hi_safe ltac:(cbn; exact Hmot_safe)) as Hcm;
                   cbn [Nat.add subst_cidx_in_cty] in Hcm; rewrite ?lift_cidx_0_0, ?lift_cty_0_0, <- (lift_cidx_1_S D (length env_a) idx) in Hcm; rewrite Hcm; apply cty_alpha_eq_refl
                 end
               end
             | inversion H; subst;
               lazymatch goal with Hdv : CoreDerives _ (CTypeVal ?tt) _ |- _ =>
                 inversion Hdv; subst;
                 lazymatch goal with Htd : CTypeDemand (env_a ++ b :: env_b) ?tt _ |- _ =>
                   pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Htd env_a eq_refl) as HT_safe;
                   pose proof (subst_cidx_subst_box_ty_comm_gen D mot tt q (lift_cidx 0 (length env_a) idx) 0 (length env_a) ltac:(right; eapply cdemand_not_nat_idx0_safe; cycle 1; [exact Hmot | cbn; discriminate]) HT_safe ltac:(cbn; exact Hmot_safe)) as Hcm;
                   cbn [Nat.add subst_cidx_in_cty] in Hcm; rewrite ?lift_cidx_0_0, ?lift_cty_0_0, <- (lift_cidx_1_S D (length env_a) idx) in Hcm; rewrite Hcm; apply cty_alpha_eq_refl
                 end
               end ] ]);
        eexists; rewrite <- (lift_cidx_1_S D (length env_a) idx); split; [| split; [| split]];
        [ rewrite <- (lift_cidx_1_S D (length env_a) idx) in Hb2; eapply CoreLetBox;
          [ exact Hbx' | exact HA0' | exact Hv_mot0 | exact Hkap2 | exact Hb2
          | reflexivity | exact Hmot_eq2 | exact Hwq2 | exact Hbw2_a | exact Hdep2 | reflexivity | reflexivity ]
        | cbn [cresult_type]; exact Hres_eq
        | cbn [ccomp_demand];
          rewrite (vec_subst_add D (length env_a) z (tl w) z_b (length env_b)) by (destruct w; cbn in *; lia);
          apply branch_rel_add; [rewrite vec_subst_tl by lia; apply branch_rel_tl; exact Hw_tr | exact Hzb']
        | cbn [ctype_demand_row];
          assert (Hzty' : branch_rel
            (match subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) box_term with
             | CPromote q' (CTypeVal _) => vec_scale q' vz' | _ => zb' end)
            (vec_subst (length env_a) z z_ty)) by
            (rewrite Hzty; destruct box_term; cbn [subst_cidx_in_cterm]; try exact Hzb';
             [ repeat (destruct (_ =? _) || destruct (_ <? _)); exact Hzb'
             | destruct box_term; cbn [subst_cidx_in_cterm]; try exact Hzb';
               [ repeat (destruct (_ =? _) || destruct (_ <? _)); exact Hzb'
               | rewrite vec_subst_scale; apply branch_rel_scale; exact Hvz' ] ]);
          assert (Hlen_zty : length z_ty = length env_a + S (length env_b)) by
            (rewrite Hzty; destruct box_term; try exact Hlen_zb;
             lazymatch goal with |- length (match ?inn with _ => _ end) = _ =>
               destruct inn; try exact Hlen_zb; rewrite vec_scale_length; exact Hlen_vz
             end);
          rewrite (vec_subst_add D (length env_a) z (tl v_mot) (vec_scale kappa z_ty) (length env_b))
            by (try exact Hz_len; try rewrite vec_scale_length; destruct v_mot; cbn in *; lia);
          rewrite vec_subst_scale; apply branch_rel_add;
          [ rewrite vec_subst_tl by lia; apply branch_rel_tl; exact Hbr_mot | apply branch_rel_scale; exact Hzty' ] ]
    end.
  - (* CoreInl *)
    lazymatch goal with
    | Hrhs : CTypeDemand _ rhs_ty b0 |- _ =>
        destruct (IHCoreDerives env_a eq_refl Hsafe) as [[A' u' a'] [Hv' [HA' [Hu' Ha']]]];
        destruct (subst_ctype_demand D idx z env_a b env_b rhs_ty b0 Hb Hsafe Hidx Hrhs) as [b' [Hb' Hbrb]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in HA', Hu', Ha';
        eexists; split; [| split; [| split]];
        [ eapply CoreInl; [exact Hv' | exact Hb']
        | cbn [cresult_type subst_cidx_in_cty]; unfold cty_alpha_eq in *; cbn; rewrite HA'; reflexivity
        | cbn [ccomp_demand]; exact Hu'
        | cbn [ctype_demand_row];
          pose proof (core_derives_lengths D _ _ _ H) as [_ Hlen_a];
          pose proof (ctype_demand_length D _ _ _ Hrhs) as Hlen_b;
          rewrite length_app in Hlen_a, Hlen_b; cbn [ccomp_demand ctype_demand_row length] in Hlen_a, Hlen_b;
          rewrite (vec_subst_add D (length env_a) z a b0 (length env_b)) by lia;
          apply branch_rel_add; assumption ]
    end.
  - (* CoreInr *)
    lazymatch goal with
    | Hlhs : CTypeDemand _ lhs_ty ?a_r |- context [vec_add ?a_r ?b_r] =>
        destruct (subst_ctype_demand D idx z env_a b env_b lhs_ty a_r Hb Hsafe Hidx Hlhs) as [a' [Ha' Hbra]];
        destruct (IHCoreDerives env_a eq_refl Hsafe) as [[B' u' b'] [Hv' [HB' [Hu' Hb']]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in HB', Hu', Hb';
        eexists; split; [| split; [| split]];
        [ eapply CoreInr; [exact Ha' | exact Hv']
        | cbn [cresult_type subst_cidx_in_cty]; unfold cty_alpha_eq in *; cbn; rewrite HB'; reflexivity
        | cbn [ccomp_demand]; exact Hu'
        | cbn [ctype_demand_row];
          pose proof (ctype_demand_length D _ _ _ Hlhs) as Hlen_a;
          pose proof (core_derives_lengths D _ _ _ H) as [_ Hlen_b];
          cbn [ccomp_demand ctype_demand_row length] in Hlen_a, Hlen_b;
          rewrite length_app in Hlen_a, Hlen_b; cbn [length] in Hlen_a, Hlen_b;
          rewrite (vec_subst_add D (length env_a) z a_r b_r (length env_b)) by lia;
          apply branch_rel_add; assumption ]
    end.
  - (* CoreMatchSum *)
    lazymatch goal with
    | Hsne : s <> zero, HA : CTypeDemand _ A a, HB : CTypeDemand _ B b0,
      Hmot : CTypeDemand _ mot v_mot, Hkap : allows (nth_grade v_mot 0) kappa,
      Ht1 : cty_alpha_eq t1 (spec_sum_branch_cty true 0 mot),
      Ht2 : cty_alpha_eq t2 (spec_sum_branch_cty false 0 mot),
      Hs1 : allows (nth_grade u1 0) s, Hs2 : allows (nth_grade u2 0) s,
      Hbv : BranchVec (tl u1) (tl u2) u_br,
      Hdep : context [cty_uses_var 0 mot = false],
      Hres : res_ty = spec_sum_subj_cty scrut mot |- _ =>
        destruct (IHCoreDerives1 env_a eq_refl Hsafe) as [[srt' w' vs'] [Hscr' [Hsrt [Hw' Hvs']]]];
        cbn [cresult_type ccomp_demand ctype_demand_row subst_cidx_in_cty] in Hsrt, Hw', Hvs';
        destruct (cty_alpha_eq_CSum_inv D srt'
                    (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) A)
                    (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) B) Hsrt)
          as [A0 [B0 [-> [HA0 HB0]]]];
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ HA env_a eq_refl) as HA_safe;
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ HB env_a eq_refl) as HB_safe;
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hmot ({| cbinder := 0; cannotation := CSum A B; ctype_uses := vec_add a b0 |} :: env_a) eq_refl) as Hmot_safe;
        cbn [length] in Hmot_safe;
        destruct (subst_ctype_demand D idx z env_a b env_b A a Hb Hsafe Hidx HA) as [a' [Ha' Hbra]];
        destruct (subst_ctype_demand D idx z env_a b env_b B b0 Hb Hsafe Hidx HB) as [b' [Hb' Hbrb]];
        assert (HA0' : CTypeDemand (subst_cidx_cenv idx z env_a ++ env_b) A0 a') by
          (eapply CTypeDemand_alpha_ty; [exact Ha' | apply cty_alpha_eq_sym; exact HA0]);
        assert (HB0' : CTypeDemand (subst_cidx_cenv idx z env_a ++ env_b) B0 b') by
          (eapply CTypeDemand_alpha_ty; [exact Hb' | apply cty_alpha_eq_sym; exact HB0]);
        assert (Hsafe_sum : cenv_nat_safe ({| cbinder := 0; cannotation := CSum A B; ctype_uses := vec_add a b0 |} :: env_a) (S (length env_a))) by
          (apply cenv_nat_safe_cons; [cbn; rewrite HA_safe, HB_safe; reflexivity | exact Hsafe]);
        destruct (subst_ctype_demand D idx z ({| cbinder := 0; cannotation := CSum A B; ctype_uses := vec_add a b0 |} :: env_a) b env_b mot v_mot Hb Hsafe_sum Hidx Hmot)
          as [v_mot' [Hv_mot' Hbr_mot]];
        cbn [subst_cidx_cenv length cbinder cannotation ctype_uses app] in Hv_mot', Hbr_mot;
        assert (Hv_mot0 : CTypeDemand ({| cbinder := 0; cannotation := CSum A0 B0; ctype_uses := vec_add a' b' |} :: subst_cidx_cenv idx z env_a ++ env_b)
                                      (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) v_mot') by
          (eapply CTypeDemand_alpha_env;
           [| exact Hv_mot' ];
           constructor; [cbn; unfold cty_alpha_eq in *; cbn; rewrite HA0, HB0; reflexivity | apply cenv_alpha_eq_refl]);
        assert (Hsafe_A : cenv_nat_safe ({| cbinder := x; cannotation := A; ctype_uses := a |} :: env_a) (S (length env_a))) by
          (apply cenv_nat_safe_cons; assumption);
        assert (Hsafe_B : cenv_nat_safe ({| cbinder := y; cannotation := B; ctype_uses := b0 |} :: env_a) (S (length env_a))) by
          (apply cenv_nat_safe_cons; assumption);
        destruct (IHCoreDerives2 ({| cbinder := x; cannotation := A; ctype_uses := a |} :: env_a) eq_refl Hsafe_A)
          as [[tl1 u1_1 b1_1] [Hlb1 [Htl1 [Hu1_1 Hb1_1]]]];
        destruct (IHCoreDerives3 ({| cbinder := y; cannotation := B; ctype_uses := b0 |} :: env_a) eq_refl Hsafe_B)
          as [[tr1 u2_1 b2_1] [Hrb1 [Htr1 [Hu2_1 Hb2_1]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row subst_cidx_cenv length cbinder cannotation ctype_uses app] in Hlb1, Htl1, Hu1_1, Hb1_1, Hrb1, Htr1, Hu2_1, Hb2_1;
        rewrite (lift_cidx_1_S D (length env_a) idx) in Hlb1, Htl1, Hrb1, Htr1;
        assert (Hrel_A : cenv_demand_rel
          ({| cbinder := x; cannotation := A0; ctype_uses := a' |} :: subst_cidx_cenv idx z env_a ++ env_b)
          ({| cbinder := x; cannotation := subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) A;
              ctype_uses := vec_subst (length env_a) z a |}
           :: subst_cidx_cenv idx z env_a ++ env_b)) by
          (apply cenv_demand_rel_cons; [apply cenv_demand_rel_refl | exact HA0 | exact HA0' | exact Hbra]);
        assert (Hrel_B : cenv_demand_rel
          ({| cbinder := y; cannotation := B0; ctype_uses := b' |} :: subst_cidx_cenv idx z env_a ++ env_b)
          ({| cbinder := y; cannotation := subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) B;
              ctype_uses := vec_subst (length env_a) z b0 |}
           :: subst_cidx_cenv idx z env_a ++ env_b)) by
          (apply cenv_demand_rel_cons; [apply cenv_demand_rel_refl | exact HB0 | exact HB0' | exact Hbrb]);
        destruct (core_derives_cenv_rel D ED _ _ _ Hlb1 _ Hrel_A) as [[tl2 u1_2 b1_2] [Hlb2 [Htl2 [Hu1_2 Hb1_2]]]];
        destruct (core_derives_cenv_rel D ED _ _ _ Hrb1 _ Hrel_B) as [[tr2 u2_2 b2_2] [Hrb2 [Htr2 [Hu2_2 Hb2_2]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in Htl2, Hu1_2, Hb1_2, Htr2, Hu2_2, Hb2_2;
        assert (Hu1_tr : branch_rel u1_2 (vec_subst (S (length env_a)) z u1)) by (eapply branch_rel_trans; [exact Hu1_2 | exact Hu1_1]);
        assert (Hu2_tr : branch_rel u2_2 (vec_subst (S (length env_a)) z u2)) by (eapply branch_rel_trans; [exact Hu2_2 | exact Hu2_1]);
        assert (Htl_tr : cty_alpha_eq tl2 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) t1)) by
          (eapply cty_alpha_eq_trans; [exact Htl2 | exact Htl1]);
        assert (Htr_tr : cty_alpha_eq tr2 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) t2)) by
          (eapply cty_alpha_eq_trans; [exact Htr2 | exact Htr1]);
        assert (Hspec_l : subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) (spec_sum_branch_cty true 0 mot) =
                          spec_sum_branch_cty true 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot)) by
          (rewrite (lift_cidx_1_S D (length env_a) idx);
           apply subst_cidx_spec_sum_branch; [lia | exact Hmot_safe]);
        assert (Hspec_r : subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 1 (lift_cidx 0 (length env_a) idx)) (spec_sum_branch_cty false 0 mot) =
                          spec_sum_branch_cty false 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot)) by
          (rewrite (lift_cidx_1_S D (length env_a) idx);
           apply subst_cidx_spec_sum_branch; [lia | exact Hmot_safe]);
        assert (Ht1_2 : cty_alpha_eq tl2 (spec_sum_branch_cty true 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot))) by
          (eapply cty_alpha_eq_trans; [exact Htl_tr | rewrite <- Hspec_l; apply subst_cidx_alpha_eq; exact Ht1]);
        assert (Ht2_2 : cty_alpha_eq tr2 (spec_sum_branch_cty false 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot))) by
          (eapply cty_alpha_eq_trans; [exact Htr_tr | rewrite <- Hspec_r; apply subst_cidx_alpha_eq; exact Ht2]);
        pose proof (ctype_demand_length D _ _ _ Hmot) as Hlen_vm;
        pose proof (core_derives_lengths D _ _ _ H) as [Hlen_w _];
        pose proof (core_derives_lengths D _ _ _ H0) as [Hlen_u1 _];
        pose proof (core_derives_lengths D _ _ _ H1) as [Hlen_u2 _];
        cbn [ccomp_demand ctype_demand_row length] in Hlen_vm, Hlen_w, Hlen_u1, Hlen_u2;
        rewrite length_app in Hlen_vm, Hlen_w, Hlen_u1, Hlen_u2; cbn [length] in Hlen_vm, Hlen_w, Hlen_u1, Hlen_u2;
        assert (Hkap2 : allows (nth_grade v_mot' 0) kappa) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hbr_mot) | rewrite vec_subst_nth_lt by lia; exact Hkap]);
        assert (Hs1_2 : allows (nth_grade u1_2 0) s) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hu1_tr) | rewrite vec_subst_nth_lt by lia; exact Hs1]);
        assert (Hs2_2 : allows (nth_grade u2_2 0) s) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hu2_tr) | rewrite vec_subst_nth_lt by lia; exact Hs2]);
        assert (Hbr_tl1 : branch_rel (tl u1_2) (vec_subst (length env_a) z (tl u1))) by
          (rewrite vec_subst_tl by lia; apply branch_rel_tl; exact Hu1_tr);
        assert (Hbr_tl2 : branch_rel (tl u2_2) (vec_subst (length env_a) z (tl u2))) by
          (rewrite vec_subst_tl by lia; apply branch_rel_tl; exact Hu2_tr);
        destruct (BranchVec_subst D (length env_a) z (tl u1) (tl u2) u_br (tl u1_2) (tl u2_2) (length env_b)
                    Hz_len ltac:(destruct u1; cbn in *; lia) ltac:(destruct u2; cbn in *; lia) Hbv Hbr_tl1 Hbr_tl2)
          as [ubr' [Hubr' Hbr_u]];
        assert (Hmot_nf_fn : cty_uses_var 0 mot = false ->
                  cty_uses_var 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) = false) by
          (intro Hnf; apply cty_uses_var_subst_cidx_0; [lia | exact Hmot_safe | rewrite (lift_cidx_1_S D (length env_a) idx); apply lift_cidx_uses_var_0 | exact Hnf]);
        assert (Hscr_not_var : forall ys, scrut = CVar ys -> ys <> length env_a) by
          (intros ys -> ->; inversion H; subst;
           lazymatch goal with Hlk : clookup _ _ = Some ?ee, Heq : ren_cty _ (cannotation ?ee) = CSum _ _ |- _ =>
             assert (Heqb : ee = b) by (unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia; inversion Hlk; reflexivity);
             subst ee; rewrite Hb in Heq; cbn in Heq; discriminate
           end);
        assert (Hdep2 : match subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) scrut with
                        | CInl _ v => match term_as_cidx v, A0 with Some _, CNat => True | _, _ => cty_uses_var 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) = false end
                        | CInr _ v => match term_as_cidx v, B0 with Some _, CNat => True | _, _ => cty_uses_var 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) = false end
                        | CVar _ => True
                        | _ => cty_uses_var 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) = false
                        end) by
          (destruct scrut; cbn [subst_cidx_in_cterm]; try (apply Hmot_nf_fn; exact Hdep);
           [ lazymatch goal with |- match (if ?nv =? _ then _ else _) with _ => _ end =>
               destruct (Nat.eq_dec nv (length env_a)) as [Heqn | Hne]; [exfalso; exact (Hscr_not_var nv eq_refl Heqn) | rewrite (proj2 (Nat.eqb_neq _ _) Hne); destruct (Nat.ltb_spec nv (length env_a)); exact I]
             end
           | destruct (term_as_cidx scrut) eqn:Ev;
             [ destruct A;
               [ destruct scrut; cbn in Ev |- *; try discriminate;
                 [ destruct (Nat.eq_dec x0 (length env_a)) as [-> | Hne];
                   [ rewrite Nat.ltb_irrefl, Nat.eqb_refl; cbn [subst_cidx_in_cterm] in Hscr';
                     rewrite Nat.eqb_refl in Hscr';
                     inversion Hscr'; subst; lazymatch goal with Hn : CoreDerives _ (CNatVal _) _ |- _ => inversion Hn; subst end; exact I
                   | rewrite (proj2 (Nat.eqb_neq x0 (length env_a)) Hne); cbn [subst_cidx_in_cterm] in Hscr';
                     rewrite (proj2 (Nat.eqb_neq x0 (length env_a)) Hne) in Hscr';
                     destruct (Nat.ltb_spec x0 (length env_a)) as [Hlt_x | Hge_x];
                     [ cbn in Hscr' |- *; inversion H; subst; inversion Hscr'; subst;
                       lazymatch goal with
                       | Hv1 : CoreDerives _ (CVar _) _, Hv2 : CoreDerives _ (CVar _) _ |- _ =>
                           inversion Hv1; subst; inversion Hv2; subst
                       end;
                       lazymatch goal with
                       | Hlk1 : clookup (env_a ++ _) _ = Some ?e1, Hlk2 : clookup (subst_cidx_cenv _ _ env_a ++ _) _ = Some ?e2, Heq1 : ren_cty _ (cannotation ?e1) = CNat |- _ =>
                           unfold clookup in Hlk1, Hlk2;
                           rewrite nth_error_app1 in Hlk1, Hlk2 by (try rewrite subst_cidx_cenv_length; lia);
                           erewrite subst_cidx_cenv_nth_error in Hlk2 by exact Hlk1; inversion Hlk2; subst;
                           destruct (cannotation e1); cbn in Heq1 |- *; try discriminate; exact I
                       end
                     | cbn in Hscr' |- *; inversion H; subst; inversion Hscr'; subst;
                       lazymatch goal with
                       | Hv1 : CoreDerives _ (CVar _) _, Hv2 : CoreDerives _ (CVar _) _ |- _ =>
                           inversion Hv1; subst; inversion Hv2; subst
                       end;
                       lazymatch goal with
                       | Hlk1 : clookup (env_a ++ _) _ = Some ?e1, Hlk2 : clookup (subst_cidx_cenv _ _ env_a ++ _) _ = Some ?e2, Heq1 : ren_cty _ (cannotation ?e1) = CNat |- _ =>
                           unfold clookup in Hlk1, Hlk2;
                           rewrite nth_error_app2 in Hlk1, Hlk2 by (try rewrite subst_cidx_cenv_length; lia);
                           rewrite subst_cidx_cenv_length in Hlk2;
                           replace (x0 - length env_a) with (S (x0 - 1 - length env_a)) in Hlk1 by lia;
                           cbn in Hlk1; rewrite Hlk1 in Hlk2; inversion Hlk2; subst;
                           lazymatch goal with
                           | Heqn : ren_cty _ (cannotation ?ee) = CNat |- _ =>
                               destruct (cannotation ee); cbn in Heqn |- *; try discriminate; exact I
                           end
                       end ] ]
                 | cbn [subst_cidx_in_cterm] in Hscr';
                   inversion Hscr'; subst; lazymatch goal with Hn : CoreDerives _ (CNatVal _) _ |- _ => inversion Hn; subst end; exact I ]
               | destruct A0;
                 try (apply Hmot_nf_fn; exact Hdep);
                 destruct (term_as_cidx (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) scrut));
                 first [exact I | apply Hmot_nf_fn; exact Hdep] .. ]
             | rewrite (term_as_cidx_subst_none _ _ _ _ Ev); apply Hmot_nf_fn; exact Hdep ]
           | destruct (term_as_cidx scrut) eqn:Ev;
             [ destruct B;
               [ destruct scrut; cbn in Ev |- *; try discriminate;
                 [ destruct (Nat.eq_dec x0 (length env_a)) as [-> | Hne];
                   [ rewrite Nat.ltb_irrefl, Nat.eqb_refl; cbn [subst_cidx_in_cterm] in Hscr';
                     rewrite Nat.eqb_refl in Hscr';
                     inversion Hscr'; subst; lazymatch goal with Hn : CoreDerives _ (CNatVal _) _ |- _ => inversion Hn; subst end; exact I
                   | rewrite (proj2 (Nat.eqb_neq x0 (length env_a)) Hne); cbn [subst_cidx_in_cterm] in Hscr';
                     rewrite (proj2 (Nat.eqb_neq x0 (length env_a)) Hne) in Hscr';
                     destruct (Nat.ltb_spec x0 (length env_a)) as [Hlt_x | Hge_x];
                     [ cbn in Hscr' |- *; inversion H; subst; inversion Hscr'; subst;
                       lazymatch goal with
                       | Hv1 : CoreDerives _ (CVar _) _, Hv2 : CoreDerives _ (CVar _) _ |- _ =>
                           inversion Hv1; subst; inversion Hv2; subst
                       end;
                       lazymatch goal with
                       | Hlk1 : clookup (env_a ++ _) _ = Some ?e1, Hlk2 : clookup (subst_cidx_cenv _ _ env_a ++ _) _ = Some ?e2, Heq1 : ren_cty _ (cannotation ?e1) = CNat |- _ =>
                           unfold clookup in Hlk1, Hlk2;
                           rewrite nth_error_app1 in Hlk1, Hlk2 by (try rewrite subst_cidx_cenv_length; lia);
                           erewrite subst_cidx_cenv_nth_error in Hlk2 by exact Hlk1; inversion Hlk2; subst;
                           destruct (cannotation e1); cbn in Heq1 |- *; try discriminate; exact I
                       end
                     | cbn in Hscr' |- *; inversion H; subst; inversion Hscr'; subst;
                       lazymatch goal with
                       | Hv1 : CoreDerives _ (CVar _) _, Hv2 : CoreDerives _ (CVar _) _ |- _ =>
                           inversion Hv1; subst; inversion Hv2; subst
                       end;
                       lazymatch goal with
                       | Hlk1 : clookup (env_a ++ _) _ = Some ?e1, Hlk2 : clookup (subst_cidx_cenv _ _ env_a ++ _) _ = Some ?e2, Heq1 : ren_cty _ (cannotation ?e1) = CNat |- _ =>
                           unfold clookup in Hlk1, Hlk2;
                           rewrite nth_error_app2 in Hlk1, Hlk2 by (try rewrite subst_cidx_cenv_length; lia);
                           rewrite subst_cidx_cenv_length in Hlk2;
                           replace (x0 - length env_a) with (S (x0 - 1 - length env_a)) in Hlk1 by lia;
                           cbn in Hlk1; rewrite Hlk1 in Hlk2; inversion Hlk2; subst;
                           lazymatch goal with
                           | Heqn : ren_cty _ (cannotation ?ee) = CNat |- _ =>
                               destruct (cannotation ee); cbn in Heqn |- *; try discriminate; exact I
                           end
                       end ] ]
                 | cbn [subst_cidx_in_cterm] in Hscr';
                   inversion Hscr'; subst; lazymatch goal with Hn : CoreDerives _ (CNatVal _) _ |- _ => inversion Hn; subst end; exact I ]
               | destruct B0;
                 try (apply Hmot_nf_fn; exact Hdep);
                 destruct (term_as_cidx (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) scrut));
                 first [exact I | apply Hmot_nf_fn; exact Hdep] .. ]
             | rewrite (term_as_cidx_subst_none _ _ _ _ Ev); apply Hmot_nf_fn; exact Hdep ] ]);
        assert (Hres_eq : cty_alpha_eq (spec_sum_subj_cty (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) scrut)
                                         (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot))
                            (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) res_ty)) by
          (rewrite Hres; destruct scrut; unfold spec_sum_subj_cty; cbn [subst_cidx_in_cterm];
            try (rewrite (subst_cidx_in_cty_unshift_0 D mot (lift_cidx 0 (length env_a) idx) (length env_a) Hdep Hmot_safe), <- (lift_cidx_1_S D (length env_a) idx); apply cty_alpha_eq_refl);
           [ lazymatch goal with |- context [if ?nv =? _ then _ else _] =>
               destruct (Nat.eq_dec nv (length env_a)) as [Heqn | Hne]; [exfalso; exact (Hscr_not_var nv eq_refl Heqn) |];
               rewrite (proj2 (Nat.eqb_neq _ _) Hne); destruct (Nat.ltb_spec nv (length env_a)) as [Hlt | Hge];
               idtac;
               idtac;
               pose proof (subst_cidx_ren_var_comm D mot (lift_cidx 0 (length env_a) idx) nv (length env_a) Hne Hmot_safe) as Hrv;
               rw_nat_bool_in Hrv; rewrite <- (lift_cidx_1_S D (length env_a) idx) in Hrv; rewrite Hrv; apply cty_alpha_eq_refl
             end
           | destruct (term_as_cidx scrut) eqn:Ev;
             [ destruct scrut; cbn [term_as_cidx subst_cidx_in_cterm] in *; try discriminate; injection Ev as <-;
               [ lazymatch goal with |- context [if ?nv =? _ then _ else _] =>
                   destruct (Nat.eq_dec nv (length env_a)) as [-> | Hne];
                   [ rewrite Nat.ltb_irrefl, Nat.eqb_refl; cbn [term_as_cidx];
                     assert (Hm0 : cty_uses_kinds false false false false false false true 0 mot = false) by
                       (inversion H; subst;
                        lazymatch goal with Hdv : CoreDerives _ (CVar _) _ |- _ =>
                          inversion Hdv; subst;
                          lazymatch goal with Hlk : clookup _ _ = Some ?ee |- _ =>
                            unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia; inversion Hlk; subst;
                            rewrite Hb in Hmot; cbn [cannotation ren_cty] in Hmot;
                            eapply cdemand_sum_nat_safe; cycle 2; [exact Hmot | cbn; reflexivity | left; reflexivity]
                          end
                        end);
                     pose proof (subst_cidx_sum_var_to_nat_gen D mot true (lift_cidx 0 (length env_a) idx) 0 (length env_a) Hm0 Hmot_safe) as Hsvn;
                     cbn [Nat.add] in Hsvn; rewrite lift_cidx_0_0, <- (lift_cidx_1_S D (length env_a) idx) in Hsvn;
                     rewrite Hsvn; apply cty_alpha_eq_refl
                   | rewrite (proj2 (Nat.eqb_neq _ _) Hne); destruct (Nat.ltb_spec nv (length env_a)) as [Hlt | Hge];
                     cbn [term_as_cidx];
                     pose proof (subst_cidx_subst_sum_comm_gen D mot true (CIdxVar nv) (lift_cidx 0 (length env_a) idx) 0 (length env_a)
                                   ltac:(right; eapply cdemand_not_nat_idx0_safe; cycle 1; [exact Hmot | cbn; discriminate]) ltac:(cbn; reflexivity) ltac:(cbn; exact Hmot_safe)) as Hcm;
                     cbn [Nat.add subst_cidx_in_cty subst_cidx] in Hcm; rw_nat_bool_in Hcm;
                     rewrite ?lift_cidx_0_0, <- (lift_cidx_1_S D (length env_a) idx) in Hcm; rewrite Hcm; apply cty_alpha_eq_refl ]
                 end
               | inversion H; subst;
                 lazymatch goal with Hdv : CoreDerives _ (CNatVal ?ii) _ |- _ =>
                   inversion Hdv; subst;
                   lazymatch goal with Hcd : CIdxDemand _ ?ii _ |- _ =>
                     pose proof (proj1 (cdemand_nat_safe D b env_b Hb) _ _ _ Hcd env_a eq_refl) as Hi_safe;
                     pose proof (subst_cidx_subst_sum_comm_gen D mot true ii (lift_cidx 0 (length env_a) idx) 0 (length env_a)
                                   ltac:(right; eapply cdemand_not_nat_idx0_safe; cycle 1; [exact Hmot | cbn; discriminate]) Hi_safe ltac:(cbn; exact Hmot_safe)) as Hcm;
                     cbn [Nat.add subst_cidx_in_cty] in Hcm; rewrite ?lift_cidx_0_0, ?lift_cty_0_0, <- (lift_cidx_1_S D (length env_a) idx) in Hcm; rewrite Hcm; apply cty_alpha_eq_refl
                   end
                 end ]
             | rewrite (term_as_cidx_subst_none _ _ _ _ Ev);
               rewrite (subst_cidx_in_cty_unshift_0 D mot (lift_cidx 0 (length env_a) idx) (length env_a) Hdep Hmot_safe), <- (lift_cidx_1_S D (length env_a) idx); apply cty_alpha_eq_refl ]
           | destruct (term_as_cidx scrut) eqn:Ev;
             [ destruct scrut; cbn [term_as_cidx subst_cidx_in_cterm] in *; try discriminate; injection Ev as <-;
               [ lazymatch goal with |- context [if ?nv =? _ then _ else _] =>
                   destruct (Nat.eq_dec nv (length env_a)) as [-> | Hne];
                   [ rewrite Nat.ltb_irrefl, Nat.eqb_refl; cbn [term_as_cidx];
                     assert (Hm0 : cty_uses_kinds false false false false false false true 0 mot = false) by
                       (inversion H; subst;
                        lazymatch goal with Hdv : CoreDerives _ (CVar _) _ |- _ =>
                          inversion Hdv; subst;
                          lazymatch goal with Hlk : clookup _ _ = Some ?ee |- _ =>
                            unfold clookup in Hlk; rewrite nth_error_app2, Nat.sub_diag in Hlk by lia; inversion Hlk; subst;
                            rewrite Hb in Hmot; cbn [cannotation ren_cty] in Hmot;
                            eapply cdemand_sum_nat_safe; cycle 2; [exact Hmot | cbn; reflexivity | right; reflexivity]
                          end
                        end);
                     pose proof (subst_cidx_sum_var_to_nat_gen D mot false (lift_cidx 0 (length env_a) idx) 0 (length env_a) Hm0 Hmot_safe) as Hsvn;
                     cbn [Nat.add] in Hsvn; rewrite lift_cidx_0_0, <- (lift_cidx_1_S D (length env_a) idx) in Hsvn;
                     rewrite Hsvn; apply cty_alpha_eq_refl
                   | rewrite (proj2 (Nat.eqb_neq _ _) Hne); destruct (Nat.ltb_spec nv (length env_a)) as [Hlt | Hge];
                     cbn [term_as_cidx];
                     pose proof (subst_cidx_subst_sum_comm_gen D mot false (CIdxVar nv) (lift_cidx 0 (length env_a) idx) 0 (length env_a)
                                   ltac:(right; eapply cdemand_not_nat_idx0_safe; cycle 1; [exact Hmot | cbn; discriminate]) ltac:(cbn; reflexivity) ltac:(cbn; exact Hmot_safe)) as Hcm;
                     cbn [Nat.add subst_cidx_in_cty subst_cidx] in Hcm; rw_nat_bool_in Hcm;
                     rewrite ?lift_cidx_0_0, <- (lift_cidx_1_S D (length env_a) idx) in Hcm; rewrite Hcm; apply cty_alpha_eq_refl ]
                 end
               | inversion H; subst;
                 lazymatch goal with Hdv : CoreDerives _ (CNatVal ?ii) _ |- _ =>
                   inversion Hdv; subst;
                   lazymatch goal with Hcd : CIdxDemand _ ?ii _ |- _ =>
                     pose proof (proj1 (cdemand_nat_safe D b env_b Hb) _ _ _ Hcd env_a eq_refl) as Hi_safe;
                     pose proof (subst_cidx_subst_sum_comm_gen D mot false ii (lift_cidx 0 (length env_a) idx) 0 (length env_a)
                                   ltac:(right; eapply cdemand_not_nat_idx0_safe; cycle 1; [exact Hmot | cbn; discriminate]) Hi_safe ltac:(cbn; exact Hmot_safe)) as Hcm;
                     cbn [Nat.add subst_cidx_in_cty] in Hcm; rewrite ?lift_cidx_0_0, ?lift_cty_0_0, <- (lift_cidx_1_S D (length env_a) idx) in Hcm; rewrite Hcm; apply cty_alpha_eq_refl
                   end
                 end ]
             | rewrite (term_as_cidx_subst_none _ _ _ _ Ev);
               rewrite (subst_cidx_in_cty_unshift_0 D mot (lift_cidx 0 (length env_a) idx) (length env_a) Hdep Hmot_safe), <- (lift_cidx_1_S D (length env_a) idx); apply cty_alpha_eq_refl ] ]);
        eexists; rewrite <- (lift_cidx_1_S D (length env_a) idx); split; [| split; [| split]];
        [ rewrite <- (lift_cidx_1_S D (length env_a) idx) in Hlb2, Hrb2; eapply CoreMatchSum;
          [ exact Hsne | exact Hscr' | exact HA0' | exact HB0' | exact Hv_mot0 | exact Hkap2
          | exact Hlb2 | exact Hrb2 | exact Ht1_2 | exact Ht2_2 | exact Hs1_2 | exact Hs2_2
          | exact Hubr' | exact Hdep2 | reflexivity ]
        | cbn [cresult_type]; exact Hres_eq
        | cbn [ccomp_demand];
          pose proof (BranchVec_length D (tl u1) (tl u2) u_br ltac:(destruct u1, u2; cbn in *; lia) Hbv) as Hlen_ubr;
          cbn [length] in Hlen_ubr;
          rewrite (vec_subst_add D (length env_a) z (vec_scale s w) u_br (length env_b))
            by (try exact Hz_len; try rewrite vec_scale_length; destruct u1; cbn in *; lia);
          rewrite vec_subst_scale; apply branch_rel_add; [apply branch_rel_scale; exact Hw' | exact Hbr_u]
        | cbn [ctype_demand_row];
          rewrite (vec_subst_add D (length env_a) z (tl v_mot) (vec_scale kappa w) (length env_b))
            by (try exact Hz_len; try rewrite vec_scale_length; destruct v_mot; cbn in *; lia);
          rewrite vec_subst_scale; apply branch_rel_add;
          [ rewrite vec_subst_tl by lia; apply branch_rel_tl; exact Hbr_mot | apply branch_rel_scale; exact Hw' ] ]
    end.
  - (* CoreIf *)
    lazymatch goal with
    | Heq : cty_alpha_eq t1 t2, Hbu : BranchVec u1 u2 u_br, Hbv : BranchVec v1 v2 v_br |- _ =>
        destruct (IHCoreDerives1 env_a eq_refl Hsafe) as [[tc' uc' vc'] [Hc' [Htc [Huc' Hvc']]]];
        destruct (IHCoreDerives2 env_a eq_refl Hsafe) as [[t1' u1' v1'] [Hth' [Ht1 [Hu1' Hv1']]]];
        destruct (IHCoreDerives3 env_a eq_refl Hsafe) as [[t2' u2' v2'] [Hel' [Ht2 [Hu2' Hv2']]]];
        cbn [cresult_type ccomp_demand ctype_demand_row subst_cidx_in_cty] in Htc, Huc', Hvc', Ht1, Hu1', Hv1', Ht2, Hu2', Hv2';
        apply cty_alpha_eq_CBool_inv in Htc; subst tc';
        pose proof (core_derives_lengths D _ _ _ H) as [Hlen_uc _];
        pose proof (core_derives_lengths D _ _ _ H0) as [Hlen_u1 Hlen_v1];
        pose proof (core_derives_lengths D _ _ _ H1) as [Hlen_u2 Hlen_v2];
        cbn [ccomp_demand ctype_demand_row length] in Hlen_uc, Hlen_u1, Hlen_v1, Hlen_u2, Hlen_v2;
        rewrite length_app in Hlen_uc, Hlen_u1, Hlen_v1, Hlen_u2, Hlen_v2; cbn [length] in Hlen_uc, Hlen_u1, Hlen_v1, Hlen_u2, Hlen_v2;
        destruct (BranchVec_subst D (length env_a) z u1 u2 u_br u1' u2' (length env_b) Hz_len ltac:(lia) ltac:(lia) Hbu Hu1' Hu2') as [ubr' [Hubr' Hbr_u]];
        destruct (BranchVec_subst D (length env_a) z v1 v2 v_br v1' v2' (length env_b) Hz_len ltac:(lia) ltac:(lia) Hbv Hv1' Hv2') as [vbr' [Hvbr' Hbr_v]];
        eexists; split; [| split; [| split]];
        [ eapply CoreIf;
          [ exact Hc' | exact Hth' | exact Hel'
          | eapply cty_alpha_eq_trans; [exact Ht1 | eapply cty_alpha_eq_trans; [apply subst_cidx_alpha_eq; exact Heq | apply cty_alpha_eq_sym; exact Ht2]]
          | exact Hubr' | exact Hvbr' ]
        | cbn [cresult_type]; exact Ht1
        | cbn [ccomp_demand];
          pose proof (BranchVec_length D u1 u2 u_br ltac:(lia) Hbu) as Hlen_ubr;
          rewrite (vec_subst_add D (length env_a) z u_c u_br (length env_b)) by lia;
          apply branch_rel_add; [exact Huc' | exact Hbr_u]
        | cbn [ctype_demand_row]; exact Hbr_v ]
    end.
  - (* CoreRecordMk *)
    destruct (IHCoreDerives env_a eq_refl Hsafe) as [u' [v' [Helems [Hu' Hv']]]].
    eexists; split; [| split; [| split]];
    [ apply CoreRecordMk; exact Helems
    | cbn [cresult_type subst_cidx_in_cty];
      replace (map (fun '(fn, fg, ft, _) => (fn, fg, ft))
                (map (fun '(fn, fg, ft, fv) =>
                   (fn, fg, subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) ft,
                            subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) fv)) fields))
        with (map (fun '(fn, fg, ft) => (fn, fg, subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) ft))
                (map (fun '(fn, fg, ft, _) => (fn, fg, ft)) fields))
        by (rewrite !map_map; apply map_ext; intros [[[fn fg] ft] fv]; reflexivity);
      apply cty_alpha_eq_refl
    | cbn [ccomp_demand]; exact Hu'
    | cbn [ctype_demand_row]; exact Hv' ].
  - (* CoreMatchRecord *)
    lazymatch goal with
    | Hsne : s <> zero, Hmot : CTypeDemand _ mot v_mot,
      Hlen_eq : length bs = length fields,
      Hext : CRecordExtendEnv _ bs fields body_env,
      Htb_eq : cty_alpha_eq t_b (lift_cty 0 (length fields) mot),
      Hfa_rec : CRecordFieldAllows s (rev fields) (firstn (length fields) u_b) |- _ =>
        destruct (IHCoreDerives1 env_a eq_refl Hsafe) as [[tr' w' vs'] [Hscr' [Htr [Hw' Hvs']]]];
        cbn [cresult_type ccomp_demand ctype_demand_row subst_cidx_in_cty] in Htr, Hw', Hvs';
        destruct (cty_alpha_eq_CRecord_inv D tr' id
                    (map (fun '(fn, fg, ft) => (fn, fg, subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) ft)) fields) Htr)
          as [fields' [-> Hfs_sub]];
        assert (Hfs_a : Forall2 (fun '(n1, g1, t1) '(n2, g2, t2) => n1 = n2 /\ g1 = g2 /\
                  cty_alpha_eq t1 (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) t2)) fields' fields) by
          (clear - Hfs_sub; revert fields Hfs_sub; induction fields' as [| [[n1 g1] t1] r1 IH]; intros [| [[n2 g2] t2] r2] Hfs;
           cbn in Hfs; inversion Hfs; subst; [apply Forall2_nil | apply Forall2_cons; [assumption | apply IH; assumption]]);
        assert (Hlen_fs : length bs = length fields') by (rewrite Hlen_eq; symmetry; apply (Forall2_length Hfs_a));
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hmot env_a eq_refl) as Hmot_safe;
        destruct (subst_ctype_demand D idx z env_a b env_b mot v_mot Hb Hsafe Hidx Hmot) as [v_mot' [Hv_mot' Hbr_mot]];
        destruct (record_extend_subst_cidx D idx z env_b b Hb Hidx _ bs fields body_env env_a fields' eq_refl Hsafe Hext Hfs_a)
          as [ext_a [body_env' [Hbody [Hlen_ext [Hsafe_ext [Hext' Hrel_ext]]]]]];
        destruct (IHCoreDerives2 ext_a Hbody Hsafe_ext) as [[tb1 ub1 vb1] [Hbod1 [Htb1 [Hub1 Hvb1]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in Htb1, Hub1, Hvb1;
        destruct (core_derives_cenv_rel D ED _ _ _ Hbod1 _ Hrel_ext) as [[tb2 ub2 vb2] [Hbod2 [Htb2 [Hub2 Hvb2]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in Htb2, Hub2, Hvb2;
        assert (Hub_tr : branch_rel ub2 (vec_subst (length ext_a) z u_b)) by (eapply branch_rel_trans; [exact Hub2 | exact Hub1]);
        assert (Htb_tr : cty_alpha_eq tb2 (subst_cidx_in_cty (length ext_a) (lift_cidx 0 (length ext_a) idx) t_b)) by
          (eapply cty_alpha_eq_trans; [exact Htb2 | exact Htb1]);
        rewrite Hlen_ext in Htb_tr, Hub_tr;
        assert (Htb2_eq : cty_alpha_eq tb2 (lift_cty 0 (length fields') (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) mot))) by
          (rewrite (Forall2_length Hfs_a);
           eapply cty_alpha_eq_trans; [exact Htb_tr |];
           eapply cty_alpha_eq_trans; [apply subst_cidx_alpha_eq; exact Htb_eq |];
           rewrite <- (lift_cidx_add D (length fields) (length env_a) idx), (subst_cidx_in_cty_lift_n_comm D (length fields) (length env_a) mot (lift_cidx 0 (length env_a) idx) Hmot_safe);
           apply cty_alpha_eq_refl);
        assert (Hfa2 : Forall2 (@allows D) (firstn (length fields) ub2) (firstn (length fields) u_b)) by
          (pose proof (branch_rel_firstn D (length fields) _ _ Hub_tr) as Hfr;
           rewrite vec_subst_firstn_prefix in Hfr by lia;
           apply branch_rel_allows; exact Hfr);
        assert (Hfa_map : CRecordFieldAllows s
                            (map (fun '(fn, fg, ft) => (fn, fg, subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) ft)) (rev fields))
                            (firstn (length fields) u_b)) by
          (clear - Hfa_rec; induction Hfa_rec; cbn; [apply CRecordAllowsNil | apply CRecordAllowsCons; assumption]);
        assert (Hallows2 : CRecordFieldAllows s (rev fields') (firstn (length fields') ub2)) by
          (rewrite (Forall2_length Hfs_a); eapply record_allows_mono;
           [exact Hfa_map | exact Hfa2 | rewrite map_rev; apply Forall2_rev_preserves; exact Hfs_sub]);
        eexists; split; [| split; [| split]];
        [ rewrite Hlen_ext, <- Hlen_eq, <- lift_cidx_add in Hbod2;
          eapply CoreMatchRecord; [exact Hsne | exact Hscr' | exact Hv_mot' | exact Hlen_fs | exact Hext' | exact Hbod2 | exact Htb2_eq | exact Hallows2]
        | cbn [cresult_type]; apply cty_alpha_eq_refl
        | cbn [ccomp_demand]; rewrite (Forall2_length Hfs_a);
          pose proof (core_derives_lengths D _ _ _ H) as [Hlen_w _];
          pose proof (core_derives_lengths D _ _ _ H0) as [Hlen_ub _];
          cbn [ccomp_demand ctype_demand_row length] in Hlen_ub, Hlen_w;
          rewrite Hbody, length_app, Hlen_ext in Hlen_ub; cbn [length] in Hlen_ub;
          rewrite length_app in Hlen_w; cbn [length] in Hlen_w;
          rewrite (vec_subst_add D (length env_a) z (vec_scale s w) (skipn (length fields) u_b) (length env_b))
            by (try exact Hz_len; try rewrite vec_scale_length; try rewrite length_skipn; lia);
          rewrite vec_subst_scale; apply branch_rel_add;
          [ apply branch_rel_scale; exact Hw'
          | replace (vec_subst (length env_a) z (skipn (length fields) u_b))
              with (skipn (length fields) (vec_subst (length fields + length env_a) z u_b))
              by (rewrite <- (vec_subst_skipn_prefix D (length fields) (length fields + length env_a) z u_b ltac:(lia)); f_equal; lia);
            apply branch_rel_skipn; exact Hub_tr ]
        | cbn [ctype_demand_row]; exact Hbr_mot ]
    end.
  - (* CoreSubgrade *)
    lazymatch goal with
    | Hsub : Subty _ actual target, Hvt : CTypeDemand _ target vt |- _ =>
        destruct (IHCoreDerives env_a eq_refl Hsafe) as [[act' u' v'] [Hb' [Hact' [Hu' Hv']]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in Hact', Hu', Hv';
        pose proof (subst_subty D idx z env_a b env_b actual target Hb Hsub) as Hsub';
        assert (Hsub0 : Subty (subst_cidx_cenv idx z env_a ++ env_b) act'
                          (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) target)) by
          (eapply Subty_alpha; [exact Hsub' | apply cenv_alpha_eq_refl | apply cty_alpha_eq_sym; exact Hact' | apply cty_alpha_eq_refl]);
        destruct (subst_ctype_demand D idx z env_a b env_b target vt Hb Hsafe Hidx Hvt) as [vt' [Hvt' Hbr_vt]];
        eexists; split; [| split; [| split]];
        [ eapply CoreSubgrade; [exact Hb' | exact Hsub0 | exact Hvt']
        | cbn [cresult_type]; apply cty_alpha_eq_refl
        | cbn [ccomp_demand]; exact Hu'
        | cbn [ctype_demand_row]; exact Hbr_vt ]
    end.
  - (* CoreFix *)
    lazymatch goal with
    | Hmot : CTypeDemand _ mot v_mot,
      Hbeq : cty_alpha_eq t_b (subst_cidx_in_cty 0 (CIdxLit 0) mot),
      Hsteq : cty_alpha_eq t_st (spec_fix_step_cty mot),
      Hrec0 : allows (nth_grade u_st 0) s_rec, Hrec1 : allows (nth_grade u_st 1) s_rec,
      Hrecok : fix_recurrence_ok s_rec (tl (tl u_st)),
      Hdep : match term_as_cidx scrut with Some _ => True | None => cty_uses_var 0 mot = false end,
      Hres : res_ty = spec_fix_subj_cty scrut mot |- _ =>
        destruct (IHCoreDerives1 env_a eq_refl Hsafe) as [[st' us' vs'] [Hscr' [Hst [Hus' Hvs']]]];
        cbn [cresult_type ccomp_demand ctype_demand_row subst_cidx_in_cty] in Hst, Hus', Hvs';
        apply cty_alpha_eq_CNat_inv in Hst; subst st';
        pose proof (proj2 (cdemand_nat_safe D b env_b Hb) _ _ _ Hmot ({| cbinder := xn; cannotation := CNat; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) eq_refl) as Hmot_safe;
        cbn [length] in Hmot_safe;
        assert (Hsafe_xn : cenv_nat_safe ({| cbinder := xn; cannotation := CNat; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) (S (length env_a))) by
          (apply cenv_nat_safe_cons; [reflexivity | exact Hsafe]);
        destruct (subst_ctype_demand D idx z ({| cbinder := xn; cannotation := CNat; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) b env_b mot v_mot Hb Hsafe_xn Hidx Hmot)
          as [v_mot' [Hv_mot' Hbr_mot]];
        cbn [subst_cidx_cenv length cbinder cannotation ctype_uses app subst_cidx_in_cty] in Hv_mot', Hbr_mot;
        assert (Hv_mot0 : CTypeDemand ({| cbinder := xn; cannotation := CNat; ctype_uses := vec_zero (length (subst_cidx_cenv idx z env_a ++ env_b)) |} :: subst_cidx_cenv idx z env_a ++ env_b)
                                      (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) v_mot') by
          (eapply CTypeDemand_alpha_env; [| exact Hv_mot']; constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]);
        destruct (IHCoreDerives2 env_a eq_refl Hsafe) as [[tb' ub' vb'] [Hbas' [Htb' [Hub' Hvb']]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in Htb', Hub', Hvb';
        assert (Hbeq' : cty_alpha_eq tb' (subst_cidx_in_cty 0 (CIdxLit 0) (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot))) by
          (eapply cty_alpha_eq_trans; [exact Htb' |];
           eapply cty_alpha_eq_trans; [apply subst_cidx_alpha_eq; exact Hbeq |];
           pose proof (subst_cidx_in_cty_subst_cidx D mot (CIdxLit 0) (lift_cidx 0 (length env_a) idx) 0 (length env_a)
                         ltac:(lia) ltac:(cbn; reflexivity) Hmot_safe) as Hcm;
           cbn [subst_cidx] in Hcm; rewrite <- (lift_cidx_1_S D (length env_a) idx) in Hcm; rewrite Hcm; apply cty_alpha_eq_refl);
        assert (Hsafe_xr : cenv_nat_safe ({| cbinder := xr; cannotation := mot; ctype_uses := v_mot |} ::
                                          {| cbinder := xn; cannotation := CNat; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a)
                                         (S (S (length env_a)))) by
          (apply cenv_nat_safe_cons; [exact Hmot_safe | exact Hsafe_xn]);
        destruct (IHCoreDerives3 ({| cbinder := xr; cannotation := mot; ctype_uses := v_mot |} ::
                                  {| cbinder := xn; cannotation := CNat; ctype_uses := vec_zero (length (env_a ++ b :: env_b)) |} :: env_a) eq_refl Hsafe_xr)
          as [[tst1 ust1 vst1] [Hstp1 [Htst1 [Hust1 Hvst1]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row subst_cidx_cenv length cbinder cannotation ctype_uses app subst_cidx_in_cty] in Hstp1, Htst1, Hust1, Hvst1;
        rewrite (lift_cidx_2_SS D (length env_a) idx) in Hstp1, Htst1;
        assert (Hrel_xr : cenv_demand_rel
          ({| cbinder := xr; cannotation := subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot; ctype_uses := v_mot' |}
           :: {| cbinder := xn; cannotation := CNat; ctype_uses := vec_zero (length (subst_cidx_cenv idx z env_a ++ env_b)) |}
           :: subst_cidx_cenv idx z env_a ++ env_b)
          ({| cbinder := xr; cannotation := subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot;
              ctype_uses := vec_subst (S (length env_a)) z v_mot |}
           :: {| cbinder := xn; cannotation := CNat;
                 ctype_uses := vec_subst (length env_a) z (vec_zero (length (env_a ++ b :: env_b))) |}
           :: subst_cidx_cenv idx z env_a ++ env_b)) by
          (apply cenv_demand_rel_cons;
           [ apply cenv_demand_rel_cons;
             [ apply cenv_demand_rel_refl
             | apply cty_alpha_eq_refl
             | apply CTypeNat
             | rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_zero by exact Hz_len; apply branch_rel_refl ]
           | apply cty_alpha_eq_refl
           | exact Hv_mot0
           | exact Hbr_mot ]);
        destruct (core_derives_cenv_rel D ED _ _ _ Hstp1 _ Hrel_xr) as [[tst2 ust2 vst2] [Hstp2 [Htst2 [Hust2 Hvst2]]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in Htst2, Hust2, Hvst2;
        assert (Hust_tr : branch_rel ust2 (vec_subst (S (S (length env_a))) z u_st)) by (eapply branch_rel_trans; [exact Hust2 | exact Hust1]);
        assert (Htst_tr : cty_alpha_eq tst2 (subst_cidx_in_cty (S (S (length env_a))) (lift_cidx 0 2 (lift_cidx 0 (length env_a) idx)) t_st)) by
          (eapply cty_alpha_eq_trans; [exact Htst2 | exact Htst1]);
        assert (Hsteq' : cty_alpha_eq tst2 (spec_fix_step_cty (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot))) by
          (eapply cty_alpha_eq_trans; [exact Htst_tr |];
           eapply cty_alpha_eq_trans; [apply subst_cidx_alpha_eq; exact Hsteq |];
           rewrite (subst_cidx_spec_fix_step D mot (lift_cidx 0 (length env_a) idx) (length env_a) Hmot_safe), <- (lift_cidx_1_S D (length env_a) idx); apply cty_alpha_eq_refl);
        pose proof (ctype_demand_length D _ _ _ Hmot) as Hlen_vm;
        pose proof (core_derives_lengths D _ _ _ H) as [Hlen_us _];
        pose proof (core_derives_lengths D _ _ _ H0) as [Hlen_ub _];
        pose proof (core_derives_lengths D _ _ _ H1) as [Hlen_ust _];
        cbn [ccomp_demand ctype_demand_row length] in Hlen_vm, Hlen_us, Hlen_ub, Hlen_ust;
        rewrite length_app in Hlen_vm, Hlen_us, Hlen_ub, Hlen_ust; cbn [length] in Hlen_vm, Hlen_us, Hlen_ub, Hlen_ust;
        assert (Hrec0' : allows (nth_grade ust2 0) s_rec) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hust_tr) | rewrite vec_subst_nth_lt by lia; exact Hrec0]);
        assert (Hrec1' : allows (nth_grade ust2 1) s_rec) by
          (eapply allows_trans; [exact (branch_rel_nth D _ _ 1 Hust_tr) | rewrite vec_subst_nth_lt by lia; exact Hrec1]);
        assert (Hust_tl_br : branch_rel (tl (tl ust2)) (vec_subst (length env_a) z (tl (tl u_st)))) by
          (rewrite !vec_subst_tl by (destruct u_st; cbn in *; lia); apply branch_rel_tl, branch_rel_tl; exact Hust_tr);
        assert (Hrecok' : fix_recurrence_ok s_rec (tl (tl ust2))) by
          (unfold fix_recurrence_ok in Hrecok |- *;
           destruct (vec_is_zero (tl (tl u_st))) eqn:Ez;
           [ apply vec_is_zero_iff in Ez;
             replace (length (tl (tl u_st))) with (S (length env_a + length env_b)) in Ez by (destruct u_st as [| ? [| ? ?]]; cbn in *; lia);
             rewrite Ez, vec_subst_zero in Hust_tl_br by exact Hz_len;
             rewrite (branch_rel_vec_is_zero D ED _ _ Hust_tl_br); exact I
           | destruct (vec_is_zero (tl (tl ust2))); [exact I | exact Hrecok] ]);
        assert (Hdep2 : match term_as_cidx (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) scrut) with
                        | Some _ => True
                        | None => cty_uses_var 0 (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot) = false
                        end) by
          (destruct (term_as_cidx scrut) as [ci |] eqn:Es;
           [ destruct (term_as_cidx_subst_some D b env_a env_b scrut _ ci (lift_cidx 0 (length env_a) idx) Hb H Es) as [_ ->]; exact I
           | rewrite (term_as_cidx_subst_none _ _ _ _ Es);
             apply cty_uses_var_subst_cidx_0; [lia | exact Hmot_safe | rewrite (lift_cidx_1_S D (length env_a) idx); apply lift_cidx_uses_var_0 | exact Hdep] ]);
        assert (Hres_eq : cty_alpha_eq (spec_fix_subj_cty (subst_cidx_in_cterm (length env_a) (lift_cidx 0 (length env_a) idx) scrut)
                                         (subst_cidx_in_cty (S (length env_a)) (lift_cidx 0 (S (length env_a)) idx) mot))
                            (subst_cidx_in_cty (length env_a) (lift_cidx 0 (length env_a) idx) res_ty)) by
          (rewrite Hres; unfold spec_fix_subj_cty;
           destruct (term_as_cidx scrut) as [ci |] eqn:Es;
           [ destruct (term_as_cidx_subst_some D b env_a env_b scrut _ ci (lift_cidx 0 (length env_a) idx) Hb H Es) as [Hc_safe ->];
             pose proof (subst_cidx_in_cty_subst_cidx D mot ci (lift_cidx 0 (length env_a) idx) 0 (length env_a)
                           ltac:(lia) Hc_safe Hmot_safe) as Hcm;
             cbn [Nat.add] in Hcm; rewrite ?lift_cidx_0_0, <- (lift_cidx_1_S D (length env_a) idx) in Hcm; rewrite Hcm; apply cty_alpha_eq_refl
           | rewrite (term_as_cidx_subst_none _ _ _ _ Es);
             rewrite (subst_cidx_in_cty_unshift_0 D mot (lift_cidx 0 (length env_a) idx) (length env_a) Hdep Hmot_safe), <- (lift_cidx_1_S D (length env_a) idx);
             apply cty_alpha_eq_refl ]);
        eexists; rewrite <- (lift_cidx_1_S D (length env_a) idx); split; [| split; [| split]];
        [ eapply CoreFix;
          [ exact Hscr' | exact Hv_mot0 | exact Hbas' | exact Hbeq' | exact Hstp2 | exact Hsteq'
          | exact Hrec0' | exact Hrec1' | exact Hrecok' | exact Hdep2 | reflexivity ]
        | cbn [cresult_type]; exact Hres_eq
        | cbn [ccomp_demand];
          assert (Hlen_tlu : length (tl (tl u_st)) = S (length env_a + length env_b)) by (destruct u_st as [| ? [| ? ?]]; cbn in *; lia);
          rewrite (vec_subst_add D (length env_a) z u_s (vec_add u_b (vec_scale s_rec (tl (tl u_st)))) (length env_b))
            by (try exact Hz_len; try (rewrite vec_add_length by (rewrite vec_scale_length; lia)); lia);
          rewrite (vec_subst_add D (length env_a) z u_b (vec_scale s_rec (tl (tl u_st))) (length env_b))
            by (try exact Hz_len; try rewrite vec_scale_length; lia);
          rewrite vec_subst_scale; apply branch_rel_add; [exact Hus' | apply branch_rel_add; [exact Hub' | apply branch_rel_scale; exact Hust_tl_br]]
        | cbn [ctype_demand_row];
          rewrite (vec_subst_add D (length env_a) z (tl v_mot) (vec_scale (nth_grade v_mot 0) u_s) (length env_b))
            by (try exact Hz_len; try rewrite vec_scale_length; destruct v_mot; cbn in *; lia);
          rewrite vec_subst_scale; apply branch_rel_add;
          [ rewrite vec_subst_tl by lia; apply branch_rel_tl; exact Hbr_mot
          | apply branch_rel_scale_grade;
            [ eapply allows_trans; [exact (branch_rel_nth D _ _ 0 Hbr_mot) | rewrite vec_subst_nth_lt by lia; apply allows_refl]
            | intro Hnone; pose proof (branch_rel_nth D _ _ 0 Hbr_mot) as Hn0;
              unfold branch_rel in Hbr_mot; rewrite Hnone in Hbr_mot; rewrite Hbr_mot, vec_subst_nth_lt by lia; reflexivity
            | exact Hus' ] ] ]
    end.
  - (* CRecordElemNil *)
    eexists _, _; split; [constructor |];
    rewrite !length_app, subst_cidx_cenv_length; cbn [length]; rewrite Nat.add_succ_r, vec_subst_zero by exact Hz_len;
    split; apply branch_rel_refl.
  - (* CRecordElemCons *)
    lazymatch goal with
    | Htv : cty_alpha_eq t_v ft, Hdt : CTypeDemand _ ft dt, Hrec : CRecordElemDerives _ _ _ _ |- _ =>
        destruct (IHCoreDerives env_a eq_refl Hsafe) as [[tv' uv' vv'] [Hv' [Htv' [Huv' Hvv']]]];
        cbn [cresult_type ccomp_demand ctype_demand_row] in Htv', Huv', Hvv';
        destruct (subst_ctype_demand D idx z env_a b env_b ft dt Hb Hsafe Hidx Hdt) as [dt' [Hdt' Hbr_dt]];
        destruct (IHCoreDerives0 env_a eq_refl Hsafe) as [ur' [vr' [Hrest' [Hur' Hvr']]]];
        eexists _, _; split;
        [ eapply CRecordElemCons;
          [ exact Hv'
          | eapply cty_alpha_eq_trans; [exact Htv' | apply subst_cidx_alpha_eq; exact Htv]
          | exact Hdt'
          | exact Hrest' ]
        | split;
          [ pose proof (core_derives_lengths D _ _ _ H) as [Hlen_uv _];
            pose proof (record_elem_derives_lengths D _ _ _ _ Hrec) as [Hlen_ur _];
            cbn [ccomp_demand ctype_demand_row length] in Hlen_uv, Hlen_ur;
            rewrite length_app in Hlen_uv, Hlen_ur; cbn [length] in Hlen_uv, Hlen_ur;
            rewrite (vec_subst_add D (length env_a) z (vec_scale fg u_v) u_rest (length env_b))
              by (try exact Hz_len; try rewrite vec_scale_length; lia);
            rewrite vec_subst_scale; apply branch_rel_add; [apply branch_rel_scale; exact Huv' | exact Hur']
          | pose proof (ctype_demand_length D _ _ _ Hdt) as Hlen_dt;
            pose proof (record_elem_derives_lengths D _ _ _ _ Hrec) as [_ Hlen_vr];
            cbn [ccomp_demand ctype_demand_row length] in Hlen_dt, Hlen_vr;
            rewrite length_app in Hlen_dt, Hlen_vr; cbn [length] in Hlen_dt, Hlen_vr;
            rewrite (vec_subst_add D (length env_a) z dt v_rest (length env_b)) by lia;
            apply branch_rel_add; [exact Hbr_dt | exact Hvr'] ] ]
    end.
Qed.

End GradedCoreMetaValueSubst.
