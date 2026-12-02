(* SPDX-License-Identifier: Apache-2.0 *)

From Corelib Require Import Init.Datatypes.
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Bool.Bool Lia.
Require Import graded_pure graded_domains graded_core graded_core_meta_base graded_core_meta_subst_helpers.
Import ListNotations GradedDomains GradedCore GradedCoreMetaBase GradedCoreMetaSubstHelpers.
Local Arguments Nat.ltb !_ !_ : simpl nomatch.
Local Arguments Nat.eqb !_ !_ : simpl nomatch.

Module GradedCoreMetaIrrelevance.

Local Ltac lia := first [ fast_nat | Lia.lia ].

(* ================================================================= *)
(* Part A3: Zero-Type-Use Irrelevance                                *)
(* ================================================================= *)

Fixpoint cidx_nonzero_uses_var {D : JoinDomain} (k : nat) (i : cidx D) : bool :=
  match i with
  | CIdxVar x => Nat.eqb x k
  | CIdxLit _ => false
  | CIdxAdd l r => cidx_nonzero_uses_var k l || cidx_nonzero_uses_var k r
  | CIdxProm q i' => if grade_eqb q zero then false else cidx_nonzero_uses_var k i'
  | CIdxUnbox b => Nat.eqb b k
  | CIdxFst p => Nat.eqb p k
  | CIdxSnd p => Nat.eqb p k
  | CIdxCase s l r =>
      Nat.eqb s k || cidx_nonzero_uses_var (S k) l || cidx_nonzero_uses_var (S k) r
  end.

Fixpoint cty_nonzero_uses_var {D : JoinDomain} (k : nat) (T : cty D) : bool :=
  match T with
  | CNat | CBool | CUniv _ => false
  | CVec elem len => cty_nonzero_uses_var k elem || cidx_nonzero_uses_var k len
  | CTVar x => Nat.eqb x k
  | CTProm q inner => if grade_eqb q zero then false else cty_nonzero_uses_var k inner
  | CTUnbox b => Nat.eqb b k
  | CPi _ _ _ dom cod => cty_nonzero_uses_var k dom || cty_nonzero_uses_var (S k) cod
  | CSigma _ _ f s => cty_nonzero_uses_var k f || cty_nonzero_uses_var (S k) s
  | CBox _ inner => cty_nonzero_uses_var k inner
  | CSum l r => cty_nonzero_uses_var k l || cty_nonzero_uses_var k r
  | CRecord _ fields => existsb (fun '(_, _, ft) => cty_nonzero_uses_var k ft) fields
  | CInd _ indices => existsb (cidx_nonzero_uses_var k) indices
  end.

Fixpoint no_zero_prom_cidx {D : JoinDomain} (i : cidx D) : Prop :=
  match i with
  | CIdxVar _ | CIdxLit _ | CIdxUnbox _ | CIdxFst _ | CIdxSnd _ => True
  | CIdxAdd l r => no_zero_prom_cidx l /\ no_zero_prom_cidx r
  | CIdxProm q i' => q <> zero /\ no_zero_prom_cidx i'
  | CIdxCase _ l r => no_zero_prom_cidx l /\ no_zero_prom_cidx r
  end.

Fixpoint no_zero_prom_cty {D : JoinDomain} (T : cty D) : Prop :=
  match T with
  | CNat | CBool | CUniv _ | CTVar _ | CTUnbox _ => True
  | CVec elem len => no_zero_prom_cty elem /\ no_zero_prom_cidx len
  | CTProm q inner => q <> zero /\ no_zero_prom_cty inner
  | CPi _ _ _ dom cod | CSigma _ _ dom cod => no_zero_prom_cty dom /\ no_zero_prom_cty cod
  | CBox _ inner => no_zero_prom_cty inner
  | CSum l r => no_zero_prom_cty l /\ no_zero_prom_cty r
  | CRecord _ fields =>
      (fix fields_nz (fs : list (nat * grade D * cty D)) : Prop :=
         match fs with
         | [] => True
         | (_, _, ft) :: rest => no_zero_prom_cty ft /\ fields_nz rest
         end) fields
  | CInd _ indices => Forall no_zero_prom_cidx indices
  end.

Lemma cidx_nonzero_uses_var_no_zero : forall (D : JoinDomain) k (i : cidx D),
  no_zero_prom_cidx i ->
  cidx_nonzero_uses_var k i = cidx_uses_var k i.
Proof.
  intros D k i. revert k. induction i; intros k Hnz; cbn in *; try reflexivity.
  - destruct Hnz as [H1 H2]. rewrite (IHi1 k H1), (IHi2 k H2). reflexivity.
  - destruct Hnz as [Hq Hi]. destruct (grade_eqb_spec D q zero); [contradiction | apply IHi; exact Hi].
  - destruct Hnz as [H1 H2]. rewrite (IHi1 (S k) H1), (IHi2 (S k) H2). reflexivity.
Qed.

Lemma cty_nonzero_uses_var_no_zero : forall (D : JoinDomain) k (T : cty D),
  no_zero_prom_cty T ->
  cty_nonzero_uses_var k T = cty_uses_var k T.
Proof.
  intros D k T. revert k. induction T using cty_ind_nested; intros k Hnz; cbn in *; try reflexivity;
    try (apply IHT; exact Hnz);
    try (destruct Hnz as [H1 H2]; rewrite (IHT1 k H1), (IHT2 k H2); reflexivity);
    try (destruct Hnz as [H1 H2]; rewrite (IHT1 k H1), (IHT2 (S k) H2); reflexivity).
  - destruct Hnz as [H1 H2]. rewrite (IHT k H1), (cidx_nonzero_uses_var_no_zero D k len H2). reflexivity.
  - destruct Hnz as [Hq Hi]. destruct (grade_eqb_spec D q zero); [contradiction | apply IHT; exact Hi].
  - induction fields as [| [[fn fg] ft] rest IH]; cbn; [reflexivity |].
    inversion H; subst. cbn in H2. destruct Hnz as [H4 H5]. rewrite (H2 k H4), (IH H3 H5). reflexivity.
  - induction indices as [| idx rest IH]; cbn; [reflexivity |].
    inversion Hnz; subst. rewrite (cidx_nonzero_uses_var_no_zero D k idx H1), (IH H2). reflexivity.
Qed.

Lemma nth_grade_vec_single_eq : forall (D : JoinDomain) n x (q : grade D),
  x < n -> nth_grade (vec_single n x q) x = q.
Proof.
  intros D n. induction n as [| n IH]; intros [| x] q Hlt; cbn; try lia; [reflexivity |].
  apply IH; lia.
Qed.

Lemma nth_grade_vec_add : forall (D : JoinDomain) (u v : list (grade D)) k,
  length u = length v ->
  nth_grade (vec_add u v) k = add (nth_grade u k) (nth_grade v k).
Proof.
  intros D u. induction u as [| a u IH]; intros [| b v] [| k] Hlen; unfold nth_grade, nth_default in *; cbn in *; try lia;
    try (rewrite add_zero; reflexivity); try reflexivity.
  apply IH; lia.
Qed.

Lemma nth_grade_vec_scale : forall (D : JoinDomain) (q : grade D) (u : list (grade D)) k,
  nth_grade (vec_scale q u) k = mul q (nth_grade u k).
Proof.
  intros D q u. induction u as [| a u IH]; intros [| k]; unfold nth_grade, nth_default in *; cbn in *;
    try (rewrite mul_zero_r; reflexivity); try reflexivity.
  apply IH.
Qed.

Lemma BranchVec_nth_zero : forall (D : JoinDomain),
  ErasureDomain D ->
  forall (u1 u2 u : list (grade D)) k,
    length u1 = length u2 ->
    BranchVec u1 u2 u ->
    nth_grade u k = zero ->
    nth_grade u1 k = zero /\ nth_grade u2 k = zero.
Proof.
  intros D ED u1 u2 u k Hlen Hbr Hz. unfold BranchVec in Hbr.
  destruct (grade_join D) as [j |] eqn:Hj.
  - subst u.
    pose proof (vec_allows_join_left D j u1 u2 Hj Hlen) as Hl.
    pose proof (vec_allows_join_right D j u1 u2 Hj Hlen) as Hr.
    split; apply (erasure_allows_zero_eq D ED); rewrite <- Hz;
      [eapply vec_allows_nth; exact Hl | eapply vec_allows_nth; exact Hr].
  - destruct Hbr as [-> ->]. split; exact Hz.
Qed.

Lemma core_zero_idx_use : forall (D : JoinDomain),
  ErasureDomain D ->
  forall (env : cenv D) (i : cidx D) (d : list (grade D)) k,
    CIdxDemand env i d ->
    k < length env ->
    nth_grade d k = zero ->
    cidx_nonzero_uses_var k i = false.
Proof.
  intros D ED env i d k H. revert k.
  induction H; intros k Hlt Hz; cbn in *; try reflexivity.
  - destruct (Nat.eq_dec x k) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
    exfalso. rewrite nth_grade_vec_single_eq in Hz by exact Hlt.
    apply (erasure_one_nonzero D ED). rewrite Hz. apply allows_refl.
  - rewrite nth_grade_vec_add in Hz by (erewrite !cidx_demand_length by eassumption; reflexivity).
    apply (erasure_add_zero D ED) in Hz as [Hz1 Hz2].
    rewrite (IHCIdxDemand1 k Hlt Hz1), (IHCIdxDemand2 k Hlt Hz2). reflexivity.
  - destruct (grade_eqb_spec D q zero) as [-> | Hnz]; [reflexivity |].
    rewrite nth_grade_vec_scale in Hz.
    apply (erasure_mul_zero D ED) in Hz as [Hq | Hd]; [contradiction |].
    apply IHCIdxDemand; [exact Hlt | exact Hd].
  - destruct (Nat.eq_dec b k) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
    exfalso. rewrite nth_grade_vec_single_eq in Hz by exact Hlt.
    apply (erasure_one_nonzero D ED). rewrite Hz. apply allows_refl.
  - destruct (Nat.eq_dec p k) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
    exfalso. rewrite nth_grade_vec_single_eq in Hz by exact Hlt.
    apply (erasure_one_nonzero D ED). rewrite Hz. apply allows_refl.
  - destruct (Nat.eq_dec p k) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
    exfalso. rewrite nth_grade_vec_single_eq in Hz by exact Hlt.
    apply (erasure_one_nonzero D ED). rewrite Hz. apply allows_refl.
  - pose proof (cidx_demand_length D _ _ _ H1) as Hlen1.
    pose proof (cidx_demand_length D _ _ _ H2) as Hlen2.
    cbn [length] in Hlen1, Hlen2.
    pose proof (BranchVec_length D (tl dl) (tl dr) d_br ltac:(rewrite !length_tl, Hlen1, Hlen2; reflexivity) H3) as Hlen_br.
    rewrite nth_grade_vec_add in Hz by (rewrite vec_single_length, Hlen_br, length_tl, Hlen1; lia).
    apply (erasure_add_zero D ED) in Hz as [Hzs Hzb].
    destruct (BranchVec_nth_zero D ED (tl dl) (tl dr) d_br k ltac:(rewrite !length_tl, Hlen1, Hlen2; reflexivity) H3 Hzb) as [Hzl Hzr].
    destruct (Nat.eq_dec s k) as [-> | Hne].
    + exfalso. rewrite nth_grade_vec_single_eq in Hzs by exact Hlt.
      apply (erasure_one_nonzero D ED). rewrite Hzs. apply allows_refl.
    + apply Nat.eqb_neq in Hne. rewrite Hne.
      assert (Htl1 : nth_grade dl (S k) = zero) by (destruct dl; cbn in *; [reflexivity | exact Hzl]).
      assert (Htl2 : nth_grade dr (S k) = zero) by (destruct dr; cbn in *; [reflexivity | exact Hzr]).
      rewrite (IHCIdxDemand1 (S k) ltac:(cbn; lia) Htl1), (IHCIdxDemand2 (S k) ltac:(cbn; lia) Htl2).
      reflexivity.
Qed.

Lemma crecord_field_demand_length : forall (D : JoinDomain) (env : cenv D) fs df,
  CRecordFieldDemand env fs df -> length df = length env.
Proof.
  intros D env fs df H. induction H; [apply vec_zero_length | rewrite vec_add_length; [eapply ctype_demand_length; eassumption |]].
  erewrite ctype_demand_length by eassumption. symmetry; exact IHCRecordFieldDemand.
Qed.

Lemma core_zero_type_use : forall (D : JoinDomain),
  ErasureDomain D ->
  forall (env : cenv D) (T : cty D) (d : list (grade D)) k,
    CTypeDemand env T d ->
    k < length env ->
    nth_grade d k = zero ->
    cty_nonzero_uses_var k T = false.
Proof.
  intros D ED env T d k H. revert k.
  induction H using CTypeDemand_ind_mut with
    (P := fun env T d _ => forall k, k < length env -> nth_grade d k = zero -> cty_nonzero_uses_var k T = false)
    (P0 := fun env fs df _ => forall k, k < length env -> nth_grade df k = zero ->
      existsb (fun '(_, _, ft) => cty_nonzero_uses_var k ft) fs = false)
    (P1 := fun env ls dl _ => forall k, k < length env -> nth_grade dl k = zero ->
      existsb (cidx_nonzero_uses_var k) ls = false);
    intros k Hlt Hz; cbn in *; try reflexivity.
  - rewrite nth_grade_vec_add in Hz by (erewrite ctype_demand_length, cidx_demand_length by eassumption; reflexivity).
    apply (erasure_add_zero D ED) in Hz as [Hze Hzd].
    lazymatch goal with
    | Hlen : CIdxDemand env len _ |- _ =>
      rewrite (IHCTypeDemand k Hlt Hze), (core_zero_idx_use D ED _ _ _ k Hlen Hlt Hzd); reflexivity
    end.
  - destruct (Nat.eq_dec x k) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
    exfalso. rewrite nth_grade_vec_single_eq in Hz by exact Hlt.
    apply (erasure_one_nonzero D ED). rewrite Hz. apply allows_refl.
  - destruct (grade_eqb_spec D q zero) as [-> | Hnz]; [reflexivity |].
    rewrite nth_grade_vec_scale in Hz.
    apply (erasure_mul_zero D ED) in Hz as [Hq | Hd]; [contradiction |].
    apply IHCTypeDemand; [exact Hlt | exact Hd].
  - destruct (Nat.eq_dec b k) as [-> | Hne]; [| apply Nat.eqb_neq; exact Hne].
    exfalso. rewrite nth_grade_vec_single_eq in Hz by exact Hlt.
    apply (erasure_one_nonzero D ED). rewrite Hz. apply allows_refl.
  - pose proof (ctype_demand_length D _ _ _ H) as Hlena.
    pose proof (ctype_demand_length D _ _ _ H0) as Hlenb. cbn [length] in Hlenb.
    rewrite nth_grade_vec_add in Hz by (rewrite length_tl, Hlena, Hlenb; lia).
    apply (erasure_add_zero D ED) in Hz as [Hza Hzb].
    assert (Htl : nth_grade b (S k) = zero) by (destruct b; cbn in *; [reflexivity | exact Hzb]).
    rewrite (IHCTypeDemand1 k Hlt Hza), (IHCTypeDemand2 (S k) ltac:(cbn; lia) Htl). reflexivity.
  - pose proof (ctype_demand_length D _ _ _ H) as Hlena.
    pose proof (ctype_demand_length D _ _ _ H0) as Hlenb. cbn [length] in Hlenb.
    rewrite nth_grade_vec_add in Hz by (rewrite length_tl, Hlena, Hlenb; lia).
    apply (erasure_add_zero D ED) in Hz as [Hza Hzb].
    assert (Htl : nth_grade b (S k) = zero) by (destruct b; cbn in *; [reflexivity | exact Hzb]).
    rewrite (IHCTypeDemand1 k Hlt Hza), (IHCTypeDemand2 (S k) ltac:(cbn; lia) Htl). reflexivity.
  - apply IHCTypeDemand; [exact Hlt | exact Hz].
  - rewrite nth_grade_vec_add in Hz by (erewrite !ctype_demand_length by eassumption; reflexivity).
    apply (erasure_add_zero D ED) in Hz as [Hzl Hzr].
    rewrite (IHCTypeDemand1 k Hlt Hzl), (IHCTypeDemand2 k Hlt Hzr). reflexivity.
  - apply IHCTypeDemand; [exact Hlt | exact Hz].
  - apply IHCTypeDemand; [exact Hlt | exact Hz].
  - rewrite nth_grade_vec_add in Hz by (erewrite ctype_demand_length, crecord_field_demand_length by eassumption; reflexivity).
    apply (erasure_add_zero D ED) in Hz as [Hzt Hzr].
    lazymatch goal with
    | Hft : forall _, _ -> _ -> cty_nonzero_uses_var _ _ = false,
      Hfs : forall _, _ -> _ -> existsb _ _ = false |- _ =>
      rewrite (Hft k Hlt Hzt), (Hfs k Hlt Hzr); reflexivity
    end.
  - rewrite nth_grade_vec_add in Hz by (erewrite cidx_demand_length, cidx_list_demand_length by eassumption; reflexivity).
    apply (erasure_add_zero D ED) in Hz as [Hzi Hzr].
    lazymatch goal with
    | Hci : CIdxDemand env _ _,
      Hls : forall _, _ -> _ -> existsb _ _ = false |- _ =>
      rewrite (core_zero_idx_use D ED _ _ _ k Hci Hlt Hzi), (Hls k Hlt Hzr); reflexivity
    end.
Qed.

Theorem core_zero_type_use_irrelevance : forall (D : JoinDomain),
  ErasureDomain D ->
  forall (env : cenv D) (T : cty D) (d : list (grade D)) k,
    CTypeDemand env T d ->
    k < length env ->
    allows (nth_grade d k) zero ->
    no_zero_prom_cty T ->
    cty_uses_var k T = false /\
    (forall val1 val2, subst_cidx_in_cty k val1 T = subst_cidx_in_cty k val2 T) /\
    (forall U1 U2, subst_tvar_in_cty k U1 T = subst_tvar_in_cty k U2 T).
Proof.
  intros D ED env T d k HT Hlt Hall Hnz.
  apply (erasure_allows_zero_eq D ED) in Hall.
  pose proof (core_zero_type_use D ED env T d k HT Hlt Hall) as Hnu.
  rewrite (cty_nonzero_uses_var_no_zero D k T Hnz) in Hnu.
  split; [exact Hnu |].
  assert (Hci_eq : forall (i : cidx D) k0 v1 v2,
    cidx_uses_var k0 i = false -> subst_cidx k0 v1 i = subst_cidx k0 v2 i).
  { induction i; intros k0 v1 v2 Hi; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hi as [H1 H2]; rewrite (IHi1 k0 v1 v2 H1), (IHi2 k0 v1 v2 H2); reflexivity);
      try (f_equal; apply IHi; exact Hi).
    - rewrite Hi. reflexivity.
    - apply orb_false_iff in Hi as [H12 H3]. apply orb_false_iff in H12 as [H1 H2].
      rewrite (IHi1 (S k0) (lift_cidx 0 1 v1) (lift_cidx 0 1 v2) H2),
              (IHi2 (S k0) (lift_cidx 0 1 v1) (lift_cidx 0 1 v2) H3). reflexivity. }
  assert (Hcty_cidx : forall (U : cty D) k0 v1 v2,
    cty_uses_var k0 U = false -> subst_cidx_in_cty k0 v1 U = subst_cidx_in_cty k0 v2 U).
  { induction U using cty_ind_nested; intros k0 v1 v2 HU; cbn in *; try reflexivity;
      try (f_equal; apply IHU; exact HU);
      try (apply orb_false_iff in HU as [H1 H2]; rewrite (IHU1 k0 v1 v2 H1), (IHU2 k0 v1 v2 H2); reflexivity);
      try (apply orb_false_iff in HU as [H1 H2]; rewrite (IHU1 k0 v1 v2 H1), (IHU2 (S k0) (lift_cidx 0 1 v1) (lift_cidx 0 1 v2) H2); reflexivity).
    - apply orb_false_iff in HU as [H1 H2]. rewrite (IHU k0 v1 v2 H1), (Hci_eq len k0 v1 v2 H2). reflexivity.
    - f_equal. induction fields as [| [[fn fg] ft] rest IH]; cbn in *; [reflexivity |].
      inversion H; subst. cbn in H2. apply orb_false_iff in HU as [Hu1 Hu2].
      rewrite (H2 k0 v1 v2 Hu1), (IH H3 Hu2). reflexivity.
    - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
      apply orb_false_iff in HU as [Hu1 Hu2]. rewrite (Hci_eq idx k0 v1 v2 Hu1), (IH Hu2). reflexivity. }
  assert (Hcty_tvar : forall (U : cty D) k0 V1 V2,
    cty_uses_var k0 U = false -> subst_tvar_in_cty k0 V1 U = subst_tvar_in_cty k0 V2 U).
  { induction U using cty_ind_nested; intros k0 V1 V2 HU; cbn in *; try reflexivity;
      try (f_equal; apply IHU; exact HU);
      try (apply orb_false_iff in HU as [H1 H2]; rewrite (IHU1 k0 V1 V2 H1), (IHU2 k0 V1 V2 H2); reflexivity);
      try (apply orb_false_iff in HU as [H1 H2]; rewrite (IHU1 k0 V1 V2 H1), (IHU2 (S k0) (lift_cty 0 1 V1) (lift_cty 0 1 V2) H2); reflexivity).
    - apply orb_false_iff in HU as [H1 H2]. rewrite (IHU k0 V1 V2 H1). reflexivity.
    - rewrite HU; reflexivity.
    - f_equal. induction fields as [| [[fn fg] ft] rest IH]; cbn in *; [reflexivity |].
      inversion H; subst. cbn in H2. apply orb_false_iff in HU as [Hu1 Hu2].
      rewrite (H2 k0 V1 V2 Hu1), (IH H3 Hu2). reflexivity. }
  split; [intros v1 v2; apply Hcty_cidx; exact Hnu | intros V1 V2; apply Hcty_tvar; exact Hnu].
Qed.

End GradedCoreMetaIrrelevance.
