(* SPDX-License-Identifier: Apache-2.0 *)

From Corelib Require Import Init.Datatypes.
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Bool.Bool Lia.
Require Import graded_pure graded_domains graded_core.
Import ListNotations GradedDomains GradedCore.
Local Arguments Nat.ltb !_ !_ : simpl nomatch.
Local Arguments Nat.eqb !_ !_ : simpl nomatch.

Module GradedCoreMetaBase.

Ltac fast_nat :=
  match goal with
  | |- ?G => tryif has_evar G then fail else idtac
  end;
  solve
  [ apply Nat.le_refl
  | apply Nat.le_0_l
  | apply Nat.lt_0_succ
  | apply Nat.lt_succ_diag_r
  | match goal with
    | |- @eq nat ?a ?a => exact eq_refl
    | H : @eq nat ?a ?b |- @eq nat ?a ?b => exact H
    | H : @eq nat ?a ?b |- @eq nat ?b ?a => exact (eq_sym H)
    | H : @eq nat (S _) 0 |- _ => discriminate H
    | H : @eq nat 0 (S _) |- _ => discriminate H
    | |- ~ @eq nat (S _) 0 => discriminate
    | |- ~ @eq nat 0 (S _) => discriminate
    | H : ?a < ?b |- ?a < ?b => exact H
    | H : ?a <= ?b |- ?a <= ?b => exact H
    | H : _ < 0 |- _ => exfalso; exact (Nat.nlt_0_r _ H)
    | H : S _ <= 0 |- _ => exfalso; exact (Nat.nle_succ_0 _ H)
    | H : ?x < ?x |- _ => exfalso; exact (Nat.lt_irrefl _ H)
    | H : ~ @eq nat ?x ?x |- _ => exfalso; exact (H eq_refl)
    | H : S ?a < S ?b |- ?a < ?b => exact (proj1 (Nat.succ_lt_mono _ _) H)
    | H : ?a < ?b |- S ?a < S ?b => exact (proj2 (Nat.succ_lt_mono _ _) H)
    | H : S ?a <= S ?b |- ?a <= ?b => exact (proj1 (Nat.succ_le_mono _ _) H)
    | H : ?a <= ?b |- S ?a <= S ?b => exact (proj2 (Nat.succ_le_mono _ _) H)
    | H : ?a < ?b |- ?a <= ?b => exact (Nat.lt_le_incl _ _ H)
    | H : ?a < ?b |- ?a < S ?b => exact (Nat.lt_lt_succ_r _ _ H)
    | H : ?a <= ?b |- ?a <= S ?b => exact (Nat.le_le_succ_r _ _ H)
    | H : ?a <= ?b |- ?a < S ?b => exact (proj2 (Nat.lt_succ_r _ _) H)
    | H : ?a < S ?b |- ?a <= ?b => exact (proj1 (Nat.lt_succ_r _ _) H)
    | H : S ?a <= ?b |- ?a < ?b => exact H
    | H : ?a < ?b |- S ?a <= ?b => exact H
    | H : ?a < ?b |- ?a <> ?b => exact (Nat.lt_neq _ _ H)
    | H : ?a < ?b |- ?b <> ?a => exact (Nat.neq_sym _ _ (Nat.lt_neq _ _ H))
    | H : ?a < ?b, H2 : ?b <= ?a |- _ => exfalso; exact (Nat.lt_nge _ _ H H2)
    | H : ?a < ?b, H2 : ?b < ?a |- _ => exfalso; exact (Nat.lt_asymm _ _ H H2)
    | H : @eq nat (S ?a) (S ?b) |- @eq nat ?a ?b => exact (Nat.succ_inj _ _ H)
    | H : @eq nat (S (S ?a)) (S (S ?b)) |- @eq nat ?a ?b => exact (Nat.succ_inj _ _ (Nat.succ_inj _ _ H))
    | H : @eq nat ?a ?b |- @eq nat (S ?a) (S ?b) => exact (f_equal S H)
    | H : ~ @eq nat (S ?a) (S ?b) |- ~ @eq nat ?a ?b => exact (fun Hneq => H (f_equal S Hneq))
    | H : ~ @eq nat ?a ?b |- ~ @eq nat (S ?a) (S ?b) => exact (fun Hneq => H (Nat.succ_inj _ _ Hneq))
    | |- @eq nat (?a + 0) ?a => exact (Nat.add_0_r a)
    | |- @eq nat ?a (?a + 0) => exact (eq_sym (Nat.add_0_r a))
    | |- @eq nat (?a - 0) ?a => exact (Nat.sub_0_r a)
    | |- @eq nat ?a (?a - 0) => exact (eq_sym (Nat.sub_0_r a))
    | |- @eq nat (?a - ?a) 0 => exact (Nat.sub_diag a)
    | |- @eq nat (?a + S ?b) (S (?a + ?b)) => exact (Nat.add_succ_r a b)
    | |- @eq nat (S (?a + ?b)) (?a + S ?b) => exact (eq_sym (Nat.add_succ_r a b))
    | |- @eq nat (?a + ?b) (?b + ?a) => exact (Nat.add_comm a b)
    | |- ?a <= ?a + ?b => exact (Nat.le_add_r a b)
    | |- ?b <= ?a + ?b => exact (Nat.le_add_l b a)
    | H : ?a < ?b |- ?a < ?b + _ => exact (Nat.lt_le_trans _ _ _ H (Nat.le_add_r _ _))
    | H : ?a <= ?b |- ?a <= ?b + _ => exact (Nat.le_trans _ _ _ H (Nat.le_add_r _ _))
    | H : ?a < ?b, H2 : ?b < ?c |- ?a < ?c => exact (Nat.lt_trans _ _ _ H H2)
    | H : ?a <= ?b, H2 : ?b <= ?c |- ?a <= ?c => exact (Nat.le_trans _ _ _ H H2)
    | H : ?a < ?b, H2 : ?b <= ?c |- ?a < ?c => exact (Nat.lt_le_trans _ _ _ H H2)
    | H : ?a <= ?b, H2 : ?b < ?c |- ?a < ?c => exact (Nat.le_lt_trans _ _ _ H H2)
    end
  ].


Local Ltac lia := first [ fast_nat | Lia.lia ].

Scheme CTypeDemand_ind_mut := Induction for CTypeDemand Sort Prop
  with CRecordFieldDemand_ind_mut := Induction for CRecordFieldDemand Sort Prop
  with CIdxListDemand_ind_mut := Induction for CIdxListDemand Sort Prop.

Scheme CUniverseLevel_ind_mut := Induction for CUniverseLevel Sort Prop
  with CRecordFieldLevel_ind_mut := Induction for CRecordFieldLevel Sort Prop.

(* ================================================================= *)
(* Part 1: Domain Erasure Laws, Lengths, and Vector Algebra          *)
(* ================================================================= *)

Record ErasureDomain (D : JoinDomain) : Prop := {
  erasure_one_nonzero : ~ allows one (@zero D);
  erasure_allows_zero_eq : forall a, allows a (@zero D) -> a = zero;
  erasure_add_zero : forall a b, @add D a b = zero -> a = zero /\ b = zero;
  erasure_mul_zero : forall a b, @mul D a b = zero -> a = zero \/ b = zero
}.

Lemma nat_exact_erasure : ErasureDomain NatExactJoin.
Proof.
  constructor; cbn; [discriminate | auto | intros; lia | intros a b H; apply Nat.eq_mul_0; exact H].
Qed.

Lemma nat_bound_erasure : ErasureDomain NatBoundJoin.
Proof.
  constructor; cbn; [lia | intros; lia | intros; lia | intros a b H; apply Nat.eq_mul_0; exact H].
Qed.

Lemma presence_erasure : ErasureDomain PresenceJoin.
Proof.
  constructor; cbn; unfold presence_le.
  - intro H. discriminate (H eq_refl).
  - intros [] H; [discriminate (H eq_refl) | reflexivity].
  - intros [] [] H; cbn in H; try discriminate; auto.
  - intros [] [] H; cbn in H; auto.
Qed.

Lemma linear_erasure : ErasureDomain LinearDomain.
Proof.
  constructor; cbn; [discriminate | auto | intros [] [] H; cbn in H; try discriminate; auto | intros [] [] H; cbn in H; try discriminate; auto].
Qed.

Lemma affine_erasure : ErasureDomain AffineDomain.
Proof.
  constructor; cbn; [auto | intros [] H; cbn in H; try contradiction; reflexivity | intros [] [] H; cbn in H; try discriminate; auto | intros [] [] H; cbn in H; try discriminate; auto].
Qed.

Lemma security_erasure : ErasureDomain SecurityLoHi.
Proof.
  constructor; cbn; unfold sec_le.
  - intro H. discriminate (H eq_refl).
  - intros [] H; [reflexivity | discriminate (H eq_refl)].
  - intros [] [] H; cbn in H; try discriminate; auto.
  - intros [] [] H; cbn in H; auto.
Qed.

Lemma vec_allows_zero_eq : forall (D : JoinDomain),
  ErasureDomain D ->
  forall (u : list (grade D)), vec_allows u (vec_zero (D := D) (length u)) -> u = vec_zero (D := D) (length u).
Proof.
  intros D ED u. unfold vec_allows, vec_zero.
  induction u as [| a u IH]; intro H; cbn in *; [reflexivity |].
  inversion H as [| ? ? ? ? Ha Hrest]; subst.
  apply (erasure_allows_zero_eq D ED) in Ha. subst a.
  f_equal. apply IH; exact Hrest.
Qed.

Lemma nth_grade_zero : forall (D : JoinDomain) n k,
  nth_grade (vec_zero (D := D) n) k = zero.
Proof.
  intros D n. induction n as [| n IH]; intros [| k]; cbn; [reflexivity | reflexivity | reflexivity | apply IH].
Qed.

Lemma nth_grade_single_same : forall (D : JoinDomain) n x q,
  x < n -> nth_grade (vec_single (D := D) n x q) x = q.
Proof.
  intros D n. induction n as [| n IH]; intros [| x] q Hlt; cbn; try lia; [reflexivity | apply IH; lia].
Qed.

Lemma nth_grade_single_other : forall (D : JoinDomain) n x y q,
  x <> y -> nth_grade (vec_single (D := D) n x q) y = zero.
Proof.
  intros D n. induction n as [| n IH]; intros [| x] [| y] q Hne; cbn;
    try reflexivity; try congruence; try apply nth_grade_zero.
  apply IH; lia.
Qed.

Lemma nth_grade_add : forall (D : JoinDomain) (u v : list (grade D)) k,
  length u = length v ->
  nth_grade (vec_add u v) k = add (nth_grade u k) (nth_grade v k).
Proof.
  intros D u. induction u as [| a u IH]; intros [| b v] k Hlen; cbn in *; try discriminate.
  - unfold nth_grade, nth_default. destruct k; cbn; rewrite (add_zero D); reflexivity.
  - unfold nth_grade, nth_default in *. destruct k; cbn; [reflexivity | apply IH; congruence].
Qed.

Lemma mul_zero_r : forall (D : Domain) (q : grade D),
  mul q zero = zero.
Proof.
  intros D q. rewrite (mul_comm D q zero). apply (mul_zero D).
Qed.

Lemma nth_grade_scale : forall (D : JoinDomain) (q : grade D) u k,
  nth_grade (vec_scale q u) k = mul q (nth_grade u k).
Proof.
  intros D q u. induction u as [| a u IH]; intros [| k]; cbn;
    rewrite ?(mul_zero_r D); try reflexivity; apply IH.
Qed.

Lemma nth_grade_allows : forall (D : JoinDomain) (u v : list (grade D)) k,
  vec_allows u v -> allows (nth_grade u k) (nth_grade v k).
Proof.
  intros D u v k H. revert k. induction H; intros [| k]; cbn;
    try apply allows_refl; try assumption; apply IHForall2.
Qed.

Lemma nth_grade_tl : forall (D : JoinDomain) (u : list (grade D)) k,
  nth_grade (tl u) k = nth_grade u (S k).
Proof.
  intros D [| a u] k; cbn; [destruct k; reflexivity | reflexivity].
Qed.

Lemma BranchVec_length : forall (D : JoinDomain) (u1 u2 u : list (grade D)),
  length u1 = length u2 ->
  BranchVec u1 u2 u ->
  length u = length u1.
Proof.
  intros D u1 u2 u Hlen Hbr. unfold BranchVec in Hbr.
  destruct (grade_join D) as [j |].
  - subst u. apply vec_join_length; exact Hlen.
  - destruct Hbr as [_ ->]. reflexivity.
Qed.

Lemma cidx_demand_length : forall (D : JoinDomain) (env : cenv D) i d,
  CIdxDemand env i d -> length d = length env.
Proof.
  intros D env i d H. induction H; cbn;
    try apply vec_single_length;
    try apply vec_zero_length;
    try (rewrite vec_add_length; congruence);
    try (rewrite vec_scale_length; congruence).
  rewrite vec_add_length; [apply vec_single_length |].
  rewrite vec_single_length.
  erewrite BranchVec_length; [| | eassumption];
    cbn in IHCIdxDemand1, IHCIdxDemand2;
    destruct dl, dr; cbn in *; lia.
Qed.

Lemma cidx_list_demand_length : forall (D : JoinDomain) (env : cenv D) l d,
  CIdxListDemand env l d -> length d = length env.
Proof.
  intros D env l d H. induction H; cbn.
  - apply vec_zero_length.
  - rewrite vec_add_length; [eapply cidx_demand_length; eassumption |].
    erewrite cidx_demand_length; [| eassumption]. symmetry; exact IHCIdxListDemand.
Qed.

Lemma ctype_demand_length : forall (D : JoinDomain) (env : cenv D) T d,
  CTypeDemand env T d -> length d = length env.
Proof.
  intros D env T d H.
  induction H using CTypeDemand_ind_mut with
    (P := fun env T d _ => length d = length env)
    (P0 := fun env fs df _ => length df = length env)
    (P1 := fun env ls dl _ => length dl = length env); cbn;
    try apply vec_zero_length;
    try apply vec_single_length;
    try (rewrite vec_scale_length; assumption);
    try assumption.
  - rewrite vec_add_length; [exact IHCTypeDemand |].
    eapply eq_trans; [exact IHCTypeDemand | symmetry; eapply cidx_demand_length; eassumption].
  - rewrite vec_add_length; [exact IHCTypeDemand1 |].
    cbn in IHCTypeDemand2. destruct b; cbn in *; lia.
  - rewrite vec_add_length; [exact IHCTypeDemand1 |].
    cbn in IHCTypeDemand2. destruct b; cbn in *; lia.
  - rewrite vec_add_length; congruence.
  - rewrite vec_add_length; congruence.
  - rewrite vec_add_length; [eapply cidx_demand_length; eassumption |].
    eapply eq_trans; [eapply cidx_demand_length; eassumption | symmetry; exact IHCTypeDemand].
Qed.

Lemma record_extend_length : forall (D : JoinDomain) (env : cenv D) bs fields ext,
  CRecordExtendEnv env bs fields ext ->
  length ext = length fields + length env.
Proof.
  intros D env bs fields ext H. induction H; cbn; [reflexivity |].
  rewrite IHCRecordExtendEnv, length_map. cbn. lia.
Qed.

Lemma core_derives_lengths : forall (D : JoinDomain) (env : cenv D) t j,
  CoreDerives env t j ->
  length (ccomp_demand j) = length env /\ length (ctype_demand_row j) = length env.
Proof.
  intros D env t j H.
  induction H using CoreDerives_ind_mut with
    (P := fun env t j _ => length (ccomp_demand j) = length env /\ length (ctype_demand_row j) = length env)
    (P0 := fun env fs u v _ => length u = length env /\ length v = length env); cbn;
    repeat match goal with
    | [ IH : _ /\ _ |- _ ] => destruct IH
    | [ Hd : CTypeDemand _ _ _ |- _ ] => apply ctype_demand_length in Hd
    | [ Hd : CIdxDemand _ _ _ |- _ ] => apply cidx_demand_length in Hd
    | [ Hd : CRecordExtendEnv _ _ _ _ |- _ ] => apply record_extend_length in Hd
    | [ Ha : vec_allows _ _ |- _ ] => apply vec_allows_length in Ha
    end;
    try (split; apply vec_zero_length).
  - (* CoreVar *)
    split; [apply vec_single_length |].
    rewrite length_app, repeat_length.
    rewrite ?length_skipn in *.
    destruct (nth_error_Some env x) as [Hs _].
    assert (Hx : x < length env) by (apply Hs; unfold clookup in *; congruence).
    lia.
  - (* CoreNatVal *)
    split; [assumption | apply vec_zero_length].
  - (* CoreTypeVal *)
    split; [apply vec_zero_length | assumption].
  - (* CoreLam *)
    cbn in *.
    split; [destruct u; cbn in *; lia |].
    rewrite vec_add_length; [assumption | destruct v; cbn in *; lia].
  - (* CoreApp *)
    cbn in *.
    split.
    + rewrite vec_add_length; [assumption | rewrite vec_scale_length; congruence].
    + rewrite vec_add_length; [destruct b; cbn in *; lia |].
      rewrite vec_scale_length. destruct b; cbn in *; try lia.
      subst z_type. destruct dom; cbn; try congruence. destruct arg; cbn; congruence.
  - (* CoreLet *)
    cbn in *.
    split.
    + rewrite vec_add_length; [destruct u_bod; cbn in *; lia | rewrite vec_scale_length; destruct u_bod; cbn in *; lia].
    + rewrite vec_add_length; [destruct v_bod; cbn in *; lia |].
      rewrite vec_scale_length. destruct v_bod; cbn in *; try lia.
      destruct ann; cbn; try lia. destruct rhs; cbn; lia.
  - (* CorePair *)
    cbn in *.
    split; [rewrite vec_add_length; congruence | rewrite vec_add_length; [assumption | destruct b; cbn in *; lia]].
  - (* CoreLetPair *)
    cbn in *.
    split.
    + rewrite vec_add_length; [destruct u_b as [| ? [| ? ?]]; cbn in *; lia | rewrite vec_scale_length; destruct u_b as [| ? [| ? ?]]; cbn in *; lia].
    + rewrite vec_add_length; [destruct v_mot; cbn in *; lia | rewrite vec_scale_length; destruct v_mot; cbn in *; lia].
  - (* CorePromote *)
    split; [rewrite vec_scale_length; assumption | assumption].
  - (* CoreLetBox *)
    cbn in *.
    split.
    + rewrite vec_add_length; [destruct w; cbn in *; lia | destruct w; cbn in *; lia].
    + rewrite vec_add_length; [destruct v_mot; cbn in *; lia |].
      rewrite vec_scale_length. subst z_ty. destruct v_mot; cbn in *; try lia.
      destruct box_term as [| | | | | | | | | q' iv | | | | | | | | |]; try lia.
      destruct iv; try lia. rewrite vec_scale_length; lia.
  - (* CoreInl *)
    cbn in *. split; [assumption | rewrite vec_add_length; congruence].
  - (* CoreInr *)
    cbn in *. split; [assumption | rewrite vec_add_length; congruence].
  - (* CoreMatchSum *)
    cbn in *.
    match goal with
    | [ Hbr : BranchVec (tl u1) (tl u2) u_br |- _ ] =>
        pose proof (BranchVec_length D (tl u1) (tl u2) u_br ltac:(destruct u1, u2; cbn in *; lia) Hbr)
    end.
    split.
    + rewrite vec_add_length; rewrite vec_scale_length; [assumption | destruct u1; cbn in *; lia].
    + rewrite vec_add_length; [destruct v_mot; cbn in *; lia | rewrite vec_scale_length; destruct v_mot; cbn in *; lia].
  - (* CoreIf *)
    cbn in *.
    match goal with
    | [ Hbr1 : BranchVec u1 u2 u_br, Hbr2 : BranchVec v1 v2 v_br |- _ ] =>
        pose proof (BranchVec_length D u1 u2 u_br ltac:(congruence) Hbr1);
        pose proof (BranchVec_length D v1 v2 v_br ltac:(congruence) Hbr2)
    end.
    split; [rewrite vec_add_length; congruence | congruence].
  - (* CoreRecordMk *)
    cbn in *. split; assumption.
  - (* CoreMatchRecord *)
    cbn in *.
    split; [| assumption].
    rewrite vec_add_length; rewrite vec_scale_length; [assumption | rewrite length_skipn; lia].
  - (* CoreSubgrade *)
    cbn in *. split; assumption.
  - (* CoreFix *)
    cbn in *.
    split.
    + rewrite vec_add_length; [assumption |].
      rewrite vec_add_length; [congruence |].
      rewrite vec_scale_length. destruct u_st as [| ? [| ? ?]]; cbn in *; lia.
    + rewrite vec_add_length; [destruct v_mot; cbn in *; lia | rewrite vec_scale_length; destruct v_mot; cbn in *; lia].
  - (* CRecordElemCons *)
    cbn in *. split; rewrite vec_add_length; rewrite ?vec_scale_length; congruence.
Qed.

Lemma record_elem_derives_lengths : forall (D : JoinDomain) (env : cenv D) fs u v,
  CRecordElemDerives env fs u v ->
  length u = length env /\ length v = length env.
Proof.
  intros D env fs u v H.
  exact (core_derives_lengths D env (CRecordMk 0 fs) _ (CoreRecordMk env 0 fs u v H)).
Qed.

(* ================================================================= *)
(* Part 2: Parallel Renaming, Weakening, and Exchange                *)
(* ================================================================= *)

Lemma ren_cidx_ext : forall (D : JoinDomain) (rho1 rho2 : nat -> nat) (i : cidx D),
  (forall x, rho1 x = rho2 x) ->
  ren_cidx rho1 i = ren_cidx rho2 i.
Proof.
  intros D rho1 rho2 i. revert rho1 rho2.
  induction i; intros rho1 rho2 H; cbn; try reflexivity;
    try (rewrite H; reflexivity);
    try (rewrite (IHi1 _ _ H), (IHi2 _ _ H); reflexivity).
  - rewrite (IHi _ _ H). reflexivity.
  - rewrite H. f_equal; [apply IHi1 | apply IHi2]; intros [| y]; cbn; auto.
Qed.

Lemma ren_cty_ext : forall (D : JoinDomain) (rho1 rho2 : nat -> nat) (T : cty D),
  (forall x, rho1 x = rho2 x) ->
  ren_cty rho1 T = ren_cty rho2 T.
Proof.
  intros D rho1 rho2 T. revert rho1 rho2.
  induction T using cty_ind_nested; intros rho1 rho2 Hext; cbn; try reflexivity.
  - rewrite (IHT _ _ Hext), (ren_cidx_ext D _ _ len Hext). reflexivity.
  - rewrite Hext; reflexivity.
  - rewrite (IHT _ _ Hext); reflexivity.
  - rewrite Hext; reflexivity.
  - f_equal; [apply IHT1; exact Hext | apply IHT2; intros [| y]; cbn; auto].
  - f_equal; [apply IHT1; exact Hext | apply IHT2; intros [| y]; cbn; auto].
  - f_equal; apply IHT; exact Hext.
  - f_equal; [apply IHT1 | apply IHT2]; exact Hext.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
    inversion H; subst; cbn in H2.
    rewrite (H2 _ _ Hext), (IHf H3). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn; [reflexivity |].
    rewrite (ren_cidx_ext D _ _ idx Hext), IH. reflexivity.
Qed.

Lemma ren_cidx_comp : forall (D : JoinDomain) (rho1 rho2 : nat -> nat) (i : cidx D),
  ren_cidx rho2 (ren_cidx rho1 i) = ren_cidx (fun x => rho2 (rho1 x)) i.
Proof.
  intros D rho1 rho2 i. revert rho1 rho2.
  induction i; intros rho1 rho2; cbn; try reflexivity;
    try (rewrite IHi1, IHi2; reflexivity).
  - rewrite IHi. reflexivity.
  - f_equal; [rewrite IHi1; apply ren_cidx_ext | rewrite IHi2; apply ren_cidx_ext];
      intros [| y]; cbn; reflexivity.
Qed.

Lemma ren_cty_comp : forall (D : JoinDomain) (rho1 rho2 : nat -> nat) (T : cty D),
  ren_cty rho2 (ren_cty rho1 T) = ren_cty (fun x => rho2 (rho1 x)) T.
Proof.
  intros D rho1 rho2 T. revert rho1 rho2.
  induction T using cty_ind_nested; intros rho1 rho2; cbn; try reflexivity.
  - rewrite IHT, ren_cidx_comp. reflexivity.
  - rewrite IHT; reflexivity.
  - f_equal; [apply IHT1 | rewrite IHT2; apply ren_cty_ext; intros [| y]; cbn; reflexivity].
  - f_equal; [apply IHT1 | rewrite IHT2; apply ren_cty_ext; intros [| y]; cbn; reflexivity].
  - f_equal; apply IHT.
  - f_equal; [apply IHT1 | apply IHT2].
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
    inversion H; subst; cbn in H2. rewrite H2, (IHf H3). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn; [reflexivity |].
    rewrite ren_cidx_comp, IH. reflexivity.
Qed.

Lemma ren_cidx_id : forall (D : JoinDomain) (i : cidx D),
  ren_cidx (fun x => x) i = i.
Proof.
  intros D i. induction i; cbn; try congruence.
  f_equal; [rewrite (ren_cidx_ext D _ (fun x => x)); [exact IHi1 | intros [| y]; reflexivity]
           |rewrite (ren_cidx_ext D _ (fun x => x)); [exact IHi2 | intros [| y]; reflexivity]].
Qed.

Lemma ren_cty_id : forall (D : JoinDomain) (T : cty D),
  ren_cty (fun x => x) T = T.
Proof.
  intros D T. induction T using cty_ind_nested; cbn; try reflexivity.
  - rewrite IHT. f_equal. apply ren_cidx_id.
  - rewrite IHT; reflexivity.
  - rewrite IHT1. f_equal.
    rewrite (ren_cty_ext D _ (fun x => x)); [exact IHT2 | intros [| y]; reflexivity].
  - rewrite IHT1. f_equal.
    rewrite (ren_cty_ext D _ (fun x => x)); [exact IHT2 | intros [| y]; reflexivity].
  - rewrite IHT; reflexivity.
  - rewrite IHT1, IHT2; reflexivity.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
    inversion H; subst; cbn in H2. rewrite H2, (IHf H3). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn; [reflexivity |].
    f_equal; [apply ren_cidx_id | exact IH].
Qed.

Lemma erase_hints_ren : forall (D : JoinDomain) rho (T : cty D),
  erase_hints (ren_cty rho T) = ren_cty rho (erase_hints T).
Proof.
  intros D rho T. revert rho.
  induction T using cty_ind_nested; intro rho; cbn; try reflexivity; try (f_equal; auto; fail).
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
    inversion H; subst; cbn in H2. rewrite H2, (IHf H3). reflexivity.
Qed.

Lemma ren_cty_alpha_eq : forall (D : JoinDomain) rho (T1 T2 : cty D),
  cty_alpha_eq T1 T2 ->
  cty_alpha_eq (ren_cty rho T1) (ren_cty rho T2).
Proof.
  intros D rho T1 T2 H. unfold cty_alpha_eq in *. rewrite !erase_hints_ren, H. reflexivity.
Qed.

Lemma ren_cidx_uses_var_gen : forall (D : JoinDomain) (i : cidx D) k (r : nat -> nat),
  (forall x, (x <= k -> r x = x) /\ (x > k -> r x > k)) ->
  cidx_uses_var k (ren_cidx r i) = cidx_uses_var k i.
Proof.
  intros D i. induction i; intros k r Hk; cbn; try reflexivity;
    try (rewrite IHi1, IHi2; auto; reflexivity).
  - destruct (Nat.eq_dec x k) as [-> | Hne]; [rewrite (proj1 (Hk k) (le_n k)), Nat.eqb_refl; reflexivity |].
    assert (H1 : Nat.eqb x k = false) by (apply Nat.eqb_neq; exact Hne).
    assert (H2 : Nat.eqb (r x) k = false).
    { apply Nat.eqb_neq. destruct (le_lt_dec x k); [rewrite (proj1 (Hk x) l); exact Hne | pose proof (proj2 (Hk x) l); lia]. }
    rewrite H1, H2; reflexivity.
  - apply IHi; exact Hk.
  - destruct (Nat.eq_dec b k) as [-> | Hne]; [rewrite (proj1 (Hk k) (le_n k)), Nat.eqb_refl; reflexivity |].
    assert (H1 : Nat.eqb b k = false) by (apply Nat.eqb_neq; exact Hne).
    assert (H2 : Nat.eqb (r b) k = false).
    { apply Nat.eqb_neq. destruct (le_lt_dec b k); [rewrite (proj1 (Hk b) l); exact Hne | pose proof (proj2 (Hk b) l); lia]. }
    rewrite H1, H2; reflexivity.
  - destruct (Nat.eq_dec p k) as [-> | Hne]; [rewrite (proj1 (Hk k) (le_n k)), Nat.eqb_refl; reflexivity |].
    assert (H1 : Nat.eqb p k = false) by (apply Nat.eqb_neq; exact Hne).
    assert (H2 : Nat.eqb (r p) k = false).
    { apply Nat.eqb_neq. destruct (le_lt_dec p k); [rewrite (proj1 (Hk p) l); exact Hne | pose proof (proj2 (Hk p) l); lia]. }
    rewrite H1, H2; reflexivity.
  - destruct (Nat.eq_dec p k) as [-> | Hne]; [rewrite (proj1 (Hk k) (le_n k)), Nat.eqb_refl; reflexivity |].
    assert (H1 : Nat.eqb p k = false) by (apply Nat.eqb_neq; exact Hne).
    assert (H2 : Nat.eqb (r p) k = false).
    { apply Nat.eqb_neq. destruct (le_lt_dec p k); [rewrite (proj1 (Hk p) l); exact Hne | pose proof (proj2 (Hk p) l); lia]. }
    rewrite H1, H2; reflexivity.
  - assert (Hs0 : Nat.eqb (r s) k = Nat.eqb s k).
    { destruct (Nat.eq_dec s k) as [-> | Hne]; [rewrite (proj1 (Hk k) (le_n k)), Nat.eqb_refl; reflexivity |].
      assert (H1 : Nat.eqb s k = false) by (apply Nat.eqb_neq; exact Hne).
      assert (H2 : Nat.eqb (r s) k = false).
      { apply Nat.eqb_neq. destruct (le_lt_dec s k); [rewrite (proj1 (Hk s) l); exact Hne | pose proof (proj2 (Hk s) l); lia]. }
      rewrite H1, H2; reflexivity. }
    assert (Hs2 : forall x, (x <= S k -> ren_shift r x = x) /\ (x > S k -> ren_shift r x > S k)).
    { intros [| x']; cbn; split; intro Hlt; try lia;
        [rewrite (proj1 (Hk x') ltac:(lia)); reflexivity | pose proof (proj2 (Hk x') ltac:(lia)); lia]. }
    rewrite Hs0, (IHi1 (S k) (ren_shift r) Hs2), (IHi2 (S k) (ren_shift r) Hs2). reflexivity.
Qed.

Lemma ren_cty_uses_var_gen : forall (D : JoinDomain) (T : cty D) k (rn : nat -> nat),
  (forall x, (x <= k -> rn x = x) /\ (x > k -> rn x > k)) ->
  cty_uses_var k (ren_cty rn T) = cty_uses_var k T.
Proof.
  intros D T. induction T using cty_ind_nested; intros k rn Hk; cbn; try reflexivity.
  - rewrite (IHT k rn Hk), (ren_cidx_uses_var_gen D len k rn Hk). reflexivity.
  - destruct (Nat.eq_dec x k) as [-> | Hne]; [rewrite (proj1 (Hk k) (le_n k)), Nat.eqb_refl; reflexivity |].
    assert (H1 : Nat.eqb x k = false) by (apply Nat.eqb_neq; exact Hne).
    assert (H2 : Nat.eqb (rn x) k = false).
    { apply Nat.eqb_neq. destruct (le_lt_dec x k); [rewrite (proj1 (Hk x) l); exact Hne | pose proof (proj2 (Hk x) l); lia]. }
    rewrite H1, H2; reflexivity.
  - apply IHT; exact Hk.
  - destruct (Nat.eq_dec b k) as [-> | Hne]; [rewrite (proj1 (Hk k) (le_n k)), Nat.eqb_refl; reflexivity |].
    assert (H1 : Nat.eqb b k = false) by (apply Nat.eqb_neq; exact Hne).
    assert (H2 : Nat.eqb (rn b) k = false).
    { apply Nat.eqb_neq. destruct (le_lt_dec b k); [rewrite (proj1 (Hk b) l); exact Hne | pose proof (proj2 (Hk b) l); lia]. }
    rewrite H1, H2; reflexivity.
  - assert (Hs2 : forall x, (x <= S k -> ren_shift rn x = x) /\ (x > S k -> ren_shift rn x > S k)).
    { intros [| x']; cbn; split; intro Hlt; try lia;
        [rewrite (proj1 (Hk x') ltac:(lia)); reflexivity | pose proof (proj2 (Hk x') ltac:(lia)); lia]. }
    rewrite (IHT1 k rn Hk), (IHT2 (S k) (ren_shift rn) Hs2). reflexivity.
  - assert (Hs2 : forall x, (x <= S k -> ren_shift rn x = x) /\ (x > S k -> ren_shift rn x > S k)).
    { intros [| x']; cbn; split; intro Hlt; try lia;
        [rewrite (proj1 (Hk x') ltac:(lia)); reflexivity | pose proof (proj2 (Hk x') ltac:(lia)); lia]. }
    rewrite (IHT1 k rn Hk), (IHT2 (S k) (ren_shift rn) Hs2). reflexivity.
  - apply IHT; exact Hk.
  - rewrite (IHT1 k rn Hk), (IHT2 k rn Hk). reflexivity.
  - induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
    inversion H; subst; cbn in H2. rewrite (H2 k rn Hk), (IHf H3). reflexivity.
  - induction indices as [| idx rest IH]; cbn; [reflexivity |].
    rewrite (ren_cidx_uses_var_gen D idx k rn Hk), IH. reflexivity.
Qed.

Lemma ren_cty_uses_var_shift : forall (D : JoinDomain) rho (T : cty D),
  cty_uses_var 0 (ren_cty (ren_shift rho) T) = cty_uses_var 0 T.
Proof.
  intros D rho T. apply ren_cty_uses_var_gen.
  intros [| x']; cbn; split; intro Hlt; lia.
Qed.

(* Commutation of ren with unshift / subst / spec *)

Lemma unshift_var_S : forall k y,
  y <> k ->
  unshift_var (S k) (S y) = S (unshift_var k y).
Proof.
  intros k y Hne. unfold unshift_var.
  destruct (Nat.ltb_spec (S y) (S k)), (Nat.ltb_spec y k); lia.
Qed.

Lemma ren_cidx_ext_except : forall (D : JoinDomain) (i : cidx D) k (f g : nat -> nat),
  cidx_uses_var k i = false ->
  (forall x, x <> k -> f x = g x) ->
  ren_cidx f i = ren_cidx g i.
Proof.
  intros D i. induction i; intros k f g Huse Hext; cbn in *; try reflexivity;
    try (apply orb_false_iff in Huse as [H1 H2];
         rewrite (IHi1 k f g H1 Hext), (IHi2 k f g H2 Hext); reflexivity).
  - f_equal; apply Hext; apply Nat.eqb_neq; exact Huse.
  - f_equal; apply IHi with (k := k); assumption.
  - f_equal; apply Hext; apply Nat.eqb_neq; exact Huse.
  - f_equal; apply Hext; apply Nat.eqb_neq; exact Huse.
  - f_equal; apply Hext; apply Nat.eqb_neq; exact Huse.
  - apply orb_false_iff in Huse as [H12 H3]. apply orb_false_iff in H12 as [H1 H2].
    f_equal; [apply Hext; apply Nat.eqb_neq; exact H1 | |].
    + apply IHi1 with (k := S k); [exact H2 | intros [| x'] Hne; cbn; [reflexivity | f_equal; apply Hext; lia]].
    + apply IHi2 with (k := S k); [exact H3 | intros [| x'] Hne; cbn; [reflexivity | f_equal; apply Hext; lia]].
Qed.

Lemma ren_cty_ext_except : forall (D : JoinDomain) (T : cty D) k (f g : nat -> nat),
  cty_uses_var k T = false ->
  (forall x, x <> k -> f x = g x) ->
  ren_cty f T = ren_cty g T.
Proof.
  intros D T. induction T using cty_ind_nested; intros k f g Huse Hext; cbn in *; try reflexivity.
  - apply orb_false_iff in Huse as [HT Hl].
    f_equal; [apply IHT with (k := k); assumption | apply ren_cidx_ext_except with (k := k); assumption].
  - f_equal; apply Hext; apply Nat.eqb_neq; exact Huse.
  - f_equal; apply IHT with (k := k); assumption.
  - f_equal; apply Hext; apply Nat.eqb_neq; exact Huse.
  - apply orb_false_iff in Huse as [H1 H2].
    f_equal; [apply IHT1 with (k := k); assumption |].
    apply IHT2 with (k := S k); [exact H2 | intros [| x'] Hne; cbn; [reflexivity | f_equal; apply Hext; lia]].
  - apply orb_false_iff in Huse as [H1 H2].
    f_equal; [apply IHT1 with (k := k); assumption |].
    apply IHT2 with (k := S k); [exact H2 | intros [| x'] Hne; cbn; [reflexivity | f_equal; apply Hext; lia]].
  - f_equal; apply IHT with (k := k); assumption.
  - apply orb_false_iff in Huse as [H1 H2].
    f_equal; [apply IHT1 with (k := k) | apply IHT2 with (k := k)]; assumption.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Huse as [Hft Hrest].
    rewrite (H2 k f g Hft Hext), (IHf H3 Hrest). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huse as [Hi Hrest].
    rewrite (ren_cidx_ext_except D idx k f g Hi Hext), (IH Hrest). reflexivity.
Qed.

Lemma cidx_uses_var_ren_ne : forall (D : JoinDomain) (i : cidx D) k (r : nat -> nat),
  cidx_uses_var k i = false ->
  (forall x, x <> k -> r x <> k) ->
  cidx_uses_var k (ren_cidx r i) = false.
Proof.
  intros D i. induction i; intros k rn Huse Hne; cbn in *; try reflexivity;
    try (apply orb_false_iff in Huse as [H1 H2]; rewrite (IHi1 k rn H1 Hne), (IHi2 k rn H2 Hne); reflexivity).
  - apply Nat.eqb_neq. apply Hne. apply Nat.eqb_neq; exact Huse.
  - apply IHi; assumption.
  - apply Nat.eqb_neq. apply Hne. apply Nat.eqb_neq; exact Huse.
  - apply Nat.eqb_neq. apply Hne. apply Nat.eqb_neq; exact Huse.
  - apply Nat.eqb_neq. apply Hne. apply Nat.eqb_neq; exact Huse.
  - apply orb_false_iff in Huse as [H12 H3]. apply orb_false_iff in H12 as [H1 H2].
    assert (Hs : forall x, x <> S k -> ren_shift rn x <> S k)
      by (intros [| x'] Hx; cbn; [lia | pose proof (Hne x' ltac:(lia)); lia]).
    rewrite (proj2 (Nat.eqb_neq _ _) (Hne s (proj1 (Nat.eqb_neq _ _) H1))).
    rewrite (IHi1 (S k) (ren_shift rn) H2 Hs), (IHi2 (S k) (ren_shift rn) H3 Hs). reflexivity.
Qed.

Lemma cty_uses_var_ren_ne : forall (D : JoinDomain) (T : cty D) k (r : nat -> nat),
  cty_uses_var k T = false ->
  (forall x, x <> k -> r x <> k) ->
  cty_uses_var k (ren_cty r T) = false.
Proof.
  intros D T. induction T using cty_ind_nested; intros k rn Huse Hne; cbn in *; try reflexivity.
  - apply orb_false_iff in Huse as [HT Hl].
    rewrite (IHT k rn HT Hne), (cidx_uses_var_ren_ne D len k rn Hl Hne). reflexivity.
  - apply Nat.eqb_neq. apply Hne. apply Nat.eqb_neq; exact Huse.
  - apply IHT; assumption.
  - apply Nat.eqb_neq. apply Hne. apply Nat.eqb_neq; exact Huse.
  - apply orb_false_iff in Huse as [H1 H2].
    assert (Hs : forall x, x <> S k -> ren_shift rn x <> S k)
      by (intros [| x'] Hx; cbn; [lia | pose proof (Hne x' ltac:(lia)); lia]).
    rewrite (IHT1 k rn H1 Hne), (IHT2 (S k) (ren_shift rn) H2 Hs). reflexivity.
  - apply orb_false_iff in Huse as [H1 H2].
    assert (Hs : forall x, x <> S k -> ren_shift rn x <> S k)
      by (intros [| x'] Hx; cbn; [lia | pose proof (Hne x' ltac:(lia)); lia]).
    rewrite (IHT1 k rn H1 Hne), (IHT2 (S k) (ren_shift rn) H2 Hs). reflexivity.
  - apply IHT; assumption.
  - apply orb_false_iff in Huse as [H1 H2]. rewrite (IHT1 k rn H1 Hne), (IHT2 k rn H2 Hne). reflexivity.
  - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Huse as [Hft Hrest].
    rewrite (H2 k rn Hft Hne), (IHf H3 Hrest). reflexivity.
  - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huse as [Hi Hrest].
    rewrite (cidx_uses_var_ren_ne D idx k rn Hi Hne), (IH Hrest). reflexivity.
Qed.

Lemma ren_unshift_cidx_gen : forall (D : JoinDomain) (i : cidx D) k (r1 r2 : nat -> nat),
  (forall x, x <> k -> r2 x <> k /\ r1 (unshift_var k x) = unshift_var k (r2 x)) ->
  cidx_uses_var k i = false ->
  ren_cidx r1 (ren_cidx (unshift_var k) i) = ren_cidx (unshift_var k) (ren_cidx r2 i).
Proof.
  intros D i. induction i; intros k r1 r2 Hext Huse; cbn in *; try reflexivity;
    try (apply orb_false_iff in Huse as [H1 H2];
         rewrite (IHi1 k r1 r2 Hext H1), (IHi2 k r1 r2 Hext H2); reflexivity).
  - f_equal; apply (proj2 (Hext x (proj1 (Nat.eqb_neq _ _) Huse))).
  - f_equal; apply IHi; assumption.
  - f_equal; apply (proj2 (Hext b (proj1 (Nat.eqb_neq _ _) Huse))).
  - f_equal; apply (proj2 (Hext p (proj1 (Nat.eqb_neq _ _) Huse))).
  - f_equal; apply (proj2 (Hext p (proj1 (Nat.eqb_neq _ _) Huse))).
  - apply orb_false_iff in Huse as [H12 H3]. apply orb_false_iff in H12 as [H1 H2].
    assert (Hs : forall x, x <> S k ->
                   ren_shift r2 x <> S k /\ ren_shift r1 (unshift_var (S k) x) = unshift_var (S k) (ren_shift r2 x)).
    { intros [| x'] Hne; [unfold unshift_var; cbn; split; [lia | reflexivity] |].
      destruct (Hext x' ltac:(lia)) as [Hr2 Hrw].
      split; [cbn; lia | cbn; rewrite (unshift_var_S k x' ltac:(lia)), (unshift_var_S k (r2 x') Hr2); cbn; f_equal; exact Hrw]. }
    assert (Hsk : forall x, x <> S k -> ren_shift (unshift_var k) x = unshift_var (S k) x).
    { intros [| x'] Hne; [unfold unshift_var; reflexivity | cbn; symmetry; apply unshift_var_S; lia]. }
    f_equal; [apply (proj2 (Hext s (proj1 (Nat.eqb_neq _ _) H1))) | |].
    + rewrite (ren_cidx_ext_except D i1 (S k) _ _ H2 Hsk).
      rewrite (ren_cidx_ext_except D (ren_cidx (ren_shift r2) i1) (S k) _ _
                 (cidx_uses_var_ren_ne D i1 (S k) (ren_shift r2) H2 (fun x Hx => proj1 (Hs x Hx))) Hsk).
      apply IHi1; assumption.
    + rewrite (ren_cidx_ext_except D i2 (S k) _ _ H3 Hsk).
      rewrite (ren_cidx_ext_except D (ren_cidx (ren_shift r2) i2) (S k) _ _
                 (cidx_uses_var_ren_ne D i2 (S k) (ren_shift r2) H3 (fun x Hx => proj1 (Hs x Hx))) Hsk).
      apply IHi2; assumption.
Qed.

Lemma ren_unshift_cidx : forall (D : JoinDomain) rho (i : cidx D),
  cidx_uses_var 0 i = false ->
  ren_cidx rho (unshift_cidx 0 i) = unshift_cidx 0 (ren_cidx (ren_shift rho) i).
Proof.
  intros D rho i Huse. unfold unshift_cidx. cbn.
  assert (Huv : forall y, (match y with 0 => 0 | S i' => i' end) = unshift_var 0 y)
    by (intros [| y]; unfold unshift_var; cbn; [reflexivity | lia]).
  rewrite (ren_cidx_ext D _ (unshift_var 0) i Huv).
  rewrite (ren_cidx_ext D _ (unshift_var 0) (ren_cidx (ren_shift rho) i) Huv).
  apply (ren_unshift_cidx_gen D i 0 rho (ren_shift rho)); [| exact Huse].
  intros [| x'] Hne; [contradiction | unfold unshift_var; cbn; split; [lia | rewrite !Nat.sub_0_r; reflexivity]].
Qed.

Lemma ren_unshift_cty_gen : forall (D : JoinDomain) (T : cty D) k (r1 r2 : nat -> nat),
  (forall x, x <> k -> r2 x <> k /\ r1 (unshift_var k x) = unshift_var k (r2 x)) ->
  cty_uses_var k T = false ->
  ren_cty r1 (ren_cty (unshift_var k) T) = ren_cty (unshift_var k) (ren_cty r2 T).
Proof.
  intros D T. induction T using cty_ind_nested; intros k r1 r2 Hext Huse; cbn in *; try reflexivity.
  - apply orb_false_iff in Huse as [HT Hl].
    f_equal; [apply IHT; assumption | apply ren_unshift_cidx_gen; assumption].
  - f_equal; apply (proj2 (Hext x (proj1 (Nat.eqb_neq _ _) Huse))).
  - f_equal; apply IHT; assumption.
  - f_equal; apply (proj2 (Hext b (proj1 (Nat.eqb_neq _ _) Huse))).
  - apply orb_false_iff in Huse as [H1 H2].
    assert (Hs : forall x, x <> S k ->
                   ren_shift r2 x <> S k /\ ren_shift r1 (unshift_var (S k) x) = unshift_var (S k) (ren_shift r2 x)).
    { intros [| x'] Hne; [unfold unshift_var; cbn; split; [lia | reflexivity] |].
      destruct (Hext x' ltac:(lia)) as [Hr2 Hrw].
      split; [cbn; lia | cbn; rewrite (unshift_var_S k x' ltac:(lia)), (unshift_var_S k (r2 x') Hr2); cbn; f_equal; exact Hrw]. }
    assert (Hsk : forall x, x <> S k -> ren_shift (unshift_var k) x = unshift_var (S k) x).
    { intros [| x'] Hne; [unfold unshift_var; reflexivity | cbn; symmetry; apply unshift_var_S; lia]. }
    f_equal; [apply IHT1; assumption |].
    rewrite (ren_cty_ext_except D T2 (S k) _ _ H2 Hsk).
    rewrite (ren_cty_ext_except D (ren_cty (ren_shift r2) T2) (S k) _ _
               (cty_uses_var_ren_ne D T2 (S k) (ren_shift r2) H2 (fun x Hx => proj1 (Hs x Hx))) Hsk).
    apply IHT2; assumption.
  - apply orb_false_iff in Huse as [H1 H2].
    assert (Hs : forall x, x <> S k ->
                   ren_shift r2 x <> S k /\ ren_shift r1 (unshift_var (S k) x) = unshift_var (S k) (ren_shift r2 x)).
    { intros [| x'] Hne; [unfold unshift_var; cbn; split; [lia | reflexivity] |].
      destruct (Hext x' ltac:(lia)) as [Hr2 Hrw].
      split; [cbn; lia | cbn; rewrite (unshift_var_S k x' ltac:(lia)), (unshift_var_S k (r2 x') Hr2); cbn; f_equal; exact Hrw]. }
    assert (Hsk : forall x, x <> S k -> ren_shift (unshift_var k) x = unshift_var (S k) x).
    { intros [| x'] Hne; [unfold unshift_var; reflexivity | cbn; symmetry; apply unshift_var_S; lia]. }
    f_equal; [apply IHT1; assumption |].
    rewrite (ren_cty_ext_except D T2 (S k) _ _ H2 Hsk).
    rewrite (ren_cty_ext_except D (ren_cty (ren_shift r2) T2) (S k) _ _
               (cty_uses_var_ren_ne D T2 (S k) (ren_shift r2) H2 (fun x Hx => proj1 (Hs x Hx))) Hsk).
    apply IHT2; assumption.
  - f_equal; apply IHT; assumption.
  - apply orb_false_iff in Huse as [H1 H2]. f_equal; [apply IHT1 | apply IHT2]; assumption.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Huse as [Hft Hrest].
    rewrite (H2 k r1 r2 Hext Hft), (IHf H3 Hrest). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huse as [Hi Hrest].
    rewrite (ren_unshift_cidx_gen D idx k r1 r2 Hext Hi), (IH Hrest). reflexivity.
Qed.

Lemma ren_unshift_cty : forall (D : JoinDomain) rho (T : cty D),
  cty_uses_var 0 T = false ->
  ren_cty rho (unshift_cty 0 T) = unshift_cty 0 (ren_cty (ren_shift rho) T).
Proof.
  intros D rho T Huse. unfold unshift_cty. cbn.
  assert (Huv : forall y, (match y with 0 => 0 | S i' => i' end) = unshift_var 0 y)
    by (intros [| y]; unfold unshift_var; cbn; [reflexivity | lia]).
  rewrite (ren_cty_ext D _ (unshift_var 0) T Huv).
  rewrite (ren_cty_ext D _ (unshift_var 0) (ren_cty (ren_shift rho) T) Huv).
  apply (ren_unshift_cty_gen D T 0 rho (ren_shift rho)); [| exact Huse].
  intros [| x'] Hne; [contradiction | unfold unshift_var; cbn; split; [lia | rewrite !Nat.sub_0_r; reflexivity]].
Qed.

Lemma ren_lift0_cidx : forall (D : JoinDomain) rho (i : cidx D),
  ren_cidx (ren_shift rho) (lift_cidx 0 1 i) = lift_cidx 0 1 (ren_cidx rho i).
Proof.
  intros D rho i. unfold lift_cidx. rewrite !ren_cidx_comp.
  apply ren_cidx_ext. intro y; unfold ren_lift; rewrite !(proj2 (Nat.ltb_ge _ 0) ltac:(lia)).
  replace (y + 1) with (S y) by lia; cbn; lia.
Qed.

Lemma ren_lift0_cty : forall (D : JoinDomain) rho (T : cty D),
  ren_cty (ren_shift rho) (lift_cty 0 1 T) = lift_cty 0 1 (ren_cty rho T).
Proof.
  intros D rho T. unfold lift_cty. rewrite !ren_cty_comp.
  apply ren_cty_ext. intro y; unfold ren_lift; rewrite !(proj2 (Nat.ltb_ge _ 0) ltac:(lia)).
  replace (y + 1) with (S y) by lia; cbn; lia.
Qed.

Fixpoint cidx_uses_kinds {D : JoinDomain} (idx unbox fst snd scase : bool) (k : nat) (i : cidx D) : bool :=
  match i with
  | CIdxVar x => if idx then false else x =? k
  | CIdxLit _ => false
  | CIdxAdd l r => cidx_uses_kinds idx unbox fst snd scase k l || cidx_uses_kinds idx unbox fst snd scase k r
  | CIdxProm _ i' => cidx_uses_kinds idx unbox fst snd scase k i'
  | CIdxUnbox b => if unbox then false else b =? k
  | CIdxFst p => if fst then false else p =? k
  | CIdxSnd p => if snd then false else p =? k
  | CIdxCase s l r =>
      (if scase then false else s =? k)
      || cidx_uses_kinds idx unbox fst snd scase (S k) l
      || cidx_uses_kinds idx unbox fst snd scase (S k) r
  end.

Fixpoint cty_uses_kinds {D : JoinDomain} (idx tvar tunbox unbox fst snd scase : bool) (k : nat) (T : cty D) : bool :=
  match T with
  | CNat | CBool | CUniv _ => false
  | CVec elem len => cty_uses_kinds idx tvar tunbox unbox fst snd scase k elem || cidx_uses_kinds idx unbox fst snd scase k len
  | CTVar x => if tvar then false else x =? k
  | CTProm _ inner | CBox _ inner => cty_uses_kinds idx tvar tunbox unbox fst snd scase k inner
  | CTUnbox b => if tunbox then false else b =? k
  | CPi _ _ _ dom cod | CSigma _ _ dom cod =>
      cty_uses_kinds idx tvar tunbox unbox fst snd scase k dom
      || cty_uses_kinds idx tvar tunbox unbox fst snd scase (S k) cod
  | CSum l r => cty_uses_kinds idx tvar tunbox unbox fst snd scase k l || cty_uses_kinds idx tvar tunbox unbox fst snd scase k r
  | CRecord _ fields =>
      (fix go_fs (fs : list (nat * grade D * cty D)) : bool :=
         match fs with
         | [] => false
         | (_, _, ft) :: rest => cty_uses_kinds idx tvar tunbox unbox fst snd scase k ft || go_fs rest
         end) fields
  | CInd _ indices =>
      (fix go_is (ls : list (cidx D)) : bool :=
         match ls with
         | [] => false
         | hd :: rest => cidx_uses_kinds idx unbox fst snd scase k hd || go_is rest
         end) indices
  end.

Definition flags_allow {D : JoinDomain} (T : cty D) (idx tvar tunbox unbox fst snd scase : bool) : Prop :=
  match erase_hints T with
  | CNat => idx = true
  | CUniv _ => tvar = true
  | CBox _ CNat => unbox = true
  | CBox _ (CUniv _) => tunbox = true
  | CSigma _ _ CNat CNat => fst = true /\ snd = true
  | CSigma _ _ CNat _ => fst = true
  | CSigma _ _ _ CNat => snd = true
  | CSum _ _ => scase = true
  | _ => True
  end.

Lemma flags_allow_ren_plus : forall (D : JoinDomain) (T : cty D) m n idx tvar tunbox unbox fst snd scase,
  flags_allow (ren_cty (plus m) T) idx tvar tunbox unbox fst snd scase ->
  flags_allow (ren_cty (plus n) T) idx tvar tunbox unbox fst snd scase.
Proof.
  intros D T m n idx tvar tunbox unbox fst snd scase H.
  unfold flags_allow in *. rewrite erase_hints_ren in *.
  destruct (erase_hints T); cbn in *; try exact H;
    match goal with
    | x : cty D, y : cty D |- _ => destruct x, y; cbn in *; exact H
    | x : cty D |- _ => destruct x; cbn in *; exact H
    end.
Qed.

Lemma flags_allow_CNat : forall (D : JoinDomain) (T : cty D) idx tvar tunbox unbox fst snd scase,
  cty_alpha_eq T CNat -> idx = true -> flags_allow T idx tvar tunbox unbox fst snd scase.
Proof. intros D T idx tvar tunbox unbox fst snd scase Ha Hi. unfold flags_allow, cty_alpha_eq in *; rewrite Ha; exact Hi. Qed.

Lemma flags_allow_CUniv : forall (D : JoinDomain) (T : cty D) lvl idx tvar tunbox unbox fst snd scase,
  cty_alpha_eq T (CUniv lvl) -> tvar = true -> flags_allow T idx tvar tunbox unbox fst snd scase.
Proof. intros D T lvl idx tvar tunbox unbox fst snd scase Ha Ht. unfold flags_allow, cty_alpha_eq in *; rewrite Ha; exact Ht. Qed.

Lemma flags_allow_CBox_Nat : forall (D : JoinDomain) (T : cty D) q idx tvar tunbox unbox fst snd scase,
  cty_alpha_eq T (CBox q CNat) -> unbox = true -> flags_allow T idx tvar tunbox unbox fst snd scase.
Proof. intros D T q idx tvar tunbox unbox fst snd scase Ha Hu. unfold flags_allow, cty_alpha_eq in *; rewrite Ha; exact Hu. Qed.

Lemma flags_allow_CBox_Univ : forall (D : JoinDomain) (T : cty D) q lvl idx tvar tunbox unbox fst snd scase,
  cty_alpha_eq T (CBox q (CUniv lvl)) -> tunbox = true -> flags_allow T idx tvar tunbox unbox fst snd scase.
Proof. intros D T q lvl idx tvar tunbox unbox fst snd scase Ha Hu. unfold flags_allow, cty_alpha_eq in *; rewrite Ha; exact Hu. Qed.

Lemma flags_allow_CSigma : forall (D : JoinDomain) (T : cty D) z r A B idx tvar tunbox unbox fst snd scase,
  cty_alpha_eq T (CSigma z r A B) -> fst = true -> snd = true -> flags_allow T idx tvar tunbox unbox fst snd scase.
Proof.
  intros D T z r A B idx tvar tunbox unbox fst snd scase Ha Hf Hs.
  unfold flags_allow, cty_alpha_eq in *; rewrite Ha. cbn.
  destruct (erase_hints A), (erase_hints B); try exact Hf; try exact Hs; auto.
Qed.

Lemma flags_allow_CSum : forall (D : JoinDomain) (T : cty D) A B idx tvar tunbox unbox fst snd scase,
  cty_alpha_eq T (CSum A B) -> scase = true -> flags_allow T idx tvar tunbox unbox fst snd scase.
Proof. intros D T A B idx tvar tunbox unbox fst snd scase Ha Hs. unfold flags_allow, cty_alpha_eq in *; rewrite Ha; exact Hs. Qed.

Lemma cidx_demand_uses_kinds : forall (D : JoinDomain) (env : cenv D) i d,
  CIdxDemand env i d ->
  forall k e idx tvar tunbox unbox fst snd scase,
    clookup env k = Some e ->
    flags_allow (ren_cty (plus (S k)) (cannotation e)) idx tvar tunbox unbox fst snd scase ->
    cidx_uses_kinds idx unbox fst snd scase k i = false.
Proof.
  intros D env i d H. induction H; intros k e0 idx0 tvar0 tunbox0 unbox0 fst0 snd0 scase0 Hl Hf; cbn;
    try reflexivity;
    try (rewrite (IHCIdxDemand1 k e0 idx0 tvar0 tunbox0 unbox0 fst0 snd0 scase0 Hl Hf),
                 (IHCIdxDemand2 k e0 idx0 tvar0 tunbox0 unbox0 fst0 snd0 scase0 Hl Hf); reflexivity);
    try (apply IHCIdxDemand with (e := e0) (tvar := tvar0) (tunbox := tunbox0); assumption).
  - destruct (Nat.eq_dec x k) as [-> | Hne]; [| destruct idx0; [reflexivity | apply Nat.eqb_neq; exact Hne]].
    rewrite H in Hl; inversion Hl; subst.
    unfold flags_allow in Hf. rewrite erase_hints_ren in Hf.
    unfold cty_alpha_eq in H0; cbn in H0; rewrite H0 in Hf; cbn in Hf. rewrite Hf; reflexivity.
  - destruct (Nat.eq_dec b k) as [-> | Hne]; [| destruct unbox0; [reflexivity | apply Nat.eqb_neq; exact Hne]].
    rewrite H in Hl; inversion Hl; subst.
    unfold flags_allow in Hf. rewrite erase_hints_ren in Hf.
    unfold cty_alpha_eq in H0; cbn in H0; rewrite H0 in Hf; cbn in Hf. rewrite Hf; reflexivity.
  - destruct (Nat.eq_dec p k) as [-> | Hne]; [| destruct fst0; [reflexivity | apply Nat.eqb_neq; exact Hne]].
    rewrite H in Hl; inversion Hl; subst.
    unfold flags_allow in Hf. rewrite erase_hints_ren in Hf.
    unfold cty_alpha_eq in H0; cbn in H0; rewrite H0 in Hf; cbn in Hf.
    destruct (ren_cty _ (erase_hints snd_ty)); try (rewrite Hf; reflexivity); destruct Hf as [Hf1 _]; rewrite Hf1; reflexivity.
  - destruct (Nat.eq_dec p k) as [-> | Hne]; [| destruct snd0; [reflexivity | apply Nat.eqb_neq; exact Hne]].
    rewrite H in Hl; inversion Hl; subst.
    unfold flags_allow in Hf. rewrite erase_hints_ren in Hf.
    unfold cty_alpha_eq in H0; cbn in H0; rewrite H0 in Hf; cbn in Hf.
    destruct (ren_cty _ (erase_hints fst_ty)); try (rewrite Hf; reflexivity); destruct Hf as [_ Hf2]; rewrite Hf2; reflexivity.
  - assert (Hs_ok : (if scase0 then false else s =? k) = false).
    { destruct (Nat.eq_dec s k) as [-> | Hne]; [| destruct scase0; [reflexivity | apply Nat.eqb_neq; exact Hne]].
      rewrite H in Hl; inversion Hl; subst.
      unfold flags_allow in Hf. unfold cty_alpha_eq in H0; rewrite H0 in Hf; cbn in Hf. rewrite Hf; reflexivity. }
    rewrite Hs_ok. cbn.
    pose proof (flags_allow_ren_plus D (cannotation e0) (S k) (S (S k)) idx0 tvar0 tunbox0 unbox0 fst0 snd0 scase0 Hf) as Hf'.
    rewrite (IHCIdxDemand1 (S k) e0 idx0 tvar0 tunbox0 unbox0 fst0 snd0 scase0 Hl Hf').
    rewrite (IHCIdxDemand2 (S k) e0 idx0 tvar0 tunbox0 unbox0 fst0 snd0 scase0 Hl Hf').
    reflexivity.
Qed.

Lemma ctype_demand_uses_kinds : forall (D : JoinDomain) (env : cenv D) T d,
  CTypeDemand env T d ->
  forall k e idx tvar tunbox unbox fst snd scase,
    clookup env k = Some e ->
    flags_allow (ren_cty (plus (S k)) (cannotation e)) idx tvar tunbox unbox fst snd scase ->
    cty_uses_kinds idx tvar tunbox unbox fst snd scase k T = false.
Proof.
  intros D env T d H.
  induction H using CTypeDemand_ind_mut with
    (P := fun env T d _ => forall k e idx tvar tunbox unbox fst snd scase,
            clookup env k = Some e ->
            flags_allow (ren_cty (plus (S k)) (cannotation e)) idx tvar tunbox unbox fst snd scase ->
            cty_uses_kinds idx tvar tunbox unbox fst snd scase k T = false)
    (P0 := fun env fs df _ => forall k e idx tvar tunbox unbox fst snd scase,
            clookup env k = Some e ->
            flags_allow (ren_cty (plus (S k)) (cannotation e)) idx tvar tunbox unbox fst snd scase ->
            (fix go_fs (fs0 : list (nat * grade D * cty D)) : bool :=
               match fs0 with [] => false | (_, _, ft) :: rest => cty_uses_kinds idx tvar tunbox unbox fst snd scase k ft || go_fs rest end) fs = false)
    (P1 := fun env ls dl _ => forall k e idx tvar tunbox unbox fst snd scase,
            clookup env k = Some e ->
            flags_allow (ren_cty (plus (S k)) (cannotation e)) idx tvar tunbox unbox fst snd scase ->
            (fix go_is (ls0 : list (cidx D)) : bool :=
               match ls0 with [] => false | hd :: rest => cidx_uses_kinds idx unbox fst snd scase k hd || go_is rest end) ls = false);
    intros k env_e idx0 tvar0 tunbox0 unbox0 fst0 snd0 scase0 Hl Hf; cbn; try reflexivity.
  - rewrite (IHCTypeDemand _ _ _ _ _ _ _ _ _ Hl Hf).
    match goal with
    | Hc : CIdxDemand _ _ _ |- _ =>
        rewrite (cidx_demand_uses_kinds D _ _ _ Hc k env_e idx0 tvar0 tunbox0 unbox0 fst0 snd0 scase0 Hl Hf)
    end. reflexivity.
  - destruct (Nat.eq_dec x k) as [-> | Hne]; [| destruct tvar0; [reflexivity | apply Nat.eqb_neq; exact Hne]].
    match goal with
    | Hlk : clookup _ k = Some _, Ha : cty_alpha_eq (cannotation _) (CUniv _) |- _ =>
        rewrite Hlk in Hl; inversion Hl; subst;
        unfold flags_allow in Hf; rewrite erase_hints_ren in Hf;
        unfold cty_alpha_eq in Ha; cbn in Ha; rewrite Ha in Hf; cbn in Hf; rewrite Hf; reflexivity
    end.
  - apply (IHCTypeDemand _ _ _ _ _ _ _ _ _ Hl Hf).
  - destruct (Nat.eq_dec b k) as [-> | Hne]; [| destruct tunbox0; [reflexivity | apply Nat.eqb_neq; exact Hne]].
    match goal with
    | Hlk : clookup _ k = Some _, Ha : cty_alpha_eq (cannotation _) (CBox _ (CUniv _)) |- _ =>
        rewrite Hlk in Hl; inversion Hl; subst;
        unfold flags_allow in Hf; rewrite erase_hints_ren in Hf;
        unfold cty_alpha_eq in Ha; cbn in Ha; rewrite Ha in Hf; cbn in Hf; rewrite Hf; reflexivity
    end.
  - rewrite (IHCTypeDemand1 _ _ _ _ _ _ _ _ _ Hl Hf).
    pose proof (flags_allow_ren_plus D (cannotation env_e) (S k) (S (S k)) idx0 tvar0 tunbox0 unbox0 fst0 snd0 scase0 Hf) as Hf'.
    rewrite (IHCTypeDemand2 (S k) env_e _ _ _ _ _ _ _ Hl Hf'). reflexivity.
  - rewrite (IHCTypeDemand1 _ _ _ _ _ _ _ _ _ Hl Hf).
    pose proof (flags_allow_ren_plus D (cannotation env_e) (S k) (S (S k)) idx0 tvar0 tunbox0 unbox0 fst0 snd0 scase0 Hf) as Hf'.
    rewrite (IHCTypeDemand2 (S k) env_e _ _ _ _ _ _ _ Hl Hf'). reflexivity.
  - apply (IHCTypeDemand _ _ _ _ _ _ _ _ _ Hl Hf).
  - rewrite (IHCTypeDemand1 _ _ _ _ _ _ _ _ _ Hl Hf), (IHCTypeDemand2 _ _ _ _ _ _ _ _ _ Hl Hf). reflexivity.
  - apply (IHCTypeDemand _ _ _ _ _ _ _ _ _ Hl Hf).
  - apply (IHCTypeDemand _ _ _ _ _ _ _ _ _ Hl Hf).
  - rewrite (IHCTypeDemand _ _ _ _ _ _ _ _ _ Hl Hf), (IHCTypeDemand0 _ _ _ _ _ _ _ _ _ Hl Hf). reflexivity.
  - match goal with
    | Hc : CIdxDemand _ _ _ |- _ =>
        rewrite (cidx_demand_uses_kinds D _ _ _ Hc k env_e idx0 tvar0 tunbox0 unbox0 fst0 snd0 scase0 Hl Hf)
    end.
    rewrite (IHCTypeDemand _ _ _ _ _ _ _ _ _ Hl Hf). reflexivity.
Qed.

Ltac nat_bool_hyps :=
  repeat match goal with
  | H : (_ <? _) = true |- _ => apply Nat.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Nat.ltb_ge in H
  | H : (_ =? _) = true |- _ => apply Nat.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Nat.eqb_neq in H
  end.

Ltac rw_nat_bool :=
  repeat match goal with
  | |- context [?a <? ?b] =>
      first [ rewrite (proj2 (Nat.ltb_lt a b) ltac:(nat_bool_hyps; lia))
            | rewrite (proj2 (Nat.ltb_ge a b) ltac:(nat_bool_hyps; lia)) ]
  | |- context [?a =? ?b] =>
      first [ rewrite (proj2 (Nat.eqb_eq a b) ltac:(nat_bool_hyps; lia))
            | rewrite (proj2 (Nat.eqb_neq a b) ltac:(nat_bool_hyps; lia)) ]
  end.

Ltac solve_disallowed_idx b k r1 r2 Hlt Heqk Hgt Huse :=
  destruct (Nat.eq_dec b k) as [-> | Hne];
  [ exfalso; rewrite Nat.eqb_refl in Huse; discriminate
  | destruct (le_lt_dec k b);
    [ destruct (Hgt b ltac:(lia)) as [Hr2 Hr1]; rw_nat_bool; exact Hr1
    | destruct (Hlt b ltac:(lia)) as [Hr1 Hr2]; rw_nat_bool; exact Hr1 ]].

Lemma ren_subst_cidx_gen : forall (D : JoinDomain) (i val : cidx D) k r1 r2,
  cidx_uses_kinds true false false false false k i = false ->
  (forall x, x < k -> r1 x = r2 x /\ r2 x < k) ->
  r2 k = k ->
  (forall x, x > k -> r2 x > k /\ r1 (x - 1) = r2 x - 1) ->
  ren_cidx r1 (subst_cidx k val i) = subst_cidx k (ren_cidx r1 val) (ren_cidx r2 i).
Proof.
  intros D i. induction i; intros val k r1 r2 Huse Hlt Heqk Hgt; cbn in *; try reflexivity;
    try (apply orb_false_iff in Huse as [Hu1 Hu2];
         rewrite (IHi1 _ _ _ _ Hu1 Hlt Heqk Hgt), (IHi2 _ _ _ _ Hu2 Hlt Heqk Hgt); reflexivity).
  - destruct (Nat.eq_dec x k) as [-> | Hne].
    + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. reflexivity.
    + destruct (le_lt_dec k x).
      * destruct (Hgt x ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. cbn. f_equal. exact Hr1.
      * destruct (Hlt x ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. cbn. f_equal. exact Hr1.
  - rewrite (IHi _ _ _ _ Huse Hlt Heqk Hgt). reflexivity.
  - f_equal; solve_disallowed_idx b k r1 r2 Hlt Heqk Hgt Huse.
  - f_equal; solve_disallowed_idx p k r1 r2 Hlt Heqk Hgt Huse.
  - f_equal; solve_disallowed_idx p k r1 r2 Hlt Heqk Hgt Huse.
  - apply orb_false_iff in Huse as [H12 Hu3]. apply orb_false_iff in H12 as [Hu1 Hu2].
    f_equal.
    + solve_disallowed_idx s k r1 r2 Hlt Heqk Hgt Hu1.
    + rewrite (IHi1 (lift_cidx 0 1 val) (S k) (ren_shift r1) (ren_shift r2));
        [rewrite ren_lift0_cidx; reflexivity | exact Hu2 | | cbn; congruence |].
      * intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
      * intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
          replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1].
    + rewrite (IHi2 (lift_cidx 0 1 val) (S k) (ren_shift r1) (ren_shift r2));
        [rewrite ren_lift0_cidx; reflexivity | exact Hu3 | | cbn; congruence |].
      * intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
      * intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
          replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1].
Qed.

Lemma ren_subst_cidx_0 : forall (D : JoinDomain) (i val : cidx D) rho,
  cidx_uses_kinds true false false false false 0 i = false ->
  ren_cidx rho (subst_cidx 0 val i) = subst_cidx 0 (ren_cidx rho val) (ren_cidx (ren_shift rho) i).
Proof.
  intros D i val rho Hu. apply ren_subst_cidx_gen; [exact Hu | intros; lia | reflexivity |].
  intros [| x'] Hx'; [lia | cbn; split; [lia | rewrite !Nat.sub_0_r; reflexivity]].
Qed.

Lemma ren_subst_cidx_in_cty_gen : forall (D : JoinDomain) (T : cty D) val k r1 r2,
  cty_uses_kinds true false false false false false false k T = false ->
  (forall x, x < k -> r1 x = r2 x /\ r2 x < k) ->
  r2 k = k ->
  (forall x, x > k -> r2 x > k /\ r1 (x - 1) = r2 x - 1) ->
  ren_cty r1 (subst_cidx_in_cty k val T) = subst_cidx_in_cty k (ren_cidx r1 val) (ren_cty r2 T).
Proof.
  intros D T. induction T using cty_ind_nested; intros val k r1 r2 Huse Hlt Heqk Hgt; cbn in *; try reflexivity.
  - apply orb_false_iff in Huse as [Hu1 Hu2].
    rewrite (IHT _ _ _ _ Hu1 Hlt Heqk Hgt), (ren_subst_cidx_gen D len val k r1 r2 Hu2 Hlt Heqk Hgt). reflexivity.
  - f_equal; solve_disallowed_idx x k r1 r2 Hlt Heqk Hgt Huse.
  - f_equal; apply IHT; assumption.
  - f_equal; solve_disallowed_idx b k r1 r2 Hlt Heqk Hgt Huse.
  - apply orb_false_iff in Huse as [Hu1 Hu2].
    f_equal; [apply IHT1; assumption |].
    rewrite (IHT2 (lift_cidx 0 1 val) (S k) (ren_shift r1) (ren_shift r2));
      [rewrite ren_lift0_cidx; reflexivity | exact Hu2 | | cbn; congruence |].
    + intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
    + intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
        replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1].
  - apply orb_false_iff in Huse as [Hu1 Hu2].
    f_equal; [apply IHT1; assumption |].
    rewrite (IHT2 (lift_cidx 0 1 val) (S k) (ren_shift r1) (ren_shift r2));
      [rewrite ren_lift0_cidx; reflexivity | exact Hu2 | | cbn; congruence |].
    + intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
    + intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
        replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1].
  - f_equal; apply IHT; assumption.
  - apply orb_false_iff in Huse as [Hu1 Hu2]. f_equal; [apply IHT1 | apply IHT2]; assumption.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Huse as [Hu1 Hu2].
    rewrite (H2 _ _ _ _ Hu1 Hlt Heqk Hgt), (IHf H3 Hu2). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huse as [Hu1 Hu2].
    rewrite (ren_subst_cidx_gen D idx val k r1 r2 Hu1 Hlt Heqk Hgt), (IH Hu2). reflexivity.
Qed.

Lemma ren_subst_cidx_in_cty_0 : forall (D : JoinDomain) (T : cty D) val rho,
  cty_uses_kinds true false false false false false false 0 T = false ->
  ren_cty rho (subst_cidx_in_cty 0 val T) =
  subst_cidx_in_cty 0 (ren_cidx rho val) (ren_cty (ren_shift rho) T).
Proof.
  intros D T val rho Hu. apply ren_subst_cidx_in_cty_gen; [exact Hu | intros; lia | reflexivity |].
  intros [| x'] Hx'; [lia | cbn; split; [lia | rewrite !Nat.sub_0_r; reflexivity]].
Qed.

Lemma ren_subst_tvar_in_cidx_gen : forall (D : JoinDomain) (i : cidx D) k r1 r2,
  cidx_uses_kinds false false false false false k i = false ->
  (forall x, x < k -> r1 x = r2 x /\ r2 x < k) ->
  r2 k = k ->
  (forall x, x > k -> r2 x > k /\ r1 (x - 1) = r2 x - 1) ->
  ren_cidx r1 (subst_tvar_in_cidx k i) = subst_tvar_in_cidx k (ren_cidx r2 i).
Proof.
  intros D i. induction i; intros k r1 r2 Huse Hlt Heqk Hgt; cbn in *; try reflexivity;
    try (apply orb_false_iff in Huse as [Hu1 Hu2];
         rewrite (IHi1 _ _ _ Hu1 Hlt Heqk Hgt), (IHi2 _ _ _ Hu2 Hlt Heqk Hgt); reflexivity).
  - f_equal; solve_disallowed_idx x k r1 r2 Hlt Heqk Hgt Huse.
  - f_equal; apply IHi; assumption.
  - f_equal; solve_disallowed_idx b k r1 r2 Hlt Heqk Hgt Huse.
  - f_equal; solve_disallowed_idx p k r1 r2 Hlt Heqk Hgt Huse.
  - f_equal; solve_disallowed_idx p k r1 r2 Hlt Heqk Hgt Huse.
  - apply orb_false_iff in Huse as [H12 Hu3]. apply orb_false_iff in H12 as [Hu1 Hu2].
    f_equal.
    + solve_disallowed_idx s k r1 r2 Hlt Heqk Hgt Hu1.
    + apply IHi1; [exact Hu2 | | cbn; congruence |].
      * intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
      * intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
          replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1].
    + apply IHi2; [exact Hu3 | | cbn; congruence |].
      * intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
      * intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
          replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1].
Qed.

Lemma ren_subst_tvar_in_cty_gen : forall (D : JoinDomain) (T U : cty D) k r1 r2,
  cty_uses_kinds false true false false false false false k T = false ->
  (forall x, x < k -> r1 x = r2 x /\ r2 x < k) ->
  r2 k = k ->
  (forall x, x > k -> r2 x > k /\ r1 (x - 1) = r2 x - 1) ->
  ren_cty r1 (subst_tvar_in_cty k U T) = subst_tvar_in_cty k (ren_cty r1 U) (ren_cty r2 T).
Proof.
  intros D T. induction T using cty_ind_nested; intros U k r1 r2 Huse Hlt Heqk Hgt; cbn in *; try reflexivity.
  - apply orb_false_iff in Huse as [Hu1 Hu2].
    rewrite (IHT _ _ _ _ Hu1 Hlt Heqk Hgt), (ren_subst_tvar_in_cidx_gen D len k r1 r2 Hu2 Hlt Heqk Hgt). reflexivity.
  - destruct (Nat.eq_dec x k) as [-> | Hne].
    + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. reflexivity.
    + destruct (le_lt_dec k x).
      * destruct (Hgt x ltac:(lia)) as [Hr2 Hr1]. rw_nat_bool. cbn. f_equal. exact Hr1.
      * destruct (Hlt x ltac:(lia)) as [Hr1 Hr2]. rw_nat_bool. cbn. f_equal. exact Hr1.
  - f_equal; apply IHT; assumption.
  - f_equal; solve_disallowed_idx b k r1 r2 Hlt Heqk Hgt Huse.
  - apply orb_false_iff in Huse as [Hu1 Hu2].
    f_equal; [apply IHT1; assumption |].
    rewrite (IHT2 (lift_cty 0 1 U) (S k) (ren_shift r1) (ren_shift r2));
      [rewrite ren_lift0_cty; reflexivity | exact Hu2 | | cbn; congruence |].
    + intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
    + intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
        replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1].
  - apply orb_false_iff in Huse as [Hu1 Hu2].
    f_equal; [apply IHT1; assumption |].
    rewrite (IHT2 (lift_cty 0 1 U) (S k) (ren_shift r1) (ren_shift r2));
      [rewrite ren_lift0_cty; reflexivity | exact Hu2 | | cbn; congruence |].
    + intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
    + intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
        replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1].
  - f_equal; apply IHT; assumption.
  - apply orb_false_iff in Huse as [Hu1 Hu2]. f_equal; [apply IHT1 | apply IHT2]; assumption.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Huse as [Hu1 Hu2].
    rewrite (H2 _ _ _ _ Hu1 Hlt Heqk Hgt), (IHf H3 Hu2). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Huse as [Hu1 Hu2].
    rewrite (ren_subst_tvar_in_cidx_gen D idx k r1 r2 Hu1 Hlt Heqk Hgt), (IH Hu2). reflexivity.
Qed.

Lemma ren_subst_tvar_in_cty_0 : forall (D : JoinDomain) (T U : cty D) rho,
  cty_uses_kinds false true false false false false false 0 T = false ->
  ren_cty rho (subst_tvar_in_cty 0 U T) =
  subst_tvar_in_cty 0 (ren_cty rho U) (ren_cty (ren_shift rho) T).
Proof.
  intros D T U rho Hu. apply ren_subst_tvar_in_cty_gen; [exact Hu | intros; lia | reflexivity |].
  intros [| x'] Hx'; [lia | cbn; split; [lia | rewrite !Nat.sub_0_r; reflexivity]].
Qed.

Lemma ren_app_result_ty : forall (D : JoinDomain) rho (dom cod res : cty D) (arg : cterm D),
  (dom = CNat -> cty_uses_kinds true false false false false false false 0 cod = false) ->
  (forall lvl, dom = CUniv lvl -> cty_uses_kinds false true false false false false false 0 cod = false) ->
  app_result_ty dom cod arg = Some res ->
  app_result_ty (ren_cty rho dom) (ren_cty (ren_shift rho) cod) (ren_cterm rho arg) =
  Some (ren_cty rho res).
Proof.
  intros D rho dom cod res arg Hnat Huniv H.
  unfold app_result_ty in *.
  destruct dom; destruct arg; cbn in *;
    try (rewrite ren_cty_uses_var_shift;
         destruct (cty_uses_var 0 cod) eqn:Huse; inversion H; subst;
         f_equal; first [apply ren_unshift_cty; exact Huse | symmetry; apply ren_unshift_cty; exact Huse]).
  - (* CNat, CVar *)
    inversion H; subst; f_equal; symmetry; apply ren_subst_cidx_in_cty_0; apply Hnat; reflexivity.
  - (* CNat, CNatVal *)
    inversion H; subst; f_equal; symmetry; apply ren_subst_cidx_in_cty_0; apply Hnat; reflexivity.
  - (* CUniv, CVar *)
    inversion H; subst; f_equal; symmetry; apply ren_subst_tvar_in_cty_0; eapply Huniv; reflexivity.
  - (* CUniv, CTypeVal *)
    inversion H; subst; f_equal; symmetry; apply ren_subst_tvar_in_cty_0; eapply Huniv; reflexivity.
Qed.

(* Renaming spec specialization lemmas for Box/Pair/Sum/Fix *)

Lemma ren_spec_box_body : forall (D : JoinDomain) (q : grade D) (mot : cty D) rho,
  ren_cty (ren_shift rho) (spec_box_body_cty q 0 mot) =
  spec_box_body_cty q 0 (ren_cty (ren_shift rho) mot).
Proof.
  intros D q mot rho.
  assert (Hcidx : forall i k r,
    (forall x, x < k -> r x = x /\ r x < k) ->
    r k = k ->
    (forall x, x > k -> r x > k) ->
    ren_cidx r (spec_box_body_cidx q k i) = spec_box_body_cidx q k (ren_cidx r i)).
  { induction i; intros k r Hlt Heqk Hgt; cbn; try reflexivity;
      try (f_equal; [apply IHi1 | apply IHi2]; assumption).
    - f_equal; apply IHi; assumption.
    - destruct (Nat.eq_dec b k) as [-> | Hne].
      + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl; cbn; rewrite Heqk; reflexivity.
      + assert (H1 : (b =? k) = false) by (apply Nat.eqb_neq; exact Hne).
        assert (H2 : (r b =? k) = false).
        { apply Nat.eqb_neq. destruct (le_lt_dec k b); [pose proof (Hgt b ltac:(lia)); lia | destruct (Hlt b l); lia]. }
        rewrite H1, H2; reflexivity.
    - f_equal; [apply IHi1 | apply IHi2]; auto.
      + intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
      + cbn; congruence.
      + intros [| x'] Hx'; [lia | pose proof (Hgt x' ltac:(lia)); cbn; lia].
      + intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
      + cbn; congruence.
      + intros [| x'] Hx'; [lia | pose proof (Hgt x' ltac:(lia)); cbn; lia]. }
  assert (Hcty : forall T k rn,
    (forall x, x < k -> rn x = x /\ rn x < k) ->
    rn k = k ->
    (forall x, x > k -> rn x > k) ->
    ren_cty rn (spec_box_body_cty q k T) = spec_box_body_cty q k (ren_cty rn T)).
  { induction T using cty_ind_nested; intros k rn Hlt Heqk Hgt; cbn; try reflexivity.
    - rewrite (IHT _ _ Hlt Heqk Hgt), (Hcidx _ _ _ Hlt Heqk Hgt). reflexivity.
    - f_equal; apply IHT; assumption.
    - destruct (Nat.eq_dec b k) as [-> | Hne].
      + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl; cbn; rewrite Heqk; reflexivity.
      + assert (H1 : (b =? k) = false) by (apply Nat.eqb_neq; exact Hne).
        assert (H2 : (rn b =? k) = false).
        { apply Nat.eqb_neq. destruct (le_lt_dec k b); [pose proof (Hgt b ltac:(lia)); lia | destruct (Hlt b l); lia]. }
        rewrite H1, H2; reflexivity.
    - f_equal; [apply IHT1; assumption |].
      apply IHT2; [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia] | cbn; congruence |
                   intros [| x'] Hx'; [lia | pose proof (Hgt x' ltac:(lia)); cbn; lia]].
    - f_equal; [apply IHT1; assumption |].
      apply IHT2; [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia] | cbn; congruence |
                   intros [| x'] Hx'; [lia | pose proof (Hgt x' ltac:(lia)); cbn; lia]].
    - f_equal; apply IHT; assumption.
    - f_equal; [apply IHT1 | apply IHT2]; assumption.
    - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
      inversion H; subst; cbn in H2. rewrite (H2 _ _ Hlt Heqk Hgt), (IHf H3). reflexivity.
    - f_equal. induction indices as [| idx rest IH]; cbn; [reflexivity |].
      rewrite (Hcidx _ _ _ Hlt Heqk Hgt), IH. reflexivity. }
  apply Hcty; [intros; lia | reflexivity | intros [| x'] Hx'; [lia | cbn; lia]].
Qed.

Lemma ren_subst_var_in_cty : forall (D : JoinDomain) (mot : cty D) y rho,
  ren_cty rho (subst_var_in_cty 0 y mot) =
  subst_var_in_cty 0 (rho y) (ren_cty (ren_shift rho) mot).
Proof.
  intros D mot y rho. unfold subst_var_in_cty. rewrite !ren_cty_comp.
  apply ren_cty_ext. intros [| x']; reflexivity.
Qed.

Lemma ren_spec_box_subj : forall (D : JoinDomain) (box_term : cterm D) (mot : cty D) rho,
  (match box_term with
   | CPromote _ (CNatVal _) => cty_uses_kinds false false false true false false false 0 mot = false
   | CPromote _ (CTypeVal _) => cty_uses_kinds false false true false false false false 0 mot = false
   | CPromote _ (CVar _) | CVar _ => True
   | _ => cty_uses_var 0 mot = false
   end) ->
  ren_cty rho (spec_box_subj_cty box_term mot) =
  spec_box_subj_cty (ren_cterm rho box_term) (ren_cty (ren_shift rho) mot).
Proof.
  intros D box_term mot rho Huse.
  destruct box_term; cbn in *; try (apply ren_unshift_cty; exact Huse).
  - apply ren_subst_var_in_cty.
  - destruct box_term; cbn in *; try (apply ren_unshift_cty; exact Huse).
    + rewrite ren_subst_var_in_cty, ren_spec_box_body. reflexivity.
    + (* CPromote q (CNatVal i) *)
      assert (Hcidx : forall j k r1 r2 (qg : grade D) (i0 : cidx D),
        cidx_uses_kinds false true false false false k j = false ->
        (forall x, x < k -> r1 x = r2 x /\ r2 x < k) -> r2 k = k ->
        (forall x, x > k -> r2 x > k /\ r1 (x - 1) = r2 x - 1) ->
        ren_cidx r1 (subst_box_nat_cidx k qg i0 j) = subst_box_nat_cidx k qg (ren_cidx r1 i0) (ren_cidx r2 j)).
      { induction j; intros k r1 r2 qg i0 Hu Hlt Heqk Hgt; cbn in *; try reflexivity;
          try (apply orb_false_iff in Hu as [Hu1 Hu2]; rewrite (IHj1 k r1 r2 qg i0 Hu1 Hlt Heqk Hgt), (IHj2 k r1 r2 qg i0 Hu2 Hlt Heqk Hgt); reflexivity).
        - f_equal; solve_disallowed_idx x k r1 r2 Hlt Heqk Hgt Hu.
        - f_equal; apply IHj; assumption.
        - destruct (Nat.eq_dec b k) as [-> | Hne].
          + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. cbn. reflexivity.
          + destruct (le_lt_dec k b).
            * destruct (Hgt b ltac:(lia)) as [Hr2 Hr1]. rw_nat_bool. cbn; f_equal; exact Hr1.
            * destruct (Hlt b ltac:(lia)) as [Hr1 Hr2]. rw_nat_bool. cbn; f_equal; exact Hr1.
        - f_equal; solve_disallowed_idx p k r1 r2 Hlt Heqk Hgt Hu.
        - f_equal; solve_disallowed_idx p k r1 r2 Hlt Heqk Hgt Hu.
        - apply orb_false_iff in Hu as [H12 Hu3]; apply orb_false_iff in H12 as [Hu1 Hu2].
          f_equal; [solve_disallowed_idx s k r1 r2 Hlt Heqk Hgt Hu1 | |].
          + rewrite (IHj1 (S k) (ren_shift r1) (ren_shift r2) qg (lift_cidx 0 1 i0)); [rewrite ren_lift0_cidx; reflexivity | exact Hu2 | | cbn; congruence |];
              [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia]
              |intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
                replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1]].
          + rewrite (IHj2 (S k) (ren_shift r1) (ren_shift r2) qg (lift_cidx 0 1 i0)); [rewrite ren_lift0_cidx; reflexivity | exact Hu3 | | cbn; congruence |];
              [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia]
              |intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
                replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1]]. }
      assert (Hcty : forall T k r1 r2 (qg : grade D) (i0 : cidx D),
        cty_uses_kinds false false false true false false false k T = false ->
        (forall x, x < k -> r1 x = r2 x /\ r2 x < k) -> r2 k = k ->
        (forall x, x > k -> r2 x > k /\ r1 (x - 1) = r2 x - 1) ->
        ren_cty r1 (subst_box_nat_cty k qg i0 T) = subst_box_nat_cty k qg (ren_cidx r1 i0) (ren_cty r2 T)).
      { induction T using cty_ind_nested; intros k r1 r2 qg i0 Hu Hlt Heqk Hgt; cbn in *; try reflexivity.
        - apply orb_false_iff in Hu as [Hu1 Hu2].
          rewrite (IHT _ _ _ _ _ Hu1 Hlt Heqk Hgt), (Hcidx _ _ _ _ _ _ Hu2 Hlt Heqk Hgt). reflexivity.
        - f_equal; solve_disallowed_idx x k r1 r2 Hlt Heqk Hgt Hu.
        - f_equal; apply IHT; assumption.
        - f_equal; solve_disallowed_idx b k r1 r2 Hlt Heqk Hgt Hu.
        - apply orb_false_iff in Hu as [Hu1 Hu2].
          f_equal; [apply IHT1; assumption |].
          rewrite (IHT2 (S k) (ren_shift r1) (ren_shift r2) qg (lift_cidx 0 1 i0)); [rewrite ren_lift0_cidx; reflexivity | exact Hu2 | | cbn; congruence |];
            [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia]
            |intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
              replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1]].
        - apply orb_false_iff in Hu as [Hu1 Hu2].
          f_equal; [apply IHT1; assumption |].
          rewrite (IHT2 (S k) (ren_shift r1) (ren_shift r2) qg (lift_cidx 0 1 i0)); [rewrite ren_lift0_cidx; reflexivity | exact Hu2 | | cbn; congruence |];
            [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia]
            |intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
              replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1]].
        - f_equal; apply IHT; assumption.
        - apply orb_false_iff in Hu as [Hu1 Hu2]. f_equal; [apply IHT1 | apply IHT2]; assumption.
        - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
          inversion H; subst; cbn in H2. apply orb_false_iff in Hu as [Hu1 Hu2].
          rewrite (H2 _ _ _ _ _ Hu1 Hlt Heqk Hgt), (IHf H3 Hu2). reflexivity.
        - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
          apply orb_false_iff in Hu as [Hu1 Hu2].
          rewrite (Hcidx _ _ _ _ _ _ Hu1 Hlt Heqk Hgt), (IH Hu2). reflexivity. }
      apply Hcty; [exact Huse | intros; lia | reflexivity | intros [| x'] Hx'; [lia | cbn; split; [lia | rewrite !Nat.sub_0_r; reflexivity]]].
    + (* CPromote q (CTypeVal T) *)
      assert (Hcty : forall T0 k r1 r2 (qg : grade D) (U0 : cty D),
        cty_uses_kinds false false true false false false false k T0 = false ->
        (forall x, x < k -> r1 x = r2 x /\ r2 x < k) -> r2 k = k ->
        (forall x, x > k -> r2 x > k /\ r1 (x - 1) = r2 x - 1) ->
        ren_cty r1 (subst_box_ty_cty k qg U0 T0) = subst_box_ty_cty k qg (ren_cty r1 U0) (ren_cty r2 T0)).
      { induction T0 using cty_ind_nested; intros k r1 r2 qg U0 Hu Hlt Heqk Hgt; cbn in *; try reflexivity.
        - apply orb_false_iff in Hu as [Hu1 Hu2].
          rewrite (IHT0 _ _ _ _ _ Hu1 Hlt Heqk Hgt), (ren_subst_tvar_in_cidx_gen D len k r1 r2 Hu2 Hlt Heqk Hgt). reflexivity.
        - f_equal; solve_disallowed_idx x k r1 r2 Hlt Heqk Hgt Hu.
        - f_equal; apply IHT0; assumption.
        - destruct (Nat.eq_dec b k) as [-> | Hne].
          + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. cbn. reflexivity.
          + destruct (le_lt_dec k b).
            * destruct (Hgt b ltac:(lia)) as [Hr2 Hr1]. rw_nat_bool. cbn; f_equal; exact Hr1.
            * destruct (Hlt b ltac:(lia)) as [Hr1 Hr2]. rw_nat_bool. cbn; f_equal; exact Hr1.
        - apply orb_false_iff in Hu as [Hu1 Hu2].
          f_equal; [apply IHT0_1; assumption |].
          rewrite (IHT0_2 (S k) (ren_shift r1) (ren_shift r2) qg (lift_cty 0 1 U0)); [rewrite ren_lift0_cty; reflexivity | exact Hu2 | | cbn; congruence |];
            [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia]
            |intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
              replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1]].
        - apply orb_false_iff in Hu as [Hu1 Hu2].
          f_equal; [apply IHT0_1; assumption |].
          rewrite (IHT0_2 (S k) (ren_shift r1) (ren_shift r2) qg (lift_cty 0 1 U0)); [rewrite ren_lift0_cty; reflexivity | exact Hu2 | | cbn; congruence |];
            [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia]
            |intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
              replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1]].
        - f_equal; apply IHT0; assumption.
        - apply orb_false_iff in Hu as [Hu1 Hu2]. f_equal; [apply IHT0_1 | apply IHT0_2]; assumption.
        - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
          inversion H; subst; cbn in H2. apply orb_false_iff in Hu as [Hu1 Hu2].
          rewrite (H2 _ _ _ _ _ Hu1 Hlt Heqk Hgt), (IHf H3 Hu2). reflexivity.
        - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
          apply orb_false_iff in Hu as [Hu1 Hu2].
          rewrite (ren_subst_tvar_in_cidx_gen D idx k r1 r2 Hu1 Hlt Heqk Hgt), (IH Hu2). reflexivity. }
      apply Hcty; [exact Huse | intros; lia | reflexivity | intros [| x'] Hx'; [lia | cbn; split; [lia | rewrite !Nat.sub_0_r; reflexivity]]].
Qed.

Lemma ren_spec_pair_body : forall (D : JoinDomain) (mot : cty D) rho,
  ren_cty (ren_shift (ren_shift rho)) (spec_pair_body_cty 0 mot) =
  spec_pair_body_cty 0 (ren_cty (ren_shift rho) mot).
Proof.
  intros D mot rho.
  assert (Hcidx : forall (i : cidx D) k r1 r2,
    (forall x, x < k -> r1 x = r2 x /\ r2 x < k) ->
    r1 k = k -> r1 (S k) = S k -> r2 k = k ->
    (forall x, x > k -> r1 (S x) = S (r2 x) /\ r2 x > k) ->
    ren_cidx r1 (spec_pair_body_cidx k i) = spec_pair_body_cidx k (ren_cidx r2 i)).
  { induction i; intros k r1 r2 Hlt Hk1 Hsk Hk2 Hgt; cbn; try reflexivity;
      try (f_equal; [apply IHi1 | apply IHi2]; assumption).
    - f_equal. destruct (le_lt_dec k x).
      + destruct (Nat.eq_dec x k) as [-> | Hne].
        * rewrite Hk2, !Nat.ltb_irrefl. exact Hsk.
        * destruct (Hgt x ltac:(lia)) as [Hr1 Hr2]. rw_nat_bool. exact Hr1.
      + destruct (Hlt x l) as [Hr1 Hr2]. rw_nat_bool. exact Hr1.
    - f_equal; apply IHi; assumption.
    - f_equal. destruct (le_lt_dec k b).
      + destruct (Nat.eq_dec b k) as [-> | Hne]; [rewrite Hk2, !Nat.ltb_irrefl; exact Hsk |].
        destruct (Hgt b ltac:(lia)) as [Hr1 Hr2]. rw_nat_bool. exact Hr1.
      + destruct (Hlt b l) as [Hr1 Hr2]. rw_nat_bool. exact Hr1.
    - destruct (Nat.eq_dec p k) as [-> | Hne].
      + rewrite Nat.eqb_refl, Hk2, Nat.eqb_refl. cbn. rewrite Hsk. reflexivity.
      + destruct (le_lt_dec k p).
        * destruct (Hgt p ltac:(lia)) as [Hr1 Hr2]. rw_nat_bool. cbn; f_equal; exact Hr1.
        * destruct (Hlt p l) as [Hr1 Hr2]. rw_nat_bool. cbn; f_equal; exact Hr1.
    - destruct (Nat.eq_dec p k) as [-> | Hne].
      + rewrite Nat.eqb_refl, Hk2, Nat.eqb_refl. cbn. rewrite Hk1. reflexivity.
      + destruct (le_lt_dec k p).
        * destruct (Hgt p ltac:(lia)) as [Hr1 Hr2]. rw_nat_bool. cbn; f_equal; exact Hr1.
        * destruct (Hlt p l) as [Hr1 Hr2]. rw_nat_bool. cbn; f_equal; exact Hr1.
    - f_equal.
      + destruct (le_lt_dec k s).
        * destruct (Nat.eq_dec s k) as [-> | Hne]; [rewrite Hk2, !Nat.ltb_irrefl; exact Hsk |].
          destruct (Hgt s ltac:(lia)) as [Hr1 Hr2]. rw_nat_bool. exact Hr1.
        * destruct (Hlt s l) as [Hr1 Hr2]. rw_nat_bool. exact Hr1.
      + apply IHi1; [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia] |
                     cbn; congruence | cbn; congruence | cbn; congruence |
                     intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)); cbn; split; lia]].
      + apply IHi2; [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia] |
                     cbn; congruence | cbn; congruence | cbn; congruence |
                     intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)); cbn; split; lia]]. }
  assert (Hcty : forall (T : cty D) k r1 r2,
    (forall x, x < k -> r1 x = r2 x /\ r2 x < k) ->
    r1 k = k -> r1 (S k) = S k -> r2 k = k ->
    (forall x, x > k -> r1 (S x) = S (r2 x) /\ r2 x > k) ->
    ren_cty r1 (spec_pair_body_cty k T) = spec_pair_body_cty k (ren_cty r2 T)).
  { induction T using cty_ind_nested; intros k r1 r2 Hlt Hk1 Hsk Hk2 Hgt; cbn; try reflexivity.
    - rewrite (IHT _ _ _ Hlt Hk1 Hsk Hk2 Hgt), (Hcidx _ _ _ _ Hlt Hk1 Hsk Hk2 Hgt). reflexivity.
    - f_equal. destruct (le_lt_dec k x).
      + destruct (Nat.eq_dec x k) as [-> | Hne]; [rewrite Hk2, !Nat.ltb_irrefl; exact Hsk |].
        destruct (Hgt x ltac:(lia)) as [Hr1 Hr2]. rw_nat_bool. exact Hr1.
      + destruct (Hlt x l) as [Hr1 Hr2]. rw_nat_bool. exact Hr1.
    - f_equal; apply IHT; assumption.
    - f_equal. destruct (le_lt_dec k b).
      + destruct (Nat.eq_dec b k) as [-> | Hne]; [rewrite Hk2, !Nat.ltb_irrefl; exact Hsk |].
        destruct (Hgt b ltac:(lia)) as [Hr1 Hr2]. rw_nat_bool. exact Hr1.
      + destruct (Hlt b l) as [Hr1 Hr2]. rw_nat_bool. exact Hr1.
    - f_equal; [apply IHT1; assumption |].
      apply IHT2; [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia] |
                   cbn; congruence | cbn; congruence | cbn; congruence |
                   intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)); cbn; split; lia]].
    - f_equal; [apply IHT1; assumption |].
      apply IHT2; [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia] |
                   cbn; congruence | cbn; congruence | cbn; congruence |
                   intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)); cbn; split; lia]].
    - f_equal; apply IHT; assumption.
    - f_equal; [apply IHT1 | apply IHT2]; assumption.
    - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
      inversion H; subst; cbn in H2. rewrite (H2 _ _ _ Hlt Hk1 Hsk Hk2 Hgt), (IHf H3). reflexivity.
    - f_equal. induction indices as [| idx rest IH]; cbn; [reflexivity |].
      rewrite (Hcidx _ _ _ _ Hlt Hk1 Hsk Hk2 Hgt), IH. reflexivity. }
  apply Hcty; [intros; lia | reflexivity | reflexivity | reflexivity |].
  intros [| x'] Hx'; cbn; split; lia.
Qed.

Lemma ren_spec_pair_subj : forall (D : JoinDomain) (pr : cterm D) (mot : cty D) rho,
  (match pr with
   | CPair _ _ _ _ fv sv =>
       match term_as_cidx fv, term_as_cidx sv with
       | Some _, Some _ => cty_uses_kinds false false false false true true false 0 mot = false
       | _, _ => cty_uses_var 0 mot = false
       end
   | CVar _ => True
   | _ => cty_uses_var 0 mot = false
   end) ->
  ren_cty rho (spec_pair_subj_cty pr mot) =
  spec_pair_subj_cty (ren_cterm rho pr) (ren_cty (ren_shift rho) mot).
Proof.
  intros D pr mot rho Huse.
  destruct pr; cbn in *; try (apply ren_unshift_cty; exact Huse).
  - apply ren_subst_var_in_cty.
  - destruct (term_as_cidx pr1) as [fi |] eqn:Hfi; destruct (term_as_cidx pr2) as [si |] eqn:Hsi;
      destruct pr1; destruct pr2; cbn in *; try discriminate;
      try (apply ren_unshift_cty; exact Huse).
    all: inversion Hfi; inversion Hsi; subst; clear Hfi Hsi.
    all: assert (Hcidx : forall j k r1 r2 (fi0 si0 : cidx D),
      cidx_uses_kinds false false true true false k j = false ->
      (forall x, x < k -> r1 x = r2 x /\ r2 x < k) -> r2 k = k ->
      (forall x, x > k -> r2 x > k /\ r1 (x - 1) = r2 x - 1) ->
      ren_cidx r1 (subst_pair_cidx k fi0 si0 j) =
      subst_pair_cidx k (ren_cidx r1 fi0) (ren_cidx r1 si0) (ren_cidx r2 j));
    [clear; induction j; intros k r1 r2 fi0 si0 Hu Hlt Heqk Hgt; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hu as [Hu1 Hu2]; rewrite (IHj1 _ _ _ _ _ Hu1 Hlt Heqk Hgt), (IHj2 _ _ _ _ _ Hu2 Hlt Heqk Hgt); reflexivity);
      [ f_equal; solve_disallowed_idx x k r1 r2 Hlt Heqk Hgt Hu
      | f_equal; apply IHj; assumption
      | f_equal; solve_disallowed_idx b k r1 r2 Hlt Heqk Hgt Hu
      | destruct (Nat.eq_dec p k) as [-> | Hne]; [rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl; reflexivity |]
      ; destruct (le_lt_dec k p);
        [ destruct (Hgt p ltac:(lia)) as [Hr2 Hr1]; rw_nat_bool; cbn; f_equal; exact Hr1
        | destruct (Hlt p ltac:(lia)) as [Hr1 Hr2]; rw_nat_bool; cbn; f_equal; exact Hr1]
      | destruct (Nat.eq_dec p k) as [-> | Hne]; [rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl; reflexivity |]
      ; destruct (le_lt_dec k p);
        [ destruct (Hgt p ltac:(lia)) as [Hr2 Hr1]; rw_nat_bool; cbn; f_equal; exact Hr1
        | destruct (Hlt p ltac:(lia)) as [Hr1 Hr2]; rw_nat_bool; cbn; f_equal; exact Hr1]
      | apply orb_false_iff in Hu as [H12 Hu3]; apply orb_false_iff in H12 as [Hu1 Hu2];
        f_equal;
        [ solve_disallowed_idx s k r1 r2 Hlt Heqk Hgt Hu1
        | rewrite (IHj1 (S k) (ren_shift r1) (ren_shift r2) (lift_cidx 0 1 fi0) (lift_cidx 0 1 si0)); [rewrite !ren_lift0_cidx; reflexivity | exact Hu2 | | cbn; congruence |];
          [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia]
          |intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
            replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1]]
        | rewrite (IHj2 (S k) (ren_shift r1) (ren_shift r2) (lift_cidx 0 1 fi0) (lift_cidx 0 1 si0)); [rewrite !ren_lift0_cidx; reflexivity | exact Hu3 | | cbn; congruence |];
          [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia]
          |intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
            replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1]] ] ] |].
    all: assert (Hcty : forall T k r1 r2 (fi0 si0 : cidx D),
      cty_uses_kinds false false false false true true false k T = false ->
      (forall x, x < k -> r1 x = r2 x /\ r2 x < k) -> r2 k = k ->
      (forall x, x > k -> r2 x > k /\ r1 (x - 1) = r2 x - 1) ->
      ren_cty r1 (subst_pair_cty k fi0 si0 T) =
      subst_pair_cty k (ren_cidx r1 fi0) (ren_cidx r1 si0) (ren_cty r2 T));
    [clear -Hcidx; induction T using cty_ind_nested; intros k r1 r2 fi0 si0 Hu Hlt Heqk Hgt; cbn in *; try reflexivity;
      [ apply orb_false_iff in Hu as [Hu1 Hu2];
        rewrite (IHT _ _ _ _ _ Hu1 Hlt Heqk Hgt), (Hcidx _ _ _ _ _ _ Hu2 Hlt Heqk Hgt); reflexivity
      | f_equal; solve_disallowed_idx x k r1 r2 Hlt Heqk Hgt Hu
      | f_equal; apply IHT; assumption
      | f_equal; solve_disallowed_idx b k r1 r2 Hlt Heqk Hgt Hu
      | apply orb_false_iff in Hu as [Hu1 Hu2];
        f_equal; [apply IHT1; assumption |];
        rewrite (IHT2 (S k) (ren_shift r1) (ren_shift r2) (lift_cidx 0 1 fi0) (lift_cidx 0 1 si0)); [rewrite !ren_lift0_cidx; reflexivity | exact Hu2 | | cbn; congruence |];
        [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia]
        |intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
          replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1]]
      | apply orb_false_iff in Hu as [Hu1 Hu2];
        f_equal; [apply IHT1; assumption |];
        rewrite (IHT2 (S k) (ren_shift r1) (ren_shift r2) (lift_cidx 0 1 fi0) (lift_cidx 0 1 si0)); [rewrite !ren_lift0_cidx; reflexivity | exact Hu2 | | cbn; congruence |];
        [intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia]
        |intros [| x'] Hx'; [lia | destruct (Hgt x' ltac:(lia)) as [Hr2 Hr1]; cbn; split; try lia;
          replace (x' - 0) with (S (x' - 1)) by lia; replace (r2 x' - 0) with (S (r2 x' - 1)) by lia; cbn; f_equal; exact Hr1]]
      | f_equal; apply IHT; assumption
      | apply orb_false_iff in Hu as [Hu1 Hu2]; f_equal; [apply IHT1 | apply IHT2]; assumption
      | f_equal; induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |];
        inversion H; subst; cbn in H2; apply orb_false_iff in Hu as [Hu1 Hu2];
        rewrite (H2 _ _ _ _ _ Hu1 Hlt Heqk Hgt), (IHf H3 Hu2); reflexivity
      | f_equal; induction indices as [| idx rest IH]; cbn in *; [reflexivity |];
        apply orb_false_iff in Hu as [Hu1 Hu2];
        rewrite (Hcidx _ _ _ _ _ _ Hu1 Hlt Heqk Hgt), (IH Hu2); reflexivity ] |].
    all: apply Hcty; [exact Huse | intros; lia | reflexivity | intros [| x'] Hx'; [lia | cbn; split; [lia | rewrite !Nat.sub_0_r; reflexivity]]].
Qed.

Lemma ren_subst_cidx_0_var : forall (D : JoinDomain) (i : cidx D) k d r1 r2,
  r1 d = d ->
  (forall x, x < k -> r1 x = r2 x /\ r2 x < k) ->
  r2 k = k -> r1 0 = 0 ->
  (forall x, x > k -> r2 x > k /\ r1 (x - 1) = r2 x - 1) ->
  ren_cidx r1 (subst_cidx k (CIdxVar d) i) = subst_cidx k (CIdxVar d) (ren_cidx r2 i).
Proof.
  intros D i. induction i; intros k d r1 r2 Hd Hlt Heqk Hr10 Hgt; cbn in *; try reflexivity;
    try (f_equal; [apply IHi1 | apply IHi2]; assumption);
    try (f_equal; apply IHi; assumption).
  - destruct (Nat.eq_dec x k) as [-> | Hne].
    + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. cbn. rewrite Hd. reflexivity.
    + destruct (le_lt_dec k x).
      * destruct (Hgt x ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. cbn. f_equal. exact Hr1.
      * destruct (Hlt x ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. cbn. f_equal. exact Hr1.
  - f_equal. destruct (Nat.eq_dec b k) as [-> | Hne].
    + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. rw_nat_bool. exact Hr10.
    + destruct (le_lt_dec k b).
      * destruct (Hgt b ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. exact Hr1.
      * destruct (Hlt b ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. exact Hr1.
  - f_equal. destruct (Nat.eq_dec p k) as [-> | Hne].
    + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. rw_nat_bool. exact Hr10.
    + destruct (le_lt_dec k p).
      * destruct (Hgt p ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. exact Hr1.
      * destruct (Hlt p ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. exact Hr1.
  - f_equal. destruct (Nat.eq_dec p k) as [-> | Hne].
    + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. rw_nat_bool. exact Hr10.
    + destruct (le_lt_dec k p).
      * destruct (Hgt p ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. exact Hr1.
      * destruct (Hlt p ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. exact Hr1.
  - f_equal.
    + destruct (Nat.eq_dec s k) as [-> | Hne].
      * rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. rw_nat_bool. exact Hr10.
      * destruct (le_lt_dec k s).
        -- destruct (Hgt s ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. exact Hr1.
        -- destruct (Hlt s ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. exact Hr1.
    + replace (ren_lift 0 1 d) with (S d) by (unfold ren_lift; rw_nat_bool; lia).
      apply IHi1; [cbn; f_equal; exact Hd | | cbn; f_equal; exact Heqk | reflexivity |].
      * intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
      * intros [| [| y]] Hx'; [lia | lia | destruct (Hgt (S y) ltac:(lia)) as [Hr2 Hr1]; cbn in *; rewrite Nat.sub_0_r in Hr1; split; lia].
    + replace (ren_lift 0 1 d) with (S d) by (unfold ren_lift; rw_nat_bool; lia).
      apply IHi2; [cbn; f_equal; exact Hd | | cbn; f_equal; exact Heqk | reflexivity |].
      * intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
      * intros [| [| y]] Hx'; [lia | lia | destruct (Hgt (S y) ltac:(lia)) as [Hr2 Hr1]; cbn in *; rewrite Nat.sub_0_r in Hr1; split; lia].
Qed.

Lemma ren_subst_sum_cidx_var0 : forall (D : JoinDomain) is_left (i : cidx D) k d r1 r2,
  r1 d = d ->
  (forall x, x < k -> r1 x = r2 x /\ r2 x < k) ->
  r2 k = k -> r1 0 = 0 ->
  (forall x, x > k -> r2 x > k /\ r1 (x - 1) = r2 x - 1) ->
  ren_cidx r1 (subst_sum_cidx is_left k (CIdxVar d) i) =
  subst_sum_cidx is_left k (CIdxVar d) (ren_cidx r2 i).
Proof.
  intros D is_left i. induction i; intros k d r1 r2 Hd Hlt Heqk Hr10 Hgt; cbn in *; try reflexivity;
    try (f_equal; [apply IHi1 | apply IHi2]; assumption);
    try (f_equal; apply IHi; assumption).
  - f_equal. destruct (Nat.eq_dec x k) as [-> | Hne].
    + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. rw_nat_bool. exact Hr10.
    + destruct (le_lt_dec k x).
      * destruct (Hgt x ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. exact Hr1.
      * destruct (Hlt x ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. exact Hr1.
  - f_equal. destruct (Nat.eq_dec b k) as [-> | Hne].
    + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. rw_nat_bool. exact Hr10.
    + destruct (le_lt_dec k b).
      * destruct (Hgt b ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. exact Hr1.
      * destruct (Hlt b ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. exact Hr1.
  - f_equal. destruct (Nat.eq_dec p k) as [-> | Hne].
    + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. rw_nat_bool. exact Hr10.
    + destruct (le_lt_dec k p).
      * destruct (Hgt p ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. exact Hr1.
      * destruct (Hlt p ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. exact Hr1.
  - f_equal. destruct (Nat.eq_dec p k) as [-> | Hne].
    + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. rw_nat_bool. exact Hr10.
    + destruct (le_lt_dec k p).
      * destruct (Hgt p ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. exact Hr1.
      * destruct (Hlt p ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. exact Hr1.
  - assert (Hlt' : forall x, x < S k -> ren_shift r1 x = ren_shift r2 x /\ ren_shift r2 x < S k).
    { intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia]. }
    assert (Heqk' : ren_shift r2 (S k) = S k) by (cbn; f_equal; exact Heqk).
    assert (Hgt' : forall x, x > S k -> ren_shift r2 x > S k /\ ren_shift r1 (x - 1) = ren_shift r2 x - 1).
    { intros [| [| y]] Hx'; [lia | lia | destruct (Hgt (S y) ltac:(lia)) as [Hr2 Hr1]; cbn in *; rewrite Nat.sub_0_r in Hr1; split; lia]. }
    assert (Hlift : ren_lift 0 1 d = S d) by (unfold ren_lift; rw_nat_bool; lia).
    destruct (Nat.eq_dec s k) as [-> | Hne].
    + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl. rewrite Hlift.
      rewrite (ren_subst_cidx_0_var D _ 0 d r1 (ren_shift r1) Hd ltac:(intros; lia) eq_refl Hr10
                 ltac:(intros [| y] Hx'; [lia | cbn; rewrite Nat.sub_0_r; split; lia])).
      f_equal. destruct is_left; [apply IHi1 | apply IHi2]; try assumption; try reflexivity; cbn; f_equal; assumption.
    + destruct (le_lt_dec k s).
      * destruct (Hgt s ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. cbn.
        f_equal; [exact Hr1 | unfold lift_cidx; rewrite Hlift; apply IHi1 | unfold lift_cidx; rewrite Hlift; apply IHi2]; try assumption; try reflexivity; cbn; f_equal; assumption.
      * destruct (Hlt s ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. cbn.
        f_equal; [exact Hr1 | unfold lift_cidx; rewrite Hlift; apply IHi1 | unfold lift_cidx; rewrite Hlift; apply IHi2]; try assumption; try reflexivity; cbn; f_equal; assumption.
Qed.

Lemma ren_spec_sum_branch : forall (D : JoinDomain) is_left (mot : cty D) rho,
  ren_cty (ren_shift rho) (spec_sum_branch_cty is_left 0 mot) =
  spec_sum_branch_cty is_left 0 (ren_cty (ren_shift rho) mot).
Proof.
  intros D is_left mot rho.
  assert (Hcidx : forall (i : cidx D) k r,
    (forall x, x <= k -> r x = x) -> (forall x, x > k -> r x > k) ->
    ren_cidx r (spec_sum_branch_cidx is_left k i) = spec_sum_branch_cidx is_left k (ren_cidx r i)).
  { induction i; intros k r Hle Hgt; cbn; try reflexivity;
      try (f_equal; [apply IHi1 | apply IHi2]; assumption);
      try (f_equal; apply IHi; assumption).
    destruct (Nat.eq_dec s k) as [-> | Hne].
    - rewrite Nat.eqb_refl, (Hle k (Nat.le_refl k)), Nat.eqb_refl.
      rewrite !ren_cidx_comp.
      replace (ren_cidx (fun x => r (sum_branch_rot k x)) (subst_sum_cidx is_left (S k) (CIdxVar 0) (if is_left then i1 else i2)))
         with (ren_cidx (sum_branch_rot k) (ren_cidx r (subst_sum_cidx is_left (S k) (CIdxVar 0) (if is_left then i1 else i2)))).
      2:{ rewrite ren_cidx_comp. apply ren_cidx_ext. intro y. unfold sum_branch_rot.
          destruct (y =? 0) eqn:E0; [apply Nat.eqb_eq in E0; subst y; rewrite (Hle 0 ltac:(lia)), (Hle k (Nat.le_refl k)); reflexivity |].
          destruct (le_lt_dec y k).
          - destruct (y <=? k) eqn:Ey; [| apply Nat.leb_gt in Ey; lia].
            rewrite (Hle y ltac:(lia)), (Hle (y - 1) ltac:(lia)), E0, Ey. reflexivity.
          - destruct (y <=? k) eqn:Ey; [apply Nat.leb_le in Ey; lia |].
            pose proof (Hgt y ltac:(lia)).
            destruct (r y =? 0) eqn:Er0; [apply Nat.eqb_eq in Er0; lia |].
            destruct (r y <=? k) eqn:Erk; [apply Nat.leb_le in Erk; lia | reflexivity]. }
      f_equal. destruct is_left;
        (apply ren_subst_sum_cidx_var0;
         [ apply Hle; lia
         | intros [| x'] Hx'; [cbn; rewrite (Hle 0 ltac:(lia)); split; lia | cbn; rewrite (Hle (S x') ltac:(lia)), (Hle x' ltac:(lia)); split; lia]
         | cbn; f_equal; apply Hle; lia
         | apply Hle; lia
         | intros [| y] Hx'; [lia | cbn; split; [pose proof (Hgt y ltac:(lia)); lia | rewrite !Nat.sub_0_r; reflexivity]] ]).
    - destruct (le_lt_dec k s).
      + pose proof (Hgt s ltac:(lia)). rw_nat_bool. cbn; f_equal;
          [apply IHi1 | apply IHi2];
          [ intros [| x'] Hx'; cbn; [reflexivity | rewrite (Hle x' ltac:(lia)); reflexivity]
          | intros [| x'] Hx'; [lia | cbn; pose proof (Hgt x' ltac:(lia)); lia]
          | intros [| x'] Hx'; cbn; [reflexivity | rewrite (Hle x' ltac:(lia)); reflexivity]
          | intros [| x'] Hx'; [lia | cbn; pose proof (Hgt x' ltac:(lia)); lia] ].
      + pose proof (Hle s ltac:(lia)). rw_nat_bool. cbn; f_equal;
          [apply IHi1 | apply IHi2];
          [ intros [| x'] Hx'; cbn; [reflexivity | rewrite (Hle x' ltac:(lia)); reflexivity]
          | intros [| x'] Hx'; [lia | cbn; pose proof (Hgt x' ltac:(lia)); lia]
          | intros [| x'] Hx'; cbn; [reflexivity | rewrite (Hle x' ltac:(lia)); reflexivity]
          | intros [| x'] Hx'; [lia | cbn; pose proof (Hgt x' ltac:(lia)); lia] ]. }
  assert (Hcty : forall (T : cty D) k rn,
    (forall x, x <= k -> rn x = x) -> (forall x, x > k -> rn x > k) ->
    ren_cty rn (spec_sum_branch_cty is_left k T) = spec_sum_branch_cty is_left k (ren_cty rn T)).
  { induction T using cty_ind_nested; intros k rn Hle Hgt; cbn; try reflexivity.
    - rewrite (IHT _ _ Hle Hgt), (Hcidx _ _ _ Hle Hgt). reflexivity.
    - f_equal; apply IHT; assumption.
    - f_equal; [apply IHT1; assumption |].
      apply IHT2; [intros [| x'] Hx'; cbn; [reflexivity | rewrite (Hle x' ltac:(lia)); reflexivity] |
                   intros [| x'] Hx'; [lia | cbn; pose proof (Hgt x' ltac:(lia)); lia]].
    - f_equal; [apply IHT1; assumption |].
      apply IHT2; [intros [| x'] Hx'; cbn; [reflexivity | rewrite (Hle x' ltac:(lia)); reflexivity] |
                   intros [| x'] Hx'; [lia | cbn; pose proof (Hgt x' ltac:(lia)); lia]].
    - f_equal; apply IHT; assumption.
    - f_equal; [apply IHT1 | apply IHT2]; assumption.
    - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn; [reflexivity |].
      inversion H; subst; cbn in H2. rewrite (H2 _ _ Hle Hgt), (IHf H3). reflexivity.
    - f_equal. induction indices as [| idx rest IH]; cbn; [reflexivity |].
      rewrite (Hcidx _ _ _ Hle Hgt), IH. reflexivity. }
  apply Hcty; [intros [| x'] Hx'; [reflexivity | lia] | intros [| x'] Hx'; [lia | cbn; lia]].
Qed.

Lemma cidx_uses_kinds_lift_c : forall (D : JoinDomain) idx unbox fst snd scase c (i : cidx D),
  cidx_uses_kinds idx unbox fst snd scase c (lift_cidx c 1 i) = false.
Proof.
  intros D idx unbox fst snd scase c i. revert c.
  induction i; intros c; cbn; try reflexivity;
    try (rewrite IHi1, IHi2; reflexivity);
    try (apply IHi);
    try (unfold ren_lift; destruct (Nat.ltb_spec x c); destruct idx; try reflexivity; apply Nat.eqb_neq; lia);
    try (unfold ren_lift; destruct (Nat.ltb_spec b c); destruct unbox; try reflexivity; apply Nat.eqb_neq; lia);
    try (unfold ren_lift; destruct (Nat.ltb_spec p c); destruct fst; try reflexivity; apply Nat.eqb_neq; lia);
    try (unfold ren_lift; destruct (Nat.ltb_spec p c); destruct snd; try reflexivity; apply Nat.eqb_neq; lia).
  - assert (Hs : (if scase then false else ren_lift c 1 s =? c) = false).
    { unfold ren_lift; destruct (Nat.ltb_spec s c); destruct scase; try reflexivity; apply Nat.eqb_neq; lia. }
    rewrite Hs.
    replace (ren_cidx (ren_shift (ren_lift c 1)) i1) with (lift_cidx (S c) 1 i1)
      by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (Nat.ltb_spec y c); rw_nat_bool; lia]).
    replace (ren_cidx (ren_shift (ren_lift c 1)) i2) with (lift_cidx (S c) 1 i2)
      by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (Nat.ltb_spec y c); rw_nat_bool; lia]).
    rewrite (IHi1 (S c)), (IHi2 (S c)). reflexivity.
Qed.

Lemma cidx_uses_kinds_lift0 : forall (D : JoinDomain) idx unbox fst snd scase (i : cidx D),
  cidx_uses_kinds idx unbox fst snd scase 0 (lift_cidx 0 1 i) = false.
Proof.
  intros D idx unbox fst snd scase i. apply cidx_uses_kinds_lift_c.
Qed.

Lemma cidx_uses_kinds_lift_shift_gen : forall (D : JoinDomain) (v : cidx D) c d,
  c <= d ->
  cidx_uses_kinds true false false false false d v = false ->
  cidx_uses_kinds true false false false false (S d) (lift_cidx c 1 v) = false.
Proof.
  intros D v. induction v; intros c d Hcd Hv; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hv as [Hv1 Hv2]; rewrite (IHv1 c d Hcd Hv1), (IHv2 c d Hcd Hv2); reflexivity).
  - apply IHv; assumption.
  - unfold ren_lift; destruct (Nat.ltb_spec b c); rw_nat_bool; reflexivity.
  - unfold ren_lift; destruct (Nat.ltb_spec p c); rw_nat_bool; reflexivity.
  - unfold ren_lift; destruct (Nat.ltb_spec p c); rw_nat_bool; reflexivity.
  - apply orb_false_iff in Hv as [H12 Hv3]; apply orb_false_iff in H12 as [Hv1 Hv2].
    assert (Hs0 : (ren_lift c 1 s =? S d) = false) by (unfold ren_lift; destruct (Nat.ltb_spec s c); rw_nat_bool; reflexivity).
    rewrite Hs0.
    replace (ren_cidx (ren_shift (ren_lift c 1)) v1) with (lift_cidx (S c) 1 v1)
      by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (Nat.ltb_spec y c); rw_nat_bool; lia]).
    replace (ren_cidx (ren_shift (ren_lift c 1)) v2) with (lift_cidx (S c) 1 v2)
      by (unfold lift_cidx; apply ren_cidx_ext; intros [| y]; unfold ren_lift; cbn; [rw_nat_bool; reflexivity | destruct (Nat.ltb_spec y c); rw_nat_bool; lia]).
    rewrite (IHv1 (S c) (S d) ltac:(lia) Hv2), (IHv2 (S c) (S d) ltac:(lia) Hv3). reflexivity.
Qed.

Lemma cidx_uses_kinds_lift_shift : forall (D : JoinDomain) (v : cidx D) d,
  cidx_uses_kinds true false false false false d v = false ->
  cidx_uses_kinds true false false false false (S d) (lift_cidx 0 1 v) = false.
Proof.
  intros D v d Hv. apply cidx_uses_kinds_lift_shift_gen; [lia | exact Hv].
Qed.

Lemma cidx_uses_kinds_subst_cidx : forall (D : JoinDomain) (i val : cidx D) c,
  cidx_uses_kinds true false false false false c i = false ->
  cidx_uses_kinds true false false false false (S c) i = false ->
  cidx_uses_kinds true false false false false c val = false ->
  cidx_uses_kinds true false false false false c (subst_cidx c val i) = false.
Proof.
  intros D i. induction i; intros val c Hc Hsc Hval; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hc as [Hc1 Hc2]; apply orb_false_iff in Hsc as [Hsc1 Hsc2];
         rewrite (IHi1 val c Hc1 Hsc1 Hval), (IHi2 val c Hc2 Hsc2 Hval); reflexivity).
  - destruct (x =? c); [exact Hval | destruct (x <? c); cbn; reflexivity].
  - apply IHi; assumption.
  - destruct (b <? c) eqn:Elt; [cbn; exact Hc |].
    destruct (Nat.eq_dec b c) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in Hc; discriminate |].
    rewrite (proj2 (Nat.eqb_neq _ _) Hne). cbn. apply Nat.eqb_neq. apply Nat.eqb_neq in Hsc. apply Nat.ltb_ge in Elt. lia.
  - destruct (p <? c) eqn:Elt; [cbn; exact Hc |].
    destruct (Nat.eq_dec p c) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in Hc; discriminate |].
    rewrite (proj2 (Nat.eqb_neq _ _) Hne). cbn. apply Nat.eqb_neq. apply Nat.eqb_neq in Hsc. apply Nat.ltb_ge in Elt. lia.
  - destruct (p <? c) eqn:Elt; [cbn; exact Hc |].
    destruct (Nat.eq_dec p c) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in Hc; discriminate |].
    rewrite (proj2 (Nat.eqb_neq _ _) Hne). cbn. apply Nat.eqb_neq. apply Nat.eqb_neq in Hsc. apply Nat.ltb_ge in Elt. lia.
  - apply orb_false_iff in Hc as [H12 Hc3]; apply orb_false_iff in H12 as [Hc1 Hc2].
    apply orb_false_iff in Hsc as [H34 Hsc3]; apply orb_false_iff in H34 as [Hsc1 Hsc2].
    assert (Hs : (if false then false
                  else (if s <? c then s else if s =? c then 0 else s - 1) =? c) = false).
    { destruct (s <? c) eqn:Elt; [exact Hc1 |].
      destruct (Nat.eq_dec s c) as [-> | Hne]; [exfalso; rewrite Nat.eqb_refl in Hc1; discriminate |].
      rewrite (proj2 (Nat.eqb_neq _ _) Hne). apply Nat.eqb_neq. apply Nat.eqb_neq in Hsc1. apply Nat.ltb_ge in Elt. lia. }
    rewrite Hs.
    assert (Hvl : cidx_uses_kinds true false false false false (S c) (lift_cidx 0 1 val) = false)
      by (apply cidx_uses_kinds_lift_shift; exact Hval).
    rewrite (IHi1 (lift_cidx 0 1 val) (S c) Hc2 Hsc2 Hvl), (IHi2 (lift_cidx 0 1 val) (S c) Hc3 Hsc3 Hvl). reflexivity.
Qed.

Lemma cidx_uses_kinds_subst_cidx_ge : forall (D : JoinDomain) (i val : cidx D) d c,
  d <= c ->
  (d = c -> cidx_uses_kinds true false false false false c i = false) ->
  cidx_uses_kinds true false false false false (S c) i = false ->
  cidx_uses_kinds true false false false false c val = false ->
  cidx_uses_kinds true false false false false c (subst_cidx d val i) = false.
Proof.
  intros D i. induction i; intros val d c Hdc Hdeq Hsc Hval; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hsc as [Hsc1 Hsc2];
         rewrite (IHi1 val d c Hdc (fun Heq => proj1 (proj1 (orb_false_iff _ _) (Hdeq Heq))) Hsc1 Hval),
                 (IHi2 val d c Hdc (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hdeq Heq))) Hsc2 Hval); reflexivity).
  - destruct (x =? d); [exact Hval | destruct (x <? d); cbn; reflexivity].
  - apply IHi; assumption.
  - destruct (b <? d) eqn:Elt; [cbn; apply Nat.eqb_neq; apply Nat.ltb_lt in Elt; lia |].
    destruct (Nat.eq_dec b d) as [-> | Hne].
    + rewrite Nat.eqb_refl. cbn. apply Nat.eqb_neq. intro Heq.
      assert (Hdceq : d = c) by lia. specialize (Hdeq Hdceq). rewrite <- Hdceq, Nat.eqb_refl in Hdeq. discriminate.
    + rewrite (proj2 (Nat.eqb_neq _ _) Hne). cbn. apply Nat.eqb_neq.
      apply Nat.eqb_neq in Hsc. apply Nat.ltb_ge in Elt. lia.
  - destruct (p <? d) eqn:Elt; [cbn; apply Nat.eqb_neq; apply Nat.ltb_lt in Elt; lia |].
    destruct (Nat.eq_dec p d) as [-> | Hne].
    + rewrite Nat.eqb_refl. cbn. apply Nat.eqb_neq. intro Heq.
      assert (Hdceq : d = c) by lia. specialize (Hdeq Hdceq). rewrite <- Hdceq, Nat.eqb_refl in Hdeq. discriminate.
    + rewrite (proj2 (Nat.eqb_neq _ _) Hne). cbn. apply Nat.eqb_neq.
      apply Nat.eqb_neq in Hsc. apply Nat.ltb_ge in Elt. lia.
  - destruct (p <? d) eqn:Elt; [cbn; apply Nat.eqb_neq; apply Nat.ltb_lt in Elt; lia |].
    destruct (Nat.eq_dec p d) as [-> | Hne].
    + rewrite Nat.eqb_refl. cbn. apply Nat.eqb_neq. intro Heq.
      assert (Hdceq : d = c) by lia. specialize (Hdeq Hdceq). rewrite <- Hdceq, Nat.eqb_refl in Hdeq. discriminate.
    + rewrite (proj2 (Nat.eqb_neq _ _) Hne). cbn. apply Nat.eqb_neq.
      apply Nat.eqb_neq in Hsc. apply Nat.ltb_ge in Elt. lia.
  - apply orb_false_iff in Hsc as [H34 Hsc3]; apply orb_false_iff in H34 as [Hsc1 Hsc2].
    assert (Hs : ((if s <? d then s else if s =? d then 0 else s - 1) =? c) = false).
    { destruct (s <? d) eqn:Elt; [apply Nat.eqb_neq; apply Nat.ltb_lt in Elt; lia |].
      destruct (Nat.eq_dec s d) as [-> | Hne].
      - rewrite Nat.eqb_refl. apply Nat.eqb_neq. intro Heq.
        assert (Hdceq : d = c) by lia. specialize (Hdeq Hdceq). rewrite <- Hdceq, Nat.eqb_refl in Hdeq. discriminate.
      - rewrite (proj2 (Nat.eqb_neq _ _) Hne). apply Nat.eqb_neq.
        apply Nat.eqb_neq in Hsc1. apply Nat.ltb_ge in Elt. lia. }
    rewrite Hs.
    assert (Hvl : cidx_uses_kinds true false false false false (S c) (lift_cidx 0 1 val) = false)
      by (apply cidx_uses_kinds_lift_shift; exact Hval).
    rewrite (IHi1 (lift_cidx 0 1 val) (S d) (S c) ltac:(lia)
               (fun Heq => proj2 (proj1 (orb_false_iff _ _) (proj1 (proj1 (orb_false_iff _ _) (Hdeq ltac:(lia))))))
               Hsc2 Hvl),
            (IHi2 (lift_cidx 0 1 val) (S d) (S c) ltac:(lia)
               (fun Heq => proj2 (proj1 (orb_false_iff _ _) (Hdeq ltac:(lia))))
               Hsc3 Hvl).
    reflexivity.
Qed.

Fixpoint cidx_sum_ok {D : JoinDomain} (is_left : bool) (k : nat) (mask : list bool) (i : cidx D) : bool :=
  match i with
  | CIdxVar x => negb (x =? k)
  | CIdxLit _ => true
  | CIdxAdd l r => cidx_sum_ok is_left k mask l && cidx_sum_ok is_left k mask r
  | CIdxProm _ i' => cidx_sum_ok is_left k mask i'
  | CIdxUnbox b | CIdxFst b | CIdxSnd b => negb (b =? k) && negb (nth b mask false)
  | CIdxCase s l r =>
      if s =? k then
        cidx_sum_ok is_left (S k) (true :: mask) (if is_left then l else r)
      else
        negb (nth s mask false) &&
        cidx_sum_ok is_left (S k) (false :: mask) l &&
        cidx_sum_ok is_left (S k) (false :: mask) r
  end.

Fixpoint cty_sum_ok {D : JoinDomain} (is_left : bool) (k : nat) (mask : list bool) (T : cty D) : bool :=
  match T with
  | CNat | CBool | CUniv _ => true
  | CVec elem len => cty_sum_ok is_left k mask elem && cidx_sum_ok is_left k mask len
  | CTVar x | CTUnbox x => negb (x =? k) && negb (nth x mask false)
  | CTProm _ inner | CBox _ inner => cty_sum_ok is_left k mask inner
  | CPi _ _ _ dom cod | CSigma _ _ dom cod =>
      cty_sum_ok is_left k mask dom && cty_sum_ok is_left (S k) (false :: mask) cod
  | CSum l r => cty_sum_ok is_left k mask l && cty_sum_ok is_left k mask r
  | CRecord _ fields =>
      (fix go_fs (fs : list (nat * grade D * cty D)) : bool :=
         match fs with [] => true | (_, _, ft) :: rest => cty_sum_ok is_left k mask ft && go_fs rest end) fields
  | CInd _ indices =>
      (fix go_is (ls : list (cidx D)) : bool :=
         match ls with [] => true | hd :: rest => cidx_sum_ok is_left k mask hd && go_is rest end) indices
  end.

Lemma cidx_uses_kinds_subst_sum_mask : forall (D : JoinDomain) is_left (i : cidx D) k mask val,
  length mask = k ->
  cidx_sum_ok is_left k mask i = true ->
  (forall c, nth c mask false = true -> cidx_uses_kinds true false false false false c val = false) ->
  forall c, nth c mask false = true ->
  cidx_uses_kinds true false false false false c (subst_sum_cidx is_left k val i) = false.
Proof.
  intros D is_left i. induction i; intros k mask val Hlen Hok Hval c Hc; cbn in *; try reflexivity;
    try (apply andb_true_iff in Hok as [Ho1 Ho2];
         rewrite (IHi1 k mask val Hlen Ho1 Hval c Hc), (IHi2 k mask val Hlen Ho2 Hval c Hc); reflexivity).
  - apply IHi with (k := k) (mask := mask); assumption.
  - apply andb_true_iff in Hok as [Hne Hnth].
    assert (Hck : c < k) by (rewrite <- Hlen; destruct (le_lt_dec (length mask) c); [rewrite nth_overflow in Hc; [discriminate | exact l] | exact l]).
    destruct (b <? k) eqn:Elt; [cbn; apply Nat.eqb_neq; intro Heq; subst; rewrite Hc in Hnth; discriminate |].
    destruct (b =? k) eqn:Eb; [discriminate |].
    cbn. apply Nat.eqb_neq. apply Nat.ltb_ge in Elt. apply Nat.eqb_neq in Eb. lia.
  - apply andb_true_iff in Hok as [Hne Hnth].
    assert (Hck : c < k) by (rewrite <- Hlen; destruct (le_lt_dec (length mask) c); [rewrite nth_overflow in Hc; [discriminate | exact l] | exact l]).
    destruct (p <? k) eqn:Elt; [cbn; apply Nat.eqb_neq; intro Heq; subst; rewrite Hc in Hnth; discriminate |].
    destruct (p =? k) eqn:Eb; [discriminate |].
    cbn. apply Nat.eqb_neq. apply Nat.ltb_ge in Elt. apply Nat.eqb_neq in Eb. lia.
  - apply andb_true_iff in Hok as [Hne Hnth].
    assert (Hck : c < k) by (rewrite <- Hlen; destruct (le_lt_dec (length mask) c); [rewrite nth_overflow in Hc; [discriminate | exact l] | exact l]).
    destruct (p <? k) eqn:Elt; [cbn; apply Nat.eqb_neq; intro Heq; subst; rewrite Hc in Hnth; discriminate |].
    destruct (p =? k) eqn:Eb; [discriminate |].
    cbn. apply Nat.eqb_neq. apply Nat.ltb_ge in Elt. apply Nat.eqb_neq in Eb. lia.
  - assert (Hck : c < k) by (rewrite <- Hlen; destruct (le_lt_dec (length mask) c); [rewrite nth_overflow in Hc; [discriminate | exact l] | exact l]).
    assert (Hval' : forall c', nth c' (true :: mask) false = true ->
      cidx_uses_kinds true false false false false c' (lift_cidx 0 1 val) = false).
    { intros [| c'] Hc'; [apply cidx_uses_kinds_lift0 | apply cidx_uses_kinds_lift_shift; apply Hval; exact Hc']. }
    destruct (s =? k) eqn:Es; cbn.
    + assert (Hz : cidx_uses_kinds true false false false false 0
                     (subst_sum_cidx is_left (S k) (lift_cidx 0 1 val) (if is_left then i1 else i2)) = false).
      { destruct is_left;
          [apply (IHi1 (S k) (true :: mask) (lift_cidx 0 1 val) ltac:(cbn; lia) Hok Hval' 0); cbn; reflexivity
          |apply (IHi2 (S k) (true :: mask) (lift_cidx 0 1 val) ltac:(cbn; lia) Hok Hval' 0); cbn; reflexivity]. }
      apply cidx_uses_kinds_subst_cidx_ge; [lia | | | apply Hval; exact Hc].
      * intros <-. exact Hz.
      * destruct is_left;
          [apply (IHi1 (S k) (true :: mask) (lift_cidx 0 1 val) ltac:(cbn; lia) Hok Hval' (S c)); cbn; exact Hc
          |apply (IHi2 (S k) (true :: mask) (lift_cidx 0 1 val) ltac:(cbn; lia) Hok Hval' (S c)); cbn; exact Hc].
    + apply andb_true_iff in Hok as [H12 Ho3]; apply andb_true_iff in H12 as [Hnth Ho2].
      assert (Hvalf : forall c', nth c' (false :: mask) false = true ->
        cidx_uses_kinds true false false false false c' (lift_cidx 0 1 val) = false).
      { intros [| c'] Hc'; [cbn in Hc'; discriminate | apply cidx_uses_kinds_lift_shift; apply Hval; exact Hc']. }
      destruct (s <? k) eqn:Elt;
        [ assert (Hsne : s <> c) by (intro Heq; subst; rewrite Hc in Hnth; discriminate);
          rewrite (proj2 (Nat.eqb_neq s c) Hsne)
        | assert (Hsne : s - 1 <> c) by (apply Nat.ltb_ge in Elt; apply Nat.eqb_neq in Es; lia);
          rewrite (proj2 (Nat.eqb_neq (s - 1) c) Hsne) ];
        [ rewrite (IHi1 (S k) (false :: mask) (lift_cidx 0 1 val) ltac:(cbn; lia) Ho2 Hvalf (S c) ltac:(cbn; exact Hc)),
                  (IHi2 (S k) (false :: mask) (lift_cidx 0 1 val) ltac:(cbn; lia) Ho3 Hvalf (S c) ltac:(cbn; exact Hc));
          reflexivity
        | rewrite (IHi1 (S k) (false :: mask) (lift_cidx 0 1 val) ltac:(cbn; lia) Ho2 Hvalf (S c) ltac:(cbn; exact Hc)),
                  (IHi2 (S k) (false :: mask) (lift_cidx 0 1 val) ltac:(cbn; lia) Ho3 Hvalf (S c) ltac:(cbn; exact Hc));
          reflexivity ].
Qed.

Lemma ren_subst_sum_cidx_gen : forall (D : JoinDomain) is_left (i val : cidx D) k mask r1 r2,
  length mask = k ->
  cidx_sum_ok is_left k mask i = true ->
  (forall c, nth c mask false = true -> cidx_uses_kinds true false false false false c val = false) ->
  (forall x, x < k -> r1 x = r2 x /\ r2 x < k) ->
  r2 k = k ->
  (forall x, x > k -> r2 x > k /\ r1 (x - 1) = r2 x - 1) ->
  ren_cidx r1 (subst_sum_cidx is_left k val i) =
  subst_sum_cidx is_left k (ren_cidx r1 val) (ren_cidx r2 i).
Proof.
  intros D is_left i.
  induction i; intros val k mask r1 r2 Hlen Hok Hval Hlt Heqk Hgt; cbn in *; try reflexivity;
    try (apply andb_true_iff in Hok as [Ho1 Ho2];
         rewrite (IHi1 val k mask r1 r2 Hlen Ho1 Hval Hlt Heqk Hgt),
                 (IHi2 val k mask r1 r2 Hlen Ho2 Hval Hlt Heqk Hgt); reflexivity).
  - destruct (Nat.eq_dec x k) as [-> | Hne]; [rewrite Nat.eqb_refl in Hok; discriminate |].
    destruct (le_lt_dec k x).
    + destruct (Hgt x ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. cbn. f_equal. exact Hr1.
    + destruct (Hlt x ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. cbn. f_equal. exact Hr1.
  - f_equal. apply IHi with (mask := mask); assumption.
  - apply andb_true_iff in Hok as [Hne _].
    destruct (Nat.eq_dec b k) as [-> | Hne']; [rewrite Nat.eqb_refl in Hne; discriminate |].
    destruct (le_lt_dec k b).
    + destruct (Hgt b ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. cbn. f_equal. exact Hr1.
    + destruct (Hlt b ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. cbn. f_equal. exact Hr1.
  - apply andb_true_iff in Hok as [Hne _].
    destruct (Nat.eq_dec p k) as [-> | Hne']; [rewrite Nat.eqb_refl in Hne; discriminate |].
    destruct (le_lt_dec k p).
    + destruct (Hgt p ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. cbn. f_equal. exact Hr1.
    + destruct (Hlt p ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. cbn. f_equal. exact Hr1.
  - apply andb_true_iff in Hok as [Hne _].
    destruct (Nat.eq_dec p k) as [-> | Hne']; [rewrite Nat.eqb_refl in Hne; discriminate |].
    destruct (le_lt_dec k p).
    + destruct (Hgt p ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. cbn. f_equal. exact Hr1.
    + destruct (Hlt p ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. cbn. f_equal. exact Hr1.
  - assert (Hlt' : forall x, x < S k -> ren_shift r1 x = ren_shift r2 x /\ ren_shift r2 x < S k).
    { intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia]. }
    assert (Heqk' : ren_shift r2 (S k) = S k) by (cbn; f_equal; exact Heqk).
    assert (Hgt' : forall x, x > S k -> ren_shift r2 x > S k /\ ren_shift r1 (x - 1) = ren_shift r2 x - 1).
    { intros [| [| y]] Hx'; [lia | lia | destruct (Hgt (S y) ltac:(lia)) as [Hr2 Hr1]; cbn in *; rewrite Nat.sub_0_r in Hr1; split; lia]. }
    destruct (Nat.eq_dec s k) as [-> | Hne].
    + rewrite Nat.eqb_refl, Heqk, Nat.eqb_refl in *.
      assert (Hval' : forall c, nth c (true :: mask) false = true ->
        cidx_uses_kinds true false false false false c (lift_cidx 0 1 val) = false).
      { intros [| c'] Hc'; [apply cidx_uses_kinds_lift0 | apply cidx_uses_kinds_lift_shift; apply Hval; exact Hc']. }
      assert (Hbr :
        cidx_uses_kinds true false false false false 0
          (subst_sum_cidx is_left (S k) (lift_cidx 0 1 val) (if is_left then i1 else i2)) = false).
      { destruct is_left;
          [eapply cidx_uses_kinds_subst_sum_mask with (mask := true :: mask); [cbn; lia | exact Hok | exact Hval' | cbn; reflexivity]
          |eapply cidx_uses_kinds_subst_sum_mask with (mask := true :: mask); [cbn; lia | exact Hok | exact Hval' | cbn; reflexivity]]. }
      rewrite (ren_subst_cidx_gen D _ val 0 r1 (ren_shift r1) Hbr ltac:(intros; lia) eq_refl
                 ltac:(intros [| x'] Hx'; [lia | cbn; split; [lia | rewrite !Nat.sub_0_r; reflexivity]])).
      f_equal.
      destruct is_left.
      * rewrite (IHi1 (lift_cidx 0 1 val) (S k) (true :: mask) (ren_shift r1) (ren_shift r2) ltac:(cbn; lia) Hok Hval' Hlt' Heqk' Hgt').
        rewrite ren_lift0_cidx. reflexivity.
      * rewrite (IHi2 (lift_cidx 0 1 val) (S k) (true :: mask) (ren_shift r1) (ren_shift r2) ltac:(cbn; lia) Hok Hval' Hlt' Heqk' Hgt').
        rewrite ren_lift0_cidx. reflexivity.
    + rewrite (proj2 (Nat.eqb_neq _ _) Hne) in *.
      apply andb_true_iff in Hok as [H12 Ho3]; apply andb_true_iff in H12 as [_ Ho2].
      assert (Hvalf : forall c, nth c (false :: mask) false = true ->
        cidx_uses_kinds true false false false false c (lift_cidx 0 1 val) = false).
      { intros [| c'] Hc'; [cbn in Hc'; discriminate | apply cidx_uses_kinds_lift_shift; apply Hval; exact Hc']. }
      destruct (le_lt_dec k s).
      * destruct (Hgt s ltac:(lia)) as [Hr2gt Hr1].
        rw_nat_bool. cbn.
        f_equal; [exact Hr1 | |].
        -- rewrite (IHi1 (lift_cidx 0 1 val) (S k) (false :: mask) (ren_shift r1) (ren_shift r2) ltac:(cbn; lia) Ho2 Hvalf Hlt' Heqk' Hgt').
           rewrite ren_lift0_cidx. reflexivity.
        -- rewrite (IHi2 (lift_cidx 0 1 val) (S k) (false :: mask) (ren_shift r1) (ren_shift r2) ltac:(cbn; lia) Ho3 Hvalf Hlt' Heqk' Hgt').
           rewrite ren_lift0_cidx. reflexivity.
      * destruct (Hlt s ltac:(lia)) as [Hr1 Hr2lt].
        rw_nat_bool. cbn.
        f_equal; [exact Hr1 | |].
        -- rewrite (IHi1 (lift_cidx 0 1 val) (S k) (false :: mask) (ren_shift r1) (ren_shift r2) ltac:(cbn; lia) Ho2 Hvalf Hlt' Heqk' Hgt').
           rewrite ren_lift0_cidx. reflexivity.
        -- rewrite (IHi2 (lift_cidx 0 1 val) (S k) (false :: mask) (ren_shift r1) (ren_shift r2) ltac:(cbn; lia) Ho3 Hvalf Hlt' Heqk' Hgt').
           rewrite ren_lift0_cidx. reflexivity.
Qed.

Lemma ren_subst_sum_cty_gen : forall (D : JoinDomain) is_left (T : cty D) (val : cidx D) k mask r1 r2,
  length mask = k ->
  cty_sum_ok is_left k mask T = true ->
  (forall c, nth c mask false = true -> cidx_uses_kinds true false false false false c val = false) ->
  (forall x, x < k -> r1 x = r2 x /\ r2 x < k) ->
  r2 k = k ->
  (forall x, x > k -> r2 x > k /\ r1 (x - 1) = r2 x - 1) ->
  ren_cty r1 (subst_sum_cty is_left k val T) =
  subst_sum_cty is_left k (ren_cidx r1 val) (ren_cty r2 T).
Proof.
  intros D is_left T.
  induction T using cty_ind_nested; intros val k mask r1 r2 Hlen Hok Hval Hlt Heqk Hgt; cbn in *; try reflexivity;
    try (apply andb_true_iff in Hok as [Ho1 Ho2]; f_equal; [apply (IHT1 _ _ mask); assumption | apply (IHT2 _ _ mask); assumption]).
  - apply andb_true_iff in Hok as [Ho1 Ho2].
    rewrite (IHT _ _ mask _ _ Hlen Ho1 Hval Hlt Heqk Hgt),
            (ren_subst_sum_cidx_gen D is_left len val k mask r1 r2 Hlen Ho2 Hval Hlt Heqk Hgt).
    reflexivity.
  - apply andb_true_iff in Hok as [Hne _].
    destruct (Nat.eq_dec x k) as [-> | Hne']; [rewrite Nat.eqb_refl in Hne; discriminate |].
    destruct (le_lt_dec k x).
    + destruct (Hgt x ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. cbn. f_equal. exact Hr1.
    + destruct (Hlt x ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. cbn. f_equal. exact Hr1.
  - f_equal. apply (IHT _ _ mask); assumption.
  - apply andb_true_iff in Hok as [Hne _].
    destruct (Nat.eq_dec b k) as [-> | Hne']; [rewrite Nat.eqb_refl in Hne; discriminate |].
    destruct (le_lt_dec k b).
    + destruct (Hgt b ltac:(lia)) as [Hr2gt Hr1]. rw_nat_bool. cbn. f_equal. exact Hr1.
    + destruct (Hlt b ltac:(lia)) as [Hr1 Hr2lt]. rw_nat_bool. cbn. f_equal. exact Hr1.
  - apply andb_true_iff in Hok as [Ho1 Ho2].
    f_equal; [apply (IHT1 _ _ mask); assumption |].
    assert (Hvalf : forall c, nth c (false :: mask) false = true ->
      cidx_uses_kinds true false false false false c (lift_cidx 0 1 val) = false).
    { intros [| c'] Hc'; [cbn in Hc'; discriminate | apply cidx_uses_kinds_lift_shift; apply Hval; exact Hc']. }
    rewrite (IHT2 (lift_cidx 0 1 val) (S k) (false :: mask) (ren_shift r1) (ren_shift r2));
      [rewrite ren_lift0_cidx; reflexivity | cbn; lia | exact Ho2 | exact Hvalf | | cbn; f_equal; exact Heqk |].
    + intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
    + intros [| [| y]] Hx'; [lia | lia | destruct (Hgt (S y) ltac:(lia)) as [Hr2 Hr1]; cbn in *; rewrite Nat.sub_0_r in Hr1; split; lia].
  - apply andb_true_iff in Hok as [Ho1 Ho2].
    f_equal; [apply (IHT1 _ _ mask); assumption |].
    assert (Hvalf : forall c, nth c (false :: mask) false = true ->
      cidx_uses_kinds true false false false false c (lift_cidx 0 1 val) = false).
    { intros [| c'] Hc'; [cbn in Hc'; discriminate | apply cidx_uses_kinds_lift_shift; apply Hval; exact Hc']. }
    rewrite (IHT2 (lift_cidx 0 1 val) (S k) (false :: mask) (ren_shift r1) (ren_shift r2));
      [rewrite ren_lift0_cidx; reflexivity | cbn; lia | exact Ho2 | exact Hvalf | | cbn; f_equal; exact Heqk |].
    + intros [| x'] Hx'; [cbn; split; lia | destruct (Hlt x' ltac:(lia)); cbn; split; lia].
    + intros [| [| y]] Hx'; [lia | lia | destruct (Hgt (S y) ltac:(lia)) as [Hr2 Hr1]; cbn in *; rewrite Nat.sub_0_r in Hr1; split; lia].
  - f_equal. apply (IHT _ _ mask); assumption.
  - f_equal. induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply andb_true_iff in Hok as [Ho1 Ho2].
    rewrite (H2 _ _ mask _ _ eq_refl Ho1 Hval Hlt Heqk Hgt), (IHf H3 Ho2). reflexivity.
  - f_equal. induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply andb_true_iff in Hok as [Ho1 Ho2].
    rewrite (ren_subst_sum_cidx_gen D is_left idx val k mask r1 r2 Hlen Ho1 Hval Hlt Heqk Hgt), (IH Ho2). reflexivity.
Qed.

Definition sum_mask_env {D : JoinDomain} (is_left : bool) (env : cenv D) (k : nat) (mask : list bool) : Prop :=
  length mask = k /\
  (exists ek A B, clookup env k = Some ek /\
    cty_alpha_eq (ren_cty (plus (S k)) (cannotation ek)) (CSum A B) /\
    (if is_left then cty_alpha_eq A CNat else cty_alpha_eq B CNat)) /\
  (forall c, nth c mask false = true ->
    exists ec, clookup env c = Some ec /\ cty_alpha_eq (cannotation ec) CNat).

Lemma sum_mask_env_cons_false : forall (D : JoinDomain) is_left (env : cenv D) k mask hd,
  sum_mask_env is_left env k mask ->
  sum_mask_env is_left (hd :: env) (S k) (false :: mask).
Proof.
  intros D is_left env k mask hd [Hlen [[ek [A [B [Hlk [Hsum Hnat]]]]] Hmask]].
  split; [cbn; lia | split].
  - exists ek, (ren_cty (plus 1) A), (ren_cty (plus 1) B).
    repeat split; [exact Hlk | |].
    + unfold cty_alpha_eq in *.
      replace (ren_cty (plus (S (S k))) (cannotation ek))
         with (ren_cty (plus 1) (ren_cty (plus (S k)) (cannotation ek)))
        by (rewrite ren_cty_comp; apply ren_cty_ext; intro y; lia).
      rewrite erase_hints_ren, Hsum. cbn. rewrite <- !erase_hints_ren. reflexivity.
    + destruct is_left; unfold cty_alpha_eq in *; rewrite erase_hints_ren, Hnat; reflexivity.
  - intros [| c'] Hc'; [cbn in Hc'; discriminate | apply Hmask; exact Hc'].
Qed.

Lemma sum_mask_env_cons_true : forall (D : JoinDomain) is_left (env : cenv D) k mask x A' u',
  sum_mask_env is_left env k mask ->
  (forall ek A B, clookup env k = Some ek ->
    cty_alpha_eq (ren_cty (plus (S k)) (cannotation ek)) (CSum A B) ->
    (if is_left then cty_alpha_eq A' A else cty_alpha_eq A' B)) ->
  sum_mask_env is_left ({| cbinder := x; cannotation := A'; ctype_uses := u' |} :: env) (S k) (true :: mask).
Proof.
  intros D is_left env k mask x A' u' [Hlen [[ek [A [B [Hlk [Hsum Hnat]]]]] Hmask]] Hbr.
  split; [cbn; lia | split].
  - exists ek, (ren_cty (plus 1) A), (ren_cty (plus 1) B).
    repeat split; [exact Hlk | |].
    + unfold cty_alpha_eq in *.
      replace (ren_cty (plus (S (S k))) (cannotation ek))
         with (ren_cty (plus 1) (ren_cty (plus (S k)) (cannotation ek)))
        by (rewrite ren_cty_comp; apply ren_cty_ext; intro y; lia).
      rewrite erase_hints_ren, Hsum. cbn. rewrite <- !erase_hints_ren. reflexivity.
    + destruct is_left; unfold cty_alpha_eq in *; rewrite erase_hints_ren, Hnat; reflexivity.
  - intros [| c'] Hc'.
    + exists {| cbinder := x; cannotation := A'; ctype_uses := u' |}. split; [reflexivity |].
      specialize (Hbr ek A B Hlk Hsum).
      destruct is_left; unfold cty_alpha_eq in *; cbn in *; rewrite Hbr; exact Hnat.
    + apply Hmask; exact Hc'.
Qed.

Lemma cidx_demand_sum_ok : forall (D : JoinDomain) (env : cenv D) i d,
  CIdxDemand env i d ->
  forall is_left k mask,
    sum_mask_env is_left env k mask ->
    cidx_sum_ok is_left k mask i = true.
Proof.
  intros D env i d H.
  induction H; intros is_left k mask Henv; cbn; try reflexivity;
    try (rewrite (IHCIdxDemand1 is_left k mask Henv), (IHCIdxDemand2 is_left k mask Henv); reflexivity);
    try (apply IHCIdxDemand; exact Henv).
  - destruct (Nat.eq_dec x k) as [-> | Hne]; [| rewrite (proj2 (Nat.eqb_neq _ _) Hne); reflexivity].
    destruct Henv as [_ [[ek [A [B [Hlk [Hsum _]]]]] _]].
    rewrite H in Hlk; inversion Hlk; subst.
    unfold cty_alpha_eq in H0, Hsum. rewrite erase_hints_ren, H0 in Hsum. discriminate.
  - destruct Henv as [_ [[ek [A [B [Hlk [Hsum _]]]]] Hmask]].
    assert (Hne : b <> k).
    { intro Heq; subst. rewrite H in Hlk; inversion Hlk; subst.
      unfold cty_alpha_eq in H0, Hsum. rewrite erase_hints_ren, H0 in Hsum. discriminate. }
    assert (Hnth : nth b mask false = false).
    { destruct (nth b mask false) eqn:Eb; [| reflexivity].
      destruct (Hmask b Eb) as [ec [Hlkc Hnatc]]. rewrite H in Hlkc; inversion Hlkc; subst.
      unfold cty_alpha_eq in H0, Hnatc. rewrite H0 in Hnatc. discriminate. }
    rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hnth. reflexivity.
  - destruct Henv as [_ [[ek [A [B [Hlk [Hsum _]]]]] Hmask]].
    assert (Hne : p <> k).
    { intro Heq; subst. rewrite H in Hlk; inversion Hlk; subst.
      unfold cty_alpha_eq in H0, Hsum. rewrite erase_hints_ren, H0 in Hsum. discriminate. }
    assert (Hnth : nth p mask false = false).
    { destruct (nth p mask false) eqn:Eb; [| reflexivity].
      destruct (Hmask p Eb) as [ec [Hlkc Hnatc]]. rewrite H in Hlkc; inversion Hlkc; subst.
      unfold cty_alpha_eq in H0, Hnatc. rewrite H0 in Hnatc. discriminate. }
    rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hnth. reflexivity.
  - destruct Henv as [_ [[ek [A [B [Hlk [Hsum _]]]]] Hmask]].
    assert (Hne : p <> k).
    { intro Heq; subst. rewrite H in Hlk; inversion Hlk; subst.
      unfold cty_alpha_eq in H0, Hsum. rewrite erase_hints_ren, H0 in Hsum. discriminate. }
    assert (Hnth : nth p mask false = false).
    { destruct (nth p mask false) eqn:Eb; [| reflexivity].
      destruct (Hmask p Eb) as [ec [Hlkc Hnatc]]. rewrite H in Hlkc; inversion Hlkc; subst.
      unfold cty_alpha_eq in H0, Hnatc. rewrite H0 in Hnatc. discriminate. }
    rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hnth. reflexivity.
  - destruct (Nat.eq_dec s k) as [-> | Hne].
    + rewrite Nat.eqb_refl.
      destruct is_left.
      * eapply IHCIdxDemand1. apply sum_mask_env_cons_true; [exact Henv |].
        intros ek A0 B0 Hlk Hsum. rewrite H in Hlk; inversion Hlk; subst.
        unfold cty_alpha_eq in H0, Hsum. rewrite H0 in Hsum. inversion Hsum; assumption.
      * eapply IHCIdxDemand2. apply sum_mask_env_cons_true; [exact Henv |].
        intros ek A0 B0 Hlk Hsum. rewrite H in Hlk; inversion Hlk; subst.
        unfold cty_alpha_eq in H0, Hsum. rewrite H0 in Hsum. inversion Hsum; assumption.
    + rewrite (proj2 (Nat.eqb_neq _ _) Hne).
      pose proof Henv as [_ [_ Hmask]].
      assert (Hnth : nth s mask false = false).
      { destruct (nth s mask false) eqn:Eb; [| reflexivity].
        destruct (Hmask s Eb) as [ec [Hlkc Hnatc]]. rewrite H in Hlkc; inversion Hlkc; subst.
        unfold cty_alpha_eq in H0, Hnatc. rewrite erase_hints_ren, Hnatc in H0. discriminate. }
      rewrite Hnth.
      rewrite (IHCIdxDemand1 is_left (S k) (false :: mask) (sum_mask_env_cons_false _ _ _ _ _ _ Henv)),
              (IHCIdxDemand2 is_left (S k) (false :: mask) (sum_mask_env_cons_false _ _ _ _ _ _ Henv)).
      reflexivity.
Qed.

Lemma ctype_demand_sum_ok : forall (D : JoinDomain) (env : cenv D) T d,
  CTypeDemand env T d ->
  forall is_left k mask,
    sum_mask_env is_left env k mask ->
    cty_sum_ok is_left k mask T = true.
Proof.
  intros D env T d H.
  induction H using CTypeDemand_ind_mut with
    (P := fun env T d _ => forall is_left k mask, sum_mask_env is_left env k mask -> cty_sum_ok is_left k mask T = true)
    (P0 := fun env fs df _ => forall is_left k mask, sum_mask_env is_left env k mask ->
             (fix go_fs (fs0 : list (nat * grade D * cty D)) : bool :=
                match fs0 with [] => true | (_, _, ft) :: rest => cty_sum_ok is_left k mask ft && go_fs rest end) fs = true)
    (P1 := fun env ls dl _ => forall is_left k mask, sum_mask_env is_left env k mask ->
             (fix go_is (ls0 : list (cidx D)) : bool :=
                match ls0 with [] => true | hd :: rest => cidx_sum_ok is_left k mask hd && go_is rest end) ls = true);
    intros is_left k mask Henv; cbn; try reflexivity.
  - rewrite (IHCTypeDemand is_left k mask Henv).
    match goal with
    | Hc : CIdxDemand _ _ _ |- _ => rewrite (cidx_demand_sum_ok D _ _ _ Hc is_left k mask Henv)
    end. reflexivity.
  - destruct Henv as [_ [[ek [A [B [Hlk [Hsum _]]]]] Hmask]].
    match goal with
    | Hlkx : clookup _ x = Some _, Ha : cty_alpha_eq (cannotation _) (CUniv _) |- _ =>
        assert (Hne : x <> k) by (intro Heq; subst; rewrite Hlkx in Hlk; inversion Hlk; subst; unfold cty_alpha_eq in Ha, Hsum; rewrite erase_hints_ren, Ha in Hsum; discriminate);
        assert (Hnth : nth x mask false = false) by (destruct (nth x mask false) eqn:Eb; [destruct (Hmask x Eb) as [ec [Hlkc Hnatc]]; rewrite Hlkx in Hlkc; inversion Hlkc; subst; unfold cty_alpha_eq in Ha, Hnatc; rewrite Ha in Hnatc; discriminate | reflexivity]);
        rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hnth; reflexivity
    end.
  - apply (IHCTypeDemand is_left k mask Henv).
  - destruct Henv as [_ [[ek [A [B [Hlk [Hsum _]]]]] Hmask]].
    match goal with
    | Hlkb : clookup _ b = Some _, Ha : cty_alpha_eq (cannotation _) (CBox _ (CUniv _)) |- _ =>
        assert (Hne : b <> k) by (intro Heq; subst; rewrite Hlkb in Hlk; inversion Hlk; subst; unfold cty_alpha_eq in Ha, Hsum; rewrite erase_hints_ren, Ha in Hsum; discriminate);
        assert (Hnth : nth b mask false = false) by (destruct (nth b mask false) eqn:Eb; [destruct (Hmask b Eb) as [ec [Hlkc Hnatc]]; rewrite Hlkb in Hlkc; inversion Hlkc; subst; unfold cty_alpha_eq in Ha, Hnatc; rewrite Ha in Hnatc; discriminate | reflexivity]);
        rewrite (proj2 (Nat.eqb_neq _ _) Hne), Hnth; reflexivity
    end.
  - rewrite (IHCTypeDemand1 is_left k mask Henv),
            (IHCTypeDemand2 is_left (S k) (false :: mask) (sum_mask_env_cons_false _ _ _ _ _ _ Henv)). reflexivity.
  - rewrite (IHCTypeDemand1 is_left k mask Henv),
            (IHCTypeDemand2 is_left (S k) (false :: mask) (sum_mask_env_cons_false _ _ _ _ _ _ Henv)). reflexivity.
  - apply (IHCTypeDemand is_left k mask Henv).
  - rewrite (IHCTypeDemand1 is_left k mask Henv), (IHCTypeDemand2 is_left k mask Henv). reflexivity.
  - apply (IHCTypeDemand is_left k mask Henv).
  - apply (IHCTypeDemand is_left k mask Henv).
  - rewrite (IHCTypeDemand is_left k mask Henv), (IHCTypeDemand0 is_left k mask Henv). reflexivity.
  - match goal with
    | Hc : CIdxDemand _ _ _ |- _ => rewrite (cidx_demand_sum_ok D _ _ _ Hc is_left k mask Henv)
    end.
    rewrite (IHCTypeDemand is_left k mask Henv). reflexivity.
Qed.

Lemma cty_uses_var_implies_sum_ok : forall (D : JoinDomain) is_left (T : cty D) k mask,
  Forall (eq false) mask ->
  cty_uses_var k T = false ->
  cty_sum_ok is_left k mask T = true.
Proof.
  intros D is_left T.
  assert (Hcidx : forall (i : cidx D) k mask,
    Forall (eq false) mask -> cidx_uses_var k i = false -> cidx_sum_ok is_left k mask i = true).
  { induction i; intros k mask Hfa Hu; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hu as [Hu1 Hu2]; rewrite (IHi1 k mask Hfa Hu1), (IHi2 k mask Hfa Hu2); reflexivity);
      try (apply IHi; assumption).
    - rewrite Hu; reflexivity.
    - assert (Hnth : nth b mask false = false) by (destruct (le_lt_dec (length mask) b); [apply nth_overflow; lia | rewrite Forall_forall in Hfa; symmetry; apply Hfa, nth_In; exact l]).
      rewrite Hu, Hnth; reflexivity.
    - assert (Hnth : nth p mask false = false) by (destruct (le_lt_dec (length mask) p); [apply nth_overflow; lia | rewrite Forall_forall in Hfa; symmetry; apply Hfa, nth_In; exact l]).
      rewrite Hu, Hnth; reflexivity.
    - assert (Hnth : nth p mask false = false) by (destruct (le_lt_dec (length mask) p); [apply nth_overflow; lia | rewrite Forall_forall in Hfa; symmetry; apply Hfa, nth_In; exact l]).
      rewrite Hu, Hnth; reflexivity.
    - apply orb_false_iff in Hu as [H12 Hu3]; apply orb_false_iff in H12 as [Hu1 Hu2].
      rewrite Hu1.
      assert (Hnth : nth s mask false = false) by (destruct (le_lt_dec (length mask) s); [apply nth_overflow; lia | rewrite Forall_forall in Hfa; symmetry; apply Hfa, nth_In; exact l]).
      rewrite Hnth. cbn.
      rewrite (IHi1 (S k) (false :: mask) (Forall_cons _ eq_refl Hfa) Hu2),
              (IHi2 (S k) (false :: mask) (Forall_cons _ eq_refl Hfa) Hu3). reflexivity. }
  induction T using cty_ind_nested; intros k mask Hfa Hu; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hu as [Hu1 Hu2]; rewrite (IHT1 k mask Hfa Hu1), (IHT2 k mask Hfa Hu2); reflexivity).
  - apply orb_false_iff in Hu as [Hu1 Hu2].
    rewrite (IHT k mask Hfa Hu1), (Hcidx len k mask Hfa Hu2). reflexivity.
  - assert (Hnth : nth x mask false = false) by (destruct (le_lt_dec (length mask) x); [apply nth_overflow; lia | rewrite Forall_forall in Hfa; symmetry; apply Hfa, nth_In; exact l]).
    rewrite Hu, Hnth; reflexivity.
  - apply IHT; assumption.
  - assert (Hnth : nth b mask false = false) by (destruct (le_lt_dec (length mask) b); [apply nth_overflow; lia | rewrite Forall_forall in Hfa; symmetry; apply Hfa, nth_In; exact l]).
    rewrite Hu, Hnth; reflexivity.
  - apply orb_false_iff in Hu as [Hu1 Hu2].
    rewrite (IHT1 k mask Hfa Hu1), (IHT2 (S k) (false :: mask) (Forall_cons _ eq_refl Hfa) Hu2). reflexivity.
  - apply orb_false_iff in Hu as [Hu1 Hu2].
    rewrite (IHT1 k mask Hfa Hu1), (IHT2 (S k) (false :: mask) (Forall_cons _ eq_refl Hfa) Hu2). reflexivity.
  - apply IHT; assumption.
  - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Hu as [Hu1 Hu2].
    rewrite (H2 k mask Hfa Hu1), (IHf H3 Hu2). reflexivity.
  - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Hu as [Hu1 Hu2].
    rewrite (Hcidx idx k mask Hfa Hu1), (IH Hu2). reflexivity.
Qed.

Lemma ren_spec_sum_subj : forall (D : JoinDomain) (scrut : cterm D) (mot : cty D) rho,
  (match scrut with
   | CInl _ v =>
       match term_as_cidx v with
       | Some _ => cty_sum_ok true 0 [] mot = true
       | None => cty_uses_var 0 mot = false
       end
   | CInr _ v =>
       match term_as_cidx v with
       | Some _ => cty_sum_ok false 0 [] mot = true
       | None => cty_uses_var 0 mot = false
       end
   | CVar _ => True
   | _ => cty_uses_var 0 mot = false
   end) ->
  ren_cty rho (spec_sum_subj_cty scrut mot) =
  spec_sum_subj_cty (ren_cterm rho scrut) (ren_cty (ren_shift rho) mot).
Proof.
  intros D scrut mot rho Huse.
  destruct scrut; cbn in *; try (apply ren_unshift_cty; exact Huse).
  - apply ren_subst_var_in_cty.
  - destruct scrut; cbn in *; try (apply ren_unshift_cty; exact Huse);
      (eapply ren_subst_sum_cty_gen with (mask := []);
        [reflexivity | exact Huse | intros c Hc; destruct c; discriminate | intros; lia | reflexivity |
         intros [| x'] Hx'; [lia | cbn; split; [lia | rewrite !Nat.sub_0_r; reflexivity]]]).
  - destruct scrut; cbn in *; try (apply ren_unshift_cty; exact Huse);
      (eapply ren_subst_sum_cty_gen with (mask := []);
        [reflexivity | exact Huse | intros c Hc; destruct c; discriminate | intros; lia | reflexivity |
         intros [| x'] Hx'; [lia | cbn; split; [lia | rewrite !Nat.sub_0_r; reflexivity]]]).
Qed.

Lemma ren_shift_lift_2 : forall k y,
  ren_shift (ren_lift (S k) 2) y = ren_lift (S (S k)) 2 y.
Proof.
  intros k [| y]; unfold ren_lift; cbn; [reflexivity |].
  destruct (y <? S k) eqn:E1; destruct (y <=? k) eqn:E2;
    [ reflexivity
    | apply Nat.ltb_lt in E1; apply Nat.leb_gt in E2; lia
    | apply Nat.ltb_ge in E1; apply Nat.leb_le in E2; lia
    | reflexivity ].
Qed.

Lemma cty_uses_kinds_ren_lift1 : forall (D : JoinDomain) (T : cty D) k,
  cty_uses_kinds true false false false false false false k T = false ->
  cty_uses_kinds true false false false false false false k (ren_cty (ren_lift (S k) 2) T) = false.
Proof.
  intros D T.
  assert (Hcidx : forall (i : cidx D) k,
    cidx_uses_kinds true false false false false k i = false ->
    cidx_uses_kinds true false false false false k (ren_cidx (ren_lift (S k) 2) i) = false).
  { induction i; intros k Hu; cbn in *; try reflexivity;
      try (apply orb_false_iff in Hu as [Hu1 Hu2]; rewrite (IHi1 k Hu1), (IHi2 k Hu2); reflexivity);
      try (apply IHi; exact Hu).
    - unfold ren_lift; destruct (Nat.ltb_spec b (S k)); apply Nat.eqb_neq; apply Nat.eqb_neq in Hu; lia.
    - unfold ren_lift; destruct (Nat.ltb_spec p (S k)); apply Nat.eqb_neq; apply Nat.eqb_neq in Hu; lia.
    - unfold ren_lift; destruct (Nat.ltb_spec p (S k)); apply Nat.eqb_neq; apply Nat.eqb_neq in Hu; lia.
    - apply orb_false_iff in Hu as [H12 Hu3]; apply orb_false_iff in H12 as [Hu1 Hu2].
      assert (Hs : (ren_lift (S k) 2 s =? k) = false) by (unfold ren_lift; destruct (Nat.ltb_spec s (S k)); apply Nat.eqb_neq; apply Nat.eqb_neq in Hu1; lia).
      rewrite Hs.
      replace (ren_cidx (ren_shift (ren_lift (S k) 2)) i1) with (ren_cidx (ren_lift (S (S k)) 2) i1)
        by (symmetry; apply ren_cidx_ext; apply ren_shift_lift_2).
      replace (ren_cidx (ren_shift (ren_lift (S k) 2)) i2) with (ren_cidx (ren_lift (S (S k)) 2) i2)
        by (symmetry; apply ren_cidx_ext; apply ren_shift_lift_2).
      rewrite (IHi1 (S k) Hu2), (IHi2 (S k) Hu3). reflexivity. }
  induction T using cty_ind_nested; intros k Hu; cbn in *; try reflexivity;
    try (apply orb_false_iff in Hu as [Hu1 Hu2]; rewrite (IHT1 k Hu1), (IHT2 k Hu2); reflexivity).
  - apply orb_false_iff in Hu as [Hu1 Hu2].
    rewrite (IHT k Hu1), (Hcidx len k Hu2). reflexivity.
  - unfold ren_lift; destruct (Nat.ltb_spec x (S k)); apply Nat.eqb_neq; apply Nat.eqb_neq in Hu; lia.
  - apply IHT; exact Hu.
  - unfold ren_lift; destruct (Nat.ltb_spec b (S k)); apply Nat.eqb_neq; apply Nat.eqb_neq in Hu; lia.
  - apply orb_false_iff in Hu as [Hu1 Hu2].
    rewrite (IHT1 k Hu1).
    replace (ren_cty (ren_shift (ren_lift (S k) 2)) T2) with (ren_cty (ren_lift (S (S k)) 2) T2)
      by (symmetry; apply ren_cty_ext; apply ren_shift_lift_2).
    rewrite (IHT2 (S k) Hu2). reflexivity.
  - apply orb_false_iff in Hu as [Hu1 Hu2].
    rewrite (IHT1 k Hu1).
    replace (ren_cty (ren_shift (ren_lift (S k) 2)) T2) with (ren_cty (ren_lift (S (S k)) 2) T2)
      by (symmetry; apply ren_cty_ext; apply ren_shift_lift_2).
    rewrite (IHT2 (S k) Hu2). reflexivity.
  - apply IHT; exact Hu.
  - induction fields as [| [[fn fg] ft] rest IHf]; cbn in *; [reflexivity |].
    inversion H; subst; cbn in H2. apply orb_false_iff in Hu as [Hu1 Hu2].
    rewrite (H2 k Hu1), (IHf H3 Hu2). reflexivity.
  - induction indices as [| idx rest IH]; cbn in *; [reflexivity |].
    apply orb_false_iff in Hu as [Hu1 Hu2].
    rewrite (Hcidx idx k Hu1), (IH Hu2). reflexivity.
Qed.

Lemma ren_spec_fix_step : forall (D : JoinDomain) (mot : cty D) rho,
  cty_uses_kinds true false false false false false false 0 mot = false ->
  ren_cty (ren_shift (ren_shift rho)) (spec_fix_step_cty mot) =
  spec_fix_step_cty (ren_cty (ren_shift rho) mot).
Proof.
  intros D mot rho Hu.
  unfold spec_fix_step_cty.
  rewrite ren_subst_cidx_in_cty_0 by (apply cty_uses_kinds_ren_lift1; exact Hu).
  cbn. rewrite !ren_cty_comp.
  f_equal. apply ren_cty_ext. intros [| y]; unfold ren_lift; cbn; [reflexivity | replace (y + 2) with (S (S y)) by lia; cbn; lia].
Qed.

Lemma ren_spec_fix_subj : forall (D : JoinDomain) (scrut : cterm D) (mot : cty D) rho,
  (match term_as_cidx scrut with
   | Some _ => cty_uses_kinds true false false false false false false 0 mot = false
   | None => cty_uses_var 0 mot = false
   end) ->
  ren_cty rho (spec_fix_subj_cty scrut mot) =
  spec_fix_subj_cty (ren_cterm rho scrut) (ren_cty (ren_shift rho) mot).
Proof.
  intros D scrut mot rho Huse.
  unfold spec_fix_subj_cty.
  destruct scrut; cbn in *; try (apply ren_unshift_cty; exact Huse);
    apply ren_subst_cidx_in_cty_0; exact Huse.
Qed.



(* Renaming Specifications & Context Relations *)

Record RenSpec (D : JoinDomain) (rho : nat -> nat) (Tvec : list (grade D) -> list (grade D)) (n1 n2 : nat) : Prop := {
  rs_zero : Tvec (vec_zero n1) = vec_zero n2;
  rs_single : forall x q, x < n1 -> Tvec (vec_single n1 x q) = vec_single n2 (rho x) q;
  rs_add : forall u v, length u = n1 -> length v = n1 -> Tvec (vec_add u v) = vec_add (Tvec u) (Tvec v);
  rs_scale : forall q u, length u = n1 -> Tvec (vec_scale q u) = vec_scale q (Tvec u);
  rs_join : forall j u v, grade_join D = Some j -> length u = n1 -> length v = n1 -> Tvec (vec_join j u v) = vec_join j (Tvec u) (Tvec v);
  rs_allows : forall u v, length u = n1 -> length v = n1 -> vec_allows u v -> vec_allows (Tvec u) (Tvec v);
  rs_len : forall u, length u = n1 -> length (Tvec u) = n2;
  rs_nth : forall u i, length u = n1 -> i < n1 -> nth_grade (Tvec u) (rho i) = nth_grade u i;
  rs_is_zero : forall u, length u = n1 -> vec_is_zero u = true -> vec_is_zero (Tvec u) = true
}.

Definition Tvec_cons {D : JoinDomain} (Tvec : list (grade D) -> list (grade D)) (u : list (grade D)) : list (grade D) :=
  match u with
  | a :: rest => a :: Tvec rest
  | [] => []
  end.

Lemma RenSpec_cons : forall (D : JoinDomain) rho (Tvec : list (grade D) -> list (grade D)) n1 n2,
  RenSpec D rho Tvec n1 n2 ->
  RenSpec D (ren_shift rho) (Tvec_cons Tvec) (S n1) (S n2).
Proof.
  intros D rho Tvec n1 n2 RS. constructor.
  - unfold Tvec_cons. change (vec_zero (S n1)) with (@zero D :: vec_zero n1).
    change (vec_zero (S n2)) with (@zero D :: vec_zero n2).
    cbn. rewrite (rs_zero D _ _ _ _ RS). reflexivity.
  - intros [| x] q Hlt; cbn.
    + unfold Tvec_cons. change (repeat (@zero D) n1) with (vec_zero n1). change (repeat (@zero D) n2) with (vec_zero n2).
      cbn. rewrite (rs_zero D _ _ _ _ RS). reflexivity.
    + rewrite (rs_single D _ _ _ _ RS); [reflexivity | lia].
  - intros [| a u] [| b v] Hu Hv; cbn in *; try lia; f_equal.
    apply (rs_add D _ _ _ _ RS); lia.
  - intros q [| a u] Hu; cbn in *; try lia; f_equal.
    apply (rs_scale D _ _ _ _ RS); lia.
  - intros j [| a u] [| b v] Hj Hu Hv; cbn in *; try lia; f_equal.
    apply (rs_join D _ _ _ _ RS); [exact Hj | lia | lia].
  - intros [| a u] [| b v] Hu Hv Hal; cbn in *; try lia; inversion Hal; subst; constructor;
      [assumption | apply (rs_allows D _ _ _ _ RS); [lia | lia | assumption]].
  - intros [| a u] Hu; cbn in *; try lia; f_equal.
    apply (rs_len D _ _ _ _ RS); lia.
  - intros [| a u] [| i] Hu Hlt; unfold nth_grade in *; cbn in *; try lia; [reflexivity |].
    apply (rs_nth D _ _ _ _ RS); lia.
  - intros [| a u] Hu Hz; cbn in *; try lia.
    unfold vec_is_zero in Hz; cbn in Hz; apply andb_true_iff in Hz as [Ha Hu'].
    unfold vec_is_zero; cbn. rewrite Ha.
    change (forallb (grade_eqb (@zero D)) (Tvec u)) with (vec_is_zero (Tvec u)).
    exact (rs_is_zero D _ _ _ _ RS u ltac:(lia) Hu').
Qed.

Lemma ren_cty_eq_CNat : forall (D : JoinDomain) f (A : cty D),
  cty_alpha_eq (ren_cty f A) CNat -> cty_alpha_eq A CNat.
Proof.
  intros D f A H. unfold cty_alpha_eq in *. rewrite erase_hints_ren in H.
  destruct A; cbn in H; try discriminate; reflexivity.
Qed.

Lemma ren_cty_eq_CUniv : forall (D : JoinDomain) f (A : cty D) lvl,
  cty_alpha_eq (ren_cty f A) (CUniv lvl) -> cty_alpha_eq A (CUniv lvl).
Proof.
  intros D f A lvl H. unfold cty_alpha_eq in *. rewrite erase_hints_ren in H.
  destruct A; cbn in H; try discriminate; exact H.
Qed.

Lemma ren_cty_eq_CBox_Univ : forall (D : JoinDomain) f (A : cty D) q lvl,
  cty_alpha_eq (ren_cty f A) (CBox q (CUniv lvl)) -> cty_alpha_eq A (CBox q (CUniv lvl)).
Proof.
  intros D f A q lvl H. unfold cty_alpha_eq in *. rewrite erase_hints_ren in H.
  destruct A; cbn in H; try discriminate.
  destruct A; cbn in H; try discriminate; exact H.
Qed.

Lemma ren_cty_eq_CBox_Nat : forall (D : JoinDomain) f (A : cty D) q,
  cty_alpha_eq (ren_cty f A) (CBox q CNat) -> cty_alpha_eq A (CBox q CNat).
Proof.
  intros D f A q H. unfold cty_alpha_eq in *. rewrite erase_hints_ren in H.
  destruct A; cbn in H; try discriminate.
  destruct A; cbn in H; try discriminate; exact H.
Qed.

Lemma ren_cty_eq_CSigma_FstNat : forall (D : JoinDomain) f (A : cty D) z r snd_ty,
  cty_alpha_eq (ren_cty f A) (CSigma z r CNat snd_ty) ->
  exists z' snd_ty', cty_alpha_eq A (CSigma z' r CNat snd_ty').
Proof.
  intros D f A z r snd_ty H. unfold cty_alpha_eq in *. rewrite erase_hints_ren in H.
  destruct A; cbn in H; try discriminate.
  destruct A1; cbn in H; try discriminate.
  inversion H; subst. exists 0, A2. reflexivity.
Qed.

Lemma ren_cty_eq_CSigma_SndNat : forall (D : JoinDomain) f (A : cty D) z r fst_ty,
  cty_alpha_eq (ren_cty f A) (CSigma z r fst_ty CNat) ->
  exists z' fst_ty', cty_alpha_eq A (CSigma z' r fst_ty' CNat).
Proof.
  intros D f A z r fst_ty H. unfold cty_alpha_eq in *. rewrite erase_hints_ren in H.
  destruct A; cbn in H; try discriminate.
  destruct A2; cbn in H; try discriminate.
  inversion H; subst. exists 0, A1. reflexivity.
Qed.

Record RenTypeEnv {D : JoinDomain} (env1 env2 : cenv D) (rho : nat -> nat) (Tvec : list (grade D) -> list (grade D)) : Prop := {
  rte_spec : RenSpec D rho Tvec (length env1) (length env2);
  rte_lookup : forall x e, clookup env1 x = Some e ->
    exists e', clookup env2 (rho x) = Some e' /\
      ren_cty (plus (S (rho x))) (cannotation e') = ren_cty rho (ren_cty (plus (S x)) (cannotation e))
}.

Lemma RenTypeEnv_cons : forall (D : JoinDomain) (env1 env2 : cenv D) rho Tvec x1 x2 T a1 a2,
  RenTypeEnv env1 env2 rho Tvec ->
  RenTypeEnv
    ({| cbinder := x1; cannotation := T; ctype_uses := a1 |} :: env1)
    ({| cbinder := x2; cannotation := ren_cty rho T; ctype_uses := a2 |} :: env2)
    (ren_shift rho) (Tvec_cons Tvec).
Proof.
  intros D env1 env2 rho Tvec x1 x2 T a1 a2 RTE. constructor.
  - apply RenSpec_cons; apply (rte_spec _ _ _ _ RTE).
  - intros [| x'] e Hlkp; cbn in Hlkp.
    + inversion Hlkp; subst; cbn.
      eexists; split; [reflexivity |].
      cbn. rewrite !ren_cty_comp. apply ren_cty_ext; intro y; cbn; reflexivity.
    + destruct (rte_lookup _ _ _ _ RTE x' e Hlkp) as [e' [Hl' Heq]].
      exists e'. split; [exact Hl' |].
      transitivity (ren_cty S (ren_cty (plus (S (rho x'))) (cannotation e')));
        [ rewrite ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity
        | rewrite Heq, !ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity ].
Qed.

Lemma clookup_lt_length : forall (D : JoinDomain) (env : cenv D) x e,
  clookup env x = Some e -> x < length env.
Proof.
  intros D env x e H. pose proof (nth_error_Some env x) as [Hs _].
  apply Hs. unfold clookup in H. rewrite H. discriminate.
Qed.

Lemma BranchVec_ren : forall (D : JoinDomain) rho Tvec n1 n2 u1 u2 u,
  RenSpec D rho Tvec n1 n2 ->
  length u1 = n1 ->
  length u2 = n1 ->
  BranchVec u1 u2 u ->
  BranchVec (Tvec u1) (Tvec u2) (Tvec u).
Proof.
  intros D rho Tvec n1 n2 u1 u2 u RS H1 H2 Hbr.
  unfold BranchVec in *. destruct (grade_join D) as [j |] eqn:Hj.
  - subst u. apply (rs_join D _ _ _ _ RS); [exact Hj | assumption | assumption].
  - destruct Hbr as [-> ->]. split; reflexivity.
Qed.

Lemma ren_cidx_demand : forall (D : JoinDomain) (env1 env2 : cenv D) rho Tvec i d,
  RenTypeEnv env1 env2 rho Tvec ->
  CIdxDemand env1 i d ->
  CIdxDemand env2 (ren_cidx rho i) (Tvec d).
Proof.
  intros D env1 env2 rho Tvec i d RTE H.
  revert env2 rho Tvec RTE.
  induction H; intros env2 rho Tvec RTE; cbn.
  - destruct (rte_lookup _ _ _ _ RTE x e H) as [e' [Hl' Heq]].
    assert (Hx : x < length env) by (eapply clookup_lt_length; exact H).
    rewrite (rs_single D _ _ _ _ (rte_spec _ _ _ _ RTE) x one Hx).
    eapply CIdxDemandVar; [exact Hl' |].
    apply (ren_cty_eq_CNat D (plus (S (rho x)))).
    apply (f_equal erase_hints) in Heq.
    change (cty_alpha_eq (ren_cty (plus (S (rho x))) (cannotation e')) (ren_cty rho (ren_cty (plus (S x)) (cannotation e)))) in Heq.
    pose proof (ren_cty_alpha_eq D (plus (S x)) _ _ H0) as Hlift.
    pose proof (ren_cty_alpha_eq D rho _ _ Hlift) as Hrho.
    unfold cty_alpha_eq in *; cbn in *. rewrite Heq. exact Hrho.
  - rewrite (rs_zero D _ _ _ _ (rte_spec _ _ _ _ RTE)). constructor.
  - pose proof (cidx_demand_length D env l dl H) as Hl.
    pose proof (cidx_demand_length D env r dr H0) as Hr.
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ RTE) dl dr Hl Hr).
    constructor; [apply IHCIdxDemand1 | apply IHCIdxDemand2]; exact RTE.
  - pose proof (cidx_demand_length D env i di H) as Hi.
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ RTE) q di Hi).
    constructor; apply IHCIdxDemand; exact RTE.
  - destruct (rte_lookup _ _ _ _ RTE b e H) as [e' [Hl' Heq]].
    assert (Hb : b < length env) by (eapply clookup_lt_length; exact H).
    rewrite (rs_single D _ _ _ _ (rte_spec _ _ _ _ RTE) b one Hb).
    assert (Hbox : cty_alpha_eq (ren_cty (plus (S (rho b))) (cannotation e')) (CBox q CNat)).
    { unfold cty_alpha_eq in *. rewrite Heq.
      pose proof (ren_cty_alpha_eq D (plus (S b)) _ _ H0) as H1.
      pose proof (ren_cty_alpha_eq D rho _ _ H1) as H2. exact H2. }
    apply (ren_cty_eq_CBox_Nat D (plus (S (rho b)))) in Hbox.
    eapply CIdxDemandUnbox; [exact Hl' | exact Hbox].
  - destruct (rte_lookup _ _ _ _ RTE p e H) as [e' [Hl' Heq]].
    assert (Hp : p < length env) by (eapply clookup_lt_length; exact H).
    rewrite (rs_single D _ _ _ _ (rte_spec _ _ _ _ RTE) p one Hp).
    assert (Hsig : cty_alpha_eq (ren_cty (plus (S (rho p))) (cannotation e'))
                     (CSigma z r CNat (ren_cty (ren_shift rho) (ren_cty (ren_shift (plus (S p))) snd_ty)))).
    { unfold cty_alpha_eq in *. rewrite Heq.
      pose proof (ren_cty_alpha_eq D (plus (S p)) _ _ H0) as H1.
      pose proof (ren_cty_alpha_eq D rho _ _ H1) as H2. exact H2. }
    destruct (ren_cty_eq_CSigma_FstNat D (plus (S (rho p))) _ _ _ _ Hsig) as [z' [snd_ty' Hsig']].
    eapply CIdxDemandFst; [exact Hl' | exact Hsig'].
  - destruct (rte_lookup _ _ _ _ RTE p e H) as [e' [Hl' Heq]].
    assert (Hp : p < length env) by (eapply clookup_lt_length; exact H).
    rewrite (rs_single D _ _ _ _ (rte_spec _ _ _ _ RTE) p one Hp).
    assert (Hsig : cty_alpha_eq (ren_cty (plus (S (rho p))) (cannotation e'))
                     (CSigma z r (ren_cty rho (ren_cty (plus (S p)) fst_ty)) CNat)).
    { unfold cty_alpha_eq in *. rewrite Heq.
      pose proof (ren_cty_alpha_eq D (plus (S p)) _ _ H0) as H1.
      pose proof (ren_cty_alpha_eq D rho _ _ H1) as H2. exact H2. }
    destruct (ren_cty_eq_CSigma_SndNat D (plus (S (rho p))) _ _ _ _ Hsig) as [z' [fst_ty' Hsig']].
    eapply CIdxDemandSnd; [exact Hl' | exact Hsig'].
  - destruct (rte_lookup _ _ _ _ RTE s e H) as [e' [Hl' Heq]].
    assert (Hs : s < length env) by (eapply clookup_lt_length; exact H).
    pose proof (cidx_demand_length D _ _ _ H1) as Hdl. cbn in Hdl.
    pose proof (cidx_demand_length D _ _ _ H2) as Hdr. cbn in Hdr.
    assert (Hdbr : length d_br = length env).
    { rewrite (BranchVec_length D (tl dl) (tl dr) d_br); [destruct dl; cbn in *; lia | | exact H3].
      destruct dl, dr; cbn in *; lia. }
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ RTE) _ d_br (vec_single_length D _ _ _) Hdbr).
    rewrite (rs_single D _ _ _ _ (rte_spec _ _ _ _ RTE) s one Hs).
    eapply CIdxDemandCase with (A := ren_cty rho A) (B := ren_cty rho B)
      (dl := Tvec_cons Tvec dl) (dr := Tvec_cons Tvec dr).
    + exact Hl'.
    + unfold cty_alpha_eq in *. rewrite Heq.
      pose proof (ren_cty_alpha_eq D rho _ _ H0) as Hsum. exact Hsum.
    + apply IHCIdxDemand1. apply RenTypeEnv_cons; exact RTE.
    + apply IHCIdxDemand2. apply RenTypeEnv_cons; exact RTE.
    + destruct dl as [| al dl'], dr as [| ar dr']; cbn in *; try lia.
      eapply BranchVec_ren; [exact (rte_spec _ _ _ _ RTE) | lia | lia | exact H3].
Qed.

Lemma record_field_and_idx_list_demand_length : forall (D : JoinDomain),
  (forall (env : cenv D) fs df, CRecordFieldDemand env fs df -> length df = length env) /\
  (forall (env : cenv D) ls dl, CIdxListDemand env ls dl -> length dl = length env).
Proof.
  intro D. split.
  - intros env fs df H. induction H; [apply vec_zero_length | rewrite vec_add_length; [eapply ctype_demand_length; eassumption | rewrite (ctype_demand_length D _ _ _ H); symmetry; exact IHCRecordFieldDemand]].
  - intros env ls dl H. induction H; [apply vec_zero_length | rewrite vec_add_length; [eapply cidx_demand_length; eassumption | rewrite (cidx_demand_length D _ _ _ H); symmetry; exact IHCIdxListDemand]].
Qed.

Lemma ren_ctype_demand : forall (D : JoinDomain) (env1 env2 : cenv D) rho Tvec T d,
  RenTypeEnv env1 env2 rho Tvec ->
  CTypeDemand env1 T d ->
  CTypeDemand env2 (ren_cty rho T) (Tvec d).
Proof.
  intros D env1 env2 rho Tvec T d RTE H.
  revert env2 rho Tvec RTE.
  induction H using CTypeDemand_ind_mut with
    (P := fun env1 T d _ => forall env2 rho Tvec, RenTypeEnv env1 env2 rho Tvec -> CTypeDemand env2 (ren_cty rho T) (Tvec d))
    (P0 := fun env1 fs df _ => forall env2 rho Tvec, RenTypeEnv env1 env2 rho Tvec -> CRecordFieldDemand env2 (map (fun '(fn, fg, ft) => (fn, fg, ren_cty rho ft)) fs) (Tvec df))
    (P1 := fun env1 ls dl _ => forall env2 rho Tvec, RenTypeEnv env1 env2 rho Tvec -> CIdxListDemand env2 (map (ren_cidx rho) ls) (Tvec dl));
    intros env2 rho Tvec RTE; cbn.
  - rewrite (rs_zero D _ _ _ _ (rte_spec _ _ _ _ RTE)). constructor.
  - rewrite (rs_zero D _ _ _ _ (rte_spec _ _ _ _ RTE)). constructor.
  - match goal with
    | H1 : CTypeDemand _ ?elem ?de, H2 : CIdxDemand _ ?len ?dl |- _ =>
        pose proof (ctype_demand_length D _ _ _ H1) as Hde;
        pose proof (cidx_demand_length D _ _ _ H2) as Hdl;
        rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ RTE) de dl Hde Hdl);
        constructor; [apply IHCTypeDemand; exact RTE | eapply ren_cidx_demand; eassumption]
    end.
  - rewrite (rs_zero D _ _ _ _ (rte_spec _ _ _ _ RTE)). constructor.
  - match goal with
    | Hlk : clookup _ ?x = Some ?e, Ha : cty_alpha_eq (cannotation ?e) (CUniv ?lvl) |- _ =>
        destruct (rte_lookup _ _ _ _ RTE x e Hlk) as [e' [Hl' Heq]];
        assert (Hx : x < _) by (eapply clookup_lt_length; exact Hlk);
        rewrite (rs_single D _ _ _ _ (rte_spec _ _ _ _ RTE) x one Hx);
        assert (Hun : cty_alpha_eq (ren_cty (plus (S (rho x))) (cannotation e')) (CUniv lvl))
          by (unfold cty_alpha_eq in *; rewrite Heq; pose proof (ren_cty_alpha_eq D (plus (S x)) _ _ Ha) as H1; exact (ren_cty_alpha_eq D rho _ _ H1));
        apply (ren_cty_eq_CUniv D (plus (S (rho x)))) in Hun;
        eapply CTypeTVar; [exact Hl' | exact Hun]
    end.
  - match goal with
    | H1 : CTypeDemand _ ?inner ?di |- _ =>
        pose proof (ctype_demand_length D _ _ _ H1) as Hdi;
        rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ RTE) q di Hdi);
        constructor; apply IHCTypeDemand; exact RTE
    end.
  - match goal with
    | Hlk : clookup _ ?b = Some ?e, Ha : cty_alpha_eq (cannotation ?e) (CBox ?q (CUniv ?lvl)) |- _ =>
        destruct (rte_lookup _ _ _ _ RTE b e Hlk) as [e' [Hl' Heq]];
        assert (Hb : b < _) by (eapply clookup_lt_length; exact Hlk);
        rewrite (rs_single D _ _ _ _ (rte_spec _ _ _ _ RTE) b one Hb);
        assert (Hbox : cty_alpha_eq (ren_cty (plus (S (rho b))) (cannotation e')) (CBox q (CUniv lvl)))
          by (unfold cty_alpha_eq in *; rewrite Heq; pose proof (ren_cty_alpha_eq D (plus (S b)) _ _ Ha) as H1; exact (ren_cty_alpha_eq D rho _ _ H1));
        apply (ren_cty_eq_CBox_Univ D (plus (S (rho b)))) in Hbox;
        eapply CTypeTUnbox; [exact Hl' | exact Hbox]
    end.
  - match goal with
    | H1 : CTypeDemand _ ?dom ?a, H2 : CTypeDemand (_ :: _) ?cod ?b, Hal : allows _ _ |- _ =>
        pose proof (ctype_demand_length D _ _ _ H1) as Ha;
        pose proof (ctype_demand_length D _ _ _ H2) as Hb; cbn in Hb;
        destruct b as [| b0 b']; cbn in *; [lia |];
        rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ RTE) a b' Ha ltac:(lia));
        eapply CTypePi with (a := Tvec a) (b := Tvec_cons Tvec (b0 :: b'));
          [ apply IHCTypeDemand1; exact RTE
          | change (Tvec_cons Tvec (b0 :: b')) with (b0 :: Tvec b');
            apply (IHCTypeDemand2 _ (ren_shift rho) (Tvec_cons Tvec)); apply RenTypeEnv_cons; exact RTE
          | cbn in *; exact Hal ]
    end.
  - match goal with
    | H1 : CTypeDemand _ ?f ?a, H2 : CTypeDemand (_ :: _) ?s ?b, Hal : allows _ _ |- _ =>
        pose proof (ctype_demand_length D _ _ _ H1) as Ha;
        pose proof (ctype_demand_length D _ _ _ H2) as Hb; cbn in Hb;
        destruct b as [| b0 b']; cbn in *; [lia |];
        rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ RTE) a b' Ha ltac:(lia));
        eapply CTypeSigma with (a := Tvec a) (b := Tvec_cons Tvec (b0 :: b'));
          [ apply IHCTypeDemand1; exact RTE
          | change (Tvec_cons Tvec (b0 :: b')) with (b0 :: Tvec b');
            apply (IHCTypeDemand2 _ (ren_shift rho) (Tvec_cons Tvec)); apply RenTypeEnv_cons; exact RTE
          | cbn in *; exact Hal ]
    end.
  - constructor; apply IHCTypeDemand; exact RTE.
  - match goal with
    | H1 : CTypeDemand _ ?l ?dl, H2 : CTypeDemand _ ?r ?dr |- _ =>
        pose proof (ctype_demand_length D _ _ _ H1) as Hdl;
        pose proof (ctype_demand_length D _ _ _ H2) as Hdr;
        rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ RTE) dl dr Hdl Hdr);
        constructor; [apply IHCTypeDemand1 | apply IHCTypeDemand2]; exact RTE
    end.
  - constructor; apply IHCTypeDemand; exact RTE.
  - constructor; apply IHCTypeDemand; exact RTE.
  - rewrite (rs_zero D _ _ _ _ (rte_spec _ _ _ _ RTE)). constructor.
  - match goal with
    | H1 : CTypeDemand _ _ ?dt, Hr : CRecordFieldDemand ?E _ ?drest |- _ =>
        pose proof (ctype_demand_length D _ _ _ H1) as Hdt;
        pose proof (proj1 (record_field_and_idx_list_demand_length D) _ _ _ Hr) as Hdr;
        rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ RTE) dt drest Hdt Hdr)
    end.
    constructor; [apply IHCTypeDemand | apply IHCTypeDemand0]; exact RTE.
  - rewrite (rs_zero D _ _ _ _ (rte_spec _ _ _ _ RTE)). constructor.
  - match goal with
    | H1 : CIdxDemand _ _ ?di, Hr : CIdxListDemand ?E _ ?drest |- _ =>
        pose proof (cidx_demand_length D _ _ _ H1) as Hdi;
        pose proof (proj2 (record_field_and_idx_list_demand_length D) _ _ _ Hr) as Hdr;
        rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ RTE) di drest Hdi Hdr)
    end.
    constructor; [eapply ren_cidx_demand; eassumption | apply IHCTypeDemand; exact RTE].
Qed.

Lemma ren_cuniverse_level : forall (D : JoinDomain) (env1 env2 : cenv D) rho Tvec T lvl,
  RenTypeEnv env1 env2 rho Tvec ->
  CUniverseLevel env1 T lvl ->
  CUniverseLevel env2 (ren_cty rho T) lvl.
Proof.
  intros D env1 env2 rho Tvec T lvl RTE H.
  revert env2 rho Tvec RTE.
  induction H using CUniverseLevel_ind_mut with
    (P := fun env1 T lvl _ => forall env2 rho Tvec, RenTypeEnv env1 env2 rho Tvec -> CUniverseLevel env2 (ren_cty rho T) lvl)
    (P0 := fun env1 fs lvl _ => forall env2 rho Tvec, RenTypeEnv env1 env2 rho Tvec -> CRecordFieldLevel env2 (map (fun '(fn, fg, ft) => (fn, fg, ren_cty rho ft)) fs) lvl);
    intros env2 rho Tvec RTE; cbn; try constructor.
  - eapply IHCUniverseLevel; exact RTE.
  - match goal with
    | Hlk : clookup _ ?x = Some ?e, Ha : cty_alpha_eq (cannotation ?e) (CUniv ?lvl) |- _ =>
        destruct (rte_lookup _ _ _ _ RTE x e Hlk) as [e' [Hl' Heq]];
        assert (Hun : cty_alpha_eq (ren_cty (plus (S (rho x))) (cannotation e')) (CUniv lvl))
          by (unfold cty_alpha_eq in *; rewrite Heq; pose proof (ren_cty_alpha_eq D (plus (S x)) _ _ Ha) as H1; exact (ren_cty_alpha_eq D rho _ _ H1));
        apply (ren_cty_eq_CUniv D (plus (S (rho x)))) in Hun;
        eapply CLevelTVar; [exact Hl' | exact Hun]
    end.
  - eapply IHCUniverseLevel; exact RTE.
  - match goal with
    | Hlk : clookup _ ?b = Some ?e, Ha : cty_alpha_eq (cannotation ?e) (CBox ?q (CUniv ?lvl)) |- _ =>
        destruct (rte_lookup _ _ _ _ RTE b e Hlk) as [e' [Hl' Heq]];
        assert (Hbox : cty_alpha_eq (ren_cty (plus (S (rho b))) (cannotation e')) (CBox q (CUniv lvl)))
          by (unfold cty_alpha_eq in *; rewrite Heq; pose proof (ren_cty_alpha_eq D (plus (S b)) _ _ Ha) as H1; exact (ren_cty_alpha_eq D rho _ _ H1));
        apply (ren_cty_eq_CBox_Univ D (plus (S (rho b)))) in Hbox;
        eapply CLevelTUnbox; [exact Hl' | exact Hbox]
    end.
  - eapply IHCUniverseLevel1; exact RTE.
  - apply (IHCUniverseLevel2 _ (ren_shift rho) (Tvec_cons Tvec)).
    apply RenTypeEnv_cons; exact RTE.
  - eapply IHCUniverseLevel1; exact RTE.
  - apply (IHCUniverseLevel2 _ (ren_shift rho) (Tvec_cons Tvec)).
    apply RenTypeEnv_cons; exact RTE.
  - eapply IHCUniverseLevel; exact RTE.
  - eapply IHCUniverseLevel1; exact RTE.
  - eapply IHCUniverseLevel2; exact RTE.
  - eapply IHCUniverseLevel; exact RTE.
  - eapply IHCUniverseLevel; exact RTE.
  - eapply IHCUniverseLevel0; exact RTE.
Qed.

Lemma cidx_eqb_ren : forall (D : JoinDomain) rho (a b : cidx D),
  cidx_eqb a b = true -> cidx_eqb (ren_cidx rho a) (ren_cidx rho b) = true.
Proof.
  intros D rho a. revert rho.
  induction a; intros rho b0 H; destruct b0; cbn in *; try discriminate; try reflexivity.
  - apply Nat.eqb_eq in H. subst. apply Nat.eqb_refl.
  - exact H.
  - apply andb_true_iff in H as [H1 H2]. rewrite (IHa1 _ _ H1), (IHa2 _ _ H2). reflexivity.
  - apply andb_true_iff in H as [H1 H2]. rewrite H1, (IHa _ _ H2). reflexivity.
  - apply Nat.eqb_eq in H. subst. apply Nat.eqb_refl.
  - apply Nat.eqb_eq in H. subst. apply Nat.eqb_refl.
  - apply Nat.eqb_eq in H. subst. apply Nat.eqb_refl.
  - apply andb_true_iff in H as [H1 H2]. apply andb_true_iff in H1 as [Hs Hl].
    apply Nat.eqb_eq in Hs. rewrite Hs, Nat.eqb_refl, (IHa1 _ _ Hl), (IHa2 _ _ H2). reflexivity.
Qed.

Lemma ren_subty : forall (D : JoinDomain) (env1 env2 : cenv D) rho Tvec A B,
  RenTypeEnv env1 env2 rho Tvec ->
  Subty env1 A B ->
  Subty env2 (ren_cty rho A) (ren_cty rho B).
Proof.
  intros D env1 env2 rho Tvec A B RTE H.
  revert env2 rho Tvec RTE.
  induction H; intros env2 rho Tvec RTE; cbn.
  - apply SubRefl. apply ren_cty_alpha_eq; exact H.
  - apply SubBox; [exact H | exact (IHSubty _ _ _ RTE)].
  - eapply SubPi; [exact H | exact H0 | exact (IHSubty1 _ _ _ RTE) |].
    apply (IHSubty2 _ (ren_shift rho) (Tvec_cons Tvec)).
    apply RenTypeEnv_cons; exact RTE.
  - eapply SubSigma; [exact H | exact (IHSubty1 _ _ _ RTE) |].
    apply (IHSubty2 _ (ren_shift rho) (Tvec_cons Tvec)).
    apply RenTypeEnv_cons; exact RTE.
  - apply SubSum; [exact (IHSubty1 _ _ _ RTE) | exact (IHSubty2 _ _ _ RTE)].
  - apply SubVec; [apply cidx_eqb_ren; exact H | exact (IHSubty _ _ _ RTE)].
Qed.

Record RenEnv {D : JoinDomain} (env1 env2 : cenv D) (rho : nat -> nat) (Tvec : list (grade D) -> list (grade D)) : Prop := {
  re_type :> RenTypeEnv env1 env2 rho Tvec;
  re_uses : forall x e, clookup env1 x = Some e ->
    exists e', clookup env2 (rho x) = Some e' /\
      ren_cty (plus (S (rho x))) (cannotation e') = ren_cty rho (ren_cty (plus (S x)) (cannotation e)) /\
      vec_zero (S (rho x)) ++ ctype_uses e' = Tvec (vec_zero (S x) ++ ctype_uses e) /\
      (forall row, CTypeDemand (skipn (S x) env1) (cannotation e) row ->
         vec_allows row (ctype_uses e) ->
         exists row', CTypeDemand (skipn (S (rho x)) env2) (cannotation e') row' /\
           vec_allows row' (ctype_uses e'))
}.
Arguments re_type {D env1 env2 rho Tvec} _.
Arguments re_uses {D env1 env2 rho Tvec} _.

Lemma RenEnv_cons_any : forall (D : JoinDomain) (env1 env2 : cenv D) rho Tvec x T a1 a2,
  RenEnv env1 env2 rho Tvec ->
  a2 = Tvec a1 ->
  RenEnv
    ({| cbinder := x; cannotation := T; ctype_uses := a1 |} :: env1)
    ({| cbinder := x; cannotation := ren_cty rho T; ctype_uses := a2 |} :: env2)
    (ren_shift rho) (Tvec_cons Tvec).
Proof.
  intros D env1 env2 rho Tvec x T a1 a2 RE Ha2. constructor.
  - apply RenTypeEnv_cons; exact (re_type RE).
  - intros [| x'] e Hlkp; cbn in Hlkp.
    + inversion Hlkp; subst; cbn.
      eexists; split; [reflexivity | repeat split].
      * cbn. rewrite !ren_cty_comp. apply ren_cty_ext; intro y; cbn; reflexivity.
      * intros row Hrow Hal. exists (Tvec row). split.
        -- eapply ren_ctype_demand; [exact (re_type RE) | exact Hrow].
        -- apply (rs_allows D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)));
             [eapply ctype_demand_length; eassumption
             |etransitivity; [symmetry; eapply vec_allows_length; exact Hal | eapply ctype_demand_length; exact Hrow]
             |exact Hal].
    + destruct (re_uses RE x' e Hlkp) as [e' [Hl' [Hty [Hvec Htd]]]].
      exists e'. repeat split; [exact Hl' | | | exact Htd].
      * transitivity (ren_cty S (ren_cty (plus (S (rho x'))) (cannotation e')));
          [ rewrite ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity
          | rewrite Hty, !ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity ].
      * transitivity (zero :: vec_zero (S (rho x')) ++ ctype_uses e');
          [reflexivity | rewrite Hvec; reflexivity].
Qed.

Lemma iter_ren_shift_S : forall k rho,
  Nat.iter (S k) ren_shift rho = Nat.iter k ren_shift (ren_shift rho).
Proof.
  induction k as [| k IH]; intro rho; cbn; [reflexivity | f_equal; apply IH].
Qed.

Lemma iter_Tvec_cons_S : forall (D : JoinDomain) k (Tvec : list (grade D) -> list (grade D)) u,
  Nat.iter (S k) Tvec_cons Tvec u = Nat.iter k Tvec_cons (Tvec_cons Tvec) u.
Proof.
  intros D k. induction k as [| k IH]; intros Tvec u; cbn; [reflexivity |].
  destruct u as [| a u']; cbn; [reflexivity | f_equal; apply IH].
Qed.

Lemma Tvec_consN_firstn_skipn : forall (D : JoinDomain) k (Tvec : list (grade D) -> list (grade D)) (u : list (grade D)),
  k <= length u ->
  firstn k (Nat.iter k Tvec_cons Tvec u) = firstn k u /\
  skipn k (Nat.iter k Tvec_cons Tvec u) = Tvec (skipn k u).
Proof.
  intros D k. induction k as [| k IH]; intros Tvec u Hle; cbn in *; [split; reflexivity |].
  destruct u as [| a u']; cbn in *; [lia |].
  destruct (IH Tvec u' ltac:(lia)) as [Hf Hs].
  split; [f_equal; exact Hf | exact Hs].
Qed.

Lemma RenSpec_ext_Tvec : forall (D : JoinDomain) rho Tvec1 Tvec2 n1 n2,
  (forall u, Tvec1 u = Tvec2 u) ->
  RenSpec D rho Tvec1 n1 n2 ->
  RenSpec D rho Tvec2 n1 n2.
Proof.
  intros D rho Tvec1 Tvec2 n1 n2 Hext RS. constructor.
  - rewrite <- Hext. exact (rs_zero D _ _ _ _ RS).
  - intros x q Hx. rewrite <- Hext. apply (rs_single D _ _ _ _ RS); assumption.
  - intros u v Hu Hv. rewrite <- !Hext. apply (rs_add D _ _ _ _ RS); assumption.
  - intros q u Hu. rewrite <- !Hext. apply (rs_scale D _ _ _ _ RS); assumption.
  - intros j u v Hj Hu Hv. rewrite <- !Hext. apply (rs_join D _ _ _ _ RS); assumption.
  - intros u v Hu Hv Hal. rewrite <- !Hext. apply (rs_allows D _ _ _ _ RS); assumption.
  - intros u Hu. rewrite <- Hext. apply (rs_len D _ _ _ _ RS); assumption.
  - intros u i Hu Hi. rewrite <- Hext. apply (rs_nth D _ _ _ _ RS); assumption.
  - intros u Hu Hz. rewrite <- Hext. apply (rs_is_zero D _ _ _ _ RS); assumption.
Qed.

Lemma RenTypeEnv_ext_Tvec : forall (D : JoinDomain) (env1 env2 : cenv D) rho Tvec1 Tvec2,
  (forall u, Tvec1 u = Tvec2 u) ->
  RenTypeEnv env1 env2 rho Tvec1 ->
  RenTypeEnv env1 env2 rho Tvec2.
Proof.
  intros D env1 env2 rho Tvec1 Tvec2 Hext RTE. constructor.
  - eapply RenSpec_ext_Tvec; [exact Hext | exact (rte_spec _ _ _ _ RTE)].
  - exact (rte_lookup _ _ _ _ RTE).
Qed.

Lemma RenEnv_ext_Tvec : forall (D : JoinDomain) (env1 env2 : cenv D) rho Tvec1 Tvec2,
  (forall u, Tvec1 u = Tvec2 u) ->
  RenEnv env1 env2 rho Tvec1 ->
  RenEnv env1 env2 rho Tvec2.
Proof.
  intros D env1 env2 rho Tvec1 Tvec2 Hext RE. constructor.
  - eapply RenTypeEnv_ext_Tvec; [exact Hext | exact (re_type RE)].
  - intros x e Hlkp. destruct (re_uses RE x e Hlkp) as [e' [Hl' [Hty [Hvec Htd]]]].
    exists e'. repeat split; [exact Hl' | exact Hty | | exact Htd].
    rewrite <- Hext. exact Hvec.
Qed.

Lemma ren_record_extend : forall (D : JoinDomain) (env1 : cenv D) bs fields ext1,
  CRecordExtendEnv env1 bs fields ext1 ->
  forall env2 rho Tvec,
    RenEnv env1 env2 rho Tvec ->
    exists ext2,
      CRecordExtendEnv env2 bs (map (fun '(n0, g0, t0) => (n0, g0, ren_cty rho t0)) fields) ext2 /\
      RenEnv ext1 ext2 (Nat.iter (length fields) ren_shift rho) (Nat.iter (length fields) Tvec_cons Tvec).
Proof.
  intros D env1 bs fields ext1 H.
  induction H; intros env2 rho Tvec RE; cbn.
  - exists env2; split; [constructor | exact RE].
  - pose proof (ren_ctype_demand D _ _ _ _ _ _ (re_type RE) H) as Htd2.
    assert (RE' : RenEnv ({| cbinder := b; cannotation := ft; ctype_uses := row |} :: env)
                         ({| cbinder := b; cannotation := ren_cty rho ft; ctype_uses := Tvec row |} :: env2)
                         (ren_shift rho) (Tvec_cons Tvec)).
    { apply RenEnv_cons_any; [exact RE | reflexivity]. }
    destruct (IHCRecordExtendEnv _ _ _ RE') as [ext2 [Hext RE2]].
    rewrite length_map in *.
    exists ext2; split.
    + econstructor; [exact Htd2 |].
      replace (map (fun '(n0, g0, t0) => (n0, g0, lift_cty 0 1 t0))
                   (map (fun '(n0, g0, t0) => (n0, g0, ren_cty rho t0)) rest))
         with (map (fun '(n0, g0, t0) => (n0, g0, ren_cty (ren_shift rho) t0))
                   (map (fun '(n0, g0, t0) => (n0, g0, lift_cty 0 1 t0)) rest)).
      * exact Hext.
      * clear. induction rest as [| [[n0 g0] t0] rest IH]; cbn; [reflexivity |].
        rewrite ren_lift0_cty, IH. reflexivity.
    + rewrite <- iter_ren_shift_S in RE2.
      eapply RenEnv_ext_Tvec; [| exact RE2].
      intro u; symmetry; apply iter_Tvec_cons_S.
Qed.

Lemma ren_record_field_allows : forall (D : JoinDomain) s (fields : list (nat * grade D * cty D)) us rho,
  CRecordFieldAllows s fields us ->
  CRecordFieldAllows s (map (fun '(n0, g0, t0) => (n0, g0, ren_cty rho t0)) fields) us.
Proof.
  intros D s fields us rho H. induction H; cbn; constructor; auto.
Qed.

Lemma ren_lift_iter_cty : forall (D : JoinDomain) k rho (T : cty D),
  ren_cty (Nat.iter k ren_shift rho) (lift_cty 0 k T) = lift_cty 0 k (ren_cty rho T).
Proof.
  intros D k rho T. unfold lift_cty. rewrite !ren_cty_comp. apply ren_cty_ext.
  intro x. clear T. unfold ren_lift.
  destruct (x <? 0) eqn:Ex; [apply Nat.ltb_lt in Ex; lia |].
  destruct (rho x <? 0) eqn:Er; [apply Nat.ltb_lt in Er; lia |].
  induction k as [| k IH]; [cbn; rewrite !Nat.add_0_r; reflexivity |].
  replace (x + S k) with (S (x + k)) by lia.
  change (Nat.iter (S k) ren_shift rho (S (x + k))) with (S (Nat.iter k ren_shift rho (x + k))).
  rewrite IH. lia.
Qed.

Lemma ren_core_derives : forall (D : JoinDomain) (env1 env2 : cenv D) rho Tvec t j,
  RenEnv env1 env2 rho Tvec ->
  CoreDerives env1 t j ->
  CoreDerives env2 (ren_cterm rho t)
    {| cresult_type := ren_cty rho (cresult_type j);
       ccomp_demand := Tvec (ccomp_demand j);
       ctype_demand_row := Tvec (ctype_demand_row j) |}.
Proof.
  intros D env1 env2 rho Tvec t j RE H.
  revert env2 rho Tvec RE.
  induction H using CoreDerives_ind_mut with
    (P := fun env1 t j _ =>
       forall env2 rho Tvec, RenEnv env1 env2 rho Tvec ->
       CoreDerives env2 (ren_cterm rho t)
         {| cresult_type := ren_cty rho (cresult_type j);
            ccomp_demand := Tvec (ccomp_demand j);
            ctype_demand_row := Tvec (ctype_demand_row j) |})
    (P0 := fun env1 fs u v _ =>
       forall env2 rho Tvec, RenEnv env1 env2 rho Tvec ->
       CRecordElemDerives env2
         (map (fun '(fn, fg, ft, fv) => (fn, fg, ren_cty rho ft, ren_cterm rho fv)) fs)
         (Tvec u) (Tvec v));
    intros env2 rho Tvec RE; cbn in *.
  - (* CoreVar *)
    destruct (re_uses RE x e e0) as [e' [Hl' [Heq [Hvec Htd]]]].
    destruct (Htd row c v) as [row' [Hrow' Hal']].
    assert (Hx : x < length env) by (eapply clookup_lt_length; exact e0).
    rewrite (rs_single D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) x one Hx).
    change (zero :: repeat zero x ++ ctype_uses e) with (vec_zero (S x) ++ ctype_uses e).
    change (fun m : nat => S (x + m)) with (plus (S x)).
    rewrite <- Hvec, <- Heq.
    eapply CoreVar; [exact Hl' | exact Hrow' | exact Hal'].
  - (* CoreNatVal *)
    rewrite (rs_zero D _ _ _ _ (rte_spec _ _ _ _ (re_type RE))).
    constructor. eapply ren_cidx_demand; [exact (re_type RE) | exact c].
  - (* CoreBoolVal *)
    rewrite (rs_zero D _ _ _ _ (rte_spec _ _ _ _ (re_type RE))). constructor.
  - (* CoreTypeVal *)
    rewrite (rs_zero D _ _ _ _ (rte_spec _ _ _ _ (re_type RE))).
    constructor; [eapply ren_ctype_demand; [exact (re_type RE) | exact c] |
                  eapply ren_cuniverse_level; [exact (re_type RE) | exact c0]].
  - (* CoreLam *)
    pose proof (core_derives_lengths D _ _ _ H) as [Hu Hv]. cbn in Hu, Hv.
    pose proof (ctype_demand_length D env dom a c) as Ha.
    destruct u as [| u0 u'], v as [| v0 v']; cbn in *; try lia.
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) a v' Ha ltac:(lia)).
    eapply CoreLam with (u := Tvec_cons Tvec (u0 :: u')) (v := Tvec_cons Tvec (v0 :: v')).
    + eapply ren_ctype_demand; [exact (re_type RE) | exact c].
    + apply (IHCoreDerives _ (ren_shift rho) (Tvec_cons Tvec)).
      apply RenEnv_cons_any; [exact RE | reflexivity].
    + cbn. exact a0.
    + cbn. exact a1.
  - (* CoreApp *)
    pose proof (core_derives_lengths D _ _ _ H) as [Hw Hvf]. cbn in Hw.
    pose proof (core_derives_lengths D _ _ _ H0) as [Hua Hva]. cbn in Hua, Hva.
    pose proof (ctype_demand_length D env dom a_dom c0) as Ha.
    pose proof (ctype_demand_length D _ cod b c1) as Hb. cbn in Hb.
    destruct b as [| b0 b']; cbn in *; [lia |].
    assert (Hz : length z_type = length env).
    { subst z_type. destruct dom; cbn; try exact Hua. destruct arg; cbn; try exact Hua; exact Hva. }
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) w (vec_scale s u_arg) Hw ltac:(rewrite vec_scale_length; exact Hua)).
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) s u_arg Hua).
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) b' (vec_scale r z_type) ltac:(lia) ltac:(rewrite vec_scale_length; exact Hz)).
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) r z_type Hz).
    eapply CoreApp with (a_dom := Tvec a_dom) (b := Tvec_cons Tvec (b0 :: b')).
    + apply (IHCoreDerives1 _ rho Tvec RE).
    + apply (IHCoreDerives2 _ rho Tvec RE).
    + apply ren_cty_alpha_eq; exact c.
    + eapply ren_ctype_demand; [exact (re_type RE) | exact c0].
    + eapply ren_ctype_demand; [apply RenTypeEnv_cons; exact (re_type RE) | exact c1].
    + cbn. exact a.
    + intros lvl arg_ty' Hdom Harg.
      destruct dom; cbn in Hdom; try discriminate; inversion Hdom; subst.
      destruct arg; cbn in Harg; destruct Harg as [Harg | [y' [Heqy Heqty]]];
        try discriminate.
      * inversion Heqy; inversion Heqty; subst.
        match goal with
        | |- CUniverseLevel _ (CTVar (rho ?v)) _ =>
            change (CTVar (D := D) (rho v)) with (ren_cty (D := D) rho (CTVar v));
            eapply ren_cuniverse_level; [exact (re_type RE) |];
            apply (c2 lvl (CTVar v)); [reflexivity | right; exists v; split; reflexivity]
        end.
      * inversion Harg; subst. eapply ren_cuniverse_level; [exact (re_type RE) |].
        apply c2 with (lvl := lvl); [reflexivity | left; reflexivity].
    + apply ren_app_result_ty; [| | exact e].
      * intros ->. eapply (ctype_demand_uses_kinds D _ cod (b0 :: b') c1 0); [reflexivity | eapply flags_allow_CNat; reflexivity].
      * intros lvl ->. eapply (ctype_demand_uses_kinds D _ cod (b0 :: b') c1 0); [reflexivity | eapply flags_allow_CUniv; reflexivity].
    + subst z_type. destruct dom; destruct arg; cbn; try reflexivity.
  - (* CoreLet *)
    pose proof (core_derives_lengths D _ _ _ H) as [Hur Hvr]. cbn in Hur, Hvr.
    pose proof (core_derives_lengths D _ _ _ H0) as [Hub Hvb]. cbn in Hub, Hvb.
    destruct u_bod as [| ub0 u_bod'], v_bod as [| vb0 v_bod']; cbn in *; try lia.
    assert (Hza : length (app_type_arg_demand ann rhs u_rhs v_rhs) = length env).
    { destruct ann; cbn; try exact Hur. destruct rhs; cbn; try exact Hur; exact Hvr. }
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) u_bod' (vec_scale s u_rhs) ltac:(lia) ltac:(rewrite vec_scale_length; exact Hur)).
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) s u_rhs Hur).
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) v_bod' (vec_scale r _) ltac:(lia) ltac:(rewrite vec_scale_length; exact Hza)).
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) r _ Hza).
    change (ren_cty (fun i : nat => match i with 0 => 0 | S i' => i' end) bod_ty) with (unshift_cty 0 bod_ty).
    rewrite ren_unshift_cty; [| exact e].
    replace (Tvec (app_type_arg_demand ann rhs u_rhs v_rhs))
       with (app_type_arg_demand (ren_cty rho ann) (ren_cterm rho rhs) (Tvec u_rhs) (Tvec v_rhs))
      by (destruct ann; destruct rhs; cbn; reflexivity).
    eapply CoreLet with (a_ann := Tvec a_ann) (u_bod := Tvec_cons Tvec (ub0 :: u_bod')) (v_bod := Tvec_cons Tvec (vb0 :: v_bod')).
    + eapply ren_ctype_demand; [exact (re_type RE) | exact c].
    + apply (IHCoreDerives1 _ rho Tvec RE).
    + apply ren_cty_alpha_eq; exact c0.
    + apply (IHCoreDerives2 _ (ren_shift rho) (Tvec_cons Tvec)).
      apply RenEnv_cons_any; [exact RE | reflexivity].
    + cbn. exact a.
    + cbn. exact a0.
    + rewrite ren_cty_uses_var_shift; exact e.
  - (* CorePair *)
    pose proof (core_derives_lengths D _ _ _ H) as [Hul Hvl]. cbn in Hul.
    pose proof (core_derives_lengths D _ _ _ H0) as [Hur Hvr]. cbn in Hur.
    pose proof (ctype_demand_length D env fst_ty a c) as Ha.
    pose proof (ctype_demand_length D _ snd_ty b c0) as Hb. cbn in Hb.
    destruct b as [| b0 b']; cbn in *; [lia |].
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) u_l u_r Hul Hur).
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) a b' Ha ltac:(lia)).
    eapply CorePair with (a := Tvec a) (b := Tvec_cons Tvec (b0 :: b'))
                         (exp_snd := ren_cty rho exp_snd).
    + eapply ren_ctype_demand; [exact (re_type RE) | exact c].
    + eapply ren_ctype_demand; [apply RenTypeEnv_cons; exact (re_type RE) | exact c0].
    + cbn. exact a0.
    + apply (IHCoreDerives1 _ rho Tvec RE).
    + apply ren_cty_alpha_eq; exact c1.
    + apply (IHCoreDerives2 _ rho Tvec RE).
    + apply ren_app_result_ty; [| | exact e].
      * intros ->. eapply (ctype_demand_uses_kinds D _ snd_ty (b0 :: b') c0 0); [reflexivity | eapply flags_allow_CNat; reflexivity].
      * intros lvl ->. eapply (ctype_demand_uses_kinds D _ snd_ty (b0 :: b') c0 0); [reflexivity | eapply flags_allow_CUniv; reflexivity].
    + apply ren_cty_alpha_eq; exact c2.
  - (* CoreLetPair *)
    pose proof (core_derives_lengths D _ _ _ H) as [Hw Hvp]. cbn in Hw.
    pose proof (core_derives_lengths D _ _ _ H0) as [Hub Hvb]. cbn in Hub.
    pose proof (ctype_demand_length D env A a c) as Ha.
    pose proof (ctype_demand_length D _ B b c0) as Hb. cbn in Hb.
    pose proof (ctype_demand_length D _ mot v_mot c1) as Hvm. cbn in Hvm.
    destruct b as [| b0 b']; cbn in *; [lia |].
    destruct v_mot as [| vm0 v_mot']; cbn in *; [lia |].
    destruct u_b as [| ub0 [| ub1 u_b']]; cbn in *; try lia.
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) u_b' (vec_scale s w) ltac:(lia) ltac:(rewrite vec_scale_length; exact Hw)).
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) s w Hw).
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) v_mot' (vec_scale kappa w) ltac:(lia) ltac:(rewrite vec_scale_length; exact Hw)).
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) kappa w Hw).
    subst res_ty. rewrite ren_spec_pair_subj.
    2:{ destruct pr; cbn in *; try exact y0; try exact I.
        destruct (term_as_cidx pr1), (term_as_cidx pr2); try exact y0.
        eapply (ctype_demand_uses_kinds D _ mot (vm0 :: v_mot') c1 0); [reflexivity | eapply flags_allow_CSigma; reflexivity]. }
    eapply CoreLetPair with (a := Tvec a) (b := Tvec_cons Tvec (b0 :: b'))
      (v_mot := Tvec_cons Tvec (vm0 :: v_mot'))
      (u_b := Tvec_cons (Tvec_cons Tvec) (ub0 :: ub1 :: u_b'))
      (v_b := Tvec_cons (Tvec_cons Tvec) v_b)
      (act_mot := ren_cty (ren_shift (ren_shift rho)) act_mot).
    + apply (IHCoreDerives1 _ rho Tvec RE).
    + eapply ren_ctype_demand; [exact (re_type RE) | exact c].
    + eapply ren_ctype_demand; [apply RenTypeEnv_cons; exact (re_type RE) | exact c0].
    + change (tl (Tvec_cons Tvec (b0 :: b'))) with (Tvec b').
      change (CSigma z r (ren_cty rho A) (ren_cty (ren_shift rho) B))
        with (ren_cty rho (CSigma z r A B)).
      rewrite <- (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) a b' Ha ltac:(lia)).
      eapply ren_ctype_demand; [apply RenTypeEnv_cons; exact (re_type RE) | exact c1].
    + cbn. exact a0.
    + apply (IHCoreDerives2 _ (ren_shift (ren_shift rho)) (Tvec_cons (Tvec_cons Tvec))).
      apply RenEnv_cons_any; [apply RenEnv_cons_any; [exact RE | reflexivity] | reflexivity].
    + reflexivity.
    + subst exp_mot. rewrite <- ren_spec_pair_body. apply ren_cty_alpha_eq; exact c2.
    + cbn. exact a1.
    + cbn. exact a2.
    + destruct pr; cbn in *; try exact I; try (rewrite ren_cty_uses_var_shift; exact y0).
      rewrite !cty_non_univ_ren.
      destruct pr1; cbn in *; try (rewrite ren_cty_uses_var_shift; exact y0);
      destruct pr2; cbn in *; try (rewrite ren_cty_uses_var_shift; exact y0);
      destruct (cty_non_univ A), (cty_non_univ B); cbn in *; try exact I;
      rewrite ren_cty_uses_var_shift; exact y0.
    + reflexivity.
  - (* CorePromote *)
    pose proof (core_derives_lengths D _ _ _ H) as [Hu Hv]. cbn in Hu.
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) q u Hu).
    constructor. apply (IHCoreDerives _ rho Tvec RE).
  - (* CoreLetBox *)
    pose proof (core_derives_lengths D _ _ _ H) as [Hzb Hvz]. cbn in Hzb, Hvz.
    pose proof (core_derives_lengths D _ _ _ H0) as [Hw Hbw]. cbn in Hw, Hbw.
    pose proof (ctype_demand_length D _ mot v_mot c0) as Hvm. cbn in Hvm.
    destruct v_mot as [| vm0 v_mot']; cbn in *; [lia |].
    destruct w as [| w0 w']; cbn in *; [lia |].
    destruct bw as [| bw0 bw']; cbn in *; [lia |].
    assert (Hzty : length z_ty = length env).
    { subst z_ty. destruct box_term; cbn; try exact Hzb. destruct box_term; cbn; try exact Hzb.
      rewrite vec_scale_length; exact Hvz. }
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) w' z_b ltac:(lia) Hzb).
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) v_mot' (vec_scale kappa z_ty) ltac:(lia) ltac:(rewrite vec_scale_length; exact Hzty)).
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) kappa z_ty Hzty).
    subst res_ty. rewrite ren_spec_box_subj.
    2:{ destruct box_term; cbn in *; try exact y; try exact I.
        destruct box_term; cbn in *; try exact y; try exact I.
        - inversion H; subst. match goal with | Hsub : CoreDerives _ (CNatVal _) _ |- _ => inversion Hsub; subst end.
          eapply (ctype_demand_uses_kinds D _ mot (vm0 :: v_mot') c0 0); [reflexivity | eapply flags_allow_CBox_Nat; reflexivity].
        - inversion H; subst. match goal with | Hsub : CoreDerives _ (CTypeVal _) _ |- _ => inversion Hsub; subst end.
          eapply (ctype_demand_uses_kinds D _ mot (vm0 :: v_mot') c0 0); [reflexivity | eapply flags_allow_CBox_Univ; reflexivity]. }
    eapply CoreLetBox with (a := Tvec a) (v_mot := Tvec_cons Tvec (vm0 :: v_mot'))
      (w := Tvec_cons Tvec (w0 :: w')) (bw := Tvec_cons Tvec (bw0 :: bw'))
      (act_mot := ren_cty (ren_shift rho) act_mot).
    + apply (IHCoreDerives1 _ rho Tvec RE).
    + eapply ren_ctype_demand; [exact (re_type RE) | exact c].
    + change (CBox q (ren_cty rho A)) with (ren_cty rho (CBox q A)).
      eapply ren_ctype_demand; [apply RenTypeEnv_cons; exact (re_type RE) | exact c0].
    + cbn. exact a0.
    + apply (IHCoreDerives2 _ (ren_shift rho) (Tvec_cons Tvec)).
      apply RenEnv_cons_any; [exact RE | reflexivity].
    + reflexivity.
    + subst exp_mot. rewrite <- ren_spec_box_body. apply ren_cty_alpha_eq; exact c1.
    + cbn. exact a1.
    + cbn. exact a2.
    + destruct box_term; cbn in *; try exact I; try (rewrite ren_cty_uses_var_shift; exact y).
      destruct box_term; cbn in *; try exact I; rewrite ren_cty_uses_var_shift; exact y.
    + reflexivity.
    + subst z_ty. destruct box_term; cbn; try reflexivity.
      destruct box_term; cbn; try reflexivity.
      match goal with
      | |- Tvec (vec_scale ?g0 vz) = vec_scale ?g0 (Tvec vz) =>
          rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) g0 vz Hvz); reflexivity
      end.
  - (* CoreInl *)
    pose proof (core_derives_lengths D _ _ _ H) as [Hu Ha]. cbn in Hu, Ha.
    pose proof (ctype_demand_length D env rhs_ty b c) as Hb.
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) a b Ha Hb).
    constructor; [apply (IHCoreDerives _ rho Tvec RE) | eapply ren_ctype_demand; [exact (re_type RE) | exact c]].
  - (* CoreInr *)
    pose proof (core_derives_lengths D _ _ _ H) as [Hu Hb]. cbn in Hu, Hb.
    pose proof (ctype_demand_length D env lhs_ty a c) as Ha.
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) a b Ha Hb).
    constructor; [eapply ren_ctype_demand; [exact (re_type RE) | exact c] | apply (IHCoreDerives _ rho Tvec RE)].
  - (* CoreMatchSum *)
    pose proof (core_derives_lengths D _ _ _ H) as [Hw Hvs]. cbn in Hw.
    pose proof (core_derives_lengths D _ _ _ H0) as [Hu1 Hb1]. cbn in Hu1.
    pose proof (core_derives_lengths D _ _ _ H1) as [Hu2 Hb2]. cbn in Hu2.
    pose proof (ctype_demand_length D env A a c) as Ha.
    pose proof (ctype_demand_length D env B b c0) as Hb.
    pose proof (ctype_demand_length D _ mot v_mot c1) as Hvm. cbn in Hvm.
    destruct u1 as [| u1_0 u1'], u2 as [| u2_0 u2'], v_mot as [| vm0 v_mot']; cbn in *; try lia.
    assert (Hubr : length u_br = length env)
      by (rewrite (BranchVec_length D u1' u2' u_br); [lia | lia | exact b0]).
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) (vec_scale s w) u_br ltac:(rewrite vec_scale_length; exact Hw) Hubr).
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) s w Hw).
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) v_mot' (vec_scale kappa w) ltac:(lia) ltac:(rewrite vec_scale_length; exact Hw)).
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) kappa w Hw).
    subst res_ty. rewrite ren_spec_sum_subj.
    2:{ destruct scrut; cbn in *; try exact y0; try exact I.
        - destruct (term_as_cidx scrut) eqn:Hv; [| exact y0].
          destruct A; try (apply cty_uses_var_implies_sum_ok; [constructor | exact y0]).
          eapply (ctype_demand_sum_ok D _ mot (vm0 :: v_mot') c1 true 0 []).
          split; [reflexivity | split; [exists {| cbinder := 0; cannotation := CSum CNat B; ctype_uses := vec_add a b |}, CNat, (ren_cty (plus 1) B); repeat split; reflexivity | intros cc Hc; destruct cc; discriminate]].
        - destruct (term_as_cidx scrut) eqn:Hv; [| exact y0].
          destruct B; try (apply cty_uses_var_implies_sum_ok; [constructor | exact y0]).
          eapply (ctype_demand_sum_ok D _ mot (vm0 :: v_mot') c1 false 0 []).
          split; [reflexivity | split; [exists {| cbinder := 0; cannotation := CSum A CNat; ctype_uses := vec_add a b |}, (ren_cty (plus 1) A), CNat; repeat split; reflexivity | intros cc Hc; destruct cc; discriminate]]. }
    eapply CoreMatchSum with (a := Tvec a) (b := Tvec b)
      (v_mot := Tvec_cons Tvec (vm0 :: v_mot'))
      (u1 := Tvec_cons Tvec (u1_0 :: u1')) (b1 := Tvec_cons Tvec b1)
      (u2 := Tvec_cons Tvec (u2_0 :: u2')) (b2 := Tvec_cons Tvec b2).
    + exact n.
    + apply (IHCoreDerives1 _ rho Tvec RE).
    + eapply ren_ctype_demand; [exact (re_type RE) | exact c].
    + eapply ren_ctype_demand; [exact (re_type RE) | exact c0].
    + change (CSum (ren_cty rho A) (ren_cty rho B)) with (ren_cty rho (CSum A B)).
      rewrite <- (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) a b Ha Hb).
      eapply ren_ctype_demand; [apply RenTypeEnv_cons; exact (re_type RE) | exact c1].
    + cbn. exact a0.
    + apply (IHCoreDerives2 _ (ren_shift rho) (Tvec_cons Tvec)).
      apply RenEnv_cons_any; [exact RE | reflexivity].
    + apply (IHCoreDerives3 _ (ren_shift rho) (Tvec_cons Tvec)).
      apply RenEnv_cons_any; [exact RE | reflexivity].
    + rewrite <- ren_spec_sum_branch. apply ren_cty_alpha_eq; exact c2.
    + rewrite <- ren_spec_sum_branch. apply ren_cty_alpha_eq; exact c3.
    + cbn. exact a1.
    + cbn. exact a2.
    + cbn. eapply BranchVec_ren; [exact (rte_spec _ _ _ _ (re_type RE)) | lia | lia | exact b0].
    + destruct scrut; cbn in *; try exact I; try (rewrite ren_cty_uses_var_shift; exact y0).
      * destruct scrut; cbn in *; try (rewrite ren_cty_uses_var_shift; exact y0);
          (destruct A; cbn in *; try exact I; rewrite ren_cty_uses_var_shift; exact y0).
      * destruct scrut; cbn in *; try (rewrite ren_cty_uses_var_shift; exact y0);
          (destruct B; cbn in *; try exact I; rewrite ren_cty_uses_var_shift; exact y0).
    + reflexivity.
  - (* CoreIf *)
    pose proof (core_derives_lengths D _ _ _ H) as [Huc Hvc]. cbn in Huc.
    pose proof (core_derives_lengths D _ _ _ H0) as [Hu1 Hv1]. cbn in Hu1, Hv1.
    pose proof (core_derives_lengths D _ _ _ H1) as [Hu2 Hv2]. cbn in Hu2, Hv2.
    assert (Hubr : length u_br = length env)
      by (rewrite (BranchVec_length D u1 u2 u_br); [lia | lia | exact b]).
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) u_c u_br Huc Hubr).
    eapply CoreIf.
    + apply (IHCoreDerives1 _ rho Tvec RE).
    + apply (IHCoreDerives2 _ rho Tvec RE).
    + apply (IHCoreDerives3 _ rho Tvec RE).
    + apply ren_cty_alpha_eq; exact c.
    + eapply BranchVec_ren; [exact (rte_spec _ _ _ _ (re_type RE)) | exact Hu1 | exact Hu2 | exact b].
    + eapply BranchVec_ren; [exact (rte_spec _ _ _ _ (re_type RE)) | exact Hv1 | exact Hv2 | exact b0].
  - (* CoreRecordMk *)
    replace (map (fun '(fn, fg, ft) => (fn, fg, ren_cty rho ft))
                 (map (fun '(fn, fg, ft, _) => (fn, fg, ft)) fields))
       with (map (fun '(fn, fg, ft, _) => (fn, fg, ft))
                 (map (fun '(fn, fg, ft, fv) => (fn, fg, ren_cty rho ft, ren_cterm rho fv)) fields)).
    + constructor. apply IHCoreDerives; exact RE.
    + clear. induction fields as [| [[[fn fg] ft] fv] rest IH]; cbn; [reflexivity | f_equal; exact IH].
  - (* CoreMatchRecord *)
    pose proof (core_derives_lengths D _ _ _ H) as [Hw Hvs]. cbn in Hw.
    pose proof (core_derives_lengths D _ _ _ H0) as [Hub Hvb]. cbn in Hub.
    pose proof (record_extend_length D _ _ _ _ c0) as Hextlen.
    rewrite Hextlen in Hub.
    destruct (ren_record_extend D _ _ _ _ c0 _ _ _ RE) as [ext2 [Hext2 RE2]].
    destruct (Tvec_consN_firstn_skipn D (length fields) Tvec u_b ltac:(lia)) as [Hfirst Hskip].
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) (vec_scale s w) (skipn (length fields) u_b)
              ltac:(rewrite vec_scale_length; exact Hw) ltac:(rewrite length_skipn, Hub; lia)).
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) s w Hw).
    rewrite <- Hskip.
    replace (skipn (length fields) (Nat.iter (length fields) Tvec_cons Tvec u_b))
       with (skipn (length (map (fun '(n0, g0, t0) => (n0, g0, ren_cty rho t0)) fields))
                   (Nat.iter (length fields) Tvec_cons Tvec u_b))
      by (rewrite length_map; reflexivity).
    eapply CoreMatchRecord with (fields := map (fun '(n0, g0, t0) => (n0, g0, ren_cty rho t0)) fields)
      (body_env := ext2) (v_b := Nat.iter (length fields) Tvec_cons Tvec v_b).
    + exact n.
    + apply (IHCoreDerives1 _ rho Tvec RE).
    + eapply ren_ctype_demand; [exact (re_type RE) | exact c].
    + rewrite length_map; exact e.
    + exact Hext2.
    + rewrite e. apply (IHCoreDerives2 _ (Nat.iter (length fields) ren_shift rho) (Nat.iter (length fields) Tvec_cons Tvec) RE2).
    + rewrite length_map, <- ren_lift_iter_cty. apply ren_cty_alpha_eq; exact c1.
    + rewrite length_map, Hfirst, <- map_rev. apply ren_record_field_allows; exact c2.
  - (* CoreSubgrade *)
    eapply CoreSubgrade.
    + apply (IHCoreDerives _ rho Tvec RE).
    + eapply ren_subty; [exact (re_type RE) | exact s].
    + eapply ren_ctype_demand; [exact (re_type RE) | exact c].
  - (* CoreFix *)
    pose proof (core_derives_lengths D _ _ _ H) as [Hus Hvs]. cbn in Hus.
    pose proof (core_derives_lengths D _ _ _ H0) as [Hub Hvb]. cbn in Hub.
    pose proof (core_derives_lengths D _ _ _ H1) as [Hust Hvst]. cbn in Hust.
    pose proof (ctype_demand_length D _ mot v_mot c) as Hvm. cbn in Hvm.
    destruct v_mot as [| vm0 v_mot']; cbn in Hvm; [lia |].
    destruct u_st as [| us0 [| us1 u_st']]; cbn in Hust; try lia.
    change (tl (vm0 :: v_mot')) with v_mot' in *.
    change (nth_grade (vm0 :: v_mot') 0) with vm0 in *.
    change (tl (tl (us0 :: us1 :: u_st'))) with u_st' in *.
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) u_s (vec_add u_b (vec_scale s_rec u_st'))
              Hus ltac:(rewrite vec_add_length; [exact Hub | rewrite vec_scale_length; lia])).
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) u_b (vec_scale s_rec u_st')
              Hub ltac:(rewrite vec_scale_length; lia)).
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) s_rec u_st' ltac:(lia)).
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) v_mot' (vec_scale vm0 u_s)
              ltac:(lia) ltac:(rewrite vec_scale_length; exact Hus)).
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) vm0 u_s Hus).
    subst res_ty. rewrite ren_spec_fix_subj.
    2:{ destruct (term_as_cidx scrut); [| exact y].
        eapply (ctype_demand_uses_kinds D _ mot (vm0 :: v_mot') c 0); [reflexivity | eapply flags_allow_CNat; reflexivity]. }
    eapply CoreFix with (v_mot := Tvec_cons Tvec (vm0 :: v_mot'))
      (u_st := Tvec_cons (Tvec_cons Tvec) (us0 :: us1 :: u_st'))
      (v_st := Tvec_cons (Tvec_cons Tvec) v_st).
    + apply (IHCoreDerives1 _ rho Tvec RE).
    + change (CNat (D := D)) with (ren_cty (D := D) rho CNat).
      rewrite <- (rs_zero D _ _ _ _ (rte_spec _ _ _ _ (re_type RE))).
      eapply ren_ctype_demand; [apply RenTypeEnv_cons; exact (re_type RE) | exact c].
    + apply (IHCoreDerives2 _ rho Tvec RE).
    + pose proof (ren_subst_cidx_in_cty_0 D mot (CIdxLit 0) rho) as Hsub0. cbn in Hsub0.
      rewrite <- Hsub0; [apply ren_cty_alpha_eq; exact c0 |].
      eapply (ctype_demand_uses_kinds D _ mot (vm0 :: v_mot') c 0); [reflexivity | eapply flags_allow_CNat; reflexivity].
    + apply (IHCoreDerives3 _ (ren_shift (ren_shift rho)) (Tvec_cons (Tvec_cons Tvec))).
      change (CNat (D := D)) with (ren_cty (D := D) rho CNat).
      apply RenEnv_cons_any; [| reflexivity].
      apply RenEnv_cons_any; [exact RE | symmetry; apply (rs_zero D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)))].
    + rewrite <- ren_spec_fix_step; [apply ren_cty_alpha_eq; exact c1 |].
      eapply (ctype_demand_uses_kinds D _ mot (vm0 :: v_mot') c 0); [reflexivity | eapply flags_allow_CNat; reflexivity].
    + cbn. exact a.
    + cbn. exact a0.
    + cbn. unfold fix_recurrence_ok in *.
      destruct (vec_is_zero u_st') eqn:Hz.
      * rewrite (rs_is_zero D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) u_st' ltac:(lia) Hz). exact I.
      * destruct (vec_is_zero (Tvec u_st')); [exact I | exact f].
    + destruct scrut; cbn; try exact I; rewrite ren_cty_uses_var_shift; exact y.
    + reflexivity.
  - (* CRecordElemNil *)
    rewrite (rs_zero D _ _ _ _ (rte_spec _ _ _ _ (re_type RE))). constructor.
  - (* CRecordElemCons *)
    pose proof (core_derives_lengths D _ _ _ H) as [Huv Hvv]. cbn in Huv.
    pose proof (ctype_demand_length D env ft dt c0) as Hdt.
    assert (Hur : length u_rest = length env /\ length v_rest = length env) by
      (match goal with
       | Hrec : CRecordElemDerives _ _ _ _ |- _ =>
           exact (record_elem_derives_lengths D _ _ _ _ Hrec)
       end).
    destruct Hur as [Hu_r Hv_r].
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) (vec_scale fg u_v) u_rest
              ltac:(rewrite vec_scale_length; exact Huv) Hu_r).
    rewrite (rs_scale D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) fg u_v Huv).
    rewrite (rs_add D _ _ _ _ (rte_spec _ _ _ _ (re_type RE)) dt v_rest Hdt Hv_r).
    econstructor.
    + apply (IHCoreDerives _ rho Tvec RE).
    + apply ren_cty_alpha_eq; exact c.
    + eapply ren_ctype_demand; [exact (re_type RE) | exact c0].
    + apply (IHCoreDerives0 _ rho Tvec RE).
Qed.

(* Concrete Weakening and Exchange *)

Definition weaken_rho (k x : nat) : nat :=
  if x <? k then x else S x.

Fixpoint weaken_cenv {D : JoinDomain} (b : cbinding D) (env_a env_b : cenv D) : cenv D :=
  match env_a with
  | [] => b :: env_b
  | e :: rest =>
      {| cbinder := cbinder e;
         cannotation := lift_cty (length rest) 1 (cannotation e);
         ctype_uses := vec_insert_zero (length rest) (ctype_uses e) |} :: weaken_cenv b rest env_b
  end.

Lemma weaken_cenv_length : forall (D : JoinDomain) (b : cbinding D) env_a env_b,
  length (weaken_cenv b env_a env_b) = S (length env_a + length env_b).
Proof.
  intros D b env_a env_b. induction env_a as [| e rest IH]; cbn; [reflexivity | lia].
Qed.

Lemma vec_insert_zero_length_gen : forall (D : JoinDomain) k (u : list (grade D)),
  k <= length u -> length (vec_insert_zero k u) = S (length u).
Proof.
  intros D k. induction k as [| k IH]; intros u Hle; cbn; [reflexivity |].
  destruct u as [| a u']; cbn in *; [lia | f_equal; apply IH; lia].
Qed.

Lemma vec_insert_zero_zero : forall (D : JoinDomain) k n,
  k <= n -> vec_insert_zero (D := D) k (vec_zero n) = vec_zero (S n).
Proof.
  intros D k. induction k as [| k IH]; intros n Hle; cbn; [reflexivity |].
  destruct n as [| n']; [lia | cbn; f_equal; apply IH; lia].
Qed.

Lemma vec_insert_zero_single : forall (D : JoinDomain) k n x q,
  k <= n -> x < n ->
  vec_insert_zero (D := D) k (vec_single n x q) = vec_single (S n) (weaken_rho k x) q.
Proof.
  intros D k. induction k as [| k IH]; intros n x q Hkn Hxn; unfold weaken_rho in *; cbn.
  - reflexivity.
  - destruct n as [| n']; [lia |].
    destruct x as [| x']; cbn.
    + rewrite vec_insert_zero_zero; [reflexivity | lia].
    + destruct (S x' <? S k) eqn:Hsk; destruct (x' <? k) eqn:Hxk;
        try (apply Nat.ltb_lt in Hsk; apply Nat.ltb_ge in Hxk; lia);
        try (apply Nat.ltb_ge in Hsk; apply Nat.ltb_lt in Hxk; lia);
        cbn; f_equal; rewrite (IH n' x' q ltac:(lia) ltac:(lia));
        unfold weaken_rho; rewrite Hxk; reflexivity.
Qed.

Lemma vec_insert_zero_add : forall (D : JoinDomain) k (u v : list (grade D)),
  k <= length u -> length u = length v ->
  vec_insert_zero k (vec_add u v) = vec_add (vec_insert_zero k u) (vec_insert_zero k v).
Proof.
  intros D k. induction k as [| k IH]; intros u v Hk Hlen; cbn.
  - rewrite (add_zero D). reflexivity.
  - destruct u as [| a u'], v as [| b v']; cbn in *; try lia; f_equal; apply IH; lia.
Qed.

Lemma vec_insert_zero_scale : forall (D : JoinDomain) k (q : grade D) u,
  k <= length u ->
  vec_insert_zero k (vec_scale q u) = vec_scale q (vec_insert_zero k u).
Proof.
  intros D k. induction k as [| k IH]; intros q u Hk; cbn.
  - rewrite (mul_zero_r D). reflexivity.
  - destruct u as [| a u']; cbn in *; [lia | f_equal; apply IH; lia].
Qed.

Lemma vec_insert_zero_join : forall (D : JoinDomain) k (j : grade D -> grade D -> grade D) u v,
  j zero zero = zero ->
  k <= length u -> length u = length v ->
  vec_insert_zero k (vec_join j u v) = vec_join j (vec_insert_zero k u) (vec_insert_zero k v).
Proof.
  intros D k j u v Hzz Hk Hlen. revert u v Hk Hlen.
  induction k as [| k IH]; intros u v Hk Hlen; cbn.
  - rewrite Hzz; reflexivity.
  - destruct u as [| a u'], v as [| b v']; cbn in *; try lia; f_equal; apply IH; lia.
Qed.

Lemma join_zero_zero_of_erasure : forall (D : JoinDomain),
  ErasureDomain D ->
  forall j, grade_join D = Some j -> j zero zero = zero.
Proof.
  intros D ED j Hj.
  apply (erasure_allows_zero_eq D ED).
  apply (join_least D j Hj); apply allows_refl.
Qed.

Lemma vec_insert_zero_allows : forall (D : JoinDomain) k (u v : list (grade D)),
  k <= length u -> length u = length v ->
  vec_allows u v -> vec_allows (vec_insert_zero k u) (vec_insert_zero k v).
Proof.
  intros D k. induction k as [| k IH]; intros u v Hk Hlen Hal; cbn.
  - constructor; [apply allows_refl | exact Hal].
  - destruct Hal; cbn in *; [lia | constructor; [exact H | apply IH; lia || assumption]].
Qed.

Lemma vec_insert_zero_nth : forall (D : JoinDomain) k u i,
  k <= length u -> i < length u ->
  nth_grade (D := D) (vec_insert_zero k u) (weaken_rho k i) = nth_grade u i.
Proof.
  intros D k. induction k as [| k IH]; intros u i Hk Hi; unfold weaken_rho in *; cbn.
  - reflexivity.
  - destruct u as [| a u']; cbn in *; [lia |].
    destruct i as [| i']; cbn; [reflexivity |].
    destruct (S i' <? S k) eqn:Hsk; destruct (i' <? k) eqn:E;
      try (apply Nat.ltb_lt in Hsk; apply Nat.ltb_ge in E; lia);
      try (apply Nat.ltb_ge in Hsk; apply Nat.ltb_lt in E; lia);
      cbn; specialize (IH u' i' ltac:(lia) ltac:(lia));
      unfold weaken_rho in IH; rewrite E in IH; exact IH.
Qed.

Lemma vec_insert_zero_is_zero : forall (D : JoinDomain) k (u : list (grade D)),
  vec_is_zero u = true -> vec_is_zero (vec_insert_zero k u) = true.
Proof.
  intros D k. induction k as [| k IH]; intros u Hz; unfold vec_is_zero in *; cbn in *.
  - rewrite andb_true_iff; split; [destruct (grade_eqb_spec D zero zero) as [_ | Hne]; [reflexivity | exfalso; apply Hne; reflexivity] | exact Hz].
  - destruct u as [| a u']; cbn in *;
      [rewrite andb_true_r; destruct (grade_eqb_spec D zero zero) as [_ | Hne]; [reflexivity | exfalso; apply Hne; reflexivity] |].
    rewrite andb_true_iff in Hz |- *; destruct Hz as [Ha Hu']; split; [exact Ha | apply IH; exact Hu'].
Qed.

Lemma weaken_RenSpec : forall (D : JoinDomain) k n,
  (forall j, grade_join D = Some j -> j zero zero = zero) ->
  k <= n ->
  RenSpec D (weaken_rho k) (vec_insert_zero k) n (S n).
Proof.
  intros D k n Hjz Hkn. constructor.
  - apply vec_insert_zero_zero; exact Hkn.
  - intros x q Hx. apply vec_insert_zero_single; assumption.
  - intros u v Hu Hv. apply vec_insert_zero_add; lia.
  - intros q u Hu. apply vec_insert_zero_scale; lia.
  - intros j u v Hj Hu Hv. apply vec_insert_zero_join; [apply Hjz; exact Hj | lia | lia].
  - intros u v Hu Hv Hal. apply vec_insert_zero_allows; lia || assumption.
  - intros u Hu. rewrite vec_insert_zero_length_gen; lia.
  - intros u i Hu Hi. apply vec_insert_zero_nth; lia.
  - intros u Hu Hz. apply vec_insert_zero_is_zero; exact Hz.
Qed.

Lemma lift_as_weaken_rho : forall (D : JoinDomain) k (T : cty D),
  lift_cty k 1 T = ren_cty (weaken_rho k) T.
Proof.
  intros D k T. unfold lift_cty. apply ren_cty_ext.
  intro x. unfold ren_lift, weaken_rho. destruct (x <? k); [reflexivity | lia].
Qed.

Lemma weaken_skipn_comm : forall (D : JoinDomain) (b : cbinding D) env_a env_b x,
  skipn (S (weaken_rho (length env_a) x)) (weaken_cenv b env_a env_b) =
  match le_lt_dec (length env_a) x with
  | left _ => skipn (S x) (env_a ++ env_b)
  | right _ =>
      let suffix := skipn (S x) env_a in
      weaken_cenv b suffix env_b
  end.
Proof.
  intros D b env_a. induction env_a as [| e0 rest IH]; intros env_b x.
  - unfold weaken_rho; cbn [length weaken_cenv app].
    destruct (x <? 0) eqn:E; [apply Nat.ltb_lt in E; lia |].
    destruct (le_lt_dec 0 x); [reflexivity | lia].
  - destruct x as [| x'].
    + unfold weaken_rho; cbn [length weaken_cenv skipn].
      destruct (0 <? S (length rest)) eqn:E; [| apply Nat.ltb_ge in E; lia].
      destruct (le_lt_dec (S (length rest)) 0); [lia | reflexivity].
    + unfold weaken_rho in *; cbn [length weaken_cenv].
      destruct (S x' <? S (length rest)) eqn:Hsx; destruct (x' <? length rest) eqn:Hxlt;
        try (apply Nat.ltb_lt in Hsx; apply Nat.ltb_ge in Hxlt; lia);
        try (apply Nat.ltb_ge in Hsx; apply Nat.ltb_lt in Hxlt; lia).
      * destruct (le_lt_dec (S (length rest)) (S x')); [apply Nat.ltb_lt in Hsx; lia |].
        cbn [skipn]. specialize (IH env_b x'). rewrite Hxlt in IH.
        destruct (le_lt_dec (length rest) x'); [lia | exact IH].
      * destruct (le_lt_dec (S (length rest)) (S x')); [| apply Nat.ltb_ge in Hsx; lia].
        cbn [skipn app]. specialize (IH env_b x'). rewrite Hxlt in IH.
        destruct (le_lt_dec (length rest) x'); [exact IH | lia].
Qed.

Lemma weaken_RenEnv : forall (D : JoinDomain) (b : cbinding D) env_a env_b,
  (forall j, grade_join D = Some j -> j zero zero = zero) ->
  RenEnv (env_a ++ env_b) (weaken_cenv b env_a env_b)
    (weaken_rho (length env_a)) (vec_insert_zero (length env_a)).
Proof.
  intros D b env_a env_b Hjz. induction env_a as [| e0 rest IH].
  - cbn. constructor.
    + constructor.
      * apply weaken_RenSpec; [exact Hjz | lia].
      * intros x e Hl. exists e; split; [exact Hl |].
        rewrite ren_cty_comp. apply ren_cty_ext; intro y; unfold weaken_rho; cbn; reflexivity.
    + intros x e Hl. exists e; repeat split; [exact Hl | |].
      * rewrite ren_cty_comp. apply ren_cty_ext; intro y; unfold weaken_rho; cbn; reflexivity.
      * intros row Hrow Hal; exists row; split; assumption.
  - constructor.
    + constructor.
      * rewrite weaken_cenv_length, length_app; apply weaken_RenSpec; [exact Hjz | cbn; lia].
      * intros [| x'] e Hl; cbn in Hl.
        -- inversion Hl; subst; cbn.
           eexists; split; [reflexivity |].
           cbn [cannotation].
           rewrite lift_as_weaken_rho, !ren_cty_comp.
           apply ren_cty_ext; intro y; unfold weaken_rho; cbn.
           destruct (y <? length rest) eqn:E; rw_nat_bool; reflexivity.
        -- destruct (rte_lookup _ _ _ _ (re_type IH) x' e Hl) as [e' [Hl' Heq]].
           unfold weaken_rho in *; cbn.
           destruct (S x' <? S (length rest)) eqn:Hsx; destruct (x' <? length rest) eqn:Hxlt;
             try (apply Nat.ltb_lt in Hsx; apply Nat.ltb_ge in Hxlt; lia);
             try (apply Nat.ltb_ge in Hsx; apply Nat.ltb_lt in Hxlt; lia).
           ++ exists e'; split; [exact Hl' |].
              transitivity (ren_cty S (ren_cty (plus (S x')) (cannotation e')));
                [ rewrite ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity
                | rewrite Heq, !ren_cty_comp; apply ren_cty_ext; intro y; cbn;
                  destruct (S x' + y <? length rest) eqn:E1; rw_nat_bool; reflexivity ].
           ++ exists e'; split; [exact Hl' |].
              transitivity (ren_cty S (ren_cty (plus (S (S x'))) (cannotation e')));
                [ rewrite ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity
                | rewrite Heq, !ren_cty_comp; apply ren_cty_ext; intro y; cbn;
                  destruct (S x' + y <? length rest) eqn:E1; rw_nat_bool; reflexivity ].
    + intros [| x'] e Hl; cbn in Hl.
      * inversion Hl; subst; cbn.
        eexists; repeat split.
        -- cbn [cannotation]. rewrite lift_as_weaken_rho, !ren_cty_comp.
           apply ren_cty_ext; intro y; unfold weaken_rho; cbn.
           destruct (y <? length rest) eqn:E; rw_nat_bool; reflexivity.
        -- intros row Hrow Hal. exists (vec_insert_zero (length rest) row). split.
           ++ rewrite lift_as_weaken_rho. eapply ren_ctype_demand; [exact (re_type IH) | exact Hrow].
           ++ apply vec_insert_zero_allows;
                [pose proof (ctype_demand_length D _ _ _ Hrow); rewrite length_app in *; lia
                |pose proof (ctype_demand_length D _ _ _ Hrow); pose proof (vec_allows_length D _ _ Hal); lia
                |exact Hal].
      * destruct (re_uses IH x' e Hl) as [e' [Hl' [Heq [Hvec Htd]]]].
        unfold weaken_rho in *; cbn.
        destruct (S x' <? S (length rest)) eqn:Hsx; destruct (x' <? length rest) eqn:Hxlt;
          try (apply Nat.ltb_lt in Hsx; apply Nat.ltb_ge in Hxlt; lia);
          try (apply Nat.ltb_ge in Hsx; apply Nat.ltb_lt in Hxlt; lia).
        -- exists e'; repeat split; [exact Hl' | | | exact Htd].
           ++ transitivity (ren_cty S (ren_cty (plus (S x')) (cannotation e')));
                [ rewrite ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity
                | rewrite Heq, !ren_cty_comp; apply ren_cty_ext; intro y; cbn;
                  destruct (S x' + y <? length rest) eqn:E1; rw_nat_bool; reflexivity ].
           ++ transitivity (zero :: vec_zero (S x') ++ ctype_uses e');
                [reflexivity | rewrite Hvec; reflexivity].
        -- exists e'; repeat split; [exact Hl' | | | exact Htd].
           ++ transitivity (ren_cty S (ren_cty (plus (S (S x'))) (cannotation e')));
                [ rewrite ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity
                | rewrite Heq, !ren_cty_comp; apply ren_cty_ext; intro y; cbn;
                  destruct (S x' + y <? length rest) eqn:E1; rw_nat_bool; reflexivity ].
           ++ transitivity (zero :: vec_zero (S (S x')) ++ ctype_uses e');
                [reflexivity | rewrite Hvec; reflexivity].
Qed.

Theorem core_weakening : forall (D : JoinDomain) (b : cbinding D) env_a env_b t j,
  (forall j0, grade_join D = Some j0 -> j0 zero zero = zero) ->
  CoreDerives (env_a ++ env_b) t j ->
  CoreDerives (weaken_cenv b env_a env_b) (lift_cterm (length env_a) 1 t)
    {| cresult_type := lift_cty (length env_a) 1 (cresult_type j);
       ccomp_demand := vec_insert_zero (length env_a) (ccomp_demand j);
       ctype_demand_row := vec_insert_zero (length env_a) (ctype_demand_row j) |}.
Proof.
  intros D b env_a env_b t j Hjz H.
  rewrite lift_as_weaken_rho.
  replace (lift_cterm (length env_a) 1 t) with (ren_cterm (weaken_rho (length env_a)) t).
  - eapply ren_core_derives; [apply weaken_RenEnv; exact Hjz | exact H].
  - unfold lift_cterm.
    assert (Hext : forall rho1 rho2 (tm : cterm D), (forall x, rho1 x = rho2 x) -> ren_cterm rho1 tm = ren_cterm rho2 tm).
    { intros rho1 rho2 tm. revert rho1 rho2.
      induction tm using cterm_ind_nested; intros r1 r2 Hext; cbn;
        try reflexivity;
        try (rewrite Hext; reflexivity);
        try (rewrite (ren_cidx_ext D _ _ i Hext); reflexivity);
        try (rewrite (ren_cty_ext D _ _ T Hext); reflexivity);
        try solve [f_equal; try (apply ren_cty_ext; exact Hext); try (apply IHtm; exact Hext);
                   try (apply IHtm1; exact Hext); try (apply IHtm2; exact Hext); try (apply IHtm3; exact Hext)].
      - f_equal; [apply ren_cty_ext; exact Hext | apply IHtm; intros [| z]; cbn; auto].
      - f_equal; [apply ren_cty_ext; exact Hext | apply IHtm1; exact Hext | apply IHtm2; intros [| z]; cbn; auto].
      - f_equal; [apply ren_cty_ext; exact Hext | apply ren_cty_ext; intros [| z]; cbn; auto |
                  apply IHtm1; exact Hext | apply IHtm2; exact Hext].
      - f_equal; [apply ren_cty_ext; intros [| z]; cbn; auto | apply IHtm1; exact Hext |
                  apply IHtm2; intros [| [| z]]; cbn; auto].
      - f_equal; [apply ren_cty_ext; intros [| z]; cbn; auto | apply IHtm1; exact Hext |
                  apply IHtm2; intros [| z]; cbn; auto].
      - f_equal; [apply ren_cty_ext; intros [| z]; cbn; auto | apply IHtm1; exact Hext |
                  apply IHtm2; intros [| z]; cbn; auto | apply IHtm3; intros [| z]; cbn; auto].
      - f_equal. induction fields as [| [[[fn fg] ft] fv] rest IHf]; cbn; [reflexivity |].
        inversion H0; subst; cbn in H3.
        rewrite (ren_cty_ext D _ _ ft Hext), (H3 _ _ Hext), (IHf H4). reflexivity.
      - f_equal; [apply ren_cty_ext; exact Hext | apply IHtm1; exact Hext |].
        match goal with
        | |- ren_cterm (Nat.iter ?n ren_shift ?r1) _ = ren_cterm (Nat.iter ?n ren_shift ?r2) _ =>
            apply IHtm2; induction n as [| k IHk];
              [exact Hext
              |intros [| z]; [reflexivity |
                 change (Nat.iter (S k) ren_shift r1 (S z)) with (S (Nat.iter k ren_shift r1 z));
                 change (Nat.iter (S k) ren_shift r2 (S z)) with (S (Nat.iter k ren_shift r2 z));
                 f_equal; apply IHk]]
        end.
      - f_equal; [apply ren_cty_ext; intros [| z]; cbn; auto | apply IHtm1; exact Hext |
                  apply IHtm2; exact Hext | apply IHtm3; intros [| [| z]]; cbn; auto]. }
    apply Hext. intro x. unfold ren_lift, weaken_rho. destruct (x <? length env_a); [reflexivity | lia].
Qed.

Theorem core_weakening_erasure : forall (D : JoinDomain) (b : cbinding D) env_a env_b t j,
  ErasureDomain D ->
  CoreDerives (env_a ++ env_b) t j ->
  CoreDerives (weaken_cenv b env_a env_b) (lift_cterm (length env_a) 1 t)
    {| cresult_type := lift_cty (length env_a) 1 (cresult_type j);
       ccomp_demand := vec_insert_zero (length env_a) (ccomp_demand j);
       ctype_demand_row := vec_insert_zero (length env_a) (ctype_demand_row j) |}.
Proof.
  intros D b env_a env_b t j ED H.
  apply core_weakening; [apply join_zero_zero_of_erasure; exact ED | exact H].
Qed.

(* Exchange *)

Definition swap_rho (k x : nat) : nat :=
  if x =? k then S k else if x =? S k then k else x.

Lemma swap_rho_involutive : forall k x, swap_rho k (swap_rho k x) = x.
Proof.
  intros k x. unfold swap_rho.
  destruct (Nat.eq_dec x k) as [-> | H1].
  - rewrite Nat.eqb_refl.
    destruct (S k =? k) eqn:E1; [apply Nat.eqb_eq in E1; lia |].
    rewrite Nat.eqb_refl. reflexivity.
  - assert (Hne1 : (x =? k) = false) by (apply Nat.eqb_neq; exact H1).
    rewrite Hne1. destruct (Nat.eq_dec x (S k)) as [-> | H2].
    + rewrite Nat.eqb_refl, Nat.eqb_refl. reflexivity.
    + assert (Hne2 : (x =? S k) = false) by (apply Nat.eqb_neq; exact H2).
      rewrite Hne2, Hne1, Hne2. reflexivity.
Qed.

Lemma vec_swap_length : forall (D : JoinDomain) k (u : list (grade D)),
  length (vec_swap k u) = length u.
Proof.
  intros D k. induction k as [| k IH]; intros [| a [| b u']]; cbn; try reflexivity; f_equal; apply IH.
Qed.

Lemma vec_swap_zero : forall (D : JoinDomain) k n,
  vec_swap (D := D) k (vec_zero n) = vec_zero n.
Proof.
  intros D k. induction k as [| k IH]; intros [| [| n']]; cbn; try reflexivity; f_equal; first [exact (IH 0) | exact (IH (S n'))].
Qed.

Lemma vec_swap_single : forall (D : JoinDomain) k n x q,
  S k < n -> x < n ->
  vec_swap (D := D) k (vec_single n x q) = vec_single n (swap_rho k x) q.
Proof.
  intros D k. induction k as [| k IH]; intros n x q Hkn Hxn; unfold swap_rho in *; cbn.
  - destruct n as [| [| n']]; [lia | lia |].
    destruct x as [| [| x']]; cbn; [reflexivity | reflexivity | f_equal; f_equal; reflexivity].
  - destruct n as [| n']; [lia |].
    destruct x as [| x']; cbn; [f_equal; apply vec_swap_zero |].
    destruct n' as [| n'']; [lia |].
    destruct x' as [| x'']; cbn.
    + f_equal. change (q :: vec_zero n'') with (vec_single (S n'') 0 q).
      rewrite (IH (S n'') 0 q ltac:(lia) ltac:(lia)). unfold swap_rho.
      destruct (0 =? k) eqn:E1; [reflexivity | cbn; reflexivity].
    + f_equal. change (zero :: vec_single n'' x'' q) with (vec_single (S n'') (S x'') q).
      rewrite (IH (S n'') (S x'') q ltac:(lia) ltac:(lia)). unfold swap_rho.
      destruct (S x'' =? k) eqn:E1; [reflexivity |].
      destruct (S x'' =? S k) eqn:E2; destruct (x'' =? k) eqn:E3;
        [reflexivity
        |apply Nat.eqb_eq in E2; apply Nat.eqb_neq in E3; lia
        |apply Nat.eqb_neq in E2; apply Nat.eqb_eq in E3; lia
        |reflexivity].
Qed.

Lemma vec_swap_add : forall (D : JoinDomain) k (u v : list (grade D)),
  length u = length v ->
  vec_swap k (vec_add u v) = vec_add (vec_swap k u) (vec_swap k v).
Proof.
  intros D k. induction k as [| k IH]; intros [| a1 u'] [| b1 v'] Hlen;
    cbn in *; try discriminate; try reflexivity.
  - destruct u' as [| a2 u''], v' as [| b2 v'']; cbn in *; try discriminate; reflexivity.
  - destruct u' as [| a2 u''], v' as [| b2 v'']; cbn in *; try discriminate;
      [f_equal; exact (IH [] [] eq_refl) | f_equal; apply (IH (a2 :: u'') (b2 :: v'')); cbn; lia].
Qed.

Lemma vec_swap_scale : forall (D : JoinDomain) k (q : grade D) u,
  vec_swap k (vec_scale q u) = vec_scale q (vec_swap k u).
Proof.
  intros D k. induction k as [| k IH]; intros q [| a u']; cbn; try reflexivity.
  - destruct u' as [| b u'']; cbn; reflexivity.
  - destruct u' as [| b u'']; cbn; f_equal; [exact (IH q []) | exact (IH q (b :: u''))].
Qed.

Lemma vec_swap_join : forall (D : JoinDomain) k (j : grade D -> grade D -> grade D) u v,
  length u = length v ->
  vec_swap k (vec_join j u v) = vec_join j (vec_swap k u) (vec_swap k v).
Proof.
  intros D k j. induction k as [| k IH]; intros [| a1 u'] [| b1 v'] Hlen;
    cbn in *; try discriminate; try reflexivity.
  - destruct u' as [| a2 u''], v' as [| b2 v'']; cbn in *; try discriminate; reflexivity.
  - destruct u' as [| a2 u''], v' as [| b2 v'']; cbn in *; try discriminate;
      [f_equal; exact (IH [] [] eq_refl) | f_equal; apply (IH (a2 :: u'') (b2 :: v'')); cbn; lia].
Qed.

Lemma vec_swap_allows : forall (D : JoinDomain) k (u v : list (grade D)),
  vec_allows u v -> vec_allows (vec_swap k u) (vec_swap k v).
Proof.
  intros D k. induction k as [| k IH]; intros u v Hal.
  - destruct Hal as [| a b u1 v1 Hab Hal1]; [constructor |].
    destruct Hal1 as [| a2 b2 u2 v2 Hab2 Hal2]; cbn; constructor; auto; constructor; auto.
  - destruct Hal as [| a b u1 v1 Hab Hal1]; [constructor |].
    destruct Hal1 as [| a2 b2 u2 v2 Hab2 Hal2]; cbn; constructor;
      [exact Hab | exact (IH [] [] (Forall2_nil _)) | exact Hab | apply (IH (a2 :: u2) (b2 :: v2)); constructor; assumption].
Qed.

Lemma vec_swap_nth : forall (D : JoinDomain) k u i,
  S k < length u -> i < length u ->
  nth_grade (D := D) (vec_swap k u) (swap_rho k i) = nth_grade u i.
Proof.
  intros D k. induction k as [| k IH]; intros [| a [| b u']] i Hku Hi; cbn in *; try lia; unfold swap_rho in *.
  - destruct i as [| [| i']]; cbn; reflexivity.
  - destruct i as [| i']; cbn; [reflexivity |].
    specialize (IH (b :: u') i' ltac:(cbn; lia) ltac:(cbn; lia)).
    unfold swap_rho in IH.
    destruct (i' =? k) eqn:E1; [exact IH |].
    destruct (i' =? S k) eqn:E2; exact IH.
Qed.

Lemma vec_swap_is_zero : forall (D : JoinDomain) k (u : list (grade D)),
  vec_is_zero u = true -> vec_is_zero (vec_swap k u) = true.
Proof.
  intros D k. induction k as [| k IH]; intros u Hz; unfold vec_is_zero in *; cbn in *.
  - destruct u as [| a [| b u']]; cbn in *; [exact Hz | exact Hz |].
    rewrite !andb_true_iff in Hz |- *; tauto.
  - destruct u as [| a [| b u']]; cbn in *; [exact Hz | |].
    + rewrite andb_true_iff in Hz |- *; destruct Hz as [Ha _]; split; [exact Ha | exact (IH [] eq_refl)].
    + rewrite andb_true_iff in Hz |- *; destruct Hz as [Ha Hb]; split; [exact Ha | apply (IH (b :: u')); exact Hb].
Qed.

Lemma swap_RenSpec : forall (D : JoinDomain) k n,
  S k < n ->
  RenSpec D (swap_rho k) (vec_swap k) n n.
Proof.
  intros D k n Hkn. constructor.
  - apply vec_swap_zero.
  - intros x q Hx. apply vec_swap_single; assumption.
  - intros u v Hu Hv. apply vec_swap_add; lia.
  - intros q u Hu. apply vec_swap_scale.
  - intros j u v _ Hu Hv. apply vec_swap_join; lia.
  - intros u v Hu Hv Hal. apply vec_swap_allows; exact Hal.
  - intros u Hu. rewrite vec_swap_length; exact Hu.
  - intros u i Hu Hi. apply vec_swap_nth; lia.
  - intros u Hu Hz. apply vec_swap_is_zero; exact Hz.
Qed.

(* Context alpha-equivalence invariance for CIdxDemand and CTypeDemand *)

Definition cenv_alpha_eq {D : JoinDomain} (env1 env2 : cenv D) : Prop :=
  Forall2 (fun e1 e2 => cty_alpha_eq (cannotation e1) (cannotation e2)) env1 env2.

Lemma cenv_alpha_eq_refl : forall (D : JoinDomain) (env : cenv D),
  cenv_alpha_eq env env.
Proof.
  intros D env. induction env; constructor; [apply cty_alpha_eq_refl | exact IHenv].
Qed.

Lemma cenv_alpha_eq_length : forall (D : JoinDomain) (env1 env2 : cenv D),
  cenv_alpha_eq env1 env2 -> length env1 = length env2.
Proof.
  intros D env1 env2 H. induction H; cbn; congruence.
Qed.

Lemma cenv_alpha_eq_lookup : forall (D : JoinDomain) (env1 env2 : cenv D) x e1,
  cenv_alpha_eq env1 env2 ->
  clookup env1 x = Some e1 ->
  exists e2, clookup env2 x = Some e2 /\ cty_alpha_eq (cannotation e1) (cannotation e2).
Proof.
  intros D env1 env2 x e1 H. revert x e1.
  induction H; intros [| x'] e1 Hl; cbn in Hl; try discriminate.
  - inversion Hl; subst; exists y; split; [reflexivity | exact H].
  - apply IHForall2; exact Hl.
Qed.

Lemma CIdxDemand_alpha_env : forall (D : JoinDomain) (env1 env2 : cenv D) i d,
  cenv_alpha_eq env1 env2 ->
  CIdxDemand env1 i d ->
  CIdxDemand env2 i d.
Proof.
  intros D env1 env2 i d Ha H. revert env2 Ha.
  induction H; intros env2 Ha; try (rewrite (cenv_alpha_eq_length D _ env2 Ha) in *).
  - destruct (cenv_alpha_eq_lookup D _ _ _ _ Ha H) as [e2 [Hl2 He2]].
    eapply CIdxDemandVar; [exact Hl2 | eapply cty_alpha_eq_trans; [apply cty_alpha_eq_sym; exact He2 | exact H0]].
  - constructor.
  - constructor; [apply IHCIdxDemand1 | apply IHCIdxDemand2]; exact Ha.
  - constructor; apply IHCIdxDemand; exact Ha.
  - destruct (cenv_alpha_eq_lookup D _ _ _ _ Ha H) as [e2 [Hl2 He2]].
    eapply CIdxDemandUnbox; [exact Hl2 | eapply cty_alpha_eq_trans; [apply cty_alpha_eq_sym; exact He2 | exact H0]].
  - destruct (cenv_alpha_eq_lookup D _ _ _ _ Ha H) as [e2 [Hl2 He2]].
    eapply CIdxDemandFst; [exact Hl2 | eapply cty_alpha_eq_trans; [apply cty_alpha_eq_sym; exact He2 | exact H0]].
  - destruct (cenv_alpha_eq_lookup D _ _ _ _ Ha H) as [e2 [Hl2 He2]].
    eapply CIdxDemandSnd; [exact Hl2 | eapply cty_alpha_eq_trans; [apply cty_alpha_eq_sym; exact He2 | exact H0]].
  - destruct (cenv_alpha_eq_lookup D _ _ _ _ Ha H) as [e2 [Hl2 He2]].
    eapply CIdxDemandCase with (A := A) (B := B) (dl := dl) (dr := dr);
      [exact Hl2 | | | | exact H3].
    + eapply cty_alpha_eq_trans; [apply ren_cty_alpha_eq, cty_alpha_eq_sym; exact He2 | exact H0].
    + apply IHCIdxDemand1; constructor; [apply cty_alpha_eq_refl | exact Ha].
    + apply IHCIdxDemand2; constructor; [apply cty_alpha_eq_refl | exact Ha].
Qed.

Lemma CTypeDemand_alpha_env : forall (D : JoinDomain) (env1 env2 : cenv D) T d,
  cenv_alpha_eq env1 env2 ->
  CTypeDemand env1 T d ->
  CTypeDemand env2 T d.
Proof.
  intros D env1 env2 T d Ha H. revert env2 Ha.
  induction H using CTypeDemand_ind_mut with
    (P := fun env1 T d _ => forall env2, cenv_alpha_eq env1 env2 -> CTypeDemand env2 T d)
    (P0 := fun env1 fs df _ => forall env2, cenv_alpha_eq env1 env2 -> CRecordFieldDemand env2 fs df)
    (P1 := fun env1 ls dl _ => forall env2, cenv_alpha_eq env1 env2 -> CIdxListDemand env2 ls dl);
    intros env2 Ha; try (rewrite (cenv_alpha_eq_length D _ _ Ha) in *);
    try solve [constructor; try (eapply CIdxDemand_alpha_env; eassumption);
               try (apply IHCTypeDemand; exact Ha);
               try (apply IHCTypeDemand1; exact Ha);
               try (apply IHCTypeDemand2; exact Ha);
               try (apply IHCTypeDemand0; exact Ha)].
  - match goal with
    | Hl : clookup _ _ = Some _, Hc : cty_alpha_eq _ _ |- _ =>
        destruct (cenv_alpha_eq_lookup D _ _ _ _ Ha Hl) as [e2 [Hl2 He2]];
        eapply CTypeTVar; [exact Hl2 | eapply cty_alpha_eq_trans; [apply cty_alpha_eq_sym; exact He2 | exact Hc]]
    end.
  - match goal with
    | Hl : clookup _ _ = Some _, Hc : cty_alpha_eq _ _ |- _ =>
        destruct (cenv_alpha_eq_lookup D _ _ _ _ Ha Hl) as [e2 [Hl2 He2]];
        eapply CTypeTUnbox; [exact Hl2 | eapply cty_alpha_eq_trans; [apply cty_alpha_eq_sym; exact He2 | exact Hc]]
    end.
  - eapply CTypePi; [apply IHCTypeDemand1; exact Ha | | assumption].
    apply IHCTypeDemand2; constructor; [apply cty_alpha_eq_refl | exact Ha].
  - eapply CTypeSigma; [apply IHCTypeDemand1; exact Ha | | assumption].
    apply IHCTypeDemand2; constructor; [apply cty_alpha_eq_refl | exact Ha].
Qed.

(* Strengthening at 0 for CIdxDemand and CTypeDemand when lifting *)

Lemma vec_remove_length : forall (D : JoinDomain) k (u : list (grade D)),
  k < length u -> length (vec_remove k u) = length u - 1.
Proof.
  intros D k. induction k as [| k IH]; intros [| a u'] Hk; cbn in *; try lia; rewrite (IH u' ltac:(lia)); lia.
Qed.

Lemma vec_remove_zero : forall (D : JoinDomain) k n,
  k < S n -> vec_remove (D := D) k (vec_zero (S n)) = vec_zero n.
Proof.
  intros D k. induction k as [| k IH]; intros n Hk; cbn; [reflexivity |].
  destruct n as [| n']; [lia | cbn; f_equal; apply IH; lia].
Qed.

Lemma vec_remove_single_weaken : forall (D : JoinDomain) k n x q,
  k <= n -> x < n ->
  vec_remove (D := D) k (vec_single (S n) (weaken_rho k x) q) = vec_single n x q.
Proof.
  intros D k. induction k as [| k IH]; intros n x q Hkn Hxn; unfold weaken_rho in *; cbn.
  - reflexivity.
  - destruct n as [| n']; [lia |].
    destruct x as [| x'];
      [destruct (0 <? S k) eqn:E; [| apply Nat.ltb_ge in E; lia];
       cbn [vec_single vec_remove]; rewrite vec_remove_zero; [reflexivity | lia] |].
    destruct (S x' <? S k) eqn:Hsk; destruct (x' <? k) eqn:Hxk;
      try (apply Nat.ltb_lt in Hsk; apply Nat.ltb_ge in Hxk; lia);
      try (apply Nat.ltb_ge in Hsk; apply Nat.ltb_lt in Hxk; lia);
      cbn; f_equal;
      (transitivity (vec_remove k (vec_single (S n') (weaken_rho k x') q));
       [unfold weaken_rho; rewrite Hxk; reflexivity | apply IH; lia]).
Qed.

Lemma vec_remove_add : forall (D : JoinDomain) k (u v : list (grade D)),
  k < length u -> length u = length v ->
  vec_remove k (vec_add u v) = vec_add (vec_remove k u) (vec_remove k v).
Proof.
  intros D k. induction k as [| k IH]; intros [| a u'] [| b v'] Hk Hlen; cbn in *; try lia;
    [reflexivity | f_equal; apply IH; lia].
Qed.

Lemma vec_remove_scale : forall (D : JoinDomain) k (q : grade D) u,
  k < length u ->
  vec_remove k (vec_scale q u) = vec_scale q (vec_remove k u).
Proof.
  intros D k. induction k as [| k IH]; intros q [| a u'] Hk; cbn in *; try lia; [reflexivity | f_equal; apply IH; lia].
Qed.

Lemma vec_remove_join : forall (D : JoinDomain) k (j : grade D -> grade D -> grade D) u v,
  k < length u -> length u = length v ->
  vec_remove k (vec_join j u v) = vec_join j (vec_remove k u) (vec_remove k v).
Proof.
  intros D k j. induction k as [| k IH]; intros [| a u'] [| b v'] Hk Hlen; cbn in *; try lia;
    [reflexivity | f_equal; apply IH; lia].
Qed.

Lemma BranchVec_remove : forall (D : JoinDomain) k (u1 u2 u : list (grade D)),
  k < length u1 -> length u1 = length u2 ->
  BranchVec u1 u2 u -> BranchVec (vec_remove k u1) (vec_remove k u2) (vec_remove k u).
Proof.
  intros D k u1 u2 u Hk Hlen Hbr. unfold BranchVec in *.
  destruct (grade_join D) as [j |]; [subst u; apply vec_remove_join; assumption |].
  destruct Hbr as [-> ->]; split; reflexivity.
Qed.

Lemma lift_cidx_as_weaken : forall (D : JoinDomain) k (i : cidx D),
  lift_cidx k 1 i = ren_cidx (weaken_rho k) i.
Proof.
  intros D k i. unfold lift_cidx. apply ren_cidx_ext.
  intro x. unfold ren_lift, weaken_rho. destruct (x <? k); [reflexivity | lia].
Qed.

Lemma lift_cidx_inv_var : forall (D : JoinDomain) k (i0 : cidx D) x,
  ren_cidx (weaken_rho k) i0 = CIdxVar x ->
  exists x0, i0 = CIdxVar x0 /\ x = weaken_rho k x0.
Proof. intros D k i0 x H; destruct i0; cbn in H; try discriminate; inversion H; eauto. Qed.

Lemma strengthen_weaken_cidx_demand : forall (D : JoinDomain) (b : cbinding D) env_a env_b i d,
  CIdxDemand (weaken_cenv b env_a env_b) (ren_cidx (weaken_rho (length env_a)) i) d ->
  CIdxDemand (env_a ++ env_b) i (vec_remove (length env_a) d).
Proof.
  intros D b env_a env_b i. revert b env_a env_b.
  induction i; intros bnd env_a env_b d H; cbn in H.
  - (* CIdxVar *)
    inversion H; subst.
    (* look up x in env_a ++ env_b *)
    assert (Hl : exists e0, clookup (env_a ++ env_b) x = Some e0 /\ cty_alpha_eq (cannotation e0) CNat).
    { clear -H1 H2. revert env_b x e H1 H2.
      induction env_a as [| e0 rest IH]; intros env_b x e H1 H2; cbn in *.
      - unfold weaken_rho in H1; cbn in H1. exists e; split; assumption.
      - destruct x as [| x'].
        + unfold weaken_rho in H1; cbn in H1. inversion H1; subst; cbn in H2.
          rewrite lift_as_weaken_rho in H2. apply ren_cty_eq_CNat in H2. exists e0; split; [reflexivity | exact H2].
        + unfold weaken_rho in H1; cbn in H1.
          destruct (S x' <? S (length rest)) eqn:Hsx; destruct (x' <? length rest) eqn:Hxlt;
            try (apply Nat.ltb_lt in Hsx; apply Nat.ltb_ge in Hxlt; lia);
            try (apply Nat.ltb_ge in Hsx; apply Nat.ltb_lt in Hxlt; lia).
          * destruct (IH env_b x' e) as [e1 [Hl1 Ha1]]; [unfold weaken_rho; rewrite Hxlt; exact H1 | exact H2 |].
            exists e1; split; exact Hl1 || exact Ha1.
          * destruct (IH env_b x' e) as [e1 [Hl1 Ha1]]; [unfold weaken_rho; rewrite Hxlt; exact H1 | exact H2 |].
            exists e1; split; exact Hl1 || exact Ha1. }
    destruct Hl as [e0 [Hl0 Ha0]].
    rewrite weaken_cenv_length.
    rewrite <- length_app, vec_remove_single_weaken;
      [eapply CIdxDemandVar; [exact Hl0 | exact Ha0]
      |(try rewrite length_app in *); lia
      |eapply clookup_lt_length; exact Hl0].
  - (* CIdxLit *)
    inversion H; subst. rewrite weaken_cenv_length. rewrite <- length_app, vec_remove_zero; [constructor | (try rewrite length_app in *); lia].
  - (* CIdxAdd *)
    inversion H; subst.
    pose proof (cidx_demand_length D _ _ _ H2) as Hdl.
    pose proof (cidx_demand_length D _ _ _ H4) as Hdr.
    rewrite weaken_cenv_length in Hdl, Hdr.
    rewrite vec_remove_add; [| lia | lia].
    apply CIdxDemandAdd; [apply (IHi1 bnd _ _ _ H2) | apply (IHi2 bnd _ _ _ H4)].
  - (* CIdxProm *)
    inversion H; subst.
    match goal with
    | Hd : CIdxDemand _ _ _ |- _ =>
        pose proof (cidx_demand_length D _ _ _ Hd) as Hdi;
        rewrite weaken_cenv_length in Hdi;
        rewrite vec_remove_scale; [apply CIdxDemandProm; apply (IHi bnd _ _ _ Hd) | lia]
    end.
  - (* CIdxUnbox *)
    inversion H; subst.
    assert (Hl : exists e0, clookup (env_a ++ env_b) b = Some e0 /\ cty_alpha_eq (cannotation e0) (CBox q CNat)).
    { clear -H1 H2. revert env_b b e H1 H2.
      induction env_a as [| e0 rest IH]; intros env_b b0 e H1 H2; cbn in *.
      - unfold weaken_rho in H1; cbn in H1. exists e; split; assumption.
      - destruct b0 as [| x'].
        + unfold weaken_rho in H1; cbn in H1. inversion H1; subst; cbn in H2.
          rewrite lift_as_weaken_rho in H2. apply ren_cty_eq_CBox_Nat in H2. exists e0; split; [reflexivity | exact H2].
        + unfold weaken_rho in H1; cbn in H1.
          destruct (S x' <? S (length rest)) eqn:Hsx; destruct (x' <? length rest) eqn:Hxlt;
            try (apply Nat.ltb_lt in Hsx; apply Nat.ltb_ge in Hxlt; lia);
            try (apply Nat.ltb_ge in Hsx; apply Nat.ltb_lt in Hxlt; lia);
            destruct (IH env_b x' e) as [e1 [Hl1 Ha1]]; try (unfold weaken_rho; rewrite Hxlt; exact H1); try exact H2;
            exists e1; split; assumption. }
    destruct Hl as [e0 [Hl0 Ha0]].
    rewrite weaken_cenv_length, <- length_app, vec_remove_single_weaken;
      [eapply CIdxDemandUnbox; [exact Hl0 | exact Ha0]
      |(try rewrite length_app in *); lia
      |eapply clookup_lt_length; exact Hl0].
  - (* CIdxFst *)
    inversion H; subst.
    assert (Hl : exists e0 z' snd', clookup (env_a ++ env_b) p = Some e0 /\ cty_alpha_eq (cannotation e0) (CSigma z' r CNat snd')).
    { clear -H1 H2. revert env_b p e z r snd_ty H1 H2.
      induction env_a as [| e0 rest IH]; intros env_b p e z r snd_ty H1 H2; cbn in *.
      - unfold weaken_rho in H1; cbn in H1. exists e, z, snd_ty; split; assumption.
      - destruct p as [| x'].
        + unfold weaken_rho in H1; cbn in H1. inversion H1; subst; cbn in H2.
          rewrite lift_as_weaken_rho in H2.
          destruct (ren_cty_eq_CSigma_FstNat D _ _ _ _ _ H2) as [z' [snd' Hs']].
          exists e0, z', snd'; split; [reflexivity | exact Hs'].
        + unfold weaken_rho in H1; cbn in H1.
          destruct (S x' <? S (length rest)) eqn:Hsx; destruct (x' <? length rest) eqn:Hxlt;
            try (apply Nat.ltb_lt in Hsx; apply Nat.ltb_ge in Hxlt; lia);
            try (apply Nat.ltb_ge in Hsx; apply Nat.ltb_lt in Hxlt; lia);
            destruct (IH env_b x' e z r snd_ty) as [e1 [z' [snd' [Hl1 Ha1]]]];
            try (unfold weaken_rho; rewrite Hxlt; exact H1); try exact H2;
            exists e1, z', snd'; split; assumption. }
    destruct Hl as [e0 [z' [snd' [Hl0 Ha0]]]].
    rewrite weaken_cenv_length, <- length_app, vec_remove_single_weaken;
      [eapply CIdxDemandFst; [exact Hl0 | exact Ha0]
      |(try rewrite length_app in *); lia
      |eapply clookup_lt_length; exact Hl0].
  - (* CIdxSnd *)
    inversion H; subst.
    assert (Hl : exists e0 z' fst', clookup (env_a ++ env_b) p = Some e0 /\ cty_alpha_eq (cannotation e0) (CSigma z' r fst' CNat)).
    { clear -H1 H2. revert env_b p e z r fst_ty H1 H2.
      induction env_a as [| e0 rest IH]; intros env_b p e z r fst_ty H1 H2; cbn in *.
      - unfold weaken_rho in H1; cbn in H1. exists e, z, fst_ty; split; assumption.
      - destruct p as [| x'].
        + unfold weaken_rho in H1; cbn in H1. inversion H1; subst; cbn in H2.
          rewrite lift_as_weaken_rho in H2.
          destruct (ren_cty_eq_CSigma_SndNat D _ _ _ _ _ H2) as [z' [fst' Hs']].
          exists e0, z', fst'; split; [reflexivity | exact Hs'].
        + unfold weaken_rho in H1; cbn in H1.
          destruct (S x' <? S (length rest)) eqn:Hsx; destruct (x' <? length rest) eqn:Hxlt;
            try (apply Nat.ltb_lt in Hsx; apply Nat.ltb_ge in Hxlt; lia);
            try (apply Nat.ltb_ge in Hsx; apply Nat.ltb_lt in Hxlt; lia);
            destruct (IH env_b x' e z r fst_ty) as [e1 [z' [fst' [Hl1 Ha1]]]];
            try (unfold weaken_rho; rewrite Hxlt; exact H1); try exact H2;
            exists e1, z', fst'; split; assumption. }
    destruct Hl as [e0 [z' [fst' [Hl0 Ha0]]]].
    rewrite weaken_cenv_length, <- length_app, vec_remove_single_weaken;
      [eapply CIdxDemandSnd; [exact Hl0 | exact Ha0]
      |(try rewrite length_app in *); lia
      |eapply clookup_lt_length; exact Hl0].
  - (* CIdxCase *)
    inversion H; subst.
    match goal with
    | Hlk : clookup (weaken_cenv _ _ _) _ = Some _,
      Hse : cty_alpha_eq _ (CSum ?A0 ?B0),
      Hd1 : CIdxDemand ({| cbinder := 0; cannotation := ?A0; ctype_uses := _ |} :: _) _ ?dl0,
      Hd2 : CIdxDemand ({| cbinder := 0; cannotation := ?B0; ctype_uses := _ |} :: _) _ ?dr0,
      Hbv : BranchVec (tl ?dl0) (tl ?dr0) _ |- _ =>
        rename Hlk into Hlkp, Hse into Hsum_eq, Hd1 into Hdl0, Hd2 into Hdr0, Hbv into Hbr0
    end.
    assert (Hl : exists e0, clookup (env_a ++ env_b) s = Some e0 /\
                  ren_cty (plus (S (weaken_rho (length env_a) s))) (cannotation e) =
                  ren_cty (weaken_rho (length env_a)) (ren_cty (plus (S s)) (cannotation e0))).
    { clear -Hlkp. revert env_b s e Hlkp.
      induction env_a as [| e0 rest IH]; intros env_b s e Hl; cbn in *.
      - unfold weaken_rho in *; cbn in *. exists e; split; [exact Hl |].
        rewrite ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity.
      - destruct s as [| s'].
        + unfold weaken_rho in Hl; cbn in Hl. inversion Hl; subst; cbn.
          exists e0; split; [reflexivity |].
          rewrite lift_as_weaken_rho, !ren_cty_comp; apply ren_cty_ext; intro y; unfold weaken_rho; cbn.
          destruct (y <? length rest) eqn:E; rw_nat_bool; reflexivity.
        + unfold weaken_rho in Hl; cbn in Hl.
          destruct (S s' <? S (length rest)) eqn:Hss; destruct (s' <? length rest) eqn:Hslt;
            try (apply Nat.ltb_lt in Hss; apply Nat.ltb_ge in Hslt; lia);
            try (apply Nat.ltb_ge in Hss; apply Nat.ltb_lt in Hslt; lia).
          * destruct (IH env_b s' e ltac:(unfold weaken_rho; rewrite Hslt; exact Hl)) as [e1 [Hl1 Heq]].
            exists e1; split; [exact Hl1 |].
            transitivity (ren_cty S (ren_cty (fun m : nat => S (weaken_rho (length rest) s' + m)) (cannotation e)));
              [ rewrite ren_cty_comp; apply ren_cty_ext; intro y; unfold weaken_rho; rewrite Hslt, Hss; cbn; reflexivity
              | rewrite Heq, !ren_cty_comp; apply ren_cty_ext; intro y; unfold weaken_rho; cbn;
                destruct (S s' + y <? length rest) eqn:E; rw_nat_bool; reflexivity ].
          * destruct (IH env_b s' e ltac:(unfold weaken_rho; rewrite Hslt; exact Hl)) as [e1 [Hl1 Heq]].
            exists e1; split; [exact Hl1 |].
            transitivity (ren_cty S (ren_cty (fun m : nat => S (weaken_rho (length rest) s' + m)) (cannotation e)));
              [ rewrite ren_cty_comp; apply ren_cty_ext; intro y; unfold weaken_rho; rewrite Hslt, Hss; cbn; reflexivity
              | rewrite Heq, !ren_cty_comp; apply ren_cty_ext; intro y; unfold weaken_rho; cbn;
                destruct (S s' + y <? length rest) eqn:E; rw_nat_bool; reflexivity ]. }
    destruct Hl as [e0 [Hl0 Heq]].
    unfold cty_alpha_eq in Hsum_eq; rewrite Heq, erase_hints_ren in Hsum_eq.
    destruct (ren_cty (plus (S s)) (cannotation e0)) as [| | | | | | | | | | A0 B0 | |] eqn:Hsum;
      cbn in Hsum_eq; try discriminate.
    inversion Hsum_eq as [[HeqA HeqB]].
    pose proof (cidx_demand_length D _ _ _ Hdl0) as Hdl; cbn in Hdl.
    pose proof (cidx_demand_length D _ _ _ Hdr0) as Hdr; cbn in Hdr.
    rewrite weaken_cenv_length in Hdl, Hdr.
    assert (Hdbr : length d_br = S (length (env_a ++ env_b))) by
      (rewrite (BranchVec_length D (tl dl) (tl dr) d_br); [destruct dl; cbn in *; (try rewrite length_app in *); lia | destruct dl, dr; cbn in *; lia | exact Hbr0]).
    rewrite vec_remove_add; [| rewrite vec_single_length, weaken_cenv_length; lia | rewrite vec_single_length, weaken_cenv_length, <- length_app; symmetry; exact Hdbr].
    rewrite weaken_cenv_length, <- length_app, vec_remove_single_weaken; [| (try rewrite length_app in *); lia | eapply clookup_lt_length; exact Hl0].
    assert (Hdl' : CIdxDemand ({| cbinder := 0; cannotation := A0; ctype_uses := vec_zero (length (env_a ++ env_b)) |} :: env_a ++ env_b)
                     i1 (vec_remove (S (length env_a)) dl)).
    { apply (IHi1 bnd ({| cbinder := 0; cannotation := A0; ctype_uses := vec_zero (length (env_a ++ env_b)) |} :: env_a) env_b dl).
      cbn; rewrite lift_as_weaken_rho.
      replace (ren_cidx (weaken_rho (S (length env_a))) i1) with (ren_cidx (ren_shift (weaken_rho (length env_a))) i1)
        by (apply ren_cidx_ext; intros [| y]; unfold weaken_rho; cbn;
            [destruct (0 <? S (length env_a)) eqn:E0; [reflexivity | apply Nat.ltb_ge in E0; lia]
            |destruct (S y <? S (length env_a)) eqn:E1; destruct (y <? length env_a) eqn:E2; nat_bool_hyps; try reflexivity; lia]).
      eapply CIdxDemand_alpha_env; [| exact Hdl0].
      constructor; [cbn; apply cty_alpha_eq_sym; unfold cty_alpha_eq; rewrite erase_hints_ren; exact HeqA | apply cenv_alpha_eq_refl]. }
    assert (Hdr' : CIdxDemand ({| cbinder := 0; cannotation := B0; ctype_uses := vec_zero (length (env_a ++ env_b)) |} :: env_a ++ env_b)
                     i2 (vec_remove (S (length env_a)) dr)).
    { apply (IHi2 bnd ({| cbinder := 0; cannotation := B0; ctype_uses := vec_zero (length (env_a ++ env_b)) |} :: env_a) env_b dr).
      cbn; rewrite lift_as_weaken_rho.
      replace (ren_cidx (weaken_rho (S (length env_a))) i2) with (ren_cidx (ren_shift (weaken_rho (length env_a))) i2)
        by (apply ren_cidx_ext; intros [| y]; unfold weaken_rho; cbn;
            [destruct (0 <? S (length env_a)) eqn:E0; [reflexivity | apply Nat.ltb_ge in E0; lia]
            |destruct (S y <? S (length env_a)) eqn:E1; destruct (y <? length env_a) eqn:E2; nat_bool_hyps; try reflexivity; lia]).
      eapply CIdxDemand_alpha_env; [| exact Hdr0].
      constructor; [cbn; apply cty_alpha_eq_sym; unfold cty_alpha_eq; rewrite erase_hints_ren; exact HeqB | apply cenv_alpha_eq_refl]. }
    destruct dl as [| al dl'], dr as [| ar dr']; cbn in *; try lia.
    eapply CIdxDemandCase with (A := A0) (B := B0)
      (dl := al :: vec_remove (length env_a) dl') (dr := ar :: vec_remove (length env_a) dr');
      [exact Hl0
      |change (ren_cty (plus (S s)) (cannotation e0)) with (ren_cty (fun m : nat => S (s + m)) (cannotation e0));
       rewrite Hsum; apply cty_alpha_eq_refl
      |exact Hdl' | exact Hdr' | cbn; apply BranchVec_remove; [lia | lia | exact Hbr0]].
Qed.

Lemma strengthen_weaken_ctype_demand : forall (D : JoinDomain) (T : cty D) (b : cbinding D) env_a env_b d,
  CTypeDemand (weaken_cenv b env_a env_b) (ren_cty (weaken_rho (length env_a)) T) d ->
  CTypeDemand (env_a ++ env_b) T (vec_remove (length env_a) d).
Proof.
  intros D T. induction T using cty_ind_nested; intros bnd env_a env_b d Htd; cbn in Htd.
  - inversion Htd; subst. rewrite weaken_cenv_length, <- length_app, vec_remove_zero; [constructor | (try rewrite length_app in *); lia].
  - inversion Htd; subst. rewrite weaken_cenv_length, <- length_app, vec_remove_zero; [constructor | (try rewrite length_app in *); lia].
  - inversion Htd; subst.
    match goal with
    | H1 : CTypeDemand _ _ de, H2 : CIdxDemand _ _ dl |- _ =>
        pose proof (ctype_demand_length D _ _ _ H1) as Hde;
        pose proof (cidx_demand_length D _ _ _ H2) as Hdl;
        rewrite weaken_cenv_length in Hde, Hdl;
        rewrite vec_remove_add; [| lia | lia];
        constructor; [apply (IHT bnd); exact H1 | apply strengthen_weaken_cidx_demand with (b := bnd); exact H2]
    end.
  - inversion Htd; subst. rewrite weaken_cenv_length, <- length_app, vec_remove_zero; [constructor | (try rewrite length_app in *); lia].
  - inversion Htd; subst.
    match goal with
    | H1 : clookup _ _ = Some ?e, H2 : cty_alpha_eq _ _ |- _ =>
        assert (Hl : exists e0, clookup (env_a ++ env_b) x = Some e0 /\ cty_alpha_eq (cannotation e0) (CUniv lvl));
        [ clear -H1 H2; revert env_b x e H1 H2;
          induction env_a as [| e0 rest IH]; intros env_b x e H1 H2; cbn in *;
          [ unfold weaken_rho in H1; cbn in H1; exists e; split; assumption
          | destruct x as [| x'];
            [ unfold weaken_rho in H1; cbn in H1; inversion H1; subst; cbn in H2;
              rewrite lift_as_weaken_rho in H2; apply ren_cty_eq_CUniv in H2; exists e0; split; [reflexivity | exact H2]
            | unfold weaken_rho in H1; cbn in H1;
              destruct (S x' <? S (length rest)) eqn:Hsx; destruct (x' <? length rest) eqn:Hxlt;
                try (apply Nat.ltb_lt in Hsx; apply Nat.ltb_ge in Hxlt; lia);
                try (apply Nat.ltb_ge in Hsx; apply Nat.ltb_lt in Hxlt; lia);
                destruct (IH env_b x' e) as [e1 [Hl1 Ha1]]; try (unfold weaken_rho; rewrite Hxlt; exact H1); try exact H2;
                exists e1; split; assumption ] ]
        | destruct Hl as [e0 [Hl0 Ha0]];
          rewrite weaken_cenv_length, <- length_app, vec_remove_single_weaken;
            [eapply CTypeTVar; [exact Hl0 | exact Ha0]
            |(try rewrite length_app in *); lia
            |eapply clookup_lt_length; exact Hl0] ]
    end.
  - inversion Htd; subst.
    match goal with
    | H1 : CTypeDemand _ _ _ |- _ =>
        pose proof (ctype_demand_length D _ _ _ H1) as Hdi;
        rewrite weaken_cenv_length in Hdi;
        rewrite vec_remove_scale; [constructor; apply (IHT bnd _ _ _ H1) | lia]
    end.
  - inversion Htd; subst.
    match goal with
    | H1 : clookup _ _ = Some ?e, H2 : cty_alpha_eq _ _ |- _ =>
        assert (Hl : exists e0, clookup (env_a ++ env_b) b = Some e0 /\ cty_alpha_eq (cannotation e0) (CBox q (CUniv lvl)));
        [ clear -H1 H2; revert env_b b e H1 H2;
          induction env_a as [| e0 rest IH]; intros env_b b e H1 H2; cbn in *;
          [ unfold weaken_rho in H1; cbn in H1; exists e; split; assumption
          | destruct b as [| x'];
            [ unfold weaken_rho in H1; cbn in H1; inversion H1; subst; cbn in H2;
              rewrite lift_as_weaken_rho in H2; apply ren_cty_eq_CBox_Univ in H2; exists e0; split; [reflexivity | exact H2]
            | unfold weaken_rho in H1; cbn in H1;
              destruct (S x' <? S (length rest)) eqn:Hsx; destruct (x' <? length rest) eqn:Hxlt;
                try (apply Nat.ltb_lt in Hsx; apply Nat.ltb_ge in Hxlt; lia);
                try (apply Nat.ltb_ge in Hsx; apply Nat.ltb_lt in Hxlt; lia);
                destruct (IH env_b x' e) as [e1 [Hl1 Ha1]]; try (unfold weaken_rho; rewrite Hxlt; exact H1); try exact H2;
                exists e1; split; assumption ] ]
        | destruct Hl as [e0 [Hl0 Ha0]];
          rewrite weaken_cenv_length, <- length_app, vec_remove_single_weaken;
            [eapply CTypeTUnbox; [exact Hl0 | exact Ha0]
            |(try rewrite length_app in *); lia
            |eapply clookup_lt_length; exact Hl0] ]
    end.
  - inversion Htd; subst.
    match goal with
    | H1 : CTypeDemand (weaken_cenv _ _ _) (ren_cty _ T1) _,
      H2 : CTypeDemand (_ :: weaken_cenv _ _ _) (ren_cty _ T2) _,
      H3 : allows _ _ |- _ =>
        rename H1 into Hdom; rename H2 into Hcod; rename H3 into Hal
    end.
    pose proof (ctype_demand_length D _ _ _ Hdom) as Ha.
    pose proof (ctype_demand_length D _ _ _ Hcod) as Hb. cbn in Hb.
    rewrite weaken_cenv_length in Ha, Hb.
    match type of Hdom with CTypeDemand _ _ ?va =>
    match type of Hcod with CTypeDemand _ _ ?vb =>
      destruct vb as [| b0' b_rest]; cbn in *; [lia |];
      rewrite vec_remove_add; [| lia | lia];
      pose proof (IHT1 bnd env_a env_b va Hdom) as HT1;
      assert (HT2 : CTypeDemand ({| cbinder := x; cannotation := T1; ctype_uses := vec_remove (length env_a) va |} :: env_a ++ env_b)
                      T2 (b0' :: vec_remove (length env_a) b_rest))
    end end.
    { change (b0' :: vec_remove (length env_a) b_rest) with (vec_remove (S (length env_a)) (b0' :: b_rest)).
      match type of Hdom with CTypeDemand _ _ ?va =>
        apply (IHT2 bnd ({| cbinder := x; cannotation := T1; ctype_uses := vec_remove (length env_a) va |} :: env_a) env_b)
      end.
      cbn. rewrite lift_as_weaken_rho.
      replace (ren_cty (weaken_rho (S (length env_a))) T2) with (ren_cty (ren_shift (weaken_rho (length env_a))) T2).
      - eapply CTypeDemand_alpha_env; [| exact Hcod].
        constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl].
      - apply ren_cty_ext; intros [| y]; unfold weaken_rho; cbn;
          [destruct (0 <? S (length env_a)) eqn:E0; [reflexivity | apply Nat.ltb_ge in E0; lia]
          |destruct (S y <? S (length env_a)) eqn:E1; destruct (y <? length env_a) eqn:E2; nat_bool_hyps; try reflexivity; lia]. }
    eapply CTypePi with (b := b0' :: vec_remove (length env_a) b_rest); [exact HT1 | exact HT2 | cbn; exact Hal].
  - inversion Htd; subst.
    match goal with
    | H1 : CTypeDemand (weaken_cenv _ _ _) (ren_cty _ T1) _,
      H2 : CTypeDemand (_ :: weaken_cenv _ _ _) (ren_cty _ T2) _,
      H3 : allows _ _ |- _ =>
        rename H1 into Hdom; rename H2 into Hcod; rename H3 into Hal
    end.
    pose proof (ctype_demand_length D _ _ _ Hdom) as Ha.
    pose proof (ctype_demand_length D _ _ _ Hcod) as Hb. cbn in Hb.
    rewrite weaken_cenv_length in Ha, Hb.
    match type of Hdom with CTypeDemand _ _ ?va =>
    match type of Hcod with CTypeDemand _ _ ?vb =>
      destruct vb as [| b0' b_rest]; cbn in *; [lia |];
      rewrite vec_remove_add; [| lia | lia];
      pose proof (IHT1 bnd env_a env_b va Hdom) as HT1;
      assert (HT2 : CTypeDemand ({| cbinder := x; cannotation := T1; ctype_uses := vec_remove (length env_a) va |} :: env_a ++ env_b)
                      T2 (b0' :: vec_remove (length env_a) b_rest))
    end end.
    { change (b0' :: vec_remove (length env_a) b_rest) with (vec_remove (S (length env_a)) (b0' :: b_rest)).
      match type of Hdom with CTypeDemand _ _ ?va =>
        apply (IHT2 bnd ({| cbinder := x; cannotation := T1; ctype_uses := vec_remove (length env_a) va |} :: env_a) env_b)
      end.
      cbn. rewrite lift_as_weaken_rho.
      replace (ren_cty (weaken_rho (S (length env_a))) T2) with (ren_cty (ren_shift (weaken_rho (length env_a))) T2).
      - eapply CTypeDemand_alpha_env; [| exact Hcod].
        constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl].
      - apply ren_cty_ext; intros [| y]; unfold weaken_rho; cbn;
          [destruct (0 <? S (length env_a)) eqn:E0; [reflexivity | apply Nat.ltb_ge in E0; lia]
          |destruct (S y <? S (length env_a)) eqn:E1; destruct (y <? length env_a) eqn:E2; nat_bool_hyps; try reflexivity; lia]. }
    eapply CTypeSigma with (b := b0' :: vec_remove (length env_a) b_rest); [exact HT1 | exact HT2 | cbn; exact Hal].
  - inversion Htd; subst.
    match goal with
    | H1 : CTypeDemand _ _ _ |- _ => constructor; apply (IHT bnd); exact H1
    end.
  - inversion Htd; subst.
    match goal with
    | H1 : CTypeDemand _ (ren_cty _ T1) ?dl, H2 : CTypeDemand _ (ren_cty _ T2) ?dr |- _ =>
        pose proof (ctype_demand_length D _ _ _ H1) as Hdl;
        pose proof (ctype_demand_length D _ _ _ H2) as Hdr;
        rewrite weaken_cenv_length in Hdl, Hdr;
        rewrite vec_remove_add; [| lia | lia];
        constructor; [apply (IHT1 bnd _ _ _ H1) | apply (IHT2 bnd _ _ _ H2)]
    end.
  - inversion Htd; subst. constructor.
    match goal with
    | Hrec_top : CRecordFieldDemand _ _ _ |- _ => rename Hrec_top into Hrec0
    end.
    clear Htd. revert d Hrec0. induction fields as [| [[fn fg] ft] rest IHf]; intros d Hrec; cbn in Hrec.
    + inversion Hrec; subst. rewrite weaken_cenv_length, <- length_app, vec_remove_zero; [constructor | (try rewrite length_app in *); lia].
    + inversion H as [| ? ? HP Hrest]; subst; cbn in HP.
      inversion Hrec; subst.
      match goal with
      | H1 : CTypeDemand (weaken_cenv _ _ _) (ren_cty _ ft) _,
        H2 : CRecordFieldDemand (weaken_cenv _ _ _) (map _ rest) _ |- _ =>
          rename H1 into Hdt_sub; rename H2 into Hrec_sub
      end.
      pose proof (ctype_demand_length D _ _ _ Hdt_sub) as Hdt.
      pose proof (proj1 (record_field_and_idx_list_demand_length D) _ _ _ Hrec_sub) as Hdr.
      rewrite weaken_cenv_length in Hdt, Hdr.
      rewrite vec_remove_add; [| lia | lia].
      constructor; [apply (HP bnd); exact Hdt_sub | apply (IHf Hrest); exact Hrec_sub].
  - inversion Htd; subst. constructor.
    match goal with
    | Hidx_top : CIdxListDemand _ _ _ |- _ => rename Hidx_top into Hidx0
    end.
    clear Htd. revert d Hidx0. induction indices as [| idx rest IH]; intros d Hidx; cbn in Hidx.
    + inversion Hidx; subst. rewrite weaken_cenv_length, <- length_app, vec_remove_zero; [constructor | (try rewrite length_app in *); lia].
    + inversion Hidx; subst.
      match goal with
      | H1 : CIdxDemand (weaken_cenv _ _ _) (ren_cidx _ idx) _,
        H2 : CIdxListDemand (weaken_cenv _ _ _) (map _ rest) _ |- _ =>
          rename H1 into Hdi_sub; rename H2 into Hidx_sub
      end.
      pose proof (cidx_demand_length D _ _ _ Hdi_sub) as Hdi.
      pose proof (proj2 (record_field_and_idx_list_demand_length D) _ _ _ Hidx_sub) as Hdr.
      rewrite weaken_cenv_length in Hdi, Hdr.
      rewrite vec_remove_add; [| lia | lia].
      constructor; [apply strengthen_weaken_cidx_demand with (b := bnd); exact Hdi_sub | apply IH; exact Hidx_sub].
Qed.

Lemma strengthen_0_ctype_demand : forall (D : JoinDomain) (b : cbinding D) env (T : cty D) d,
  CTypeDemand (b :: env) (lift_cty 0 1 T) d ->
  CTypeDemand env T (tl d).
Proof.
  intros D b env T d H.
  change (tl d) with (vec_remove (length (@nil (cbinding D))) d).
  apply strengthen_weaken_ctype_demand with (b := b) (env_a := []) (env_b := env).
  rewrite lift_as_weaken_rho in H. exact H.
Qed.

Fixpoint swap_cenv {D : JoinDomain} (e2' e1' : cbinding D) (env_a env_b : cenv D) : cenv D :=
  match env_a with
  | [] => e2' :: e1' :: env_b
  | e :: rest =>
      {| cbinder := cbinder e;
         cannotation := ren_cty (swap_rho (length rest)) (cannotation e);
         ctype_uses := vec_swap (length rest) (ctype_uses e) |} :: swap_cenv e2' e1' rest env_b
  end.

Lemma swap_cenv_length : forall (D : JoinDomain) (e2' e1' : cbinding D) env_a env_b,
  length (swap_cenv e2' e1' env_a env_b) = length (env_a ++ [e1'; e2'] ++ env_b).
Proof.
  intros D e2' e1' env_a env_b. induction env_a as [| e rest IH]; cbn; [reflexivity | rewrite length_app in *; cbn in *; lia].
Qed.

Lemma swap_rho_S_swap : forall k x,
  swap_rho (S k) (S x) = S (swap_rho k x).
Proof.
  intros k x. unfold swap_rho.
  destruct (x =? k) eqn:E1; destruct (x =? S k) eqn:E2; rw_nat_bool; reflexivity.
Qed.

Lemma vec_allows_tl : forall (D : JoinDomain) (u v : list (grade D)),
  vec_allows u v -> vec_allows (tl u) (tl v).
Proof.
  intros D u v H. inversion H; cbn; [constructor | exact H1].
Qed.

Lemma vec_allows_join_mono : forall (D : JoinDomain) j (u1 u2 v1 v2 : list (grade D)),
  grade_join D = Some j ->
  vec_allows u1 u2 -> vec_allows v1 v2 ->
  vec_allows (vec_join j u1 v1) (vec_join j u2 v2).
Proof.
  intros D j u1 u2 v1 v2 Hj Hu Hv. revert v1 v2 Hv.
  induction Hu; intros v1 v2 Hv; inversion Hv; subst; cbn; constructor;
    [apply (join_least D j Hj); [eapply allows_trans; [exact H | apply (join_left D j Hj)]
                                |eapply allows_trans; [exact H0 | apply (join_right D j Hj)]]
    |apply IHHu; exact H1].
Qed.

Lemma vec_allows_join_insert_zero : forall (D : JoinDomain) j k (u v : list (grade D)),
  grade_join D = Some j ->
  k <= length u -> length u = length v ->
  vec_allows (vec_join j (vec_insert_zero k u) (vec_insert_zero k v))
             (vec_insert_zero k (vec_join j u v)).
Proof.
  intros D j k. induction k as [| k IH]; intros u v Hj Hk Hlen; cbn.
  - constructor; [apply (join_least D j Hj); apply allows_refl |].
    clear -Hj. revert v. induction u; intros []; cbn; constructor; [apply allows_refl | apply IHu].
  - destruct u as [| a u'], v as [| b v']; cbn in *; try lia; constructor;
      [apply allows_refl | apply IH; [exact Hj | lia | lia]].
Qed.

Lemma vec_allows_nth : forall (D : JoinDomain) (u v : list (grade D)) i,
  vec_allows u v -> allows (nth_grade u i) (nth_grade v i).
Proof.
  intros D u v i H. revert i. induction H; intros [| i]; cbn; [apply allows_refl | apply allows_refl | exact H | apply IHForall2].
Qed.

Lemma weaken_lookup_ren : forall (D : JoinDomain) (b : cbinding D) env_a env_b x e,
  clookup (env_a ++ env_b) x = Some e ->
  exists e', clookup (weaken_cenv b env_a env_b) (weaken_rho (length env_a) x) = Some e' /\
    ren_cty (plus (S (weaken_rho (length env_a) x))) (cannotation e') =
    ren_cty (weaken_rho (length env_a)) (ren_cty (plus (S x)) (cannotation e)).
Proof.
  intros D b env_a. induction env_a as [| e0 rest IH]; intros env_b x e Hl; cbn in *.
  - unfold weaken_rho; cbn. exists e; split; [exact Hl |].
    rewrite ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity.
  - destruct x as [| x'].
    + unfold weaken_rho; cbn. inversion Hl; subst; cbn.
      exists {| cbinder := cbinder e; cannotation := lift_cty (length rest) 1 (cannotation e);
                ctype_uses := vec_insert_zero (length rest) (ctype_uses e) |}.
      split; [reflexivity |].
      cbn. rewrite lift_as_weaken_rho, !ren_cty_comp.
      apply ren_cty_ext; intro y; unfold weaken_rho; cbn.
      destruct (y <? length rest) eqn:E; rw_nat_bool; reflexivity.
    + destruct (IH env_b x' e Hl) as [e' [Hl' Heq]].
      unfold weaken_rho in *. cbn.
      destruct (S x' <? S (length rest)) eqn:Hsx; destruct (x' <? length rest) eqn:Hxlt;
        try (apply Nat.ltb_lt in Hsx; apply Nat.ltb_ge in Hxlt; lia);
        try (apply Nat.ltb_ge in Hsx; apply Nat.ltb_lt in Hxlt; lia).
      * exists e'; split; [exact Hl' |].
        transitivity (ren_cty S (ren_cty (fun m => S (x' + m)) (cannotation e')));
          [ rewrite ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity
          | rewrite Heq, !ren_cty_comp; apply ren_cty_ext; intro y; cbn;
            destruct (S x' + y <? length rest) eqn:E; rw_nat_bool; reflexivity ].
      * exists e'; split; [exact Hl' |].
        transitivity (ren_cty S (ren_cty (fun m => S (S x' + m)) (cannotation e')));
          [ rewrite ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity
          | rewrite Heq, !ren_cty_comp; apply ren_cty_ext; intro y; cbn;
            destruct (S x' + y <? length rest) eqn:E; rw_nat_bool; reflexivity ].
Qed.

Lemma weaken_cidx_demand_join : forall (D : JoinDomain) j (b : cbinding D) env_a env_b (i : cidx D) d,
  grade_join D = Some j ->
  CIdxDemand (env_a ++ env_b) i d ->
  exists d', CIdxDemand (weaken_cenv b env_a env_b) (ren_cidx (weaken_rho (length env_a)) i) d' /\
             vec_allows d' (vec_insert_zero (length env_a) d).
Proof.
  intros D j b env_a env_b i d Hj H.
  (* Wait: CIdxDemandCase replaces env with extended env, so generalize over env1 = env_a ++ env_b *)
  remember (env_a ++ env_b) as env1 eqn:Henv1.
  revert b env_a env_b Henv1.
  induction H; intros b0 env_a env_b0 Henv1; subst env.
  - destruct (weaken_lookup_ren D b0 env_a env_b0 x e H) as [e' [Hl' Heq]].
    assert (Hx : x < length (env_a ++ env_b0)) by (eapply clookup_lt_length; exact H).
    eexists; split.
    + eapply CIdxDemandVar; [exact Hl' |].
      apply (ren_cty_eq_CNat D (plus (S (weaken_rho (length env_a) x)))).
      unfold cty_alpha_eq in *; rewrite Heq.
      pose proof (ren_cty_alpha_eq D (plus (S x)) _ _ H0) as H1.
      pose proof (ren_cty_alpha_eq D (weaken_rho (length env_a)) _ _ H1) as H2. exact H2.
    + rewrite weaken_cenv_length; rewrite length_app in *; rewrite vec_insert_zero_single; [apply vec_allows_refl | lia | exact Hx].
  - eexists; split; [constructor | rewrite weaken_cenv_length, length_app, vec_insert_zero_zero; [apply vec_allows_refl | lia]].
  - destruct (IHCIdxDemand1 b0 env_a env_b0 eq_refl) as [dl' [Hdl' Hal1]].
    destruct (IHCIdxDemand2 b0 env_a env_b0 eq_refl) as [dr' [Hdr' Hal2]].
    pose proof (cidx_demand_length D _ _ _ H) as Hlen1.
    pose proof (cidx_demand_length D _ _ _ H0) as Hlen2.
    exists (vec_add dl' dr'); split; [constructor; assumption |].
    rewrite vec_insert_zero_add; [apply vec_allows_add; assumption | (try rewrite length_app in *); lia | lia].
  - destruct (IHCIdxDemand b0 env_a env_b0 eq_refl) as [d' [Hd' Hal]].
    pose proof (cidx_demand_length D _ _ _ H) as Hlen.
    exists (vec_scale q d'); split; [constructor; assumption |].
    rewrite vec_insert_zero_scale; [apply vec_allows_scale; [apply allows_refl | exact Hal] | (try rewrite length_app in *); lia].
  - destruct (weaken_lookup_ren D b0 env_a env_b0 b e H) as [e' [Hl' Heq]].
    assert (Hb : b < length (env_a ++ env_b0)) by (eapply clookup_lt_length; exact H).
    assert (Hbox : cty_alpha_eq (ren_cty (plus (S (weaken_rho (length env_a) b))) (cannotation e')) (CBox q CNat)).
    { unfold cty_alpha_eq in *; rewrite Heq.
      pose proof (ren_cty_alpha_eq D (plus (S b)) _ _ H0) as H1.
      pose proof (ren_cty_alpha_eq D (weaken_rho (length env_a)) _ _ H1) as H2. exact H2. }
    apply (ren_cty_eq_CBox_Nat D (plus (S (weaken_rho (length env_a) b)))) in Hbox.
    eexists; split;
      [eapply CIdxDemandUnbox; [exact Hl' | exact Hbox]
      |rewrite weaken_cenv_length; rewrite length_app in *; rewrite vec_insert_zero_single; [apply vec_allows_refl | lia | exact Hb]].
  - destruct (weaken_lookup_ren D b0 env_a env_b0 p e H) as [e' [Hl' Heq]].
    assert (Hp : p < length (env_a ++ env_b0)) by (eapply clookup_lt_length; exact H).
    assert (Hsig : cty_alpha_eq (ren_cty (plus (S (weaken_rho (length env_a) p))) (cannotation e'))
                     (CSigma z r CNat (ren_cty (ren_shift (weaken_rho (length env_a))) (ren_cty (ren_shift (plus (S p))) snd_ty)))).
    { unfold cty_alpha_eq in *; rewrite Heq.
      pose proof (ren_cty_alpha_eq D (plus (S p)) _ _ H0) as H1.
      pose proof (ren_cty_alpha_eq D (weaken_rho (length env_a)) _ _ H1) as H2. exact H2. }
    destruct (ren_cty_eq_CSigma_FstNat D _ _ _ _ _ Hsig) as [z' [snd' Hsig']].
    eexists; split;
      [eapply CIdxDemandFst; [exact Hl' | exact Hsig']
      |rewrite weaken_cenv_length; rewrite length_app in *; rewrite vec_insert_zero_single; [apply vec_allows_refl | lia | exact Hp]].
  - destruct (weaken_lookup_ren D b0 env_a env_b0 p e H) as [e' [Hl' Heq]].
    assert (Hp : p < length (env_a ++ env_b0)) by (eapply clookup_lt_length; exact H).
    assert (Hsig : cty_alpha_eq (ren_cty (plus (S (weaken_rho (length env_a) p))) (cannotation e'))
                     (CSigma z r (ren_cty (weaken_rho (length env_a)) (ren_cty (plus (S p)) fst_ty)) CNat)).
    { unfold cty_alpha_eq in *; rewrite Heq.
      pose proof (ren_cty_alpha_eq D (plus (S p)) _ _ H0) as H1.
      pose proof (ren_cty_alpha_eq D (weaken_rho (length env_a)) _ _ H1) as H2. exact H2. }
    destruct (ren_cty_eq_CSigma_SndNat D _ _ _ _ _ Hsig) as [z' [fst' Hsig']].
    eexists; split;
      [eapply CIdxDemandSnd; [exact Hl' | exact Hsig']
      |rewrite weaken_cenv_length; rewrite length_app in *; rewrite vec_insert_zero_single; [apply vec_allows_refl | lia | exact Hp]].
  - destruct (weaken_lookup_ren D b0 env_a env_b0 s e H) as [e' [Hl' Heq]].
    assert (Hs : s < length (env_a ++ env_b0)) by (eapply clookup_lt_length; exact H).
    pose proof (cidx_demand_length D _ _ _ H1) as Hdl. cbn in Hdl.
    pose proof (cidx_demand_length D _ _ _ H2) as Hdr. cbn in Hdr.
    assert (Hdbr : length d_br = length (env_a ++ env_b0)).
    { rewrite (BranchVec_length D (tl dl) (tl dr) d_br); [destruct dl; cbn in *; lia | | exact H3].
      destruct dl, dr; cbn in *; lia. }
    destruct (IHCIdxDemand1 b0 ({| cbinder := 0; cannotation := A; ctype_uses := vec_zero (length (env_a ++ env_b0)) |} :: env_a) env_b0 eq_refl)
      as [dl' [Hdl' Hall]].
    destruct (IHCIdxDemand2 b0 ({| cbinder := 0; cannotation := B; ctype_uses := vec_zero (length (env_a ++ env_b0)) |} :: env_a) env_b0 eq_refl)
      as [dr' [Hdr' Halr]].
    cbn in Hdl', Hdr', Hall, Halr.
    replace (lift_cty (length env_a) 1 A) with (ren_cty (weaken_rho (length env_a)) A) in Hdl' by (symmetry; apply lift_as_weaken_rho).
    replace (lift_cty (length env_a) 1 B) with (ren_cty (weaken_rho (length env_a)) B) in Hdr' by (symmetry; apply lift_as_weaken_rho).
    replace (ren_cidx (weaken_rho (S (length env_a))) l) with (ren_cidx (ren_shift (weaken_rho (length env_a))) l) in Hdl'
      by (apply ren_cidx_ext; intros [| y]; unfold weaken_rho; cbn;
          [destruct (0 <? S (length env_a)) eqn:E0; [reflexivity | apply Nat.ltb_ge in E0; lia]
          |destruct (S y <? S (length env_a)) eqn:E1; destruct (y <? length env_a) eqn:E2; nat_bool_hyps; try reflexivity; lia]).
    replace (ren_cidx (weaken_rho (S (length env_a))) r) with (ren_cidx (ren_shift (weaken_rho (length env_a))) r) in Hdr'
      by (apply ren_cidx_ext; intros [| y]; unfold weaken_rho; cbn;
          [destruct (0 <? S (length env_a)) eqn:E0; [reflexivity | apply Nat.ltb_ge in E0; lia]
          |destruct (S y <? S (length env_a)) eqn:E1; destruct (y <? length env_a) eqn:E2; nat_bool_hyps; try reflexivity; lia]).
    assert (Hdl'' : CIdxDemand ({| cbinder := 0; cannotation := ren_cty (weaken_rho (length env_a)) A;
                                   ctype_uses := vec_zero (length (weaken_cenv b0 env_a env_b0)) |} :: weaken_cenv b0 env_a env_b0)
                               (ren_cidx (ren_shift (weaken_rho (length env_a))) l) dl').
    { eapply CIdxDemand_alpha_env; [| exact Hdl'].
      constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]. }
    assert (Hdr'' : CIdxDemand ({| cbinder := 0; cannotation := ren_cty (weaken_rho (length env_a)) B;
                                   ctype_uses := vec_zero (length (weaken_cenv b0 env_a env_b0)) |} :: weaken_cenv b0 env_a env_b0)
                               (ren_cidx (ren_shift (weaken_rho (length env_a))) r) dr').
    { eapply CIdxDemand_alpha_env; [| exact Hdr'].
      constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]. }
    cbn. exists (vec_add (vec_single (length (weaken_cenv b0 env_a env_b0)) (weaken_rho (length env_a) s) one)
                         (vec_join j (tl dl') (tl dr'))).
    split.
    + eapply CIdxDemandCase with (A := ren_cty (weaken_rho (length env_a)) A) (B := ren_cty (weaken_rho (length env_a)) B)
        (dl := dl') (dr := dr').
      * exact Hl'.
      * unfold cty_alpha_eq in *. rewrite Heq.
        pose proof (ren_cty_alpha_eq D (weaken_rho (length env_a)) _ _ H0) as Hsum. exact Hsum.
      * exact Hdl''.
      * exact Hdr''.
      * unfold BranchVec. rewrite Hj. reflexivity.
    + rewrite vec_insert_zero_add; [| rewrite vec_single_length; (try rewrite length_app in *); lia | rewrite vec_single_length; symmetry; exact Hdbr].
      apply vec_allows_add.
      * rewrite weaken_cenv_length; rewrite length_app in *; rewrite vec_insert_zero_single; [apply vec_allows_refl | lia | exact Hs].
      * unfold BranchVec in H3. rewrite Hj in H3. subst d_br.
        destruct dl as [| al dl_t], dr as [| ar dr_t]; cbn in *; try lia.
        eapply vec_allows_trans.
        -- eapply vec_allows_join_mono; [exact Hj | apply vec_allows_tl; exact Hall | apply vec_allows_tl; exact Halr].
        -- apply vec_allows_join_insert_zero; [exact Hj | (try rewrite length_app in *); lia | lia].
Qed.

Lemma weaken_ctype_demand_join : forall (D : JoinDomain) j (b : cbinding D) env_a env_b (T : cty D) d,
  grade_join D = Some j ->
  CTypeDemand (env_a ++ env_b) T d ->
  exists d', CTypeDemand (weaken_cenv b env_a env_b) (ren_cty (weaken_rho (length env_a)) T) d' /\
             vec_allows d' (vec_insert_zero (length env_a) d).
Proof.
  intros D j b env_a env_b T d Hj H.
  remember (env_a ++ env_b) as env1 eqn:Henv1.
  revert b env_a env_b Henv1.
  induction H using CTypeDemand_ind_mut with
    (P := fun env1 T d _ => forall b0 env_a env_b0, env1 = env_a ++ env_b0 ->
            exists d', CTypeDemand (weaken_cenv b0 env_a env_b0) (ren_cty (weaken_rho (length env_a)) T) d' /\
                       vec_allows d' (vec_insert_zero (length env_a) d))
    (P0 := fun env1 fs df _ => forall b0 env_a env_b0, env1 = env_a ++ env_b0 ->
             exists df', CRecordFieldDemand (weaken_cenv b0 env_a env_b0) (map (fun '(fn, fg, ft) => (fn, fg, ren_cty (weaken_rho (length env_a)) ft)) fs) df' /\
                         vec_allows df' (vec_insert_zero (length env_a) df))
    (P1 := fun env1 ls dl _ => forall b0 env_a env_b0, env1 = env_a ++ env_b0 ->
             exists dl', CIdxListDemand (weaken_cenv b0 env_a env_b0) (map (ren_cidx (weaken_rho (length env_a))) ls) dl' /\
                         vec_allows dl' (vec_insert_zero (length env_a) dl));
    intros b0 env_a env_b0 Henv1; subst env; cbn.
  - eexists; split; [constructor | rewrite weaken_cenv_length, length_app, vec_insert_zero_zero; [apply vec_allows_refl | lia]].
  - eexists; split; [constructor | rewrite weaken_cenv_length, length_app, vec_insert_zero_zero; [apply vec_allows_refl | lia]].
  - destruct (IHCTypeDemand b0 env_a env_b0 eq_refl) as [de' [Hde' Hale]].
    match goal with
    | Htd : CTypeDemand _ _ _, Hidx : CIdxDemand _ _ _ |- _ =>
        destruct (weaken_cidx_demand_join D j b0 env_a env_b0 len dl Hj Hidx) as [dl' [Hdl' Hall]];
        pose proof (ctype_demand_length D _ _ _ Htd) as Hlen1;
        pose proof (cidx_demand_length D _ _ _ Hidx) as Hlen2;
        exists (vec_add de' dl'); split; [constructor; assumption |];
        rewrite vec_insert_zero_add; [apply vec_allows_add; assumption | (try rewrite length_app in *); lia | lia]
    end.
  - eexists; split; [constructor | rewrite weaken_cenv_length, length_app, vec_insert_zero_zero; [apply vec_allows_refl | lia]].
  - match goal with
    | Hl : clookup _ _ = Some _, Hc : cty_alpha_eq _ _ |- _ =>
        destruct (weaken_lookup_ren D b0 env_a env_b0 x e Hl) as [e' [Hl' Heq]];
        assert (Hx : x < length (env_a ++ env_b0)) by (eapply clookup_lt_length; exact Hl);
        assert (Hun : cty_alpha_eq (ren_cty (plus (S (weaken_rho (length env_a) x))) (cannotation e')) (CUniv lvl)) by
          (unfold cty_alpha_eq in *; rewrite Heq;
           pose proof (ren_cty_alpha_eq D (plus (S x)) _ _ Hc) as H1;
           exact (ren_cty_alpha_eq D (weaken_rho (length env_a)) _ _ H1));
        apply (ren_cty_eq_CUniv D (plus (S (weaken_rho (length env_a) x)))) in Hun;
        eexists; split;
          [eapply CTypeTVar; [exact Hl' | exact Hun]
          |rewrite weaken_cenv_length; rewrite length_app in *; rewrite vec_insert_zero_single; [apply vec_allows_refl | lia | exact Hx]]
    end.
  - destruct (IHCTypeDemand b0 env_a env_b0 eq_refl) as [di' [Hdi' Hali]].
    match goal with
    | Htd : CTypeDemand _ _ _ |- _ =>
        pose proof (ctype_demand_length D _ _ _ Htd) as Hlen;
        exists (vec_scale q di'); split; [constructor; assumption |];
        rewrite vec_insert_zero_scale; [apply vec_allows_scale; [apply allows_refl | exact Hali] | (try rewrite length_app in *); lia]
    end.
  - match goal with
    | Hl : clookup _ _ = Some _, Hc : cty_alpha_eq _ _ |- _ =>
        destruct (weaken_lookup_ren D b0 env_a env_b0 b e Hl) as [e' [Hl' Heq]];
        assert (Hb : b < length (env_a ++ env_b0)) by (eapply clookup_lt_length; exact Hl);
        assert (Hbox : cty_alpha_eq (ren_cty (plus (S (weaken_rho (length env_a) b))) (cannotation e')) (CBox q (CUniv lvl))) by
          (unfold cty_alpha_eq in *; rewrite Heq;
           pose proof (ren_cty_alpha_eq D (plus (S b)) _ _ Hc) as H1;
           exact (ren_cty_alpha_eq D (weaken_rho (length env_a)) _ _ H1));
        apply (ren_cty_eq_CBox_Univ D (plus (S (weaken_rho (length env_a) b)))) in Hbox;
        eexists; split;
          [eapply CTypeTUnbox; [exact Hl' | exact Hbox]
          |rewrite weaken_cenv_length; rewrite length_app in *; rewrite vec_insert_zero_single; [apply vec_allows_refl | lia | exact Hb]]
    end.
  - destruct (IHCTypeDemand1 b0 env_a env_b0 eq_refl) as [a' [Ha' Hala]].
    destruct (IHCTypeDemand2 b0 ({| cbinder := x; cannotation := dom; ctype_uses := a |} :: env_a) env_b0 eq_refl)
      as [b' [Hb' Halb]].
    cbn in Hb', Halb.
    replace (lift_cty (length env_a) 1 dom) with (ren_cty (weaken_rho (length env_a)) dom) in Hb'
      by (symmetry; apply lift_as_weaken_rho).
    replace (ren_cty (weaken_rho (S (length env_a))) cod) with (ren_cty (ren_shift (weaken_rho (length env_a))) cod) in Hb'
      by (apply ren_cty_ext; intros [| y]; unfold weaken_rho; cbn;
          [destruct (0 <? S (length env_a)) eqn:E0; [reflexivity | apply Nat.ltb_ge in E0; lia]
          |destruct (S y <? S (length env_a)) eqn:E1; destruct (y <? length env_a) eqn:E2; nat_bool_hyps; try reflexivity; lia]).
    assert (Hb'' : CTypeDemand ({| cbinder := x; cannotation := ren_cty (weaken_rho (length env_a)) dom; ctype_uses := a' |} :: weaken_cenv b0 env_a env_b0)
                               (ren_cty (ren_shift (weaken_rho (length env_a))) cod) b').
    { eapply CTypeDemand_alpha_env; [| exact Hb'].
      constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]. }
    match goal with
    | H1 : CTypeDemand (env_a ++ env_b0) dom _,
      H2 : CTypeDemand (_ :: env_a ++ env_b0) cod _,
      H3 : allows _ r |- _ =>
        rename H1 into Hdom; rename H2 into Hcod; rename H3 into Hal0
    end.
    pose proof (ctype_demand_length D _ _ _ Hdom) as Hla.
    pose proof (ctype_demand_length D _ _ _ Hcod) as Hlb. cbn in Hlb.
    match type of Hcod with CTypeDemand _ _ ?vb =>
      destruct vb as [| bd0 bd']; cbn in *; [lia |]
    end.
    destruct b' as [| bd0' b'_t]; [inversion Halb |].
    exists (vec_add a' b'_t); split.
    + eapply CTypePi with (b := bd0' :: b'_t);
        [exact Ha' | exact Hb'' | cbn; inversion Halb; subst; eapply allows_trans; [eassumption | exact Hal0]].
    + rewrite vec_insert_zero_add; [apply vec_allows_add; [exact Hala | inversion Halb; assumption] | (try rewrite length_app in *); lia | lia].
  - destruct (IHCTypeDemand1 b0 env_a env_b0 eq_refl) as [a' [Ha' Hala]].
    destruct (IHCTypeDemand2 b0 ({| cbinder := x; cannotation := f; ctype_uses := a |} :: env_a) env_b0 eq_refl)
      as [b' [Hb' Halb]].
    cbn in Hb', Halb.
    replace (lift_cty (length env_a) 1 f) with (ren_cty (weaken_rho (length env_a)) f) in Hb'
      by (symmetry; apply lift_as_weaken_rho).
    replace (ren_cty (weaken_rho (S (length env_a))) s) with (ren_cty (ren_shift (weaken_rho (length env_a))) s) in Hb'
      by (apply ren_cty_ext; intros [| y]; unfold weaken_rho; cbn;
          [destruct (0 <? S (length env_a)) eqn:E0; [reflexivity | apply Nat.ltb_ge in E0; lia]
          |destruct (S y <? S (length env_a)) eqn:E1; destruct (y <? length env_a) eqn:E2; nat_bool_hyps; try reflexivity; lia]).
    assert (Hb'' : CTypeDemand ({| cbinder := x; cannotation := ren_cty (weaken_rho (length env_a)) f; ctype_uses := a' |} :: weaken_cenv b0 env_a env_b0)
                               (ren_cty (ren_shift (weaken_rho (length env_a))) s) b').
    { eapply CTypeDemand_alpha_env; [| exact Hb'].
      constructor; [cbn; apply cty_alpha_eq_refl | apply cenv_alpha_eq_refl]. }
    match goal with
    | H1 : CTypeDemand (env_a ++ env_b0) f _,
      H2 : CTypeDemand (_ :: env_a ++ env_b0) s _,
      H3 : allows _ r |- _ =>
        rename H1 into Hdom; rename H2 into Hcod; rename H3 into Hal0
    end.
    pose proof (ctype_demand_length D _ _ _ Hdom) as Hla.
    pose proof (ctype_demand_length D _ _ _ Hcod) as Hlb. cbn in Hlb.
    match type of Hcod with CTypeDemand _ _ ?vb =>
      destruct vb as [| bd0 bd']; cbn in *; [lia |]
    end.
    destruct b' as [| bd0' b'_t]; [inversion Halb |].
    exists (vec_add a' b'_t); split.
    + eapply CTypeSigma with (b := bd0' :: b'_t);
        [exact Ha' | exact Hb'' | cbn; inversion Halb; subst; eapply allows_trans; [eassumption | exact Hal0]].
    + rewrite vec_insert_zero_add; [apply vec_allows_add; [exact Hala | inversion Halb; assumption] | (try rewrite length_app in *); lia | lia].
  - destruct (IHCTypeDemand b0 env_a env_b0 eq_refl) as [d' [Hd' Hal]].
    exists d'; split; [constructor; exact Hd' | exact Hal].
  - destruct (IHCTypeDemand1 b0 env_a env_b0 eq_refl) as [dl' [Hdl' Hall]].
    destruct (IHCTypeDemand2 b0 env_a env_b0 eq_refl) as [dr' [Hdr' Halr]].
    match goal with
    | H1 : CTypeDemand _ l _, H2 : CTypeDemand _ r _ |- _ =>
        rename H1 into Htdl; rename H2 into Htdr
    end.
    pose proof (ctype_demand_length D _ _ _ Htdl) as Hlen1.
    pose proof (ctype_demand_length D _ _ _ Htdr) as Hlen2.
    exists (vec_add dl' dr'); split; [constructor; assumption |].
    rewrite vec_insert_zero_add; [apply vec_allows_add; assumption | (try rewrite length_app in *); lia | lia].
  - destruct (IHCTypeDemand b0 env_a env_b0 eq_refl) as [df' [Hdf' Hal]].
    exists df'; split; [constructor; exact Hdf' | exact Hal].
  - destruct (IHCTypeDemand b0 env_a env_b0 eq_refl) as [di' [Hdi' Hal]].
    exists di'; split; [constructor; exact Hdi' | exact Hal].
  - eexists; split; [constructor | rewrite weaken_cenv_length, length_app, vec_insert_zero_zero; [apply vec_allows_refl | lia]].
  - destruct (IHCTypeDemand b0 env_a env_b0 eq_refl) as [dt' [Hdt' Halt]].
    destruct (IHCTypeDemand0 b0 env_a env_b0 eq_refl) as [dr' [Hdr' Halr]].
    match goal with
    | H1 : CTypeDemand _ ft _, H2 : CRecordFieldDemand _ rest _ |- _ =>
        rename H1 into Htd; rename H2 into Hrec
    end.
    pose proof (ctype_demand_length D _ _ _ Htd) as Hlen1.
    pose proof (proj1 (record_field_and_idx_list_demand_length D) _ _ _ Hrec) as Hlen2.
    exists (vec_add dt' dr'); split; [constructor; assumption |].
    rewrite vec_insert_zero_add; [apply vec_allows_add; assumption | (try rewrite length_app in *); lia | lia].
  - eexists; split; [constructor | rewrite weaken_cenv_length, length_app, vec_insert_zero_zero; [apply vec_allows_refl | lia]].
  - destruct (IHCTypeDemand b0 env_a env_b0 eq_refl) as [dr' [Hdr' Halr]].
    match goal with
    | H1 : CIdxDemand _ idx _, H2 : CIdxListDemand _ rest _ |- _ =>
        rename H1 into Hidx; rename H2 into Hrec
    end.
    match type of Hidx with CIdxDemand _ idx ?di0 =>
      destruct (weaken_cidx_demand_join D j b0 env_a env_b0 idx di0 Hj Hidx) as [di' [Hdi' Hali]]
    end.
    pose proof (cidx_demand_length D _ _ _ Hidx) as Hlen1.
    pose proof (proj2 (record_field_and_idx_list_demand_length D) _ _ _ Hrec) as Hlen2.
    exists (vec_add di' dr'); split; [constructor; assumption |].
    rewrite vec_insert_zero_add; [apply vec_allows_add; assumption | (try rewrite length_app in *); lia | lia].
Qed.

Lemma swap_RenEnv : forall (D : JoinDomain) x1 x2 (T1 T2 : cty D) a1 a2 env_a env_b,
  let e1 := {| cbinder := x1; cannotation := lift_cty 0 1 T1; ctype_uses := zero :: a1 |} in
  let e2 := {| cbinder := x2; cannotation := T2; ctype_uses := a2 |} in
  let e2' := {| cbinder := x2; cannotation := lift_cty 0 1 T2; ctype_uses := zero :: a2 |} in
  let e1' := {| cbinder := x1; cannotation := T1; ctype_uses := a1 |} in
  RenEnv (env_a ++ [e1; e2] ++ env_b) (swap_cenv e2' e1' env_a env_b)
    (swap_rho (length env_a)) (vec_swap (length env_a)).
Proof.
  intros D x1 x2 T1 T2 a1 a2 env_a env_b e1 e2 e2' e1'.
  induction env_a as [| e0 rest IH].
  - cbn. unfold e1, e2, e2', e1' in *. constructor.
    + constructor.
      * apply swap_RenSpec; cbn; lia.
      * intros [| [| x']] e Hl; cbn in Hl.
        -- inversion Hl; subst; cbn.
           eexists; split; [reflexivity |].
           cbn [cannotation].
           rewrite lift_as_weaken_rho, !ren_cty_comp.
           apply ren_cty_ext; intros [| y]; unfold swap_rho, weaken_rho; cbn; reflexivity.
        -- inversion Hl; subst; cbn.
           eexists; split; [reflexivity |].
           cbn [cannotation].
           rewrite lift_as_weaken_rho, !ren_cty_comp.
           apply ren_cty_ext; intros [| y]; unfold swap_rho, weaken_rho; cbn; reflexivity.
        -- exists e; split; [exact Hl |].
           rewrite ren_cty_comp. apply ren_cty_ext; intro y; unfold swap_rho; cbn; reflexivity.
    + intros [| [| x']] e Hl; cbn in Hl.
      * inversion Hl; subst; cbn.
        eexists; repeat split.
        -- cbn [cannotation]. rewrite lift_as_weaken_rho, !ren_cty_comp.
           apply ren_cty_ext; intros [| y]; unfold swap_rho, weaken_rho; cbn; reflexivity.
        -- intros row Hrow Hal. exists (tl row). split.
           ++ apply strengthen_0_ctype_demand with (b := e2). exact Hrow.
           ++ apply vec_allows_tl in Hal; exact Hal.
      * inversion Hl; subst; cbn.
        eexists; repeat split.
        -- cbn [cannotation]. rewrite lift_as_weaken_rho, !ren_cty_comp.
           apply ren_cty_ext; intros [| y]; unfold swap_rho, weaken_rho; cbn; reflexivity.
        -- intros row Hrow Hal.
           destruct (grade_join D) as [j |] eqn:Hj.
           ++ destruct (weaken_ctype_demand_join D j e1' [] env_b T2 row Hj Hrow) as [row' [Hrow' Hallow']].
              cbn in Hrow', Hallow'. rewrite <- lift_as_weaken_rho in Hrow'.
              exists row'; split; [exact Hrow' |].
              eapply vec_allows_trans; [exact Hallow' | constructor; [apply allows_refl | exact Hal]].
           ++ exists (zero :: row); split.
              ** rewrite lift_as_weaken_rho.
                 replace (zero :: row) with (vec_insert_zero 0 row) by reflexivity.
                 change (e1' :: env_b) with (weaken_cenv e1' [] env_b).
                 eapply ren_ctype_demand; [exact (re_type (weaken_RenEnv D e1' [] env_b ltac:(intros j0 Hj0; rewrite Hj in Hj0; discriminate))) | exact Hrow].
              ** constructor; [apply allows_refl | exact Hal].
      * exists e; repeat split; [exact Hl | |].
        -- rewrite ren_cty_comp. apply ren_cty_ext; intro y; unfold swap_rho; cbn; reflexivity.
        -- intros row Hrow Hal; exists row; split; assumption.
  - (* inductive step rest *)
    cbn. constructor.
    + constructor.
      * replace (length ({| cbinder := cbinder e0;
                           cannotation := ren_cty (swap_rho (length rest)) (cannotation e0);
                           ctype_uses := vec_swap (length rest) (ctype_uses e0) |} :: swap_cenv e2' e1' rest env_b))
          with (length (e0 :: rest ++ e1 :: e2 :: env_b))
          by (cbn; rewrite swap_cenv_length, !length_app; cbn; lia).
        apply swap_RenSpec. cbn; rewrite length_app; cbn; lia.
      * intros [| x'] e Hl; cbn in Hl.
        -- inversion Hl; subst; cbn.
           eexists; split; [reflexivity |].
           cbn [cannotation].
           rewrite !ren_cty_comp. apply ren_cty_ext; intro y; unfold swap_rho; cbn.
           destruct (y =? length rest) eqn:E1; [rw_nat_bool; reflexivity | destruct (y =? S (length rest)) eqn:E2; rw_nat_bool; reflexivity].
        -- destruct (rte_lookup _ _ _ _ (re_type IH) x' e Hl) as [e' [Hl' Heq]].
           rewrite swap_rho_S_swap. exists e'; split; [exact Hl' |].
           transitivity (ren_cty S (ren_cty (plus (S (swap_rho (length rest) x'))) (cannotation e')));
             [ rewrite ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity
             | rewrite Heq, !ren_cty_comp; apply ren_cty_ext; intro y; unfold swap_rho; cbn;
               destruct (S x' + y =? length rest) eqn:E1;
                 [rw_nat_bool; destruct (S (S x' + y) =? S (length rest)) eqn:E2;
                    [reflexivity | apply Nat.eqb_neq in E2; apply Nat.eqb_eq in E1; lia]
                 |destruct (S x' + y =? S (length rest)) eqn:E2; rw_nat_bool; reflexivity] ].
    + intros [| x'] e Hl; cbn in Hl.
      * inversion Hl; subst; cbn.
        eexists; repeat split.
        -- cbn [cannotation]. rewrite !ren_cty_comp. apply ren_cty_ext; intro y; unfold swap_rho; cbn.
           destruct (y =? length rest) eqn:E1; [rw_nat_bool; reflexivity | destruct (y =? S (length rest)) eqn:E2; rw_nat_bool; reflexivity].
        -- intros row Hrow Hal. exists (vec_swap (length rest) row). split.
           ++ eapply ren_ctype_demand; [exact (re_type IH) | exact Hrow].
           ++ apply vec_swap_allows; exact Hal.
      * destruct (re_uses IH x' e Hl) as [e' [Hl' [Heq [Hvec Htd]]]].
        rewrite swap_rho_S_swap. exists e'; repeat split; [exact Hl' | | | exact Htd].
        -- transitivity (ren_cty S (ren_cty (plus (S (swap_rho (length rest) x'))) (cannotation e')));
             [ rewrite ren_cty_comp; apply ren_cty_ext; intro y; cbn; reflexivity
             | rewrite Heq, !ren_cty_comp; apply ren_cty_ext; intro y; unfold swap_rho; cbn;
               destruct (S x' + y =? length rest) eqn:E1;
                 [rw_nat_bool; reflexivity
                 |destruct (S x' + y =? S (length rest)) eqn:E2; rw_nat_bool; reflexivity] ].
        -- transitivity (zero :: vec_zero (S (swap_rho (length rest) x')) ++ ctype_uses e');
             [reflexivity | rewrite Hvec; reflexivity].
Qed.

Theorem core_exchange : forall (D : JoinDomain) x1 x2 (T1 T2 : cty D) a1 a2 env_a env_b t j,
  let e1 := {| cbinder := x1; cannotation := lift_cty 0 1 T1; ctype_uses := zero :: a1 |} in
  let e2 := {| cbinder := x2; cannotation := T2; ctype_uses := a2 |} in
  let e2' := {| cbinder := x2; cannotation := lift_cty 0 1 T2; ctype_uses := zero :: a2 |} in
  let e1' := {| cbinder := x1; cannotation := T1; ctype_uses := a1 |} in
  CoreDerives (env_a ++ [e1; e2] ++ env_b) t j ->
  CoreDerives (swap_cenv e2' e1' env_a env_b) (ren_cterm (swap_rho (length env_a)) t)
    {| cresult_type := ren_cty (swap_rho (length env_a)) (cresult_type j);
       ccomp_demand := vec_swap (length env_a) (ccomp_demand j);
       ctype_demand_row := vec_swap (length env_a) (ctype_demand_row j) |}.
Proof.
  intros D x1 x2 T1 T2 a1 a2 env_a env_b t j e1 e2 e2' e1' H.
  eapply ren_core_derives; [apply swap_RenEnv | exact H].
Qed.

End GradedCoreMetaBase.
