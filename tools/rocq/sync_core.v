(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.

(* Synchronous core judgments, phase separation, kinded authority,
   all-exit loan restoration, write-frame invalidation, and substitution. *)
Module SyncCore.

(* ================================================================= *)
(* 1. Phases, Usage, Kinded Authority, Initialization, and Exits     *)
(* ================================================================= *)

Definition loc_id := nat.
Definition var_id := nat.
Definition loan_id := nat.
Definition duty_id := nat.
Definition op_id := nat.
Definition snap_id := nat.

Inductive Phase : Type :=
| PhaseRuntime
| PhaseSpec
| PhaseProof.

Inductive Usage : Type :=
| Unrestricted
| Affine
| Linear.

Inductive AuthKind : Type :=
| AuthMemoryLoan
| AuthCapability
| AuthEffect
| AuthSecurity
| AuthBudget.

Inductive InitState : Type :=
| Uninit
| Init.

Inductive ExitKind : Type :=
| ExitNormal
| ExitResultErr
| ExitReturnedLoan
| ExitBreak
| ExitContinue.

Definition phase_beq (a b : Phase) : bool :=
  match a, b with
  | PhaseRuntime, PhaseRuntime => true
  | PhaseSpec, PhaseSpec => true
  | PhaseProof, PhaseProof => true
  | _, _ => false
  end.

Definition usage_beq (a b : Usage) : bool :=
  match a, b with
  | Unrestricted, Unrestricted => true
  | Affine, Affine => true
  | Linear, Linear => true
  | _, _ => false
  end.

Definition auth_kind_beq (a b : AuthKind) : bool :=
  match a, b with
  | AuthMemoryLoan, AuthMemoryLoan => true
  | AuthCapability, AuthCapability => true
  | AuthEffect, AuthEffect => true
  | AuthSecurity, AuthSecurity => true
  | AuthBudget, AuthBudget => true
  | _, _ => false
  end.

Lemma auth_kind_beq_eq : forall a b, auth_kind_beq a b = true <-> a = b.
Proof.
  intros [] []; cbn; split; intro H; try discriminate; reflexivity.
Qed.

Definition init_state_beq (a b : InitState) : bool :=
  match a, b with
  | Uninit, Uninit => true
  | Init, Init => true
  | _, _ => false
  end.

Definition exit_kind_beq (a b : ExitKind) : bool :=
  match a, b with
  | ExitNormal, ExitNormal => true
  | ExitResultErr, ExitResultErr => true
  | ExitReturnedLoan, ExitReturnedLoan => true
  | ExitBreak, ExitBreak => true
  | ExitContinue, ExitContinue => true
  | _, _ => false
  end.

(* ================================================================= *)
(* 2. Kinded Authority Separation                                    *)
(* ================================================================= *)

Definition AuthSet := list AuthKind.

Definition auth_satisfies (req held : AuthKind) : bool :=
  auth_kind_beq req held.

Definition CanDischarge (req : AuthKind) (held : AuthSet) : Prop :=
  exists a, In a held /\ auth_satisfies req a = true.

Definition can_discharge_b (req : AuthKind) (held : AuthSet) : bool :=
  existsb (auth_satisfies req) held.

Lemma can_discharge_reflect : forall req held,
  can_discharge_b req held = true <-> CanDischarge req held.
Proof.
  intros req held. unfold can_discharge_b, CanDischarge.
  rewrite existsb_exists. split; intros [a [Hin Hsat]]; exists a; auto.
Qed.

Theorem kinded_authority_separation : forall held : AuthSet,
  (forall k, In k held -> k = AuthCapability \/ k = AuthEffect) ->
  ~ CanDischarge AuthSecurity held /\ ~ CanDischarge AuthMemoryLoan held.
Proof.
  intros held Honly.
  split; intros [a [Hin Hsat]]; apply Honly in Hin as [-> | ->];
    unfold auth_satisfies in Hsat; cbn in Hsat; discriminate.
Qed.

(* ================================================================= *)
(* 3. Closed Effect Footprints (reads / writes / calls)              *)
(* ================================================================= *)

Record EffectFootprint : Type := mkEffects {
  eff_reads : list loc_id;
  eff_writes : list loc_id;
  eff_calls : list op_id;
}.

Definition eff_empty : EffectFootprint :=
  mkEffects [] [] [].

Definition eff_read (l : loc_id) : EffectFootprint :=
  mkEffects [l] [] [].

Definition eff_write (l : loc_id) : EffectFootprint :=
  mkEffects [] [l] [].

Definition eff_call (op : op_id) : EffectFootprint :=
  mkEffects [] [] [op].

Definition eff_union (e1 e2 : EffectFootprint) : EffectFootprint :=
  mkEffects
    (eff_reads e1 ++ eff_reads e2)
    (eff_writes e1 ++ eff_writes e2)
    (eff_calls e1 ++ eff_calls e2).

Definition EffSub (e1 e2 : EffectFootprint) : Prop :=
  (forall l, In l (eff_reads e1) -> In l (eff_reads e2)) /\
  (forall l, In l (eff_writes e1) -> In l (eff_writes e2)) /\
  (forall op, In op (eff_calls e1) -> In op (eff_calls e2)).

Definition list_sub_b (xs ys : list nat) : bool :=
  forallb (fun x => existsb (Nat.eqb x) ys) xs.

Definition eff_sub_b (e1 e2 : EffectFootprint) : bool :=
  list_sub_b (eff_reads e1) (eff_reads e2) &&
  list_sub_b (eff_writes e1) (eff_writes e2) &&
  list_sub_b (eff_calls e1) (eff_calls e2).

Lemma list_sub_b_sound : forall xs ys,
  list_sub_b xs ys = true -> forall x, In x xs -> In x ys.
Proof.
  intros xs ys H x Hinx.
  unfold list_sub_b in H. rewrite forallb_forall in H.
  specialize (H x Hinx). rewrite existsb_exists in H.
  destruct H as [y [Hiny Heq]]. apply Nat.eqb_eq in Heq. subst. exact Hiny.
Qed.

Lemma eff_sub_b_sound : forall e1 e2,
  eff_sub_b e1 e2 = true -> EffSub e1 e2.
Proof.
  intros e1 e2 H. unfold eff_sub_b in H.
  apply andb_true_iff in H as [H12 Hc].
  apply andb_true_iff in H12 as [Hr Hw].
  repeat split; apply list_sub_b_sound; assumption.
Qed.

Lemma eff_sub_refl : forall e, EffSub e e.
Proof.
  intro e; repeat split; auto.
Qed.

Lemma eff_sub_trans : forall e1 e2 e3,
  EffSub e1 e2 -> EffSub e2 e3 -> EffSub e1 e3.
Proof.
  intros e1 e2 e3 [Hr1 [Hw1 Hc1]] [Hr2 [Hw2 Hc2]].
  repeat split; auto.
Qed.

Lemma eff_sub_union_l : forall e1 e2,
  EffSub e1 (eff_union e1 e2).
Proof.
  intros [r1 w1 c1] [r2 w2 c2]. unfold EffSub, eff_union; cbn.
  repeat split; intros; apply in_or_app; left; auto.
Qed.

Lemma eff_sub_union_r : forall e1 e2,
  EffSub e2 (eff_union e1 e2).
Proof.
  intros [r1 w1 c1] [r2 w2 c2]. unfold EffSub, eff_union; cbn.
  repeat split; intros; apply in_or_app; right; auto.
Qed.

Lemma eff_sub_empty : forall e, EffSub eff_empty e.
Proof.
  intro e; repeat split; intros ? H; inversion H.
Qed.

Lemma eff_sub_union_mono : forall a1 a2 b1 b2,
  EffSub a1 b1 -> EffSub a2 b2 -> EffSub (eff_union a1 a2) (eff_union b1 b2).
Proof.
  intros [ar1 aw1 ac1] [ar2 aw2 ac2] [br1 bw1 bc1] [br2 bw2 bc2]
    [Hr1 [Hw1 Hc1]] [Hr2 [Hw2 Hc2]].
  unfold EffSub, eff_union in *; cbn in *.
  repeat split; (intros x Hin; apply in_app_or in Hin as [H | H];
    apply in_or_app; [left; auto | right; auto]).
Qed.

(* ================================================================= *)
(* 4. Types, Values, Environments, and Value Substitution            *)
(* ================================================================= *)

Inductive Ty : Type :=
| TyUnit
| TyNat
| TyBool
| TyOut (l : loc_id)
| TyView (l : loc_id)
| TyProofToken
| TyFun (p : Phase) (u : Usage) (A B : Ty).

Inductive Val : Type :=
| VVar (x : var_id)
| VUnit
| VNat (n : nat)
| VBool (b : bool)
| VReturnedView (lid : loan_id) (parent : loc_id)
| VProof (tag : nat)
| VLam (x : var_id) (p : Phase) (u : Usage) (arg_ty : Ty) (body : Val).

Definition GammaValEntry := (var_id * (Ty * Phase * Usage))%type.
Definition GammaVals := list GammaValEntry.

Fixpoint lookup_gamma (G : GammaVals) (x : var_id) : option (Ty * Phase * Usage) :=
  match G with
  | [] => None
  | (y, info) :: rest =>
      if Nat.eqb x y then Some info else lookup_gamma rest x
  end.

Definition gamma_equiv (G1 G2 : GammaVals) : Prop :=
  forall x, lookup_gamma G1 x = lookup_gamma G2 x.

Inductive HasValType : GammaVals -> Val -> Ty -> Phase -> Usage -> Prop :=
| HVT_Var : forall G x A p u,
    lookup_gamma G x = Some (A, p, u) ->
    HasValType G (VVar x) A p u
| HVT_Unit : forall G p u,
    HasValType G VUnit TyUnit p u
| HVT_Nat : forall G n p u,
    HasValType G (VNat n) TyNat p u
| HVT_Bool : forall G b p u,
    HasValType G (VBool b) TyBool p u
| HVT_Proof : forall G tag u,
    HasValType G (VProof tag) TyProofToken PhaseProof u
| HVT_Lam : forall G x p u A B body p_fun u_fun,
    HasValType ((x, (A, p, u)) :: G) body B p_fun u_fun ->
    HasValType G (VLam x p u A body) (TyFun p u A B) p_fun u_fun.

Lemma has_val_type_ext : forall G1 G2 v A p u,
  gamma_equiv G1 G2 ->
  HasValType G1 v A p u ->
  HasValType G2 v A p u.
Proof.
  intros G1 G2 v A p u Heq HT.
  revert G2 Heq.
  induction HT; intros G2 Heq.
  - apply HVT_Var. rewrite <- Heq. exact H.
  - apply HVT_Unit.
  - apply HVT_Nat.
  - apply HVT_Bool.
  - apply HVT_Proof.
  - apply HVT_Lam. apply IHHT. intro z. cbn.
    destruct (Nat.eqb z x); [reflexivity | apply Heq].
Qed.

Lemma has_val_type_weaken_app : forall G1 G2 v A p u,
  HasValType G1 v A p u ->
  HasValType (G1 ++ G2) v A p u.
Proof.
  intros G1 G2 v A p u HT.
  revert G2.
  induction HT; intros G2.
  - apply HVT_Var.
    clear -H. induction G as [| [y info] rest IH]; cbn in *.
    + discriminate.
    + destruct (Nat.eqb x y); [exact H | apply IH; exact H].
  - apply HVT_Unit.
  - apply HVT_Nat.
  - apply HVT_Bool.
  - apply HVT_Proof.
  - apply HVT_Lam. change (((x, (A, p, u)) :: G) ++ G2) with ((x, (A, p, u)) :: (G ++ G2)).
    apply IHHT.
Qed.

Lemma has_val_type_closed_weaken : forall v A p u G,
  HasValType [] v A p u ->
  HasValType G v A p u.
Proof.
  intros v A p u G HT.
  change G with ([] ++ G).
  apply has_val_type_weaken_app.
  exact HT.
Qed.

Fixpoint subst_val (x : var_id) (rep : Val) (v : Val) : Val :=
  match v with
  | VVar y => if Nat.eqb y x then rep else VVar y
  | VUnit => VUnit
  | VNat n => VNat n
  | VBool b => VBool b
  | VReturnedView lid parent => VReturnedView lid parent
  | VProof tag => VProof tag
  | VLam y p u ty body =>
      if Nat.eqb y x
      then VLam y p u ty body
      else VLam y p u ty (subst_val x rep body)
  end.

(* Generalize IHHT over gamma_equiv so swapping binders in VLam works cleanly *)
Lemma value_substitution_aux :
  forall G' e B p u,
    HasValType G' e B p u ->
    forall G x A_x p_x u_x v_sub,
      HasValType [] v_sub A_x p_x u_x ->
      gamma_equiv G' ((x, (A_x, p_x, u_x)) :: G) ->
      HasValType G (subst_val x v_sub e) B p u.
Proof.
  intros G' e B p u HT.
  induction HT; intros G0 x0 A0 p0 u0 v_sub Hsub Heqv; cbn.
  - specialize (Heqv x). rewrite H in Heqv. cbn in Heqv.
    destruct (Nat.eqb x x0) eqn:Heqx.
    + inversion Heqv; subst. apply has_val_type_closed_weaken. exact Hsub.
    + apply HVT_Var. symmetry. exact Heqv.
  - apply HVT_Unit.
  - apply HVT_Nat.
  - apply HVT_Bool.
  - apply HVT_Proof.
  - destruct (Nat.eqb x x0) eqn:Heqx.
    + apply Nat.eqb_eq in Heqx; subst.
      apply HVT_Lam.
      eapply has_val_type_ext; [| exact HT].
      intro z. cbn.
      destruct (Nat.eqb z x0) eqn:Hz; [reflexivity |].
      specialize (Heqv z). cbn in Heqv. rewrite Hz in Heqv. exact Heqv.
    + apply HVT_Lam.
      eapply IHHT; [exact Hsub |].
      intro z. cbn.
      destruct (Nat.eqb z x) eqn:Hzx; destruct (Nat.eqb z x0) eqn:Hzx0.
      * apply Nat.eqb_eq in Hzx. apply Nat.eqb_eq in Hzx0. subst.
        rewrite Nat.eqb_refl in Heqx. discriminate.
      * reflexivity.
      * specialize (Heqv z). cbn in Heqv. rewrite Hzx0 in Heqv. exact Heqv.
      * specialize (Heqv z). cbn in Heqv. rewrite Hzx0 in Heqv. exact Heqv.
Qed.

Theorem value_substitution_preserves_phase_and_typing :
  forall G x A_x p_x u_x v_sub e B p u,
    HasValType [] v_sub A_x p_x u_x ->
    HasValType ((x, (A_x, p_x, u_x)) :: G) e B p u ->
    HasValType G (subst_val x v_sub e) B p u.
Proof.
  intros G x A_x p_x u_x v_sub e B p u Hsub HT.
  eapply value_substitution_aux; [exact HT | exact Hsub | intro z; reflexivity].
Qed.

(* ================================================================= *)
(* 5. Store, Initialization, Ownership, Loans, Duties, and Facts     *)
(* ================================================================= *)

Definition Store := list (loc_id * nat).

Fixpoint store_get (l : loc_id) (st : Store) : option nat :=
  match st with
  | [] => None
  | (k, v) :: rest => if Nat.eqb l k then Some v else store_get l rest
  end.

Fixpoint store_set (l : loc_id) (v : nat) (st : Store) : Store :=
  match st with
  | [] => [(l, v)]
  | (k, old) :: rest =>
      if Nat.eqb l k then (k, v) :: rest else (k, old) :: store_set l v rest
  end.

Lemma store_get_set_eq : forall l v st,
  store_get l (store_set l v st) = Some v.
Proof.
  intros l v st. induction st as [| [k old] rest IH]; cbn.
  - rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb l k) eqn:Heq; cbn.
    + rewrite Heq. reflexivity.
    + rewrite Heq. exact IH.
Qed.

Lemma store_get_set_neq : forall l l' v st,
  l' <> l ->
  store_get l' (store_set l v st) = store_get l' st.
Proof.
  intros l l' v st Hneq. induction st as [| [k old] rest IH]; cbn.
  - destruct (Nat.eqb l' l) eqn:Heq.
    + apply Nat.eqb_eq in Heq. congruence.
    + reflexivity.
  - destruct (Nat.eqb l k) eqn:Hlk; cbn.
    + destruct (Nat.eqb l' k) eqn:Hl'k.
      * apply Nat.eqb_eq in Hlk. apply Nat.eqb_eq in Hl'k. congruence.
      * reflexivity.
    + destruct (Nat.eqb l' k); [reflexivity | exact IH].
Qed.

Inductive FactKind : Type :=
| FactCurrent (l : loc_id) (v : nat)
| FactSnapshot (sid : snap_id) (l : loc_id) (v : nat).

Definition FactSet := list FactKind.
Definition SnapEnv := snap_id -> Store.

Definition fact_valid (cur : Store) (snaps : SnapEnv) (f : FactKind) : Prop :=
  match f with
  | FactCurrent l v => store_get l cur = Some v
  | FactSnapshot sid l v => store_get l (snaps sid) = Some v
  end.

Definition all_facts_valid (cur : Store) (snaps : SnapEnv) (fs : FactSet) : Prop :=
  forall f, In f fs -> fact_valid cur snaps f.

Definition invalidate_overlapping_facts (l : loc_id) (fs : FactSet) : FactSet :=
  filter (fun f =>
    match f with
    | FactCurrent l' _ => negb (Nat.eqb l l')
    | FactSnapshot _ _ _ => true
    end) fs.

Definition apply_write_facts (l : loc_id) (new_v : nat) (fs : FactSet) : FactSet :=
  FactCurrent l new_v :: invalidate_overlapping_facts l fs.

Theorem write_frame_and_invalidation :
  forall l new_v st snaps fs,
    all_facts_valid st snaps fs ->
    let st' := store_set l new_v st in
    let fs' := apply_write_facts l new_v fs in
    (forall l', l' <> l -> store_get l' st' = store_get l' st) /\
    (forall l' v, l' <> l -> In (FactCurrent l' v) fs ->
      In (FactCurrent l' v) fs' /\ fact_valid st' snaps (FactCurrent l' v)) /\
    (forall old_v, old_v <> new_v ->
      ~ In (FactCurrent l old_v) fs' /\ ~ fact_valid st' snaps (FactCurrent l old_v)) /\
    (forall sid l' v, In (FactSnapshot sid l' v) fs ->
      In (FactSnapshot sid l' v) fs' /\ fact_valid st' snaps (FactSnapshot sid l' v)) /\
    all_facts_valid st' snaps fs'.
Proof.
  intros l new_v st snaps fs Hvalid st' fs'.
  assert (Hinv : all_facts_valid st' snaps fs').
  { unfold all_facts_valid, fs', apply_write_facts.
    intros f Hin. cbn in Hin. destruct Hin as [<- | Hin].
    - cbn. apply store_get_set_eq.
    - unfold invalidate_overlapping_facts in Hin.
      apply filter_In in Hin as [Hinf Hkeep].
      specialize (Hvalid f Hinf).
      destruct f as [l' v' | sid l' v']; cbn in *.
      + destruct (Nat.eqb l l') eqn:Heq; cbn in Hkeep; [discriminate |].
        apply Nat.eqb_neq in Heq. unfold st'. rewrite store_get_set_neq; [exact Hvalid | congruence].
      + exact Hvalid. }
  split; [| split; [| split; [| split]]].
  - intros l' Hneq. apply store_get_set_neq. exact Hneq.
  - intros l' v Hneq Hin.
    assert (Hin' : In (FactCurrent l' v) fs').
    { unfold fs', apply_write_facts. right.
      unfold invalidate_overlapping_facts. apply filter_In. split; [exact Hin |].
      cbn. destruct (Nat.eqb l l') eqn:Heq.
      - apply Nat.eqb_eq in Heq. congruence.
      - reflexivity. }
    split; [exact Hin' | apply Hinv; exact Hin'].
  - intros old_v Hneq.
    split.
    + intro Hin. unfold fs', apply_write_facts in Hin. cbn in Hin.
      destruct Hin as [Heq | Hin].
      * inversion Heq; congruence.
      * unfold invalidate_overlapping_facts in Hin.
        apply filter_In in Hin as [_ Hbad].
        cbn in Hbad. rewrite Nat.eqb_refl in Hbad. discriminate.
    + intro Hfv. cbn in Hfv. unfold st' in Hfv.
      rewrite store_get_set_eq in Hfv. inversion Hfv; congruence.
  - intros sid l' v Hin.
    assert (Hin' : In (FactSnapshot sid l' v) fs').
    { unfold fs', apply_write_facts. right.
      unfold invalidate_overlapping_facts. apply filter_In. split; [exact Hin | reflexivity]. }
    split; [exact Hin' | apply Hinv; exact Hin'].
  - exact Hinv.
Qed.

(* ================================================================= *)
(* 6. Resource Context Delta and All-Exit Loan Restoration           *)
(* ================================================================= *)

Inductive OwnerMode : Type :=
| OwnerOwned
| OwnerSuspended
| OwnerShared.

Definition owner_mode_beq (a b : OwnerMode) : bool :=
  match a, b with
  | OwnerOwned, OwnerOwned => true
  | OwnerSuspended, OwnerSuspended => true
  | OwnerShared, OwnerShared => true
  | _, _ => false
  end.

Record LoanEntry : Type := mkLoan {
  ln_id : loan_id;
  ln_parent : loc_id;
  ln_shared : bool;
  ln_local : bool;
  ln_active : bool;
  ln_duty : duty_id;
}.

Record Delta : Type := mkDelta {
  d_init : list (loc_id * InitState);
  d_owners : list (loc_id * OwnerMode);
  d_loans : list LoanEntry;
  d_duties : list duty_id;
}.

Fixpoint lookup_init (m : list (loc_id * InitState)) (l : loc_id) : option InitState :=
  match m with
  | [] => None
  | (k, s) :: rest => if Nat.eqb l k then Some s else lookup_init rest l
  end.

Fixpoint set_init (l : loc_id) (s : InitState) (m : list (loc_id * InitState)) : list (loc_id * InitState) :=
  match m with
  | [] => [(l, s)]
  | (k, old) :: rest =>
      if Nat.eqb l k then (k, s) :: rest else (k, old) :: set_init l s rest
  end.

Lemma lookup_set_init_eq : forall l s m,
  lookup_init (set_init l s m) l = Some s.
Proof.
  intros l s m. induction m as [| [k old] rest IH]; cbn.
  - rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb l k) eqn:Heq; cbn; rewrite Heq; [reflexivity | exact IH].
Qed.

Fixpoint lookup_owner (m : list (loc_id * OwnerMode)) (l : loc_id) : option OwnerMode :=
  match m with
  | [] => None
  | (k, md) :: rest => if Nat.eqb l k then Some md else lookup_owner rest l
  end.

Fixpoint set_owner (l : loc_id) (md : OwnerMode) (m : list (loc_id * OwnerMode)) : list (loc_id * OwnerMode) :=
  match m with
  | [] => [(l, md)]
  | (k, old) :: rest =>
      if Nat.eqb l k then (k, md) :: rest else (k, old) :: set_owner l md rest
  end.

Lemma lookup_set_owner_eq : forall l md m,
  lookup_owner (set_owner l md m) l = Some md.
Proof.
  intros l md m. induction m as [| [k old] rest IH]; cbn.
  - rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb l k) eqn:Heq; cbn; rewrite Heq; [reflexivity | exact IH].
Qed.

Fixpoint remove_one_nat (x : nat) (xs : list nat) : option (list nat) :=
  match xs with
  | [] => None
  | y :: rest =>
      if Nat.eqb x y then Some rest
      else match remove_one_nat x rest with
           | Some r => Some (y :: r)
           | None => None
           end
  end.

Fixpoint count_nat (x : nat) (xs : list nat) : nat :=
  match xs with
  | [] => 0
  | y :: rest => (if Nat.eqb x y then 1 else 0) + count_nat x rest
  end.

Lemma remove_one_nat_spec : forall x xs xs',
  remove_one_nat x xs = Some xs' ->
  In x xs /\
  count_nat x xs' + 1 = count_nat x xs /\
  (forall y, y <> x -> count_nat y xs' = count_nat y xs) /\
  length xs = S (length xs').
Proof.
  intros x xs. induction xs as [| z rest IH]; intros xs' H; cbn in H.
  - discriminate.
  - destruct (Nat.eqb x z) eqn:Hxz.
    + apply Nat.eqb_eq in Hxz. subst. inversion H; subst.
      cbn. rewrite Nat.eqb_refl. repeat split; auto; try apply Nat.add_comm.
      intros y Hneq. destruct (Nat.eqb y z) eqn:Hyz; [apply Nat.eqb_eq in Hyz; congruence | reflexivity].
    + destruct (remove_one_nat x rest) as [r |] eqn:Hrec; [| discriminate].
      inversion H; subst. specialize (IH r eq_refl) as [Hin [Hc [Hother Hlen]]].
      cbn. rewrite Hxz. repeat split.
      * right. exact Hin.
      * exact Hc.
      * intros y Hneq. destruct (Nat.eqb y z); [f_equal; apply Hother; exact Hneq | apply Hother; exact Hneq].
      * cbn. rewrite Hlen. reflexivity.
Qed.

Fixpoint consume_duties_once (ds : list duty_id) (avail : list duty_id) : option (list duty_id) :=
  match ds with
  | [] => Some avail
  | d :: rest =>
      match remove_one_nat d avail with
      | Some avail' => consume_duties_once rest avail'
      | None => None
      end
  end.

Lemma consume_duties_once_length : forall ds avail avail',
  consume_duties_once ds avail = Some avail' ->
  length avail = length ds + length avail'.
Proof.
  intros ds. induction ds as [| d rest IH]; intros avail avail' H; cbn in H.
  - inversion H; subst. reflexivity.
  - destruct (remove_one_nat d avail) as [avail1 |] eqn:Hr; [| discriminate].
    destruct (remove_one_nat_spec d avail avail1 Hr) as [_ [_ [_ Hlen1]]].
    specialize (IH avail1 avail' H). unfold duty_id in *. cbn. rewrite Hlen1, IH. reflexivity.
Qed.

Definition has_active_loan_for (p : loc_id) (loans : list LoanEntry) : bool :=
  existsb (fun ln => ln_active ln && Nat.eqb (ln_parent ln) p) loans.

Definition restore_owners_for_loans
    (owners : list (loc_id * OwnerMode)) (closed remaining_loans : list LoanEntry)
    : list (loc_id * OwnerMode) :=
  map (fun '(p, md) =>
    if owner_mode_beq md OwnerSuspended && negb (has_active_loan_for p remaining_loans) && has_active_loan_for p closed
    then (p, OwnerOwned)
    else (p, md)) owners.

Lemma lookup_restore_owner : forall owners closed remaining p md,
  lookup_owner owners p = Some md ->
  lookup_owner (restore_owners_for_loans owners closed remaining) p =
    Some (if owner_mode_beq md OwnerSuspended && negb (has_active_loan_for p remaining)
             && has_active_loan_for p closed then OwnerOwned else md).
Proof.
  intros owners closed remaining p md Hlook.
  induction owners as [|[k m] rest IH]; cbn in *; [discriminate|].
  destruct (Nat.eqb p k) eqn:Hpk.
  - apply Nat.eqb_eq in Hpk. subst. inversion Hlook; subst.
    destruct (owner_mode_beq md OwnerSuspended && negb (has_active_loan_for k remaining)
              && has_active_loan_for k closed); cbn; rewrite Nat.eqb_refl; reflexivity.
  - destruct (owner_mode_beq m OwnerSuspended && negb (has_active_loan_for k remaining)
              && has_active_loan_for k closed); cbn; rewrite Hpk; apply IH; exact Hlook.
Qed.

Definition close_non_escaping_loans (ex : ExitKind) (d : Delta) : option Delta :=
  let local_loans := filter (fun ln => ln_active ln && ln_local ln) (d_loans d) in
  let surviving_loans :=
    match ex with
    | ExitReturnedLoan =>
        filter (fun ln => ln_active ln && negb (ln_local ln) && ln_shared ln) (d_loans d)
    | _ =>
        filter (fun ln => ln_active ln && negb (ln_local ln)) (d_loans d)
    end in
  let local_duties := map ln_duty local_loans in
  match consume_duties_once local_duties (d_duties d) with
  | None => None
  | Some duties' =>
      Some (mkDelta
        (d_init d)
        (restore_owners_for_loans (d_owners d) local_loans surviving_loans)
        surviving_loans
        duties')
  end.

Definition NoActiveLocalLoans (d : Delta) : Prop :=
  forall ln, In ln (d_loans d) -> ln_local ln = false.

Definition AllLocalParentsRestored (d_in d_out : Delta) : Prop :=
  forall ln,
    In ln (d_loans d_in) ->
    ln_active ln = true ->
    ln_local ln = true ->
    has_active_loan_for (ln_parent ln) (d_loans d_out) = false ->
    lookup_owner (d_owners d_in) (ln_parent ln) = Some OwnerSuspended ->
    lookup_owner (d_owners d_out) (ln_parent ln) = Some OwnerOwned.

Theorem loan_restoration_all_exits :
  forall ex d d',
    close_non_escaping_loans ex d = Some d' ->
    let local_loans := filter (fun ln => ln_active ln && ln_local ln) (d_loans d) in
    NoActiveLocalLoans d' /\
    length (d_duties d) = length local_loans + length (d_duties d') /\
    AllLocalParentsRestored d d' /\
    (ex = ExitReturnedLoan ->
      forall ln_ret,
        In ln_ret (d_loans d) ->
        ln_active ln_ret = true ->
        ln_local ln_ret = false ->
        ln_shared ln_ret = true ->
        lookup_owner (d_owners d) (ln_parent ln_ret) = Some OwnerSuspended ->
        In ln_ret (d_loans d') /\
        lookup_owner (d_owners d') (ln_parent ln_ret) = Some OwnerSuspended).
Proof.
  intros ex d d' Hclose local_loans.
  unfold close_non_escaping_loans in Hclose.
  destruct (consume_duties_once (map ln_duty (filter (fun ln => ln_active ln && ln_local ln) (d_loans d))) (d_duties d))
    as [duties' |] eqn:Hcons; [| discriminate].
  inversion Hclose; subst; cbn in *.
  split; [| split; [| split]].
  - (* NoActiveLocalLoans *)
    unfold NoActiveLocalLoans; cbn.
    intros ln Hin.
    destruct ex; apply filter_In in Hin as [_ Hloc];
      repeat rewrite andb_true_iff in Hloc;
      repeat match goal with
             | H : _ /\ _ |- _ => destruct H
             | H : negb _ = true |- _ => apply negb_true_iff in H; exact H
             end.
  - (* Duties consumed once *)
    apply consume_duties_once_length in Hcons.
    rewrite length_map in Hcons. exact Hcons.
  - (* AllLocalParentsRestored *)
    unfold AllLocalParentsRestored; cbn.
    intros ln Hin Hact Hlocal Hno Hsusp.
    rewrite (lookup_restore_owner _ _ _ _ _ Hsusp). unfold has_active_loan_for. rewrite Hno. cbn.
    assert (Hclosed : has_active_loan_for (ln_parent ln) local_loans = true).
    { apply existsb_exists. exists ln. split.
      - apply filter_In. split; [exact Hin|rewrite Hact, Hlocal; reflexivity].
      - rewrite Hact, Nat.eqb_refl. reflexivity. }
    unfold local_loans, has_active_loan_for in Hclosed. rewrite Hclosed. reflexivity.
  - (* ExitReturnedLoan preserves shared returned loan and keeps parent suspended *)
    intros -> ln_ret Hin Hact Hnloc Hsh Hsusp.
    assert (Hin_surv : In ln_ret (filter (fun ln => ln_active ln && negb (ln_local ln) && ln_shared ln) (d_loans d))).
    { apply filter_In. split; [exact Hin | rewrite Hact, Hnloc, Hsh; reflexivity]. }
    split; [exact Hin_surv |].
    rewrite (lookup_restore_owner _ _ _ _ _ Hsusp).
    assert (Hactive : has_active_loan_for (ln_parent ln_ret)
      (filter (fun ln => ln_active ln && negb (ln_local ln) && ln_shared ln) (d_loans d)) = true).
    { apply existsb_exists. exists ln_ret. split;
        [exact Hin_surv | rewrite Hact, Nat.eqb_refl; reflexivity]. }
    rewrite Hactive. reflexivity.
Qed.

(* ================================================================= *)
(* 7. Synchronous Core Commands, Operational Semantics & Judgments   *)
(* ================================================================= *)

Record Sigma : Type := mkSigma {
  sig_ops : list (op_id * (AuthKind * EffectFootprint));
}.

Record Gamma : Type := mkGamma {
  gam_vals : GammaVals;
  gam_auths : AuthSet;
}.

Fixpoint lookup_sig_op (ops : list (op_id * (AuthKind * EffectFootprint))) (op : op_id)
    : option (AuthKind * EffectFootprint) :=
  match ops with
  | [] => None
  | (k, spec) :: rest => if Nat.eqb op k then Some spec else lookup_sig_op rest op
  end.

Inductive Cmd : Type :=
| CNoop
| CRet (v : Val)
| CErr (code : nat)
| CBreak
| CContinue
| CReturnLoan (lid : loan_id)
| CWrite (l : loc_id) (v : Val)
| CRead (l : loc_id)
| CReadView (view : Val)
| CAcquireLoan (ln : LoanEntry)
| CCloseLoan (lid : loan_id)
| CCall (op : op_id) (req_auth : AuthKind)
| CInlineProof (proof_id : nat) (ghost_post_ok : bool)
| CSeq (c1 c2 : Cmd)
| CIf (cond : bool) (c1 c2 : Cmd).

(* Discard a proof statement before its continuation. A terminal proof
   still returns unit, even when the preceding command returned a value. *)
Definition erased_sequence (first rest : Cmd) : Cmd :=
  match first with
  | CInlineProof _ _ => rest
  | _ => CSeq first rest
  end.

Fixpoint erase_proofs (c : Cmd) : Cmd :=
  match c with
  | CInlineProof _ _ => CInlineProof 0 true
  | CSeq c1 c2 => erased_sequence (erase_proofs c1) (erase_proofs c2)
  | CIf b c1 c2 => CIf b (erase_proofs c1) (erase_proofs c2)
  | other => other
  end.

Fixpoint is_proof_only_cmd (c : Cmd) : Prop :=
  match c with
  | CInlineProof _ _ => True
  | CSeq c1 c2 => is_proof_only_cmd c1 /\ is_proof_only_cmd c2
  | _ => False
  end.

Definition add_loan_entry (ln : LoanEntry) (d : Delta) : Delta :=
  mkDelta
    (d_init d)
    (set_owner (ln_parent ln) OwnerSuspended (d_owners d))
    (ln :: d_loans d)
    (ln_duty ln :: d_duties d).

Definition has_only_shared_loans_for (p : loc_id) (loans : list LoanEntry) : bool :=
  has_active_loan_for p loans &&
  forallb (fun ln => negb (ln_active ln && Nat.eqb (ln_parent ln) p) || ln_shared ln) loans.

Definition owner_can_read (p : loc_id) (d : Delta) : bool :=
  match lookup_owner (d_owners d) p with
  | Some OwnerOwned | Some OwnerShared => true
  | Some OwnerSuspended => has_only_shared_loans_for p (d_loans d)
  | None => false
  end.

Definition can_acquire (ln : LoanEntry) (d : Delta) : bool :=
  ln_active ln && ln_local ln &&
  negb (existsb (fun old => Nat.eqb (ln_id ln) (ln_id old)) (d_loans d)) &&
  negb (existsb (Nat.eqb (ln_duty ln)) (d_duties d)) &&
  match lookup_owner (d_owners d) (ln_parent ln) with
  | Some OwnerOwned => true
  | Some OwnerSuspended =>
      ln_shared ln && has_only_shared_loans_for (ln_parent ln) (d_loans d)
  | _ => false
  end.

Fixpoint close_single_loan (lid : loan_id) (loans : list LoanEntry) : option (LoanEntry * list LoanEntry) :=
  match loans with
  | [] => None
  | ln :: rest =>
      if Nat.eqb (ln_id ln) lid && ln_active ln
      then Some (ln, rest)
      else match close_single_loan lid rest with
           | Some (found, rest') => Some (found, ln :: rest')
           | None => None
           end
  end.

Definition returned_view_parent (view : Val) (d : Delta) : option loc_id :=
  match view with
  | VReturnedView lid parent =>
      match close_single_loan lid (d_loans d) with
      | Some (ln, _) =>
          if Nat.eqb (ln_parent ln) parent && ln_shared ln && negb (ln_local ln) &&
             existsb (Nat.eqb (ln_duty ln)) (d_duties d)
          then Some parent else None
      | None => None
      end
  | _ => None
  end.

Definition close_loan_in_delta (lid : loan_id) (d : Delta) : option Delta :=
  match close_single_loan lid (d_loans d) with
  | None => None
  | Some (ln, remaining) =>
      match remove_one_nat (ln_duty ln) (d_duties d) with
      | None => None
      | Some duties' =>
          let p := ln_parent ln in
          let owners := if has_active_loan_for p remaining then d_owners d
                        else set_owner p OwnerOwned (d_owners d) in
          Some (mkDelta
            (d_init d)
            owners
            remaining
            duties')
      end
  end.

(* [Returned shared loans](../../docs/language/core-design.md#loans-and-control-flow)
   carry the selected live loan's duty across the call. Protect that token
   while consuming the other local duties. *)
Definition transfer_shared_loan (lid : loan_id) (d : Delta) : option (loc_id * Delta) :=
  match close_single_loan lid (d_loans d) with
  | Some (ln, remaining) =>
      if ln_local ln && ln_shared ln then
        match remove_one_nat (ln_duty ln) (d_duties d) with
        | Some duties =>
            let rest := mkDelta (d_init d) (d_owners d) remaining duties in
            match close_non_escaping_loans ExitReturnedLoan rest with
            | Some clean =>
                let view := mkLoan lid (ln_parent ln) true false true (ln_duty ln) in
                match close_single_loan lid (d_loans clean) with
                | None => if existsb (Nat.eqb (ln_duty ln)) (d_duties clean) then None
                          else Some (ln_parent ln, add_loan_entry view clean)
                | Some _ => None
                end
            | None => None
            end
        | None => None
        end
      else None
  | None => None
  end.

Theorem return_without_restoration_duty : forall lid d ln remaining,
  close_single_loan lid (d_loans d) = Some (ln, remaining) ->
  ~ In (ln_duty ln) (d_duties d) ->
  transfer_shared_loan lid d = None.
Proof.
  intros lid d ln remaining Hloan Hmissing. unfold transfer_shared_loan.
  rewrite Hloan. destruct (ln_local ln && ln_shared ln); [|reflexivity].
  destruct (remove_one_nat (ln_duty ln) (d_duties d)) eqn:Hduty; [|reflexivity].
  exfalso. apply Hmissing. exact (proj1 (remove_one_nat_spec _ _ _ Hduty)).
Qed.

Theorem transferred_loan_caller_close : forall lid input p returned,
  transfer_shared_loan lid input = Some (p, returned) ->
  exists token caller,
    In token (d_duties input) /\
    d_loans returned = mkLoan lid p true false true token :: d_loans caller /\
    d_duties returned = token :: d_duties caller /\
    ~ In token (d_duties caller) /\
    lookup_owner (d_owners returned) p = Some OwnerSuspended /\
    close_loan_in_delta lid returned = Some caller /\
    close_loan_in_delta lid caller = None /\
    close_single_loan lid (d_loans caller) = None /\
    d_init caller = d_init returned /\
    lookup_owner (d_owners caller) p =
      Some (if has_active_loan_for p (d_loans caller) then OwnerSuspended else OwnerOwned).
Proof.
  intros lid input p returned H.
  unfold transfer_shared_loan in H.
  destruct (close_single_loan lid (d_loans input)) as [[ln remaining]|]; [|discriminate].
  destruct (ln_local ln && ln_shared ln); [|discriminate].
  destruct (remove_one_nat (ln_duty ln) (d_duties input)) as [duties|] eqn:Hconsume; [|discriminate].
  destruct (close_non_escaping_loans ExitReturnedLoan
    (mkDelta (d_init input) (d_owners input) remaining duties)) as [clean|]; [|discriminate].
  destruct (close_single_loan lid (d_loans clean)) as [other|] eqn:Hfresh; [discriminate|].
  destruct (existsb (Nat.eqb (ln_duty ln)) (d_duties clean)) eqn:Htoken; [discriminate|].
  inversion H; subst; clear H.
  unfold close_loan_in_delta at 1. cbn. rewrite !Nat.eqb_refl. cbn.
  eexists (ln_duty ln),
    (mkDelta (d_init clean)
      (if has_active_loan_for (ln_parent ln) (d_loans clean)
       then set_owner (ln_parent ln) OwnerSuspended (d_owners clean)
       else set_owner (ln_parent ln) OwnerOwned
              (set_owner (ln_parent ln) OwnerSuspended (d_owners clean)))
      (d_loans clean) (d_duties clean)).
  repeat split; cbn.
  - exact (proj1 (remove_one_nat_spec _ _ _ Hconsume)).
  - intro Hin. assert (existsb (Nat.eqb (ln_duty ln)) (d_duties clean) = true).
    { apply existsb_exists. exists (ln_duty ln). split; [exact Hin|apply Nat.eqb_refl]. }
    congruence.
  - apply lookup_set_owner_eq.
  - rewrite Nat.eqb_refl. reflexivity.
  - unfold close_loan_in_delta; cbn. rewrite Hfresh. reflexivity.
  - exact Hfresh.
  - unfold has_active_loan_for. destruct (existsb _ (d_loans clean)); apply lookup_set_owner_eq.
Qed.

(* Operational evaluator returning (result_val, exit_kind, store', delta', actual_footprint) *)
Fixpoint eval_cmd (sig : Sigma) (st : Store) (d : Delta) (c : Cmd)
    : option (Val * ExitKind * Store * Delta * EffectFootprint) :=
  match c with
  | CNoop =>
      Some (VUnit, ExitNormal, st, d, eff_empty)
  | CRet v =>
      Some (v, ExitNormal, st, d, eff_empty)
  | CErr code =>
      match close_non_escaping_loans ExitResultErr d with
      | Some d' => Some (VNat code, ExitResultErr, st, d', eff_empty)
      | None => None
      end
  | CBreak =>
      match close_non_escaping_loans ExitBreak d with
      | Some d' => Some (VUnit, ExitBreak, st, d', eff_empty)
      | None => None
      end
  | CContinue =>
      match close_non_escaping_loans ExitContinue d with
      | Some d' => Some (VUnit, ExitContinue, st, d', eff_empty)
      | None => None
      end
  | CReturnLoan lid =>
      match transfer_shared_loan lid d with
      | Some (p, d') => Some (VReturnedView lid p, ExitReturnedLoan, st, d', eff_empty)
      | None => None
      end
  | CWrite l v =>
      match lookup_owner (d_owners d) l, v with
      | Some OwnerOwned, VNat n =>
          let st' := store_set l n st in
          let d' := mkDelta (set_init l Init (d_init d)) (d_owners d) (d_loans d) (d_duties d) in
          Some (VUnit, ExitNormal, st', d', eff_write l)
      | _, _ => None
      end
  | CRead l =>
      match owner_can_read l d, lookup_init (d_init d) l, store_get l st with
      | true, Some Init, Some n => Some (VNat n, ExitNormal, st, d, eff_read l)
      | _, _, _ => None
      end
  | CReadView view =>
      match returned_view_parent view d with
      | Some p =>
          match lookup_init (d_init d) p, store_get p st with
          | Some Init, Some n => Some (VNat n, ExitNormal, st, d, eff_read p)
          | _, _ => None
          end
      | None => None
      end
  | CAcquireLoan ln =>
      if can_acquire ln d then Some (VUnit, ExitNormal, st, add_loan_entry ln d, eff_empty) else None
  | CCloseLoan lid =>
      match close_loan_in_delta lid d with
      | Some d' => Some (VUnit, ExitNormal, st, d', eff_empty)
      | None => None
      end
  | CCall op _ =>
      match lookup_sig_op (sig_ops sig) op with
      | Some (_, op_eff) => Some (VUnit, ExitNormal, st, d, eff_union (eff_call op) op_eff)
      | None => None
      end
  | CInlineProof _ _ =>
      (* Erased proof phase: strictly leaves runtime store and all resource state untouched *)
      Some (VUnit, ExitNormal, st, d, eff_empty)
  | CSeq c1 c2 =>
      match eval_cmd sig st d c1 with
      | None => None
      | Some (v1, ExitNormal, st1, d1, e1) =>
          match eval_cmd sig st1 d1 c2 with
          | None => None
          | Some (v2, ex2, st2, d2, e2) => Some (v2, ex2, st2, d2, eff_union e1 e2)
          end
      | Some (v1, ex1, st1, d1, e1) =>
          Some (v1, ex1, st1, d1, e1)
      end
  | CIf b c1 c2 =>
      if b then eval_cmd sig st d c1 else eval_cmd sig st d c2
  end.

Lemma exclusive_loan_blocks_owner_read : forall sig st d lid parent duty,
  eval_cmd sig st (add_loan_entry (mkLoan lid parent false true true duty) d) (CRead parent) = None.
Proof.
  intros. cbn [eval_cmd]. unfold owner_can_read. cbn [add_loan_entry d_owners ln_parent].
  rewrite lookup_set_owner_eq. unfold has_only_shared_loans_for, has_active_loan_for.
  cbn. rewrite Nat.eqb_refl. reflexivity.
Qed.

(* Compose the returned shared loan with the caller's next write.  The
   caller can only resume exclusive access when the last overlapping loan
   has ended; closing the returned loan has no storage effect of its own. *)
Theorem transferred_loan_caller_write : forall lid input p returned sig st n,
  transfer_shared_loan lid input = Some (p, returned) ->
  exists caller,
    eval_cmd sig st returned (CWrite p (VNat n)) = None /\
    eval_cmd sig st returned (CCloseLoan lid) =
      Some (VUnit, ExitNormal, st, caller, eff_empty) /\
    (has_active_loan_for p (d_loans caller) = true ->
      eval_cmd sig st returned (CSeq (CCloseLoan lid) (CWrite p (VNat n))) = None) /\
    (has_active_loan_for p (d_loans caller) = false ->
      eval_cmd sig st returned (CSeq (CCloseLoan lid) (CWrite p (VNat n))) =
        Some (VUnit, ExitNormal, store_set p n st,
          mkDelta (set_init p Init (d_init caller)) (d_owners caller)
            (d_loans caller) (d_duties caller), eff_write p)) /\
    (forall q, q <> p -> store_get q (store_set p n st) = store_get q st).
Proof.
  intros lid input p returned sig st n Htransfer.
  destruct (transferred_loan_caller_close _ _ _ _ Htransfer)
    as [token [caller [_ [_ [_ [_ [Hsuspended [Hclose [_ [_ [_ Howner]]]]]]]]]]].
  exists caller. repeat split.
  - cbn [eval_cmd]. rewrite Hsuspended. reflexivity.
  - cbn [eval_cmd]. rewrite Hclose. reflexivity.
  - intro Hactive. cbn [eval_cmd]. rewrite Hclose, Howner, Hactive. reflexivity.
  - intro Hnone. cbn [eval_cmd]. rewrite Hclose, Howner, Hnone. reflexivity.
  - intros q Hdisjoint. apply store_get_set_neq. exact Hdisjoint.
Qed.

(* ================================================================= *)
(* 8. Synchronous Core Judgment: Sigma ; Gamma ; Delta |- c : Exit(A, Q) ! E *)
(* ================================================================= *)

Definition ExitPred := ExitKind -> Delta -> Prop.

Inductive CmdJudg : Sigma -> Gamma -> Delta -> Cmd -> Ty -> ExitPred -> EffectFootprint -> Prop :=
| CJ_Noop : forall sig gam d (Q : ExitPred),
    Q ExitNormal d ->
    CmdJudg sig gam d CNoop TyUnit Q eff_empty
| CJ_Ret : forall sig gam d v A u (Q : ExitPred),
    HasValType (gam_vals gam) v A PhaseRuntime u ->
    Q ExitNormal d ->
    CmdJudg sig gam d (CRet v) A Q eff_empty
| CJ_Err : forall sig gam d d' code (Q : ExitPred),
    close_non_escaping_loans ExitResultErr d = Some d' ->
    Q ExitResultErr d' ->
    CmdJudg sig gam d (CErr code) TyNat Q eff_empty
| CJ_Break : forall sig gam d d' (Q : ExitPred),
    close_non_escaping_loans ExitBreak d = Some d' ->
    Q ExitBreak d' ->
    CmdJudg sig gam d CBreak TyUnit Q eff_empty
| CJ_Continue : forall sig gam d d' (Q : ExitPred),
    close_non_escaping_loans ExitContinue d = Some d' ->
    Q ExitContinue d' ->
    CmdJudg sig gam d CContinue TyUnit Q eff_empty
| CJ_ReturnLoan : forall sig gam d d' lid p (Q : ExitPred),
    transfer_shared_loan lid d = Some (p, d') ->
    Q ExitReturnedLoan d' ->
    CmdJudg sig gam d (CReturnLoan lid) (TyView p) Q eff_empty
| CJ_Write : forall sig gam d l n (Q : ExitPred),
    CanDischarge AuthMemoryLoan (gam_auths gam) ->
    CanDischarge AuthEffect (gam_auths gam) ->
    lookup_owner (d_owners d) l = Some OwnerOwned ->
    Q ExitNormal (mkDelta (set_init l Init (d_init d)) (d_owners d) (d_loans d) (d_duties d)) ->
    CmdJudg sig gam d (CWrite l (VNat n)) TyUnit Q (eff_write l)
| CJ_Read : forall sig gam d l (Q : ExitPred),
    CanDischarge AuthMemoryLoan (gam_auths gam) ->
    owner_can_read l d = true ->
    lookup_init (d_init d) l = Some Init ->
    Q ExitNormal d ->
    CmdJudg sig gam d (CRead l) TyNat Q (eff_read l)
| CJ_ReadView : forall sig gam d view p (Q : ExitPred),
    CanDischarge AuthMemoryLoan (gam_auths gam) ->
    returned_view_parent view d = Some p ->
    lookup_init (d_init d) p = Some Init ->
    Q ExitNormal d ->
    CmdJudg sig gam d (CReadView view) TyNat Q (eff_read p)
| CJ_AcquireLoan : forall sig gam d ln (Q : ExitPred),
    can_acquire ln d = true ->
    Q ExitNormal (add_loan_entry ln d) ->
    CmdJudg sig gam d (CAcquireLoan ln) TyUnit Q eff_empty
| CJ_CloseLoan : forall sig gam d d' lid (Q : ExitPred),
    close_loan_in_delta lid d = Some d' ->
    Q ExitNormal d' ->
    CmdJudg sig gam d (CCloseLoan lid) TyUnit Q eff_empty
| CJ_Call : forall sig gam d op req_auth op_eff (Q : ExitPred),
    lookup_sig_op (sig_ops sig) op = Some (req_auth, op_eff) ->
    CanDischarge req_auth (gam_auths gam) ->
    CanDischarge AuthEffect (gam_auths gam) ->
    Q ExitNormal d ->
    CmdJudg sig gam d (CCall op req_auth) TyUnit Q (eff_union (eff_call op) op_eff)
| CJ_InlineProof : forall sig gam d pid post_ok (Q : ExitPred),
    Q ExitNormal d ->
    CmdJudg sig gam d (CInlineProof pid post_ok) TyUnit Q eff_empty
| CJ_Seq : forall sig gam d c1 c2 A1 A2 E1 E2 (Q1 Q2 : ExitPred),
    CmdJudg sig gam d c1 A1 Q1 E1 ->
    (forall d1, Q1 ExitNormal d1 -> CmdJudg sig gam d1 c2 A2 Q2 E2) ->
    (forall ex d1, ex <> ExitNormal -> Q1 ex d1 -> Q2 ex d1) ->
    CmdJudg sig gam d (CSeq c1 c2) A2 Q2 (eff_union E1 E2)
| CJ_If : forall sig gam d b c1 c2 A E1 E2 (Q : ExitPred),
    CmdJudg sig gam d c1 A Q E1 ->
    CmdJudg sig gam d c2 A Q E2 ->
    CmdJudg sig gam d (CIf b c1 c2) A Q (eff_union E1 E2)
| CJ_SubEffect : forall sig gam d c A E1 E2 (Q : ExitPred),
    EffSub E1 E2 ->
    CmdJudg sig gam d c A Q E1 ->
    CmdJudg sig gam d c A Q E2.

(* ================================================================= *)
(* 9. Core Soundness Theorems (Remaining Zero-Axiom Theorems)        *)
(* ================================================================= *)

Theorem transferred_view_caller_read : forall lid input p returned sig st n,
  transfer_shared_loan lid input = Some (p, returned) ->
  lookup_init (d_init returned) p = Some Init -> store_get p st = Some n ->
  let view := VReturnedView lid p in
  eval_cmd sig st input (CReturnLoan lid) = Some (view, ExitReturnedLoan, st, returned, eff_empty) /\
  eval_cmd sig st returned (CReadView view) = Some (VNat n, ExitNormal, st, returned, eff_read p) /\
  (forall gam, CanDischarge AuthMemoryLoan (gam_auths gam) ->
     CmdJudg sig gam returned (CReadView view) TyNat
       (fun ex after => ex = ExitNormal /\ after = returned) (eff_read p)) /\
  exists caller, close_loan_in_delta lid returned = Some caller /\
                 eval_cmd sig st caller (CReadView view) = None.
Proof.
  intros lid input p returned sig st n Htransfer Hinit Hbyte view.
  destruct (transferred_loan_caller_close _ _ _ _ Htransfer)
    as [token [caller [_ [Hloan [Hduty [_ [_ [Hclose [_ [Hgone _]]]]]]]]]].
  assert (Hparent : returned_view_parent view returned = Some p).
  { unfold view, returned_view_parent. rewrite Hloan, Hduty. cbn.
    rewrite Nat.eqb_refl. cbn. rewrite !Nat.eqb_refl. reflexivity. }
  split; [cbn [eval_cmd]; rewrite Htransfer; reflexivity |].
  split; [cbn [eval_cmd]; rewrite Hparent, Hinit, Hbyte; reflexivity |].
  split.
  - intros gam Hauth. apply CJ_ReadView; auto.
  - exists caller. split; [exact Hclose |].
    unfold view. cbn [eval_cmd returned_view_parent]. rewrite Hgone. reflexivity.
Qed.

Lemma eval_after_read sig st d read p old body :
  eval_cmd sig st d read = Some (VNat old, ExitNormal, st, d, eff_read p) ->
  eval_cmd sig st d (CSeq read body) =
    match eval_cmd sig st d body with
    | None => None
    | Some (v, ex, st', d', eff) => Some (v, ex, st', d', eff_union (eff_read p) eff)
    end.
Proof. intro Hread. cbn [eval_cmd]. now rewrite Hread. Qed.

(* A read through the returned handle does not consume its restoration duty.
   The caller must close that handle and every sibling before the write. *)
Theorem transferred_view_caller_sequence : forall lid input p returned sig st old next,
  transfer_shared_loan lid input = Some (p, returned) ->
  lookup_init (d_init returned) p = Some Init -> store_get p st = Some old ->
  let read := CReadView (VReturnedView lid p) in
  let write := CWrite p (VNat next) in
  eval_cmd sig st returned read = Some (VNat old, ExitNormal, st, returned, eff_read p) /\
  eval_cmd sig st returned (CSeq read write) = None /\
  exists caller,
    close_loan_in_delta lid returned = Some caller /\
    eval_cmd sig st caller read = None /\
    let resume := CSeq read (CSeq (CCloseLoan lid) write) in
    eval_cmd sig st returned resume =
      if has_active_loan_for p (d_loans caller) then None
      else Some (VUnit, ExitNormal, store_set p next st,
        mkDelta (set_init p Init (d_init caller)) (d_owners caller)
          (d_loans caller) (d_duties caller), eff_union (eff_read p) (eff_write p)).
Proof.
  intros lid input p returned sig st old next Htransfer Hinit Hbyte read write.
  destruct (transferred_view_caller_read lid input p returned sig st old Htransfer Hinit Hbyte)
    as [_ [Hread [_ [after [Hafter Hstale]]]]].
  destruct (transferred_loan_caller_write lid input p returned sig st next Htransfer)
    as [caller [Hlive [Hclose [Hsibling [Hlast _]]]]].
  cbn [eval_cmd] in Hclose. rewrite Hafter in Hclose. inversion Hclose; subst after.
  split; [exact Hread |]. fold read in Hread. fold write in Hlive, Hsibling, Hlast.
  split; [rewrite (eval_after_read _ _ _ _ _ _ _ Hread), Hlive; reflexivity |].
  exists caller. split; [exact Hafter |]. split; [exact Hstale |].
  intro resume. unfold resume. rewrite (eval_after_read _ _ _ _ _ _ _ Hread).
  destruct (has_active_loan_for p (d_loans caller)).
  - rewrite (Hsibling eq_refl). reflexivity.
  - rewrite (Hlast eq_refl). reflexivity.
Qed.

Lemma eval_erased_sequence : forall sig st d first rest,
  eval_cmd sig st d (erased_sequence first rest) = eval_cmd sig st d (CSeq first rest).
Proof.
  intros sig st d first rest. destruct first; try reflexivity.
  cbn [erased_sequence eval_cmd].
  destruct (eval_cmd sig st d rest) as [[[[[v ex] st'] d'] eff] |]; [destruct eff |]; reflexivity.
Qed.

Theorem proof_only_prefix_erasure : forall prefix body,
  is_proof_only_cmd prefix ->
  erase_proofs (CSeq prefix body) = erase_proofs body.
Proof.
  intros prefix body Hpure.
  assert (Hmarker : erase_proofs prefix = CInlineProof 0 true).
  { induction prefix; cbn in *; try contradiction; try reflexivity.
    destruct Hpure as [Hfirst Hrest]. rewrite (IHprefix1 Hfirst), (IHprefix2 Hrest). reflexivity. }
  cbn [erase_proofs]. rewrite Hmarker. reflexivity.
Qed.

Lemma eval_erase_proofs : forall sig st d c,
  eval_cmd sig st d (erase_proofs c) = eval_cmd sig st d c.
Proof.
  intros sig st d c. revert st d.
  induction c; intros st d; cbn [erase_proofs]; try reflexivity.
  - rewrite eval_erased_sequence. cbn [eval_cmd].
    rewrite IHc1. destruct (eval_cmd sig st d c1) as [[[[[v1 ex1] st1] d1] e1] |]; [| reflexivity].
    destruct ex1; try reflexivity. rewrite IHc2. reflexivity.
  - cbn [eval_cmd]. destruct cond; [apply IHc1 | apply IHc2].
Qed.

Theorem phase_separation_proof_erasure : forall sig st d c1 c2,
  erase_proofs c1 = erase_proofs c2 ->
  eval_cmd sig st d c1 = eval_cmd sig st d c2.
Proof.
  intros sig st d c1 c2 Heq.
  rewrite <- (eval_erase_proofs sig st d c1).
  rewrite <- (eval_erase_proofs sig st d c2).
  rewrite Heq. reflexivity.
Qed.

Theorem inline_proof_isolation : forall sig st d c res ex st' d' eff,
  is_proof_only_cmd c ->
  eval_cmd sig st d c = Some (res, ex, st', d', eff) ->
  st' = st /\
  d_init d' = d_init d /\
  d_owners d' = d_owners d /\
  d_loans d' = d_loans d /\
  d_duties d' = d_duties d /\
  ex = ExitNormal /\
  eff = eff_empty.
Proof.
  intros sig st d c. revert st d.
  induction c; intros st d res ex st' d' eff Hpo Heval; cbn in Hpo, Heval; try contradiction.
  - inversion Heval; subst. repeat split; reflexivity.
  - destruct Hpo as [Hp1 Hp2].
    destruct (eval_cmd sig st d c1) as [[[[[v1 ex1] st1] d1] e1] |] eqn:E1; [| discriminate].
    specialize (IHc1 st d v1 ex1 st1 d1 e1 Hp1 E1) as [-> [Hi1 [Ho1 [Hl1 [Hd1 [-> ->]]]]]].
    destruct (eval_cmd sig st d1 c2) as [[[[[v2 ex2] st2] d2] e2] |] eqn:E2; [| discriminate].
    specialize (IHc2 st d1 v2 ex2 st2 d2 e2 Hp2 E2) as [-> [Hi2 [Ho2 [Hl2 [Hd2 [-> ->]]]]]].
    inversion Heval; subst.
    repeat split; try congruence; reflexivity.
Qed.

Theorem real_init_accepted : forall sig gam d0 st0 l n pid post_ok,
  CanDischarge AuthMemoryLoan (gam_auths gam) ->
  CanDischarge AuthEffect (gam_auths gam) ->
  lookup_owner (d_owners d0) l = Some OwnerOwned ->
  let prog := CSeq (CWrite l (VNat n)) (CInlineProof pid post_ok) in
  exists st1 d1,
    eval_cmd sig st0 d0 prog = Some (VUnit, ExitNormal, st1, d1, eff_union (eff_write l) eff_empty) /\
    lookup_init (d_init d1) l = Some Init /\
    CmdJudg sig gam d0 prog TyUnit
      (fun ex d' => ex = ExitNormal /\ lookup_init (d_init d') l = Some Init)
      (eff_union (eff_write l) eff_empty).
Proof.
  intros sig gam d0 st0 l n pid post_ok Hmem Heff Howner prog.
  eexists (store_set l n st0),
          (mkDelta (set_init l Init (d_init d0)) (d_owners d0) (d_loans d0) (d_duties d0)).
  split; [| split].
  - cbn. rewrite Howner. reflexivity.
  - cbn. apply lookup_set_init_eq.
  - apply (CJ_Seq sig gam d0 (CWrite l (VNat n)) (CInlineProof pid post_ok) TyUnit TyUnit
      (eff_write l) eff_empty
      (fun ex d' => ex = ExitNormal /\ lookup_init (d_init d') l = Some Init)
      (fun ex d' => ex = ExitNormal /\ lookup_init (d_init d') l = Some Init)).
    + apply CJ_Write; [exact Hmem | exact Heff | exact Howner |].
      cbn. split; [reflexivity | apply lookup_set_init_eq].
    + intros d1 [_ Hinit]. apply CJ_InlineProof. split; [reflexivity | exact Hinit].
    + intros ex d1 Hneq [Heq _]. congruence.
Qed.

Theorem proof_only_init_refused : forall sig gam d0 st0 l pid,
  lookup_init (d_init d0) l = Some Uninit ->
  let c := CInlineProof pid true in
  (forall res ex st1 d1 eff,
    eval_cmd sig st0 d0 c = Some (res, ex, st1, d1, eff) ->
    lookup_init (d_init d1) l = Some Uninit /\
    lookup_init (d_init d1) l <> Some Init) /\
  ~ CmdJudg sig gam d0 c TyUnit
      (fun ex d' => ex = ExitNormal /\ lookup_init (d_init d') l = Some Init)
      eff_empty.
Proof.
  intros sig gam d0 st0 l pid Huninit c.
  assert (Hpo : is_proof_only_cmd c) by exact I.
  split.
  - intros res ex st1 d1 eff Heval.
    apply inline_proof_isolation in Heval as [_ [Hi _]]; [| exact Hpo].
    rewrite Hi, Huninit. split; [reflexivity | discriminate].
  - intro Hjudg.
    assert (Hkeep : forall sig0 gam0 d_in c0 A Q E,
      CmdJudg sig0 gam0 d_in c0 A Q E ->
      is_proof_only_cmd c0 ->
      Q ExitNormal d_in).
    { intros sig0 gam0 d_in c0 A Q E HJ.
      induction HJ; intro Hpc; cbn in Hpc; try contradiction; auto.
      - destruct Hpc as [Hp1 Hp2]. apply (H0 _ (IHHJ Hp1) Hp2). }
    specialize (Hkeep _ _ _ _ _ _ _ Hjudg Hpo) as [_ Hinit].
    rewrite Huninit in Hinit. discriminate.
Qed.

(* Prove operational preservation alongside effect soundness in one clean theorem! *)
Theorem cmd_judg_sound :
  forall sig gam d c A Q E,
    CmdJudg sig gam d c A Q E ->
    forall st res ex st_out d_out actual_eff,
      eval_cmd sig st d c = Some (res, ex, st_out, d_out, actual_eff) ->
      Q ex d_out /\ EffSub actual_eff E.
Proof.
  intros sig gam d c A Q E HJ.
  induction HJ; intros st res ex st_out d_out actual_eff Heval; cbn in Heval.
  - inversion Heval; subst. split; [exact H | apply eff_sub_empty].
  - inversion Heval; subst. split; [exact H0 | apply eff_sub_empty].
  - rewrite H in Heval. inversion Heval; subst. split; [exact H0 | apply eff_sub_empty].
  - rewrite H in Heval. inversion Heval; subst. split; [exact H0 | apply eff_sub_empty].
  - rewrite H in Heval. inversion Heval; subst. split; [exact H0 | apply eff_sub_empty].
  - rewrite H in Heval. inversion Heval; subst. split; [exact H0 | apply eff_sub_empty].
  - rewrite H1 in Heval. inversion Heval; subst. split; [exact H2 | apply eff_sub_refl].
  - rewrite H0, H1 in Heval. destruct (store_get l st); [| discriminate].
    inversion Heval; subst. split; [exact H2 | apply eff_sub_refl].
  - rewrite H0, H1 in Heval. destruct (store_get p st); [| discriminate].
    inversion Heval; subst. split; [exact H2 | apply eff_sub_refl].
  - rewrite H in Heval. inversion Heval; subst. split; [exact H0 | apply eff_sub_refl].
  - rewrite H in Heval. inversion Heval; subst. split; [exact H0 | apply eff_sub_refl].
  - rewrite H in Heval. inversion Heval; subst. split; [exact H2 | apply eff_sub_refl].
  - inversion Heval; subst. split; [exact H | apply eff_sub_refl].
  - destruct (eval_cmd sig st d c1) as [[[[[v1 ex1] st1] d1] e1] |] eqn:Hev1; [| discriminate].
    specialize (IHHJ st v1 ex1 st1 d1 e1 Hev1) as [HQ1 He1].
    destruct ex1.
    + destruct (eval_cmd sig st1 d1 c2) as [[[[[v2 ex2] st2] d2] e2] |] eqn:Hev2; [| discriminate].
      inversion Heval; subst.
      specialize (H0 d1 HQ1 st1 res ex st_out d_out e2 Hev2) as [HQ2 He2].
      split; [exact HQ2 | apply eff_sub_union_mono; assumption].
    + inversion Heval; subst. split; [apply H1; [discriminate | exact HQ1] | eapply eff_sub_trans; [exact He1 | apply eff_sub_union_l]].
    + inversion Heval; subst. split; [apply H1; [discriminate | exact HQ1] | eapply eff_sub_trans; [exact He1 | apply eff_sub_union_l]].
    + inversion Heval; subst. split; [apply H1; [discriminate | exact HQ1] | eapply eff_sub_trans; [exact He1 | apply eff_sub_union_l]].
    + inversion Heval; subst. split; [apply H1; [discriminate | exact HQ1] | eapply eff_sub_trans; [exact He1 | apply eff_sub_union_l]].
  - destruct b.
    + specialize (IHHJ1 st res ex st_out d_out actual_eff Heval) as [HQ He].
      split; [exact HQ | eapply eff_sub_trans; [exact He | apply eff_sub_union_l]].
    + specialize (IHHJ2 st res ex st_out d_out actual_eff Heval) as [HQ He].
      split; [exact HQ | eapply eff_sub_trans; [exact He | apply eff_sub_union_r]].
  - specialize (IHHJ st res ex st_out d_out actual_eff Heval) as [HQ He].
    split; [exact HQ | eapply eff_sub_trans; [exact He | exact H]].
Qed.

Theorem effect_composition_sound :
  forall sig gam d c A Q E st res ex st' d' actual_eff,
    CmdJudg sig gam d c A Q E ->
    eval_cmd sig st d c = Some (res, ex, st', d', actual_eff) ->
    EffSub actual_eff E.
Proof.
  intros sig gam d c A Q E st res ex st' d' actual_eff HJ Heval.
  destruct (cmd_judg_sound sig gam d c A Q E HJ st res ex st' d' actual_eff Heval) as [_ He].
  exact He.
Qed.

(* Command-level return substitution preserves runtime phase and typing *)
Theorem cmd_ret_subst_preserves_typing :
  forall sig G auths d x A_x p_x u_x v_sub e B Q,
    HasValType [] v_sub A_x p_x u_x ->
    CmdJudg sig (mkGamma ((x, (A_x, p_x, u_x)) :: G) auths) d (CRet e) B Q eff_empty ->
    CmdJudg sig (mkGamma G auths) d (CRet (subst_val x v_sub e)) B Q eff_empty.
Proof.
  intros sig G auths d x A_x p_x u_x v_sub e B Q Hsub HJ.
  assert (HT : exists u, HasValType G (subst_val x v_sub e) B PhaseRuntime u).
  { clear -Hsub HJ.
    remember (mkGamma ((x, (A_x, p_x, u_x)) :: G) auths) as gam eqn:Hg.
    remember (CRet e) as c eqn:Hc.
    induction HJ; try discriminate; subst; cbn in *.
    - inversion Hc; subst. exists u.
      eapply value_substitution_preserves_phase_and_typing; [exact Hsub | exact H].
    - apply IHHJ; reflexivity. }
  assert (HQ : Q ExitNormal d).
  { clear -HJ.
    remember (mkGamma ((x, (A_x, p_x, u_x)) :: G) auths) as gam eqn:Hg.
    remember (CRet e) as c eqn:Hc.
    induction HJ; try discriminate; subst; cbn in *.
    - inversion Hc; subst. exact H0.
    - apply IHHJ; reflexivity. }
  destruct HT as [u HT].
  eapply CJ_Ret; [exact HT | exact HQ].
Qed.

End SyncCore.

Module PacketExitModel.
Import SyncCore.

(* Locations 1, 2 and 3 represent a destination byte, a packet byte and the
   result slot in the [packet core models](../toolchain/core_soundness.py#packet_validator_core_programs).
   The [validator](../../examples/first_slice.hf) supplies the five outcomes. *)
Inductive Outcome := FramingShort | BadMagicOrFlags | LengthOutOfBounds
                   | ChecksumRejected | ValidatedPacket.

Definition error_code (outcome : Outcome) : option nat :=
  match outcome with
  | FramingShort => Some 1
  | BadMagicOrFlags => Some 2
  | LengthOutOfBounds => Some 3
  | ChecksumRejected => Some 4
  | ValidatedPacket => None
  end.

(* The packet grant is shared throughout the modeled call and continuation.
   Reusing the initialized destination changes only its byte. *)
Definition packet_read_only (sig : Sigma) (st : Store) (d : Delta) : Prop :=
  lookup_owner (d_owners d) 2 = Some OwnerShared /\
  eval_cmd sig st d (CRead 2) = Some (VNat 86, ExitNormal, st, d, eff_read 2) /\
  forall n, eval_cmd sig st d (CWrite 2 (VNat n)) = None.

Definition caller_reuses_dst (sig : Sigma) (st : Store) (d : Delta) (result_slot : nat) : Prop :=
  forall n,
    match eval_cmd sig st d (CWrite 1 (VNat n)) with
    | Some (VUnit, ExitNormal, reused, after, eff) =>
        store_get 1 reused = Some n /\ store_get 2 reused = Some 86 /\
        store_get 3 reused = Some result_slot /\ eff = eff_write 1 /\
        after = d /\ packet_read_only sig reused after
    | _ => False
    end.

Definition observes (outcome : Outcome) (sig : Sigma) (st : Store) (d : Delta) (c : Cmd) : Prop :=
  match eval_cmd sig st d c with
  | None => False
  | Some (res, ex, st', d', _) =>
      let dst_byte := match outcome with FramingShort => 99 | ValidatedPacket => 86 | _ => 0 end in
      let '(value, exit_kind, result_slot, dst_owner, loans) :=
        match error_code outcome with
        | Some code => (VNat code, ExitResultErr, code, OwnerOwned, [])
        | None => (VReturnedView 2 1, ExitReturnedLoan, 1, OwnerSuspended, [mkLoan 2 1 true false true 20])
        end in
      packet_read_only sig st d /\ res = value /\ ex = exit_kind /\
      store_get 1 st' = Some dst_byte /\ store_get 2 st' = Some 86 /\
      store_get 3 st' = Some result_slot /\ lookup_init (d_init d') 3 = Some Init /\
      lookup_owner (d_owners d') 1 = Some dst_owner /\
      packet_read_only sig st' d' /\
      d_loans d' = loans /\
      match outcome with
      | ValidatedPacket =>
          d_duties d' = [20] /\
          (forall n, eval_cmd sig st' d' (CWrite 1 (VNat n)) = None) /\
          eval_cmd sig st' d' (CRead 1) = Some (VNat 86, ExitNormal, st', d', eff_read 1) /\
          eval_cmd sig st' d' (CReadView res) = Some (VNat 86, ExitNormal, st', d', eff_read 1) /\
          match eval_cmd sig st' d' (CCloseLoan 2) with
          | Some (VUnit, ExitNormal, st_after, caller, _) =>
              st_after = st' /\ d_duties caller = [] /\ d_loans caller = [] /\
              lookup_owner (d_owners caller) 1 = Some OwnerOwned /\
              eval_cmd sig st_after caller (CCloseLoan 2) = None /\
              eval_cmd sig st_after caller (CReadView res) = None /\
              caller_reuses_dst sig st_after caller result_slot
          | _ => False
          end
      | _ => d_duties d' = [] /\ caller_reuses_dst sig st' d' result_slot
      end
  end.

End PacketExitModel.
