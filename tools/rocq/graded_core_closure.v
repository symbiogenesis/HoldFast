(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.

(* Self-contained indexed graded CBV calculus closing Rows 1-3 of
   [Mechanized core limits](../../docs/extensions/graded-foundation.md#mechanized-core-review).

   Indexed-calculus boundary:
   Types (TVec elem len) depend only on first-order natural index expressions
   (IVar | INat | IAdd | IMul) over an explicit index scope ic : nat, rather than
   arbitrary computational terms. Definitional equality (ty_conv) normalizes and
   equates index arithmetic decidably via idx_norm / idx_conv, while general
   term-in-type dependency stays outside this core and routes through kernel
   replay of elaborated Gallina terms. *)

Module GradedCoreClosure.

(* 1. Index Expressions, Normalization, and Definitional Conversion *)
Inductive idx : Type := IVar (x : nat) | INat (n : nat) | IAdd (i1 i2 : idx) | IMul (i1 i2 : idx).

Fixpoint idx_eval (rho : nat -> nat) (i : idx) : nat :=
  match i with
  | IVar x => rho x
  | INat n => n
  | IAdd i1 i2 => idx_eval rho i1 + idx_eval rho i2
  | IMul i1 i2 => idx_eval rho i1 * idx_eval rho i2
  end.

Fixpoint idx_norm (i : idx) : idx :=
  match i with
  | IVar x => IVar x
  | INat n => INat n
  | IAdd i1 i2 => match idx_norm i1, idx_norm i2 with
      | INat a, INat b => INat (a + b) | INat 0, r => r | l, INat 0 => l | l, r => IAdd l r end
  | IMul i1 i2 => match idx_norm i1, idx_norm i2 with
      | INat a, INat b => INat (a * b) | INat 0, _ | _, INat 0 => INat 0
      | INat 1, r => r | l, INat 1 => l | l, r => IMul l r end
  end.

Lemma idx_norm_sound : forall i rho, idx_eval rho (idx_norm i) = idx_eval rho i.
Proof.
  induction i as [x | n | i1 IH1 i2 IH2 | i1 IH1 i2 IH2]; intro rho; cbn; try reflexivity.
  - rewrite <- IH1, <- IH2; destruct (idx_norm i1) as [| [| a] | |], (idx_norm i2) as [| [| b] | |];
      cbn; rewrite ?Nat.add_0_r; reflexivity.
  - rewrite <- IH1, <- IH2; destruct (idx_norm i1) as [| [| [| a]] | |], (idx_norm i2) as [| [| [| b]] | |];
      cbn; rewrite ?Nat.mul_0_r, ?Nat.mul_1_r, ?Nat.add_0_r; reflexivity.
Qed.

Fixpoint idx_eqb (i1 i2 : idx) : bool :=
  match i1, i2 with
  | IVar x1, IVar x2 => Nat.eqb x1 x2 | INat n1, INat n2 => Nat.eqb n1 n2
  | IAdd a1 b1, IAdd a2 b2 | IMul a1 b1, IMul a2 b2 => idx_eqb a1 a2 && idx_eqb b1 b2
  | _, _ => false
  end.

Lemma idx_eqb_sound : forall i1 i2, idx_eqb i1 i2 = true -> i1 = i2.
Proof.
  induction i1; intros [x2 | n2 | a2 b2 | a2 b2] H; cbn in H; try discriminate.
  - apply Nat.eqb_eq in H; now subst.
  - apply Nat.eqb_eq in H; now subst.
  - apply andb_prop in H as [Ha Hb]; f_equal; auto.
  - apply andb_prop in H as [Ha Hb]; f_equal; auto.
Qed.

Definition idx_conv (i1 i2 : idx) : Prop := forall rho, idx_eval rho i1 = idx_eval rho i2.
Definition idx_convb (i1 i2 : idx) : bool := idx_eqb (idx_norm i1) (idx_norm i2).

Theorem idx_conv_sound : forall i1 i2, idx_norm i1 = idx_norm i2 -> idx_conv i1 i2.
Proof. intros i1 i2 H rho; rewrite <- (idx_norm_sound i1 rho), <- (idx_norm_sound i2 rho), H; reflexivity. Qed.

Theorem idx_convb_sound : forall i1 i2, idx_convb i1 i2 = true -> idx_conv i1 i2.
Proof. intros i1 i2 H; apply idx_conv_sound, idx_eqb_sound, H. Qed.

(* 2. Types, Conversion, and Equational Equivalence *)
Inductive Ty : Type :=
| TNat | TBool | TVec (elem : Ty) (len : idx) | TBox (q : nat) (A : Ty) | TFun (q : nat) (A B : Ty).

Inductive ty_conv : Ty -> Ty -> Prop :=
| TC_Nat : ty_conv TNat TNat
| TC_Bool : ty_conv TBool TBool
| TC_Vec : forall e1 e2 l1 l2, ty_conv e1 e2 -> idx_conv l1 l2 -> ty_conv (TVec e1 l1) (TVec e2 l2)
| TC_Box : forall q A1 A2, ty_conv A1 A2 -> ty_conv (TBox q A1) (TBox q A2)
| TC_Fun : forall q A1 A2 B1 B2, ty_conv A1 A2 -> ty_conv B1 B2 -> ty_conv (TFun q A1 B1) (TFun q A2 B2).

Fixpoint ty_convb (A B : Ty) : bool :=
  match A, B with
  | TNat, TNat | TBool, TBool => true
  | TVec e1 l1, TVec e2 l2 => ty_convb e1 e2 && idx_convb l1 l2
  | TBox q1 A1, TBox q2 A2 => Nat.eqb q1 q2 && ty_convb A1 A2
  | TFun q1 A1 B1, TFun q2 A2 B2 => Nat.eqb q1 q2 && ty_convb A1 A2 && ty_convb B1 B2
  | _, _ => false
  end.

Theorem ty_convb_sound : forall A B, ty_convb A B = true -> ty_conv A B.
Proof.
  induction A as [| | e1 IHe l1 | q1 A1 IHA | q1 A1 IHA B1 IHB];
    intros [| | e2 l2 | q2 A3 | q2 A3 B2] H; cbn in H; try discriminate.
  - constructor.
  - constructor.
  - apply andb_prop in H as [He Hl]; constructor; [apply IHe | apply idx_convb_sound]; assumption.
  - apply andb_prop in H as [Hq HA]; apply Nat.eqb_eq in Hq; subst; constructor; auto.
  - apply andb_prop in H as [H1 HB]; apply andb_prop in H1 as [Hq HA]; apply Nat.eqb_eq in Hq; subst; constructor; auto.
Qed.

Lemma ty_conv_refl : forall A, ty_conv A A.
Proof. induction A; constructor; auto; intro; reflexivity. Qed.

Lemma ty_conv_sym : forall A B, ty_conv A B -> ty_conv B A.
Proof. induction 1; constructor; auto; intro rho; symmetry; auto. Qed.

Lemma ty_conv_trans : forall A B C, ty_conv A B -> ty_conv B C -> ty_conv A C.
Proof.
  intros A B C H1; revert C; induction H1; intros C H2; inversion H2; subst; constructor; eauto.
  intro rho; etransitivity; eauto.
Qed.

Theorem ty_conv_equiv :
  (forall A, ty_conv A A) /\ (forall A B, ty_conv A B -> ty_conv B A) /\
  (forall A B C, ty_conv A B -> ty_conv B C -> ty_conv A C).
Proof. repeat split; [exact ty_conv_refl | exact ty_conv_sym | exact ty_conv_trans]. Qed.

Theorem vec_index_arith_conv : ty_conv (TVec TNat (IAdd (INat 1) (INat 1))) (TVec TNat (INat 2)).
Proof. apply ty_convb_sound; reflexivity. Qed.

(* 3. Demand Vectors, Type-Use Accounting, and Zero-Type-Use Irrelevance *)
Fixpoint zero_vec (n : nat) : list nat := match n with 0 => [] | S n' => 0 :: zero_vec n' end.
Fixpoint unit_vec (n x : nat) : list nat :=
  match n, x with 0, _ => [] | S n', 0 => 1 :: zero_vec n' | S n', S x' => 0 :: unit_vec n' x' end.
Fixpoint add_vec (u v : list nat) : list nat :=
  match u, v with a :: u', b :: v' => (a + b) :: add_vec u' v' | _, _ => [] end.
Definition scale_vec (k : nat) (u : list nat) : list nat := map (fun a => k * a) u.

Lemma zero_vec_length : forall n, length (zero_vec n) = n.
Proof. induction n; cbn; auto. Qed.
Lemma unit_vec_length : forall n x, length (unit_vec n x) = n.
Proof. induction n; intros [| x']; cbn; auto using zero_vec_length. Qed.
Lemma add_vec_length : forall u v, length u = length v -> length (add_vec u v) = length u.
Proof. induction u; intros [| b v'] H; cbn in *; try discriminate; auto. Qed.
Lemma scale_vec_length : forall k u, length (scale_vec k u) = length u.
Proof. intros k u; unfold scale_vec; apply length_map. Qed.
Lemma add_vec_0_l : forall u, add_vec (zero_vec (length u)) u = u.
Proof. induction u; cbn; [reflexivity | f_equal; auto]. Qed.
Lemma add_vec_0_r : forall u, add_vec u (zero_vec (length u)) = u.
Proof. induction u; cbn; [reflexivity | rewrite IHu, Nat.add_0_r; reflexivity]. Qed.
Lemma scale_vec_0 : forall u, scale_vec 0 u = zero_vec (length u).
Proof. unfold scale_vec; induction u; cbn; [reflexivity | f_equal; auto]. Qed.
Lemma scale_vec_1 : forall u, scale_vec 1 u = u.
Proof. unfold scale_vec; induction u; cbn; [reflexivity | f_equal; [lia | exact IHu]]. Qed.
Lemma scale_vec_add : forall k u v, scale_vec k (add_vec u v) = add_vec (scale_vec k u) (scale_vec k v).
Proof. intros k; unfold scale_vec; induction u; intros [| b v']; cbn; try reflexivity; rewrite IHu, Nat.mul_add_distr_l; reflexivity. Qed.
Lemma scale_vec_mul : forall k1 k2 u, scale_vec k1 (scale_vec k2 u) = scale_vec (k1 * k2) u.
Proof. intros k1 k2; unfold scale_vec; induction u; cbn; [reflexivity | rewrite IHu, Nat.mul_assoc; reflexivity]. Qed.
Lemma nth_add_vec : forall u v k, length u = length v -> nth k (add_vec u v) 0 = nth k u 0 + nth k v 0.
Proof. induction u; intros [| b v'] [| k] H; cbn in *; try discriminate; try lia; auto. Qed.
Lemma nth_unit_vec_eq : forall n k, k < n -> nth k (unit_vec n k) 0 = 1.
Proof. induction n; intros [| k] H; cbn; try lia; auto; apply IHn; lia. Qed.

Fixpoint idx_demand (n : nat) (i : idx) : list nat :=
  match i with
  | IVar x => unit_vec n x | INat _ => zero_vec n
  | IAdd i1 i2 | IMul i1 i2 => add_vec (idx_demand n i1) (idx_demand n i2)
  end.

Fixpoint ty_demand (n : nat) (A : Ty) : list nat :=
  match A with
  | TNat | TBool => zero_vec n
  | TVec elem len => add_vec (ty_demand n elem) (idx_demand n len)
  | TBox _ A1 => ty_demand n A1
  | TFun _ A1 B1 => add_vec (ty_demand n A1) (ty_demand n B1)
  end.

Lemma idx_demand_length : forall n i, length (idx_demand n i) = n.
Proof. intros n i; induction i; cbn; auto using unit_vec_length, zero_vec_length; rewrite add_vec_length; congruence. Qed.
Lemma ty_demand_length : forall n A, length (ty_demand n A) = n.
Proof.
  intros n A; induction A; cbn; auto using zero_vec_length.
  - rewrite add_vec_length; [exact IHA | rewrite IHA, idx_demand_length; reflexivity].
  - rewrite add_vec_length; [exact IHA1 | congruence].
Qed.

Fixpoint subst_idx (k : nat) (j i : idx) : idx :=
  match i with
  | IVar x => if Nat.eqb x k then j else IVar x | INat n => INat n
  | IAdd i1 i2 => IAdd (subst_idx k j i1) (subst_idx k j i2)
  | IMul i1 i2 => IMul (subst_idx k j i1) (subst_idx k j i2)
  end.
Fixpoint subst_ty (k : nat) (j : idx) (A : Ty) : Ty :=
  match A with
  | TNat => TNat | TBool => TBool
  | TVec elem len => TVec (subst_ty k j elem) (subst_idx k j len)
  | TBox q A1 => TBox q (subst_ty k j A1)
  | TFun q A1 B1 => TFun q (subst_ty k j A1) (subst_ty k j B1)
  end.

Lemma zero_idx_use_irrel : forall n k i j, k < n -> nth k (idx_demand n i) 0 = 0 -> subst_idx k j i = i.
Proof.
  intros n k; induction i; intros j Hlt H; cbn in *; try reflexivity.
  - destruct (Nat.eqb x k) eqn:Heq; [| reflexivity].
    apply Nat.eqb_eq in Heq; subst x; rewrite nth_unit_vec_eq in H by exact Hlt; discriminate.
  - rewrite nth_add_vec in H by (rewrite !idx_demand_length; reflexivity); rewrite IHi1, IHi2; try lia; reflexivity.
  - rewrite nth_add_vec in H by (rewrite !idx_demand_length; reflexivity); rewrite IHi1, IHi2; try lia; reflexivity.
Qed.

Theorem zero_type_use_irrelevance : forall n k A j, k < n -> nth k (ty_demand n A) 0 = 0 -> subst_ty k j A = A.
Proof.
  intros n k; induction A; intros j Hlt H; cbn in *; try reflexivity.
  - rewrite nth_add_vec in H by (rewrite ty_demand_length, idx_demand_length; reflexivity).
    rewrite IHA, (zero_idx_use_irrel n k len j); try lia; reflexivity.
  - f_equal; auto.
  - rewrite nth_add_vec in H by (rewrite !ty_demand_length; reflexivity); rewrite IHA1, IHA2; try lia; reflexivity.
Qed.

(* 4. Terms, Graded Typing, Conversion, and Substitution *)
Definition Ctx := list (nat * nat * Ty).

Inductive Term : Type :=
| TmVar (x : nat) | TmNat (n : nat) | TmBool (b : bool) | TmAdd (t1 t2 : Term)
| TmIf (c t1 t2 : Term) | TmVNil (elem : Ty) | TmVCons (hd tl : Term) | TmVHead (v : Term)
| TmLam (q : nat) (A : Ty) (body : Term) | TmApp (f arg : Term)
| TmBox (q : nat) (t : Term) | TmUnbox (q : nat) (b body : Term)
| TmLet (q : nat) (rhs body : Term) | TmFix (q : nat) (A B : Ty) (body : Term).

Fixpoint is_pure_val (t : Term) : bool :=
  match t with
  | TmNat _ | TmBool _ | TmVNil _ | TmLam _ _ _ | TmFix _ _ _ _ => true
  | TmVCons hd tl => is_pure_val hd && is_pure_val tl
  | TmBox _ t1 => is_pure_val t1
  | _ => false
  end.

Definition up_ren (r : nat -> nat) (x : nat) : nat := match x with 0 => 0 | S y => S (r y) end.
Definition insert_ren (k x : nat) : nat := if Nat.ltb x k then x else S x.

Fixpoint ren_term (r : nat -> nat) (t : Term) : Term :=
  match t with
  | TmVar x => TmVar (r x) | TmNat n => TmNat n | TmBool b => TmBool b
  | TmAdd t1 t2 => TmAdd (ren_term r t1) (ren_term r t2)
  | TmIf c t1 t2 => TmIf (ren_term r c) (ren_term r t1) (ren_term r t2)
  | TmVNil elem => TmVNil elem | TmVCons hd tl => TmVCons (ren_term r hd) (ren_term r tl)
  | TmVHead v => TmVHead (ren_term r v) | TmLam q A body => TmLam q A (ren_term (up_ren r) body)
  | TmApp f arg => TmApp (ren_term r f) (ren_term r arg) | TmBox q t1 => TmBox q (ren_term r t1)
  | TmUnbox q b body => TmUnbox q (ren_term r b) (ren_term (up_ren r) body)
  | TmLet q rhs body => TmLet q (ren_term r rhs) (ren_term (up_ren r) body)
  | TmFix q A B body => TmFix q A B (ren_term (up_ren (up_ren r)) body)
  end.

Fixpoint subst_term (k : nat) (s t : Term) : Term :=
  match t with
  | TmVar x => if Nat.eqb x k then s else if Nat.ltb k x then TmVar (pred x) else TmVar x
  | TmNat n => TmNat n | TmBool b => TmBool b
  | TmAdd t1 t2 => TmAdd (subst_term k s t1) (subst_term k s t2)
  | TmIf c t1 t2 => TmIf (subst_term k s c) (subst_term k s t1) (subst_term k s t2)
  | TmVNil elem => TmVNil elem | TmVCons hd tl => TmVCons (subst_term k s hd) (subst_term k s tl)
  | TmVHead v => TmVHead (subst_term k s v)
  | TmLam q A body => TmLam q A (subst_term (S k) (ren_term S s) body)
  | TmApp f arg => TmApp (subst_term k s f) (subst_term k s arg)
  | TmBox q t1 => TmBox q (subst_term k s t1)
  | TmUnbox q b body => TmUnbox q (subst_term k s b) (subst_term (S k) (ren_term S s) body)
  | TmLet q rhs body => TmLet q (subst_term k s rhs) (subst_term (S k) (ren_term S s) body)
  | TmFix q A B body => TmFix q A B (subst_term (S (S k)) (ren_term S (ren_term S s)) body)
  end.

Fixpoint idx_wf (ic : nat) (i : idx) : Prop :=
  match i with IVar x => x < ic | INat _ => True | IAdd i1 i2 | IMul i1 i2 => idx_wf ic i1 /\ idx_wf ic i2 end.
Fixpoint ty_wf (ic : nat) (A : Ty) : Prop :=
  match A with
  | TNat | TBool => True | TVec elem len => ty_wf ic elem /\ idx_wf ic len
  | TBox _ A1 => ty_wf ic A1 | TFun _ A1 B1 => ty_wf ic A1 /\ ty_wf ic B1
  end.

Inductive HasType (ic : nat) : Ctx -> list nat -> list nat -> Term -> Ty -> Prop :=
| HT_Var : forall Gamma x qc qt A,
    nth_error Gamma x = Some (qc, qt, A) ->
    HasType ic Gamma (unit_vec (length Gamma) x) (ty_demand ic A) (TmVar x) A
| HT_Nat : forall Gamma n, HasType ic Gamma (zero_vec (length Gamma)) (zero_vec ic) (TmNat n) TNat
| HT_Bool : forall Gamma b, HasType ic Gamma (zero_vec (length Gamma)) (zero_vec ic) (TmBool b) TBool
| HT_Add : forall Gamma u1 v1 t1 u2 v2 t2,
    HasType ic Gamma u1 v1 t1 TNat -> HasType ic Gamma u2 v2 t2 TNat ->
    HasType ic Gamma (add_vec u1 u2) (zero_vec ic) (TmAdd t1 t2) TNat
| HT_If : forall Gamma uc vc c ut vt t1 t2 A,
    HasType ic Gamma uc vc c TBool -> HasType ic Gamma ut vt t1 A -> HasType ic Gamma ut vt t2 A ->
    HasType ic Gamma (add_vec uc ut) vt (TmIf c t1 t2) A
| HT_VNil : forall Gamma elem, ty_wf ic elem ->
    HasType ic Gamma (zero_vec (length Gamma)) (ty_demand ic (TVec elem (INat 0))) (TmVNil elem) (TVec elem (INat 0))
| HT_VCons : forall Gamma u1 v1 hd u2 v2 tl elem len,
    HasType ic Gamma u1 v1 hd elem -> HasType ic Gamma u2 v2 tl (TVec elem len) ->
    HasType ic Gamma (add_vec u1 u2) v2 (TmVCons hd tl) (TVec elem (IAdd (INat 1) len))
| HT_VHead : forall Gamma u v t elem len,
    HasType ic Gamma u v t (TVec elem (IAdd (INat 1) len)) ->
    HasType ic Gamma u (ty_demand ic elem) (TmVHead t) elem
| HT_Lam : forall Gamma q A B u body, ty_wf ic A -> ty_wf ic B ->
    HasType ic ((q, 0, A) :: Gamma) (q :: u) (ty_demand ic B) body B ->
    HasType ic Gamma u (ty_demand ic (TFun q A B)) (TmLam q A body) (TFun q A B)
| HT_App : forall Gamma uf vf f ua va arg q A B,
    HasType ic Gamma uf vf f (TFun q A B) -> HasType ic Gamma ua va arg A ->
    HasType ic Gamma (add_vec uf (scale_vec q ua)) (ty_demand ic B) (TmApp f arg) B
| HT_Box : forall Gamma u v t q A,
    HasType ic Gamma u v t A -> HasType ic Gamma (scale_vec q u) v (TmBox q t) (TBox q A)
| HT_Unbox : forall Gamma ub vb b q A u_body body B,
    HasType ic Gamma ub vb b (TBox q A) -> ty_wf ic B ->
    HasType ic ((q, 0, A) :: Gamma) (q :: u_body) (ty_demand ic B) body B ->
    HasType ic Gamma (add_vec ub u_body) (ty_demand ic B) (TmUnbox q b body) B
| HT_Let : forall Gamma ur vr rhs A q u_body body B,
    HasType ic Gamma ur vr rhs A -> ty_wf ic B ->
    HasType ic ((q, 0, A) :: Gamma) (q :: u_body) (ty_demand ic B) body B ->
    HasType ic Gamma (add_vec (scale_vec q ur) u_body) (ty_demand ic B) (TmLet q rhs body) B
| HT_Fix : forall Gamma qf q A B u body, ty_wf ic A -> ty_wf ic B ->
    HasType ic ((qf, 0, TFun q A B) :: (q, 0, A) :: Gamma) (qf :: q :: u) (ty_demand ic B) body B ->
    HasType ic Gamma u (ty_demand ic (TFun q A B)) (TmFix q A B body) (TFun q A B)
| HT_Conv : forall Gamma u v t A B,
    HasType ic Gamma u v t A -> ty_wf ic B -> ty_conv A B -> ty_demand ic B = v ->
    HasType ic Gamma u v t B.

Lemma HasType_v_eq : forall ic Gamma u v t A, HasType ic Gamma u v t A -> v = ty_demand ic A.
Proof.
  induction 1; cbn; try reflexivity; auto.
  cbn in IHHasType2; rewrite IHHasType2; f_equal; rewrite <- (idx_demand_length ic len) at 2; symmetry; apply add_vec_0_l.
Qed.

Lemma HasType_u_len : forall ic Gamma u v t A, HasType ic Gamma u v t A -> length u = length Gamma.
Proof.
  induction 1; cbn in *; rewrite ?unit_vec_length, ?zero_vec_length, ?scale_vec_length;
    try reflexivity; try assumption;
    try (rewrite add_vec_length; [rewrite ?scale_vec_length; cbn in *; lia | rewrite ?scale_vec_length; cbn in *; lia]); lia.
Qed.

Theorem conv_preserves_demands : forall ic Gamma u v t A B,
  HasType ic Gamma u v t A -> ty_wf ic B -> ty_conv A B -> ty_demand ic B = v -> HasType ic Gamma u v t B.
Proof. intros; eapply HT_Conv; eauto. Qed.

Definition insert_at (k a : nat) (u : list nat) : list nat := firstn k u ++ a :: skipn k u.

Lemma insert_at_unit : forall k n x, unit_vec (k + S n) (insert_ren k x) = insert_at k 0 (unit_vec (k + n) x).
Proof.
  unfold insert_at, insert_ren; induction k; intros n [| x]; try reflexivity.
  - cbn; f_equal; clear; induction k; cbn; [reflexivity | f_equal; auto].
  - specialize (IHk n x); replace (S x <? S k) with (x <? k) by reflexivity; destruct (x <? k); cbn in *; f_equal; exact IHk.
Qed.
Lemma insert_at_zero : forall k n, zero_vec (k + S n) = insert_at k 0 (zero_vec (k + n)).
Proof. unfold insert_at; induction k; intro n; cbn; [reflexivity | f_equal; apply IHk]. Qed.
Lemma insert_at_add : forall k u1 u2, length u1 = length u2 -> k <= length u1 ->
  add_vec (insert_at k 0 u1) (insert_at k 0 u2) = insert_at k 0 (add_vec u1 u2).
Proof. unfold insert_at; induction k; intros [| a u1'] [| b u2'] Hlen Hle; cbn in *; try lia; try reflexivity; f_equal; apply IHk; lia. Qed.
Lemma insert_at_scale : forall k q u, scale_vec q (insert_at k 0 u) = insert_at k 0 (scale_vec q u).
Proof. intros k q u; unfold insert_at, scale_vec; rewrite map_app; cbn; rewrite Nat.mul_0_r, firstn_map, skipn_map; reflexivity. Qed.

Lemma ren_term_ext : forall r1 r2 t, (forall x, r1 x = r2 x) -> ren_term r1 t = ren_term r2 t.
Proof.
  intros r1 r2 t; revert r1 r2; induction t; intros r1 r2 H; cbn; f_equal; auto;
    try (apply IHt; intros [| x]; cbn; [reflexivity | f_equal; apply H]);
    try (apply IHt2; intros [| x]; cbn; [reflexivity | f_equal; apply H]).
  apply IHt; intros [| [| x]]; cbn; try reflexivity; f_equal; f_equal; apply H.
Qed.
Lemma ren_term_id : forall t, ren_term (fun x => x) t = t.
Proof.
  induction t; cbn; f_equal; auto;
    try (rewrite (ren_term_ext _ (fun x => x)); [try exact IHt; exact IHt2 | intros [| x]; reflexivity]).
  rewrite (ren_term_ext _ (fun x => x)); [exact IHt | intros [| [| x]]; reflexivity].
Qed.
Lemma ren_term_comp : forall r1 r2 t, ren_term r1 (ren_term r2 t) = ren_term (fun x => r1 (r2 x)) t.
Proof.
  intros r1 r2 t; revert r1 r2; induction t; intros r1 r2; cbn; f_equal; auto;
    try (first [rewrite IHt | rewrite IHt2]; apply ren_term_ext; intros [| x]; reflexivity).
  rewrite IHt; apply ren_term_ext; intros [| [| x]]; reflexivity.
Qed.
Lemma ren_insert_up : forall k z, up_ren (insert_ren k) z = insert_ren (S k) z.
Proof. intros k [| z]; cbn; [reflexivity |]; unfold insert_ren; replace (S z <? S k) with (z <? k) by reflexivity; destruct (z <? k); reflexivity. Qed.

Local Ltac len_u :=
  repeat match goal with H : HasType _ _ _ _ _ _ |- _ =>
    let Hlen := fresh "Hlen" in pose proof (HasType_u_len _ _ _ _ _ _ H) as Hlen; cbn in Hlen; clear H end;
  rewrite ?scale_vec_length, ?length_app in *; cbn in *; try lia.

Lemma weakening_k : forall ic G_lo G_hi B u v t A,
  HasType ic (G_hi ++ G_lo) u v t A ->
  HasType ic (G_hi ++ B :: G_lo) (insert_at (length G_hi) 0 u) v (ren_term (insert_ren (length G_hi)) t) A.
Proof.
  intros ic G_lo G_hi B u v t A Ht; remember (G_hi ++ G_lo) as G eqn:HG; revert G_hi B G_lo HG.
  induction Ht; intros G_hi B0 G_lo HG; subst; cbn.
  - replace (insert_at (length G_hi) 0 (unit_vec (length (G_hi ++ G_lo)) x))
      with (unit_vec (length (G_hi ++ B0 :: G_lo)) (insert_ren (length G_hi) x))
      by (rewrite !length_app; cbn; exact (insert_at_unit (length G_hi) (length G_lo) x)).
    apply HT_Var with (qc := qc) (qt := qt); unfold insert_ren; destruct (Nat.ltb x (length G_hi)) eqn:Hlt.
    + apply Nat.ltb_lt in Hlt; rewrite nth_error_app1 in H |- * by exact Hlt; exact H.
    + apply Nat.ltb_ge in Hlt; rewrite nth_error_app2 in H by exact Hlt; rewrite nth_error_app2 by lia.
      replace (S x - length G_hi) with (S (x - length G_hi)) by lia; exact H.
  - replace (insert_at (length G_hi) 0 (zero_vec (length (G_hi ++ G_lo))))
      with (zero_vec (length (G_hi ++ B0 :: G_lo))) by (rewrite !length_app; cbn; exact (insert_at_zero (length G_hi) (length G_lo))); constructor.
  - replace (insert_at (length G_hi) 0 (zero_vec (length (G_hi ++ G_lo))))
      with (zero_vec (length (G_hi ++ B0 :: G_lo))) by (rewrite !length_app; cbn; exact (insert_at_zero (length G_hi) (length G_lo))); constructor.
  - rewrite <- insert_at_add by len_u; eapply HT_Add; eauto.
  - rewrite <- insert_at_add by len_u; eapply HT_If; eauto.
  - replace (insert_at (length G_hi) 0 (zero_vec (length (G_hi ++ G_lo))))
      with (zero_vec (length (G_hi ++ B0 :: G_lo))) by (rewrite !length_app; cbn; exact (insert_at_zero (length G_hi) (length G_lo))); constructor; exact H.
  - rewrite <- insert_at_add by len_u; eapply HT_VCons; eauto.
  - eapply HT_VHead; eauto.
  - apply HT_Lam; auto; specialize (IHHt ((q, 0, A) :: G_hi) B0 G_lo eq_refl); cbn in IHHt.
    rewrite (ren_term_ext (insert_ren (S (length G_hi))) (up_ren (insert_ren (length G_hi)))) in IHHt by (intro z; symmetry; apply ren_insert_up); exact IHHt.
  - rewrite <- insert_at_add by len_u; rewrite <- insert_at_scale; eapply HT_App; eauto.
  - rewrite <- insert_at_scale; apply HT_Box; auto.
  - rewrite <- insert_at_add by len_u; eapply HT_Unbox; eauto; specialize (IHHt2 ((q, 0, A) :: G_hi) B0 G_lo eq_refl); cbn in IHHt2.
    rewrite (ren_term_ext (insert_ren (S (length G_hi))) (up_ren (insert_ren (length G_hi)))) in IHHt2 by (intro z; symmetry; apply ren_insert_up); exact IHHt2.
  - rewrite <- insert_at_add by len_u; rewrite <- insert_at_scale; eapply HT_Let; eauto; specialize (IHHt2 ((q, 0, A) :: G_hi) B0 G_lo eq_refl); cbn in IHHt2.
    rewrite (ren_term_ext (insert_ren (S (length G_hi))) (up_ren (insert_ren (length G_hi)))) in IHHt2 by (intro z; symmetry; apply ren_insert_up); exact IHHt2.
  - apply HT_Fix with (qf := qf); auto; specialize (IHHt ((qf, 0, TFun q A B) :: (q, 0, A) :: G_hi) B0 G_lo eq_refl); cbn in IHHt.
    rewrite (ren_term_ext (insert_ren (S (S (length G_hi)))) (up_ren (up_ren (insert_ren (length G_hi))))) in IHHt
      by (intros [| [| z]]; unfold insert_ren; cbn; try reflexivity; destruct (match length G_hi with 0 => false | S m' => z <=? m' end); reflexivity); exact IHHt.
  - eapply HT_Conv; eauto.
Qed.

Lemma weakening_n : forall ic G_hi G_lo u v s S,
  HasType ic G_lo u v s S ->
  HasType ic (G_hi ++ G_lo) (zero_vec (length G_hi) ++ u) v (ren_term (fun x => length G_hi + x) s) S.
Proof.
  induction G_hi as [| B rest IH]; intros G_lo u v s S Hs; cbn; [rewrite ren_term_id; exact Hs |].
  rewrite (ren_term_ext _ (fun x => insert_ren 0 (length rest + x))) by reflexivity; rewrite <- ren_term_comp.
  exact (weakening_k ic (rest ++ G_lo) [] B _ v _ S (IH G_lo u v s S Hs)).
Qed.

Definition subst_demand (k : nat) (u_s u : list nat) : list nat :=
  firstn k u ++ add_vec (skipn (S k) u) (scale_vec (nth k u 0) u_s).

Lemma subst_demand_zero : forall k n u_s, length u_s = n -> subst_demand k u_s (zero_vec (k + S n)) = zero_vec (k + n).
Proof.
  unfold subst_demand; induction k; intros n u_s Hlen; cbn; [rewrite scale_vec_0, Hlen; rewrite <- (zero_vec_length n) at 2; apply add_vec_0_r | f_equal; apply IHk; exact Hlen].
Qed.
Lemma subst_demand_add : forall k u_s u1 u2, length u1 = length u2 -> k < length u1 ->
  subst_demand k u_s (add_vec u1 u2) = add_vec (subst_demand k u_s u1) (subst_demand k u_s u2).
Proof.
  unfold subst_demand; induction k; intros u_s [| a u1'] [| b u2'] Hlen Hlt; cbn in *; try lia; [| f_equal; apply IHk; lia].
  unfold scale_vec; revert u_s u2' Hlen; clear Hlt.
  induction u1' as [| x1 r1 IH]; intros [| z rz] [| x2 r2] Hlen; cbn in *; try discriminate; try reflexivity;
    rewrite IH by lia; f_equal; rewrite Nat.mul_add_distr_r; lia.
Qed.
Lemma subst_demand_scale : forall k q u_s u, k < length u ->
  subst_demand k u_s (scale_vec q u) = scale_vec q (subst_demand k u_s u).
Proof.
  unfold subst_demand; induction k; intros q u_s [| a u'] Hlt; cbn in *; try lia; [| f_equal; apply IHk; lia].
  change (map (fun a0 : nat => q * a0) u') with (scale_vec q u');
    change (map (fun a0 : nat => q * a0) (add_vec u' (scale_vec a u_s))) with (scale_vec q (add_vec u' (scale_vec a u_s)));
    rewrite scale_vec_add, !scale_vec_mul, (Nat.mul_comm q a); reflexivity.
Qed.
Lemma subst_demand_unit_eq : forall k n u_s, length u_s = n -> subst_demand k u_s (unit_vec (k + S n) k) = zero_vec k ++ u_s.
Proof.
  unfold subst_demand; induction k; intros n u_s Hlen; cbn; [rewrite scale_vec_1, <- Hlen; apply add_vec_0_l | f_equal; apply IHk; exact Hlen].
Qed.
Lemma subst_demand_unit_lt : forall k n x u_s, x < k -> length u_s = n -> subst_demand k u_s (unit_vec (k + S n) x) = unit_vec (k + n) x.
Proof.
  unfold subst_demand; induction k; intros n [| x'] u_s Hlt Hlen; cbn in *; try lia; [| f_equal; apply IHk; lia].
  f_equal; clear IHk Hlt; induction k; cbn; [rewrite scale_vec_0, Hlen; rewrite <- (zero_vec_length n) at 2; apply add_vec_0_r | f_equal; auto].
Qed.
Lemma subst_demand_unit_gt : forall k n x u_s, k < x -> length u_s = n -> subst_demand k u_s (unit_vec (k + S n) x) = unit_vec (k + n) (pred x).
Proof.
  unfold subst_demand; induction k; intros n [| x'] u_s Hlt Hlen; cbn in *; try lia;
    [cbn; rewrite scale_vec_0, Hlen; rewrite <- (unit_vec_length n x') at 2; apply add_vec_0_r | destruct x' as [| x'']; [lia |]; cbn; f_equal; exact (IHk n (S x'') u_s ltac:(lia) Hlen)].
Qed.

Theorem subst_preserves_typing : forall ic G_lo G_hi qs qts S u_s v_s s u v t B,
  HasType ic (G_hi ++ (qs, qts, S) :: G_lo) u v t B -> HasType ic G_lo u_s v_s s S ->
  HasType ic (G_hi ++ G_lo) (subst_demand (length G_hi) u_s u) v
    (subst_term (length G_hi) (ren_term (fun x => length G_hi + x) s) t) B.
Proof.
  intros ic G_lo G_hi qs qts S0 u_s v_s s u v t B Ht Hs.
  assert (Hlus : length u_s = length G_lo) by eauto using HasType_u_len.
  assert (Hvs : v_s = ty_demand ic S0) by eauto using HasType_v_eq.
  remember (G_hi ++ (qs, qts, S0) :: G_lo) as G eqn:HG; revert G_hi qs qts S0 u_s v_s s HG Hs Hlus Hvs.
  induction Ht; intros G_hi qs qts S0 u_s v_s s HG Hs Hlus Hvs; subst; cbn.
  - rewrite !length_app; cbn; destruct (Nat.eqb x (length G_hi)) eqn:Heq.
    + apply Nat.eqb_eq in Heq; subst x; rewrite nth_error_app2, Nat.sub_diag in H by lia; cbn in H; inversion H; subst.
      rewrite subst_demand_unit_eq by exact Hlus; apply weakening_n; exact Hs.
    + destruct (Nat.ltb (length G_hi) x) eqn:Hlt.
      * apply Nat.ltb_lt in Hlt; rewrite nth_error_app2 in H by lia; destruct x as [| x']; [lia |].
        replace (S x' - length G_hi) with (S (x' - length G_hi)) in H by lia; cbn in H.
        rewrite subst_demand_unit_gt by lia; replace (length G_hi <=? x') with true by (symmetry; apply Nat.leb_le; lia).
        rewrite <- (length_app G_hi G_lo); apply HT_Var with (qc := qc) (qt := qt); rewrite nth_error_app2 by lia; exact H.
      * apply Nat.eqb_neq in Heq; apply Nat.ltb_ge in Hlt; assert (Hxlt : x < length G_hi) by lia.
        rewrite nth_error_app1 in H by exact Hxlt; rewrite subst_demand_unit_lt by lia.
        destruct x as [| x']; [| replace (length G_hi <=? x') with false by (symmetry; apply Nat.leb_gt; lia)];
          rewrite <- (length_app G_hi G_lo); apply HT_Var with (qc := qc) (qt := qt); rewrite nth_error_app1 by exact Hxlt; exact H.
  - rewrite !length_app; cbn; rewrite subst_demand_zero by exact Hlus; rewrite <- length_app; constructor.
  - rewrite !length_app; cbn; rewrite subst_demand_zero by exact Hlus; rewrite <- length_app; constructor.
  - rewrite subst_demand_add by len_u; eapply HT_Add; eauto.
  - rewrite subst_demand_add by len_u; eapply HT_If; eauto.
  - rewrite !length_app; cbn; rewrite subst_demand_zero by exact Hlus; rewrite <- length_app; constructor; exact H.
  - rewrite subst_demand_add by len_u; eapply HT_VCons; eauto.
  - eapply HT_VHead; eauto.
  - apply HT_Lam; auto; specialize (IHHt ((q, 0, A) :: G_hi) qs qts S0 u_s (ty_demand ic S0) s eq_refl Hs Hlus eq_refl); cbn in IHHt;
      rewrite ren_term_comp; erewrite ren_term_ext; [exact IHHt | reflexivity].
  - rewrite subst_demand_add, subst_demand_scale by len_u; eapply HT_App; eauto.
  - rewrite subst_demand_scale by len_u; apply HT_Box; eauto.
  - rewrite subst_demand_add by len_u; eapply HT_Unbox; eauto;
      specialize (IHHt2 ((q, 0, A) :: G_hi) qs qts S0 u_s (ty_demand ic S0) s eq_refl Hs Hlus eq_refl); cbn in IHHt2;
      rewrite ren_term_comp; erewrite ren_term_ext; [exact IHHt2 | reflexivity].
  - rewrite subst_demand_add, subst_demand_scale by len_u; eapply HT_Let; eauto;
      specialize (IHHt2 ((q, 0, A) :: G_hi) qs qts S0 u_s (ty_demand ic S0) s eq_refl Hs Hlus eq_refl); cbn in IHHt2;
      rewrite ren_term_comp; erewrite ren_term_ext; [exact IHHt2 | reflexivity].
  - apply HT_Fix with (qf := qf); auto; specialize (IHHt ((qf, 0, TFun q A B) :: (q, 0, A) :: G_hi) qs qts S0 u_s (ty_demand ic S0) s eq_refl Hs Hlus eq_refl); cbn in IHHt;
      rewrite !ren_term_comp; erewrite ren_term_ext; [exact IHHt | reflexivity].
  - eapply HT_Conv; eauto.
Qed.

(* 5. 3-Way CBV Semantics and Progress/Preservation Type Safety *)
Inductive CVal : Type :=
| VNat (n : nat) | VBool (b : bool) | VVec (xs : list CVal)
| VBox (v : CVal) | VLam (env : list CVal) (body : Term) | VFix (env : list CVal) (body : Term).

Definition Env := list CVal.
Inductive EvalOutcome : Type := EvalVal (v : CVal) | EvalOutOfFuel | EvalStuck.

Fixpoint eval (k : nat) (env : Env) (t : Term) {struct k} : EvalOutcome :=
  match k with
  | 0 => EvalOutOfFuel
  | S k' =>
      let fix go (t : Term) : EvalOutcome :=
        match t with
        | TmVar x => match nth_error env x with Some v => EvalVal v | None => EvalStuck end
        | TmNat n => EvalVal (VNat n) | TmBool b => EvalVal (VBool b)
        | TmAdd t1 t2 => match go t1, go t2 with
            | EvalVal (VNat n1), EvalVal (VNat n2) => EvalVal (VNat (n1 + n2))
            | EvalOutOfFuel, _ | EvalVal _, EvalOutOfFuel => EvalOutOfFuel | _, _ => EvalStuck end
        | TmIf c t1 t2 => match go c with
            | EvalVal (VBool true) => go t1 | EvalVal (VBool false) => go t2
            | EvalOutOfFuel => EvalOutOfFuel | _ => EvalStuck end
        | TmVNil _ => EvalVal (VVec [])
        | TmVCons hd tl => match go hd, go tl with
            | EvalVal vh, EvalVal (VVec vt) => EvalVal (VVec (vh :: vt))
            | EvalOutOfFuel, _ | EvalVal _, EvalOutOfFuel => EvalOutOfFuel | _, _ => EvalStuck end
        | TmVHead v => match go v with
            | EvalVal (VVec (vh :: _)) => EvalVal vh | EvalOutOfFuel => EvalOutOfFuel | _ => EvalStuck end
        | TmLam _ _ body => EvalVal (VLam env body) | TmFix _ _ _ body => EvalVal (VFix env body)
        | TmBox _ t1 => match go t1 with EvalVal v => EvalVal (VBox v) | o => o end
        | TmApp f arg => match go f with
            | EvalVal (VLam fe bd) => match go arg with EvalVal v => eval k' (v :: fe) bd | o => o end
            | EvalVal (VFix fe bd) => match go arg with EvalVal v => eval k' (VFix fe bd :: v :: fe) bd | o => o end
            | EvalOutOfFuel => EvalOutOfFuel | _ => EvalStuck end
        | TmUnbox _ b body => match go b with
            | EvalVal (VBox v) => eval k' (v :: env) body | EvalOutOfFuel => EvalOutOfFuel | _ => EvalStuck end
        | TmLet _ rhs body => match go rhs with EvalVal v => eval k' (v :: env) body | o => o end
        end in go t
  end.

Inductive ValHasType : CVal -> Ty -> Prop :=
| VHT_Nat : forall n, ValHasType (VNat n) TNat
| VHT_Bool : forall b, ValHasType (VBool b) TBool
| VHT_Vec : forall elem len xs, VecHasType elem xs -> idx_eval (fun _ => 0) len = length xs -> ValHasType (VVec xs) (TVec elem len)
| VHT_Box : forall q v A, ValHasType v A -> ValHasType (VBox v) (TBox q A)
| VHT_Lam : forall Gamma env u q A B body,
    EnvHasType Gamma env -> HasType 0 ((q, 0, A) :: Gamma) (q :: u) [] body B -> ValHasType (VLam env body) (TFun q A B)
| VHT_Fix : forall Gamma env qf q A B u body,
    EnvHasType Gamma env -> HasType 0 ((qf, 0, TFun q A B) :: (q, 0, A) :: Gamma) (qf :: q :: u) [] body B -> ValHasType (VFix env body) (TFun q A B)
| VHT_Conv : forall val A B, ValHasType val A -> ty_conv A B -> ValHasType val B
with VecHasType : Ty -> list CVal -> Prop :=
| VecHT_Nil : forall elem, VecHasType elem []
| VecHT_Cons : forall elem x xs, ValHasType x elem -> VecHasType elem xs -> VecHasType elem (x :: xs)
with EnvHasType : Ctx -> Env -> Prop :=
| EHT_Nil : EnvHasType [] []
| EHT_Cons : forall qc qt T Gamma v env, ValHasType v T -> EnvHasType Gamma env -> EnvHasType ((qc, qt, T) :: Gamma) (v :: env).

Lemma VecHasType_conv : forall e1 e2 xs, VecHasType e1 xs -> ty_conv e1 e2 -> VecHasType e2 xs.
Proof. intros e1 e2 xs H Hc; induction H; constructor; [eapply VHT_Conv; eauto | auto]. Qed.

Lemma EnvHasType_nth : forall Gamma env x qc qt A,
  EnvHasType Gamma env -> nth_error Gamma x = Some (qc, qt, A) -> exists v, nth_error env x = Some v /\ ValHasType v A.
Proof.
  intros Gamma env x qc qt A H; revert x; induction H; intros [| x'] Hnth; cbn in *; try discriminate;
    [inversion Hnth; subst; eauto | apply IHEnvHasType; exact Hnth].
Qed.

Lemma ty_conv_vec_inv : forall A elem len, ty_conv A (TVec elem len) -> exists e' l', A = TVec e' l' /\ ty_conv e' elem /\ idx_conv l' len.
Proof. intros A elem len H; destruct A; inversion H; subst; eauto 6. Qed.
Lemma ty_conv_box_inv : forall T q A, ty_conv T (TBox q A) -> exists A', T = TBox q A' /\ ty_conv A' A.
Proof. intros T q A H; destruct T; inversion H; subst; eauto. Qed.
Lemma ty_conv_fun_inv : forall T q A B, ty_conv T (TFun q A B) -> exists A' B', T = TFun q A' B' /\ ty_conv A' A /\ ty_conv B' B.
Proof. intros T q A B H; destruct T; inversion H; subst; eauto 6. Qed.

Lemma val_nat_canonical : forall v, ValHasType v TNat -> exists n, v = VNat n.
Proof. intros v H; remember TNat as T eqn:HT; induction H; try discriminate; eauto; subst; inversion H0; auto. Qed.
Lemma val_bool_canonical : forall v, ValHasType v TBool -> exists b, v = VBool b.
Proof. intros v H; remember TBool as T eqn:HT; induction H; try discriminate; eauto; subst; inversion H0; auto. Qed.
Lemma val_vec_canonical : forall v elem len,
  ValHasType v (TVec elem len) -> exists xs, v = VVec xs /\ VecHasType elem xs /\ idx_eval (fun _ => 0) len = length xs.
Proof.
  intros v elem len H; remember (TVec elem len) as T eqn:HT; revert elem len HT; induction H; intros elem0 len0 HT; try discriminate.
  - inversion HT; subst; eauto.
  - subst; apply ty_conv_vec_inv in H0 as [e' [l' [-> [He Hl]]]]; destruct (IHValHasType e' l' eq_refl) as [xs [-> [Hf Hlen]]].
    exists xs; repeat split; [eapply VecHasType_conv; eauto | rewrite <- Hlen; symmetry; apply Hl].
Qed.
Lemma val_box_canonical : forall v q A, ValHasType v (TBox q A) -> exists v0, v = VBox v0 /\ ValHasType v0 A.
Proof.
  intros v q A H; remember (TBox q A) as T eqn:HT; revert q A HT; induction H; intros q0 A0 HT; try discriminate.
  - inversion HT; subst; eauto.
  - subst; apply ty_conv_box_inv in H0 as [A' [-> HA]]; destruct (IHValHasType q0 A' eq_refl) as [v0 [-> Hv0]].
    exists v0; split; [reflexivity | eapply VHT_Conv; eauto].
Qed.
Lemma val_fun_canonical : forall v q A B, ValHasType v (TFun q A B) ->
  (exists Gamma fenv u A' B' body, v = VLam fenv body /\ EnvHasType Gamma fenv /\
      HasType 0 ((q, 0, A') :: Gamma) (q :: u) [] body B' /\ ty_conv A A' /\ ty_conv B' B) \/
  (exists Gamma fenv qf u A' B' body, v = VFix fenv body /\ EnvHasType Gamma fenv /\
      HasType 0 ((qf, 0, TFun q A' B') :: (q, 0, A') :: Gamma) (qf :: q :: u) [] body B' /\ ty_conv A A' /\ ty_conv B' B).
Proof.
  intros v q A B H; remember (TFun q A B) as T eqn:HT; revert q A B HT; induction H; intros q0 A0 B0 HT; try discriminate.
  - inversion HT; subst; left; exists Gamma, env, u, A0, B0, body; repeat split; auto using ty_conv_refl.
  - inversion HT; subst; right; exists Gamma, env, qf, u, A0, B0, body; repeat split; auto using ty_conv_refl.
  - subst; apply ty_conv_fun_inv in H0 as [A' [B' [-> [HA HB]]]]; destruct (IHValHasType q0 A' B' eq_refl) as [HL | HR].
    + destruct HL as [G1 [fe [u1 [A1 [B1 [bd [-> [He [Ht [Hca Hcb]]]]]]]]]]; left; exists G1, fe, u1, A1, B1, bd; repeat split; eauto using ty_conv_trans, ty_conv_sym.
    + destruct HR as [G1 [fe [qf1 [u1 [A1 [B1 [bd [-> [He [Ht [Hca Hcb]]]]]]]]]]]; right; exists G1, fe, qf1, u1, A1, B1, bd; repeat split; eauto using ty_conv_trans, ty_conv_sym.
Qed.

Lemma ty_demand_0 : forall A, ty_demand 0 A = [].
Proof. intros A; pose proof (ty_demand_length 0 A) as H; destruct (ty_demand 0 A); [reflexivity | cbn in H; discriminate]. Qed.

Lemma eval_safe : forall k Gamma env u v t A,
  HasType 0 Gamma u v t A -> EnvHasType Gamma env ->
  match eval k env t with EvalVal val => ValHasType val A | EvalOutOfFuel => True | EvalStuck => False end.
Proof.
  induction k as [| k' IH]; intros Gamma env u v t A Ht Henv; [cbn; exact I |]; cbn [eval].
  induction Ht; cbn.
  - destruct (EnvHasType_nth _ _ _ _ _ _ Henv H) as [v0 [-> Hv0]]; exact Hv0.
  - constructor.
  - constructor.
  - specialize (IHHt1 Henv); specialize (IHHt2 Henv).
    destruct (eval (S k') env t1) as [val1 | |] eqn:E1; cbn in E1; rewrite ?E1 in *; try contradiction; try exact I.
    apply val_nat_canonical in IHHt1 as [n1 ->];
      destruct (eval (S k') env t2) as [val2 | |] eqn:E2; cbn in E2; rewrite ?E2 in *; try contradiction; try exact I;
      apply val_nat_canonical in IHHt2 as [n2 ->]; constructor.
  - specialize (IHHt1 Henv); destruct (eval (S k') env c) as [vc0 | |] eqn:Ec; cbn in Ec; rewrite ?Ec in *; try contradiction; try exact I;
      apply val_bool_canonical in IHHt1 as [[] ->]; [apply IHHt2 | apply IHHt3]; exact Henv.
  - constructor; [constructor | reflexivity].
  - specialize (IHHt1 Henv); specialize (IHHt2 Henv).
    destruct (eval (S k') env hd) as [vh | |] eqn:E1; cbn in E1; rewrite ?E1 in *; try contradiction; try exact I.
    destruct (eval (S k') env tl) as [vt | |] eqn:E2; cbn in E2; rewrite ?E2 in *; try contradiction; try exact I.
    apply val_vec_canonical in IHHt2 as [xs [-> [Hfa Hlen]]]; constructor; [constructor; auto | cbn; lia].
  - specialize (IHHt Henv); destruct (eval (S k') env t) as [vt | |] eqn:Et; cbn in Et; rewrite ?Et in *; try contradiction; try exact I.
    apply val_vec_canonical in IHHt as [xs [-> [Hfa Hlen]]]; destruct xs as [| xh xt]; cbn in Hlen; [lia |]; inversion Hfa; assumption.
  - eapply VHT_Lam; [exact Henv | rewrite ty_demand_0 in Ht; exact Ht].
  - specialize (IHHt1 Henv); specialize (IHHt2 Henv).
    destruct (eval (S k') env f) as [vf0 | |] eqn:Ef; cbn in Ef; rewrite ?Ef in *; try contradiction; try exact I.
    apply val_fun_canonical in IHHt1 as
      [[G1 [fe [u1 [A' [B' [bd [-> [He [Hbd [Hca Hcb]]]]]]]]]] | [G1 [fe [qf1 [u1 [A' [B' [bd [-> [He [Hbd [Hca Hcb]]]]]]]]]]]];
      destruct (eval (S k') env arg) as [va0 | |] eqn:Ea; cbn in Ea; rewrite ?Ea in *; try contradiction; try exact I.
    + pose proof (IH _ _ _ _ _ _ Hbd (EHT_Cons _ _ _ _ _ _ (VHT_Conv _ _ _ IHHt2 Hca) He)) as Hres; destruct (eval k' (va0 :: fe) bd); auto; eapply VHT_Conv; eauto.
    + assert (Hfixv : ValHasType (VFix fe bd) (TFun q A' B')) by (eapply VHT_Fix; eauto).
      pose proof (IH _ _ _ _ _ _ Hbd (EHT_Cons _ _ _ _ _ _ Hfixv (EHT_Cons _ _ _ _ _ _ (VHT_Conv _ _ _ IHHt2 Hca) He))) as Hres;
        destruct (eval k' (VFix fe bd :: va0 :: fe) bd); auto; eapply VHT_Conv; eauto.
  - specialize (IHHt Henv); destruct (eval (S k') env t) as [vt | |] eqn:Et; cbn in Et; rewrite ?Et in *; try contradiction; try exact I; constructor; exact IHHt.
  - specialize (IHHt1 Henv); destruct (eval (S k') env b) as [vb0 | |] eqn:Eb; cbn in Eb; rewrite ?Eb in *; try contradiction; try exact I.
    apply val_box_canonical in IHHt1 as [v0 [-> Hv0]]; rewrite ty_demand_0 in Ht2; exact (IH _ _ _ _ _ _ Ht2 (EHT_Cons _ _ _ _ _ _ Hv0 Henv)).
  - specialize (IHHt1 Henv); destruct (eval (S k') env rhs) as [vr0 | |] eqn:Er; cbn in Er; rewrite ?Er in *; try contradiction; try exact I.
    rewrite ty_demand_0 in Ht2; exact (IH _ _ _ _ _ _ Ht2 (EHT_Cons _ _ _ _ _ _ IHHt1 Henv)).
  - eapply VHT_Fix; [exact Henv | rewrite ty_demand_0 in Ht; exact Ht].
  - specialize (IHHt Henv); match goal with |- match ?x with _ => _ end => destruct x end; auto; eapply VHT_Conv; eauto.
Qed.

Theorem closed_typed_never_stuck : forall k t A, HasType 0 [] [] [] t A -> eval k [] t <> EvalStuck.
Proof. intros k t A Ht Hstuck; pose proof (eval_safe k [] [] [] [] t A Ht EHT_Nil) as Hs; rewrite Hstuck in Hs; exact Hs. Qed.

Theorem eval_val_typed : forall k t A val, HasType 0 [] [] [] t A -> eval k [] t = EvalVal val -> ValHasType val A.
Proof. intros k t A val Ht Hev; pose proof (eval_safe k [] [] [] [] t A Ht EHT_Nil) as Hs; rewrite Hev in Hs; exact Hs. Qed.

(* 6. Erasure, Conversion Invariance, and Bidirectional Termination *)
Fixpoint var_unused (x : nat) (t : Term) : bool :=
  match t with
  | TmVar y => negb (Nat.eqb x y) | TmNat _ | TmBool _ | TmVNil _ => true
  | TmAdd t1 t2 | TmVCons t1 t2 | TmApp t1 t2 => var_unused x t1 && var_unused x t2
  | TmIf c t1 t2 => var_unused x c && var_unused x t1 && var_unused x t2
  | TmVHead t1 | TmBox _ t1 => var_unused x t1
  | TmLam _ _ body => var_unused (S x) body
  | TmUnbox _ b body | TmLet _ b body => var_unused x b && var_unused (S x) body
  | TmFix _ _ _ body => var_unused (S (S x)) body
  end.

Inductive ETerm : Type :=
| EUnit | EVar (x : nat) | ENat (n : nat) | EBool (b : bool) | EAdd (e1 e2 : ETerm)
| EIf (c e1 e2 : ETerm) | ENil | ECons (hd tl : ETerm) | EHead (v : ETerm)
| ELam (body : ETerm) | EApp (f arg : ETerm) | ELet (rhs body : ETerm) | EFix (body : ETerm).

Fixpoint erase (t : Term) : ETerm :=
  match t with
  | TmVar x => EVar x | TmNat n => ENat n | TmBool b => EBool b
  | TmAdd t1 t2 => EAdd (erase t1) (erase t2) | TmIf c t1 t2 => EIf (erase c) (erase t1) (erase t2)
  | TmVNil _ => ENil | TmVCons hd tl => ECons (erase hd) (erase tl) | TmVHead v => EHead (erase v)
  | TmLam _ _ body => ELam (erase body) | TmApp f arg => EApp (erase f) (erase arg)
  | TmBox _ t1 => erase t1 | TmUnbox _ b body => ELet (erase b) (erase body)
  | TmLet q rhs body =>
      if Nat.eqb q 0 && is_pure_val rhs && var_unused 0 body then ELet EUnit (erase body) else ELet (erase rhs) (erase body)
  | TmFix _ _ _ body => EFix (erase body)
  end.

Inductive ECVal : Type :=
| EVUnit | EVNat (n : nat) | EVBool (b : bool) | EVVec (xs : list ECVal)
| EVLam (env : list ECVal) (body : ETerm) | EVFix (env : list ECVal) (body : ETerm).

Inductive EEvalOutcome : Type := EEvalVal (v : ECVal) | EEvalOutOfFuel | EEvalStuck.

Fixpoint eval_erased (k : nat) (env : list ECVal) (e : ETerm) {struct k} : EEvalOutcome :=
  match k with
  | 0 => EEvalOutOfFuel
  | S k' =>
      let fix go (e : ETerm) : EEvalOutcome :=
        match e with
        | EUnit => EEvalVal EVUnit
        | EVar x => match nth_error env x with Some v => EEvalVal v | None => EEvalStuck end
        | ENat n => EEvalVal (EVNat n) | EBool b => EEvalVal (EVBool b)
        | EAdd e1 e2 => match go e1, go e2 with
            | EEvalVal (EVNat n1), EEvalVal (EVNat n2) => EEvalVal (EVNat (n1 + n2))
            | EEvalOutOfFuel, _ | EEvalVal _, EEvalOutOfFuel => EEvalOutOfFuel | _, _ => EEvalStuck end
        | EIf c e1 e2 => match go c with
            | EEvalVal (EVBool true) => go e1 | EEvalVal (EVBool false) => go e2
            | EEvalOutOfFuel => EEvalOutOfFuel | _ => EEvalStuck end
        | ENil => EEvalVal (EVVec [])
        | ECons hd tl => match go hd, go tl with
            | EEvalVal vh, EEvalVal (EVVec vt) => EEvalVal (EVVec (vh :: vt))
            | EEvalOutOfFuel, _ | EEvalVal _, EEvalOutOfFuel => EEvalOutOfFuel | _, _ => EEvalStuck end
        | EHead v => match go v with
            | EEvalVal (EVVec (vh :: _)) => EEvalVal vh | EEvalOutOfFuel => EEvalOutOfFuel | _ => EEvalStuck end
        | ELam body => EEvalVal (EVLam env body) | EFix body => EEvalVal (EVFix env body)
        | EApp f arg => match go f with
            | EEvalVal (EVLam fe bd) => match go arg with EEvalVal v => eval_erased k' (v :: fe) bd | o => o end
            | EEvalVal (EVFix fe bd) => match go arg with EEvalVal v => eval_erased k' (EVFix fe bd :: v :: fe) bd | o => o end
            | EEvalOutOfFuel => EEvalOutOfFuel | _ => EEvalStuck end
        | ELet rhs body => match go rhs with EEvalVal v => eval_erased k' (v :: env) body | o => o end
        end in go e
  end.

Definition unused_mask (m : list bool) (t : Term) : Prop := forall x, nth x m false = true -> var_unused x t = true.

Inductive ValRel : CVal -> ECVal -> Prop :=
| VR_Nat : forall n, ValRel (VNat n) (EVNat n) | VR_Bool : forall b, ValRel (VBool b) (EVBool b)
| VR_Vec : forall xs exs, VecRel xs exs -> ValRel (VVec xs) (EVVec exs)
| VR_Box : forall v ev, ValRel v ev -> ValRel (VBox v) ev
| VR_Lam : forall m env eenv body, EnvRel m env eenv -> unused_mask (false :: m) body -> ValRel (VLam env body) (EVLam eenv (erase body))
| VR_Fix : forall m env eenv body, EnvRel m env eenv -> unused_mask (false :: false :: m) body -> ValRel (VFix env body) (EVFix eenv (erase body))
with VecRel : list CVal -> list ECVal -> Prop :=
| VecR_Nil : VecRel [] [] | VecR_Cons : forall v ev xs exs, ValRel v ev -> VecRel xs exs -> VecRel (v :: xs) (ev :: exs)
with EnvRel : list bool -> Env -> list ECVal -> Prop :=
| ER_Nil : EnvRel [] [] []
| ER_Cons_false : forall m env eenv v ev, ValRel v ev -> EnvRel m env eenv -> EnvRel (false :: m) (v :: env) (ev :: eenv)
| ER_Cons_true : forall m env eenv v ev, EnvRel m env eenv -> EnvRel (true :: m) (v :: env) (ev :: eenv).

Lemma EnvRel_nth : forall m env eenv x, EnvRel m env eenv -> nth x m false = false -> x < length env ->
  exists v ev, nth_error env x = Some v /\ nth_error eenv x = Some ev /\ ValRel v ev.
Proof.
  intros m env eenv x H; revert x; induction H; intros [| x'] Hfalse Hlt; cbn in *; try lia; try discriminate;
    [eauto | apply IHEnvRel; [exact Hfalse | lia] | apply IHEnvRel; [exact Hfalse | lia]].
Qed.

Inductive OutcomeRel : EvalOutcome -> EEvalOutcome -> Prop :=
| OR_Val : forall v ev, ValRel v ev -> OutcomeRel (EvalVal v) (EEvalVal ev) | OR_Fuel : OutcomeRel EvalOutOfFuel EEvalOutOfFuel.

Lemma pure_val_no_timeout : forall k env t, is_pure_val t = true -> eval (S k) env t <> EvalOutOfFuel.
Proof.
  intros k env t; induction t; intro H; cbn in *; try discriminate.
  - apply andb_prop in H as [H1 H2].
    destruct (eval (S k) env t1) eqn:E1; cbn in E1; rewrite ?E1; try discriminate; [| exfalso; apply IHt1; auto].
    destruct (eval (S k) env t2) eqn:E2; cbn in E2; rewrite ?E2; try discriminate; [| exfalso; apply IHt2; auto]; destruct v0; discriminate.
  - destruct (eval (S k) env t) eqn:E; cbn in E; rewrite ?E; try discriminate; exfalso; apply IHt; auto.
Qed.

Lemma unused_mask_bind : forall m t, (forall x, nth x m false = true -> var_unused (S x) t = true) -> unused_mask (false :: m) t.
Proof. intros m t H [| x] Hx; cbn in *; [discriminate | auto]. Qed.
Lemma unused_mask_bind_true : forall m t, var_unused 0 t = true -> (forall x, nth x m false = true -> var_unused (S x) t = true) -> unused_mask (true :: m) t.
Proof. intros m t H0 HS [| x] Hx; cbn in *; [exact H0 | auto]. Qed.

Local Ltac um_split :=
  intros x Hx; match goal with H : unused_mask _ _ |- _ =>
    specialize (H x Hx); cbn in H; repeat (apply andb_prop in H as [?H ?H]); assumption end.

Lemma erasure_simulates_typed : forall k Gamma env eenv m u v t A,
  HasType 0 Gamma u v t A -> EnvHasType Gamma env -> EnvRel m env eenv -> unused_mask m t ->
  OutcomeRel (eval k env t) (eval_erased k eenv (erase t)).
Proof.
  induction k as [| k' IH]; intros Gamma env eenv m u v t A Ht Henv Her Hmask; [cbn; constructor |]; cbn [eval eval_erased].
  induction Ht; cbn [erase eval_erased].
  - destruct (EnvHasType_nth _ _ _ _ _ _ Henv H) as [v0 [Hv0 _]]; assert (Hxlt : x < length env) by (apply nth_error_Some; rewrite Hv0; discriminate).
    assert (Hm : nth x m false = false) by (destruct (nth x m false) eqn:E; [specialize (Hmask x E); cbn in Hmask; rewrite Nat.eqb_refl in Hmask; discriminate | reflexivity]).
    destruct (EnvRel_nth _ _ _ x Her Hm Hxlt) as [v1 [ev1 [E1 [E2 Hrel]]]]; cbn; rewrite E1, E2; constructor; exact Hrel.
  - cbn; constructor; constructor.
  - cbn; constructor; constructor.
  - assert (Hm1 : unused_mask m t1) by um_split; assert (Hm2 : unused_mask m t2) by um_split.
    pose proof (IHHt1 Henv Hm1) as R1; pose proof (IHHt2 Henv Hm2) as R2;
      pose proof (eval_safe (S k') _ _ _ _ _ _ Ht1 Henv) as Hs1; pose proof (eval_safe (S k') _ _ _ _ _ _ Ht2 Henv) as Hs2; cbn in Hs1, Hs2 |- *.
    destruct R1 as [v_1 ev_1 Hr1 |]; [| constructor]; apply val_nat_canonical in Hs1 as [n1 ->]; inversion Hr1; subst.
    destruct R2 as [v_2 ev_2 Hr2 |]; [| constructor]; apply val_nat_canonical in Hs2 as [n2 ->]; inversion Hr2; subst; constructor; constructor.
  - assert (Hmc : unused_mask m c) by um_split; assert (Hm1 : unused_mask m t1) by um_split; assert (Hm2 : unused_mask m t2) by um_split.
    pose proof (IHHt1 Henv Hmc) as Rc; pose proof (eval_safe (S k') _ _ _ _ _ _ Ht1 Henv) as Hsc; cbn in Hsc |- *.
    destruct Rc as [vc_s evc_e Hrc |]; [| constructor]; apply val_bool_canonical in Hsc as [[] ->]; inversion Hrc; subst; [apply IHHt2 | apply IHHt3]; assumption.
  - cbn; constructor; constructor; constructor.
  - assert (Hm1 : unused_mask m hd) by um_split; assert (Hm2 : unused_mask m tl) by um_split.
    pose proof (IHHt1 Henv Hm1) as R1; pose proof (IHHt2 Henv Hm2) as R2; pose proof (eval_safe (S k') _ _ _ _ _ _ Ht2 Henv) as Hs2; cbn in Hs2 |- *.
    destruct R1 as [vh evh Hrh |]; [| constructor]; destruct R2 as [vt evt Hrt |]; [| constructor].
    apply val_vec_canonical in Hs2 as [xs [-> _]]; inversion Hrt; subst; constructor; constructor; constructor; assumption.
  - pose proof (IHHt Henv Hmask) as Rt; pose proof (eval_safe (S k') _ _ _ _ _ _ Ht Henv) as Hst; cbn in Hst |- *.
    destruct Rt as [vt evt Hrt |]; [| constructor]; apply val_vec_canonical in Hst as [xs [-> [_ Hlen]]].
    inversion Hrt as [| | ? ? Hvr | | |]; subst; inversion Hvr; subst; [cbn in Hlen; lia | constructor; assumption].
  - cbn; constructor; eapply VR_Lam; eauto; apply unused_mask_bind; intros x Hx; exact (Hmask x Hx).
  - assert (Hmf : unused_mask m f) by um_split; assert (Hma : unused_mask m arg) by um_split.
    pose proof (IHHt1 Henv Hmf) as Rf; pose proof (IHHt2 Henv Hma) as Ra;
      pose proof (eval_safe (S k') _ _ _ _ _ _ Ht1 Henv) as Hsf; pose proof (eval_safe (S k') _ _ _ _ _ _ Ht2 Henv) as Hsa; cbn in Hsf, Hsa |- *.
    destruct Rf as [valf evf Hrf |]; [| constructor].
    apply val_fun_canonical in Hsf as
      [[G1 [fe [u1 [A' [B' [bd [-> [He [Hbd [Hca Hcb]]]]]]]]]] | [G1 [fe [qf1 [u1 [A' [B' [bd [-> [He [Hbd [Hca Hcb]]]]]]]]]]]];
      [inversion Hrf as [| | | | ? ? eenv0 ? Her0 Hmsk0 |]; subst | inversion Hrf as [| | | | | ? ? eenv0 ? Her0 Hmsk0]; subst];
      destruct Ra as [vala eva Hra |]; [| constructor | | constructor].
    + exact (IH _ _ _ _ _ _ _ _ Hbd (EHT_Cons _ _ _ _ _ _ (VHT_Conv _ _ _ Hsa Hca) He) (ER_Cons_false _ _ _ _ _ Hra Her0) Hmsk0).
    + assert (Hfixv : ValHasType (VFix fe bd) (TFun q A' B')) by (eapply VHT_Fix; eauto).
      exact (IH _ _ _ _ _ _ _ _ Hbd (EHT_Cons _ _ _ _ _ _ Hfixv (EHT_Cons _ _ _ _ _ _ (VHT_Conv _ _ _ Hsa Hca) He))
        (ER_Cons_false _ _ _ _ _ Hrf (ER_Cons_false _ _ _ _ _ Hra Her0)) Hmsk0).
  - pose proof (IHHt Henv Hmask) as Rt; cbn in *; destruct Rt as [vt evt Hrt |]; [constructor; constructor; assumption | constructor].
  - assert (Hmb : unused_mask m b) by um_split; assert (Hmbd : unused_mask (false :: m) body) by (apply unused_mask_bind; um_split).
    pose proof (IHHt1 Henv Hmb) as Rb; pose proof (eval_safe (S k') _ _ _ _ _ _ Ht1 Henv) as Hsb; cbn in Hsb |- *.
    destruct Rb as [valb evb Hrb |]; [| constructor]; apply val_box_canonical in Hsb as [v0 [-> Hv0]].
    inversion Hrb as [| | | ? ? Hvrel | |]; subst; rewrite ty_demand_0 in Ht2;
      exact (IH _ _ _ _ _ _ _ _ Ht2 (EHT_Cons _ _ _ _ _ _ Hv0 Henv) (ER_Cons_false _ _ _ _ _ Hvrel Her) Hmbd).
  - assert (Hmr : unused_mask m rhs) by um_split.
    pose proof (IHHt1 Henv Hmr) as Rr; pose proof (eval_safe (S k') _ _ _ _ _ _ Ht1 Henv) as Hsr; cbn in Hsr |- *.
    destruct ((q =? 0) && is_pure_val rhs && var_unused 0 body) eqn:Ezero.
    + apply andb_prop in Ezero as [E12 Eun]; apply andb_prop in E12 as [Eq0 Hpv].
      pose proof (pure_val_no_timeout k' env rhs Hpv) as Hnotout; cbn in Hnotout.
      destruct Rr as [valr evr Hrr |]; [| exfalso; apply Hnotout; reflexivity]; rewrite ty_demand_0 in Ht2.
      assert (Hmbd : unused_mask (true :: m) body) by (apply unused_mask_bind_true; [exact Eun | um_split]).
      exact (IH _ _ _ _ _ _ _ _ Ht2 (EHT_Cons _ _ _ _ _ _ Hsr Henv) (ER_Cons_true _ _ _ valr EVUnit Her) Hmbd).
    + assert (Hmbd : unused_mask (false :: m) body) by (apply unused_mask_bind; um_split).
      destruct Rr as [valr evr Hrr |]; [| constructor]; rewrite ty_demand_0 in Ht2;
        exact (IH _ _ _ _ _ _ _ _ Ht2 (EHT_Cons _ _ _ _ _ _ Hsr Henv) (ER_Cons_false _ _ _ _ _ Hrr Her) Hmbd).
  - cbn; constructor; eapply VR_Fix; eauto; intros [| [| x]] Hx; cbn in *; try discriminate; exact (Hmask x Hx).
  - apply IHHt; assumption.
Qed.

Lemma closed_unused_mask : forall t, unused_mask [] t.
Proof. intros t [| x] H; cbn in H; discriminate. Qed.

Theorem erasure_preserves_val : forall k t A v, HasType 0 [] [] [] t A -> eval k [] t = EvalVal v -> exists ev, eval_erased k [] (erase t) = EEvalVal ev /\ ValRel v ev.
Proof. intros k t A v Ht Hev; pose proof (erasure_simulates_typed k [] [] [] [] [] [] t A Ht EHT_Nil ER_Nil (closed_unused_mask t)) as Hr; rewrite Hev in Hr; inversion Hr; subst; eauto. Qed.
Theorem erasure_reflects_val : forall k t A ev, HasType 0 [] [] [] t A -> eval_erased k [] (erase t) = EEvalVal ev -> exists v, eval k [] t = EvalVal v /\ ValRel v ev.
Proof. intros k t A ev Ht Hev; pose proof (erasure_simulates_typed k [] [] [] [] [] [] t A Ht EHT_Nil ER_Nil (closed_unused_mask t)) as Hr; rewrite Hev in Hr; inversion Hr; subst; eauto. Qed.
Theorem erasure_preserves_timeout : forall k t A, HasType 0 [] [] [] t A -> eval k [] t = EvalOutOfFuel -> eval_erased k [] (erase t) = EEvalOutOfFuel.
Proof. intros k t A Ht Hev; pose proof (erasure_simulates_typed k [] [] [] [] [] [] t A Ht EHT_Nil ER_Nil (closed_unused_mask t)) as Hr; rewrite Hev in Hr; inversion Hr; reflexivity. Qed.
Theorem erasure_reflects_timeout : forall k t A, HasType 0 [] [] [] t A -> eval_erased k [] (erase t) = EEvalOutOfFuel -> eval k [] t = EvalOutOfFuel.
Proof. intros k t A Ht Hev; pose proof (erasure_simulates_typed k [] [] [] [] [] [] t A Ht EHT_Nil ER_Nil (closed_unused_mask t)) as Hr; rewrite Hev in Hr; inversion Hr; reflexivity. Qed.

Theorem erasure_respects_conv : forall k t A B, HasType 0 [] [] [] t A -> ty_wf 0 B -> ty_conv A B ->
  HasType 0 [] [] [] t B /\ OutcomeRel (eval k [] t) (eval_erased k [] (erase t)).
Proof.
  intros k t A B Ht Hwf Hconv; assert (HtB : HasType 0 [] [] [] t B) by (eapply HT_Conv; eauto; apply ty_demand_0).
  split; [exact HtB | exact (erasure_simulates_typed k [] [] [] [] [] [] t B HtB EHT_Nil ER_Nil (closed_unused_mask t))].
Qed.

Theorem zero_demand_pure_binder_erased : forall k rhs body A B,
  HasType 0 [] [] [] rhs A -> is_pure_val rhs = true -> var_unused 0 body = true ->
  HasType 0 [(0, 0, A)] [0] (ty_demand 0 B) body B -> ty_wf 0 B ->
  erase (TmLet 0 rhs body) = ELet EUnit (erase body) /\ OutcomeRel (eval k [] (TmLet 0 rhs body)) (eval_erased k [] (ELet EUnit (erase body))).
Proof.
  intros k rhs body A B Hrhs Hpv Hun Hbd Hwf; assert (Heq : erase (TmLet 0 rhs body) = ELet EUnit (erase body)) by (cbn; rewrite Hpv, Hun; reflexivity).
  split; [exact Heq |]; rewrite <- Heq; assert (Hlet : HasType 0 [] (add_vec (scale_vec 0 []) []) (ty_demand 0 B) (TmLet 0 rhs body) B) by (eapply HT_Let; eauto).
  cbn in Hlet; rewrite ty_demand_0 in Hlet; exact (erasure_simulates_typed k [] [] [] [] [] [] (TmLet 0 rhs body) B Hlet EHT_Nil ER_Nil (closed_unused_mask _)).
Qed.

Theorem zero_demand_pure_binder_accounting : forall k rhs body A B,
  HasType 0 [] [] [] rhs A -> is_pure_val rhs = true -> var_unused 0 body = true ->
  HasType 0 [(0, 0, A)] [0] [] body B -> ty_wf 0 B ->
  erase (TmLet 0 rhs body) = ELet EUnit (erase body) /\
  (exists vr, eval (S k) [] rhs = EvalVal vr /\ eval (S k) [] (TmLet 0 rhs body) = eval k [vr] body) /\
  OutcomeRel (eval (S k) [] (TmLet 0 rhs body)) (eval_erased (S k) [] (ELet EUnit (erase body))).
Proof.
  intros k rhs body A B Hrhs Hpv Hun Hbd Hwf; pose proof (zero_demand_pure_binder_erased (S k) rhs body A B Hrhs Hpv Hun) as [Heq Hrel];
    [rewrite ty_demand_0; exact Hbd | exact Hwf |]; split; [exact Heq |]; split; [| exact Hrel].
  pose proof (eval_safe (S k) [] [] [] [] rhs A Hrhs EHT_Nil) as Hs; pose proof (pure_val_no_timeout k [] rhs Hpv) as Hnot.
  destruct (eval (S k) [] rhs) as [vr | |] eqn:Er; [| exfalso; apply Hnot; reflexivity | exfalso; exact Hs];
    exists vr; split; [reflexivity | cbn in Er |- *; rewrite Er; reflexivity].
Qed.

(* 7. Refusal Lemmas, Seeded Negative Controls, and Concrete Witnesses *)
Fixpoint nat_list_eqb (u v : list nat) : bool :=
  match u, v with [], [] => true | a :: u', b :: v' => Nat.eqb a b && nat_list_eqb u' v' | _, _ => false end.

Lemma nat_list_eqb_eq : forall u v, nat_list_eqb u v = true <-> u = v.
Proof.
  induction u as [| a u' IH]; intros [| b v']; cbn; split; intro H; try discriminate; try reflexivity.
  - apply andb_prop in H as [Ha Hu]; apply Nat.eqb_eq in Ha; subst; f_equal; apply IH; exact Hu.
  - inversion H; subst; rewrite Nat.eqb_refl; cbn; apply IH; reflexivity.
Qed.

Definition check_conv_demands (ic : nat) (u u' v v' : list nat) (A B : Ty) : bool :=
  nat_list_eqb u u' && nat_list_eqb v v' && ty_convb A B && nat_list_eqb (ty_demand ic B) v.

Theorem demand_changing_conv_refused :
  (forall ic u u' v v' A B, (u <> u' \/ v <> v') -> check_conv_demands ic u u' v v' A B = false) /\
  (forall ic Gamma u u' v v' t A B, HasType ic Gamma u v t A -> HasType ic Gamma u' v' t B -> ty_demand ic A = ty_demand ic B -> v <> v' -> False).
Proof.
  split.
  - intros ic u u' v v' A B [Hneq | Hneq]; unfold check_conv_demands.
    + destruct (nat_list_eqb u u') eqn:E; [apply nat_list_eqb_eq in E; contradiction | reflexivity].
    + destruct (nat_list_eqb v v') eqn:E; [apply nat_list_eqb_eq in E; contradiction | rewrite andb_false_r; reflexivity].
  - intros ic Gamma u u' v v' t A B H1 H2 Heq Hneq; apply HasType_v_eq in H1; apply HasType_v_eq in H2; apply Hneq; congruence.
Qed.

Definition seeded_fault_term : Term := TmVHead (TmVNil TNat).

Theorem seeded_fault_is_stuck_not_timeout : forall k, k >= 1 ->
  eval k [] seeded_fault_term = EvalStuck /\ eval k [] seeded_fault_term <> EvalOutOfFuel.
Proof. intros [| k'] Hk; [lia | cbn; split; [reflexivity | discriminate]]. Qed.

Theorem vec_conv_head_witness :
  let vec2 := TmVCons (TmNat 10) (TmVCons (TmNat 20) (TmVNil TNat)) in
  HasType 0 [] [] [] vec2 (TVec TNat (INat 2)) /\ eval 2 [] (TmVHead vec2) = EvalVal (VNat 10).
Proof.
  cbn; split; [| reflexivity].
  assert (Hnil : HasType 0 [] [] [] (TmVNil TNat) (TVec TNat (INat 0))) by exact (HT_VNil 0 [] TNat I).
  eapply HT_Conv;
    [replace ([] : list nat) with (add_vec [] []) by reflexivity;
     eapply HT_VCons; [apply HT_Nat | replace ([] : list nat) with (add_vec [] []) by reflexivity;
       eapply HT_VCons; [apply HT_Nat | exact Hnil]]
    | cbn; auto | apply ty_convb_sound; reflexivity | reflexivity].
Qed.

Theorem divergent_loop_witness : forall k,
  let loop := TmApp (TmFix 0 TNat TNat (TmApp (TmVar 0) (TmNat 0))) (TmNat 0) in
  HasType 0 [] [] [] loop TNat /\ eval k [] loop = EvalOutOfFuel.
Proof.
  intros k loop; split.
  - unfold loop; apply (HT_App 0 [] [] [] _ [] [] (TmNat 0) 0 TNat TNat); [| constructor].
    apply (HT_Fix 0 [] 1 0 TNat TNat [] _ I I).
    apply (HT_App 0 [(1, 0, TFun 0 TNat TNat); (0, 0, TNat)] [1; 0] [] (TmVar 0) [0; 0] [] (TmNat 0) 0 TNat TNat);
      [exact (HT_Var 0 [(1, 0, TFun 0 TNat TNat); (0, 0, TNat)] 0 1 0 (TFun 0 TNat TNat) eq_refl)
      | exact (HT_Nat 0 _ 0)].
  - assert (Hrun : forall m n,
      eval m [VFix [] (TmApp (TmVar 0) (TmNat 0)); VNat n] (TmApp (TmVar 0) (TmNat 0)) = EvalOutOfFuel)
      by (induction m as [| m' IHm]; intro n; [reflexivity | cbn; apply IHm]).
    destruct k as [| k']; [reflexivity | cbn; apply Hrun].
Qed.

End GradedCoreClosure.
