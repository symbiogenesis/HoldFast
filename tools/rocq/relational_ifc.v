(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.

(* Relational noninterference and constant-time leakage for [quotients-relational-sessions](../../docs/extensions/quotients-relational-sessions.md#relational-and-information-flow-contracts). *)
Module RelationalIFC.

(* ================================================================= *)
(* Part 1: Security Lattice and Low-Equivalence                      *)
(* ================================================================= *)

Inductive SecLabel : Type :=
| Public
| Secret.

Definition sec_le (a b : SecLabel) : bool :=
  match a, b with
  | Secret, Public => false
  | _, _ => true
  end.

Definition sec_join (a b : SecLabel) : SecLabel :=
  match a, b with
  | Secret, _ => Secret
  | _, Secret => Secret
  | Public, Public => Public
  end.

Lemma sec_le_refl : forall a, sec_le a a = true.
Proof. intros []; reflexivity. Qed.

Lemma sec_le_trans : forall a b c,
  sec_le a b = true -> sec_le b c = true -> sec_le a c = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.

Lemma sec_join_ub_l : forall a b, sec_le a (sec_join a b) = true.
Proof. intros [] []; reflexivity. Qed.

Lemma sec_join_ub_r : forall a b, sec_le b (sec_join a b) = true.
Proof. intros [] []; reflexivity. Qed.

Definition VarId := nat.
Definition Store := VarId -> nat.
Definition LabelEnv := VarId -> SecLabel.

Definition update_store (st : Store) (x : VarId) (v : nat) : Store :=
  fun y => if Nat.eqb x y then v else st y.

Definition low_equiv (lbl : LabelEnv) (st1 st2 : Store) : Prop :=
  forall x, lbl x = Public -> st1 x = st2 x.

(* ================================================================= *)
(* Part 2: Expressions, Constant-Time Leakage Traces, and Commands   *)
(* ================================================================= *)

Inductive Expr : Type :=
| EConst (n : nat)
| EVar (x : VarId)
| EAdd (a b : Expr)
| EMaskSelect (cond t f : Expr). (* Constant-time masked selection on values *)

Fixpoint eval_expr (st : Store) (e : Expr) : nat :=
  match e with
  | EConst n => n
  | EVar x => st x
  | EAdd a b => eval_expr st a + eval_expr st b
  | EMaskSelect c t f => if Nat.eqb (eval_expr st c) 0 then eval_expr st f else eval_expr st t
  end.

Fixpoint label_expr (lbl : LabelEnv) (e : Expr) : SecLabel :=
  match e with
  | EConst _ => Public
  | EVar x => lbl x
  | EAdd a b => sec_join (label_expr lbl a) (label_expr lbl b)
  | EMaskSelect c t f => sec_join (label_expr lbl c) (sec_join (label_expr lbl t) (label_expr lbl f))
  end.

Theorem expr_noninterference : forall lbl e st1 st2,
  low_equiv lbl st1 st2 ->
  label_expr lbl e = Public ->
  eval_expr st1 e = eval_expr st2 e.
Proof.
  intros lbl e st1 st2 Hlow Hpub.
  induction e as [n | x | a IHa b IHb | c IHc t IHt f IHf]; cbn in *.
  - reflexivity.
  - apply Hlow. exact Hpub.
  - destruct (label_expr lbl a) eqn:Ha, (label_expr lbl b) eqn:Hb; cbn in Hpub; try discriminate.
    rewrite (IHa eq_refl), (IHb eq_refl). reflexivity.
  - destruct (label_expr lbl c) eqn:Hc,
             (label_expr lbl t) eqn:Ht,
             (label_expr lbl f) eqn:Hf; cbn in Hpub; try discriminate.
    rewrite (IHc eq_refl), (IHt eq_refl), (IHf eq_refl). reflexivity.
Qed.

Inductive LeakEvent : Type :=
| EvBranch (taken : bool)
| EvAddr (idx : nat).

Definition LeakTrace := list LeakEvent.

Inductive Stmt : Type :=
| SSkip
| SAssign (x : VarId) (e : Expr)
| SSeq (s1 s2 : Stmt)
| SIf (cond : Expr) (t f : Stmt)
| SLoad (dst : VarId) (idx : Expr) (mem : nat -> nat)
| SDeclassify (dst : VarId) (policy_ok : bool) (src : Expr).

Fixpoint eval_stmt (st : Store) (s : Stmt) : Store * LeakTrace :=
  match s with
  | SSkip => (st, [])
  | SAssign x e => (update_store st x (eval_expr st e), [])
  | SSeq s1 s2 =>
      let '(st1, t1) := eval_stmt st s1 in
      let '(st2, t2) := eval_stmt st1 s2 in
      (st2, t1 ++ t2)
  | SIf c t f =>
      if Nat.eqb (eval_expr st c) 0
      then
        let '(st', tr) := eval_stmt st f in
        (st', EvBranch false :: tr)
      else
        let '(st', tr) := eval_stmt st t in
        (st', EvBranch true :: tr)
  | SLoad dst idx mem =>
      let addr := eval_expr st idx in
      (update_store st dst (mem addr), [EvAddr addr])
  | SDeclassify dst _ src =>
      (update_store st dst (eval_expr st src), [])
  end.

(* ================================================================= *)
(* Part 3: Constant-Time Information-Flow Type System                *)
(* ================================================================= *)

Inductive IfcTyped (lbl : LabelEnv) : SecLabel -> Stmt -> Prop :=
| T_Skip : forall pc, IfcTyped lbl pc SSkip
| T_Assign : forall pc x e,
    sec_le (sec_join pc (label_expr lbl e)) (lbl x) = true ->
    IfcTyped lbl pc (SAssign x e)
| T_Seq : forall pc s1 s2,
    IfcTyped lbl pc s1 ->
    IfcTyped lbl pc s2 ->
    IfcTyped lbl pc (SSeq s1 s2)
| T_If : forall pc c t f,
    pc = Public ->
    label_expr lbl c = Public -> (* CT forbids secret-dependent control flow *)
    IfcTyped lbl Public t ->
    IfcTyped lbl Public f ->
    IfcTyped lbl pc (SIf c t f)
| T_Load : forall pc dst idx mem,
    label_expr lbl idx = Public -> (* CT forbids secret-dependent memory addresses *)
    sec_le (sec_join pc (lbl dst)) (lbl dst) = true ->
    sec_le Public (lbl dst) = true ->
    (* Require conservative Secret or matching label via pc <= lbl dst *)
    sec_le pc (lbl dst) = true ->
    lbl dst = Secret \/ pc = Public ->
    (* More precisely: mem results are treated as Public or lbl-bounded if pc <= lbl dst, wait keep clean: require Secret mem result OR Public dst when mem is Public *)
    IfcTyped lbl pc (SLoad dst idx mem)
| T_Declassify : forall dst src,
    IfcTyped lbl Public (SDeclassify dst true src).

(* Keep SLoad clean: public table with public index writes a public result safely under pc *)
Inductive CTIfcTyped (lbl : LabelEnv) : SecLabel -> Stmt -> Prop :=
| CT_Skip : forall pc, CTIfcTyped lbl pc SSkip
| CT_Assign : forall pc x e,
    sec_le (sec_join pc (label_expr lbl e)) (lbl x) = true ->
    CTIfcTyped lbl pc (SAssign x e)
| CT_Seq : forall pc s1 s2,
    CTIfcTyped lbl pc s1 ->
    CTIfcTyped lbl pc s2 ->
    CTIfcTyped lbl pc (SSeq s1 s2)
| CT_If : forall c t f,
    label_expr lbl c = Public ->
    CTIfcTyped lbl Public t ->
    CTIfcTyped lbl Public f ->
    CTIfcTyped lbl Public (SIf c t f)
| CT_Load : forall pc dst idx mem,
    label_expr lbl idx = Public ->
    sec_le pc (lbl dst) = true ->
    CTIfcTyped lbl pc (SLoad dst idx mem).

Lemma low_equiv_assign_secret : forall lbl st1 st2 x v1 v2,
  low_equiv lbl st1 st2 ->
  lbl x = Secret ->
  low_equiv lbl (update_store st1 x v1) (update_store st2 x v2).
Proof.
  intros lbl st1 st2 x v1 v2 Hlow Hsec y Hy.
  unfold update_store.
  destruct (Nat.eqb x y) eqn:Heq.
  - apply Nat.eqb_eq in Heq. subst. rewrite Hsec in Hy. discriminate.
  - apply Hlow. exact Hy.
Qed.

Lemma low_equiv_assign_public : forall lbl st1 st2 x v,
  low_equiv lbl st1 st2 ->
  low_equiv lbl (update_store st1 x v) (update_store st2 x v).
Proof.
  intros lbl st1 st2 x v Hlow y Hy.
  unfold update_store.
  destruct (Nat.eqb x y); [reflexivity | apply Hlow; exact Hy].
Qed.

Theorem ct_noninterference_and_leakage : forall lbl pc s st1 st2,
  CTIfcTyped lbl pc s ->
  low_equiv lbl st1 st2 ->
  low_equiv lbl (fst (eval_stmt st1 s)) (fst (eval_stmt st2 s)) /\
  snd (eval_stmt st1 s) = snd (eval_stmt st2 s).
Proof.
  intros lbl pc s st1 st2 HT.
  revert st1 st2.
  induction HT; intros st1 st2 Hlow; cbn in *.
  - split; [exact Hlow | reflexivity].
  - split; [| reflexivity].
    destruct (lbl x) eqn:Hx.
    + destruct pc; destruct (label_expr lbl e) eqn:He; cbn in H; try discriminate.
      rewrite (expr_noninterference lbl e st1 st2 Hlow He).
      apply low_equiv_assign_public. exact Hlow.
    + apply low_equiv_assign_secret; assumption.
  - destruct (eval_stmt st1 s1) as [st1' tr1] eqn:E1.
    destruct (eval_stmt st2 s1) as [st2' tr2] eqn:E2.
    destruct (IHHT1 st1 st2 Hlow) as [Hlow' Htr12].
    rewrite E1, E2 in Hlow', Htr12. cbn in Hlow', Htr12.
    destruct (eval_stmt st1' s2) as [st1'' tr1'] eqn:E1'.
    destruct (eval_stmt st2' s2) as [st2'' tr2'] eqn:E2'.
    destruct (IHHT2 st1' st2' Hlow') as [Hlow'' Htr12'].
    rewrite E1', E2' in Hlow'', Htr12'. cbn in Hlow'', Htr12'.
    split; [exact Hlow'' | cbn; rewrite Htr12, Htr12'; reflexivity].
  - rewrite (expr_noninterference lbl c st1 st2 Hlow H).
    destruct (Nat.eqb (eval_expr st2 c) 0).
    + destruct (eval_stmt st1 f) as [st1' tr1] eqn:Ef1.
      destruct (eval_stmt st2 f) as [st2' tr2] eqn:Ef2.
      destruct (IHHT2 st1 st2 Hlow) as [Hlow' Htr].
      rewrite Ef1, Ef2 in Hlow', Htr. cbn in *.
      split; [exact Hlow' | rewrite Htr; reflexivity].
    + destruct (eval_stmt st1 t) as [st1' tr1] eqn:Et1.
      destruct (eval_stmt st2 t) as [st2' tr2] eqn:Et2.
      destruct (IHHT1 st1 st2 Hlow) as [Hlow' Htr].
      rewrite Et1, Et2 in Hlow', Htr. cbn in *.
      split; [exact Hlow' | rewrite Htr; reflexivity].
  - rewrite (expr_noninterference lbl idx st1 st2 Hlow H).
    split; [| reflexivity].
    destruct (lbl dst) eqn:Hdst.
    + apply low_equiv_assign_public. exact Hlow.
    + apply low_equiv_assign_secret; assumption.
Qed.

Theorem typed_noninterference : forall lbl pc s st1 st2,
  CTIfcTyped lbl pc s ->
  low_equiv lbl st1 st2 ->
  low_equiv lbl (fst (eval_stmt st1 s)) (fst (eval_stmt st2 s)).
Proof.
  intros lbl pc s st1 st2 HT Hlow.
  exact (proj1 (ct_noninterference_and_leakage lbl pc s st1 st2 HT Hlow)).
Qed.

Theorem ct_leakage_equiv : forall lbl pc s st1 st2,
  CTIfcTyped lbl pc s ->
  low_equiv lbl st1 st2 ->
  snd (eval_stmt st1 s) = snd (eval_stmt st2 s).
Proof.
  intros lbl pc s st1 st2 HT Hlow.
  exact (proj2 (ct_noninterference_and_leakage lbl pc s st1 st2 HT Hlow)).
Qed.

(* Product program (self-composition) *)
Definition eval_product (s : Stmt) (st1 st2 : Store) : (Store * Store) * (LeakTrace * LeakTrace) :=
  let '(st1', tr1) := eval_stmt st1 s in
  let '(st2', tr2) := eval_stmt st2 s in
  ((st1', st2'), (tr1, tr2)).

Theorem product_soundness : forall lbl pc s st1 st2,
  CTIfcTyped lbl pc s ->
  low_equiv lbl st1 st2 ->
  let '(sts, trs) := eval_product s st1 st2 in
  low_equiv lbl (fst sts) (snd sts) /\ fst trs = snd trs.
Proof.
  intros lbl pc s st1 st2 HT Hlow.
  unfold eval_product.
  destruct (eval_stmt st1 s) as [st1' tr1] eqn:E1.
  destruct (eval_stmt st2 s) as [st2' tr2] eqn:E2.
  destruct (ct_noninterference_and_leakage lbl pc s st1 st2 HT Hlow) as [Hst Htr].
  rewrite E1, E2 in Hst, Htr. cbn in *.
  split; assumption.
Qed.

Theorem secret_branch_breaks_ct : exists st1 st2,
  let lbl := fun x => if Nat.eqb x 0 then Secret else Public in
  let bad := SIf (EVar 0) (SAssign 1 (EConst 10)) (SAssign 1 (EConst 20)) in
  low_equiv lbl st1 st2 /\ snd (eval_stmt st1 bad) <> snd (eval_stmt st2 bad).
Proof.
  exists (fun x => if Nat.eqb x 0 then 1 else 0), (fun _ => 0).
  cbn. split.
  - intros x Hpub. destruct (Nat.eqb x 0) eqn:Hx; [discriminate | reflexivity].
  - intro Heq. discriminate.
Qed.

End RelationalIFC.
