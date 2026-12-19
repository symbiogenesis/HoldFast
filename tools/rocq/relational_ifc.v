(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import graded_domains.
Import ListNotations.

(* Relational noninterference and constant-time leakage for [quotients-relational-sessions](../../docs/extensions/quotients-relational-sessions.md#relational-and-information-flow-contracts). *)
Module RelationalIFC.

(* ================================================================= *)
(* Part 1: Security Lattice, GradedDomains Bridge & Low-Equivalence  *)
(* ================================================================= *)

Inductive SecLabel : Type :=
| Public
| Secret.

Definition sec_to_grade (l : SecLabel) : GradedDomains.grade GradedDomains.SecurityBase :=
  match l with
  | Public => GradedDomains.Lo
  | Secret => GradedDomains.Hi
  end.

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

Lemma sec_to_graded_le : forall a b,
  sec_le a b = true <-> @GradedDomains.allows GradedDomains.SecurityBase (sec_to_grade a) (sec_to_grade b).
Proof.
  intros [] []; cbn; unfold GradedDomains.sec_le; split; intro H.
  - intro Hcon. discriminate Hcon.
  - reflexivity.
  - intros _. reflexivity.
  - reflexivity.
  - discriminate.
  - exfalso. specialize (H eq_refl). discriminate.
  - intros _. reflexivity.
  - reflexivity.
Qed.

Lemma sec_to_graded_join : forall a b,
  sec_to_grade (sec_join a b) = @GradedDomains.add GradedDomains.SecurityBase (sec_to_grade a) (sec_to_grade b).
Proof.
  intros [] []; reflexivity.
Qed.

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
| SRepeat (count : Expr) (body : Stmt)
| SLoad (dst : VarId) (idx : Expr) (mem : nat -> nat)
| SDeclassify (dst : VarId) (policy_ok : bool) (src : Expr).

Fixpoint eval_repeat (n : nat) (eval_body : Store -> Store * LeakTrace) (st : Store) : Store * LeakTrace :=
  match n with
  | 0 => (st, [])
  | S k =>
      let '(st1, t1) := eval_body st in
      let '(st2, t2) := eval_repeat k eval_body st1 in
      (st2, t1 ++ t2)
  end.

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
  | SRepeat count body =>
      eval_repeat (eval_expr st count) (fun st' => eval_stmt st' body) st
  | SLoad dst idx mem =>
      let addr := eval_expr st idx in
      (update_store st dst (mem addr), [EvAddr addr])
  | SDeclassify dst _ src =>
      (update_store st dst (eval_expr st src), [])
  end.

(* ================================================================= *)
(* Part 3: Constant-Time Information-Flow Type System                *)
(* ================================================================= *)

(* Policy-gated declassification judgment: requires explicit agreement on released expressions *)
Inductive DeclassIfcTyped (lbl : LabelEnv) : SecLabel -> Stmt -> Prop :=
| DT_Skip : forall pc, DeclassIfcTyped lbl pc SSkip
| DT_Assign : forall pc x e,
    sec_le (sec_join pc (label_expr lbl e)) (lbl x) = true ->
    DeclassIfcTyped lbl pc (SAssign x e)
| DT_Seq : forall pc s1 s2,
    DeclassIfcTyped lbl pc s1 ->
    DeclassIfcTyped lbl pc s2 ->
    DeclassIfcTyped lbl pc (SSeq s1 s2)
| DT_If : forall c t f,
    label_expr lbl c = Public ->
    DeclassIfcTyped lbl Public t ->
    DeclassIfcTyped lbl Public f ->
    DeclassIfcTyped lbl Public (SIf c t f)
| DT_Repeat : forall count body,
    label_expr lbl count = Public ->
    DeclassIfcTyped lbl Public body ->
    DeclassIfcTyped lbl Public (SRepeat count body)
| DT_Load : forall pc dst idx mem,
    label_expr lbl idx = Public ->
    sec_le pc (lbl dst) = true ->
    DeclassIfcTyped lbl pc (SLoad dst idx mem)
| DT_Declassify : forall dst src,
    DeclassIfcTyped lbl Public (SDeclassify dst true src).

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
| CT_Repeat : forall count body,
    label_expr lbl count = Public ->
    CTIfcTyped lbl Public body ->
    CTIfcTyped lbl Public (SRepeat count body)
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

Lemma repeat_preserves_ct : forall lbl n step,
  (forall st1 st2, low_equiv lbl st1 st2 ->
    low_equiv lbl (fst (step st1)) (fst (step st2)) /\ snd (step st1) = snd (step st2)) ->
  forall st1 st2,
    low_equiv lbl st1 st2 ->
    low_equiv lbl (fst (eval_repeat n step st1)) (fst (eval_repeat n step st2)) /\
    snd (eval_repeat n step st1) = snd (eval_repeat n step st2).
Proof.
  intros lbl n step Hstep.
  induction n as [| n IH]; intros st1 st2 Hlow; cbn in *.
  - split; [exact Hlow | reflexivity].
  - destruct (step st1) as [st1' t1] eqn:E1.
    destruct (step st2) as [st2' t2] eqn:E2.
    destruct (Hstep st1 st2 Hlow) as [Hlow' Ht12].
    rewrite E1, E2 in Hlow', Ht12; cbn in Hlow', Ht12.
    destruct (eval_repeat n step st1') as [st1'' tr1] eqn:R1.
    destruct (eval_repeat n step st2') as [st2'' tr2] eqn:R2.
    destruct (IH st1' st2' Hlow') as [Hlow'' Htr12].
    rewrite R1, R2 in Hlow'', Htr12; cbn in Hlow'', Htr12.
    split; [exact Hlow'' | cbn; rewrite Ht12, Htr12; reflexivity].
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
  - rewrite (expr_noninterference lbl count st1 st2 Hlow H).
    apply (repeat_preserves_ct lbl (eval_expr st2 count) (fun st => eval_stmt st body) IHHT st1 st2 Hlow).
  - rewrite (expr_noninterference lbl idx st1 st2 Hlow H).
    split; [| reflexivity].
    destruct (lbl dst) eqn:Hdst.
    + apply low_equiv_assign_public. exact Hlow.
    + apply low_equiv_assign_secret; assumption.
Qed.

Theorem declassify_delimited_noninterference : forall lbl dst src st1 st2,
  DeclassIfcTyped lbl Public (SDeclassify dst true src) ->
  low_equiv lbl st1 st2 ->
  eval_expr st1 src = eval_expr st2 src ->
  low_equiv lbl (fst (eval_stmt st1 (SDeclassify dst true src)))
                (fst (eval_stmt st2 (SDeclassify dst true src))) /\
  snd (eval_stmt st1 (SDeclassify dst true src)) =
  snd (eval_stmt st2 (SDeclassify dst true src)).
Proof.
  intros lbl dst src st1 st2 _ Hlow Hrel. cbn.
  split; [| reflexivity].
  rewrite Hrel. apply low_equiv_assign_public. exact Hlow.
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

Theorem secret_load_breaks_ct : exists st1 st2,
  let lbl := fun x => if Nat.eqb x 0 then Secret else Public in
  let bad := SLoad 1 (EVar 0) (fun k => k) in
  low_equiv lbl st1 st2 /\ snd (eval_stmt st1 bad) <> snd (eval_stmt st2 bad).
Proof.
  exists (fun x => if Nat.eqb x 0 then 1 else 0), (fun _ => 0).
  cbn. split.
  - intros x Hpub. destruct (Nat.eqb x 0) eqn:Hx; [discriminate | reflexivity].
  - intro Heq. discriminate.
Qed.

Theorem secret_repeat_breaks_ct : exists st1 st2,
  let lbl := fun x => if Nat.eqb x 0 then Secret else Public in
  let bad := SRepeat (EVar 0) (SLoad 1 (EConst 0) (fun k => k)) in
  low_equiv lbl st1 st2 /\ snd (eval_stmt st1 bad) <> snd (eval_stmt st2 bad).
Proof.
  exists (fun x => if Nat.eqb x 0 then 1 else 0), (fun _ => 0).
  cbn. split.
  - intros x Hpub. destruct (Nat.eqb x 0) eqn:Hx; [discriminate | reflexivity].
  - intro Heq. discriminate.
Qed.

(* ================================================================= *)
(* Part 4: Whole-Program Release-Agreement Declassification          *)
(* ================================================================= *)

Fixpoint eval_repeat_agree
  (n : nat)
  (eval_body : Store -> Store * LeakTrace)
  (agree_body : Store -> Store -> Prop)
  (st1 st2 : Store) : Prop :=
  match n with
  | 0 => True
  | S k =>
      agree_body st1 st2 /\
      eval_repeat_agree k eval_body agree_body (fst (eval_body st1)) (fst (eval_body st2))
  end.

Fixpoint DeclassAgree (lbl : LabelEnv) (s : Stmt) (st1 st2 : Store) : Prop :=
  match s with
  | SSkip => True
  | SAssign _ _ => True
  | SSeq s1 s2 =>
      DeclassAgree lbl s1 st1 st2 /\
      DeclassAgree lbl s2 (fst (eval_stmt st1 s1)) (fst (eval_stmt st2 s1))
  | SIf c t f =>
      if Nat.eqb (eval_expr st1 c) 0
      then DeclassAgree lbl f st1 st2
      else DeclassAgree lbl t st1 st2
  | SRepeat count body =>
      eval_repeat_agree (eval_expr st1 count) (fun st => eval_stmt st body) (DeclassAgree lbl body) st1 st2
  | SLoad _ _ _ => True
  | SDeclassify _ _ src => eval_expr st1 src = eval_expr st2 src
  end.

Lemma repeat_preserves_ct_agree : forall lbl n step agree,
  (forall st1 st2, low_equiv lbl st1 st2 -> agree st1 st2 ->
    low_equiv lbl (fst (step st1)) (fst (step st2)) /\ snd (step st1) = snd (step st2)) ->
  forall st1 st2,
    low_equiv lbl st1 st2 ->
    eval_repeat_agree n step agree st1 st2 ->
    low_equiv lbl (fst (eval_repeat n step st1)) (fst (eval_repeat n step st2)) /\
    snd (eval_repeat n step st1) = snd (eval_repeat n step st2).
Proof.
  intros lbl n step agree Hstep.
  induction n as [| n IH]; intros st1 st2 Hlow Hagree; cbn in *.
  - split; [exact Hlow | reflexivity].
  - destruct Hagree as [Hhead Htail].
    destruct (step st1) as [st1' t1] eqn:E1.
    destruct (step st2) as [st2' t2] eqn:E2.
    destruct (Hstep st1 st2 Hlow Hhead) as [Hlow' Ht12].
    rewrite E1, E2 in Hlow', Ht12; cbn in Hlow', Ht12.
    cbn in Htail.
    destruct (eval_repeat n step st1') as [st1'' tr1] eqn:R1.
    destruct (eval_repeat n step st2') as [st2'' tr2] eqn:R2.
    destruct (IH st1' st2' Hlow' Htail) as [Hlow'' Htr12].
    rewrite R1, R2 in Hlow'', Htr12; cbn in Hlow'', Htr12.
    split; [exact Hlow'' | cbn; rewrite Ht12, Htr12; reflexivity].
Qed.

Lemma declassify_program_noninterference_pc : forall lbl pc s st1 st2,
  DeclassIfcTyped lbl pc s ->
  low_equiv lbl st1 st2 ->
  DeclassAgree lbl s st1 st2 ->
  low_equiv lbl (fst (eval_stmt st1 s)) (fst (eval_stmt st2 s)) /\
  snd (eval_stmt st1 s) = snd (eval_stmt st2 s).
Proof.
  intros lbl pc s st1 st2 HT.
  revert st1 st2.
  induction HT; intros st1 st2 Hlow Hagree; cbn in *.
  - split; [exact Hlow | reflexivity].
  - split; [| reflexivity].
    destruct (lbl x) eqn:Hx.
    + destruct pc; destruct (label_expr lbl e) eqn:He; cbn in H; try discriminate.
      rewrite (expr_noninterference lbl e st1 st2 Hlow He).
      apply low_equiv_assign_public. exact Hlow.
    + apply low_equiv_assign_secret; assumption.
  - destruct Hagree as [Hagree1 Hagree2].
    destruct (eval_stmt st1 s1) as [st1' tr1] eqn:E1.
    destruct (eval_stmt st2 s1) as [st2' tr2] eqn:E2.
    destruct (IHHT1 st1 st2 Hlow Hagree1) as [Hlow' Htr12].
    rewrite E1, E2 in Hlow', Htr12. cbn in Hlow', Htr12.
    cbn in Hagree2.
    destruct (eval_stmt st1' s2) as [st1'' tr1'] eqn:E1'.
    destruct (eval_stmt st2' s2) as [st2'' tr2'] eqn:E2'.
    destruct (IHHT2 st1' st2' Hlow' Hagree2) as [Hlow'' Htr12'].
    rewrite E1', E2' in Hlow'', Htr12'. cbn in Hlow'', Htr12'.
    split; [exact Hlow'' | cbn; rewrite Htr12, Htr12'; reflexivity].
  - rewrite (expr_noninterference lbl c st1 st2 Hlow H) in Hagree |- *.
    destruct (Nat.eqb (eval_expr st2 c) 0).
    + destruct (eval_stmt st1 f) as [st1' tr1] eqn:Ef1.
      destruct (eval_stmt st2 f) as [st2' tr2] eqn:Ef2.
      destruct (IHHT2 st1 st2 Hlow Hagree) as [Hlow' Htr].
      rewrite Ef1, Ef2 in Hlow', Htr. cbn in *.
      split; [exact Hlow' | rewrite Htr; reflexivity].
    + destruct (eval_stmt st1 t) as [st1' tr1] eqn:Et1.
      destruct (eval_stmt st2 t) as [st2' tr2] eqn:Et2.
      destruct (IHHT1 st1 st2 Hlow Hagree) as [Hlow' Htr].
      rewrite Et1, Et2 in Hlow', Htr. cbn in *.
      split; [exact Hlow' | rewrite Htr; reflexivity].
  - rewrite (expr_noninterference lbl count st1 st2 Hlow H) in Hagree |- *.
    apply (repeat_preserves_ct_agree
             lbl (eval_expr st2 count)
             (fun st => eval_stmt st body)
             (DeclassAgree lbl body)
             IHHT st1 st2 Hlow Hagree).
  - rewrite (expr_noninterference lbl idx st1 st2 Hlow H).
    split; [| reflexivity].
    destruct (lbl dst) eqn:Hdst.
    + apply low_equiv_assign_public. exact Hlow.
    + apply low_equiv_assign_secret; assumption.
  - split; [| reflexivity].
    rewrite Hagree. apply low_equiv_assign_public. exact Hlow.
Qed.

Theorem declassify_program_noninterference : forall lbl s st1 st2,
  DeclassIfcTyped lbl Public s ->
  low_equiv lbl st1 st2 ->
  DeclassAgree lbl s st1 st2 ->
  low_equiv lbl (fst (eval_stmt st1 s)) (fst (eval_stmt st2 s)) /\
  snd (eval_stmt st1 s) = snd (eval_stmt st2 s).
Proof.
  intros lbl s st1 st2 HT Hlow Hagree.
  exact (declassify_program_noninterference_pc lbl Public s st1 st2 HT Hlow Hagree).
Qed.

(* ================================================================= *)
(* Part 5: Stateful Memory Extension & Constant-Time Leakage         *)
(* ================================================================= *)

Definition Mem := nat -> nat.
Definition MemLabelEnv := nat -> SecLabel.

Definition update_mem (m : Mem) (addr : nat) (v : nat) : Mem :=
  fun a => if Nat.eqb addr a then v else m a.

Definition mem_low_equiv (mlbl : MemLabelEnv) (m1 m2 : Mem) : Prop :=
  forall a, mlbl a = Public -> m1 a = m2 a.

Lemma mem_low_equiv_update_secret : forall mlbl m1 m2 addr v1 v2,
  mem_low_equiv mlbl m1 m2 ->
  mlbl addr = Secret ->
  mem_low_equiv mlbl (update_mem m1 addr v1) (update_mem m2 addr v2).
Proof.
  intros mlbl m1 m2 addr v1 v2 Hmem Hsec a Ha.
  unfold update_mem.
  destruct (Nat.eqb addr a) eqn:Heq.
  - apply Nat.eqb_eq in Heq. subst. rewrite Hsec in Ha. discriminate.
  - apply Hmem. exact Ha.
Qed.

Lemma mem_low_equiv_update_public : forall mlbl m1 m2 addr v,
  mem_low_equiv mlbl m1 m2 ->
  mem_low_equiv mlbl (update_mem m1 addr v) (update_mem m2 addr v).
Proof.
  intros mlbl m1 m2 addr v Hmem a Ha.
  unfold update_mem.
  destruct (Nat.eqb addr a); [reflexivity | apply Hmem; exact Ha].
Qed.

Inductive MLeakEvent : Type :=
| MEvBranch (taken : bool)
| MEvLoadAddr (idx : nat)
| MEvStoreAddr (idx : nat).

Definition MLeakTrace := list MLeakEvent.

Inductive MStmt : Type :=
| MSSkip
| MSAssign (x : VarId) (e : Expr)
| MSSeq (s1 s2 : MStmt)
| MSIf (cond : Expr) (t f : MStmt)
| MSRepeat (count : Expr) (body : MStmt)
| MSLoad (dst : VarId) (idx : Expr)
| MSStore (idx : Expr) (val : Expr).

Fixpoint eval_mrepeat
  (n : nat)
  (eval_body : Store -> Mem -> (Store * Mem) * MLeakTrace)
  (st : Store) (m : Mem) : (Store * Mem) * MLeakTrace :=
  match n with
  | 0 => ((st, m), [])
  | S k =>
      let '((st1, m1), t1) := eval_body st m in
      let '((st2, m2), t2) := eval_mrepeat k eval_body st1 m1 in
      ((st2, m2), t1 ++ t2)
  end.

Fixpoint eval_mstmt (st : Store) (m : Mem) (s : MStmt) : (Store * Mem) * MLeakTrace :=
  match s with
  | MSSkip => ((st, m), [])
  | MSAssign x e => ((update_store st x (eval_expr st e), m), [])
  | MSSeq s1 s2 =>
      let '((st1, m1), t1) := eval_mstmt st m s1 in
      let '((st2, m2), t2) := eval_mstmt st1 m1 s2 in
      ((st2, m2), t1 ++ t2)
  | MSIf c t f =>
      if Nat.eqb (eval_expr st c) 0
      then
        let '(sm', tr) := eval_mstmt st m f in
        (sm', MEvBranch false :: tr)
      else
        let '(sm', tr) := eval_mstmt st m t in
        (sm', MEvBranch true :: tr)
  | MSRepeat count body =>
      eval_mrepeat (eval_expr st count) (fun st' m' => eval_mstmt st' m' body) st m
  | MSLoad dst idx =>
      let addr := eval_expr st idx in
      ((update_store st dst (m addr), m), [MEvLoadAddr addr])
  | MSStore idx val =>
      let addr := eval_expr st idx in
      ((st, update_mem m addr (eval_expr st val)), [MEvStoreAddr addr])
  end.

Inductive MCTTyped (lbl : LabelEnv) (mlbl : MemLabelEnv) : SecLabel -> MStmt -> Prop :=
| MCT_Skip : forall pc, MCTTyped lbl mlbl pc MSSkip
| MCT_Assign : forall pc x e,
    sec_le (sec_join pc (label_expr lbl e)) (lbl x) = true ->
    MCTTyped lbl mlbl pc (MSAssign x e)
| MCT_Seq : forall pc s1 s2,
    MCTTyped lbl mlbl pc s1 ->
    MCTTyped lbl mlbl pc s2 ->
    MCTTyped lbl mlbl pc (MSSeq s1 s2)
| MCT_If : forall c t f,
    label_expr lbl c = Public ->
    MCTTyped lbl mlbl Public t ->
    MCTTyped lbl mlbl Public f ->
    MCTTyped lbl mlbl Public (MSIf c t f)
| MCT_Repeat : forall count body,
    label_expr lbl count = Public ->
    MCTTyped lbl mlbl Public body ->
    MCTTyped lbl mlbl Public (MSRepeat count body)
| MCT_Load : forall pc dst idx,
    label_expr lbl idx = Public ->
    sec_le pc (lbl dst) = true ->
    (forall st, sec_le (mlbl (eval_expr st idx)) (lbl dst) = true) ->
    MCTTyped lbl mlbl pc (MSLoad dst idx)
| MCT_Store : forall pc idx val,
    label_expr lbl idx = Public ->
    (forall st, sec_le (sec_join pc (label_expr lbl val)) (mlbl (eval_expr st idx)) = true) ->
    MCTTyped lbl mlbl pc (MSStore idx val).

Lemma mrepeat_preserves_ct : forall lbl mlbl n step,
  (forall st1 m1 st2 m2,
    low_equiv lbl st1 st2 ->
    mem_low_equiv mlbl m1 m2 ->
    let '((st1', m1'), tr1) := step st1 m1 in
    let '((st2', m2'), tr2) := step st2 m2 in
    low_equiv lbl st1' st2' /\ mem_low_equiv mlbl m1' m2' /\ tr1 = tr2) ->
  forall st1 m1 st2 m2,
    low_equiv lbl st1 st2 ->
    mem_low_equiv mlbl m1 m2 ->
    let '((st1', m1'), tr1) := eval_mrepeat n step st1 m1 in
    let '((st2', m2'), tr2) := eval_mrepeat n step st2 m2 in
    low_equiv lbl st1' st2' /\ mem_low_equiv mlbl m1' m2' /\ tr1 = tr2.
Proof.
  intros lbl mlbl n step Hstep.
  induction n as [| n IH]; intros st1 m1 st2 m2 Hlow Hmem; cbn in *.
  - split; [exact Hlow | split; [exact Hmem | reflexivity]].
  - destruct (step st1 m1) as [[st1' m1'] t1] eqn:E1.
    destruct (step st2 m2) as [[st2' m2'] t2] eqn:E2.
    specialize (Hstep st1 m1 st2 m2 Hlow Hmem).
    rewrite E1, E2 in Hstep.
    destruct Hstep as [Hlow' [Hmem' Ht12]].
    destruct (eval_mrepeat n step st1' m1') as [[st1'' m1''] tr1] eqn:R1.
    destruct (eval_mrepeat n step st2' m2') as [[st2'' m2''] tr2] eqn:R2.
    specialize (IH st1' m1' st2' m2' Hlow' Hmem').
    rewrite R1, R2 in IH.
    destruct IH as [Hlow'' [Hmem'' Htr12]].
    split; [exact Hlow'' | split; [exact Hmem'' | rewrite Ht12, Htr12; reflexivity]].
Qed.

Theorem stateful_ct_noninterference_and_leakage : forall lbl mlbl pc s st1 m1 st2 m2,
  MCTTyped lbl mlbl pc s ->
  low_equiv lbl st1 st2 ->
  mem_low_equiv mlbl m1 m2 ->
  let '((st1', m1'), tr1) := eval_mstmt st1 m1 s in
  let '((st2', m2'), tr2) := eval_mstmt st2 m2 s in
  low_equiv lbl st1' st2' /\ mem_low_equiv mlbl m1' m2' /\ tr1 = tr2.
Proof.
  intros lbl mlbl pc s st1 m1 st2 m2 HT.
  revert st1 m1 st2 m2.
  induction HT; intros st1 m1 st2 m2 Hlow Hmem; cbn in *.
  - split; [exact Hlow | split; [exact Hmem | reflexivity]].
  - split; [| split; [exact Hmem | reflexivity]].
    destruct (lbl x) eqn:Hx.
    + destruct pc; destruct (label_expr lbl e) eqn:He; cbn in H; try discriminate.
      rewrite (expr_noninterference lbl e st1 st2 Hlow He).
      apply low_equiv_assign_public. exact Hlow.
    + apply low_equiv_assign_secret; assumption.
  - destruct (eval_mstmt st1 m1 s1) as [[st1' m1'] t1] eqn:E1.
    destruct (eval_mstmt st2 m2 s1) as [[st2' m2'] t2] eqn:E2.
    specialize (IHHT1 st1 m1 st2 m2 Hlow Hmem).
    rewrite E1, E2 in IHHT1.
    destruct IHHT1 as [Hlow' [Hmem' Ht12]].
    destruct (eval_mstmt st1' m1' s2) as [[st1'' m1''] t1'] eqn:E1'.
    destruct (eval_mstmt st2' m2' s2) as [[st2'' m2''] t2'] eqn:E2'.
    specialize (IHHT2 st1' m1' st2' m2' Hlow' Hmem').
    rewrite E1', E2' in IHHT2.
    destruct IHHT2 as [Hlow'' [Hmem'' Ht12']].
    split; [exact Hlow'' | split; [exact Hmem'' | rewrite Ht12, Ht12'; reflexivity]].
  - rewrite (expr_noninterference lbl c st1 st2 Hlow H).
    destruct (Nat.eqb (eval_expr st2 c) 0).
    + destruct (eval_mstmt st1 m1 f) as [[st1' m1'] tr1] eqn:Ef1.
      destruct (eval_mstmt st2 m2 f) as [[st2' m2'] tr2] eqn:Ef2.
      specialize (IHHT2 st1 m1 st2 m2 Hlow Hmem).
      rewrite Ef1, Ef2 in IHHT2.
      destruct IHHT2 as [Hlow' [Hmem' Htr]].
      split; [exact Hlow' | split; [exact Hmem' | rewrite Htr; reflexivity]].
    + destruct (eval_mstmt st1 m1 t) as [[st1' m1'] tr1] eqn:Et1.
      destruct (eval_mstmt st2 m2 t) as [[st2' m2'] tr2] eqn:Et2.
      specialize (IHHT1 st1 m1 st2 m2 Hlow Hmem).
      rewrite Et1, Et2 in IHHT1.
      destruct IHHT1 as [Hlow' [Hmem' Htr]].
      split; [exact Hlow' | split; [exact Hmem' | rewrite Htr; reflexivity]].
  - rewrite (expr_noninterference lbl count st1 st2 Hlow H).
    apply (mrepeat_preserves_ct
             lbl mlbl (eval_expr st2 count)
             (fun st m => eval_mstmt st m body)
             IHHT st1 m1 st2 m2 Hlow Hmem).
  - rewrite (expr_noninterference lbl idx st1 st2 Hlow H).
    split; [| split; [exact Hmem | reflexivity]].
    destruct (lbl dst) eqn:Hdst.
    + specialize (H1 st2).
      destruct (mlbl (eval_expr st2 idx)) eqn:Hma; cbn in H1; try discriminate.
      rewrite (Hmem (eval_expr st2 idx) Hma).
      apply low_equiv_assign_public. exact Hlow.
    + apply low_equiv_assign_secret; assumption.
  - rewrite (expr_noninterference lbl idx st1 st2 Hlow H).
    split; [exact Hlow | split; [| reflexivity]].
    destruct (mlbl (eval_expr st2 idx)) eqn:Hma.
    + specialize (H0 st2).
      rewrite Hma in H0.
      destruct pc; destruct (label_expr lbl val) eqn:Hv; cbn in H0; try discriminate.
      rewrite (expr_noninterference lbl val st1 st2 Hlow Hv).
      apply mem_low_equiv_update_public. exact Hmem.
    + apply mem_low_equiv_update_secret; assumption.
Qed.

Theorem secret_store_addr_breaks_ct : exists st1 m1 st2 m2,
  let lbl := fun x => if Nat.eqb x 0 then Secret else Public in
  let mlbl := fun _ : nat => Public in
  let bad := MSStore (EVar 0) (EConst 42) in
  low_equiv lbl st1 st2 /\
  mem_low_equiv mlbl m1 m2 /\
  snd (eval_mstmt st1 m1 bad) <> snd (eval_mstmt st2 m2 bad).
Proof.
  exists (fun x => if Nat.eqb x 0 then 1 else 0), (fun _ => 0),
         (fun _ => 0), (fun _ => 0).
  cbn. split; [| split].
  - intros x Hpub. destruct (Nat.eqb x 0) eqn:Hx; [discriminate | reflexivity].
  - intros a _. reflexivity.
  - intro Heq. discriminate.
Qed.

Theorem secret_to_public_mem_breaks_ni : exists st1 m1 st2 m2,
  let lbl := fun x => if Nat.eqb x 0 then Secret else Public in
  let mlbl := fun _ : nat => Public in
  let bad := MSStore (EConst 0) (EVar 0) in
  low_equiv lbl st1 st2 /\
  mem_low_equiv mlbl m1 m2 /\
  ~ mem_low_equiv mlbl (snd (fst (eval_mstmt st1 m1 bad)))
                       (snd (fst (eval_mstmt st2 m2 bad))).
Proof.
  exists (fun x => if Nat.eqb x 0 then 1 else 0), (fun _ => 0),
         (fun _ => 0), (fun _ => 0).
  cbn. split; [| split].
  - intros x Hpub. destruct (Nat.eqb x 0) eqn:Hx; [discriminate | reflexivity].
  - intros a _. reflexivity.
  - intro Hmem. specialize (Hmem 0 eq_refl). cbn in Hmem. discriminate.
Qed.

End RelationalIFC.
