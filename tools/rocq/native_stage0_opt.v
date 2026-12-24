(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List NArith.NArith Lia.
Require Import native_stage0_ir.
Import NativeStage0IR.

(* Verified optimizing passes for HoldFast's Stage-0 explicit-memory capability IR.

   Formalizes:
   - Definedness-preserving constant folding and algebraic identities (opt_expr)
   - Capability no-op attenuation folding (opt_cap_op)
   - Ghost erasure, dead-branch, nop-sequence, zero-loop, and post-fail-exit
     dead-code elimination (opt_stmt)
   - Interprocedural environment lifting (opt_env)
   - Translation validation of independently projected statements and callees
   - Zero-axiom metatheory theorems (NATIVE_STAGE0_OPT_THEOREMS), including
     full forward & backward interprocedural simulation, loan preservation, and
     a counterexample proving why naive (x * 0 -> 0) is unsound on capabilities.

   Contract owners:
   - [Route boundaries and closed emission family](../../docs/assurance/compiler-route-contract.md#route-boundaries-and-closed-emission-family)
   - [Native verified compiler and self-hosting](../../docs/extensions/unified-source-contract.md#native-verified-compiler-and-self-hosting)
*)
Module NativeStage0Opt.

Open Scope N_scope.

(* ================================================================= *)
(* Part 1: Fuel Monotonicity for eval_stage0                         *)
(* ================================================================= *)

Lemma eval_stage0_fuel_mono : forall fuel1 fuel2 env s st r,
  (fuel1 <= fuel2)%nat ->
  eval_stage0 fuel1 env s st = Some r ->
  eval_stage0 fuel2 env s st = Some r.
Proof.
  induction fuel1 as [|f1 IH]; intros fuel2 env s st r Hle Hev.
  - simpl in Hev; discriminate.
  - destruct fuel2 as [|f2]; [lia|].
    assert (Hf : (f1 <= f2)%nat) by lia.
    destruct s; simpl in Hev |- *; try exact Hev.
    + (* IRSeq *)
      destruct (eval_stage0 f1 env s1 st) as [r1|] eqn:E1; [|discriminate].
      rewrite (IH f2 env s1 st r1 Hf E1).
      destruct r1 as [st1 | st1 err | st1 code].
      * exact (IH f2 env s2 st1 r Hf Hev).
      * exact Hev.
      * exact Hev.
    + (* IRBranch *)
      destruct (eval_expr (st_regs st) cond) as [n|]; [|exact Hev].
      destruct (N.eqb n 0); exact (IH f2 env _ st r Hf Hev).
    + (* IRLoop *)
      destruct bound as [|b']; [exact Hev|].
      destruct (eval_expr (st_regs st) cond) as [n|]; [|exact Hev].
      destruct (N.eqb n 0); [exact Hev|].
      destruct (eval_stage0 f1 env s st) as [r1|] eqn:E1; [|discriminate].
      rewrite (IH f2 env s st r1 Hf E1).
      destruct r1 as [st1 | st1 err | st1 code].
      * exact (IH f2 env (IRLoop b' cond s) st1 r Hf Hev).
      * exact Hev.
      * exact Hev.
    + (* IRFrame *)
      destruct (eval_stage0 f1 env s _) as [r1|] eqn:E1; [|discriminate].
      rewrite (IH f2 env s _ r1 Hf E1).
      exact Hev.
    + (* IRCall *)
      destruct (env callee) as [[c_slots c_body] c_ret_reg].
      destruct (eval_stage0 f1 env c_body _) as [r1|] eqn:E1; [|discriminate].
      rewrite (IH f2 env c_body _ r1 Hf E1).
      exact Hev.
Qed.

(* ================================================================= *)
(* Part 2: Definedness-Preserving Expression & Capability Passes     *)
(* ================================================================= *)

Definition opt_unop_node (op : UnOp) (e : IRExpr) : IRExpr :=
  match e with
  | EConst v => EConst (eval_unop op v)
  | _ =>
      match op with
      | UNeg => e
      | UNot => EUn UNot e
      end
  end.

Lemma opt_unop_node_sound : forall regs op e,
  eval_expr regs (opt_unop_node op e) =
  match eval_expr regs e with
  | Some v => Some (eval_unop op v)
  | None => None
  end.
Proof.
  intros regs op e.
  assert (Hid : forall o : option N, match o with Some v => Some v | None => None end = o).
  { destruct o; reflexivity. }
  destruct e; destruct op; simpl; try reflexivity; apply eq_sym, Hid.
Qed.

Definition opt_binop_const_l (op : BinOp) (a : N) (r : IRExpr) : IRExpr :=
  match op with
  | BAdd | BOr | BXor => if N.eqb a 0 then r else EBin op (EConst a) r
  | BMul => if N.eqb a 1 then r else EBin op (EConst a) r
  | _ => EBin op (EConst a) r
  end.

Definition opt_binop_const_r (op : BinOp) (l : IRExpr) (b : N) : IRExpr :=
  match op with
  | BAdd | BSub | BOr | BXor | BShiftLeft | BShiftRight =>
      if N.eqb b 0 then l else EBin op l (EConst b)
  | BMul => if N.eqb b 1 then l else EBin op l (EConst b)
  | _ => EBin op l (EConst b)
  end.

Definition opt_binop_node (op : BinOp) (l r : IRExpr) : IRExpr :=
  match l, r with
  | EConst a, EConst b => EConst (eval_binop op a b)
  | EConst a, _ => opt_binop_const_l op a r
  | _, EConst b => opt_binop_const_r op l b
  | _, _ => EBin op l r
  end.

Lemma opt_binop_const_l_sound : forall regs op a r,
  eval_expr regs (opt_binop_const_l op a r) =
  match eval_expr regs r with
  | Some rv => Some (eval_binop op a rv)
  | None => None
  end.
Proof.
  intros regs op a r.
  unfold opt_binop_const_l.
  destruct op; simpl; try reflexivity.
  - destruct (N.eqb a 0) eqn:Ha; [apply N.eqb_eq in Ha; subst a | reflexivity].
    destruct (eval_expr regs r) as [n|]; [simpl; destruct n | ]; reflexivity.
  - destruct (N.eqb a 1) eqn:Ha; [apply N.eqb_eq in Ha; subst a | reflexivity].
    destruct (eval_expr regs r) as [n|]; [simpl; destruct n | ]; reflexivity.
  - destruct (N.eqb a 0) eqn:Ha; [apply N.eqb_eq in Ha; subst a | reflexivity].
    destruct (eval_expr regs r) as [n|]; [simpl; destruct n | ]; reflexivity.
  - destruct (N.eqb a 0) eqn:Ha; [apply N.eqb_eq in Ha; subst a | reflexivity].
    destruct (eval_expr regs r) as [n|]; [simpl; destruct n | ]; reflexivity.
Qed.

Lemma opt_binop_const_r_sound : forall regs op l b,
  eval_expr regs (opt_binop_const_r op l b) =
  match eval_expr regs l with
  | Some lv => Some (eval_binop op lv b)
  | None => None
  end.
Proof.
  intros regs op l b.
  unfold opt_binop_const_r.
  destruct op; simpl; try (destruct (eval_expr regs l); reflexivity).
  - destruct (N.eqb b 0) eqn:Hb; [apply N.eqb_eq in Hb; subst b | reflexivity].
    destruct (eval_expr regs l) as [n|]; [simpl; destruct n; try (f_equal; lia) | ]; reflexivity.
  - destruct (N.eqb b 0) eqn:Hb; [apply N.eqb_eq in Hb; subst b | reflexivity].
    destruct (eval_expr regs l) as [n|]; [simpl; destruct n; try (f_equal; lia) | ]; reflexivity.
  - destruct (N.eqb b 1) eqn:Hb; [apply N.eqb_eq in Hb; subst b | reflexivity].
    destruct (eval_expr regs l) as [n|]; [simpl; destruct n; try (f_equal; lia) | ]; reflexivity.
  - destruct (N.eqb b 0) eqn:Hb; [apply N.eqb_eq in Hb; subst b | reflexivity].
    destruct (eval_expr regs l) as [n|]; [simpl; destruct n | ]; reflexivity.
  - destruct (N.eqb b 0) eqn:Hb; [apply N.eqb_eq in Hb; subst b | reflexivity].
    destruct (eval_expr regs l) as [n|]; [simpl; destruct n | ]; reflexivity.
  - destruct (N.eqb b 0) eqn:Hb; [apply N.eqb_eq in Hb; subst b | reflexivity].
    destruct (eval_expr regs l) as [n|]; [simpl; destruct n | ]; reflexivity.
  - destruct (N.eqb b 0) eqn:Hb; [apply N.eqb_eq in Hb; subst b | reflexivity].
    destruct (eval_expr regs l) as [n|]; [simpl; destruct n | ]; reflexivity.
Qed.

Lemma opt_binop_node_sound : forall regs op l r,
  eval_expr regs (opt_binop_node op l r) =
  match eval_expr regs l, eval_expr regs r with
  | Some lv, Some rv => Some (eval_binop op lv rv)
  | _, _ => None
  end.
Proof.
  intros regs op l r.
  unfold opt_binop_node.
  destruct l; destruct r;
    try reflexivity;
    try (apply opt_binop_const_l_sound);
    try (apply opt_binop_const_r_sound).
Qed.

Fixpoint opt_expr (e : IRExpr) : IRExpr :=
  match e with
  | EUn op e1 => opt_unop_node op (opt_expr e1)
  | EBin op l r => opt_binop_node op (opt_expr l) (opt_expr r)
  | _ => e
  end.

(* Theorem 1: opt_expr preserves exact evaluation including None on capabilities. *)
Theorem opt_expr_preserves_eval : forall regs e,
  eval_expr regs (opt_expr e) = eval_expr regs e.
Proof.
  intros regs e.
  induction e; simpl; try reflexivity.
  - rewrite <- IHe. apply opt_unop_node_sound.
  - rewrite <- IHe1, <- IHe2. apply opt_binop_node_sound.
Qed.

Definition opt_cap_op (op : CapOp) : CapOp :=
  match op with
  | CapAttenuate true true => CapMove
  | _ => op
  end.

(* Theorem 2: opt_cap_op preserves exact capability-operation semantics. *)
Theorem opt_cap_op_preserves_eval : forall op c,
  eval_cap_op (opt_cap_op op) c = eval_cap_op op c.
Proof.
  intros op c.
  destruct op as [| kr kw | off new_len | delta | ]; simpl; try reflexivity.
  destruct kr, kw; simpl; try reflexivity.
  rewrite !andb_true_r.
  destruct c; reflexivity.
Qed.

(* ================================================================= *)
(* Part 3: Statement Optimization Passes & Environment Lifting       *)
(* ================================================================= *)

Definition opt_seq_node (s1 s2 : IRStmt) : IRStmt :=
  match s1 with
  | IRNop => s2
  | IRFailExit err => IRFailExit err
  | _ =>
      match s2 with
      | IRNop => s1
      | _ => IRSeq s1 s2
      end
  end.

Definition opt_branch_node (cond : IRExpr) (b1 b2 : IRStmt) : IRStmt :=
  match cond with
  | EConst n => if N.eqb n 0 then b2 else b1
  | _ => IRBranch cond b1 b2
  end.

Definition opt_loop_node (bound : nat) (cond : IRExpr) (body : IRStmt) : IRStmt :=
  match bound with
  | O => IRNop
  | S _ =>
      match cond with
      | EConst n => if N.eqb n 0 then IRNop else IRLoop bound cond body
      | _ => IRLoop bound cond body
      end
  end.

Fixpoint opt_stmt (s : IRStmt) : IRStmt :=
  match s with
  | IRProofGhostStmt _ => IRNop
  | IRValAssign dst e => IRValAssign dst (opt_expr e)
  | IRRead dst cap_reg idx => IRRead dst cap_reg (opt_expr idx)
  | IRWrite cap_reg idx val => IRWrite cap_reg (opt_expr idx) (opt_expr val)
  | IRCap dst src op => IRCap dst src (opt_cap_op op)
  | IRSeq s1 s2 => opt_seq_node (opt_stmt s1) (opt_stmt s2)
  | IRBranch cond b1 b2 => opt_branch_node (opt_expr cond) (opt_stmt b1) (opt_stmt b2)
  | IRLoop bound cond body => opt_loop_node bound (opt_expr cond) (opt_stmt body)
  | IRFrame sks body => IRFrame sks (opt_stmt body)
  | _ => s
  end.

Definition opt_env (env : FuncEnv) : FuncEnv :=
  fun callee =>
    let '(sks, body, ret_reg) := env callee in
    (sks, opt_stmt body, ret_reg).

(* ================================================================= *)
(* Part 4: Structural Preservation Theorems (Ghosts, Census, Frame)  *)
(* ================================================================= *)

Lemma opt_seq_node_no_ghosts : forall s1 s2,
  no_proof_ghosts s1 = true ->
  no_proof_ghosts s2 = true ->
  no_proof_ghosts (opt_seq_node s1 s2) = true.
Proof.
  intros s1 s2 H1 H2.
  unfold opt_seq_node.
  destruct s1; try exact H2; try exact H1;
    destruct s2; simpl; try exact H1; try exact H2;
    apply andb_true_intro; split; assumption.
Qed.

(* Theorem 3: opt_stmt eliminates every proof-ghost statement. *)
Theorem opt_stmt_removes_ghosts : forall s,
  no_proof_ghosts (opt_stmt s) = true.
Proof.
  induction s; simpl; try reflexivity.
  - apply opt_seq_node_no_ghosts; assumption.
  - unfold opt_branch_node.
    destruct (opt_expr cond); simpl;
      try (apply andb_true_intro; split; assumption).
    destruct (N.eqb v 0); assumption.
  - unfold opt_loop_node.
    destruct bound as [|b']; [reflexivity|].
    destruct (opt_expr cond); simpl; try exact IHs.
    destruct (N.eqb v 0); [reflexivity | exact IHs].
  - exact IHs.
Qed.

Lemma opt_seq_node_census : forall s1 s2,
  census_closed s1 = true ->
  census_closed s2 = true ->
  census_closed (opt_seq_node s1 s2) = true.
Proof.
  intros s1 s2 H1 H2.
  unfold opt_seq_node.
  destruct s1; try exact H2; try exact H1;
    destruct s2; simpl; try exact H1; try exact H2;
    apply andb_true_intro; split; assumption.
Qed.

(* Theorem 4: opt_stmt preserves closed 9-family census acceptance. *)
Theorem opt_stmt_preserves_closed_census : forall s,
  census_closed s = true ->
  census_closed (opt_stmt s) = true.
Proof.
  induction s; simpl; intro Hc; try exact Hc; try reflexivity.
  - apply andb_prop in Hc as [H1 H2].
    apply opt_seq_node_census; [exact (IHs1 H1) | exact (IHs2 H2)].
  - apply andb_prop in Hc as [H1 H2].
    specialize (IHs1 H1); specialize (IHs2 H2).
    unfold opt_branch_node.
    destruct (opt_expr cond); simpl;
      try (apply andb_true_intro; split; assumption).
    destruct (N.eqb v 0); assumption.
  - specialize (IHs Hc).
    unfold opt_loop_node.
    destruct bound as [|b']; [reflexivity|].
    destruct (opt_expr cond); simpl; try exact IHs.
    destruct (N.eqb v 0); [reflexivity | exact IHs].
  - exact (IHs Hc).
Qed.

Lemma opt_seq_node_wf_frame : forall sks s1 s2,
  wf_purecap_frame sks s1 = true ->
  wf_purecap_frame sks s2 = true ->
  wf_purecap_frame sks (opt_seq_node s1 s2) = true.
Proof.
  intros sks s1 s2 H1 H2.
  unfold opt_seq_node.
  destruct s1; try exact H2; try exact H1;
    destruct s2; simpl; try exact H1; try exact H2;
    apply andb_true_intro; split; assumption.
Qed.

(* Theorem 5: opt_stmt preserves static purecap frame/spill well-formedness. *)
Theorem opt_stmt_preserves_purecap_frame : forall sks s,
  wf_purecap_frame sks s = true ->
  wf_purecap_frame sks (opt_stmt s) = true.
Proof.
  intros sks s; generalize dependent sks.
  induction s; intros sks Hwf; simpl in *; try exact Hwf; try reflexivity.
  - apply andb_prop in Hwf as [H1 H2].
    apply opt_seq_node_wf_frame; [exact (IHs1 sks H1) | exact (IHs2 sks H2)].
  - apply andb_prop in Hwf as [H1 H2].
    specialize (IHs1 sks H1); specialize (IHs2 sks H2).
    unfold opt_branch_node.
    destruct (opt_expr cond); simpl;
      try (apply andb_true_intro; split; assumption).
    destruct (N.eqb v 0); assumption.
  - specialize (IHs sks Hwf).
    unfold opt_loop_node.
    destruct bound as [|b']; [reflexivity|].
    destruct (opt_expr cond); simpl; try exact IHs.
    destruct (N.eqb v 0); [reflexivity | exact IHs].
  - exact (IHs slot_kinds Hwf).
Qed.

(* ================================================================= *)
(* Part 5: Interprocedural Forward & Backward Semantics Preservation *)
(* ================================================================= *)

Lemma opt_seq_node_cases : forall s1 s2,
  (s1 = IRNop /\ opt_seq_node s1 s2 = s2) \/
  (exists err, s1 = IRFailExit err /\ opt_seq_node s1 s2 = IRFailExit err) \/
  (s2 = IRNop /\ opt_seq_node s1 s2 = s1) \/
  (opt_seq_node s1 s2 = IRSeq s1 s2).
Proof.
  intros s1 s2.
  unfold opt_seq_node.
  destruct s1;
    try (left; split; reflexivity);
    try (right; left; eexists; split; reflexivity);
    destruct s2;
      try (right; right; left; split; reflexivity);
      try (right; right; right; reflexivity).
Qed.

Lemma opt_branch_node_cases : forall c b1 b2,
  (exists n, c = EConst n /\ opt_branch_node c b1 b2 = (if N.eqb n 0 then b2 else b1)) \/
  (opt_branch_node c b1 b2 = IRBranch c b1 b2).
Proof.
  intros c b1 b2; destruct c;
    [left; eexists; split; reflexivity | right; reflexivity ..].
Qed.

Lemma opt_loop_node_cases : forall bound c b,
  (bound = O /\ opt_loop_node bound c b = IRNop) \/
  (exists b', bound = S b' /\ c = EConst 0 /\ opt_loop_node bound c b = IRNop) \/
  (opt_loop_node bound c b = IRLoop bound c b).
Proof.
  intros bound c b; destruct bound as [|b'].
  - left; split; reflexivity.
  - destruct c; try (right; right; reflexivity).
    destruct (N.eqb v 0) eqn:Ez.
    + apply N.eqb_eq in Ez; subst v.
      right; left; exists b'; repeat split; reflexivity.
    + right; right; unfold opt_loop_node; rewrite Ez; reflexivity.
Qed.

Lemma opt_stmt_is_nop_forward : forall fuel env s st r,
  opt_stmt s = IRNop ->
  eval_stage0 fuel env s st = Some r ->
  r = ResOk st.
Proof.
  intros fuel env s; generalize dependent fuel; generalize dependent env.
  induction s; intros env fuel st r Hnop Hev; simpl in Hnop;
    try discriminate;
    destruct fuel as [|f]; try (simpl in Hev; discriminate);
    simpl in Hev.
  - (* IRNop *) inversion Hev; reflexivity.
  - (* IRSeq *)
    destruct (eval_stage0 f env s1 st) as [r1|] eqn:Ev1; try discriminate.
    destruct (opt_seq_node_cases (opt_stmt s1) (opt_stmt s2))
      as [[E1 Heq] | [[err [E1 Heq]] | [[E2 Heq] | Heq]]].
    + rewrite Heq in Hnop.
      pose proof (IHs1 env f st r1 E1 Ev1) as Hr1; subst r1.
      exact (IHs2 env f st r Hnop Hev).
    + rewrite Heq in Hnop; discriminate.
    + rewrite Heq in Hnop.
      pose proof (IHs1 env f st r1 Hnop Ev1) as Hr1; subst r1.
      exact (IHs2 env f st r E2 Hev).
    + rewrite Heq in Hnop; discriminate.
  - (* IRBranch *)
    unfold opt_branch_node in Hnop.
    destruct (opt_expr cond) as [n | | | | | | | | ] eqn:Ec; try discriminate.
    assert (Heval : eval_expr (st_regs st) cond = Some n) by
      (rewrite <- opt_expr_preserves_eval, Ec; reflexivity).
    rewrite Heval in Hev.
    destruct (N.eqb n 0); [exact (IHs2 env f st r Hnop Hev) | exact (IHs1 env f st r Hnop Hev)].
  - (* IRLoop *)
    unfold opt_loop_node in Hnop.
    destruct bound as [|b'].
    + inversion Hev; reflexivity.
    + destruct (opt_expr cond) as [n | | | | | | | | ] eqn:Ec; try discriminate.
      destruct (N.eqb n 0) eqn:Ez; try discriminate.
      apply N.eqb_eq in Ez; subst n.
      assert (Heval : eval_expr (st_regs st) cond = Some 0) by
        (rewrite <- opt_expr_preserves_eval, Ec; reflexivity).
      rewrite Heval in Hev; simpl in Hev.
      inversion Hev; reflexivity.
  - (* IRProofGhostStmt *) inversion Hev; reflexivity.
Qed.

Lemma opt_stmt_is_fail_forward : forall fuel env s err st r,
  opt_stmt s = IRFailExit err ->
  eval_stage0 fuel env s st = Some r ->
  r = ResErrExit st err.
Proof.
  intros fuel env s; generalize dependent fuel; generalize dependent env.
  induction s; intros env fuel err st r Hfail Hev; simpl in Hfail;
    try discriminate;
    destruct fuel as [|f]; try (simpl in Hev; discriminate);
    simpl in Hev.
  - (* IRSeq *)
    destruct (eval_stage0 f env s1 st) as [r1|] eqn:Ev1; try discriminate.
    destruct (opt_seq_node_cases (opt_stmt s1) (opt_stmt s2))
      as [[E1 Heq] | [[err' [E1 Heq]] | [[E2 Heq] | Heq]]].
    + rewrite Heq in Hfail.
      pose proof (opt_stmt_is_nop_forward f env s1 st r1 E1 Ev1) as Hr1; subst r1.
      exact (IHs2 env f err st r Hfail Hev).
    + rewrite Heq in Hfail; inversion Hfail; subst err'.
      pose proof (IHs1 env f err st r1 E1 Ev1) as Hr1; subst r1.
      inversion Hev; reflexivity.
    + rewrite Heq in Hfail.
      pose proof (IHs1 env f err st r1 Hfail Ev1) as Hr1; subst r1.
      inversion Hev; reflexivity.
    + rewrite Heq in Hfail; discriminate.
  - (* IRBranch *)
    unfold opt_branch_node in Hfail.
    destruct (opt_expr cond) as [n | | | | | | | | ] eqn:Ec; try discriminate.
    assert (Heval : eval_expr (st_regs st) cond = Some n) by
      (rewrite <- opt_expr_preserves_eval, Ec; reflexivity).
    rewrite Heval in Hev.
    destruct (N.eqb n 0); [exact (IHs2 env f err st r Hfail Hev) | exact (IHs1 env f err st r Hfail Hev)].
  - (* IRLoop *)
    unfold opt_loop_node in Hfail.
    destruct bound; [discriminate|].
    destruct (opt_expr cond); [destruct (N.eqb v 0) | ..]; discriminate.
  - (* IRFailExit *)
    inversion Hfail; inversion Hev; subst; reflexivity.
Qed.

(* Theorem 6: Interprocedural forward simulation. *)
Theorem opt_stmt_preserves_semantics_forward : forall fuel env s st r,
  eval_stage0 fuel env s st = Some r ->
  eval_stage0 fuel (opt_env env) (opt_stmt s) st = Some r.
Proof.
  induction fuel as [|f IH]; intros env s st r Hev.
  - simpl in Hev; discriminate.
  - destruct s; simpl in Hev |- *; try exact Hev.
    + (* IRValAssign *) rewrite opt_expr_preserves_eval; exact Hev.
    + (* IRRead *) rewrite opt_expr_preserves_eval; exact Hev.
    + (* IRWrite *) rewrite !opt_expr_preserves_eval; exact Hev.
    + (* IRCap *) destruct (st_regs st src); [exact Hev | rewrite opt_cap_op_preserves_eval; exact Hev].
    + (* IRSeq *)
      destruct (eval_stage0 f env s1 st) as [r1|] eqn:E1; [|discriminate].
      pose proof (IH env s1 st r1 E1) as O1.
      destruct (opt_seq_node_cases (opt_stmt s1) (opt_stmt s2))
        as [[Es1 Heq] | [[err [Es1 Heq]] | [[Es2 Heq] | Heq]]]; rewrite Heq.
      * pose proof (opt_stmt_is_nop_forward f env s1 st r1 Es1 E1) as Hr1; subst r1.
        exact (eval_stage0_fuel_mono f (S f) (opt_env env) (opt_stmt s2) st r
                 (Nat.le_succ_diag_r f) (IH env s2 st r Hev)).
      * pose proof (opt_stmt_is_fail_forward f env s1 err st r1 Es1 E1) as Hr1; subst r1.
        inversion Hev; subst; reflexivity.
      * destruct r1 as [st1 | st1 err1 | st1 code1].
        -- pose proof (opt_stmt_is_nop_forward f env s2 st1 r Es2 Hev) as Hr2; subst r.
           exact (eval_stage0_fuel_mono f (S f) (opt_env env) (opt_stmt s1) st (ResOk st1)
                    (Nat.le_succ_diag_r f) O1).
        -- inversion Hev; subst.
           exact (eval_stage0_fuel_mono f (S f) (opt_env env) (opt_stmt s1) st (ResErrExit st1 err1)
                    (Nat.le_succ_diag_r f) O1).
        -- inversion Hev; subst.
           exact (eval_stage0_fuel_mono f (S f) (opt_env env) (opt_stmt s1) st (ResTrap st1 code1)
                    (Nat.le_succ_diag_r f) O1).
      * simpl; rewrite O1.
        destruct r1; [exact (IH env s2 _ r Hev) | exact Hev | exact Hev].
    + (* IRBranch *)
      destruct (opt_branch_node_cases (opt_expr cond) (opt_stmt s1) (opt_stmt s2))
        as [[n [Ec Heq]] | Heq]; rewrite Heq.
      * rewrite <- opt_expr_preserves_eval in Hev; rewrite Ec in Hev; simpl in Hev.
        destruct (N.eqb n 0);
          exact (eval_stage0_fuel_mono f (S f) (opt_env env) _ st r (Nat.le_succ_diag_r f)
                   (IH env _ st r Hev)).
      * cbn [eval_stage0]; rewrite opt_expr_preserves_eval.
        destruct (eval_expr (st_regs st) cond); [|exact Hev].
        destruct (N.eqb _ 0); exact (IH env _ st r Hev).
    + (* IRLoop *)
      destruct (opt_loop_node_cases bound (opt_expr cond) (opt_stmt s))
        as [[Hb Heq] | [[b' [Hb [Ec Heq]]] | Heq]]; rewrite Heq.
      * subst bound; simpl in Hev |- *; inversion Hev; reflexivity.
      * subst bound; rewrite <- opt_expr_preserves_eval in Hev; rewrite Ec in Hev.
        simpl in Hev |- *; inversion Hev; reflexivity.
      * destruct bound as [|b']; [simpl in Hev |- *; inversion Hev; reflexivity|].
        cbn [eval_stage0]; rewrite opt_expr_preserves_eval.
        destruct (eval_expr (st_regs st) cond) as [n|] eqn:Econd; [|exact Hev].
        destruct (N.eqb n 0) eqn:Ez; [exact Hev|].
        destruct (eval_stage0 f env s st) as [r1|] eqn:E1; [|discriminate].
        rewrite (IH env s st r1 E1).
        destruct r1 as [st1 | st1 err1 | st1 code1]; [|exact Hev | exact Hev].
        pose proof (IH env (IRLoop b' cond s) st1 r Hev) as Hrec.
        simpl in Hrec.
        destruct (opt_loop_node_cases b' (opt_expr cond) (opt_stmt s))
          as [[Hb' Heq'] | [[b'' [Hb' [Ec' Heq']]] | Heq']]; rewrite Heq' in Hrec.
        -- subst b'; destruct f; [simpl in Hrec; discriminate | exact Hrec].
        -- subst b'; rewrite <- opt_expr_preserves_eval in Econd; rewrite Ec' in Econd.
           simpl in Econd; inversion Econd; subst n; discriminate.
        -- exact Hrec.
    + (* IRFrame *)
      destruct (eval_stage0 f env s _) as [r1|] eqn:E1; [|discriminate].
      rewrite (IH env s _ r1 E1); exact Hev.
    + (* IRCall *)
      unfold opt_env at 1.
      destruct (env callee) as [[c_slots c_body] c_ret_reg].
      destruct (eval_stage0 f env c_body _) as [r1|] eqn:E1; [|discriminate].
      rewrite (IH env c_body _ r1 E1); exact Hev.
Qed.

Lemma opt_stmt_is_nop_backward : forall env s st,
  opt_stmt s = IRNop ->
  exists fuel, eval_stage0 fuel env s st = Some (ResOk st).
Proof.
  intros env s; generalize dependent env.
  induction s; intros env st Hnop; simpl in Hnop; try discriminate.
  - exists 1%nat; reflexivity.
  - destruct (opt_seq_node_cases (opt_stmt s1) (opt_stmt s2))
      as [[E1 Heq] | [[err [E1 Heq]] | [[E2 Heq] | Heq]]].
    + rewrite Heq in Hnop.
      destruct (IHs1 env st E1) as [f1 Hf1].
      destruct (IHs2 env st Hnop) as [f2 Hf2].
      exists (S (Nat.max f1 f2)); simpl.
      rewrite (eval_stage0_fuel_mono f1 (Nat.max f1 f2) env s1 st (ResOk st) (Nat.le_max_l f1 f2) Hf1).
      exact (eval_stage0_fuel_mono f2 (Nat.max f1 f2) env s2 st (ResOk st) (Nat.le_max_r f1 f2) Hf2).
    + rewrite Heq in Hnop; discriminate.
    + rewrite Heq in Hnop.
      destruct (IHs1 env st Hnop) as [f1 Hf1].
      destruct (IHs2 env st E2) as [f2 Hf2].
      exists (S (Nat.max f1 f2)); simpl.
      rewrite (eval_stage0_fuel_mono f1 (Nat.max f1 f2) env s1 st (ResOk st) (Nat.le_max_l f1 f2) Hf1).
      exact (eval_stage0_fuel_mono f2 (Nat.max f1 f2) env s2 st (ResOk st) (Nat.le_max_r f1 f2) Hf2).
    + rewrite Heq in Hnop; discriminate.
  - unfold opt_branch_node in Hnop.
    destruct (opt_expr cond) as [n | | | | | | | | ] eqn:Ec; try discriminate.
    assert (Heval : eval_expr (st_regs st) cond = Some n) by
      (rewrite <- opt_expr_preserves_eval, Ec; reflexivity).
    destruct (N.eqb n 0) eqn:Ez.
    + destruct (IHs2 env st Hnop) as [f Hf].
      exists (S f); simpl; rewrite Heval, Ez; exact Hf.
    + destruct (IHs1 env st Hnop) as [f Hf].
      exists (S f); simpl; rewrite Heval, Ez; exact Hf.
  - unfold opt_loop_node in Hnop.
    destruct bound as [|b'].
    + exists 1%nat; reflexivity.
    + destruct (opt_expr cond) as [n | | | | | | | | ] eqn:Ec; try discriminate.
      destruct (N.eqb n 0) eqn:Ez; try discriminate.
      apply N.eqb_eq in Ez; subst n.
      exists 1%nat; simpl.
      assert (Heval : eval_expr (st_regs st) cond = Some 0) by
        (rewrite <- opt_expr_preserves_eval, Ec; reflexivity).
      rewrite Heval; reflexivity.
  - exists 1%nat; reflexivity.
Qed.

Lemma opt_stmt_is_fail_backward : forall env s err st,
  opt_stmt s = IRFailExit err ->
  exists fuel, eval_stage0 fuel env s st = Some (ResErrExit st err).
Proof.
  intros env s; generalize dependent env.
  induction s; intros env err st Hfail; simpl in Hfail; try discriminate.
  - destruct (opt_seq_node_cases (opt_stmt s1) (opt_stmt s2))
      as [[E1 Heq] | [[err' [E1 Heq]] | [[E2 Heq] | Heq]]].
    + rewrite Heq in Hfail.
      destruct (opt_stmt_is_nop_backward env s1 st E1) as [f1 Hf1].
      destruct (IHs2 env err st Hfail) as [f2 Hf2].
      exists (S (Nat.max f1 f2)); simpl.
      rewrite (eval_stage0_fuel_mono f1 (Nat.max f1 f2) env s1 st (ResOk st) (Nat.le_max_l f1 f2) Hf1).
      exact (eval_stage0_fuel_mono f2 (Nat.max f1 f2) env s2 st (ResErrExit st err) (Nat.le_max_r f1 f2) Hf2).
    + rewrite Heq in Hfail; inversion Hfail; subst err'.
      destruct (IHs1 env err st E1) as [f1 Hf1].
      exists (S f1); simpl; rewrite Hf1; reflexivity.
    + rewrite Heq in Hfail.
      destruct (IHs1 env err st Hfail) as [f1 Hf1].
      exists (S f1); simpl; rewrite Hf1; reflexivity.
    + rewrite Heq in Hfail; discriminate.
  - unfold opt_branch_node in Hfail.
    destruct (opt_expr cond) as [n | | | | | | | | ] eqn:Ec; try discriminate.
    assert (Heval : eval_expr (st_regs st) cond = Some n) by
      (rewrite <- opt_expr_preserves_eval, Ec; reflexivity).
    destruct (N.eqb n 0) eqn:Ez.
    + destruct (IHs2 env err st Hfail) as [f Hf].
      exists (S f); simpl; rewrite Heval, Ez; exact Hf.
    + destruct (IHs1 env err st Hfail) as [f Hf].
      exists (S f); simpl; rewrite Heval, Ez; exact Hf.
  - unfold opt_loop_node in Hfail.
    destruct bound; [discriminate|].
    destruct (opt_expr cond); [destruct (N.eqb v 0) | ..]; discriminate.
  - inversion Hfail; subst.
    exists 1%nat; reflexivity.
Qed.

(* Theorem 7: Interprocedural backward simulation. *)
Theorem opt_stmt_preserves_semantics_backward : forall fuel env s st r,
  eval_stage0 fuel (opt_env env) (opt_stmt s) st = Some r ->
  exists fuel', eval_stage0 fuel' env s st = Some r.
Proof.
  induction fuel as [|f IH]; intros env s;
    [ intros st r Hev; destruct (opt_stmt s); simpl in Hev; discriminate
    | ].
  induction s; intros st r Hev;
    try (exists (S f); simpl; exact Hev).
  - (* IRValAssign *)
    cbn [opt_stmt eval_stage0] in Hev.
    exists (S f); simpl; rewrite <- (opt_expr_preserves_eval (st_regs st) e); exact Hev.
  - (* IRRead *)
    cbn [opt_stmt eval_stage0] in Hev.
    exists (S f); simpl; rewrite <- (opt_expr_preserves_eval (st_regs st) idx); exact Hev.
  - (* IRWrite *)
    cbn [opt_stmt eval_stage0] in Hev.
    exists (S f); simpl.
    rewrite <- (opt_expr_preserves_eval (st_regs st) idx).
    rewrite <- (opt_expr_preserves_eval (st_regs st) val).
    exact Hev.
  - (* IRCap *)
    cbn [opt_stmt eval_stage0] in Hev.
    exists (S f); simpl; destruct (st_regs st src); [exact Hev | rewrite <- opt_cap_op_preserves_eval; exact Hev].
  - (* IRSeq *)
    change (eval_stage0 (S f) (opt_env env) (opt_seq_node (opt_stmt s1) (opt_stmt s2)) st = Some r) in Hev.
    destruct (opt_seq_node_cases (opt_stmt s1) (opt_stmt s2))
      as [[Es1 Heq] | [[err [Es1 Heq]] | [[Es2 Heq] | Heq]]]; rewrite Heq in Hev.
    + destruct (opt_stmt_is_nop_backward env s1 st Es1) as [f1 Hf1].
      destruct (IHs2 st r Hev) as [f2 Hf2].
      exists (S (Nat.max f1 f2)); simpl.
      rewrite (eval_stage0_fuel_mono f1 (Nat.max f1 f2) env s1 st (ResOk st) (Nat.le_max_l f1 f2) Hf1).
      exact (eval_stage0_fuel_mono f2 (Nat.max f1 f2) env s2 st r (Nat.le_max_r f1 f2) Hf2).
    + simpl in Hev; inversion Hev; subst.
      destruct (opt_stmt_is_fail_backward env s1 err st Es1) as [f1 Hf1].
      exists (S f1); simpl; rewrite Hf1; reflexivity.
    + destruct (IHs1 st r Hev) as [f1 Hf1].
      destruct r as [st1 | st1 err1 | st1 code1].
      * destruct (opt_stmt_is_nop_backward env s2 st1 Es2) as [f2 Hf2].
        exists (S (Nat.max f1 f2)); simpl.
        rewrite (eval_stage0_fuel_mono f1 (Nat.max f1 f2) env s1 st (ResOk st1) (Nat.le_max_l f1 f2) Hf1).
        exact (eval_stage0_fuel_mono f2 (Nat.max f1 f2) env s2 st1 (ResOk st1) (Nat.le_max_r f1 f2) Hf2).
      * exists (S f1); simpl; rewrite Hf1; reflexivity.
      * exists (S f1); simpl; rewrite Hf1; reflexivity.
    + cbn [eval_stage0] in Hev.
      destruct (eval_stage0 f (opt_env env) (opt_stmt s1) st) as [r1|] eqn:E1; [|discriminate].
      destruct (IH env s1 st r1 E1) as [f1 Hf1].
      destruct r1 as [st1 | st1 err1 | st1 code1].
      * destruct (IH env s2 st1 r Hev) as [f2 Hf2].
        exists (S (Nat.max f1 f2)); simpl.
        rewrite (eval_stage0_fuel_mono f1 (Nat.max f1 f2) env s1 st (ResOk st1) (Nat.le_max_l f1 f2) Hf1).
        exact (eval_stage0_fuel_mono f2 (Nat.max f1 f2) env s2 st1 r (Nat.le_max_r f1 f2) Hf2).
      * inversion Hev; subst; exists (S f1); simpl; rewrite Hf1; reflexivity.
      * inversion Hev; subst; exists (S f1); simpl; rewrite Hf1; reflexivity.
  - (* IRBranch *)
    change (eval_stage0 (S f) (opt_env env) (opt_branch_node (opt_expr cond) (opt_stmt s1) (opt_stmt s2)) st = Some r) in Hev.
    destruct (opt_branch_node_cases (opt_expr cond) (opt_stmt s1) (opt_stmt s2))
      as [[n [Ec Heq]] | Heq]; rewrite Heq in Hev.
    + assert (Heval : eval_expr (st_regs st) cond = Some n) by
        (rewrite <- opt_expr_preserves_eval, Ec; reflexivity).
      destruct (N.eqb n 0) eqn:Ez;
        [ destruct (IHs2 st r Hev) as [f' Hf']
        | destruct (IHs1 st r Hev) as [f' Hf'] ];
        exists (S f'); simpl; rewrite Heval, Ez; exact Hf'.
    + cbn [eval_stage0] in Hev; rewrite opt_expr_preserves_eval in Hev.
      destruct (eval_expr (st_regs st) cond) as [n|] eqn:Econd.
      * destruct (N.eqb n 0) eqn:Ez;
          [ destruct (IH env s2 st r Hev) as [f' Hf']
          | destruct (IH env s1 st r Hev) as [f' Hf'] ];
          exists (S f'); simpl; rewrite Econd, Ez; exact Hf'.
      * inversion Hev; subst; exists 1%nat; simpl; rewrite Econd; reflexivity.
  - (* IRLoop *)
    change (eval_stage0 (S f) (opt_env env) (opt_loop_node bound (opt_expr cond) (opt_stmt s)) st = Some r) in Hev.
    destruct (opt_loop_node_cases bound (opt_expr cond) (opt_stmt s))
      as [[Hb Heq] | [[b' [Hb [Ec Heq]]] | Heq]]; rewrite Heq in Hev.
    + subst bound; simpl in Hev; inversion Hev; subst; exists 1%nat; reflexivity.
    + subst bound; simpl in Hev; inversion Hev; subst.
      assert (Heval : eval_expr (st_regs st) cond = Some 0) by
        (rewrite <- opt_expr_preserves_eval, Ec; reflexivity).
      exists 1%nat; simpl; rewrite Heval; reflexivity.
    + destruct bound as [|b']; [simpl in Hev; inversion Hev; subst; exists 1%nat; reflexivity|].
      cbn [eval_stage0] in Hev; rewrite opt_expr_preserves_eval in Hev.
      destruct (eval_expr (st_regs st) cond) as [n|] eqn:Econd.
      * destruct (N.eqb n 0) eqn:Ez.
        -- inversion Hev; subst; exists 1%nat; simpl; rewrite Econd, Ez; reflexivity.
        -- destruct (eval_stage0 f (opt_env env) (opt_stmt s) st) as [r1|] eqn:E1; [|discriminate].
           destruct (IH env s st r1 E1) as [f1 Hf1].
           destruct r1 as [st1 | st1 err1 | st1 code1].
           ++ assert (Hev_tail : eval_stage0 f (opt_env env) (opt_stmt (IRLoop b' cond s)) st1 = Some r).
              { simpl.
                destruct (opt_loop_node_cases b' (opt_expr cond) (opt_stmt s))
                  as [[Hb' Heq'] | [[b'' [Hb' [Ec' Heq']]] | Heq']]; rewrite Heq'.
                - subst b'; destruct f; [simpl in Hev; discriminate | exact Hev].
                - subst b'; rewrite <- opt_expr_preserves_eval in Econd; rewrite Ec' in Econd.
                  simpl in Econd; inversion Econd; subst n; discriminate.
                - exact Hev. }
              destruct (IH env (IRLoop b' cond s) st1 r Hev_tail) as [f2 Hf2].
              exists (S (Nat.max f1 f2)); simpl; rewrite Econd, Ez.
              rewrite (eval_stage0_fuel_mono f1 (Nat.max f1 f2) env s st (ResOk st1) (Nat.le_max_l f1 f2) Hf1).
              exact (eval_stage0_fuel_mono f2 (Nat.max f1 f2) env (IRLoop b' cond s) st1 r (Nat.le_max_r f1 f2) Hf2).
           ++ inversion Hev; subst; exists (S f1); simpl; rewrite Econd, Ez, Hf1; reflexivity.
           ++ inversion Hev; subst; exists (S f1); simpl; rewrite Econd, Ez, Hf1; reflexivity.
      * inversion Hev; subst; exists 1%nat; simpl; rewrite Econd; reflexivity.
  - (* IRFrame *)
    cbn [opt_stmt eval_stage0] in Hev.
    destruct (eval_stage0 f (opt_env env) (opt_stmt s) _) as [r1|] eqn:E1; [|discriminate].
    destruct (IH env s _ r1 E1) as [f1 Hf1].
    exists (S f1); simpl; rewrite Hf1; exact Hev.
  - (* IRCall *)
    simpl in Hev.
    unfold opt_env at 1 in Hev.
    destruct (env callee) as [[c_slots c_body] c_ret_reg] eqn:Hcal.
    destruct (eval_stage0 f (opt_env env) (opt_stmt c_body)
                {| st_mem := st_mem st;
                   st_regs := init_callee_regs_list arg_regs (st_regs st) 0;
                   st_slots := init_frame_slots c_slots;
                   st_loans := fun _ : nat => false |}) as [r1|] eqn:E1; [|discriminate].
    destruct (IH env c_body _ r1 E1) as [f1 Hf1].
    exists (S f1); simpl; rewrite Hcal, Hf1; exact Hev.
Qed.

(* ================================================================= *)
(* Part 6: Loan Preservation & Capability-Fold Refusal Witness       *)
(* ================================================================= *)

(* Theorem 8: Optimized statements preserve loan invariants across every exit,
   and folding (x * 0 -> 0) is strictly unsound when x holds a capability. *)
Theorem opt_stmt_preserves_loans_and_refuses_cap_fold :
  (forall fuel env s target active norm st res,
    loans_match active (st_loans st) ->
    check_stmt_loans target active s = Some norm ->
    eval_stage0 fuel (opt_env env) (opt_stmt s) st = Some res ->
    match res with
    | ResOk st' => exists out, norm = Some out /\ loans_match out (st_loans st')
    | ResErrExit st' _ => loans_match target (st_loans st')
    | ResTrap _ _ => True
    end) /\
  (exists regs c,
    regs 0%nat = VCap c /\
    eval_expr regs (EBin BMul (EVar 0%nat) (EConst 0)) = None /\
    eval_expr regs (EConst 0) = Some 0).
Proof.
  split.
  - intros fuel env s target active norm st res Hm Hchk Hev.
    destruct (opt_stmt_preserves_semantics_backward fuel env s st res Hev) as [fuel' Hf'].
    eapply check_stmt_loans_sound; eassumption.
  - exists (fun _ => VCap (mkCapVal true 0%nat 8%nat 0%nat true true)).
    exists (mkCapVal true 0%nat 8%nat 0%nat true true).
    repeat split; reflexivity.
Qed.

(* A translation can leave a rewrite unapplied, for example the final nop
   of a projected list. Relate both sides through a common optimized term.
   The environments need only agree pointwise after optimization. *)
Lemma same_calls fuel (left right : FuncEnv) :
  (forall id, left id = right id) ->
  forall s st, eval_stage0 fuel left s st = eval_stage0 fuel right s st.
Proof.
  intro calls. induction fuel as [|f IH]; intros s st; [reflexivity|].
  destruct s; cbn [eval_stage0]; try reflexivity.
  - rewrite IH. destruct (eval_stage0 f right s1 st) as [[st'| |]|]; auto.
  - destruct (eval_expr _ _) as [n|]; [destruct (N.eqb n 0)|]; auto.
  - destruct bound; [reflexivity|].
    destruct (eval_expr _ _) as [n|]; [|reflexivity].
    destruct (N.eqb n 0); [reflexivity|].
    rewrite IH. destruct (eval_stage0 f right s st) as [[st'| |]|]; auto.
  - now rewrite IH.
  - rewrite calls. destruct (right callee) as [[slots body] result]. now rewrite IH.
Qed.

Definition same_results (left : FuncEnv) (before : IRStmt) (right : FuncEnv) (after : IRStmt) :=
  forall st r,
    (exists fuel, eval_stage0 fuel left before st = Some r) <->
    (exists fuel, eval_stage0 fuel right after st = Some r).

Theorem validate_translation left before right after :
  (forall id, opt_env left id = opt_env right id) ->
  opt_stmt before = opt_stmt after ->
  same_results left before right after.
Proof.
  intros calls code st r. split; intros [fuel run].
  - apply (opt_stmt_preserves_semantics_backward fuel).
    rewrite <- (same_calls fuel _ _ calls), <- code.
    now apply opt_stmt_preserves_semantics_forward.
  - apply (opt_stmt_preserves_semantics_backward fuel).
    rewrite (same_calls fuel _ _ calls), code.
    now apply opt_stmt_preserves_semantics_forward.
Qed.

Definition checked_translation (before after : IRStmt) :=
  (forall env, same_results env before env after) /\
  no_proof_ghosts after = true /\ census_closed after = true /\
  wf_purecap_frame nil after = true /\ check_loan_exits after = true.

Theorem validate_statement before after :
  opt_stmt before = opt_stmt after ->
  no_proof_ghosts after = true ->
  census_closed after = true ->
  wf_purecap_frame nil after = true ->
  check_loan_exits after = true ->
  checked_translation before after.
Proof.
  intros code ghosts census frame loans. split.
  - intro env. apply validate_translation; auto.
  - repeat split; assumption.
Qed.

End NativeStage0Opt.
