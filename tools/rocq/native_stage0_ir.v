(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List NArith.NArith Lia.
Import ListNotations.

(* Minimal unoptimized Stage-0 explicit-memory capability IR for HoldFast.

   Formalizes:
   - The 9 closed emission rule families plus the RFUnknown census sentinel
   - Capability-tagged values (CapVal), explicit-memory byte store, and
     static purecap stack frame spill slots (SlotCap vs SlotInt)
   - Proof-annotation markers (IRProofGhost) and proof erasure (erase_ir_proofs)
   - Bounded step semantics (eval_stage0)
   - Purecap frame/spill validator (wf_purecap_frame)
   - Closed-family constructor census (census_closed)
   - 8 zero-axiom metatheory theorems (NATIVE_STAGE0_IR_THEOREMS)

   Contract owners:
   - [Route boundaries and closed emission family](../../docs/assurance/compiler-route-contract.md#route-boundaries-and-closed-emission-family)
   - [Native verified compiler and self-hosting](../../docs/extensions/unified-source-contract.md#native-verified-compiler-and-self-hosting)
*)
Module NativeStage0IR.

Open Scope N_scope.

(* ================================================================= *)
(* Part 1: Closed 9-Family Emission Grammar & Census                 *)
(* ================================================================= *)

Inductive RuleFamily : Type :=
| RFValue
| RFRead
| RFWrite
| RFCapability
| RFSequence
| RFBranch
| RFLoop
| RFFrame
| RFCall
| RFUnknown.

Definition rule_family_eqb (a b : RuleFamily) : bool :=
  match a, b with
  | RFValue, RFValue => true
  | RFRead, RFRead => true
  | RFWrite, RFWrite => true
  | RFCapability, RFCapability => true
  | RFSequence, RFSequence => true
  | RFBranch, RFBranch => true
  | RFLoop, RFLoop => true
  | RFFrame, RFFrame => true
  | RFCall, RFCall => true
  | RFUnknown, RFUnknown => true
  | _, _ => false
  end.

Definition is_closed_rule_family (rf : RuleFamily) : bool :=
  match rf with
  | RFUnknown => false
  | _ => true
  end.

(* ================================================================= *)
(* Part 2: Capability-Tagged Values, Spill Slots, and Expressions    *)
(* ================================================================= *)

Record CapVal : Type := mkCapVal {
  cap_tag : bool;
  cap_base : nat;
  cap_length : nat;
  cap_addr : nat;
  cap_perm_read : bool;
  cap_perm_write : bool;
}.

Inductive IRVal : Type :=
| VInt (v : N)
| VCap (c : CapVal).

Inductive SlotKind : Type :=
| SlotInt
| SlotCap.

Inductive CapOp : Type :=
| CapMove
| CapAttenuate (keep_r keep_w : bool)
| CapNarrow (off new_len : nat)
| CapAdvance (delta : nat)
| CapInvalidate.

Definition cap_authority_leq (c' c : CapVal) : Prop :=
  cap_tag c' = true ->
    cap_tag c = true /\
    (cap_perm_read c' = true -> cap_perm_read c = true) /\
    (cap_perm_write c' = true -> cap_perm_write c = true) /\
    (cap_base c <= cap_base c')%nat /\
    (cap_base c' + cap_length c' <= cap_base c + cap_length c)%nat.

Lemma cap_authority_leq_refl : forall c,
  cap_authority_leq c c.
Proof.
  intros c Htag.
  repeat split; [exact Htag | auto | auto | lia | lia].
Qed.

Lemma cap_authority_leq_trans : forall c1 c2 c3,
  cap_authority_leq c1 c2 ->
  cap_authority_leq c2 c3 ->
  cap_authority_leq c1 c3.
Proof.
  intros c1 c2 c3 H12 H23 Ht1.
  destruct (H12 Ht1) as [Ht2 [Hr12 [Hw12 [Hb12 Hl12]]]].
  destruct (H23 Ht2) as [Ht3 [Hr23 [Hw23 [Hb23 Hl23]]]].
  repeat split; [exact Ht3 | auto | auto | lia | lia].
Qed.

Definition eval_cap_op (op : CapOp) (c : CapVal) : option CapVal :=
  match op with
  | CapMove => Some c
  | CapAttenuate kr kw =>
      Some (mkCapVal (cap_tag c) (cap_base c) (cap_length c) (cap_addr c)
              (cap_perm_read c && kr) (cap_perm_write c && kw))
  | CapNarrow off new_len =>
      if cap_tag c && Nat.leb (off + new_len) (cap_length c)
      then Some (mkCapVal true (cap_base c + off)%nat new_len (cap_base c + off)%nat
                   (cap_perm_read c) (cap_perm_write c))
      else None
  | CapAdvance delta =>
      if cap_tag c && Nat.leb (cap_base c) (cap_addr c)
         && Nat.leb (cap_addr c + delta) (cap_base c + cap_length c)
      then Some (mkCapVal true (cap_base c) (cap_length c) (cap_addr c + delta)%nat
                   (cap_perm_read c) (cap_perm_write c))
      else None
  | CapInvalidate =>
      Some (mkCapVal false (cap_base c) (cap_length c) (cap_addr c) false false)
  end.

Lemma eval_cap_op_monotonic : forall op c c',
  eval_cap_op op c = Some c' ->
  cap_authority_leq c' c.
Proof.
  intros op c c' Hev.
  destruct op; simpl in Hev.
  - inversion Hev; subst. apply cap_authority_leq_refl.
  - inversion Hev; subst.
    intros Htag; simpl in *.
    repeat split; [exact Htag
      | intros Hr; apply andb_prop in Hr; exact (proj1 Hr)
      | intros Hw; apply andb_prop in Hw; exact (proj1 Hw)
      | lia | lia].
  - destruct (cap_tag c) eqn:Ht; [|discriminate].
    destruct (Nat.leb (off + new_len) (cap_length c)) eqn:Hle; [|discriminate].
    apply Nat.leb_le in Hle.
    inversion Hev; subst; clear Hev.
    intros _; simpl.
    repeat split; [exact Ht | auto | auto | lia | lia].
  - destruct (cap_tag c) eqn:Ht; [|discriminate].
    destruct (Nat.leb (cap_base c) (cap_addr c)) eqn:Hb; [|discriminate].
    destruct (Nat.leb (cap_addr c + delta) (cap_base c + cap_length c)) eqn:Hl; [|discriminate].
    apply Nat.leb_le in Hb; apply Nat.leb_le in Hl.
    inversion Hev; subst; clear Hev.
    intros _; simpl.
    repeat split; [exact Ht | auto | auto | lia | lia].
  - inversion Hev; subst.
    intros Htag; simpl in Htag; discriminate.
Qed.

Definition spill_slot_store (k : SlotKind) (v : IRVal) : IRVal :=
  match k, v with
  | SlotCap, VCap c => VCap c
  | SlotCap, VInt n => VInt n
  | SlotInt, VInt n => VInt n
  | SlotInt, VCap c => VInt (N.of_nat (cap_addr c))
  end.

Definition reload_slot_cap (k : SlotKind) (v : IRVal) : CapVal :=
  match k, v with
  | SlotCap, VCap c => c
  | _, VCap c => mkCapVal false (cap_base c) (cap_length c) (cap_addr c) false false
  | _, VInt n => mkCapVal false (N.to_nat n) 0%nat (N.to_nat n) false false
  end.

Inductive BinOp : Type :=
| BAdd | BSub | BMul | BEq | BLt | BLe | BAnd | BOr | BXor | BShiftLeft | BShiftRight.

Inductive UnOp : Type :=
| UNeg | UNot.

(* Expressions only compute scalar N values; they cannot construct tagged capabilities. *)
Inductive IRExpr : Type :=
| EConst (v : N)
| EVar (reg : nat)
| EUn (op : UnOp) (e : IRExpr)
| EBin (op : BinOp) (l r : IRExpr)
| ECapTag (reg : nat)
| ECapBase (reg : nat)
| ECapLen (reg : nat)
| ECapReadPerm (reg : nat)
| ECapWritePerm (reg : nat).

Definition bool_to_N (b : bool) : N := if b then 1 else 0.

Definition eval_unop (op : UnOp) (v : N) : N :=
  match op with
  | UNeg => v
  | UNot => if N.eqb v 0 then 1 else 0
  end.

Definition eval_binop (op : BinOp) (l r : N) : N :=
  match op with
  | BAdd => l + r
  | BSub => l - r
  | BMul => l * r
  | BEq => bool_to_N (N.eqb l r)
  | BLt => bool_to_N (N.ltb l r)
  | BLe => bool_to_N (N.leb l r)
  | BAnd => N.land l r
  | BOr => N.lor l r
  | BXor => N.lxor l r
  | BShiftLeft => N.shiftl l r
  | BShiftRight => N.shiftr l r
  end.

Fixpoint eval_expr (regs : nat -> IRVal) (e : IRExpr) : option N :=
  match e with
  | EConst v => Some v
  | EVar r =>
      match regs r with
      | VInt v => Some v
      | VCap _ => None
      end
  | EUn op e1 =>
      match eval_expr regs e1 with
      | Some v => Some (eval_unop op v)
      | None => None
      end
  | EBin op l r =>
      match eval_expr regs l, eval_expr regs r with
      | Some lv, Some rv => Some (eval_binop op lv rv)
      | _, _ => None
      end
  | ECapTag r =>
      match regs r with
      | VCap c => Some (bool_to_N (cap_tag c))
      | VInt _ => Some 0
      end
  | ECapBase r =>
      match regs r with
      | VCap c => Some (N.of_nat (cap_base c))
      | VInt _ => None
      end
  | ECapLen r =>
      match regs r with
      | VCap c => Some (N.of_nat (cap_length c))
      | VInt _ => None
      end
  | ECapReadPerm r =>
      match regs r with
      | VCap c => Some (bool_to_N (cap_tag c && cap_perm_read c))
      | VInt _ => Some 0
      end
  | ECapWritePerm r =>
      match regs r with
      | VCap c => Some (bool_to_N (cap_tag c && cap_perm_write c))
      | VInt _ => Some 0
      end
  end.

(* ================================================================= *)
(* Part 3: Stage-0 IR Statements, Proof Ghost Markers, & Erasure     *)
(* ================================================================= *)

Inductive IRProofGhost : Type :=
| GhostAssert (id : nat)
| GhostInvariant (id : nat)
| GhostDecreases (id : nat)
| GhostProofBlock (id : nat).

Inductive IRStmt : Type :=
| IRNop
| IRValAssign (dst : nat) (e : IRExpr)
| IRRead (dst : nat) (cap_reg : nat) (idx : IRExpr)
| IRWrite (cap_reg : nat) (idx : IRExpr) (val : IRExpr)
| IRCap (dst : nat) (src : nat) (op : CapOp)
| IRSpillCap (slot : nat) (src : nat)
| IRReloadCap (dst : nat) (slot : nat)
| IRSpillInt (slot : nat) (src : nat)
| IRReloadInt (dst : nat) (slot : nat)
| IRSeq (s1 s2 : IRStmt)
| IRBranch (cond : IRExpr) (then_b else_b : IRStmt)
| IRLoop (bound : nat) (cond : IRExpr) (body : IRStmt)
| IRFrame (slot_kinds : list SlotKind) (body : IRStmt)
| IRCall (callee : nat) (arg_regs : list nat) (ret_dst : nat)
| IRLoanAcquire (loan_id : nat)
| IRLoanRestore (loan_id : nat)
| IRFailExit (err_code : N)
| IRProofGhostStmt (g : IRProofGhost)
| IRUnknownOp (opcode : nat).

Definition stmt_rule_family (s : IRStmt) : RuleFamily :=
  match s with
  | IRNop => RFSequence
  | IRValAssign _ _ => RFValue
  | IRRead _ _ _ => RFRead
  | IRWrite _ _ _ => RFWrite
  | IRCap _ _ _ => RFCapability
  | IRSpillCap _ _ => RFCapability
  | IRReloadCap _ _ => RFCapability
  | IRSpillInt _ _ => RFFrame
  | IRReloadInt _ _ => RFFrame
  | IRSeq _ _ => RFSequence
  | IRBranch _ _ _ => RFBranch
  | IRLoop _ _ _ => RFLoop
  | IRFrame _ _ => RFFrame
  | IRCall _ _ _ => RFCall
  | IRLoanAcquire _ => RFCapability
  | IRLoanRestore _ => RFCapability
  | IRFailExit _ => RFBranch
  | IRProofGhostStmt _ => RFSequence
  | IRUnknownOp _ => RFUnknown
  end.

Fixpoint erase_ir_proofs (s : IRStmt) : IRStmt :=
  match s with
  | IRSeq s1 s2 => IRSeq (erase_ir_proofs s1) (erase_ir_proofs s2)
  | IRBranch c s1 s2 => IRBranch c (erase_ir_proofs s1) (erase_ir_proofs s2)
  | IRLoop b c body => IRLoop b c (erase_ir_proofs body)
  | IRFrame sk body => IRFrame sk (erase_ir_proofs body)
  | IRProofGhostStmt _ => IRNop
  | _ => s
  end.

Fixpoint no_proof_ghosts (s : IRStmt) : bool :=
  match s with
  | IRSeq s1 s2 => no_proof_ghosts s1 && no_proof_ghosts s2
  | IRBranch _ s1 s2 => no_proof_ghosts s1 && no_proof_ghosts s2
  | IRLoop _ _ body => no_proof_ghosts body
  | IRFrame _ body => no_proof_ghosts body
  | IRProofGhostStmt _ => false
  | _ => true
  end.

Lemma erase_ir_proofs_removes_ghosts : forall s,
  no_proof_ghosts (erase_ir_proofs s) = true.
Proof.
  induction s; simpl; auto using andb_true_intro.
Qed.

Fixpoint census_closed (s : IRStmt) : bool :=
  is_closed_rule_family (stmt_rule_family s) &&
  match s with
  | IRSeq s1 s2 => census_closed s1 && census_closed s2
  | IRBranch _ s1 s2 => census_closed s1 && census_closed s2
  | IRLoop _ _ body => census_closed body
  | IRFrame _ body => census_closed body
  | _ => true
  end.

Fixpoint has_unknown_op (s : IRStmt) : bool :=
  match s with
  | IRUnknownOp _ => true
  | IRSeq s1 s2 => has_unknown_op s1 || has_unknown_op s2
  | IRBranch _ s1 s2 => has_unknown_op s1 || has_unknown_op s2
  | IRLoop _ _ body => has_unknown_op body
  | IRFrame _ body => has_unknown_op body
  | _ => false
  end.

(* ================================================================= *)
(* Part 4: Purecap Frame/Spill Validator & Loan-Restoration Checker  *)
(* ================================================================= *)

Definition slot_kind_eqb (a b : SlotKind) : bool :=
  match a, b with
  | SlotInt, SlotInt => true
  | SlotCap, SlotCap => true
  | _, _ => false
  end.

Definition check_slot_kind (slots : list SlotKind) (idx : nat) (expected : SlotKind) : bool :=
  match nth_error slots idx with
  | Some k => slot_kind_eqb k expected
  | None => false
  end.

Fixpoint wf_purecap_frame (slots : list SlotKind) (s : IRStmt) : bool :=
  match s with
  | IRSpillCap idx _ => check_slot_kind slots idx SlotCap
  | IRReloadCap _ idx => check_slot_kind slots idx SlotCap
  | IRSpillInt idx _ => check_slot_kind slots idx SlotInt
  | IRReloadInt _ idx => check_slot_kind slots idx SlotInt
  | IRSeq s1 s2 => wf_purecap_frame slots s1 && wf_purecap_frame slots s2
  | IRBranch _ s1 s2 => wf_purecap_frame slots s1 && wf_purecap_frame slots s2
  | IRLoop _ _ body => wf_purecap_frame slots body
  | IRFrame inner_slots body => wf_purecap_frame inner_slots body
  | IRUnknownOp _ => false
  | _ => true
  end.

Fixpoint in_nat_list (x : nat) (xs : list nat) : bool :=
  match xs with
  | [] => false
  | y :: ys => Nat.eqb x y || in_nat_list x ys
  end.

Fixpoint remove_nat (x : nat) (xs : list nat) : list nat :=
  match xs with
  | [] => []
  | y :: ys => if Nat.eqb x y then remove_nat x ys else y :: remove_nat x ys
  end.

Definition subset_nat (xs ys : list nat) : bool :=
  forallb (fun x => in_nat_list x ys) xs.

Definition nat_set_eqb (xs ys : list nat) : bool :=
  subset_nat xs ys && subset_nat ys xs.

Fixpoint check_stmt_loans (target active : list nat) (s : IRStmt)
  : option (option (list nat)) :=
  match s with
  | IRNop | IRProofGhostStmt _ | IRValAssign _ _
  | IRRead _ _ _ | IRWrite _ _ _ | IRCap _ _ _
  | IRSpillCap _ _ | IRReloadCap _ _ | IRSpillInt _ _ | IRReloadInt _ _
  | IRCall _ _ _ =>
      Some (Some active)
  | IRLoanAcquire id =>
      if in_nat_list id active then None else Some (Some (id :: active))
  | IRLoanRestore id =>
      if in_nat_list id active then Some (Some (remove_nat id active)) else None
  | IRFailExit _ =>
      if nat_set_eqb active target then Some None else None
  | IRSeq s1 s2 =>
      match check_stmt_loans target active s1 with
      | None => None
      | Some None => Some None
      | Some (Some mid) => check_stmt_loans target mid s2
      end
  | IRBranch _ s1 s2 =>
      match check_stmt_loans target active s1, check_stmt_loans target active s2 with
      | Some None, Some None => Some None
      | Some (Some a1), Some None => Some (Some a1)
      | Some None, Some (Some a2) => Some (Some a2)
      | Some (Some a1), Some (Some a2) =>
          if nat_set_eqb a1 a2 then Some (Some a1) else None
      | _, _ => None
      end
  | IRLoop _ _ body =>
      match check_stmt_loans target active body with
      | None => None
      | Some None => Some (Some active)
      | Some (Some a_out) =>
          if nat_set_eqb a_out active then Some (Some active) else None
      end
  | IRFrame _ body =>
      check_stmt_loans target active body
  | IRUnknownOp _ =>
      None
  end.

(* A sequence can carry loans across a branch. At an exit boundary,
   also check its normal continuation against the required loan set.
   [Loan exits](../../docs/language/core-design.md#loans-and-control-flow) *)
Definition check_loan_exits (target active : list nat) (s : IRStmt) : bool :=
  match check_stmt_loans target active s with
  | Some (Some out) => nat_set_eqb out target
  | Some None => true
  | None => false
  end.

(* ================================================================= *)
(* Part 5: Machine State and Bounded Step Semantics (eval_stage0)    *)
(* ================================================================= *)

Record Stage0State : Type := mkState {
  st_mem : nat -> N;
  st_regs : nat -> IRVal;
  st_slots : nat -> (SlotKind * IRVal);
  st_loans : nat -> bool;
}.

Inductive StepRes : Type :=
| ResOk (st : Stage0State)
| ResErrExit (st : Stage0State) (err : N)
| ResTrap (st : Stage0State) (code : N).

Definition res_state (r : StepRes) : Stage0State :=
  match r with
  | ResOk st => st
  | ResErrExit st _ => st
  | ResTrap st _ => st
  end.

Definition FuncEnv := nat -> (list SlotKind * IRStmt * nat).

Definition upd_mem (m : nat -> N) (addr : nat) (v : N) : nat -> N :=
  fun k => if Nat.eqb k addr then v else m k.

Definition upd_reg (regs : nat -> IRVal) (r : nat) (v : IRVal) : nat -> IRVal :=
  fun k => if Nat.eqb k r then v else regs k.

Definition upd_slot (slots : nat -> (SlotKind * IRVal)) (idx : nat) (sk : SlotKind) (v : IRVal)
  : nat -> (SlotKind * IRVal) :=
  fun k => if Nat.eqb k idx then (sk, v) else slots k.

Definition upd_loan (loans : nat -> bool) (id : nat) (b : bool) : nat -> bool :=
  fun k => if Nat.eqb k id then b else loans k.

Fixpoint init_callee_regs_list (args : list nat) (caller_regs : nat -> IRVal) (idx : nat)
  : nat -> IRVal :=
  match args with
  | [] => fun _ => VInt 0
  | r :: rs =>
      let rest := init_callee_regs_list rs caller_regs (S idx) in
      fun k => if Nat.eqb k idx then caller_regs r else rest k
  end.

Definition init_frame_slots (sks : list SlotKind) : nat -> (SlotKind * IRVal) :=
  fun k => (nth k sks SlotInt, VInt 0).

Definition with_slots (st : Stage0State) (slots : nat -> (SlotKind * IRVal)) : Stage0State :=
  mkState (st_mem st) (st_regs st) slots (st_loans st).

Fixpoint eval_stage0 (fuel : nat) (env : FuncEnv) (s : IRStmt) (st : Stage0State)
  {struct fuel} : option StepRes :=
  match fuel with
  | O => None
  | S fuel' =>
      match s with
      | IRNop | IRProofGhostStmt _ =>
          Some (ResOk st)
      | IRValAssign dst e =>
          match eval_expr (st_regs st) e with
          | Some v =>
              Some (ResOk (mkState (st_mem st) (upd_reg (st_regs st) dst (VInt v))
                             (st_slots st) (st_loans st)))
          | None => Some (ResTrap st 1)
          end
      | IRRead dst cap_reg idx =>
          match eval_expr (st_regs st) idx, st_regs st cap_reg with
          | Some n, VCap c =>
              let addr := (cap_addr c + N.to_nat n)%nat in
              if cap_tag c && cap_perm_read c
                 && Nat.leb (cap_base c) addr
                 && Nat.ltb addr (cap_base c + cap_length c)
              then Some (ResOk (mkState (st_mem st)
                                  (upd_reg (st_regs st) dst (VInt (st_mem st addr)))
                                  (st_slots st) (st_loans st)))
              else Some (ResTrap st 2)
          | _, _ => Some (ResTrap st 2)
          end
      | IRWrite cap_reg idx val =>
          match eval_expr (st_regs st) idx, eval_expr (st_regs st) val, st_regs st cap_reg with
          | Some n, Some v, VCap c =>
              let addr := (cap_addr c + N.to_nat n)%nat in
              if cap_tag c && cap_perm_write c
                 && Nat.leb (cap_base c) addr
                 && Nat.ltb addr (cap_base c + cap_length c)
              then Some (ResOk (mkState (upd_mem (st_mem st) addr v)
                                  (st_regs st) (st_slots st) (st_loans st)))
              else Some (ResTrap st 3)
          | _, _, _ => Some (ResTrap st 3)
          end
      | IRCap dst src op =>
          match st_regs st src with
          | VCap c =>
              match eval_cap_op op c with
              | Some c' =>
                  Some (ResOk (mkState (st_mem st) (upd_reg (st_regs st) dst (VCap c'))
                                 (st_slots st) (st_loans st)))
              | None => Some (ResTrap st 4)
              end
          | VInt _ => Some (ResTrap st 4)
          end
      | IRSpillCap idx src =>
          let '(sk, _) := st_slots st idx in
          match sk with
          | SlotCap =>
              let v := spill_slot_store SlotCap (st_regs st src) in
              Some (ResOk (mkState (st_mem st) (st_regs st)
                             (upd_slot (st_slots st) idx SlotCap v) (st_loans st)))
          | SlotInt =>
              Some (ResTrap st 5)
          end
      | IRReloadCap dst idx =>
          let '(sk, v) := st_slots st idx in
          match sk with
          | SlotCap =>
              let c := reload_slot_cap SlotCap v in
              Some (ResOk (mkState (st_mem st) (upd_reg (st_regs st) dst (VCap c))
                             (st_slots st) (st_loans st)))
          | SlotInt =>
              Some (ResTrap st 5)
          end
      | IRSpillInt idx src =>
          let '(sk, _) := st_slots st idx in
          match sk, st_regs st src with
          | SlotInt, VInt n =>
              Some (ResOk (mkState (st_mem st) (st_regs st)
                             (upd_slot (st_slots st) idx SlotInt (VInt n)) (st_loans st)))
          | _, _ => Some (ResTrap st 6)
          end
      | IRReloadInt dst idx =>
          let '(sk, v) := st_slots st idx in
          match sk, v with
          | SlotInt, VInt n =>
              Some (ResOk (mkState (st_mem st) (upd_reg (st_regs st) dst (VInt n))
                             (st_slots st) (st_loans st)))
          | _, _ =>
              Some (ResTrap st 6)
          end
      | IRSeq s1 s2 =>
          match eval_stage0 fuel' env s1 st with
          | None => None
          | Some (ResOk st1) => eval_stage0 fuel' env s2 st1
          | Some (ResErrExit st1 err) => Some (ResErrExit st1 err)
          | Some (ResTrap st1 code) => Some (ResTrap st1 code)
          end
      | IRBranch cond b1 b2 =>
          match eval_expr (st_regs st) cond with
          | Some n =>
              if N.eqb n 0
              then eval_stage0 fuel' env b2 st
              else eval_stage0 fuel' env b1 st
          | None => Some (ResTrap st 7)
          end
      | IRLoop bound cond body =>
          match bound with
          | O => Some (ResOk st)
          | S bound' =>
              match eval_expr (st_regs st) cond with
              | Some n =>
                  if N.eqb n 0
                  then Some (ResOk st)
                  else
                    match eval_stage0 fuel' env body st with
                    | None => None
                    | Some (ResOk st1) => eval_stage0 fuel' env (IRLoop bound' cond body) st1
                    | Some (ResErrExit st1 err) => Some (ResErrExit st1 err)
                    | Some (ResTrap st1 code) => Some (ResTrap st1 code)
                    end
              | None => Some (ResTrap st 8)
              end
          end
      | IRFrame sks body =>
          let fr_st := mkState (st_mem st) (st_regs st) (init_frame_slots sks) (st_loans st) in
          match eval_stage0 fuel' env body fr_st with
          | None => None
          | Some (ResOk st1) => Some (ResOk (with_slots st1 (st_slots st)))
          | Some (ResErrExit st1 err) => Some (ResErrExit (with_slots st1 (st_slots st)) err)
          | Some (ResTrap st1 code) => Some (ResTrap (with_slots st1 (st_slots st)) code)
          end
      | IRCall callee arg_regs ret_dst =>
          let '(c_slots, c_body, c_ret_reg) := env callee in
          let c_st := mkState (st_mem st)
                        (init_callee_regs_list arg_regs (st_regs st) 0)
                        (init_frame_slots c_slots)
                        (fun _ => false) in
          match eval_stage0 fuel' env c_body c_st with
          | None => None
          | Some (ResOk st1) =>
              Some (ResOk (mkState (st_mem st1)
                             (upd_reg (st_regs st) ret_dst (st_regs st1 c_ret_reg))
                             (st_slots st) (st_loans st)))
          | Some (ResErrExit st1 err) =>
              Some (ResOk (mkState (st_mem st1)
                             (upd_reg (st_regs st) ret_dst (VInt err))
                             (st_slots st) (st_loans st)))
          | Some (ResTrap st1 code) =>
              Some (ResTrap (mkState (st_mem st1) (st_regs st) (st_slots st) (st_loans st)) code)
          end
      | IRLoanAcquire id =>
          Some (ResOk (mkState (st_mem st) (st_regs st) (st_slots st)
                         (upd_loan (st_loans st) id true)))
      | IRLoanRestore id =>
          Some (ResOk (mkState (st_mem st) (st_regs st) (st_slots st)
                         (upd_loan (st_loans st) id false)))
      | IRFailExit err =>
          Some (ResErrExit st err)
      | IRUnknownOp _ =>
          Some (ResTrap st 99)
      end
  end.

Lemma eval_stage0_fuel_mono : forall fuel1 fuel2 env s st res,
  (fuel1 <= fuel2)%nat ->
  eval_stage0 fuel1 env s st = Some res ->
  eval_stage0 fuel2 env s st = Some res.
Proof.
  induction fuel1 as [|f1 IH]; intros fuel2 env s st res Hle Hev.
  - simpl in Hev; discriminate.
  - destruct fuel2 as [|f2]; [lia|].
    assert (Hf : (f1 <= f2)%nat) by lia.
    destruct s; simpl in Hev; simpl;
      try (exact Hev).
    + (* IRSeq *)
      destruct (eval_stage0 f1 env s1 st) as [r1|] eqn:E1; [|discriminate].
      rewrite (IH f2 env s1 st r1 Hf E1).
      destruct r1; try exact Hev.
      apply IH; assumption.
    + (* IRBranch *)
      destruct (eval_expr (st_regs st) cond) as [n|]; [|exact Hev].
      destruct (N.eqb n 0); apply IH; assumption.
    + (* IRLoop *)
      destruct bound as [|b']; [exact Hev|].
      destruct (eval_expr (st_regs st) cond) as [n|]; [|exact Hev].
      destruct (N.eqb n 0); [exact Hev|].
      destruct (eval_stage0 f1 env s st) as [r1|] eqn:E1; [|discriminate].
      rewrite (IH f2 env s st r1 Hf E1).
      destruct r1; try exact Hev.
      apply IH; assumption.
    + (* IRFrame *)
      destruct (eval_stage0 f1 env s (mkState (st_mem st) (st_regs st) (init_frame_slots slot_kinds) (st_loans st)))
        as [r1|] eqn:E1; [|discriminate].
      rewrite (IH f2 env s _ r1 Hf E1).
      exact Hev.
    + (* IRCall *)
      destruct (env callee) as [[c_slots c_body] c_ret_reg].
      destruct (eval_stage0 f1 env c_body _) as [r1|] eqn:E1; [|discriminate].
      rewrite (IH f2 env c_body _ r1 Hf E1).
      exact Hev.
Qed.

(* ================================================================= *)
(* Part 6: Invariants and the 8 Zero-Axiom Theorems                  *)
(* ================================================================= *)

(* Theorem 1: Proof erasure removes all ghost nodes and preserves semantics. *)
Theorem stage0_erasure_preserves_semantics : forall fuel env s st,
  no_proof_ghosts (erase_ir_proofs s) = true /\
  eval_stage0 fuel env (erase_ir_proofs s) st = eval_stage0 fuel env s st.
Proof.
  intros fuel env s st. split.
  - apply erase_ir_proofs_removes_ghosts.
  - revert env s st.
    induction fuel as [|f IH]; intros env s st; [reflexivity|].
    destruct s; simpl; try reflexivity.
    + rewrite (IH env s1 st).
      destruct (eval_stage0 f env s1 st) as [[st1|st1 err|st1 code]|]; try reflexivity.
      apply IH.
    + destruct (eval_expr (st_regs st) cond) as [n|]; [|reflexivity].
      destruct (N.eqb n 0); apply IH.
    + destruct bound as [|b']; [reflexivity|].
      destruct (eval_expr (st_regs st) cond) as [n|]; [|reflexivity].
      destruct (N.eqb n 0); [reflexivity|].
      rewrite (IH env s st).
      destruct (eval_stage0 f env s st) as [[st1|st1 err|st1 code]|]; try reflexivity.
      exact (IH env (IRLoop b' cond s) st1).
    + rewrite (IH env s _). reflexivity.
Qed.

(* Disjoint-store framing invariant *)
Definition val_disjoint_from (k : nat) (v : IRVal) : Prop :=
  match v with
  | VInt _ => True
  | VCap c =>
      cap_tag c = true -> cap_perm_write c = true ->
      (k < cap_base c \/ cap_base c + cap_length c <= k)%nat
  end.

Definition state_caps_disjoint (k : nat) (st : Stage0State) : Prop :=
  (forall r, val_disjoint_from k (st_regs st r)) /\
  (forall idx, val_disjoint_from k (snd (st_slots st idx))).

Lemma val_disjoint_cap_op : forall k op c c',
  val_disjoint_from k (VCap c) ->
  eval_cap_op op c = Some c' ->
  val_disjoint_from k (VCap c').
Proof.
  intros k op c c' Hdisj Hev Ht' Hw'.
  pose proof (eval_cap_op_monotonic op c c' Hev Ht') as [Ht [_ [Hw [Hb Hl]]]].
  destruct (Hdisj Ht (Hw Hw')) as [Hlo | Hhi]; lia.
Qed.

Lemma val_disjoint_spill : forall k sk v,
  val_disjoint_from k v ->
  val_disjoint_from k (spill_slot_store sk v).
Proof.
  intros k sk v Hv.
  destruct sk, v; simpl; auto.
Qed.

Lemma val_disjoint_reload : forall k sk v,
  val_disjoint_from k v ->
  val_disjoint_from k (VCap (reload_slot_cap sk v)).
Proof.
  intros k sk v Hv.
  destruct sk, v; simpl; try assumption; intros Ht _; discriminate.
Qed.

Lemma state_caps_disjoint_init_callee : forall k args regs idx,
  (forall r, val_disjoint_from k (regs r)) ->
  forall r, val_disjoint_from k (init_callee_regs_list args regs idx r).
Proof.
  intros k args regs.
  induction args as [|a rest IH]; intros idx Hregs r; simpl.
  - exact I.
  - destruct (Nat.eqb r idx); [apply Hregs | apply IH; exact Hregs].
Qed.

Lemma stage0_disjoint_store_step : forall fuel env s st res k,
  state_caps_disjoint k st ->
  eval_stage0 fuel env s st = Some res ->
  state_caps_disjoint k (res_state res) /\
  st_mem (res_state res) k = st_mem st k.
Proof.
  induction fuel as [|f IH]; intros env s st res k Hdisj Hev; [simpl in Hev; discriminate|].
  destruct s; simpl in Hev.
  - (* IRNop *) inversion Hev; subst; simpl; auto.
  - (* IRValAssign *)
    destruct (eval_expr (st_regs st) e); inversion Hev; subst; simpl; split; auto.
    destruct Hdisj as [Hr Hs]; split; auto.
    intro r; simpl; unfold upd_reg, val_disjoint_from; destruct (Nat.eqb r dst); simpl; [exact I | apply Hr].
  - (* IRRead *)
    destruct (eval_expr (st_regs st) idx), (st_regs st cap_reg) eqn:Hreg;
      try (inversion Hev; subst; simpl; auto; fail).
    destruct (_ && _) eqn:Hchk; inversion Hev; subst; simpl; split; auto.
    destruct Hdisj as [Hr Hs]; split; auto.
    intro r; simpl; unfold upd_reg, val_disjoint_from; destruct (Nat.eqb r dst); simpl; [exact I | apply Hr].
  - (* IRWrite *)
    destruct (eval_expr (st_regs st) idx), (eval_expr (st_regs st) val), (st_regs st cap_reg) eqn:Hreg;
      try (inversion Hev; subst; simpl; auto; fail).
    destruct (cap_tag c && cap_perm_write c && Nat.leb (cap_base c) (cap_addr c + N.to_nat n)
              && Nat.ltb (cap_addr c + N.to_nat n) (cap_base c + cap_length c)) eqn:Hchk;
      inversion Hev; subst; simpl; split; auto.
    unfold upd_mem.
    apply andb_prop in Hchk; destruct Hchk as [Hchk1 Hlt].
    apply andb_prop in Hchk1; destruct Hchk1 as [Hchk2 Hle].
    apply andb_prop in Hchk2; destruct Hchk2 as [Ht Hw].
    apply Nat.leb_le in Hle; apply Nat.ltb_lt in Hlt.
    destruct Hdisj as [Hr _].
    pose proof (Hr cap_reg) as Hc. rewrite Hreg in Hc.
    destruct (Hc Ht Hw) as [Hlo | Hhi].
    + assert (Hneq : Nat.eqb k (cap_addr c + N.to_nat n) = false) by (apply Nat.eqb_neq; lia).
      rewrite Hneq; reflexivity.
    + assert (Hneq : Nat.eqb k (cap_addr c + N.to_nat n) = false) by (apply Nat.eqb_neq; lia).
      rewrite Hneq; reflexivity.
  - (* IRCap *)
    destruct (st_regs st src) eqn:Hsrc; [inversion Hev; subst; simpl; auto|].
    destruct (eval_cap_op op c) as [c'|] eqn:Hop; [|inversion Hev; subst; simpl; auto].
    inversion Hev; subst; simpl; split; auto.
    destruct Hdisj as [Hr Hs]; split; auto.
    intro r; simpl; unfold upd_reg; destruct (Nat.eqb r dst); [|apply Hr].
    eapply val_disjoint_cap_op; [|exact Hop].
    pose proof (Hr src) as Hc; rewrite Hsrc in Hc; exact Hc.
  - (* IRSpillCap *)
    destruct (st_slots st slot) as [sk v] eqn:Hsl.
    destruct sk; [inversion Hev; subst; simpl; auto|].
    inversion Hev; subst; simpl; split; auto.
    destruct Hdisj as [Hr Hs]; split; auto.
    intro i; simpl; unfold upd_slot; destruct (Nat.eqb i slot); simpl; [|apply Hs].
    pose proof (Hr src) as Hsrc; destruct (st_regs st src); simpl; auto.
  - (* IRReloadCap *)
    destruct (st_slots st slot) as [sk v] eqn:Hsl.
    destruct sk; [inversion Hev; subst; simpl; auto|].
    inversion Hev; subst; simpl; split; auto.
    destruct Hdisj as [Hr Hs]; split; auto.
    intro r; simpl; unfold upd_reg; destruct (Nat.eqb r dst); [|apply Hr].
    pose proof (Hs slot) as Hv; rewrite Hsl in Hv; simpl in Hv.
    destruct v; simpl; [intros Ht _; discriminate | exact Hv].
  - (* IRSpillInt *)
    destruct (st_slots st slot) as [sk v]; destruct sk, (st_regs st src);
      try (inversion Hev; subst; exact (conj Hdisj eq_refl); fail).
    inversion Hev; subst; simpl; split; auto.
    destruct Hdisj as [Hr Hs]; split; auto.
    intro i; simpl; unfold upd_slot; destruct (Nat.eqb i slot); simpl; [exact I | apply Hs].
  - (* IRReloadInt *)
    destruct (st_slots st slot) as [sk v] eqn:Hsl.
    destruct sk, v; try (inversion Hev; subst; simpl; auto; fail).
    inversion Hev; subst; simpl; split; auto.
    destruct Hdisj as [Hr Hs]; split; auto.
    intro r; simpl; unfold upd_reg, val_disjoint_from; destruct (Nat.eqb r dst); simpl; [exact I | apply Hr].
  - (* IRSeq *)
    destruct (eval_stage0 f env s1 st) as [r1|] eqn:E1; [|discriminate].
    destruct (IH env s1 st r1 k Hdisj E1) as [H1 Hm1].
    destruct r1 as [st1 | st1 err | st1 code]; try (inversion Hev; subst; simpl in *; split; auto; fail).
    destruct (IH env s2 st1 res k H1 Hev) as [H2 Hm2].
    simpl in Hm1, Hm2.
    split; [exact H2 | congruence].
  - (* IRBranch *)
    destruct (eval_expr (st_regs st) cond) as [n|]; [|inversion Hev; subst; simpl; auto].
    destruct (N.eqb n 0); eapply IH; eassumption.
  - (* IRLoop *)
    destruct bound as [|b']; [inversion Hev; subst; simpl; auto|].
    destruct (eval_expr (st_regs st) cond) as [n|]; [|inversion Hev; subst; simpl; auto].
    destruct (N.eqb n 0); [inversion Hev; subst; simpl; auto|].
    destruct (eval_stage0 f env s st) as [r1|] eqn:E1; [|discriminate].
    destruct (IH env s st r1 k Hdisj E1) as [H1 Hm1].
    destruct r1 as [st1 | st1 err | st1 code]; try (inversion Hev; subst; simpl in *; split; auto; fail).
    destruct (IH env (IRLoop b' cond s) st1 res k H1 Hev) as [H2 Hm2].
    simpl in Hm1, Hm2.
    split; [exact H2 | congruence].
  - (* IRFrame *)
    assert (Hfr : state_caps_disjoint k (mkState (st_mem st) (st_regs st) (init_frame_slots slot_kinds) (st_loans st))).
    { destruct Hdisj as [Hr _]; split; [exact Hr | intro idx; unfold init_frame_slots, val_disjoint_from; simpl; exact I]. }
    destruct (eval_stage0 f env s _ ) as [r1|] eqn:E1; [|discriminate].
    destruct (IH env s _ r1 k Hfr E1) as [[Hr1 _] Hm1].
    destruct r1 as [st1 | st1 err | st1 code]; inversion Hev; subst; simpl in *;
      repeat split; try exact Hr1; try exact (proj2 Hdisj); exact Hm1.
  - (* IRCall *)
    destruct (env callee) as [[c_slots c_body] c_ret_reg].
    assert (Hc : state_caps_disjoint k
      (mkState (st_mem st) (init_callee_regs_list arg_regs (st_regs st) 0)
         (init_frame_slots c_slots) (fun _ => false))).
    { split.
      - apply state_caps_disjoint_init_callee. exact (proj1 Hdisj).
      - intro idx; unfold init_frame_slots, val_disjoint_from; simpl; exact I. }
    destruct (eval_stage0 f env c_body _) as [r1|] eqn:E1; [|discriminate].
    destruct (IH env c_body _ r1 k Hc E1) as [[Hr1 _] Hm1].
    destruct r1 as [st1 | st1 err | st1 code]; inversion Hev; subst; simpl in *.
    + split; [|exact Hm1]. split; [|exact (proj2 Hdisj)].
      intro r; simpl; unfold upd_reg; destruct (Nat.eqb r ret_dst); [apply Hr1 | apply (proj1 Hdisj)].
    + split; [|exact Hm1]. split; [|exact (proj2 Hdisj)].
      intro r; simpl; unfold upd_reg, val_disjoint_from; destruct (Nat.eqb r ret_dst); simpl; [exact I | apply (proj1 Hdisj)].
    + split; [exact Hdisj | exact Hm1].
  - (* IRLoanAcquire *) inversion Hev; subst; simpl; auto.
  - (* IRLoanRestore *) inversion Hev; subst; simpl; auto.
  - (* IRFailExit *) inversion Hev; subst; simpl; auto.
  - (* IRProofGhostStmt *) inversion Hev; subst; simpl; auto.
  - (* IRUnknownOp *) inversion Hev; subst; simpl; auto.
Qed.

(* Theorem 2: Frame / disjoint-store preservation across arbitrary execution. *)
Theorem stage0_frame_preserves_disjoint_store : forall fuel env s st res k,
  state_caps_disjoint k st ->
  eval_stage0 fuel env s st = Some res ->
  st_mem (res_state res) k = st_mem st k.
Proof.
  intros fuel env s st res k Hdisj Hev.
  exact (proj2 (stage0_disjoint_store_step fuel env s st res k Hdisj Hev)).
Qed.

(* Capability provenance / no-forgery invariant *)
Definition val_bounded_by_roots (roots : list CapVal) (v : IRVal) : Prop :=
  match v with
  | VInt _ => True
  | VCap c => cap_tag c = true -> exists r, In r roots /\ cap_authority_leq c r
  end.

Definition state_caps_bounded (roots : list CapVal) (st : Stage0State) : Prop :=
  (forall r, val_bounded_by_roots roots (st_regs st r)) /\
  (forall idx, val_bounded_by_roots roots (snd (st_slots st idx))).

Lemma val_bounded_cap_op : forall roots op c c',
  val_bounded_by_roots roots (VCap c) ->
  eval_cap_op op c = Some c' ->
  val_bounded_by_roots roots (VCap c').
Proof.
  intros roots op c c' Hbnd Hev Ht'.
  pose proof (eval_cap_op_monotonic op c c' Hev) as Hleq.
  destruct (Hbnd (proj1 (Hleq Ht'))) as [root [Hin Hroot]].
  exists root; split; [exact Hin | eapply cap_authority_leq_trans; eassumption].
Qed.

Lemma val_bounded_spill : forall roots sk v,
  val_bounded_by_roots roots v ->
  val_bounded_by_roots roots (spill_slot_store sk v).
Proof.
  intros roots sk v Hv.
  destruct sk, v; simpl; auto.
Qed.

Lemma val_bounded_reload : forall roots sk v,
  val_bounded_by_roots roots v ->
  val_bounded_by_roots roots (VCap (reload_slot_cap sk v)).
Proof.
  intros roots sk v Hv.
  destruct sk, v; simpl; try assumption; intros Ht; discriminate.
Qed.

Lemma state_caps_bounded_init_callee : forall roots args regs idx,
  (forall r, val_bounded_by_roots roots (regs r)) ->
  forall r, val_bounded_by_roots roots (init_callee_regs_list args regs idx r).
Proof.
  intros roots args regs.
  induction args as [|a rest IH]; intros idx Hregs r; simpl.
  - exact I.
  - destruct (Nat.eqb r idx); [apply Hregs | apply IH; exact Hregs].
Qed.

(* Theorem 3: No capability forgery or outward bound widening from integers or ops. *)
Theorem stage0_capability_no_forgery : forall fuel env s st res roots,
  state_caps_bounded roots st ->
  eval_stage0 fuel env s st = Some res ->
  state_caps_bounded roots (res_state res).
Proof.
  induction fuel as [|f IH]; intros env s st res roots Hbd Hev; [simpl in Hev; discriminate|].
  destruct s; simpl in Hev.
  - inversion Hev; subst; exact Hbd.
  - destruct (eval_expr (st_regs st) e); inversion Hev; subst; simpl;
      destruct Hbd as [Hr Hs]; split; auto;
      intro r; simpl; unfold upd_reg, val_bounded_by_roots; destruct (Nat.eqb r dst); simpl; [exact I | apply Hr].
  - destruct (eval_expr (st_regs st) idx), (st_regs st cap_reg);
      try (inversion Hev; subst; exact Hbd; fail).
    destruct (_ && _); inversion Hev; subst; simpl;
      destruct Hbd as [Hr Hs]; split; auto;
      intro r; simpl; unfold upd_reg, val_bounded_by_roots; destruct (Nat.eqb r dst); simpl; [exact I | apply Hr].
  - destruct (eval_expr (st_regs st) idx), (eval_expr (st_regs st) val), (st_regs st cap_reg);
      try (inversion Hev; subst; exact Hbd; fail).
    destruct (_ && _); inversion Hev; subst; exact Hbd.
  - destruct (st_regs st src) eqn:Hsrc; [inversion Hev; subst; exact Hbd|].
    destruct (eval_cap_op op c) as [c'|] eqn:Hop; [|inversion Hev; subst; exact Hbd].
    inversion Hev; subst; simpl; destruct Hbd as [Hr Hs]; split; auto.
    intro r; simpl; unfold upd_reg; destruct (Nat.eqb r dst); [|apply Hr].
    eapply val_bounded_cap_op; [|exact Hop].
    pose proof (Hr src) as Hc; rewrite Hsrc in Hc; exact Hc.
  - destruct (st_slots st slot) as [sk v]; destruct sk; [inversion Hev; subst; exact Hbd|].
    inversion Hev; subst; simpl; destruct Hbd as [Hr Hs]; split; auto.
    intro i; simpl; unfold upd_slot; destruct (Nat.eqb i slot); simpl; [|apply Hs].
    pose proof (Hr src) as Hsrc; destruct (st_regs st src); simpl; auto.
  - destruct (st_slots st slot) as [sk v] eqn:Hsl; destruct sk; [inversion Hev; subst; exact Hbd|].
    inversion Hev; subst; simpl; destruct Hbd as [Hr Hs]; split; auto.
    intro r; simpl; unfold upd_reg; destruct (Nat.eqb r dst); [|apply Hr].
    pose proof (Hs slot) as Hv; rewrite Hsl in Hv; simpl in Hv.
    destruct v; simpl; [intro Ht; discriminate | exact Hv].
  - destruct (st_slots st slot) as [sk v]; destruct sk, (st_regs st src);
      try (inversion Hev; subst; exact Hbd; fail).
    inversion Hev; subst; simpl; destruct Hbd as [Hr Hs]; split; auto.
    intro i; simpl; unfold upd_slot; destruct (Nat.eqb i slot); simpl; [exact I | apply Hs].
  - destruct (st_slots st slot) as [sk v]; destruct sk, v;
      try (inversion Hev; subst; exact Hbd; fail).
    inversion Hev; subst; simpl; destruct Hbd as [Hr Hs]; split; auto.
    intro r; simpl; unfold upd_reg, val_bounded_by_roots; destruct (Nat.eqb r dst); simpl; [exact I | apply Hr].
  - destruct (eval_stage0 f env s1 st) as [r1|] eqn:E1; [|discriminate].
    pose proof (IH env s1 st r1 roots Hbd E1) as H1.
    destruct r1; try (inversion Hev; subst; exact H1; fail).
    eapply IH; eassumption.
  - destruct (eval_expr (st_regs st) cond) as [n|]; [|inversion Hev; subst; exact Hbd].
    destruct (N.eqb n 0); eapply IH; eassumption.
  - destruct bound as [|b']; [inversion Hev; subst; exact Hbd|].
    destruct (eval_expr (st_regs st) cond) as [n|]; [|inversion Hev; subst; exact Hbd].
    destruct (N.eqb n 0); [inversion Hev; subst; exact Hbd|].
    destruct (eval_stage0 f env s st) as [r1|] eqn:E1; [|discriminate].
    pose proof (IH env s st r1 roots Hbd E1) as H1.
    destruct r1; try (inversion Hev; subst; exact H1; fail).
    eapply IH; eassumption.
  - assert (Hfr : state_caps_bounded roots (mkState (st_mem st) (st_regs st) (init_frame_slots slot_kinds) (st_loans st))).
    { destruct Hbd as [Hr _]; split; [exact Hr | intro idx; unfold init_frame_slots, val_bounded_by_roots; simpl; exact I]. }
    destruct (eval_stage0 f env s _) as [r1|] eqn:E1; [|discriminate].
    pose proof (IH env s _ r1 roots Hfr E1) as [Hr1 _].
    destruct r1; inversion Hev; subst; simpl in *; split; try exact Hr1; exact (proj2 Hbd).
  - destruct (env callee) as [[c_slots c_body] c_ret_reg].
    assert (Hc : state_caps_bounded roots
      (mkState (st_mem st) (init_callee_regs_list arg_regs (st_regs st) 0)
         (init_frame_slots c_slots) (fun _ => false))).
    { split.
      - apply state_caps_bounded_init_callee. exact (proj1 Hbd).
      - intro idx; unfold init_frame_slots, val_bounded_by_roots; simpl; exact I. }
    destruct (eval_stage0 f env c_body _) as [r1|] eqn:E1; [|discriminate].
    pose proof (IH env c_body _ r1 roots Hc E1) as [Hr1 _].
    destruct r1; inversion Hev; subst; simpl in *.
    + split; [|exact (proj2 Hbd)].
      intro r; simpl; unfold upd_reg; destruct (Nat.eqb r ret_dst); [apply Hr1 | apply (proj1 Hbd)].
    + split; [|exact (proj2 Hbd)].
      intro r; simpl; unfold upd_reg, val_bounded_by_roots; destruct (Nat.eqb r ret_dst); simpl; [exact I | apply (proj1 Hbd)].
    + exact Hbd.
  - inversion Hev; subst; exact Hbd.
  - inversion Hev; subst; exact Hbd.
  - inversion Hev; subst; exact Hbd.
  - inversion Hev; subst; exact Hbd.
  - inversion Hev; subst; exact Hbd.
Qed.

(* If the body returns a result within body_fuel from every state, the
   bounded loop returns a result within the fuel calculated below. *)
Theorem stage0_loop_bounded_terminates : forall env bound cond body st body_fuel,
  (forall st0, exists r0, eval_stage0 body_fuel env body st0 = Some r0) ->
  exists res,
    eval_stage0 (S bound * S body_fuel)%nat env (IRLoop bound cond body) st = Some res.
Proof.
  intros env bound cond body st body_fuel Hbody.
  revert st.
  induction bound as [|b IH]; intro st.
  - simpl. eexists; reflexivity.
  - replace (S (S b) * S body_fuel)%nat
      with (S (body_fuel + S b * S body_fuel))%nat by lia.
    cbn [eval_stage0].
    destruct (eval_expr (st_regs st) cond) as [n|]; [|eexists; reflexivity].
    destruct (N.eqb n 0); [eexists; reflexivity|].
    destruct (Hbody st) as [r0 Hr0].
    assert (Hf1 : (body_fuel <= body_fuel + S b * S body_fuel)%nat) by lia.
    rewrite (eval_stage0_fuel_mono body_fuel _ env body st r0 Hf1 Hr0).
    destruct r0 as [st1 | st1 err | st1 code].
    + destruct (IH st1) as [res Hres].
      assert (Hf2 : (S b * S body_fuel <= body_fuel + S b * S body_fuel)%nat) by lia.
      rewrite (eval_stage0_fuel_mono (S b * S body_fuel) _ env (IRLoop b cond body) st1 res Hf2 Hres).
      exists res; reflexivity.
    + exists (ResErrExit st1 err); reflexivity.
    + exists (ResTrap st1 code); reflexivity.
Qed.

(* Loan-matching helpers for Theorem 5 *)
Definition loans_match (active : list nat) (loans : nat -> bool) : Prop :=
  forall id, loans id = in_nat_list id active.

Lemma in_nat_list_remove : forall id target_id xs,
  in_nat_list id (remove_nat target_id xs) =
  (negb (Nat.eqb id target_id) && in_nat_list id xs).
Proof.
  intros id target_id xs.
  induction xs as [|y ys IH]; simpl.
  - rewrite andb_false_r; reflexivity.
  - destruct (Nat.eqb target_id y) eqn:Hty.
    + apply Nat.eqb_eq in Hty; subst y.
      rewrite IH.
      destruct (Nat.eqb id target_id) eqn:Hit; simpl; reflexivity.
    + simpl. rewrite IH.
      destruct (Nat.eqb id y) eqn:Hiy; simpl.
      * apply Nat.eqb_eq in Hiy; subst y.
        rewrite Nat.eqb_sym, Hty; reflexivity.
      * reflexivity.
Qed.

Lemma subset_nat_in : forall xs ys x,
  subset_nat xs ys = true ->
  in_nat_list x xs = true ->
  in_nat_list x ys = true.
Proof.
  intros xs ys x Hsub Hin.
  unfold subset_nat in Hsub.
  rewrite forallb_forall in Hsub.
  induction xs as [|y ys' IH]; simpl in Hin; [discriminate|].
  apply orb_prop in Hin; destruct Hin as [Heq | Hin'].
  - apply Nat.eqb_eq in Heq; subst x.
    apply Hsub; simpl; left; reflexivity.
  - apply IH; [|exact Hin'].
    intros z Hz; apply Hsub; simpl; right; exact Hz.
Qed.

Lemma nat_set_eqb_equiv : forall xs ys,
  nat_set_eqb xs ys = true ->
  forall id, in_nat_list id xs = in_nat_list id ys.
Proof.
  intros xs ys Heq id.
  unfold nat_set_eqb in Heq.
  apply andb_prop in Heq; destruct Heq as [H12 H21].
  destruct (in_nat_list id xs) eqn:Hx.
  - symmetry; eapply subset_nat_in; eassumption.
  - destruct (in_nat_list id ys) eqn:Hy; [|reflexivity].
    pose proof (subset_nat_in ys xs id H21 Hy) as Habs.
    rewrite Hx in Habs; discriminate.
Qed.

Lemma check_stmt_loans_sound : forall fuel env target s active norm st res,
  loans_match active (st_loans st) ->
  check_stmt_loans target active s = Some norm ->
  eval_stage0 fuel env s st = Some res ->
  match res with
  | ResOk st' => exists out, norm = Some out /\ loans_match out (st_loans st')
  | ResErrExit st' _ => loans_match target (st_loans st')
  | ResTrap _ _ => True
  end.
Proof.
  induction fuel as [|f IH]; intros env target s active norm st res Hm Hchk Hev;
    [simpl in Hev; discriminate|].
  destruct s; simpl in Hchk, Hev.
  - inversion Hchk; inversion Hev; subst; eexists; split; eauto.
  - inversion Hchk; subst. destruct (eval_expr (st_regs st) e);
      inversion Hev; subst; simpl; eauto.
  - inversion Hchk; subst. destruct (eval_expr (st_regs st) idx), (st_regs st cap_reg);
      try (inversion Hev; subst; simpl; auto; fail).
    destruct (_ && _); inversion Hev; subst; simpl; eauto.
  - inversion Hchk; subst. destruct (eval_expr (st_regs st) idx), (eval_expr (st_regs st) val), (st_regs st cap_reg);
      try (inversion Hev; subst; simpl; auto; fail).
    destruct (_ && _); inversion Hev; subst; simpl; eauto.
  - inversion Hchk; subst. destruct (st_regs st src);
      [inversion Hev; subst; simpl; auto|].
    destruct (eval_cap_op op c); inversion Hev; subst; simpl; eauto.
  - inversion Hchk; subst. destruct (st_slots st slot) as [sk v]; destruct sk;
      inversion Hev; subst; simpl; eauto.
  - inversion Hchk; subst. destruct (st_slots st slot) as [sk v]; destruct sk;
      inversion Hev; subst; simpl; eauto.
  - inversion Hchk; subst. destruct (st_slots st slot) as [sk v]; destruct sk, (st_regs st src);
      inversion Hev; subst; simpl; eauto.
  - inversion Hchk; subst. destruct (st_slots st slot) as [sk v]; destruct sk, v;
      inversion Hev; subst; simpl; eauto.
  - (* IRSeq *)
    destruct (check_stmt_loans target active s1) as [n1|] eqn:C1; [|discriminate].
    destruct (eval_stage0 f env s1 st) as [r1|] eqn:E1; [|discriminate].
    pose proof (IH env target s1 active n1 st r1 Hm C1 E1) as Hr1.
    destruct r1 as [st1 | st1 err | st1 code].
    + destruct n1 as [mid|]; [|destruct Hr1 as [out [Habs _]]; discriminate].
      destruct Hr1 as [out [Heq Hm1]]. inversion Heq; subst out; clear Heq.
      eapply IH; eassumption.
    + inversion Hev; subst; exact Hr1.
    + inversion Hev; subst; exact I.
  - (* IRBranch *)
    destruct (eval_expr (st_regs st) cond) as [n|]; [|inversion Hev; subst; simpl; auto].
    destruct (check_stmt_loans target active s1) as [[a1|]|] eqn:C1;
      [| | discriminate].
    + destruct (check_stmt_loans target active s2) as [[a2|]|] eqn:C2;
        [| | discriminate].
      * destruct (nat_set_eqb a1 a2) eqn:Hset; [|discriminate].
        inversion Hchk; subst norm; clear Hchk.
        destruct (N.eqb n 0).
        -- pose proof (IH env target s2 active (Some a2) st res Hm C2 Hev) as Hr2.
           destruct res as [st' | st' err | st' code]; try assumption; try exact I.
           destruct Hr2 as [out [Heq Hm']]. inversion Heq; subst out.
           exists a1; split; [reflexivity|].
           intro id; rewrite (Hm' id); symmetry; apply nat_set_eqb_equiv; exact Hset.
        -- pose proof (IH env target s1 active (Some a1) st res Hm C1 Hev) as Hr1.
           destruct res as [st' | st' err | st' code]; try assumption; exact I.
      * inversion Hchk; subst norm; clear Hchk.
        destruct (N.eqb n 0).
        -- pose proof (IH env target s2 active None st res Hm C2 Hev) as Hr2.
           destruct res as [st' | st' err | st' code]; try assumption; try exact I.
           destruct Hr2 as [out [Habs _]]; discriminate.
        -- pose proof (IH env target s1 active (Some a1) st res Hm C1 Hev) as Hr1.
           destruct res as [st' | st' err | st' code]; try assumption; exact I.
    + destruct (check_stmt_loans target active s2) as [[a2|]|] eqn:C2;
        [| | discriminate].
      * inversion Hchk; subst norm; clear Hchk.
        destruct (N.eqb n 0).
        -- pose proof (IH env target s2 active (Some a2) st res Hm C2 Hev) as Hr2.
           destruct res as [st' | st' err | st' code]; try assumption; exact I.
        -- pose proof (IH env target s1 active None st res Hm C1 Hev) as Hr1.
           destruct res as [st' | st' err | st' code]; try assumption; try exact I.
           destruct Hr1 as [out [Habs _]]; discriminate.
      * inversion Hchk; subst norm; clear Hchk.
        destruct (N.eqb n 0).
        -- pose proof (IH env target s2 active None st res Hm C2 Hev) as Hr2.
           destruct res as [st' | st' err | st' code]; try assumption; exact I.
        -- pose proof (IH env target s1 active None st res Hm C1 Hev) as Hr1.
           destruct res as [st' | st' err | st' code]; try assumption; exact I.
  - (* IRLoop *)
    destruct (check_stmt_loans target active s) as [nb|] eqn:Cb; [|discriminate].
    destruct bound as [|b'].
    + inversion Hev; subst.
      destruct nb as [a_out|].
      * destruct (nat_set_eqb a_out active); inversion Hchk; subst; eauto.
      * inversion Hchk; subst; eauto.
    + destruct (eval_expr (st_regs st) cond) as [n|]; [|inversion Hev; subst; simpl; auto].
      destruct (N.eqb n 0).
      * inversion Hev; subst.
        destruct nb as [a_out|];
          [destruct (nat_set_eqb a_out active); inversion Hchk; subst; eauto | inversion Hchk; subst; eauto].
      * destruct (eval_stage0 f env s st) as [r1|] eqn:E1; [|discriminate].
        pose proof (IH env target s active nb st r1 Hm Cb E1) as Hr1.
        destruct r1 as [st1 | st1 err | st1 code]; try (inversion Hev; subst; exact Hr1; fail).
        destruct nb as [a_out|]; [|destruct Hr1 as [out [Habs _]]; discriminate].
        destruct Hr1 as [out [Heq Hm1]]; inversion Heq; subst out; clear Heq.
        destruct (nat_set_eqb a_out active) eqn:Hset; [|discriminate].
        assert (Hm1' : loans_match active (st_loans st1)).
        { intro id; rewrite (Hm1 id); apply nat_set_eqb_equiv; exact Hset. }
        assert (Hloop : check_stmt_loans target active (IRLoop b' cond s) = Some (Some active)).
        { simpl; rewrite Cb, Hset; reflexivity. }
        eapply IH; [exact Hm1' | | exact Hev].
        inversion Hchk; subst norm; exact Hloop.
  - (* IRFrame *)
    destruct (eval_stage0 f env s _) as [r1|] eqn:E1; [|discriminate].
    pose proof (IH env target s active norm (mkState (st_mem st) (st_regs st) (init_frame_slots slot_kinds) (st_loans st)) r1 Hm Hchk E1) as Hr1.
    destruct r1; inversion Hev; subst; simpl in *; exact Hr1.
  - (* IRCall *)
    inversion Hchk; subst. destruct (env callee) as [[c_slots c_body] c_ret_reg].
    destruct (eval_stage0 f env c_body _) as [r1|]; [|discriminate].
    destruct r1; inversion Hev; subst; simpl; [eauto | eauto | exact I].
  - (* IRLoanAcquire *)
    destruct (in_nat_list loan_id active) eqn:Hin; [discriminate|].
    inversion Hchk; inversion Hev; subst; simpl.
    exists (loan_id :: active); split; [reflexivity|].
    intro id; unfold upd_loan; simpl.
    destruct (Nat.eqb id loan_id) eqn:Hid.
    + simpl; reflexivity.
    + simpl; apply Hm.
  - (* IRLoanRestore *)
    destruct (in_nat_list loan_id active) eqn:Hin; [|discriminate].
    inversion Hchk; inversion Hev; subst; simpl.
    exists (remove_nat loan_id active); split; [reflexivity|].
    intro id; unfold upd_loan.
    rewrite in_nat_list_remove.
    destruct (Nat.eqb id loan_id) eqn:Hid; simpl; [reflexivity | apply Hm].
  - (* IRFailExit *)
    destruct (nat_set_eqb active target) eqn:Hset; [|discriminate].
    inversion Hchk; inversion Hev; subst; simpl.
    intro id; rewrite (Hm id); apply nat_set_eqb_equiv; exact Hset.
  - (* IRProofGhostStmt *) inversion Hchk; inversion Hev; subst; eauto.
  - (* IRUnknownOp *) discriminate.
Qed.

Lemma check_loan_exits_sound : forall fuel env target active s st res,
  loans_match active (st_loans st) ->
  check_loan_exits target active s = true ->
  eval_stage0 fuel env s st = Some res ->
  match res with
  | ResOk st' | ResErrExit st' _ => loans_match target (st_loans st')
  | ResTrap _ _ => True
  end.
Proof.
  intros fuel env target active s st res Hm Hchk Hev.
  unfold check_loan_exits in Hchk.
  destruct (check_stmt_loans target active s) as [norm|] eqn:Hnorm; [|discriminate].
  pose proof (check_stmt_loans_sound fuel env target s active norm st res Hm Hnorm Hev) as Hrun.
  destruct res; [|exact Hrun|exact I].
  destruct Hrun as [out [-> Hout]].
  intro id. rewrite (Hout id). now apply nat_set_eqb_equiv.
Qed.

(* Theorem 5: Every admitted branch restores loans on both ordinary and failure exits. *)
Theorem stage0_branch_restores_loans_every_exit : forall fuel env cond b1 b2 target active st res,
  loans_match active (st_loans st) ->
  check_loan_exits target active (IRBranch cond b1 b2) = true ->
  eval_stage0 fuel env (IRBranch cond b1 b2) st = Some res ->
  match res with
  | ResOk st' | ResErrExit st' _ => loans_match target (st_loans st')
  | ResTrap _ _ => True
  end.
Proof.
  intros fuel env cond b1 b2 target active st res Hm Hchk Hev.
  eapply check_loan_exits_sound; eassumption.
Qed.

Example stage0_branch_needs_restoration :
  let branch := IRBranch (EVar 0) (IRLoanAcquire 7) (IRLoanAcquire 7) in
  check_loan_exits [] [] branch = false /\
  check_loan_exits [] [] (IRSeq branch (IRLoanRestore 7)) = true /\
  check_loan_exits [] [] (IRBranch (EVar 0) (IRLoanAcquire 7) (IRFailExit 1)) = false /\
  check_loan_exits [] [7%nat] (IRBranch (EVar 0) (IRLoanRestore 7) (IRFailExit 1)) = false /\
  check_loan_exits [] [7%nat] (IRBranch (EVar 0) (IRLoanRestore 7)
    (IRSeq (IRLoanRestore 7) (IRFailExit 1))) = true.
Proof. repeat split; reflexivity. Qed.

(* Theorem 6: Closed-family census rejects RFUnknown / any unknown opcode. *)
Theorem stage0_census_rejects_unknown_op :
  (forall opcode, census_closed (IRUnknownOp opcode) = false) /\
  (forall s, has_unknown_op s = true -> census_closed s = false).
Proof.
  split.
  - intro opcode; reflexivity.
  - induction s; simpl; intro Hunk; try discriminate.
    + apply orb_prop in Hunk; destruct Hunk as [H1 | H2];
        [rewrite (IHs1 H1), andb_false_l | rewrite (IHs2 H2), andb_false_r];
        reflexivity.
    + apply orb_prop in Hunk; destruct Hunk as [H1 | H2];
        [rewrite (IHs1 H1), andb_false_l | rewrite (IHs2 H2), andb_false_r];
        reflexivity.
    + exact (IHs Hunk).
    + exact (IHs Hunk).
    + reflexivity.
Qed.

(* Theorem 7: Static call preserves caller stack frame slots, loans, and non-return registers. *)
Theorem stage0_call_preserves_caller_frame : forall fuel env callee args ret_dst st res,
  eval_stage0 fuel env (IRCall callee args ret_dst) st = Some res ->
  st_slots (res_state res) = st_slots st /\
  st_loans (res_state res) = st_loans st /\
  (forall r, r <> ret_dst -> st_regs (res_state res) r = st_regs st r).
Proof.
  intros fuel env callee args ret_dst st res Hev.
  destruct fuel as [|f]; [simpl in Hev; discriminate|].
  simpl in Hev.
  destruct (env callee) as [[c_slots c_body] c_ret_reg].
  destruct (eval_stage0 f env c_body _) as [r1|]; [|discriminate].
  destruct r1; inversion Hev; subst; simpl; repeat split; try reflexivity;
    intros r Hneq; unfold upd_reg;
    try (rewrite (proj2 (Nat.eqb_neq r ret_dst) Hneq)); reflexivity.
Qed.

(* Theorem 8: Spilling a capability to an integer slot breaks tag and is refused. *)
Theorem stage0_integer_spill_breaks_tag_refused :
  (forall slots idx src dst,
    nth_error slots idx = Some SlotInt ->
    wf_purecap_frame slots (IRSpillCap idx src) = false /\
    wf_purecap_frame slots (IRReloadCap dst idx) = false) /\
  (forall c,
    cap_tag (reload_slot_cap SlotInt (spill_slot_store SlotInt (VCap c))) = false) /\
  (forall fuel env st idx src c,
    st_regs st src = VCap c ->
    eval_stage0 (S fuel) env (IRSpillInt idx src) st = Some (ResTrap st 6)).
Proof.
  split.
  - intros slots idx src dst Hnth.
    unfold wf_purecap_frame, check_slot_kind; rewrite Hnth; simpl; split; reflexivity.
  - split.
    + intro c; reflexivity.
    + intros fuel env st idx src c Hsrc.
      simpl. rewrite Hsrc. destruct (st_slots st idx) as [[] v]; reflexivity.
Qed.

Example stage0_integer_spill_saves_integer : forall env st idx src n old,
  st_regs st src = VInt n ->
  st_slots st idx = (SlotInt, old) ->
  eval_stage0 1 env (IRSpillInt idx src) st =
    Some (ResOk (mkState (st_mem st) (st_regs st)
                   (upd_slot (st_slots st) idx SlotInt (VInt n)) (st_loans st))).
Proof.
  intros env st idx src n old Hsrc Hslot. simpl. rewrite Hslot, Hsrc. reflexivity.
Qed.

End NativeStage0IR.
