(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
Import ListNotations.

(* Clean-room Apache-2.0 reflective SMT certificate checker for Q25fe:
   - Fixed-width signed/unsigned integer bounds (IntWidth);
   - Quantifier-free linear integer arithmetic over Z with Farkas witnesses;
   - Equality and uninterpreted-function congruence closure certificates;
   - LRAT-style reverse unit propagation (RUP) clausal refutation certificates;
   - Unified QFObligation / QFCert checker with zero-axiom soundness proofs.

   Contract owners:
   - [Certificate-producing SMT](../../docs/assurance/verification-strategy.md#certificate-producing-smt)
   - [SMT solver trial](../../docs/assurance/workflow-contract.md#smt-solver-trial)
   - [Q25fe](../../PLAN.md#q25fe) *)
Module SmtReflect.

Open Scope Z_scope.

(* ================================================================= *)
(* Part 1: Fixed-Width Integer Bounds                                *)
(* ================================================================= *)

Inductive IntWidth : Type :=
| W_u8
| W_u16
| W_u32
| W_u64
| W_usize
| W_i8
| W_i16
| W_i32
| W_i64.

Definition width_eqb (w1 w2 : IntWidth) : bool :=
  match w1, w2 with
  | W_u8, W_u8 => true
  | W_u16, W_u16 => true
  | W_u32, W_u32 => true
  | W_u64, W_u64 => true
  | W_usize, W_usize => true
  | W_i8, W_i8 => true
  | W_i16, W_i16 => true
  | W_i32, W_i32 => true
  | W_i64, W_i64 => true
  | _, _ => false
  end.

Lemma width_eqb_refl : forall w, width_eqb w w = true.
Proof.
  destruct w; reflexivity.
Qed.

Lemma width_eqb_eq : forall w1 w2, width_eqb w1 w2 = true <-> w1 = w2.
Proof.
  intros w1 w2. split; intro H.
  - destruct w1, w2; try reflexivity; discriminate.
  - subst w2. apply width_eqb_refl.
Qed.

Definition width_lo (w : IntWidth) : Z :=
  match w with
  | W_u8 | W_u16 | W_u32 | W_u64 | W_usize => 0
  | W_i8 => -128
  | W_i16 => -32768
  | W_i32 => -2147483648
  | W_i64 => -9223372036854775808
  end.

Definition width_hi (w : IntWidth) : Z :=
  match w with
  | W_u8 => 255
  | W_u16 => 65535
  | W_u32 => 4294967295
  | W_u64 => 18446744073709551615
  | W_usize => 18446744073709551615
  | W_i8 => 127
  | W_i16 => 32767
  | W_i32 => 2147483647
  | W_i64 => 9223372036854775807
  end.

Definition in_width_range (w : IntWidth) (z : Z) : bool :=
  (width_lo w <=? z) && (z <=? width_hi w).

Theorem width_bounds_sound : forall w z,
  in_width_range w z = true <-> width_lo w <= z <= width_hi w.
Proof.
  intros w z. unfold in_width_range.
  rewrite andb_true_iff, !Z.leb_le. reflexivity.
Qed.

Lemma width_lo_le_hi : forall w, width_lo w <= width_hi w.
Proof.
  destruct w; unfold width_lo, width_hi; lia.
Qed.

(* ================================================================= *)
(* Part 2: Linear Integer Arithmetic and Farkas Certificates         *)
(* ================================================================= *)

Record LinExpr : Type := mkLinExpr {
  lin_const : Z;
  lin_terms : list (nat * Z);
}.

Definition LinIneq : Type := LinExpr.

Definition FarkasCert : Type := list Z.

Fixpoint eval_terms (env : nat -> Z) (ts : list (nat * Z)) : Z :=
  match ts with
  | [] => 0
  | (v, c) :: rest => c * env v + eval_terms env rest
  end.

Definition eval_lin (env : nat -> Z) (e : LinExpr) : Z :=
  lin_const e + eval_terms env (lin_terms e).

Definition eval_ineq (env : nat -> Z) (iq : LinIneq) : Prop :=
  eval_lin env iq <= 0.

Definition width_lower_ineq (v : nat) (w : IntWidth) : LinIneq :=
  mkLinExpr (width_lo w) [(v, -1)].

Definition width_upper_ineq (v : nat) (w : IntWidth) : LinIneq :=
  mkLinExpr (- width_hi w) [(v, 1)].

Lemma width_bounds_lin_sound : forall v w env,
  in_width_range w (env v) = true ->
  eval_ineq env (width_lower_ineq v w) /\ eval_ineq env (width_upper_ineq v w).
Proof.
  intros v w env Hrng.
  apply width_bounds_sound in Hrng.
  unfold eval_ineq, width_lower_ineq, width_upper_ineq, eval_lin.
  cbn [lin_const lin_terms eval_terms].
  destruct Hrng as [Hlo Hhi]. split; lia.
Qed.

Definition scale_terms (w : Z) (ts : list (nat * Z)) : list (nat * Z) :=
  map (fun '(v, c) => (v, w * c)) ts.

Definition scale_lin (w : Z) (e : LinExpr) : LinExpr :=
  mkLinExpr (w * lin_const e) (scale_terms w (lin_terms e)).

Definition add_lin (e1 e2 : LinExpr) : LinExpr :=
  mkLinExpr (lin_const e1 + lin_const e2) (lin_terms e1 ++ lin_terms e2).

Definition lin_neg_gt (iq : LinIneq) : LinIneq :=
  mkLinExpr (1 - lin_const iq) (scale_terms (-1) (lin_terms iq)).

Lemma eval_terms_app : forall env xs ys,
  eval_terms env (xs ++ ys) = eval_terms env xs + eval_terms env ys.
Proof.
  intros env xs ys.
  induction xs as [| [v c] xs IH]; simpl; [lia | rewrite IH; lia].
Qed.

Lemma eval_terms_scale : forall env w ts,
  eval_terms env (scale_terms w ts) = w * eval_terms env ts.
Proof.
  intros env w ts.
  induction ts as [| [v c] rest IH]; simpl; [lia | rewrite IH; lia].
Qed.

Lemma eval_lin_scale : forall env w e,
  eval_lin env (scale_lin w e) = w * eval_lin env e.
Proof.
  intros env w [c ts].
  unfold eval_lin, scale_lin. simpl.
  rewrite eval_terms_scale. lia.
Qed.

Lemma eval_lin_add : forall env e1 e2,
  eval_lin env (add_lin e1 e2) = eval_lin env e1 + eval_lin env e2.
Proof.
  intros env [c1 ts1] [c2 ts2].
  unfold eval_lin, add_lin. simpl.
  rewrite eval_terms_app. lia.
Qed.

Lemma eval_ineq_neg_gt : forall env iq,
  ~ eval_ineq env iq -> eval_ineq env (lin_neg_gt iq).
Proof.
  intros env [c ts] Hneg.
  unfold eval_ineq, lin_neg_gt, eval_lin in *. cbn [lin_const lin_terms] in *.
  rewrite eval_terms_scale. lia.
Qed.

Fixpoint insert_coeff (v : nat) (c : Z) (acc : list (nat * Z)) : list (nat * Z) :=
  match acc with
  | [] => if Z.eqb c 0 then [] else [(v, c)]
  | (v', c') :: rest =>
      if Nat.eqb v v' then (v', c + c') :: rest
      else (v', c') :: insert_coeff v c rest
  end.

Fixpoint norm_terms (ts : list (nat * Z)) : list (nat * Z) :=
  match ts with
  | [] => []
  | (v, c) :: rest => insert_coeff v c (norm_terms rest)
  end.

Lemma eval_terms_insert_coeff : forall env v c acc,
  eval_terms env (insert_coeff v c acc) = c * env v + eval_terms env acc.
Proof.
  intros env v c acc.
  induction acc as [| [v' c'] rest IH]; simpl.
  - destruct (Z.eqb c 0) eqn:Hc.
    + apply Z.eqb_eq in Hc. subst c. simpl. lia.
    + simpl. lia.
  - destruct (Nat.eqb v v') eqn:Hv.
    + apply Nat.eqb_eq in Hv. subst v'. simpl. lia.
    + simpl. rewrite IH. lia.
Qed.

Lemma eval_terms_norm_terms : forall env ts,
  eval_terms env (norm_terms ts) = eval_terms env ts.
Proof.
  intros env ts.
  induction ts as [| [v c] rest IH]; simpl; [reflexivity |].
  rewrite eval_terms_insert_coeff, IH. reflexivity.
Qed.

Lemma all_zero_terms_eval : forall env ts,
  forallb (fun '(_, c) => Z.eqb c 0) ts = true ->
  eval_terms env ts = 0.
Proof.
  intros env ts H.
  induction ts as [| [v c] rest IH]; simpl in *; [reflexivity |].
  rewrite andb_true_iff, Z.eqb_eq in H.
  destruct H as [Hc Hrest]. subst c.
  rewrite IH; [lia | exact Hrest].
Qed.

Fixpoint combine_farkas (iqs : list LinIneq) (ws : FarkasCert) : option LinExpr :=
  match iqs, ws with
  | [], [] => Some (mkLinExpr 0 [])
  | iq :: iqs', w :: ws' =>
      if 0 <=? w then
        match combine_farkas iqs' ws' with
        | Some acc => Some (add_lin (scale_lin w iq) acc)
        | None => None
        end
      else None
  | _, _ => None
  end.

Lemma combine_farkas_le_0 : forall iqs ws comb env,
  combine_farkas iqs ws = Some comb ->
  Forall (eval_ineq env) iqs ->
  eval_lin env comb <= 0.
Proof.
  induction iqs as [| iq iqs' IH]; intros ws comb env Hcomb Hprem; simpl in Hcomb.
  - destruct ws; [| discriminate].
    inversion Hcomb; subst. unfold eval_lin. simpl. lia.
  - destruct ws as [| w ws']; [discriminate |].
    destruct (0 <=? w) eqn:Hw; [| discriminate].
    apply Z.leb_le in Hw.
    destruct (combine_farkas iqs' ws') as [acc |] eqn:Hrec; [| discriminate].
    inversion Hcomb; subst; clear Hcomb.
    inversion Hprem; subst; clear Hprem.
    rewrite eval_lin_add, eval_lin_scale.
    specialize (IH ws' acc env Hrec H2).
    unfold eval_ineq in H1.
    assert (Hwmul : w * eval_lin env iq <= 0) by (apply Z.mul_nonneg_nonpos; lia).
    lia.
Qed.

Definition check_farkas_refutation (iqs : list LinIneq) (cert : FarkasCert) : bool :=
  match combine_farkas iqs cert with
  | Some comb =>
      (0 <? lin_const comb)
      && forallb (fun '(_, c) => Z.eqb c 0) (norm_terms (lin_terms comb))
  | None => false
  end.

Definition check_farkas_cert
  (premises : list LinIneq) (goal : LinIneq) (cert : FarkasCert) : bool :=
  check_farkas_refutation (premises ++ [lin_neg_gt goal]) cert.

Lemma check_farkas_refutation_sound : forall iqs cert env,
  check_farkas_refutation iqs cert = true ->
  Forall (eval_ineq env) iqs ->
  False.
Proof.
  intros iqs cert env Hchk Hall.
  unfold check_farkas_refutation in Hchk.
  destruct (combine_farkas iqs cert) as [comb |] eqn:Hcomb; [| discriminate].
  rewrite andb_true_iff, Z.ltb_lt in Hchk.
  destruct Hchk as [Hpos Hzero].
  pose proof (combine_farkas_le_0 iqs cert comb env Hcomb Hall) as Hle.
  unfold eval_lin in Hle.
  rewrite <- eval_terms_norm_terms in Hle.
  rewrite (all_zero_terms_eval env (norm_terms (lin_terms comb)) Hzero) in Hle.
  lia.
Qed.

Theorem check_farkas_cert_sound :
  forall (premises : list LinIneq) (goal : LinIneq) (cert : FarkasCert),
    check_farkas_cert premises goal cert = true ->
    forall env : nat -> Z,
      Forall (eval_ineq env) premises ->
      eval_ineq env goal.
Proof.
  intros premises goal cert Hchk env Hprem.
  destruct (eval_lin env goal <=? 0) eqn:Hdec.
  - apply Z.leb_le in Hdec. exact Hdec.
  - exfalso.
    apply Z.leb_gt in Hdec.
    assert (Hneg : ~ eval_ineq env goal) by (unfold eval_ineq; lia).
    apply eval_ineq_neg_gt in Hneg.
    eapply check_farkas_refutation_sound; [exact Hchk |].
    apply Forall_app. split; [exact Hprem |].
    constructor; [exact Hneg | constructor].
Qed.

Theorem farkas_refuses_satisfiable_goal :
  forall (premises : list LinIneq) (goal : LinIneq) (env : nat -> Z),
    Forall (eval_ineq env) premises ->
    ~ eval_ineq env goal ->
    forall cert : FarkasCert,
      check_farkas_cert premises goal cert = false.
Proof.
  intros premises goal env Hprem Hneg cert.
  destruct (check_farkas_cert premises goal cert) eqn:Hchk; [| reflexivity].
  exfalso. apply Hneg.
  eapply check_farkas_cert_sound; eauto.
Qed.

(* ================================================================= *)
(* Part 3: Equality and Congruence Closure Certificates              *)
(* ================================================================= *)

Inductive EUFTerm : Type :=
| EVar (id : nat)
| EConst (val : Z)
| EApp (fn : nat) (args : list EUFTerm).

Record EUFAtom : Type := mkEUFAtom {
  euf_lhs : EUFTerm;
  euf_rhs : EUFTerm;
}.

Inductive CongruenceCert : Type :=
| CRefl (t : EUFTerm)
| CAssump (idx : nat)
| CSymm (sub : CongruenceCert)
| CTrans (c1 c2 : CongruenceCert)
| CCongr (fn : nat) (subs : list CongruenceCert).

Fixpoint euf_term_eqb (t1 t2 : EUFTerm) : bool :=
  match t1, t2 with
  | EVar x, EVar y => Nat.eqb x y
  | EConst a, EConst b => Z.eqb a b
  | EApp f1 args1, EApp f2 args2 =>
      Nat.eqb f1 f2 &&
      (fix list_eqb (l1 l2 : list EUFTerm) : bool :=
         match l1, l2 with
         | [], [] => true
         | u1 :: r1, u2 :: r2 => euf_term_eqb u1 u2 && list_eqb r1 r2
         | _, _ => false
         end) args1 args2
  | _, _ => false
  end.

Fixpoint euf_term_eqb_eq (t1 : EUFTerm) : forall t2,
  euf_term_eqb t1 t2 = true -> t1 = t2.
Proof.
  destruct t1 as [x | a | f1 args1]; intros t2 H;
  destruct t2 as [y | b | f2 args2]; try discriminate; simpl in H.
  - apply Nat.eqb_eq in H. subst y. reflexivity.
  - apply Z.eqb_eq in H. subst b. reflexivity.
  - apply andb_true_iff in H. destruct H as [Hf Hargs].
    apply Nat.eqb_eq in Hf. subst f2.
    f_equal.
    revert args1 args2 Hargs.
    fix list_eq 1.
    intros l1 l2 Hl.
    destruct l1 as [| u1 r1], l2 as [| u2 r2]; try discriminate; [reflexivity |].
    apply andb_true_iff in Hl. destruct Hl as [Hu Hr].
    f_equal; [apply euf_term_eqb_eq; exact Hu | apply list_eq; exact Hr].
Defined.

Definition euf_atom_eqb (a1 a2 : EUFAtom) : bool :=
  euf_term_eqb (euf_lhs a1) (euf_lhs a2) && euf_term_eqb (euf_rhs a1) (euf_rhs a2).

Lemma euf_atom_eqb_eq : forall a1 a2,
  euf_atom_eqb a1 a2 = true -> a1 = a2.
Proof.
  intros [l1 r1] [l2 r2] H.
  unfold euf_atom_eqb in H. simpl in H.
  apply andb_true_iff in H. destruct H as [Hl Hr].
  apply euf_term_eqb_eq in Hl.
  apply euf_term_eqb_eq in Hr.
  subst. reflexivity.
Qed.

Fixpoint eval_euf_term
  (venv : nat -> Z) (fenv : nat -> list Z -> Z) (t : EUFTerm) : Z :=
  match t with
  | EVar id => venv id
  | EConst v => v
  | EApp fn args => fenv fn (map (eval_euf_term venv fenv) args)
  end.

Definition eval_euf_atom
  (venv : nat -> Z) (fenv : nat -> list Z -> Z) (a : EUFAtom) : Prop :=
  eval_euf_term venv fenv (euf_lhs a) = eval_euf_term venv fenv (euf_rhs a).

Fixpoint infer_congr_atom
  (premises : list EUFAtom) (c : CongruenceCert) : option EUFAtom :=
  match c with
  | CRefl t => Some (mkEUFAtom t t)
  | CAssump idx => nth_error premises idx
  | CSymm sub =>
      match infer_congr_atom premises sub with
      | Some (mkEUFAtom a b) => Some (mkEUFAtom b a)
      | None => None
      end
  | CTrans c1 c2 =>
      match infer_congr_atom premises c1, infer_congr_atom premises c2 with
      | Some (mkEUFAtom a b1), Some (mkEUFAtom b2 c3) =>
          if euf_term_eqb b1 b2 then Some (mkEUFAtom a c3) else None
      | _, _ => None
      end
  | CCongr fn subs =>
      let fix infer_args (cs : list CongruenceCert) : option (list EUFTerm * list EUFTerm) :=
          match cs with
          | [] => Some ([], [])
          | c0 :: cs' =>
              match infer_congr_atom premises c0, infer_args cs' with
              | Some (mkEUFAtom l r), Some (ls, rs) => Some (l :: ls, r :: rs)
              | _, _ => None
              end
          end in
      match infer_args subs with
      | Some (ls, rs) => Some (mkEUFAtom (EApp fn ls) (EApp fn rs))
      | None => None
      end
  end.

Definition check_congruence_cert
  (premises : list EUFAtom) (goal : EUFAtom) (cert : CongruenceCert) : bool :=
  match infer_congr_atom premises cert with
  | Some derived => euf_atom_eqb derived goal
  | None => false
  end.

Lemma forall_nth_error : forall (A : Type) (P : A -> Prop) (xs : list A) (idx : nat) (x : A),
  Forall P xs -> nth_error xs idx = Some x -> P x.
Proof.
  intros A P xs idx x Hfa Hnth.
  rewrite Forall_forall in Hfa.
  apply Hfa. eapply nth_error_In; eauto.
Qed.

Fixpoint infer_congr_atom_sound
  (premises : list EUFAtom)
  (venv : nat -> Z)
  (fenv : nat -> list Z -> Z)
  (Hprem : Forall (eval_euf_atom venv fenv) premises)
  (c : CongruenceCert) {struct c} :
  forall atom, infer_congr_atom premises c = Some atom ->
  eval_euf_atom venv fenv atom.
Proof.
  destruct c as [t | idx | sub | c1 c2 | fn subs]; intros atom Hinf; simpl in Hinf.
  - inversion Hinf; subst. unfold eval_euf_atom. reflexivity.
  - eapply forall_nth_error; eauto.
  - destruct (infer_congr_atom premises sub) as [[a b] |] eqn:Hsub; [| discriminate].
    inversion Hinf; subst.
    pose proof (infer_congr_atom_sound premises venv fenv Hprem sub (mkEUFAtom a b) Hsub) as IH.
    unfold eval_euf_atom in *. simpl in *. symmetry. exact IH.
  - destruct (infer_congr_atom premises c1) as [[a b1] |] eqn:H1; [| discriminate].
    destruct (infer_congr_atom premises c2) as [[b2 c3] |] eqn:H2; [| discriminate].
    destruct (euf_term_eqb b1 b2) eqn:Heqb; [| discriminate].
    inversion Hinf; subst.
    apply euf_term_eqb_eq in Heqb. subst b2.
    pose proof (infer_congr_atom_sound premises venv fenv Hprem c1 (mkEUFAtom a b1) H1) as IH1.
    pose proof (infer_congr_atom_sound premises venv fenv Hprem c2 (mkEUFAtom b1 c3) H2) as IH2.
    unfold eval_euf_atom in *. simpl in *. etransitivity; eauto.
  - set (infer_args :=
      fix infer_args (cs : list CongruenceCert) : option (list EUFTerm * list EUFTerm) :=
        match cs with
        | [] => Some ([], [])
        | c0 :: cs' =>
            match infer_congr_atom premises c0, infer_args cs' with
            | Some (mkEUFAtom l r), Some (ls, rs) => Some (l :: ls, r :: rs)
            | _, _ => None
            end
        end).
    fold infer_args in Hinf.
    destruct (infer_args subs) as [[ls rs] |] eqn:Hargs; [| discriminate].
    inversion Hinf; subst; clear Hinf.
    unfold eval_euf_atom. simpl. f_equal.
    revert subs ls rs Hargs.
    fix infer_args_sound 1.
    intros cs ls rs Hcs.
    destruct cs as [| c0 cs']; simpl in Hcs.
    + inversion Hcs; subst. reflexivity.
    + destruct (infer_congr_atom premises c0) as [[l r] |] eqn:Hc0; [| discriminate].
      destruct (infer_args cs') as [[ls' rs'] |] eqn:Hcs'; [| discriminate].
      inversion Hcs; subst.
      simpl. f_equal.
      * exact (infer_congr_atom_sound premises venv fenv Hprem c0 (mkEUFAtom l r) Hc0).
      * exact (infer_args_sound cs' ls' rs' Hcs').
Defined.

Theorem check_congruence_cert_sound :
  forall (premises : list EUFAtom) (goal : EUFAtom) (cert : CongruenceCert),
    check_congruence_cert premises goal cert = true ->
    forall (venv : nat -> Z) (fenv : nat -> list Z -> Z),
      Forall (eval_euf_atom venv fenv) premises ->
      eval_euf_atom venv fenv goal.
Proof.
  intros premises goal cert Hchk venv fenv Hprem.
  unfold check_congruence_cert in Hchk.
  destruct (infer_congr_atom premises cert) as [derived |] eqn:Hinf; [| discriminate].
  apply euf_atom_eqb_eq in Hchk. subst derived.
  eapply infer_congr_atom_sound; eauto.
Qed.

(* ================================================================= *)
(* Part 4: Propositional CNF and LRAT-Style RUP Certificates         *)
(* ================================================================= *)

Close Scope Z_scope.

Definition Lit : Type := (nat * bool)%type.
Definition Clause : Type := list Lit.
Definition CNF : Type := list Clause.

Definition negate_lit (l : Lit) : Lit :=
  (fst l, negb (snd l)).

Definition lit_eqb (l1 l2 : Lit) : bool :=
  Nat.eqb (fst l1) (fst l2) && Bool.eqb (snd l1) (snd l2).

Lemma lit_eqb_eq : forall l1 l2,
  lit_eqb l1 l2 = true -> l1 = l2.
Proof.
  intros [v1 b1] [v2 b2] H.
  unfold lit_eqb in H. simpl in H.
  rewrite andb_true_iff, Nat.eqb_eq, eqb_true_iff in H.
  destruct H; subst; reflexivity.
Qed.

Definition eval_lit (rho : nat -> bool) (l : Lit) : bool :=
  if snd l then rho (fst l) else negb (rho (fst l)).

Lemma eval_lit_negate : forall rho l,
  eval_lit rho (negate_lit l) = negb (eval_lit rho l).
Proof.
  intros rho [v [|]]; simpl; [reflexivity | symmetry; apply negb_involutive].
Qed.

Fixpoint eval_clause (rho : nat -> bool) (c : Clause) : bool :=
  match c with
  | [] => false
  | l :: rest => eval_lit rho l || eval_clause rho rest
  end.

Fixpoint eval_cnf (rho : nat -> bool) (cnf : CNF) : bool :=
  match cnf with
  | [] => true
  | c :: rest => eval_clause rho c && eval_cnf rho rest
  end.

Definition ClauseDB : Type := list (nat * Clause).

Fixpoint db_lookup (cid : nat) (db : ClauseDB) : option Clause :=
  match db with
  | [] => None
  | (k, c) :: rest => if Nat.eqb cid k then Some c else db_lookup cid rest
  end.

Fixpoint index_cnf (next_id : nat) (cnf : CNF) : ClauseDB :=
  match cnf with
  | [] => []
  | c :: rest => (next_id, c) :: index_cnf (S next_id) rest
  end.

Fixpoint lit_mem (l : Lit) (ls : list Lit) : bool :=
  match ls with
  | [] => false
  | x :: rest => lit_eqb l x || lit_mem l rest
  end.

Lemma lit_mem_true : forall rho l ls,
  lit_mem l ls = true ->
  Forall (fun x => eval_lit rho x = true) ls ->
  eval_lit rho l = true.
Proof.
  intros rho l ls Hmem Hfa.
  induction ls as [| x rest IH]; simpl in Hmem; [discriminate |].
  inversion Hfa; subst; clear Hfa.
  apply orb_true_iff in Hmem. destruct Hmem as [Heq | Hrest].
  - apply lit_eqb_eq in Heq. subst x. exact H1.
  - apply IH; assumption.
Qed.

Definition remaining_lits (forced : list Lit) (c : Clause) : list Lit :=
  filter (fun l => negb (lit_mem (negate_lit l) forced)) c.

Lemma remaining_lits_eval : forall rho forced cl,
  Forall (fun x => eval_lit rho x = true) forced ->
  eval_clause rho cl = true ->
  eval_clause rho (remaining_lits forced cl) = true.
Proof.
  intros rho forced cl Hforced Hcl.
  induction cl as [| l rest IH]; simpl in *; [discriminate |].
  apply orb_true_iff in Hcl.
  destruct (negb (lit_mem (negate_lit l) forced)) eqn:Hkeep.
  - simpl. apply orb_true_iff.
    destruct Hcl as [Hl | Hrest]; [left; exact Hl | right; apply IH; exact Hrest].
  - apply negb_false_iff in Hkeep.
    pose proof (lit_mem_true rho (negate_lit l) forced Hkeep Hforced) as Hneg.
    rewrite eval_lit_negate in Hneg.
    destruct (eval_lit rho l) eqn:Hl; [simpl in Hneg; discriminate |].
    destruct Hcl as [Habs | Hrest]; [discriminate |].
    apply IH; exact Hrest.
Qed.

Fixpoint check_rup_hints (db : ClauseDB) (forced : list Lit) (hints : list nat) : bool :=
  match hints with
  | [] => false
  | hid :: rest =>
      match db_lookup hid db with
      | None => false
      | Some cl =>
          match remaining_lits forced cl with
          | [] => true
          | [u] => check_rup_hints db (u :: forced) rest
          | _ :: _ :: _ => false
          end
      end
  end.

Record RupStep : Type := mkRupStep {
  rup_id : nat;
  rup_clause : Clause;
  rup_hints : list nat;
}.

Definition RupCert : Type := list RupStep.

Fixpoint check_rup_steps (db : ClauseDB) (derived_empty : bool) (steps : RupCert) : bool :=
  match steps with
  | [] => derived_empty
  | step :: rest =>
      let forced := map negate_lit (rup_clause step) in
      if check_rup_hints db forced (rup_hints step) then
        let is_empty := match rup_clause step with [] => true | _ => false end in
        check_rup_steps ((rup_id step, rup_clause step) :: db) (derived_empty || is_empty) rest
      else false
  end.

Definition check_rup_cert (cnf : CNF) (cert : RupCert) : bool :=
  check_rup_steps (index_cnf 1 cnf) false cert.

Definition all_db_true (rho : nat -> bool) (db : ClauseDB) : Prop :=
  Forall (fun '(_, cl) => eval_clause rho cl = true) db.

Lemma index_cnf_true : forall rho next_id cnf,
  eval_cnf rho cnf = true ->
  all_db_true rho (index_cnf next_id cnf).
Proof.
  intros rho next_id cnf. revert next_id.
  induction cnf as [| c rest IH]; intros next_id Hcnf; simpl in *.
  - constructor.
  - apply andb_true_iff in Hcnf. destruct Hcnf as [Hc Hrest].
    constructor; [exact Hc | apply IH; exact Hrest].
Qed.

Lemma db_lookup_true : forall rho cid db cl,
  all_db_true rho db ->
  db_lookup cid db = Some cl ->
  eval_clause rho cl = true.
Proof.
  intros rho cid db cl Hdb Hlu.
  induction db as [| [k c] rest IH]; simpl in Hlu; [discriminate |].
  inversion Hdb; subst; clear Hdb.
  destruct (Nat.eqb cid k) eqn:Hk.
  - inversion Hlu; subst. exact H1.
  - apply IH; assumption.
Qed.

Lemma check_rup_hints_sound : forall db hints forced rho,
  check_rup_hints db forced hints = true ->
  all_db_true rho db ->
  Forall (fun l => eval_lit rho l = true) forced ->
  False.
Proof.
  intros db hints.
  induction hints as [| hid rest IH]; intros forced rho Hchk Hdb Hforced; simpl in Hchk; [discriminate |].
  destruct (db_lookup hid db) as [cl |] eqn:Hlu; [| discriminate].
  pose proof (db_lookup_true rho hid db cl Hdb Hlu) as Hcl.
  pose proof (remaining_lits_eval rho forced cl Hforced Hcl) as Hrem_eval.
  destruct (remaining_lits forced cl) as [| u [| v vs]] eqn:Hrem.
  - simpl in Hrem_eval. discriminate.
  - simpl in Hrem_eval. rewrite orb_false_r in Hrem_eval.
    eapply IH; [exact Hchk | exact Hdb |].
    constructor; [exact Hrem_eval | exact Hforced].
  - discriminate.
Qed.

Lemma map_negate_lit_true : forall rho c,
  eval_clause rho c = false ->
  Forall (fun l => eval_lit rho l = true) (map negate_lit c).
Proof.
  intros rho c Hc.
  induction c as [| l rest IH]; simpl in *; [constructor |].
  apply orb_false_iff in Hc. destruct Hc as [Hl Hrest].
  constructor.
  - rewrite eval_lit_negate, Hl. reflexivity.
  - apply IH; exact Hrest.
Qed.

Lemma check_rup_steps_sound : forall steps db rho,
  check_rup_steps db false steps = true ->
  all_db_true rho db ->
  False.
Proof.
  induction steps as [| step rest IH]; intros db rho Hchk Hdb; simpl in Hchk; [discriminate |].
  destruct (check_rup_hints db (map negate_lit (rup_clause step)) (rup_hints step)) eqn:Hhints; [| discriminate].
  assert (Hstep : eval_clause rho (rup_clause step) = true).
  { destruct (eval_clause rho (rup_clause step)) eqn:Hcl; [reflexivity |].
    exfalso.
    eapply check_rup_hints_sound; [exact Hhints | exact Hdb |].
    apply map_negate_lit_true; exact Hcl. }
  destruct (rup_clause step) as [| l ls] eqn:Hempty.
  - simpl in Hstep. discriminate.
  - eapply IH; [exact Hchk |].
    constructor; [exact Hstep | exact Hdb].
Qed.

Theorem check_rup_cert_sound :
  forall (cnf : CNF) (cert : RupCert),
    check_rup_cert cnf cert = true ->
    forall rho : nat -> bool,
      eval_cnf rho cnf = true ->
      False.
Proof.
  intros cnf cert Hchk rho Hcnf.
  unfold check_rup_cert in Hchk.
  eapply check_rup_steps_sound; [exact Hchk |].
  apply index_cnf_true. exact Hcnf.
Qed.

Theorem rup_refuses_satisfiable_cnf :
  forall (cnf : CNF) (rho : nat -> bool),
    eval_cnf rho cnf = true ->
    forall cert : RupCert,
      check_rup_cert cnf cert = false.
Proof.
  intros cnf rho Hcnf cert.
  destruct (check_rup_cert cnf cert) eqn:Hchk; [| reflexivity].
  exfalso. eapply check_rup_cert_sound; eauto.
Qed.

(* ================================================================= *)
(* Part 5: Unified QFObligation / QFCert Checker                     *)
(* ================================================================= *)

Open Scope Z_scope.

Inductive QFObligation : Type :=
| QFLIA (premises : list LinIneq) (goal : LinIneq)
| QFEUF (premises : list EUFAtom) (goal : EUFAtom)
| QFSAT (cnf : CNF).

Inductive QFCert : Type :=
| CertFarkas (cert : FarkasCert)
| CertCongruence (cert : CongruenceCert)
| CertRup (cert : RupCert).

Definition eval_qf_obligation
  (zenv : nat -> Z)
  (fenv : nat -> list Z -> Z)
  (benv : nat -> bool)
  (obl : QFObligation) : Prop :=
  match obl with
  | QFLIA premises goal =>
      Forall (eval_ineq zenv) premises -> eval_ineq zenv goal
  | QFEUF premises goal =>
      Forall (eval_euf_atom zenv fenv) premises -> eval_euf_atom zenv fenv goal
  | QFSAT cnf =>
      eval_cnf benv cnf = true -> False
  end.

Definition check_qf_cert (obl : QFObligation) (cert : QFCert) : bool :=
  match obl, cert with
  | QFLIA premises goal, CertFarkas fc => check_farkas_cert premises goal fc
  | QFEUF premises goal, CertCongruence cc => check_congruence_cert premises goal cc
  | QFSAT cnf, CertRup rc => check_rup_cert cnf rc
  | _, _ => false
  end.

Theorem check_qf_cert_sound :
  forall (obl : QFObligation) (cert : QFCert),
    check_qf_cert obl cert = true ->
    forall (zenv : nat -> Z) (fenv : nat -> list Z -> Z) (benv : nat -> bool),
      eval_qf_obligation zenv fenv benv obl.
Proof.
  intros obl cert Hchk zenv fenv benv.
  destruct obl, cert; simpl in Hchk; try discriminate; simpl.
  - intro Hprem. eapply check_farkas_cert_sound; eauto.
  - intro Hprem. eapply check_congruence_cert_sound; eauto.
  - intro Hcnf. eapply check_rup_cert_sound; eauto.
Qed.

End SmtReflect.
