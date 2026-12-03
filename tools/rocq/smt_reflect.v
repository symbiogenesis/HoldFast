(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool FSets.FMapPositive Lists.List NArith.NArith PArith.PArith ZArith.ZArith Lia.
Import ListNotations.

(* Clean-room Apache-2.0 reflective SMT certificate checker for Q25fe:
   - Fixed-width signed/unsigned integer bounds (IntWidth);
   - Quantifier-free linear integer arithmetic over Z with Farkas witnesses;
   - Equality and uninterpreted-function congruence closure certificates;
   - LRAT-style reverse unit propagation (RUP) clausal refutation certificates;
   - Combined CDCL(T) theory-lemma + RUP checker (QFCdcl);
   - Constructive fixed-width bitvector bit-blasting + RUP checker (QFBV);
   - Unified QFObligation / QFCert checker with zero-axiom soundness proofs.

   Contract owners:
   - [Certificate-producing SMT](../../docs/assurance/verification-strategy.md#certificate-producing-smt)
   - [SMT solver trial](../../docs/assurance/workflow-contract.md#smt-solver-trial)
   - [Q25fe](../../docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations) *)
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

Definition ClauseDB : Type := PositiveMap.t Clause.
Definition ForcedMap : Type := PositiveMap.t bool.

Fixpoint index_cnf_map (next_id : positive) (cnf : CNF) (acc : ClauseDB) : ClauseDB :=
  match cnf with
  | [] => acc
  | c :: rest => index_cnf_map (Pos.succ next_id) rest (PositiveMap.add next_id c acc)
  end.

Definition lit_falsified (fm : ForcedMap) (l : Lit) : bool :=
  match PositiveMap.find (Pos.of_succ_nat (fst l)) fm with
  | Some p => negb (Bool.eqb (snd l) p)
  | None => false
  end.

Definition remaining_lits_fm (fm : ForcedMap) (c : Clause) : list Lit :=
  filter (fun l => negb (lit_falsified fm l)) c.

Definition add_forced_lit (fm : ForcedMap) (l : Lit) : option ForcedMap :=
  let k := Pos.of_succ_nat (fst l) in
  match PositiveMap.find k fm with
  | Some p => if Bool.eqb (snd l) p then Some fm else None
  | None => Some (PositiveMap.add k (snd l) fm)
  end.

Fixpoint add_forced_lits (fm : ForcedMap) (ls : list Lit) : option ForcedMap :=
  match ls with
  | [] => Some fm
  | l :: rest =>
      match add_forced_lit fm l with
      | Some fm' => add_forced_lits fm' rest
      | None => None
      end
  end.

Definition forced_ok (rho : nat -> bool) (fm : ForcedMap) : Prop :=
  forall v p, PositiveMap.find (Pos.of_succ_nat v) fm = Some p -> rho v = p.

Lemma forced_ok_empty : forall rho, forced_ok rho (PositiveMap.empty bool).
Proof.
  intros rho v p Hfind.
  rewrite PositiveMap.gempty in Hfind. discriminate.
Qed.

Lemma eval_lit_true_eq : forall rho l,
  eval_lit rho l = true -> rho (fst l) = snd l.
Proof.
  intros rho [v [|]] H; simpl in *; [exact H | apply negb_true_iff in H; exact H].
Qed.

Lemma lit_falsified_true : forall rho fm l,
  forced_ok rho fm ->
  lit_falsified fm l = true ->
  eval_lit rho l = false.
Proof.
  intros rho fm [v pol] Hfm Hfal.
  unfold lit_falsified in Hfal. simpl in *.
  destruct (PositiveMap.find (Pos.of_succ_nat v) fm) as [p |] eqn:Hfind; [| discriminate].
  apply Hfm in Hfind. unfold eval_lit. simpl.
  destruct pol, p; simpl in *; try discriminate; rewrite Hfind; reflexivity.
Qed.

Lemma remaining_lits_fm_eval : forall rho fm cl,
  forced_ok rho fm ->
  eval_clause rho cl = true ->
  eval_clause rho (remaining_lits_fm fm cl) = true.
Proof.
  intros rho fm cl Hfm Hcl.
  induction cl as [| l rest IH]; simpl in *; [discriminate |].
  apply orb_true_iff in Hcl.
  destruct (negb (lit_falsified fm l)) eqn:Hkeep.
  - simpl. apply orb_true_iff.
    destruct Hcl as [Hl | Hrest]; [left; exact Hl | right; apply IH; exact Hrest].
  - apply negb_false_iff in Hkeep.
    pose proof (lit_falsified_true rho fm l Hfm Hkeep) as Hfalse.
    destruct Hcl as [Habs | Hrest]; [rewrite Hfalse in Habs; discriminate |].
    apply IH; exact Hrest.
Qed.

Lemma add_forced_lit_some : forall rho fm l fm',
  forced_ok rho fm ->
  eval_lit rho l = true ->
  add_forced_lit fm l = Some fm' ->
  forced_ok rho fm'.
Proof.
  intros rho fm [v pol] fm' Hfm Hl Hadd.
  unfold add_forced_lit in Hadd. simpl in *.
  destruct (PositiveMap.find (Pos.of_succ_nat v) fm) as [p |] eqn:Hfind.
  - destruct (Bool.eqb pol p); inversion Hadd; subst; exact Hfm.
  - inversion Hadd; subst; clear Hadd.
    intros u q Hq.
    destruct (Pos.eq_dec (Pos.of_succ_nat u) (Pos.of_succ_nat v)) as [Heq | Hneq].
    + apply SuccNat2Pos.inj in Heq. subst u.
      rewrite PositiveMap.gss in Hq. inversion Hq; subst q.
      apply (eval_lit_true_eq rho (v, pol) Hl).
    + rewrite PositiveMap.gso in Hq by exact Hneq.
      apply Hfm; exact Hq.
Qed.

Lemma add_forced_lit_none : forall rho fm l,
  forced_ok rho fm ->
  eval_lit rho l = true ->
  add_forced_lit fm l = None ->
  False.
Proof.
  intros rho fm [v pol] Hfm Hl Hadd.
  unfold add_forced_lit in Hadd. simpl in *.
  destruct (PositiveMap.find (Pos.of_succ_nat v) fm) as [p |] eqn:Hfind; [| discriminate].
  destruct (Bool.eqb pol p) eqn:Heqb; [discriminate |].
  apply Hfm in Hfind.
  pose proof (eval_lit_true_eq rho (v, pol) Hl) as Heq. simpl in Heq.
  rewrite <- Heq, <- Hfind in Heqb. rewrite eqb_reflx in Heqb. discriminate.
Qed.

Lemma add_forced_lits_some : forall rho ls fm fm',
  forced_ok rho fm ->
  Forall (fun l => eval_lit rho l = true) ls ->
  add_forced_lits fm ls = Some fm' ->
  forced_ok rho fm'.
Proof.
  intros rho ls. induction ls as [| l rest IH]; intros fm fm' Hfm Hfa Hadd; simpl in *.
  - inversion Hadd; subst; exact Hfm.
  - inversion Hfa; subst; clear Hfa.
    destruct (add_forced_lit fm l) as [fm1 |] eqn:Hadd1; [| discriminate].
    eapply IH; [eapply add_forced_lit_some; eauto | exact H2 | exact Hadd].
Qed.

Lemma add_forced_lits_none : forall rho ls fm,
  forced_ok rho fm ->
  Forall (fun l => eval_lit rho l = true) ls ->
  add_forced_lits fm ls = None ->
  False.
Proof.
  intros rho ls. induction ls as [| l rest IH]; intros fm Hfm Hfa Hadd; simpl in *; [discriminate |].
  inversion Hfa; subst; clear Hfa.
  destruct (add_forced_lit fm l) as [fm1 |] eqn:Hadd1.
  - eapply IH; [eapply add_forced_lit_some; eauto | exact H2 | exact Hadd].
  - eapply add_forced_lit_none; eauto.
Qed.

Fixpoint check_rup_hints (db : ClauseDB) (fm : ForcedMap) (hints : list nat) : bool :=
  match hints with
  | [] => false
  | hid :: rest =>
      match PositiveMap.find (Pos.of_succ_nat hid) db with
      | None => false
      | Some cl =>
          match remaining_lits_fm fm cl with
          | [] => true
          | [u] =>
              match add_forced_lit fm u with
              | Some fm' => check_rup_hints db fm' rest
              | None => true
              end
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
      let ok :=
        match add_forced_lits (PositiveMap.empty bool) (map negate_lit (rup_clause step)) with
        | None => true
        | Some fm0 => check_rup_hints db fm0 (rup_hints step)
        end in
      if ok then
        let is_empty := match rup_clause step with [] => true | _ => false end in
        check_rup_steps (PositiveMap.add (Pos.of_succ_nat (rup_id step)) (rup_clause step) db)
                        (derived_empty || is_empty) rest
      else false
  end.

Definition check_rup_cert (cnf : CNF) (cert : RupCert) : bool :=
  check_rup_steps (index_cnf_map 2%positive cnf (PositiveMap.empty Clause)) false cert.

Definition all_db_true (rho : nat -> bool) (db : ClauseDB) : Prop :=
  forall k cl, PositiveMap.find k db = Some cl -> eval_clause rho cl = true.

Lemma all_db_true_empty : forall rho, all_db_true rho (PositiveMap.empty Clause).
Proof.
  intros rho k cl Hfind. rewrite PositiveMap.gempty in Hfind. discriminate.
Qed.

Lemma all_db_true_add : forall rho k c db,
  eval_clause rho c = true ->
  all_db_true rho db ->
  all_db_true rho (PositiveMap.add k c db).
Proof.
  intros rho k c db Hc Hdb k' cl Hfind.
  destruct (Pos.eq_dec k' k) as [Heq | Hneq].
  - subst k'. rewrite PositiveMap.gss in Hfind. inversion Hfind; subst cl. exact Hc.
  - rewrite PositiveMap.gso in Hfind by exact Hneq. eapply Hdb; exact Hfind.
Qed.

Lemma index_cnf_map_true : forall rho next_id cnf acc,
  all_db_true rho acc ->
  eval_cnf rho cnf = true ->
  all_db_true rho (index_cnf_map next_id cnf acc).
Proof.
  intros rho next_id cnf. revert next_id.
  induction cnf as [| c rest IH]; intros next_id acc Hacc Hcnf; simpl in *.
  - exact Hacc.
  - apply andb_true_iff in Hcnf. destruct Hcnf as [Hc Hrest].
    apply IH; [apply all_db_true_add; assumption | exact Hrest].
Qed.

Lemma check_rup_hints_sound : forall db hints fm rho,
  check_rup_hints db fm hints = true ->
  all_db_true rho db ->
  forced_ok rho fm ->
  False.
Proof.
  intros db hints.
  induction hints as [| hid rest IH]; intros fm rho Hchk Hdb Hfm; simpl in Hchk; [discriminate |].
  destruct (PositiveMap.find (Pos.of_succ_nat hid) db) as [cl |] eqn:Hlu; [| discriminate].
  pose proof (Hdb _ _ Hlu) as Hcl.
  pose proof (remaining_lits_fm_eval rho fm cl Hfm Hcl) as Hrem_eval.
  destruct (remaining_lits_fm fm cl) as [| u [| v vs]] eqn:Hrem.
  - simpl in Hrem_eval. discriminate.
  - simpl in Hrem_eval. rewrite orb_false_r in Hrem_eval.
    destruct (add_forced_lit fm u) as [fm' |] eqn:Hadd.
    + eapply IH; [exact Hchk | exact Hdb |].
      eapply add_forced_lit_some; eauto.
    + eapply add_forced_lit_none; eauto.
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
  destruct (add_forced_lits (PositiveMap.empty bool) (map negate_lit (rup_clause step))) as [fm0 |] eqn:Hinit.
  - destruct (check_rup_hints db fm0 (rup_hints step)) eqn:Hhints; [| discriminate].
    assert (Hstep : eval_clause rho (rup_clause step) = true).
    { destruct (eval_clause rho (rup_clause step)) eqn:Hcl; [reflexivity |].
      exfalso.
      eapply check_rup_hints_sound; [exact Hhints | exact Hdb |].
      eapply add_forced_lits_some; [apply forced_ok_empty | apply map_negate_lit_true; exact Hcl | exact Hinit]. }
    destruct (rup_clause step) as [| l ls] eqn:Hempty.
    + simpl in Hstep. discriminate.
    + eapply IH; [exact Hchk |].
      apply (all_db_true_add rho); [exact Hstep | exact Hdb].
  - assert (Hstep : eval_clause rho (rup_clause step) = true).
    { destruct (eval_clause rho (rup_clause step)) eqn:Hcl; [reflexivity |].
      exfalso.
      eapply add_forced_lits_none; [apply forced_ok_empty | apply map_negate_lit_true; exact Hcl | exact Hinit]. }
    destruct (rup_clause step) as [| l ls] eqn:Hempty.
    + simpl in Hstep. discriminate.
    + eapply IH; [exact Hchk |].
      apply (all_db_true_add rho); [exact Hstep | exact Hdb].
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
  apply index_cnf_map_true; [apply all_db_true_empty | exact Hcnf].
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
(* Part 4B: Combined CDCL(T) Theory-Lemma + RUP Certificates         *)
(* ================================================================= *)

Open Scope Z_scope.

Inductive TheoryAtom : Type :=
| AtomLin (iq : LinIneq)
| AtomEq (eq_atom : EUFAtom).

Inductive TheoryWitness : Type :=
| TWFarkas (cert : FarkasCert)
| TWEuf (target_pos : nat) (cert : CongruenceCert).

Record TheoryLemma : Type := mkTheoryLemma {
  tl_clause : Clause;
  tl_witness : TheoryWitness;
}.

Record CdclCert : Type := mkCdclCert {
  cdcl_lemmas : list TheoryLemma;
  cdcl_rup : RupCert;
}.

Definition eval_theory_atom_b
  (zenv : nat -> Z) (fenv : nat -> list Z -> Z) (a : TheoryAtom) : bool :=
  match a with
  | AtomLin iq => eval_lin zenv iq <=? 0
  | AtomEq eq_a =>
      Z.eqb (eval_euf_term zenv fenv (euf_lhs eq_a))
            (eval_euf_term zenv fenv (euf_rhs eq_a))
  end.

Definition cdcl_rho
  (zenv : nat -> Z)
  (fenv : nat -> list Z -> Z)
  (benv : nat -> bool)
  (atoms : list TheoryAtom)
  (v : nat) : bool :=
  match nth_error atoms v with
  | Some a => eval_theory_atom_b zenv fenv a
  | None => benv v
  end.

Fixpoint clause_to_farkas_ineqs
  (atoms : list TheoryAtom) (cl : Clause) : option (list LinIneq) :=
  match cl with
  | [] => Some []
  | (v, pos) :: rest =>
      match nth_error atoms v, clause_to_farkas_ineqs atoms rest with
      | Some (AtomLin iq), Some iqs =>
          Some ((if pos then lin_neg_gt iq else iq) :: iqs)
      | _, _ => None
      end
  end.

Fixpoint collect_euf_lits
  (idx target : nat) (atoms : list TheoryAtom) (cl : Clause)
  : option (list EUFAtom * option EUFAtom) :=
  match cl with
  | [] => Some ([], None)
  | (v, pos) :: rest =>
      match nth_error atoms v, collect_euf_lits (S idx) target atoms rest with
      | Some (AtomEq a), Some (prems, opt_goal) =>
          if Nat.eqb idx target then
            match pos, opt_goal with
            | true, None => Some (prems, Some a)
            | _, _ => None
            end
          else
            match pos with
            | false => Some (a :: prems, opt_goal)
            | true => None
            end
      | _, _ => None
      end
  end.

Definition check_theory_lemma (atoms : list TheoryAtom) (tl : TheoryLemma) : bool :=
  match tl_witness tl with
  | TWFarkas fc =>
      match clause_to_farkas_ineqs atoms (tl_clause tl) with
      | Some iqs => check_farkas_refutation iqs fc
      | None => false
      end
  | TWEuf target_pos cc =>
      match collect_euf_lits 0%nat target_pos atoms (tl_clause tl) with
      | Some (prems, Some goal) => check_congruence_cert prems goal cc
      | _ => false
      end
  end.

Definition check_cdcl_cert
  (atoms : list TheoryAtom) (clauses : CNF) (cert : CdclCert) : bool :=
  forallb (check_theory_lemma atoms) (cdcl_lemmas cert)
  && check_rup_cert (clauses ++ map tl_clause (cdcl_lemmas cert)) (cdcl_rup cert).

Lemma clause_to_farkas_ineqs_sound :
  forall atoms cl iqs zenv fenv benv,
    clause_to_farkas_ineqs atoms cl = Some iqs ->
    eval_clause (cdcl_rho zenv fenv benv atoms) cl = false ->
    Forall (eval_ineq zenv) iqs.
Proof.
  intros atoms cl.
  induction cl as [| [v pos] rest IH]; intros iqs zenv fenv benv Hconv Hev; simpl in *.
  - inversion Hconv; subst. constructor.
  - destruct (nth_error atoms v) as [a |] eqn:Hnth; [| discriminate].
    destruct a as [iq | eq_a]; [| discriminate].
    destruct (clause_to_farkas_ineqs atoms rest) as [iqs' |] eqn:Hrec; [| discriminate].
    inversion Hconv; subst; clear Hconv.
    apply orb_false_iff in Hev. destruct Hev as [Hlit Hrest].
    constructor.
    + unfold eval_lit, cdcl_rho in Hlit. simpl in Hlit.
      rewrite Hnth in Hlit. unfold eval_theory_atom_b in Hlit.
      destruct pos; simpl in Hlit.
      * apply Z.leb_gt in Hlit.
        apply eval_ineq_neg_gt. unfold eval_ineq. lia.
      * apply negb_false_iff in Hlit.
        apply Z.leb_le in Hlit. exact Hlit.
    + eapply IH; eauto.
Qed.

Lemma collect_euf_lits_sound :
  forall cl idx target atoms prems opt_goal zenv fenv benv,
    collect_euf_lits idx target atoms cl = Some (prems, opt_goal) ->
    eval_clause (cdcl_rho zenv fenv benv atoms) cl = false ->
    Forall (eval_euf_atom zenv fenv) prems /\
    (forall goal, opt_goal = Some goal -> ~ eval_euf_atom zenv fenv goal).
Proof.
  induction cl as [| [v pos] rest IH]; intros idx target atoms prems opt_goal zenv fenv benv Hcol Hev; simpl in *.
  - inversion Hcol; subst. split; [constructor | intros goal Hnone; discriminate].
  - destruct (nth_error atoms v) as [a |] eqn:Hnth; [| discriminate].
    destruct a as [iq | eq_a]; [discriminate |].
    destruct (collect_euf_lits (S idx) target atoms rest) as [[prems' opt_g'] |] eqn:Hrec; [| discriminate].
    apply orb_false_iff in Hev. destruct Hev as [Hlit Hrest].
    specialize (IH (S idx) target atoms prems' opt_g' zenv fenv benv Hrec Hrest).
    destruct IH as [IHprems IHgoal].
    unfold eval_lit, cdcl_rho in Hlit. simpl in Hlit. rewrite Hnth in Hlit.
    unfold eval_theory_atom_b in Hlit.
    destruct (Nat.eqb idx target) eqn:Hid.
    + destruct pos; [| discriminate].
      destruct opt_g'; [discriminate |].
      inversion Hcol; subst; clear Hcol.
      split; [exact IHprems |].
      intros goal Hsome. inversion Hsome; subst; clear Hsome.
      intro Heq. unfold eval_euf_atom in Heq.
      apply Z.eqb_eq in Heq. rewrite Heq in Hlit. discriminate.
    + destruct pos; [discriminate |].
      inversion Hcol; subst; clear Hcol.
      split; [| exact IHgoal].
      constructor; [| exact IHprems].
      apply negb_false_iff in Hlit. apply Z.eqb_eq in Hlit. exact Hlit.
Qed.

Lemma check_theory_lemma_sound :
  forall atoms tl zenv fenv benv,
    check_theory_lemma atoms tl = true ->
    eval_clause (cdcl_rho zenv fenv benv atoms) (tl_clause tl) = true.
Proof.
  intros atoms [cl w] zenv fenv benv Hchk. simpl.
  destruct (eval_clause (cdcl_rho zenv fenv benv atoms) cl) eqn:Hev; [reflexivity |].
  exfalso.
  unfold check_theory_lemma in Hchk. simpl in *.
  destruct w as [fc | target_pos cc].
  - destruct (clause_to_farkas_ineqs atoms cl) as [iqs |] eqn:Hconv; [| discriminate].
    pose proof (clause_to_farkas_ineqs_sound atoms cl iqs zenv fenv benv Hconv Hev) as Hall.
    eapply check_farkas_refutation_sound; eauto.
  - destruct (collect_euf_lits 0%nat target_pos atoms cl) as [[prems [goal |]] |] eqn:Hcol; try discriminate.
    pose proof (collect_euf_lits_sound cl 0%nat target_pos atoms prems (Some goal) zenv fenv benv Hcol Hev) as [Hall Hneq].
    apply (Hneq goal eq_refl).
    eapply check_congruence_cert_sound; eauto.
Qed.

Lemma eval_cnf_app : forall rho xs ys,
  eval_cnf rho (xs ++ ys) = eval_cnf rho xs && eval_cnf rho ys.
Proof.
  intros rho xs ys.
  induction xs as [| c rest IH]; simpl; [reflexivity | rewrite IH, andb_assoc; reflexivity].
Qed.

Lemma eval_cnf_theory_lemmas : forall lemmas atoms zenv fenv benv,
  forallb (check_theory_lemma atoms) lemmas = true ->
  eval_cnf (cdcl_rho zenv fenv benv atoms) (map tl_clause lemmas) = true.
Proof.
  induction lemmas as [| tl rest IH]; intros atoms zenv fenv benv Hfa; simpl in *; [reflexivity |].
  apply andb_true_iff in Hfa. destruct Hfa as [Htl Hrest].
  rewrite andb_true_iff. split.
  - eapply check_theory_lemma_sound; exact Htl.
  - apply IH; exact Hrest.
Qed.

Theorem check_cdcl_cert_sound :
  forall (atoms : list TheoryAtom) (clauses : CNF) (cert : CdclCert),
    check_cdcl_cert atoms clauses cert = true ->
    forall (zenv : nat -> Z) (fenv : nat -> list Z -> Z) (benv : nat -> bool),
      eval_cnf (cdcl_rho zenv fenv benv atoms) clauses = true ->
      False.
Proof.
  intros atoms clauses [lemmas rup] Hchk zenv fenv benv Hcnf.
  unfold check_cdcl_cert in Hchk. simpl in Hchk.
  apply andb_true_iff in Hchk. destruct Hchk as [Hlem Hrup].
  pose proof (eval_cnf_theory_lemmas lemmas atoms zenv fenv benv Hlem) as Hlem_cnf.
  eapply check_rup_cert_sound; [exact Hrup |].
  rewrite eval_cnf_app, Hcnf, Hlem_cnf. reflexivity.
Qed.

(* ================================================================= *)
(* Part 4C: Fixed-Width Unsigned Bitvectors & Certified Bit-Blasting *)
(* ================================================================= *)

Close Scope Z_scope.
Open Scope N_scope.

Inductive BVExpr : Type :=
| BVVar (id : nat)
| BVConst (val : N)
| BVAdd (e1 e2 : BVExpr)
| BVSub (e1 e2 : BVExpr)
| BVAnd (e1 e2 : BVExpr)
| BVOr  (e1 e2 : BVExpr)
| BVXor (e1 e2 : BVExpr).

Inductive BVPred : Type :=
| BVUle (e1 e2 : BVExpr)
| BVUlt (e1 e2 : BVExpr)
| BVEq  (e1 e2 : BVExpr)
| BVNot (p : BVPred)
| BVImp (p1 p2 : BVPred)
| BVConj (p1 p2 : BVPred).

Definition bv_mod (w : nat) (x : N) : N :=
  x mod (2 ^ N.of_nat w).

Fixpoint eval_bv_expr (w : nat) (env : nat -> N) (e : BVExpr) : N :=
  match e with
  | BVVar id => bv_mod w (env id)
  | BVConst v => bv_mod w v
  | BVAdd e1 e2 => bv_mod w (eval_bv_expr w env e1 + eval_bv_expr w env e2)
  | BVSub e1 e2 =>
      let m := 2 ^ N.of_nat w in
      (eval_bv_expr w env e1 + (m - eval_bv_expr w env e2)) mod m
  | BVAnd e1 e2 => N.land (eval_bv_expr w env e1) (eval_bv_expr w env e2)
  | BVOr e1 e2 => N.lor (eval_bv_expr w env e1) (eval_bv_expr w env e2)
  | BVXor e1 e2 => N.lxor (eval_bv_expr w env e1) (eval_bv_expr w env e2)
  end.

Fixpoint eval_bv_pred (w : nat) (env : nat -> N) (p : BVPred) : bool :=
  match p with
  | BVUle e1 e2 => eval_bv_expr w env e1 <=? eval_bv_expr w env e2
  | BVUlt e1 e2 => eval_bv_expr w env e1 <? eval_bv_expr w env e2
  | BVEq e1 e2 => eval_bv_expr w env e1 =? eval_bv_expr w env e2
  | BVNot p1 => negb (eval_bv_pred w env p1)
  | BVImp p1 p2 => negb (eval_bv_pred w env p1) || eval_bv_pred w env p2
  | BVConj p1 p2 => eval_bv_pred w env p1 && eval_bv_pred w env p2
  end.

Definition b2N (b : bool) : N := if b then 1 else 0.

Fixpoint N_of_bits (bs : list bool) : N :=
  match bs with
  | [] => 0
  | b :: rest => b2N b + 2 * N_of_bits rest
  end.

Fixpoint bits_of_N (w : nat) (x : N) : list bool :=
  match w with
  | O => []
  | S w' => N.odd x :: bits_of_N w' (N.div2 x)
  end.

Lemma bits_of_N_length : forall w x, length (bits_of_N w x) = w.
Proof.
  induction w as [| w' IH]; intro x; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma pow2_S : forall n, (2 ^ N.of_nat (S n) = 2 * 2 ^ N.of_nat n)%N.
Proof.
  intro n. rewrite Nat2N.inj_succ, N.pow_succ_r by lia. lia.
Qed.

Lemma N_of_bits_lt : forall bs, (N_of_bits bs < 2 ^ N.of_nat (length bs))%N.
Proof.
  induction bs as [| b rest IH].
  - simpl. lia.
  - change (length (b :: rest)) with (S (length rest)).
    rewrite pow2_S. unfold N_of_bits; fold N_of_bits. unfold b2N.
    destruct b; lia.
Qed.

Lemma N_of_bits_bits_of_N : forall w x,
  N_of_bits (bits_of_N w x) = bv_mod w x.
Proof.
  induction w as [| w' IH]; intro x; unfold bv_mod.
  - simpl. rewrite N.mod_1_r. reflexivity.
  - simpl bits_of_N. simpl N_of_bits. rewrite IH. unfold bv_mod.
    rewrite pow2_S.
    pose proof (N.div_mod x 2%N ltac:(lia)) as Hdiv2.
    assert (Hodd : (x mod 2)%N = b2N (N.odd x)).
    { rewrite <- N.bit0_mod, N.bit0_odd. destruct (N.odd x); reflexivity. }
    remember (2 ^ N.of_nat w')%N as M eqn:HM.
    assert (HMnz : M <> 0%N) by (subst M; apply N.pow_nonzero; lia).
    assert (HMpos : (0 < M)%N) by (apply N.neq_0_lt_0; exact HMnz).
    pose proof (N.div_mod (N.div2 x) M HMnz) as Hmodw.
    rewrite <- N.div2_div in Hdiv2.
    rewrite Hodd in Hdiv2.
    remember (N.div2 x / M)%N as q eqn:Hq.
    remember (N.div2 x mod M)%N as r eqn:Hr.
    assert (Hx_eq : x = (b2N (N.odd x) + 2 * r + q * (2 * M))%N) by lia.
    assert (Hrem_lt : (b2N (N.odd x) + 2 * r < 2 * M)%N).
    { assert (Hrlt : (r < M)%N) by (subst r; apply N.mod_lt; lia).
      unfold b2N; destruct (N.odd x); lia. }
    replace (x mod (2 * M))%N with ((b2N (N.odd x) + 2 * r + q * (2 * M)) mod (2 * M))%N
      by (rewrite <- Hx_eq; reflexivity).
    rewrite N.Div0.mod_add.
    rewrite N.mod_small by exact Hrem_lt.
    reflexivity.
Qed.

Lemma testbit_bits_of_N : forall w k x,
  (k < w)%nat -> nth k (bits_of_N w x) false = N.testbit x (N.of_nat k).
Proof.
  induction w as [| w' IH]; intros k x Hlt; [lia |].
  destruct k as [| k']; simpl.
  - rewrite N.bit0_odd. reflexivity.
  - rewrite IH by lia.
    rewrite N.testbit_div2.
    f_equal.
    lia.
Qed.

Lemma bits_eq_N_of_bits : forall xs ys,
  length xs = length ys ->
  (forall k, (k < length xs)%nat -> nth k xs false = nth k ys false) ->
  N_of_bits xs = N_of_bits ys.
Proof.
  induction xs as [| x xs' IH]; intros [| y ys'] Hlen Hnth; simpl in *; try discriminate.
  - reflexivity.
  - assert (H0 : x = y) by (apply (Hnth 0%nat); lia).
    subst y.
    assert (Htail : N_of_bits xs' = N_of_bits ys').
    { apply IH; [lia |]. intros k Hk. apply (Hnth (S k)). lia. }
    unfold N_of_bits in *; fold N_of_bits in *.
    rewrite Htail. reflexivity.
Qed.

Lemma N_of_bits_ext_bits : forall w x bs,
  length bs = w ->
  (forall k, (k < w)%nat -> nth k bs false = N.testbit x (N.of_nat k)) ->
  N_of_bits bs = bv_mod w x.
Proof.
  intros w x bs Hlen Hbits.
  rewrite <- N_of_bits_bits_of_N.
  apply bits_eq_N_of_bits; [rewrite bits_of_N_length; exact Hlen |].
  intros k Hk. rewrite Hlen in Hk.
  rewrite Hbits, testbit_bits_of_N by exact Hk. reflexivity.
Qed.

Lemma N_of_bits_bitwise :
  forall f : bool -> bool -> bool,
    f false false = false ->
    forall xs ys,
      length xs = length ys ->
      forall k,
        (k < length xs)%nat ->
        nth k (map (fun '(a, b) => f a b) (combine xs ys)) false =
        f (nth k xs false) (nth k ys false).
Proof.
  intros f Hf xs.
  induction xs as [| x xs' IH]; intros [| y ys'] Hlen k Hk; simpl in *; try discriminate; [lia |].
  destruct k as [| k']; simpl; [reflexivity |].
  apply IH; lia.
Qed.

Lemma bv_mod_lt : forall w x, (bv_mod w x < 2 ^ N.of_nat w)%N.
Proof.
  intros w x. unfold bv_mod.
  apply N.mod_lt. apply N.pow_nonzero. lia.
Qed.

Lemma bv_mod_bitwise : forall w a b,
  (a < 2 ^ N.of_nat w)%N ->
  (b < 2 ^ N.of_nat w)%N ->
  (N.land a b < 2 ^ N.of_nat w)%N /\
  (N.lor a b < 2 ^ N.of_nat w)%N /\
  (N.lxor a b < 2 ^ N.of_nat w)%N.
Proof.
  intros w a b Ha Hb.
  assert (Hspec : forall z, (z < 2 ^ N.of_nat w)%N <-> forall i, (N.of_nat w <= i)%N -> N.testbit z i = false).
  { intro z. split.
    - intros Hz i Hi.
      destruct (N.eq_dec z 0) as [-> | Hz0]; [apply N.bits_0 |].
      apply N.bits_above_log2.
      eapply N.lt_le_trans; [| exact Hi].
      apply N.log2_lt_pow2; lia.
    - intro Hhi.
      destruct (N.eq_dec z 0) as [-> | Hz0]; [apply N.neq_0_lt_0, N.pow_nonzero; lia |].
      apply N.log2_lt_pow2; [lia |].
      destruct (N.lt_ge_cases (N.log2 z) (N.of_nat w)) as [Hlt | Hge]; [exact Hlt |].
      pose proof (N.bit_log2 z Hz0) as Hbit.
      rewrite Hhi in Hbit by exact Hge. discriminate. }
  destruct (Hspec a) as [Ha' _]. specialize (Ha' Ha).
  destruct (Hspec b) as [Hb' _]. specialize (Hb' Hb).
  repeat split; apply Hspec; intros i Hi; rewrite ?N.land_spec, ?N.lor_spec, ?N.lxor_spec, Ha', Hb' by exact Hi; reflexivity.
Qed.

Lemma N_of_bits_land : forall w a b bs,
  (a < 2 ^ N.of_nat w)%N ->
  (b < 2 ^ N.of_nat w)%N ->
  length bs = w ->
  (forall k, (k < w)%nat -> nth k bs false = (N.testbit a (N.of_nat k) && N.testbit b (N.of_nat k))) ->
  N_of_bits bs = N.land a b.
Proof.
  intros w a b bs Ha Hb Hlen Hbits.
  destruct (bv_mod_bitwise w a b Ha Hb) as [Hlt _].
  rewrite <- (N.mod_small (N.land a b) (2 ^ N.of_nat w) Hlt).
  apply (N_of_bits_ext_bits w (N.land a b) bs Hlen).
  intros k Hk. rewrite Hbits by exact Hk. rewrite N.land_spec. reflexivity.
Qed.

Lemma N_of_bits_lor : forall w a b bs,
  (a < 2 ^ N.of_nat w)%N ->
  (b < 2 ^ N.of_nat w)%N ->
  length bs = w ->
  (forall k, (k < w)%nat -> nth k bs false = (N.testbit a (N.of_nat k) || N.testbit b (N.of_nat k))) ->
  N_of_bits bs = N.lor a b.
Proof.
  intros w a b bs Ha Hb Hlen Hbits.
  destruct (bv_mod_bitwise w a b Ha Hb) as [_ [Hlt _]].
  rewrite <- (N.mod_small (N.lor a b) (2 ^ N.of_nat w) Hlt).
  apply (N_of_bits_ext_bits w (N.lor a b) bs Hlen).
  intros k Hk. rewrite Hbits by exact Hk. rewrite N.lor_spec. reflexivity.
Qed.

Lemma N_of_bits_lxor : forall w a b bs,
  (a < 2 ^ N.of_nat w)%N ->
  (b < 2 ^ N.of_nat w)%N ->
  length bs = w ->
  (forall k, (k < w)%nat -> nth k bs false = xorb (N.testbit a (N.of_nat k)) (N.testbit b (N.of_nat k))) ->
  N_of_bits bs = N.lxor a b.
Proof.
  intros w a b bs Ha Hb Hlen Hbits.
  destruct (bv_mod_bitwise w a b Ha Hb) as [_ [_ Hlt]].
  rewrite <- (N.mod_small (N.lxor a b) (2 ^ N.of_nat w) Hlt).
  apply (N_of_bits_ext_bits w (N.lxor a b) bs Hlen).
  intros k Hk. rewrite Hbits by exact Hk. rewrite N.lxor_spec. reflexivity.
Qed.

Lemma N_of_bits_neg_sum : forall bs,
  (N_of_bits bs + N_of_bits (map negb bs) + 1 = 2 ^ N.of_nat (length bs))%N.
Proof.
  induction bs as [| b rest IH].
  - simpl. lia.
  - change (length (b :: rest)) with (S (length rest)).
    rewrite pow2_S, <- IH. unfold N_of_bits; fold N_of_bits. change (map negb (b :: rest)) with (negb b :: map negb rest). unfold N_of_bits; fold N_of_bits.
    destruct b; [replace (b2N true) with 1%N by reflexivity; replace (b2N (negb true)) with 0%N by reflexivity | replace (b2N false) with 0%N by reflexivity; replace (b2N (negb false)) with 1%N by reflexivity]; lia.
Qed.

(* Tseitin Bit-Blaster State and Gate Primitives *)

Record BBState : Type := mkBBState {
  bb_next : nat;
  bb_cnf : CNF;
}.

Definition cnf_vars_lt (lim : nat) (cnf : CNF) : Prop :=
  Forall (fun cl => Forall (fun l => (fst l < lim)%nat) cl) cnf.

Definition eval_wires (rho : nat -> bool) (vs : list nat) : list bool :=
  map rho vs.

Lemma eval_cnf_upd_fresh : forall cnf v b rho,
  cnf_vars_lt v cnf ->
  eval_cnf rho cnf = true ->
  eval_cnf (fun x => if Nat.eqb x v then b else rho x) cnf = true.
Proof.
  intros cnf v b rho Hlt Hev.
  induction cnf as [| cl rest IH]; simpl in *; [reflexivity |].
  inversion Hlt; subst; clear Hlt.
  apply andb_true_iff in Hev. destruct Hev as [Hcl Hrest].
  rewrite andb_true_iff. split; [| apply IH; assumption].
  clear IH Hrest H2.
  induction cl as [| [w pol] cls IHc]; simpl in *; [discriminate |].
  inversion H1; subst; clear H1.
  apply orb_true_iff in Hcl. rewrite orb_true_iff.
  destruct Hcl as [Hl | Hcls].
  - left. unfold eval_lit in *. simpl in *.
    destruct (Nat.eqb w v) eqn:Hw; [apply Nat.eqb_eq in Hw; lia | exact Hl].
  - right. apply IHc; assumption.
Qed.

Lemma cnf_vars_lt_weaken : forall lim1 lim2 cnf,
  (lim1 <= lim2)%nat ->
  cnf_vars_lt lim1 cnf ->
  cnf_vars_lt lim2 cnf.
Proof.
  intros lim1 lim2 cnf Hle Hlt.
  unfold cnf_vars_lt in *.
  eapply Forall_impl; [| exact Hlt].
  intros cl Hcl. eapply Forall_impl; [| exact Hcl].
  intros [w pol] Hl. simpl in *. lia.
Qed.

Lemma eval_wires_upd_fresh : forall vs v b rho,
  Forall (fun u => (u < v)%nat) vs ->
  eval_wires (fun x => if Nat.eqb x v then b else rho x) vs = eval_wires rho vs.
Proof.
  intros vs v b rho Hlt.
  induction vs as [| u rest IH]; simpl in *; [reflexivity |].
  inversion Hlt; subst; clear Hlt.
  destruct (Nat.eqb u v) eqn:Hu; [apply Nat.eqb_eq in Hu; lia |].
  f_equal. apply IH; exact H2.
Qed.

Lemma vars_lt_weaken_list : forall lim1 lim2 vs,
  (lim1 <= lim2)%nat ->
  Forall (fun u => (u < lim1)%nat) vs ->
  Forall (fun u => (u < lim2)%nat) vs.
Proof.
  intros lim1 lim2 vs Hle Hfa.
  induction Hfa; constructor; [lia | assumption].
Qed.

Definition bb_inv (st : BBState) (rho : nat -> bool) : Prop :=
  cnf_vars_lt (bb_next st) (bb_cnf st) /\ eval_cnf rho (bb_cnf st) = true.

Definition bb_alloc_with (st : BBState) (new_clauses : nat -> CNF) : nat * BBState :=
  let v := bb_next st in
  (v, mkBBState (S v) (rev (new_clauses v) ++ bb_cnf st)).

Definition emit_const_wire (b : bool) (st : BBState) : nat * BBState :=
  bb_alloc_with st (fun v => [[(v, b)]]).

Definition emit_not_wire (a : nat) (st : BBState) : nat * BBState :=
  bb_alloc_with st (fun v => [[(v, false); (a, false)]; [(v, true); (a, true)]]).

Definition emit_and_wire (a b : nat) (st : BBState) : nat * BBState :=
  bb_alloc_with st (fun v => [[(v, false); (a, true)]; [(v, false); (b, true)]; [(v, true); (a, false); (b, false)]]).

Definition emit_or_wire (a b : nat) (st : BBState) : nat * BBState :=
  bb_alloc_with st (fun v => [[(v, true); (a, false)]; [(v, true); (b, false)]; [(v, false); (a, true); (b, true)]]).

Definition emit_xor_wire (a b : nat) (st : BBState) : nat * BBState :=
  bb_alloc_with st (fun v =>
    [ [(v, false); (a, false); (b, false)]
    ; [(v, false); (a, true);  (b, true)]
    ; [(v, true);  (a, false); (b, true)]
    ; [(v, true);  (a, true);  (b, false)]
    ]).

Lemma emit_const_ok : forall b st rho,
  bb_inv st rho ->
  let '(v, st') := emit_const_wire b st in
  exists rho',
    bb_inv st' rho' /\
    (v < bb_next st')%nat /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    rho' v = b.
Proof.
  intros b [nxt cnf] rho [Hvars Hcnf]. unfold bb_inv in *; simpl in *; unfold bb_next, bb_cnf in *.
  set (rho' := fun x => if Nat.eqb x nxt then b else rho x).
  exists rho'. repeat split; try lia.
  - apply Forall_cons; [apply Forall_cons; [simpl; lia | apply Forall_nil] |].
    apply cnf_vars_lt_weaken with nxt; [lia | exact Hvars].
  - rewrite andb_true_iff; split.
    + unfold eval_clause, eval_lit, rho'; simpl. rewrite Nat.eqb_refl.
      destruct b; reflexivity.
    + apply eval_cnf_upd_fresh; assumption.
  - intros u Hu. unfold rho'. destruct (Nat.eqb u nxt) eqn:Heq; [apply Nat.eqb_eq in Heq; lia | reflexivity].
  - unfold rho'. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma emit_not_ok : forall a st rho,
  bb_inv st rho ->
  (a < bb_next st)%nat ->
  let '(v, st') := emit_not_wire a st in
  exists rho',
    bb_inv st' rho' /\
    (v < bb_next st')%nat /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    rho' v = negb (rho a).
Proof.
  intros a [nxt cnf] rho [Hvars Hcnf] Ha. unfold bb_inv in *; simpl in *; unfold bb_next, bb_cnf in *.
  set (rho' := fun x => if Nat.eqb x nxt then negb (rho a) else rho x).
  exists rho'.
  assert (Ha_neq : Nat.eqb a nxt = false) by (apply Nat.eqb_neq; lia).
  repeat split.
  - repeat (apply Forall_cons; [repeat (apply Forall_cons; [simpl; lia |]); apply Forall_nil |]).
    apply cnf_vars_lt_weaken with nxt; [lia | exact Hvars].
  - simpl eval_cnf; repeat rewrite andb_true_iff; repeat split; try (apply eval_cnf_upd_fresh; assumption);
    unfold eval_clause, eval_lit, rho'; simpl; rewrite Nat.eqb_refl, Ha_neq; destruct (rho a); reflexivity.
  - lia.
  - lia.
  - intros u Hu. unfold rho'. destruct (Nat.eqb u nxt) eqn:Heq; [apply Nat.eqb_eq in Heq; lia | reflexivity].
  - unfold rho'. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma emit_and_ok : forall a b st rho,
  bb_inv st rho ->
  (a < bb_next st)%nat ->
  (b < bb_next st)%nat ->
  let '(v, st') := emit_and_wire a b st in
  exists rho',
    bb_inv st' rho' /\
    (v < bb_next st')%nat /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    rho' v = (rho a && rho b).
Proof.
  intros a b [nxt cnf] rho [Hvars Hcnf] Ha Hb. unfold bb_inv in *; simpl in *; unfold bb_next, bb_cnf in *.
  set (rho' := fun x => if Nat.eqb x nxt then (rho a && rho b) else rho x).
  exists rho'.
  assert (Ha_neq : Nat.eqb a nxt = false) by (apply Nat.eqb_neq; lia).
  assert (Hb_neq : Nat.eqb b nxt = false) by (apply Nat.eqb_neq; lia).
  repeat split.
  - repeat (apply Forall_cons; [repeat (apply Forall_cons; [simpl; lia |]); apply Forall_nil |]).
    apply cnf_vars_lt_weaken with nxt; [lia | exact Hvars].
  - simpl eval_cnf; repeat rewrite andb_true_iff; repeat split; try (apply eval_cnf_upd_fresh; assumption);
    unfold eval_clause, eval_lit, rho'; simpl; rewrite ?Nat.eqb_refl, ?Ha_neq, ?Hb_neq; destruct (rho a), (rho b); reflexivity.
  - lia.
  - lia.
  - intros u Hu. unfold rho'. destruct (Nat.eqb u nxt) eqn:Heq; [apply Nat.eqb_eq in Heq; lia | reflexivity].
  - unfold rho'. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma emit_or_ok : forall a b st rho,
  bb_inv st rho ->
  (a < bb_next st)%nat ->
  (b < bb_next st)%nat ->
  let '(v, st') := emit_or_wire a b st in
  exists rho',
    bb_inv st' rho' /\
    (v < bb_next st')%nat /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    rho' v = (rho a || rho b).
Proof.
  intros a b [nxt cnf] rho [Hvars Hcnf] Ha Hb. unfold bb_inv in *; simpl in *; unfold bb_next, bb_cnf in *.
  set (rho' := fun x => if Nat.eqb x nxt then (rho a || rho b) else rho x).
  exists rho'.
  assert (Ha_neq : Nat.eqb a nxt = false) by (apply Nat.eqb_neq; lia).
  assert (Hb_neq : Nat.eqb b nxt = false) by (apply Nat.eqb_neq; lia).
  repeat split.
  - repeat (apply Forall_cons; [repeat (apply Forall_cons; [simpl; lia |]); apply Forall_nil |]).
    apply cnf_vars_lt_weaken with nxt; [lia | exact Hvars].
  - simpl eval_cnf; repeat rewrite andb_true_iff; repeat split; try (apply eval_cnf_upd_fresh; assumption);
    unfold eval_clause, eval_lit, rho'; simpl; rewrite ?Nat.eqb_refl, ?Ha_neq, ?Hb_neq; destruct (rho a), (rho b); reflexivity.
  - lia.
  - lia.
  - intros u Hu. unfold rho'. destruct (Nat.eqb u nxt) eqn:Heq; [apply Nat.eqb_eq in Heq; lia | reflexivity].
  - unfold rho'. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma emit_xor_ok : forall a b st rho,
  bb_inv st rho ->
  (a < bb_next st)%nat ->
  (b < bb_next st)%nat ->
  let '(v, st') := emit_xor_wire a b st in
  exists rho',
    bb_inv st' rho' /\
    (v < bb_next st')%nat /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    rho' v = xorb (rho a) (rho b).
Proof.
  intros a b [nxt cnf] rho [Hvars Hcnf] Ha Hb. unfold bb_inv in *; simpl in *; unfold bb_next, bb_cnf in *.
  set (rho' := fun x => if Nat.eqb x nxt then xorb (rho a) (rho b) else rho x).
  exists rho'.
  assert (Ha_neq : Nat.eqb a nxt = false) by (apply Nat.eqb_neq; lia).
  assert (Hb_neq : Nat.eqb b nxt = false) by (apply Nat.eqb_neq; lia).
  repeat split.
  - repeat (apply Forall_cons; [repeat (apply Forall_cons; [simpl; lia |]); apply Forall_nil |]).
    apply cnf_vars_lt_weaken with nxt; [lia | exact Hvars].
  - simpl eval_cnf; repeat rewrite andb_true_iff; repeat split; try (apply eval_cnf_upd_fresh; assumption);
    unfold eval_clause, eval_lit, rho'; simpl; rewrite ?Nat.eqb_refl, ?Ha_neq, ?Hb_neq; destruct (rho a), (rho b); reflexivity.
  - lia.
  - lia.
  - intros u Hu. unfold rho'. destruct (Nat.eqb u nxt) eqn:Heq; [apply Nat.eqb_eq in Heq; lia | reflexivity].
  - unfold rho'. rewrite Nat.eqb_refl. reflexivity.
Qed.

(* Bitwise combinators and Ripple-Carry Adder *)

Fixpoint bb_const_bits (w : nat) (x : N) (st : BBState) : list nat * BBState :=
  match w with
  | O => ([], st)
  | S w' =>
      let '(v, st1) := emit_const_wire (N.odd x) st in
      let '(vs, st2) := bb_const_bits w' (N.div2 x) st1 in
      (v :: vs, st2)
  end.

Lemma eval_wires_ext : forall vs rho1 rho2,
  (forall u, In u vs -> rho1 u = rho2 u) ->
  eval_wires rho1 vs = eval_wires rho2 vs.
Proof.
  intros vs rho1 rho2 Hext.
  induction vs as [| v rest IH]; simpl; [reflexivity |].
  f_equal.
  - apply Hext. left. reflexivity.
  - apply IH. intros u Hu. apply Hext. right. exact Hu.
Qed.

Lemma bb_const_bits_ok : forall w x st rho,
  bb_inv st rho ->
  let '(vs, st') := bb_const_bits w x st in
  exists rho',
    bb_inv st' rho' /\
    Forall (fun u => (u < bb_next st')%nat) vs /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    eval_wires rho' vs = bits_of_N w x.
Proof.
  induction w as [| w' IH]; intros x st rho Hinv.
  - simpl. exists rho. repeat split; try exact (proj1 Hinv); try exact (proj2 Hinv); try exact Hinv; try apply Forall_nil; try lia; try reflexivity.
  - cbn [bb_const_bits].
    destruct (emit_const_wire (N.odd x) st) as [v st1] eqn:Hemit. cbv iota.
    pose proof (emit_const_ok (N.odd x) st rho Hinv) as Hok.
    rewrite Hemit in Hok.
    destruct Hok as [rho1 [Hinv1 [Hv1 [Hle1 [Hext1 Hrv1]]]]].
    destruct (bb_const_bits w' (N.div2 x) st1) as [vs st2] eqn:Hrec. cbv iota.
    specialize (IH (N.div2 x) st1 rho1 Hinv1).
    rewrite Hrec in IH.
    destruct IH as [rho2 [Hinv2 [Hvs2 [Hle2 [Hext2 Hev2]]]]].
    unfold bb_inv in *.
    exists rho2. repeat split.
    + exact (proj1 Hinv2).
    + exact (proj2 Hinv2).
    + apply Forall_cons; [lia | exact Hvs2].
    + lia.
    + intros u Hu. transitivity (rho1 u); [apply Hext2; lia | apply Hext1; exact Hu].
    + simpl. rewrite Hext2 by exact Hv1. rewrite Hrv1, Hev2. reflexivity.
Qed.

Fixpoint bb_not_wires (xs : list nat) (st : BBState) : list nat * BBState :=
  match xs with
  | [] => ([], st)
  | x :: rest =>
      let '(v, st1) := emit_not_wire x st in
      let '(vs, st2) := bb_not_wires rest st1 in
      (v :: vs, st2)
  end.

Lemma bb_not_wires_ok : forall xs st rho,
  bb_inv st rho ->
  Forall (fun u => (u < bb_next st)%nat) xs ->
  let '(vs, st') := bb_not_wires xs st in
  exists rho',
    bb_inv st' rho' /\
    Forall (fun u => (u < bb_next st')%nat) vs /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    eval_wires rho' vs = map negb (eval_wires rho xs).
Proof.
  induction xs as [| x rest IH]; intros st rho Hinv Hxs.
  - simpl. exists rho. repeat split; try exact (proj1 Hinv); try exact (proj2 Hinv); try exact Hinv; try apply Forall_nil; try lia; try reflexivity.
  - cbn [bb_not_wires].
    inversion Hxs as [| ? ? Hx Hrest]; subst; clear Hxs.
    destruct (emit_not_wire x st) as [v st1] eqn:Hemit. cbv iota.
    pose proof (emit_not_ok x st rho Hinv Hx) as Hok.
    rewrite Hemit in Hok.
    destruct Hok as [rho1 [Hinv1 [Hv1 [Hle1 [Hext1 Hrv1]]]]].
    destruct (bb_not_wires rest st1) as [vs st2] eqn:Hrec. cbv iota.
    assert (Hrest1 : Forall (fun u => (u < bb_next st1)%nat) rest)
      by (eapply vars_lt_weaken_list; eauto).
    specialize (IH st1 rho1 Hinv1 Hrest1).
    rewrite Hrec in IH.
    destruct IH as [rho2 [Hinv2 [Hvs2 [Hle2 [Hext2 Hev2]]]]].
    unfold bb_inv in *.
    exists rho2. repeat split.
    + exact (proj1 Hinv2).
    + exact (proj2 Hinv2).
    + apply Forall_cons; [lia | exact Hvs2].
    + lia.
    + intros u Hu. transitivity (rho1 u); [apply Hext2; lia | apply Hext1; exact Hu].
    + simpl. rewrite Hext2 by exact Hv1. rewrite Hrv1, Hev2.
      f_equal. rewrite eval_wires_ext with (rho2 := rho); [reflexivity |].
      intros u Hu. apply Hext1. rewrite Forall_forall in Hrest. apply Hrest; exact Hu.
Qed.

Fixpoint bb_bin_wires
  (gate : nat -> nat -> BBState -> nat * BBState)
  (xs ys : list nat)
  (st : BBState) : list nat * BBState :=
  match xs, ys with
  | x :: xs', y :: ys' =>
      let '(v, st1) := gate x y st in
      let '(vs, st2) := bb_bin_wires gate xs' ys' st1 in
      (v :: vs, st2)
  | _, _ => ([], st)
  end.

Lemma bb_bin_wires_ok :
  forall gate bf xs ys st rho,
    (forall a b st0 rho0,
       bb_inv st0 rho0 ->
       (a < bb_next st0)%nat ->
       (b < bb_next st0)%nat ->
       let '(v, st1) := gate a b st0 in
       exists rho1,
         bb_inv st1 rho1 /\
         (v < bb_next st1)%nat /\
         (bb_next st0 <= bb_next st1)%nat /\
         (forall u, (u < bb_next st0)%nat -> rho1 u = rho0 u) /\
         rho1 v = bf (rho0 a) (rho0 b)) ->
    bb_inv st rho ->
    Forall (fun u => (u < bb_next st)%nat) xs ->
    Forall (fun u => (u < bb_next st)%nat) ys ->
    length xs = length ys ->
    let '(vs, st') := bb_bin_wires gate xs ys st in
    exists rho',
      bb_inv st' rho' /\
      Forall (fun u => (u < bb_next st')%nat) vs /\
      (bb_next st <= bb_next st')%nat /\
      (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
      length vs = length xs /\
      eval_wires rho' vs = map (fun '(a, b) => bf a b) (combine (eval_wires rho xs) (eval_wires rho ys)).
Proof.
  intros gate bf xs.
  induction xs as [| x xs' IH]; intros [| y ys'] st rho Hgate Hinv Hxs Hys Hlen;
  try (simpl in Hlen; discriminate).
  - simpl. exists rho. repeat split; try exact (proj1 Hinv); try exact (proj2 Hinv); try exact Hinv; try apply Forall_nil; try lia; try reflexivity.
  - cbn [bb_bin_wires].
    inversion Hxs as [| ? ? Hx Hxs']; subst; clear Hxs.
    inversion Hys as [| ? ? Hy Hys']; subst; clear Hys.
    destruct (gate x y st) as [v st1] eqn:Hg. cbv iota.
    pose proof (Hgate x y st rho Hinv Hx Hy) as Hok.
    rewrite Hg in Hok.
    destruct Hok as [rho1 [Hinv1 [Hv1 [Hle1 [Hext1 Hrv1]]]]].
    destruct (bb_bin_wires gate xs' ys' st1) as [vs st2] eqn:Hrec. cbv iota.
    assert (Hxs1 : Forall (fun u => (u < bb_next st1)%nat) xs') by (eapply vars_lt_weaken_list; eauto).
    assert (Hys1 : Forall (fun u => (u < bb_next st1)%nat) ys') by (eapply vars_lt_weaken_list; eauto).
    specialize (IH ys' st1 rho1 Hgate Hinv1 Hxs1 Hys1 ltac:(simpl in Hlen; lia)).
    rewrite Hrec in IH.
    destruct IH as [rho2 [Hinv2 [Hvs2 [Hle2 [Hext2 [Hlen2 Hev2]]]]]].
    unfold bb_inv in *.
    exists rho2. repeat split.
    + exact (proj1 Hinv2).
    + exact (proj2 Hinv2).
    + apply Forall_cons; [lia | exact Hvs2].
    + lia.
    + intros u Hu. transitivity (rho1 u); [apply Hext2; lia | apply Hext1; exact Hu].
    + simpl. congruence.
    + simpl. rewrite Hext2 by exact Hv1. rewrite Hrv1, Hev2.
      f_equal.
      rewrite eval_wires_ext with (vs := xs') (rho2 := rho);
        [rewrite eval_wires_ext with (vs := ys') (rho2 := rho); [reflexivity |] |].
      * intros u Hu. apply Hext1. rewrite Forall_forall in Hys'. apply Hys'; exact Hu.
      * intros u Hu. apply Hext1. rewrite Forall_forall in Hxs'. apply Hxs'; exact Hu.
Qed.

Definition emit_full_adder (a b cin : nat) (st : BBState) : nat * nat * BBState :=
  let '(t1, st1) := emit_xor_wire a b st in
  let '(s, st2) := emit_xor_wire t1 cin st1 in
  let '(p1, st3) := emit_and_wire a b st2 in
  let '(p2, st4) := emit_and_wire cin t1 st3 in
  let '(cout, st5) := emit_or_wire p1 p2 st4 in
  (s, cout, st5).

Lemma full_adder_bit_arith : forall x y c,
  (b2N (xorb (xorb x y) c) + 2 * b2N ((x && y) || (c && xorb x y)) =
   b2N x + b2N y + b2N c)%N.
Proof.
  intros [|] [|] [|]; reflexivity.
Qed.

Lemma emit_full_adder_ok : forall a b cin st rho,
  bb_inv st rho ->
  (a < bb_next st)%nat ->
  (b < bb_next st)%nat ->
  (cin < bb_next st)%nat ->
  let '(s, cout, st') := emit_full_adder a b cin st in
  exists rho',
    bb_inv st' rho' /\
    (s < bb_next st')%nat /\
    (cout < bb_next st')%nat /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    rho' s = xorb (xorb (rho a) (rho b)) (rho cin) /\
    rho' cout = ((rho a && rho b) || (rho cin && xorb (rho a) (rho b))).
Proof.
  intros a b cin st rho Hinv Ha Hb Hc. unfold emit_full_adder.
  destruct (emit_xor_wire a b st) as [t1 st1] eqn:E1. cbv iota.
  pose proof (emit_xor_ok a b st rho Hinv Ha Hb) as H1; rewrite E1 in H1.
  destruct H1 as [rho1 [I1 [Vt1 [L1 [X1 Rt1]]]]].

  destruct (emit_xor_wire t1 cin st1) as [s st2] eqn:E2. cbv iota.
  pose proof (emit_xor_ok t1 cin st1 rho1 I1 Vt1 ltac:(lia)) as H2; rewrite E2 in H2.
  destruct H2 as [rho2 [I2 [Vs [L2 [X2 Rs]]]]].

  destruct (emit_and_wire a b st2) as [p1 st3] eqn:E3. cbv iota.
  pose proof (emit_and_ok a b st2 rho2 I2 ltac:(lia) ltac:(lia)) as H3; rewrite E3 in H3.
  destruct H3 as [rho3 [I3 [Vp1 [L3 [X3 Rp1]]]]].

  destruct (emit_and_wire cin t1 st3) as [p2 st4] eqn:E4. cbv iota.
  pose proof (emit_and_ok cin t1 st3 rho3 I3 ltac:(lia) ltac:(lia)) as H4; rewrite E4 in H4.
  destruct H4 as [rho4 [I4 [Vp2 [L4 [X4 Rp2]]]]].

  destruct (emit_or_wire p1 p2 st4) as [cout st5] eqn:E5. cbv iota.
  pose proof (emit_or_ok p1 p2 st4 rho4 I4 ltac:(lia) ltac:(lia)) as H5; rewrite E5 in H5.
  destruct H5 as [rho5 [I5 [Vco [L5 [X5 Rco]]]]].
  unfold bb_inv in *.
  exists rho5.
  assert (Hext5 : forall u, (u < bb_next st)%nat -> rho5 u = rho u).
  { intros u Hu.
    rewrite X5 by lia. rewrite X4 by lia. rewrite X3 by lia. rewrite X2 by lia. rewrite X1 by lia.
    reflexivity. }
  assert (Hra : rho5 a = rho a) by (apply Hext5; exact Ha).
  assert (Hrb : rho5 b = rho b) by (apply Hext5; exact Hb).
  assert (Hrc : rho5 cin = rho cin) by (apply Hext5; exact Hc).
  repeat split; try lia; try exact (proj1 I5); try exact (proj2 I5); try exact Hext5.
  - rewrite (X5 s ltac:(lia)), (X4 s ltac:(lia)), (X3 s ltac:(lia)), Rs, Rt1, (X1 cin ltac:(lia)). reflexivity.
  - rewrite Rco, (X4 p1 ltac:(lia)), Rp1, Rp2, (X3 cin ltac:(lia)), (X2 cin ltac:(lia)), (X1 cin ltac:(lia)), (X3 t1 ltac:(lia)), (X2 t1 ltac:(lia)), Rt1, (X2 a ltac:(lia)), (X2 b ltac:(lia)), (X1 a ltac:(lia)), (X1 b ltac:(lia)). reflexivity.
Qed.

Fixpoint bb_ripple_add (xs ys : list nat) (cin : nat) (st : BBState)
  : list nat * nat * BBState :=
  match xs, ys with
  | x :: xs', y :: ys' =>
      let '(s, cout1, st1) := emit_full_adder x y cin st in
      let '(ss, cout2, st2) := bb_ripple_add xs' ys' cout1 st1 in
      (s :: ss, cout2, st2)
  | _, _ => ([], cin, st)
  end.

Lemma bb_ripple_add_ok : forall xs ys cin st rho,
  bb_inv st rho ->
  Forall (fun u => (u < bb_next st)%nat) xs ->
  Forall (fun u => (u < bb_next st)%nat) ys ->
  (cin < bb_next st)%nat ->
  length xs = length ys ->
  let '(ss, cout, st') := bb_ripple_add xs ys cin st in
  exists rho',
    bb_inv st' rho' /\
    Forall (fun u => (u < bb_next st')%nat) ss /\
    (cout < bb_next st')%nat /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    length ss = length xs /\
    (N_of_bits (eval_wires rho' ss) + 2 ^ N.of_nat (length xs) * b2N (rho' cout) =
     N_of_bits (eval_wires rho xs) + N_of_bits (eval_wires rho ys) + b2N (rho cin))%N.
Proof.
  induction xs as [| x xs' IH]; intros [| y ys'] cin st rho Hinv Hxs Hys Hcin Hlen;
  try (simpl in Hlen; discriminate).
  - simpl. exists rho. repeat split; try exact (proj1 Hinv); try exact (proj2 Hinv); try exact Hinv; try apply Forall_nil; try exact Hcin; try lia; try (intros; reflexivity); try (destruct (rho cin); reflexivity).
  - cbn [bb_ripple_add].
    inversion Hxs as [| ? ? Hx Hxs']; subst; clear Hxs.
    inversion Hys as [| ? ? Hy Hys']; subst; clear Hys.
    destruct (emit_full_adder x y cin st) as [[s cout1] st1] eqn:Hfa. cbv iota.
    pose proof (emit_full_adder_ok x y cin st rho Hinv Hx Hy Hcin) as Hfa_ok.
    rewrite Hfa in Hfa_ok.
    destruct Hfa_ok as [rho1 [I1 [Vs [Vco1 [L1 [X1 [Rs Rco1]]]]]]].
    destruct (bb_ripple_add xs' ys' cout1 st1) as [[ss cout2] st2] eqn:Hrec. cbv iota.
    assert (Hxs1 : Forall (fun u => (u < bb_next st1)%nat) xs') by (eapply vars_lt_weaken_list; eauto).
    assert (Hys1 : Forall (fun u => (u < bb_next st1)%nat) ys') by (eapply vars_lt_weaken_list; eauto).
    specialize (IH ys' cout1 st1 rho1 I1 Hxs1 Hys1 Vco1 ltac:(simpl in Hlen; lia)).
    rewrite Hrec in IH.
    destruct IH as [rho2 [I2 [Hss2 [Vco2 [L2 [X2 [Hlen2 Harith]]]]]]].
    unfold bb_inv in *.
    exists rho2. repeat split.
    + exact (proj1 I2).
    + exact (proj2 I2).
    + apply Forall_cons; [lia | exact Hss2].
    + exact Vco2.
    + lia.
    + intros u Hu. transitivity (rho1 u); [apply X2; lia | apply X1; exact Hu].
    + simpl. congruence.
    + change (eval_wires rho2 (s :: ss)) with (rho2 s :: eval_wires rho2 ss).
      change (eval_wires rho (x :: xs')) with (rho x :: eval_wires rho xs').
      change (eval_wires rho (y :: ys')) with (rho y :: eval_wires rho ys').
      unfold N_of_bits; fold N_of_bits.
      rewrite (X2 s ltac:(lia)), Rs.
      rewrite Rco1 in Harith.
      change (length (x :: xs')) with (S (length xs')).
      rewrite pow2_S, <- N.mul_assoc.
      rewrite (eval_wires_ext xs' rho1 rho) in Harith
        by (intros u Hu; apply X1; rewrite Forall_forall in Hxs'; apply Hxs'; exact Hu).
      rewrite (eval_wires_ext ys' rho1 rho) in Harith
        by (intros u Hu; apply X1; rewrite Forall_forall in Hys'; apply Hys'; exact Hu).
      pose proof (full_adder_bit_arith (rho x) (rho y) (rho cin)) as Hbit.
      remember (2 ^ N.of_nat (length xs') * b2N (rho2 cout2))%N as T.
      lia.
Qed.

Definition bb_ule_wires (xs ys : list nat) (st : BBState) : nat * BBState :=
  (* xs <= ys iff carry_out(ys + ~xs + 1) = true *)
  let '(not_xs, st1) := bb_not_wires xs st in
  let '(cone, st2) := emit_const_wire true st1 in
  let '(_, cout, st3) := bb_ripple_add ys not_xs cone st2 in
  (cout, st3).

Lemma bb_ule_wires_ok : forall w xs ys st rho,
  bb_inv st rho ->
  Forall (fun u => (u < bb_next st)%nat) xs ->
  Forall (fun u => (u < bb_next st)%nat) ys ->
  length xs = w ->
  length ys = w ->
  let '(v, st') := bb_ule_wires xs ys st in
  exists rho',
    bb_inv st' rho' /\
    (v < bb_next st')%nat /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    rho' v = (N_of_bits (eval_wires rho xs) <=? N_of_bits (eval_wires rho ys))%N.
Proof.
  intros w xs ys st rho Hinv Hxs Hys Hlx Hly. unfold bb_ule_wires.
  destruct (bb_not_wires xs st) as [nxs st1] eqn:En. cbv iota.
  pose proof (bb_not_wires_ok xs st rho Hinv Hxs) as Hn; rewrite En in Hn.
  destruct Hn as [rho1 [I1 [Vnxs [L1 [X1 Rnxs]]]]].
  destruct (emit_const_wire true st1) as [cone st2] eqn:Ec. cbv iota.
  pose proof (emit_const_ok true st1 rho1 I1) as Hc; rewrite Ec in Hc.
  destruct Hc as [rho2 [I2 [Vcone [L2 [X2 Rcone]]]]].
  destruct (bb_ripple_add ys nxs cone st2) as [[ss cout] st3] eqn:Ha. cbv iota.
  assert (Hlen_nxs : length nxs = w).
  { pose proof (f_equal (@length bool) Rnxs) as Hl.
    unfold eval_wires in Hl. rewrite !length_map in Hl. congruence. }
  assert (Hys2 : Forall (fun u => (u < bb_next st2)%nat) ys) by (eapply vars_lt_weaken_list; [| exact Hys]; lia).
  assert (Hnxs2 : Forall (fun u => (u < bb_next st2)%nat) nxs) by (eapply vars_lt_weaken_list; [| exact Vnxs]; lia).
  pose proof (bb_ripple_add_ok ys nxs cone st2 rho2 I2 Hys2 Hnxs2 Vcone ltac:(lia)) as Hra.
  rewrite Ha in Hra.
  destruct Hra as [rho3 [I3 [Hss3 [Vcout [L3 [X3 [Hlens Harith]]]]]]].
  unfold bb_inv in *.
  exists rho3. repeat split; try lia; try exact (proj1 I3); try exact (proj2 I3).
  - intros u Hu. rewrite X3 by lia. rewrite X2 by lia. apply X1; exact Hu.
  - rewrite eval_wires_ext with (vs := ys) (rho2 := rho) in Harith;
      [| intros u Hu; rewrite Forall_forall in Hys; pose proof (Hys u Hu); rewrite X2 by lia; apply X1; exact ltac:(assumption)].
    rewrite eval_wires_ext with (vs := nxs) (rho2 := rho1) in Harith;
      [| intros u Hu; apply X2; rewrite Forall_forall in Vnxs; apply Vnxs; exact Hu].
    rewrite Rnxs, Rcone in Harith.
    pose proof (N_of_bits_neg_sum (eval_wires rho xs)) as Hnegsum.
    assert (Hlen_ev : length (eval_wires rho xs) = w) by (unfold eval_wires; rewrite length_map; exact Hlx).
    rewrite Hlen_ev in Hnegsum.
    assert (Hss_lt : (N_of_bits (eval_wires rho3 ss) < 2 ^ N.of_nat w)%N).
    { pose proof (N_of_bits_lt (eval_wires rho3 ss)) as Hlt.
      unfold eval_wires in *. rewrite length_map, Hlens, Hly in Hlt. exact Hlt. }
    rewrite Hly in Harith.
    remember (N_of_bits (eval_wires rho xs)) as A.
    remember (N_of_bits (eval_wires rho ys)) as B.
    remember (N_of_bits (eval_wires rho3 ss)) as S.
    replace (b2N true) with 1%N in * by reflexivity.
    destruct (A <=? B)%N eqn:Hcmp; destruct (rho3 cout) eqn:Hco.
    + reflexivity.
    + apply N.leb_le in Hcmp. replace (b2N false) with 0%N in * by reflexivity. exfalso. lia.
    + apply N.leb_gt in Hcmp. replace (b2N true) with 1%N in * by reflexivity. exfalso. lia.
    + reflexivity.
Qed.

Definition bb_xnor_wire (a b : nat) (st : BBState) : nat * BBState :=
  let '(x, st1) := emit_xor_wire a b st in
  emit_not_wire x st1.

Fixpoint bb_all_and (ws : list nat) (acc : nat) (st : BBState) : nat * BBState :=
  match ws with
  | [] => (acc, st)
  | v :: rest =>
      let '(acc', st1) := emit_and_wire acc v st in
      bb_all_and rest acc' st1
  end.

Definition bb_eq_wires (xs ys : list nat) (st : BBState) : nat * BBState :=
  let '(eq_bits, st1) := bb_bin_wires bb_xnor_wire xs ys st in
  let '(t, st2) := emit_const_wire true st1 in
  bb_all_and eq_bits t st2.

Lemma bb_xnor_ok : forall a b st rho,
  bb_inv st rho ->
  (a < bb_next st)%nat ->
  (b < bb_next st)%nat ->
  let '(v, st') := bb_xnor_wire a b st in
  exists rho',
    bb_inv st' rho' /\
    (v < bb_next st')%nat /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    rho' v = Bool.eqb (rho a) (rho b).
Proof.
  intros a b st rho Hinv Ha Hb. unfold bb_xnor_wire.
  destruct (emit_xor_wire a b st) as [x st1] eqn:Ex. cbv iota.
  pose proof (emit_xor_ok a b st rho Hinv Ha Hb) as Hx; rewrite Ex in Hx.
  destruct Hx as [rho1 [I1 [Vx [L1 [X1 Rx]]]]].
  destruct (emit_not_wire x st1) as [v st2] eqn:En. cbv iota.
  pose proof (emit_not_ok x st1 rho1 I1 Vx) as Hn; rewrite En in Hn.
  destruct Hn as [rho2 [I2 [Vv [L2 [X2 Rv]]]]].
  unfold bb_inv in *.
  exists rho2. repeat split; try lia; try exact (proj1 I2); try exact (proj2 I2).
  - intros u Hu. rewrite X2 by lia. apply X1; exact Hu.
  - rewrite Rv, Rx. destruct (rho a), (rho b); reflexivity.
Qed.

Fixpoint all_eqb (xs ys : list bool) : bool :=
  match xs, ys with
  | [], [] => true
  | a :: xs', b :: ys' => Bool.eqb a b && all_eqb xs' ys'
  | _, _ => false
  end.

Lemma all_eqb_spec : forall xs ys,
  length xs = length ys ->
  all_eqb xs ys = true <-> xs = ys.
Proof.
  induction xs as [| x xs' IH]; intros [| y ys'] Hlen; simpl in *; try discriminate.
  - split; reflexivity.
  - rewrite andb_true_iff, eqb_true_iff, IH by lia.
    split; [intros [-> ->]; reflexivity | intro H; inversion H; split; reflexivity].
Qed.

Lemma bb_all_and_ok : forall ws acc st rho,
  bb_inv st rho ->
  Forall (fun u => (u < bb_next st)%nat) ws ->
  (acc < bb_next st)%nat ->
  let '(v, st') := bb_all_and ws acc st in
  exists rho',
    bb_inv st' rho' /\
    (v < bb_next st')%nat /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    rho' v = (rho acc && forallb (fun b => b) (eval_wires rho ws)).
Proof.
  induction ws as [| w rest IH]; intros acc st rho Hinv Hws Hacc.
  - simpl. exists rho. repeat split; try exact (proj1 Hinv); try exact (proj2 Hinv); try exact Hinv; try exact Hacc; try lia; try (rewrite andb_true_r; reflexivity); try reflexivity.
  - cbn [bb_all_and].
    inversion Hws as [| ? ? Hw Hrest]; subst; clear Hws.
    destruct (emit_and_wire acc w st) as [acc' st1] eqn:Ea. cbv iota.
    pose proof (emit_and_ok acc w st rho Hinv Hacc Hw) as Ha; rewrite Ea in Ha.
    destruct Ha as [rho1 [I1 [Vacc' [L1 [X1 Ra]]]]].
    destruct (bb_all_and rest acc' st1) as [v st2] eqn:Hrec. cbv iota.
    assert (Hrest1 : Forall (fun u => (u < bb_next st1)%nat) rest) by (eapply vars_lt_weaken_list; eauto).
    specialize (IH acc' st1 rho1 I1 Hrest1 Vacc').
    rewrite Hrec in IH.
    destruct IH as [rho2 [I2 [Vv [L2 [X2 Rv]]]]].
    unfold bb_inv in *.
    exists rho2. repeat split; try lia; try exact (proj1 I2); try exact (proj2 I2).
    + intros u Hu. rewrite X2 by lia. apply X1; exact Hu.
    + rewrite Rv, Ra.
      rewrite eval_wires_ext with (vs := rest) (rho2 := rho);
        [| intros u Hu; apply X1; rewrite Forall_forall in Hrest; apply Hrest; exact Hu].
      change (eval_wires rho (w :: rest)) with (rho w :: eval_wires rho rest).
      simpl forallb. destruct (rho acc), (rho w); simpl; reflexivity.
Qed.

Lemma N_of_bits_inj : forall xs ys,
  length xs = length ys ->
  N_of_bits xs = N_of_bits ys ->
  xs = ys.
Proof.
  induction xs as [| x xs' IH]; intros [| y ys'] Hlen Heq; try (simpl in Hlen; discriminate); [reflexivity |].
  unfold N_of_bits in Heq; fold N_of_bits in Heq; unfold b2N in Heq.
  assert (Hx : x = y) by (destruct x, y; try reflexivity; lia).
  subst y. f_equal. apply IH; [simpl in Hlen; lia | lia].
Qed.

Lemma bb_eq_wires_ok : forall w xs ys st rho,
  bb_inv st rho ->
  Forall (fun u => (u < bb_next st)%nat) xs ->
  Forall (fun u => (u < bb_next st)%nat) ys ->
  length xs = w ->
  length ys = w ->
  let '(v, st') := bb_eq_wires xs ys st in
  exists rho',
    bb_inv st' rho' /\
    (v < bb_next st')%nat /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    rho' v = (N_of_bits (eval_wires rho xs) =? N_of_bits (eval_wires rho ys))%N.
Proof.
  intros w xs ys st rho Hinv Hxs Hys Hlx Hly. unfold bb_eq_wires.
  destruct (bb_bin_wires bb_xnor_wire xs ys st) as [eq_bits st1] eqn:Eb. cbv iota.
  pose proof (bb_bin_wires_ok bb_xnor_wire Bool.eqb xs ys st rho bb_xnor_ok Hinv Hxs Hys ltac:(lia)) as Hb.
  rewrite Eb in Hb.
  destruct Hb as [rho1 [I1 [Heqb [L1 [X1 [Hlen_eq Rev]]]]]].
  destruct (emit_const_wire true st1) as [cone st2] eqn:Ec. cbv iota.
  pose proof (emit_const_ok true st1 rho1 I1) as Hc; rewrite Ec in Hc.
  destruct Hc as [rho2 [I2 [Vcone [L2 [X2 Rcone]]]]].
  destruct (bb_all_and eq_bits cone st2) as [v st3] eqn:Ea. cbv iota.
  assert (Heqb2 : Forall (fun u => (u < bb_next st2)%nat) eq_bits) by (eapply vars_lt_weaken_list; [| exact Heqb]; lia).
  pose proof (bb_all_and_ok eq_bits cone st2 rho2 I2 Heqb2 Vcone) as Ha.
  rewrite Ea in Ha.
  destruct Ha as [rho3 [I3 [Vv [L3 [X3 Rv]]]]].
  unfold bb_inv in *.
  exists rho3. repeat split; try lia; try exact (proj1 I3); try exact (proj2 I3).
  - intros u Hu. rewrite X3 by lia. rewrite X2 by lia. apply X1; exact Hu.
  - rewrite Rv, Rcone. simpl.
    rewrite eval_wires_ext with (vs := eq_bits) (rho2 := rho1);
      [| intros u Hu; apply X2; rewrite Forall_forall in Heqb; apply Heqb; exact Hu].
    rewrite Rev.
    assert (Hlen_ev : length (eval_wires rho xs) = length (eval_wires rho ys))
      by (unfold eval_wires; rewrite !length_map; lia).
    assert (Hfold : forallb (fun b : bool => b) (map (fun '(a, b) => Bool.eqb a b) (combine (eval_wires rho xs) (eval_wires rho ys))) =
                    all_eqb (eval_wires rho xs) (eval_wires rho ys)).
    { clear -Hlen_ev.
      generalize dependent (eval_wires rho ys).
      induction (eval_wires rho xs) as [| a r1 IHr]; intros [| b r2] Hl; simpl in *; try discriminate; [reflexivity |].
      f_equal. apply IHr. lia. }
    rewrite Hfold.
    destruct ((N_of_bits (eval_wires rho xs) =? N_of_bits (eval_wires rho ys))%N) eqn:Hneq;
    destruct (all_eqb (eval_wires rho xs) (eval_wires rho ys)) eqn:Hall; try reflexivity.
    + apply N.eqb_eq in Hneq.
      apply N_of_bits_inj in Hneq; [| exact Hlen_ev].
      apply all_eqb_spec in Hneq; [| exact Hlen_ev].
      rewrite Hneq in Hall. discriminate.
    + apply all_eqb_spec in Hall; [| exact Hlen_ev].
      rewrite Hall, N.eqb_refl in Hneq. discriminate.
Qed.

Fixpoint max_bv_var_expr (e : BVExpr) : nat :=
  match e with
  | BVVar id => S id
  | BVConst _ => O
  | BVAdd e1 e2 | BVSub e1 e2 | BVAnd e1 e2 | BVOr e1 e2 | BVXor e1 e2 =>
      Nat.max (max_bv_var_expr e1) (max_bv_var_expr e2)
  end.

Fixpoint max_bv_var_pred (p : BVPred) : nat :=
  match p with
  | BVUle e1 e2 | BVUlt e1 e2 | BVEq e1 e2 =>
      Nat.max (max_bv_var_expr e1) (max_bv_var_expr e2)
  | BVNot p1 => max_bv_var_pred p1
  | BVImp p1 p2 | BVConj p1 p2 =>
      Nat.max (max_bv_var_pred p1) (max_bv_var_pred p2)
  end.

Fixpoint var_wire_list (base k w : nat) : list nat :=
  match w with
  | O => []
  | S w' => (base + k)%nat :: var_wire_list base (S k) w'
  end.

Lemma var_wire_list_length : forall base k w,
  length (var_wire_list base k w) = w.
Proof.
  intros base k w. revert k.
  induction w as [| w' IH]; intro k; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma var_wire_list_lt : forall base k w lim,
  (base + k + w <= lim)%nat ->
  Forall (fun u => (u < lim)%nat) (var_wire_list base k w).
Proof.
  intros base k w lim. revert k.
  induction w as [| w' IH]; intros k Hle; simpl; constructor; [lia | apply IH; lia].
Qed.

Definition bv_init_rho (w : nat) (env : nat -> N) (u : nat) : bool :=
  match w with
  | O => false
  | S _ => N.testbit (env (u / w)%nat) (N.of_nat (u mod w))
  end.

Lemma var_wire_list_eval_bits : forall w rem k id env,
  (k + rem <= w)%nat ->
  eval_wires (bv_init_rho w env) (var_wire_list (id * w) k rem) =
  bits_of_N rem (N.shiftr (env id) (N.of_nat k)).
Proof.
  intros w rem. induction rem as [| r' IH]; intros k id env Hle; simpl; [reflexivity |].
  destruct w as [| w']; [lia |].
  f_equal.
  - unfold bv_init_rho.
    assert (Hdiv : ((id * S w' + k) / S w' = id)%nat).
    { rewrite Nat.add_comm, Nat.div_add, Nat.div_small by lia. lia. }
    assert (Hmod : ((id * S w' + k) mod S w' = k)%nat).
    { rewrite Nat.add_comm, Nat.Div0.mod_add. apply Nat.mod_small; lia. }
    rewrite Hdiv, Hmod, <- N.bit0_odd, N.shiftr_spec by lia.
    rewrite N.add_0_l. reflexivity.
  - rewrite IH by lia.
    replace (N.div2 (N.shiftr (env id) (N.of_nat k))) with (N.shiftr (env id) (N.of_nat (S k))).
    + reflexivity.
    + rewrite N.div2_div, !N.shiftr_div_pow2.
      rewrite N.Div0.div_div by (try lia; apply N.pow_nonzero; lia).
      f_equal.
      replace (N.of_nat (S k)) with (N.of_nat k + 1)%N by lia.
      rewrite N.pow_add_r, N.pow_1_r. reflexivity.
Qed.

Fixpoint bb_bv_expr (w : nat) (e : BVExpr) (st : BBState) : list nat * BBState :=
  match e with
  | BVVar id => (var_wire_list (id * w) 0 w, st)
  | BVConst v => bb_const_bits w v st
  | BVAdd e1 e2 =>
      let '(ws1, st1) := bb_bv_expr w e1 st in
      let '(ws2, st2) := bb_bv_expr w e2 st1 in
      let '(czero, st3) := emit_const_wire false st2 in
      let '(sum_ws, _, st4) := bb_ripple_add ws1 ws2 czero st3 in
      (sum_ws, st4)
  | BVSub e1 e2 =>
      let '(ws1, st1) := bb_bv_expr w e1 st in
      let '(ws2, st2) := bb_bv_expr w e2 st1 in
      let '(nws2, st3) := bb_not_wires ws2 st2 in
      let '(cone, st4) := emit_const_wire true st3 in
      let '(diff_ws, _, st5) := bb_ripple_add ws1 nws2 cone st4 in
      (diff_ws, st5)
  | BVAnd e1 e2 =>
      let '(ws1, st1) := bb_bv_expr w e1 st in
      let '(ws2, st2) := bb_bv_expr w e2 st1 in
      bb_bin_wires emit_and_wire ws1 ws2 st2
  | BVOr e1 e2 =>
      let '(ws1, st1) := bb_bv_expr w e1 st in
      let '(ws2, st2) := bb_bv_expr w e2 st1 in
      bb_bin_wires emit_or_wire ws1 ws2 st2
  | BVXor e1 e2 =>
      let '(ws1, st1) := bb_bv_expr w e1 st in
      let '(ws2, st2) := bb_bv_expr w e2 st1 in
      bb_bin_wires emit_xor_wire ws1 ws2 st2
  end.

Lemma bv_sub_mod_neg : forall w a b,
  (a < 2 ^ N.of_nat w)%N ->
  (b < 2 ^ N.of_nat w)%N ->
  forall sum cout,
    (sum < 2 ^ N.of_nat w)%N ->
    (sum + 2 ^ N.of_nat w * b2N cout = a + (2 ^ N.of_nat w - 1 - b) + 1)%N ->
    sum = ((a + (2 ^ N.of_nat w - b)) mod (2 ^ N.of_nat w))%N.
Proof.
  intros w a b Ha Hb sum cout Hsum Heq.
  remember (2 ^ N.of_nat w)%N as M eqn:HM.
  assert (HMnz : M <> 0%N) by (subst M; apply N.pow_nonzero; lia).
  assert (Heq' : (sum + b2N cout * M = a + (M - b))%N) by (destruct cout; unfold b2N in *; lia).
  replace sum with (((a + (M - b)) mod M)%N) by (rewrite <- Heq', N.Div0.mod_add, N.mod_small; [reflexivity | exact Hsum]).
  reflexivity.
Qed.

Lemma bv_add_mod_id : forall w a b,
  (a < 2 ^ N.of_nat w)%N ->
  (b < 2 ^ N.of_nat w)%N ->
  forall sum cout,
    (sum < 2 ^ N.of_nat w)%N ->
    (sum + 2 ^ N.of_nat w * b2N cout = a + b + 0)%N ->
    sum = bv_mod w (a + b).
Proof.
  intros w a b Ha Hb sum cout Hsum Heq.
  unfold bv_mod.
  remember (2 ^ N.of_nat w)%N as M eqn:HM.
  assert (HMnz : M <> 0%N) by (subst M; apply N.pow_nonzero; lia).
  assert (Heq' : (sum + b2N cout * M = a + b)%N) by (destruct cout; unfold b2N in *; lia).
  rewrite <- Heq', N.Div0.mod_add.
  apply eq_sym, N.mod_small. exact Hsum.
Qed.

Lemma eval_bv_expr_lt : forall w env e,
  (eval_bv_expr w env e < 2 ^ N.of_nat w)%N.
Proof.
  intros w env e. induction e; simpl.
  - apply bv_mod_lt.
  - apply bv_mod_lt.
  - apply bv_mod_lt.
  - apply N.mod_lt. apply N.pow_nonzero. lia.
  - apply (proj1 (bv_mod_bitwise w _ _ IHe1 IHe2)).
  - apply (proj1 (proj2 (bv_mod_bitwise w _ _ IHe1 IHe2))).
  - apply (proj2 (proj2 (bv_mod_bitwise w _ _ IHe1 IHe2))).
Qed.

Lemma testbit_N_of_bits : forall bs j,
  (j < length bs)%nat ->
  N.testbit (N_of_bits bs) (N.of_nat j) = nth j bs false.
Proof.
  intros bs j Hj.
  pose proof (N_of_bits_lt bs) as Hlt.
  assert (Hbs : bits_of_N (length bs) (N_of_bits bs) = bs).
  { apply N_of_bits_inj; [apply bits_of_N_length | rewrite N_of_bits_bits_of_N; unfold bv_mod; rewrite N.mod_small by exact Hlt; reflexivity]. }
  rewrite <- Hbs at 2.
  rewrite testbit_bits_of_N by exact Hj.
  reflexivity.
Qed.

Lemma bb_bv_expr_ok : forall w env e st rho st0_nxt,
    (w * max_bv_var_expr e <= st0_nxt)%nat ->
    (st0_nxt <= bb_next st)%nat ->
    (forall u, (u < w * max_bv_var_expr e)%nat -> rho u = bv_init_rho w env u) ->
    bb_inv st rho ->
    let '(ws, st') := bb_bv_expr w e st in
    exists rho',
      bb_inv st' rho' /\
      Forall (fun u => (u < bb_next st')%nat) ws /\
      (bb_next st <= bb_next st')%nat /\
      (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
      length ws = w /\
      N_of_bits (eval_wires rho' ws) = eval_bv_expr w env e.
Proof.
  intros w env e.
  induction e; intros st rho st0_nxt Hle_in Hst0 Hinit Hinv; cbn [bb_bv_expr eval_bv_expr max_bv_var_expr] in *.
  - exists rho. unfold bb_inv in *. repeat split; try exact (proj1 Hinv); try exact (proj2 Hinv); try lia.
    + apply var_wire_list_lt. nia.
    + apply var_wire_list_length.
    + rewrite eval_wires_ext with (rho2 := bv_init_rho w env).
      * rewrite var_wire_list_eval_bits by lia.
        rewrite N.shiftr_0_r, N_of_bits_bits_of_N. reflexivity.
      * intros u Hu. apply Hinit.
        pose proof (var_wire_list_lt (id * w) 0 w (w * S id) ltac:(nia)) as Hlt.
        rewrite Forall_forall in Hlt. apply Hlt; exact Hu.
  - destruct (bb_const_bits w val st) as [vs st'] eqn:Hc. cbv iota.
    pose proof (bb_const_bits_ok w val st rho Hinv) as Hok; rewrite Hc in Hok.
    destruct Hok as [rho' [I' [Vvs [L' [X' Ev']]]]].
    unfold bb_inv in *.
    exists rho'. repeat split; try exact (proj1 I'); try exact (proj2 I'); try exact Vvs; try exact L'; try exact X'.
    + unfold eval_wires in Ev'. apply f_equal with (f := @length bool) in Ev'.
      rewrite length_map, bits_of_N_length in Ev'. exact Ev'.
    + rewrite Ev', N_of_bits_bits_of_N. reflexivity.
  - (* BVAdd *)
    destruct (bb_bv_expr w e1 st) as [ws1 st1] eqn:Ee1. cbv iota.
    specialize (IHe1 st rho (w * max_bv_var_expr e1)%nat ltac:(nia) ltac:(nia)
                ltac:(intros u Hu; apply Hinit; nia) Hinv).
    rewrite Ee1 in IHe1.
    destruct IHe1 as [rho1 [I1 [V1 [L1 [X1 [Len1 Ev1]]]]]].
    destruct (bb_bv_expr w e2 st1) as [ws2 st2] eqn:Ee2. cbv iota.
    assert (Hinit1 : forall u, (u < w * max_bv_var_expr e2)%nat -> rho1 u = bv_init_rho w env u).
    { intros u Hu. rewrite X1 by nia. apply Hinit. nia. }
    specialize (IHe2 st1 rho1 (w * max_bv_var_expr e2)%nat ltac:(nia) ltac:(nia) Hinit1 I1).
    rewrite Ee2 in IHe2.
    destruct IHe2 as [rho2 [I2 [V2 [L2 [X2 [Len2 Ev2]]]]]].
    destruct (emit_const_wire false st2) as [czero st3] eqn:Ec. cbv iota.
    pose proof (emit_const_ok false st2 rho2 I2) as Hc; rewrite Ec in Hc.
    destruct Hc as [rho3 [I3 [Vz [L3 [X3 Rz]]]]].
    destruct (bb_ripple_add ws1 ws2 czero st3) as [[sum_ws cout] st4] eqn:Hr. cbv iota.
    assert (V1_3 : Forall (fun u => (u < bb_next st3)%nat) ws1) by (eapply vars_lt_weaken_list; [| exact V1]; lia).
    assert (V2_3 : Forall (fun u => (u < bb_next st3)%nat) ws2) by (eapply vars_lt_weaken_list; [| exact V2]; lia).
    pose proof (bb_ripple_add_ok ws1 ws2 czero st3 rho3 I3 V1_3 V2_3 Vz ltac:(lia)) as Hra.
    rewrite Hr in Hra.
    destruct Hra as [rho4 [I4 [Vs4 [Vco [L4 [X4 [LenS Harith]]]]]]].
    unfold bb_inv in *.
    exists rho4. repeat split; try lia; try exact (proj1 I4); try exact (proj2 I4); try exact Vs4.
    + intros u Hu. rewrite X4 by lia. rewrite X3 by lia. rewrite X2 by lia. apply X1; exact Hu.
    + rewrite eval_wires_ext with (vs := ws1) (rho2 := rho1) in Harith;
        [rewrite eval_wires_ext with (vs := ws2) (rho2 := rho2) in Harith |].
      * rewrite Ev1, Ev2, Rz, Len1 in Harith.
        apply (bv_add_mod_id w (eval_bv_expr w env e1) (eval_bv_expr w env e2)
                 (eval_bv_expr_lt w env e1) (eval_bv_expr_lt w env e2)
                 (N_of_bits (eval_wires rho4 sum_ws)) (rho4 cout)).
        { pose proof (N_of_bits_lt (eval_wires rho4 sum_ws)) as Hs.
          unfold eval_wires in Hs. rewrite length_map, LenS, Len1 in Hs. exact Hs. }
        { replace (b2N false) with 0%N in Harith by reflexivity. exact Harith. }
      * intros u Hu. apply X3. rewrite Forall_forall in V2; apply V2; exact Hu.
      * intros u Hu. rewrite X3 by (rewrite Forall_forall in V1; pose proof (V1 u Hu); lia).
        apply X2. rewrite Forall_forall in V1; apply V1; exact Hu.
  - (* BVSub *)
    destruct (bb_bv_expr w e1 st) as [ws1 st1] eqn:Ee1. cbv iota.
    specialize (IHe1 st rho (w * max_bv_var_expr e1)%nat ltac:(nia) ltac:(nia)
                ltac:(intros u Hu; apply Hinit; nia) Hinv).
    rewrite Ee1 in IHe1.
    destruct IHe1 as [rho1 [I1 [V1 [L1 [X1 [Len1 Ev1]]]]]].
    destruct (bb_bv_expr w e2 st1) as [ws2 st2] eqn:Ee2. cbv iota.
    assert (Hinit1 : forall u, (u < w * max_bv_var_expr e2)%nat -> rho1 u = bv_init_rho w env u).
    { intros u Hu. rewrite X1 by nia. apply Hinit. nia. }
    specialize (IHe2 st1 rho1 (w * max_bv_var_expr e2)%nat ltac:(nia) ltac:(nia) Hinit1 I1).
    rewrite Ee2 in IHe2.
    destruct IHe2 as [rho2 [I2 [V2 [L2 [X2 [Len2 Ev2]]]]]].
    destruct (bb_not_wires ws2 st2) as [nws2 st3] eqn:En. cbv iota.
    pose proof (bb_not_wires_ok ws2 st2 rho2 I2 V2) as Hn; rewrite En in Hn.
    destruct Hn as [rho3 [I3 [Vn2 [L3 [X3 Rn2]]]]].
    destruct (emit_const_wire true st3) as [cone st4] eqn:Ec. cbv iota.
    pose proof (emit_const_ok true st3 rho3 I3) as Hc; rewrite Ec in Hc.
    destruct Hc as [rho4 [I4 [Vco [L4 [X4 Rco]]]]].
    destruct (bb_ripple_add ws1 nws2 cone st4) as [[diff_ws cout] st5] eqn:Hr. cbv iota.
    assert (Len_n2 : length nws2 = w).
    { pose proof (f_equal (@length bool) Rn2) as Hl.
      unfold eval_wires in Hl. rewrite !length_map, Len2 in Hl. exact Hl. }
    assert (V1_4 : Forall (fun u => (u < bb_next st4)%nat) ws1) by (eapply vars_lt_weaken_list; [| exact V1]; lia).
    assert (Vn2_4 : Forall (fun u => (u < bb_next st4)%nat) nws2) by (eapply vars_lt_weaken_list; [| exact Vn2]; lia).
    pose proof (bb_ripple_add_ok ws1 nws2 cone st4 rho4 I4 V1_4 Vn2_4 Vco ltac:(lia)) as Hra.
    rewrite Hr in Hra.
    destruct Hra as [rho5 [I5 [Vd5 [Vcout [L5 [X5 [LenD Harith]]]]]]].
    unfold bb_inv in *.
    exists rho5. repeat split; try lia; try exact (proj1 I5); try exact (proj2 I5); try exact Vd5.
    + intros u Hu. rewrite X5 by lia. rewrite X4 by lia. rewrite X3 by lia. rewrite X2 by lia. apply X1; exact Hu.
    + rewrite eval_wires_ext with (vs := ws1) (rho2 := rho1) in Harith;
        [rewrite eval_wires_ext with (vs := nws2) (rho2 := rho3) in Harith |].
      * rewrite Ev1, Rn2, Rco, Len1 in Harith.
        pose proof (N_of_bits_neg_sum (eval_wires rho2 ws2)) as Hnsum.
        remember (N_of_bits (map negb (eval_wires rho2 ws2))) as Nneg.
        rewrite Ev2 in Hnsum.
        unfold eval_wires in Hnsum. rewrite length_map, Len2 in Hnsum.
        apply (bv_sub_mod_neg w (eval_bv_expr w env e1) (eval_bv_expr w env e2)
                 (eval_bv_expr_lt w env e1) (eval_bv_expr_lt w env e2)
                 (N_of_bits (eval_wires rho5 diff_ws)) (rho5 cout)).
        { pose proof (N_of_bits_lt (eval_wires rho5 diff_ws)) as Hd.
          unfold eval_wires in Hd. rewrite length_map, LenD, Len1 in Hd. exact Hd. }
        { replace (b2N true) with 1%N in Harith by reflexivity. lia. }
      * intros u Hu. apply X4. rewrite Forall_forall in Vn2; apply Vn2; exact Hu.
      * intros u Hu.
        rewrite X4 by (rewrite Forall_forall in V1; pose proof (V1 u Hu); lia).
        rewrite X3 by (rewrite Forall_forall in V1; pose proof (V1 u Hu); lia).
        apply X2. rewrite Forall_forall in V1; apply V1; exact Hu.
  - (* BVAnd *)
    destruct (bb_bv_expr w e1 st) as [ws1 st1] eqn:Ee1. cbv iota.
    specialize (IHe1 st rho (w * max_bv_var_expr e1)%nat ltac:(nia) ltac:(nia)
                ltac:(intros u Hu; apply Hinit; nia) Hinv).
    rewrite Ee1 in IHe1.
    destruct IHe1 as [rho1 [I1 [V1 [L1 [X1 [Len1 Ev1]]]]]].
    destruct (bb_bv_expr w e2 st1) as [ws2 st2] eqn:Ee2. cbv iota.
    assert (Hinit1 : forall u, (u < w * max_bv_var_expr e2)%nat -> rho1 u = bv_init_rho w env u).
    { intros u Hu. rewrite X1 by nia. apply Hinit. nia. }
    specialize (IHe2 st1 rho1 (w * max_bv_var_expr e2)%nat ltac:(nia) ltac:(nia) Hinit1 I1).
    rewrite Ee2 in IHe2.
    destruct IHe2 as [rho2 [I2 [V2 [L2 [X2 [Len2 Ev2]]]]]].
    destruct (bb_bin_wires emit_and_wire ws1 ws2 st2) as [ws st3] eqn:Eb. cbv iota.
    assert (V1_2 : Forall (fun u => (u < bb_next st2)%nat) ws1) by (eapply vars_lt_weaken_list; [| exact V1]; lia).
    pose proof (bb_bin_wires_ok emit_and_wire andb ws1 ws2 st2 rho2 emit_and_ok I2 V1_2 V2 ltac:(lia)) as Hba.
    rewrite Eb in Hba.
    destruct Hba as [rho3 [I3 [V3 [L3 [X3 [Len3 Ev3]]]]]].
    unfold bb_inv in *.
    exists rho3. repeat split; try lia; try exact (proj1 I3); try exact (proj2 I3); try exact V3.
    + intros u Hu. rewrite X3 by lia. rewrite X2 by lia. apply X1; exact Hu.
    + rewrite Ev3.
      rewrite eval_wires_ext with (vs := ws1) (rho2 := rho1);
        [| intros u Hu; apply X2; rewrite Forall_forall in V1; apply V1; exact Hu].
      apply (N_of_bits_land w (eval_bv_expr w env e1) (eval_bv_expr w env e2)
               _ (eval_bv_expr_lt w env e1) (eval_bv_expr_lt w env e2)).
      * rewrite length_map, length_combine. unfold eval_wires. rewrite !length_map, Len1, Len2. lia.
      * intros k Hk.
        rewrite N_of_bits_bitwise; [| reflexivity | unfold eval_wires; rewrite !length_map; lia | unfold eval_wires; rewrite length_map, Len1; exact Hk].
        rewrite <- Ev1, <- Ev2, !testbit_N_of_bits by (unfold eval_wires; rewrite length_map; lia).
        reflexivity.
  - (* BVOr *)
    destruct (bb_bv_expr w e1 st) as [ws1 st1] eqn:Ee1. cbv iota.
    specialize (IHe1 st rho (w * max_bv_var_expr e1)%nat ltac:(nia) ltac:(nia)
                ltac:(intros u Hu; apply Hinit; nia) Hinv).
    rewrite Ee1 in IHe1.
    destruct IHe1 as [rho1 [I1 [V1 [L1 [X1 [Len1 Ev1]]]]]].
    destruct (bb_bv_expr w e2 st1) as [ws2 st2] eqn:Ee2. cbv iota.
    assert (Hinit1 : forall u, (u < w * max_bv_var_expr e2)%nat -> rho1 u = bv_init_rho w env u).
    { intros u Hu. rewrite X1 by nia. apply Hinit. nia. }
    specialize (IHe2 st1 rho1 (w * max_bv_var_expr e2)%nat ltac:(nia) ltac:(nia) Hinit1 I1).
    rewrite Ee2 in IHe2.
    destruct IHe2 as [rho2 [I2 [V2 [L2 [X2 [Len2 Ev2]]]]]].
    destruct (bb_bin_wires emit_or_wire ws1 ws2 st2) as [ws st3] eqn:Eb. cbv iota.
    assert (V1_2 : Forall (fun u => (u < bb_next st2)%nat) ws1) by (eapply vars_lt_weaken_list; [| exact V1]; lia).
    pose proof (bb_bin_wires_ok emit_or_wire orb ws1 ws2 st2 rho2 emit_or_ok I2 V1_2 V2 ltac:(lia)) as Hba.
    rewrite Eb in Hba.
    destruct Hba as [rho3 [I3 [V3 [L3 [X3 [Len3 Ev3]]]]]].
    unfold bb_inv in *.
    exists rho3. repeat split; try lia; try exact (proj1 I3); try exact (proj2 I3); try exact V3.
    + intros u Hu. rewrite X3 by lia. rewrite X2 by lia. apply X1; exact Hu.
    + rewrite Ev3.
      rewrite eval_wires_ext with (vs := ws1) (rho2 := rho1);
        [| intros u Hu; apply X2; rewrite Forall_forall in V1; apply V1; exact Hu].
      apply (N_of_bits_lor w (eval_bv_expr w env e1) (eval_bv_expr w env e2)
               _ (eval_bv_expr_lt w env e1) (eval_bv_expr_lt w env e2)).
      * rewrite length_map, length_combine. unfold eval_wires. rewrite !length_map, Len1, Len2. lia.
      * intros k Hk.
        rewrite N_of_bits_bitwise; [| reflexivity | unfold eval_wires; rewrite !length_map; lia | unfold eval_wires; rewrite length_map, Len1; exact Hk].
        rewrite <- Ev1, <- Ev2, !testbit_N_of_bits by (unfold eval_wires; rewrite length_map; lia).
        reflexivity.
  - (* BVXor *)
    destruct (bb_bv_expr w e1 st) as [ws1 st1] eqn:Ee1. cbv iota.
    specialize (IHe1 st rho (w * max_bv_var_expr e1)%nat ltac:(nia) ltac:(nia)
                ltac:(intros u Hu; apply Hinit; nia) Hinv).
    rewrite Ee1 in IHe1.
    destruct IHe1 as [rho1 [I1 [V1 [L1 [X1 [Len1 Ev1]]]]]].
    destruct (bb_bv_expr w e2 st1) as [ws2 st2] eqn:Ee2. cbv iota.
    assert (Hinit1 : forall u, (u < w * max_bv_var_expr e2)%nat -> rho1 u = bv_init_rho w env u).
    { intros u Hu. rewrite X1 by nia. apply Hinit. nia. }
    specialize (IHe2 st1 rho1 (w * max_bv_var_expr e2)%nat ltac:(nia) ltac:(nia) Hinit1 I1).
    rewrite Ee2 in IHe2.
    destruct IHe2 as [rho2 [I2 [V2 [L2 [X2 [Len2 Ev2]]]]]].
    destruct (bb_bin_wires emit_xor_wire ws1 ws2 st2) as [ws st3] eqn:Eb. cbv iota.
    assert (V1_2 : Forall (fun u => (u < bb_next st2)%nat) ws1) by (eapply vars_lt_weaken_list; [| exact V1]; lia).
    pose proof (bb_bin_wires_ok emit_xor_wire xorb ws1 ws2 st2 rho2 emit_xor_ok I2 V1_2 V2 ltac:(lia)) as Hba.
    rewrite Eb in Hba.
    destruct Hba as [rho3 [I3 [V3 [L3 [X3 [Len3 Ev3]]]]]].
    unfold bb_inv in *.
    exists rho3. repeat split; try lia; try exact (proj1 I3); try exact (proj2 I3); try exact V3.
    + intros u Hu. rewrite X3 by lia. rewrite X2 by lia. apply X1; exact Hu.
    + rewrite Ev3.
      rewrite eval_wires_ext with (vs := ws1) (rho2 := rho1);
        [| intros u Hu; apply X2; rewrite Forall_forall in V1; apply V1; exact Hu].
      apply (N_of_bits_lxor w (eval_bv_expr w env e1) (eval_bv_expr w env e2)
               _ (eval_bv_expr_lt w env e1) (eval_bv_expr_lt w env e2)).
      * rewrite length_map, length_combine. unfold eval_wires. rewrite !length_map, Len1, Len2. lia.
      * intros k Hk.
        rewrite N_of_bits_bitwise; [| reflexivity | unfold eval_wires; rewrite !length_map; lia | unfold eval_wires; rewrite length_map, Len1; exact Hk].
        rewrite <- Ev1, <- Ev2, !testbit_N_of_bits by (unfold eval_wires; rewrite length_map; lia).
        reflexivity.
Qed.

Fixpoint bb_bv_pred (w : nat) (p : BVPred) (st : BBState) : nat * BBState :=
  match p with
  | BVUle e1 e2 =>
      let '(ws1, st1) := bb_bv_expr w e1 st in
      let '(ws2, st2) := bb_bv_expr w e2 st1 in
      bb_ule_wires ws1 ws2 st2
  | BVUlt e1 e2 =>
      let '(ws1, st1) := bb_bv_expr w e1 st in
      let '(ws2, st2) := bb_bv_expr w e2 st1 in
      let '(ge_w, st3) := bb_ule_wires ws2 ws1 st2 in
      emit_not_wire ge_w st3
  | BVEq e1 e2 =>
      let '(ws1, st1) := bb_bv_expr w e1 st in
      let '(ws2, st2) := bb_bv_expr w e2 st1 in
      bb_eq_wires ws1 ws2 st2
  | BVNot p1 =>
      let '(v1, st1) := bb_bv_pred w p1 st in
      emit_not_wire v1 st1
  | BVImp p1 p2 =>
      let '(v1, st1) := bb_bv_pred w p1 st in
      let '(v2, st2) := bb_bv_pred w p2 st1 in
      let '(nv1, st3) := emit_not_wire v1 st2 in
      emit_or_wire nv1 v2 st3
  | BVConj p1 p2 =>
      let '(v1, st1) := bb_bv_pred w p1 st in
      let '(v2, st2) := bb_bv_pred w p2 st1 in
      emit_and_wire v1 v2 st2
  end.

Lemma bb_bv_pred_ok : forall w env p st rho,
  (w * max_bv_var_pred p <= bb_next st)%nat ->
  (forall u, (u < w * max_bv_var_pred p)%nat -> rho u = bv_init_rho w env u) ->
  bb_inv st rho ->
  let '(v, st') := bb_bv_pred w p st in
  exists rho',
    bb_inv st' rho' /\
    (v < bb_next st')%nat /\
    (bb_next st <= bb_next st')%nat /\
    (forall u, (u < bb_next st)%nat -> rho' u = rho u) /\
    rho' v = eval_bv_pred w env p.
Proof.
  intros w env p. induction p; intros st rho Hst Hinit Hinv; cbn [bb_bv_pred eval_bv_pred max_bv_var_pred] in *.
  - (* BVUle *)
    destruct (bb_bv_expr w e1 st) as [ws1 st1] eqn:Ee1. cbv iota.
    pose proof (bb_bv_expr_ok w env e1 st rho (w * max_bv_var_expr e1)%nat ltac:(nia) ltac:(nia) ltac:(intros u Hu; apply Hinit; nia) Hinv) as H1.
    rewrite Ee1 in H1. destruct H1 as [rho1 [I1 [V1 [L1 [X1 [Len1 Ev1]]]]]].
    destruct (bb_bv_expr w e2 st1) as [ws2 st2] eqn:Ee2. cbv iota.
    assert (Hi1 : forall u, (u < w * max_bv_var_expr e2)%nat -> rho1 u = bv_init_rho w env u)
      by (intros u Hu; rewrite X1 by nia; apply Hinit; nia).
    pose proof (bb_bv_expr_ok w env e2 st1 rho1 (w * max_bv_var_expr e2)%nat ltac:(nia) ltac:(nia) Hi1 I1) as H2.
    rewrite Ee2 in H2. destruct H2 as [rho2 [I2 [V2 [L2 [X2 [Len2 Ev2]]]]]].
    destruct (bb_ule_wires ws1 ws2 st2) as [v st3] eqn:Eu. cbv iota.
    assert (V1_2 : Forall (fun u => (u < bb_next st2)%nat) ws1) by (eapply vars_lt_weaken_list; [| exact V1]; lia).
    pose proof (bb_ule_wires_ok w ws1 ws2 st2 rho2 I2 V1_2 V2 Len1 Len2) as Hu.
    rewrite Eu in Hu. destruct Hu as [rho3 [I3 [Vv [L3 [X3 Rv]]]]].
    unfold bb_inv in *.
    exists rho3. repeat split; try lia; try exact (proj1 I3); try exact (proj2 I3).
    + intros u Hu. rewrite X3 by lia. rewrite X2 by lia. apply X1; exact Hu.
    + rewrite Rv. rewrite eval_wires_ext with (vs := ws1) (rho2 := rho1);
        [| intros u Hu; apply X2; rewrite Forall_forall in V1; apply V1; exact Hu].
      rewrite Ev1, Ev2. reflexivity.
  - (* BVUlt *)
    destruct (bb_bv_expr w e1 st) as [ws1 st1] eqn:Ee1. cbv iota.
    pose proof (bb_bv_expr_ok w env e1 st rho (w * max_bv_var_expr e1)%nat ltac:(nia) ltac:(nia) ltac:(intros u Hu; apply Hinit; nia) Hinv) as H1.
    rewrite Ee1 in H1. destruct H1 as [rho1 [I1 [V1 [L1 [X1 [Len1 Ev1]]]]]].
    destruct (bb_bv_expr w e2 st1) as [ws2 st2] eqn:Ee2. cbv iota.
    assert (Hi1 : forall u, (u < w * max_bv_var_expr e2)%nat -> rho1 u = bv_init_rho w env u)
      by (intros u Hu; rewrite X1 by nia; apply Hinit; nia).
    pose proof (bb_bv_expr_ok w env e2 st1 rho1 (w * max_bv_var_expr e2)%nat ltac:(nia) ltac:(nia) Hi1 I1) as H2.
    rewrite Ee2 in H2. destruct H2 as [rho2 [I2 [V2 [L2 [X2 [Len2 Ev2]]]]]].
    destruct (bb_ule_wires ws2 ws1 st2) as [ge_w st3] eqn:Eu. cbv iota.
    assert (V1_2 : Forall (fun u => (u < bb_next st2)%nat) ws1) by (eapply vars_lt_weaken_list; [| exact V1]; lia).
    pose proof (bb_ule_wires_ok w ws2 ws1 st2 rho2 I2 V2 V1_2 Len2 Len1) as Hu.
    rewrite Eu in Hu. destruct Hu as [rho3 [I3 [Vge [L3 [X3 Rge]]]]].
    destruct (emit_not_wire ge_w st3) as [v st4] eqn:En. cbv iota.
    pose proof (emit_not_ok ge_w st3 rho3 I3 Vge) as Hn; rewrite En in Hn.
    destruct Hn as [rho4 [I4 [Vv [L4 [X4 Rv]]]]].
    unfold bb_inv in *.
    exists rho4. repeat split; try lia; try exact (proj1 I4); try exact (proj2 I4).
    + intros u Hu. rewrite X4 by lia. rewrite X3 by lia. rewrite X2 by lia. apply X1; exact Hu.
    + rewrite Rv, Rge. rewrite eval_wires_ext with (vs := ws1) (rho2 := rho1);
        [| intros u Hu; apply X2; rewrite Forall_forall in V1; apply V1; exact Hu].
      rewrite Ev1, Ev2.
      destruct (eval_bv_expr w env e1 <? eval_bv_expr w env e2)%N eqn:Hlt,
               (eval_bv_expr w env e2 <=? eval_bv_expr w env e1)%N eqn:Hle; simpl;
      try reflexivity; [apply N.ltb_lt in Hlt; apply N.leb_le in Hle; lia | apply N.ltb_ge in Hlt; apply N.leb_gt in Hle; lia].
  - (* BVEq *)
    destruct (bb_bv_expr w e1 st) as [ws1 st1] eqn:Ee1. cbv iota.
    pose proof (bb_bv_expr_ok w env e1 st rho (w * max_bv_var_expr e1)%nat ltac:(nia) ltac:(nia) ltac:(intros u Hu; apply Hinit; nia) Hinv) as H1.
    rewrite Ee1 in H1. destruct H1 as [rho1 [I1 [V1 [L1 [X1 [Len1 Ev1]]]]]].
    destruct (bb_bv_expr w e2 st1) as [ws2 st2] eqn:Ee2. cbv iota.
    assert (Hi1 : forall u, (u < w * max_bv_var_expr e2)%nat -> rho1 u = bv_init_rho w env u)
      by (intros u Hu; rewrite X1 by nia; apply Hinit; nia).
    pose proof (bb_bv_expr_ok w env e2 st1 rho1 (w * max_bv_var_expr e2)%nat ltac:(nia) ltac:(nia) Hi1 I1) as H2.
    rewrite Ee2 in H2. destruct H2 as [rho2 [I2 [V2 [L2 [X2 [Len2 Ev2]]]]]].
    destruct (bb_eq_wires ws1 ws2 st2) as [v st3] eqn:Ee. cbv iota.
    assert (V1_2 : Forall (fun u => (u < bb_next st2)%nat) ws1) by (eapply vars_lt_weaken_list; [| exact V1]; lia).
    pose proof (bb_eq_wires_ok w ws1 ws2 st2 rho2 I2 V1_2 V2 Len1 Len2) as He.
    rewrite Ee in He. destruct He as [rho3 [I3 [Vv [L3 [X3 Rv]]]]].
    unfold bb_inv in *.
    exists rho3. repeat split; try lia; try exact (proj1 I3); try exact (proj2 I3).
    + intros u Hu. rewrite X3 by lia. rewrite X2 by lia. apply X1; exact Hu.
    + rewrite Rv. rewrite eval_wires_ext with (vs := ws1) (rho2 := rho1);
        [| intros u Hu; apply X2; rewrite Forall_forall in V1; apply V1; exact Hu].
      rewrite Ev1, Ev2. reflexivity.
  - (* BVNot *)
    destruct (bb_bv_pred w p st) as [v1 st1] eqn:Ep. cbv iota.
    specialize (IHp st rho Hst Hinit Hinv). rewrite Ep in IHp.
    destruct IHp as [rho1 [I1 [Vv1 [L1 [X1 Rv1]]]]].
    destruct (emit_not_wire v1 st1) as [v st2] eqn:En. cbv iota.
    pose proof (emit_not_ok v1 st1 rho1 I1 Vv1) as Hn; rewrite En in Hn.
    destruct Hn as [rho2 [I2 [Vv [L2 [X2 Rv]]]]].
    unfold bb_inv in *.
    exists rho2. repeat split; try lia; try exact (proj1 I2); try exact (proj2 I2).
    + intros u Hu. rewrite X2 by lia. apply X1; exact Hu.
    + rewrite Rv, Rv1. reflexivity.
  - (* BVImp *)
    destruct (bb_bv_pred w p1 st) as [v1 st1] eqn:Ep1. cbv iota.
    specialize (IHp1 st rho ltac:(nia) ltac:(intros u Hu; apply Hinit; nia) Hinv).
    rewrite Ep1 in IHp1. destruct IHp1 as [rho1 [I1 [Vv1 [L1 [X1 Rv1]]]]].
    destruct (bb_bv_pred w p2 st1) as [v2 st2] eqn:Ep2. cbv iota.
    assert (Hi1 : forall u, (u < w * max_bv_var_pred p2)%nat -> rho1 u = bv_init_rho w env u)
      by (intros u Hu; rewrite X1 by nia; apply Hinit; nia).
    specialize (IHp2 st1 rho1 ltac:(nia) Hi1 I1). rewrite Ep2 in IHp2.
    destruct IHp2 as [rho2 [I2 [Vv2 [L2 [X2 Rv2]]]]].
    destruct (emit_not_wire v1 st2) as [nv1 st3] eqn:En. cbv iota.
    pose proof (emit_not_ok v1 st2 rho2 I2 ltac:(lia)) as Hn; rewrite En in Hn.
    destruct Hn as [rho3 [I3 [Vnv1 [L3 [X3 Rnv1]]]]].
    destruct (emit_or_wire nv1 v2 st3) as [v st4] eqn:Eo. cbv iota.
    pose proof (emit_or_ok nv1 v2 st3 rho3 I3 Vnv1 ltac:(lia)) as Ho; rewrite Eo in Ho.
    destruct Ho as [rho4 [I4 [Vv [L4 [X4 Rv]]]]].
    unfold bb_inv in *.
    exists rho4. repeat split; try lia; try exact (proj1 I4); try exact (proj2 I4).
    + intros u Hu. rewrite X4 by lia. rewrite X3 by lia. rewrite X2 by lia. apply X1; exact Hu.
    + rewrite Rv, (X3 v2 ltac:(lia)), Rnv1, (X2 v1 ltac:(lia)), Rv1, Rv2. reflexivity.
  - (* BVConj *)
    destruct (bb_bv_pred w p1 st) as [v1 st1] eqn:Ep1. cbv iota.
    specialize (IHp1 st rho ltac:(nia) ltac:(intros u Hu; apply Hinit; nia) Hinv).
    rewrite Ep1 in IHp1. destruct IHp1 as [rho1 [I1 [Vv1 [L1 [X1 Rv1]]]]].
    destruct (bb_bv_pred w p2 st1) as [v2 st2] eqn:Ep2. cbv iota.
    assert (Hi1 : forall u, (u < w * max_bv_var_pred p2)%nat -> rho1 u = bv_init_rho w env u)
      by (intros u Hu; rewrite X1 by nia; apply Hinit; nia).
    specialize (IHp2 st1 rho1 ltac:(nia) Hi1 I1). rewrite Ep2 in IHp2.
    destruct IHp2 as [rho2 [I2 [Vv2 [L2 [X2 Rv2]]]]].
    destruct (emit_and_wire v1 v2 st2) as [v st3] eqn:Ea. cbv iota.
    pose proof (emit_and_ok v1 v2 st2 rho2 I2 ltac:(lia) Vv2) as Ha; rewrite Ea in Ha.
    destruct Ha as [rho3 [I3 [Vv [L3 [X3 Rv]]]]].
    unfold bb_inv in *.
    exists rho3. repeat split; try lia; try exact (proj1 I3); try exact (proj2 I3).
    + intros u Hu. rewrite X3 by lia. rewrite X2 by lia. apply X1; exact Hu.
    + rewrite Rv, (X2 v1 ltac:(lia)), Rv1, Rv2. reflexivity.
Qed.

Definition bitblast_neg_bv (w : nat) (p : BVPred) : CNF :=
  let base := (w * max_bv_var_pred p)%nat in
  let '(out_v, st_f) := bb_bv_pred w p (mkBBState base []) in
  rev ([(out_v, false)] :: bb_cnf st_f).

Lemma eval_cnf_rev : forall rho cnf,
  eval_cnf rho (rev cnf) = eval_cnf rho cnf.
Proof.
  intros rho cnf. induction cnf as [| c rest IH]; simpl; [reflexivity |].
  rewrite eval_cnf_app, IH. simpl. rewrite andb_true_r, andb_comm. reflexivity.
Qed.

Lemma bitblast_neg_bv_sound : forall w p env,
  eval_bv_pred w env p = false ->
  exists rho, eval_cnf rho (bitblast_neg_bv w p) = true.
Proof.
  intros w p env Hfalse. unfold bitblast_neg_bv.
  set (base := (w * max_bv_var_pred p)%nat).
  set (st0 := mkBBState base []).
  change (mkBBState base []) with st0.
  assert (Hinv0 : bb_inv st0 (bv_init_rho w env)) by (split; [constructor | reflexivity]).
  destruct (bb_bv_pred w p st0) as [out_v st_f] eqn:Ep. cbv iota.
  pose proof (bb_bv_pred_ok w env p st0 (bv_init_rho w env) ltac:(unfold st0; simpl; lia) ltac:(reflexivity) Hinv0) as Hok.
  rewrite Ep in Hok. destruct Hok as [rho' [[_ Hcnf'] [_ [_ [_ Hout]]]]].
  exists rho'. rewrite eval_cnf_rev.
  cbn [eval_cnf eval_clause]. unfold eval_lit. simpl.
  rewrite Hout, Hfalse, Hcnf'. reflexivity.
Qed.

Definition check_bv_rup_cert (w : nat) (p : BVPred) (cert : RupCert) : bool :=
  check_rup_cert (bitblast_neg_bv w p) cert.

Theorem check_bv_rup_cert_sound :
  forall (w : nat) (p : BVPred) (cert : RupCert),
    check_bv_rup_cert w p cert = true ->
    forall env : nat -> N,
      eval_bv_pred w env p = true.
Proof.
  intros w p cert Hchk env.
  destruct (eval_bv_pred w env p) eqn:Hev; [reflexivity |].
  exfalso.
  destruct (bitblast_neg_bv_sound w p env Hev) as [rho Hsat].
  eapply check_rup_cert_sound; [exact Hchk | exact Hsat].
Qed.

Theorem bv_rup_refuses_satisfiable_pred :
  forall (w : nat) (p : BVPred) (env : nat -> N),
    eval_bv_pred w env p = false ->
    forall cert : RupCert,
      check_bv_rup_cert w p cert = false.
Proof.
  intros w p env Hfalse cert.
  destruct (check_bv_rup_cert w p cert) eqn:Hchk; [| reflexivity].
  exfalso.
  pose proof (check_bv_rup_cert_sound w p cert Hchk env) as Htrue.
  rewrite Htrue in Hfalse. discriminate.
Qed.

(* ================================================================= *)
(* Part 5: Unified QFObligation / QFCert Checker                     *)
(* ================================================================= *)

Close Scope N_scope.
Open Scope Z_scope.

Inductive QFObligation : Type :=
| QFLIA (premises : list LinIneq) (goal : LinIneq)
| QFEUF (premises : list EUFAtom) (goal : EUFAtom)
| QFSAT (cnf : CNF)
| QFCdcl (atoms : list TheoryAtom) (clauses : CNF)
| QFBV (width : nat) (pred : BVPred).

Inductive QFCert : Type :=
| CertFarkas (cert : FarkasCert)
| CertCongruence (cert : CongruenceCert)
| CertRup (cert : RupCert)
| CertCdcl (cert : CdclCert)
| CertBvRup (cert : RupCert).

Definition eval_qf_obligation
  (zenv : nat -> Z)
  (fenv : nat -> list Z -> Z)
  (benv : nat -> bool)
  (nenv : nat -> N)
  (obl : QFObligation) : Prop :=
  match obl with
  | QFLIA premises goal =>
      Forall (eval_ineq zenv) premises -> eval_ineq zenv goal
  | QFEUF premises goal =>
      Forall (eval_euf_atom zenv fenv) premises -> eval_euf_atom zenv fenv goal
  | QFSAT cnf =>
      eval_cnf benv cnf = true -> False
  | QFCdcl atoms clauses =>
      eval_cnf (cdcl_rho zenv fenv benv atoms) clauses = true -> False
  | QFBV w p =>
      eval_bv_pred w nenv p = true
  end.

Definition check_qf_cert (obl : QFObligation) (cert : QFCert) : bool :=
  match obl, cert with
  | QFLIA premises goal, CertFarkas fc => check_farkas_cert premises goal fc
  | QFEUF premises goal, CertCongruence cc => check_congruence_cert premises goal cc
  | QFSAT cnf, CertRup rc => check_rup_cert cnf rc
  | QFCdcl atoms clauses, CertCdcl cc => check_cdcl_cert atoms clauses cc
  | QFBV w p, CertBvRup rc => check_bv_rup_cert w p rc
  | _, _ => false
  end.

Theorem check_qf_cert_sound :
  forall (obl : QFObligation) (cert : QFCert),
    check_qf_cert obl cert = true ->
    forall (zenv : nat -> Z) (fenv : nat -> list Z -> Z) (benv : nat -> bool) (nenv : nat -> N),
      eval_qf_obligation zenv fenv benv nenv obl.
Proof.
  intros obl cert Hchk zenv fenv benv nenv.
  destruct obl, cert; simpl in Hchk; try discriminate; simpl.
  - intro Hprem. eapply check_farkas_cert_sound; eauto.
  - intro Hprem. eapply check_congruence_cert_sound; eauto.
  - intro Hcnf. eapply check_rup_cert_sound; eauto.
  - intro Hcnf. eapply check_cdcl_cert_sound; eauto.
  - eapply check_bv_rup_cert_sound; eauto.
Qed.

End SmtReflect.
