(* SPDX-License-Identifier: Apache-2.0 *)
(* Peak simultaneous frames in a [Stage 0 term](native_stage0_ir.v#IRStmt).
   Count either arm, even if infeasible. A loop cannot retain a body's
   frames across iterations. Only explicit, statically sized frames count. *)
From Stdlib Require Import Arith.PeanoNat Lists.List NArith.NArith Lia.
Require Import native_stage0_ir.
Import NativeStage0IR ListNotations.
Local Open Scope nat_scope.

Module StageFrames.

Definition join (x y : option nat) :=
  match x, y with
  | Some a, Some b => Some (Nat.max a b)
  | _, _ => None
  end.

Section Measurement.
Context (env : FuncEnv) (charge : list SlotKind -> nat).

Fixpoint peak depth code :=
  match depth with
  | O => None
  | S fuel =>
    match code with
    | IRSeq a b | IRBranch _ a b => join (peak fuel a) (peak fuel b)
    | IRLoop _ _ body => peak fuel body
    | IRFrame slots body => option_map (Nat.add (charge slots)) (peak fuel body)
    | IRCall f _ _ =>
      match env f with
      | ([], body, _) => peak fuel body
      | _ => None
      end
    | IRUnknownOp _ => None
    | _ => Some 0
    end
  end.

Inductive active : IRStmt -> nat -> Prop :=
| start s : active s 0
| first a b n : active a n -> active (IRSeq a b) n
| second a b n : active b n -> active (IRSeq a b) n
| yes test a b n : active a n -> active (IRBranch test a b) n
| no test a b n : active b n -> active (IRBranch test a b) n
| iteration limit test body n : active body n -> active (IRLoop limit test body) n
| enter slots body n : active body n -> active (IRFrame slots body) (charge slots + n)
| call f args dst body src n :
    env f = ([], body, src) -> active body n -> active (IRCall f args dst) n.

Theorem upper code n :
  active code n -> forall depth b, peak depth code = Some b -> n <= b.
Proof.
  induction 1; intros [|d] bnd bound; cbn [peak] in bound; try discriminate; try lia.
  all: try solve [
    destruct (peak d a) eqn:A, (peak d b) eqn:B; try discriminate;
    inversion bound; first [specialize (IHactive _ _ A) | specialize (IHactive _ _ B)]; lia].
  - eapply IHactive; eassumption.
  - destruct (peak d body) eqn:E; [|discriminate].
    inversion bound. specialize (IHactive _ _ E). lia.
  - rewrite H in bound. eapply IHactive; eassumption.
Qed.

Theorem attained depth code b : peak depth code = Some b -> active code b.
Proof.
  revert code b. induction depth as [|d IH]; intros code b bound; [discriminate|].
  destruct code; cbn [peak] in bound; try discriminate; try solve [inversion bound; constructor].
  - destruct (peak d code1) as [x|] eqn:A, (peak d code2) as [y|] eqn:B; try discriminate.
    injection bound as <-. destruct (Nat.le_ge_cases x y).
    + rewrite Nat.max_r by assumption. apply second. now apply IH.
    + rewrite Nat.max_l by assumption. apply first. now apply IH.
  - destruct (peak d code1) as [x|] eqn:A, (peak d code2) as [y|] eqn:B; try discriminate.
    injection bound as <-. destruct (Nat.le_ge_cases x y).
    + rewrite Nat.max_r by assumption. apply no. now apply IH.
    + rewrite Nat.max_l by assumption. apply yes. now apply IH.
  - apply iteration. now apply IH.
  - destruct (peak d code) eqn:E; [|discriminate].
    injection bound as <-. apply enter. now apply IH.
  - destruct (env callee) as [[[|k ks] body] src] eqn:E; [|discriminate].
    eapply call; [exact E|now apply IH].
Qed.

(* Check the reservations along an actual evaluation. The depth limit
   matches the evaluator's cutoff. A failing or trapping prefix still has
   to fit, but does not start the continuation. *)
Fixpoint fits fuel budget code st :=
  match fuel with
  | O => true
  | S n =>
    let pair a b :=
      (fits n budget a st &&
       match eval_stage0 n env a st with
       | Some (ResOk t) => fits n budget b t
       | _ => true
       end)%bool in
    match code with
    | IRSeq a b => pair a b
    | IRBranch guard a b =>
      match eval_expr (st_regs st) guard with
      | None => true
      | Some v => fits n budget (if N.eqb v 0 then b else a) st
      end
    | IRLoop (S bound) test body =>
      match eval_expr (st_regs st) test with
      | Some v => if N.eqb v 0 then true else pair body (IRLoop bound test body)
      | None => true
      end
    | IRFrame slots body =>
      ((charge slots <=? budget) &&
        fits n (budget - charge slots) body (with_slots st (init_frame_slots slots)))%bool
    | IRCall f args _ =>
      match env f with
      | ([], body, _) =>
        let initial := mkState (st_mem st) (init_callee_regs_list args (st_regs st) 0)
                               (init_frame_slots []) (fun _ => false) in
        fits n budget body initial
      | _ => false
      end
    | IRUnknownOp _ => false
    | _ => true
    end
  end.

Theorem sufficient fuel budget code st depth b :
  peak depth code = Some b -> b <= budget -> fits fuel budget code st = true.
Proof.
  revert budget code st depth b. induction fuel as [|n IH]; intros budget code st depth b peak_ok room;
    [reflexivity|]. destruct depth as [|d]; [discriminate|].
  destruct code; cbn [peak] in peak_ok; cbn [fits]; try reflexivity; try discriminate.
  - destruct (peak d code1) as [x|] eqn:A, (peak d code2) as [y|] eqn:B; try discriminate.
    injection peak_ok as <-. rewrite (IH budget _ st _ _ A ltac:(lia)).
    destruct (eval_stage0 n env code1 st) as [[]|]; try reflexivity.
    exact (IH budget _ _ _ _ B ltac:(lia)).
  - destruct (peak d code1) as [x|] eqn:A, (peak d code2) as [y|] eqn:B; try discriminate.
    injection peak_ok as <-. destruct (eval_expr _ _) as [v|]; [|reflexivity].
    destruct (N.eqb v 0); [eapply IH; [exact B|lia]|eapply IH; [exact A|lia]].
  - destruct bound as [|bound]; [reflexivity|].
    destruct (eval_expr _ _) as [v|]; [|reflexivity].
    destruct (N.eqb v 0); [reflexivity|]. rewrite (IH budget _ st _ _ peak_ok room).
    destruct (eval_stage0 n env code st) as [[]|]; try reflexivity.
    apply (IH _ _ _ (S d) b); assumption.
  - destruct (peak d code) as [x|] eqn:A; [|discriminate].
    injection peak_ok as <-. apply Bool.andb_true_iff. split.
    + apply Nat.leb_le. lia.
    + eapply IH; [exact A|lia].
  - destruct (env callee) as [[[|k ks] body] src]; [|discriminate].
    eapply IH; eassumption.
Qed.

End Measurement.

Definition fee kind (slots : list SlotKind) :=
  length (filter (slot_kind_eqb kind) slots).
Definition frame (_ : list SlotKind) := 1.
Definition bounds env code frames slots caps ints :=
  peak env frame 256 code = Some frames /\
  peak env (@length SlotKind) 256 code = Some slots /\
  peak env (fee SlotCap) 256 code = Some caps /\
  peak env (fee SlotInt) 256 code = Some ints.

Fixpoint insert id ids :=
  match ids with
  | [] => [id]
  | x :: rest => if id <=? x then id :: ids else x :: insert id rest
  end.

Fixpoint targets code ids :=
  match code with
  | IRSeq a b | IRBranch _ a b => targets a (targets b ids)
  | IRFrame _ body | IRLoop _ _ body => targets body ids
  | IRCall f _ _ => insert f ids
  | _ => ids
  end.

Definition shape code local callees :=
  match code with
  | IRFrame slots body => slots = local /\ targets body [] = callees
  | _ => False
  end.

End StageFrames.
