(* SPDX-License-Identifier: Apache-2.0 *)

(* Interpret [core commands](sync_core.v#eval_cmd) in the
   [contract calculus](source_contracts.v#generate). Only atomic commands
   use the evaluator. Sequencing and branching generate structural goals. *)
From Stdlib Require Import Lists.List.
Require Import sync_core source_contracts.
Import ListNotations SyncCore Contracts.

Module ContractCore.
Record machine := State { value : Val; memory : Store; resources : Delta; trace : EffectFootprint }.
Definition outcome := (Val * ExitKind * Store * Delta * EffectFootprint)%type.
Definition reason ex :=
  match ex with
  | ExitNormal => Next | ExitResultErr => Error | ExitReturnedLoan => Return
  | ExitBreak => Break | ExitContinue => Continue
  end.
Definition emit (past : EffectFootprint) (out : option outcome) : list (exit * machine) :=
  match out with
  | Some (v,ex,st,d,e) => [(reason ex, State v st d (eff_union past e))]
  | None => []
  end.
Definition atom sig c (s : machine) :=
  emit (trace s) (eval_cmd sig (memory s) (resources s) c).

Fixpoint lower sig c : @code machine (@annotation machine) :=
  match c with
  | CSeq a b => Sequence (lower sig a) (lower sig b)
  | CIf p a b => Branch (fun _ => Some p) (lower sig a) (lower sig b)
  | _ => Call (atom sig c)
  end.

Lemma concat a b c : eff_union (eff_union a b) c = eff_union a (eff_union b c).
Proof. unfold eff_union. cbn. now rewrite !app_assoc. Qed.

Theorem simulation sig c : forall s,
  run (erase (lower sig c)) s = invoke (atom sig c) s.
Proof.
  induction c as [| | | | | | | | | | | | |a A b B|p a A b B]; intro s; try reflexivity.
  - cbn [lower erase run]. rewrite A.
    destruct s as [x st d prev]. unfold atom, invoke, emit. cbn [memory resources trace eval_cmd].
    destruct (eval_cmd sig st d a) as [[[[[v ex] st1] d1] e1]|]; [destruct ex|]; try reflexivity.
    unfold chain. cbn [reason flat_map map follow app]. rewrite B, app_nil_r.
    unfold invoke, atom, emit. cbn [memory resources trace].
    destruct (eval_cmd sig st1 d1 b) as [[[[[w k] out] after] cost]|]; [rewrite concat|]; reflexivity.
  - cbn [lower erase run]. unfold select. destruct p; [rewrite A|rewrite B]; reflexivity.
Qed.

Theorem weakest sig c : forall h Q,
  obligations (generate (lower sig c) h Q) /\
  forall s, entry (generate (lower sig c) h Q) s <-> safe (run (erase (lower sig c)) s) Q.
Proof.
  induction c as [| | | | | | | | | | | | |a A b B|p a A b B]; intros h Q;
    try (split; [exact I|intro s; symmetry; apply safe_call]).
  - destruct (B h Q) as [O W]. destruct (A h (follow (entry (generate (lower sig b) h Q)) Q)) as [R T].
    cbn [lower generate obligations entry erase]. split; [auto|].
    intro s. rewrite T, safe_seq. apply safe_ext. intros [] u; try reflexivity. apply W.
  - destruct (A h Q) as [O W]. destruct (B h Q) as [R T].
    cbn [lower generate obligations entry erase run]. split; [auto|].
    intro s. unfold split_guard, select. destruct p; [apply W|apply T].
Qed.

Definition initial st d := State VUnit st d eff_empty.
Definition delivers sig st d c (Q : @post machine) :=
  exists v ex out after actual,
    eval_cmd sig st d c = Some (v,ex,out,after,actual) /\
    Q (reason ex) (State v out after actual).

Theorem exact sig st d c Q :
  verifies (fun s => s = initial st d) (lower sig c) [] Q <-> delivers sig st d c Q.
Proof.
  destruct (weakest sig c [] Q) as [O W].
  assert (E : verifies (fun s => s = initial st d) (lower sig c) [] Q <->
              safe (run (erase (lower sig c)) (initial st d)) Q).
  { split; [intros [H _]; apply W, H; reflexivity|].
    intro H. split; [intros s ->; apply W, H|exact O]. }
  rewrite E, simulation, safe_call. unfold ready, atom, emit, initial, delivers.
  cbn [memory resources trace]. destruct (eval_cmd sig st d c) as [[[[[v ex] out] after] actual]|].
  - destruct actual as [reads writes calls]. split.
    + intros [_ H]. do 5 eexists. split; [reflexivity|apply H; now left].
    + intros (w & k & t & D & cost & E1 & F). inversion E1; subst.
      split; [discriminate|]. intros exit s [Eq|[]]. now inversion Eq; subst.
  - split; [intros [H _]; contradiction|intros (? & ? & ? & ? & ? & H & _); discriminate].
Qed.

Theorem derivable sig st d c Q :
  derives (fun s => s = initial st d) (erase (lower sig c)) Q <-> delivers sig st d c Q.
Proof.
  rewrite <- exact. split; [|apply generate_derivation].
  intro D. destruct (weakest sig c [] Q) as [O W].
  split; [intros s H; apply W; now apply (sound _ _ _ D)|assumption].
Qed.

Definition writes_and_fails := CSeq (CWrite 1 (VNat 4)) (CSeq (CErr 7) (CWrite 1 (VNat 6))).
Definition start := mkDelta [] [(1,OwnerOwned)] [] [].
Definition stored n (k : exit) (s : machine) :=
  k = Error /\ value s = VNat 7 /\ store_get 1 (memory s) = Some n /\ trace s = eff_write 1.

Example error_prefix :
  verifies (fun s => s = initial [] start) (lower (mkSigma []) writes_and_fails) [] (stored 4).
Proof. apply exact. do 5 eexists. split; [reflexivity|repeat split]. Qed.
Example unreachable_write :
  ~ verifies (fun s => s = initial [] start) (lower (mkSigma []) writes_and_fails) [] (stored 6).
Proof. rewrite exact. intros (v & ex & t & d & e & E & _ & _ & W & _). inversion E; subst. discriminate. Qed.
Example missing :
  ~ verifies (fun s => s = initial [] start) (lower (mkSigma []) (CRead 1)) [] (fun _ _ => True).
Proof. rewrite exact. intros (? & ? & ? & ? & ? & E & _). discriminate. Qed.
End ContractCore.
