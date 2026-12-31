(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat.
Require Import sync_core source_safety_resources source_safety source_safety_steps.
Import ListNotations SyncCore SourceResources SourceSafety SourceSteps.

Module SourceReview.

(* Restate the interface independently, including the direction of backing,
   effect containment, normal typing and the payload of each early exit. *)
Definition entry st d :=
  (forall p, lookup_init (d_init d) p = Some Init -> exists n, store_get p st = Some n) /\
  resources d.

Definition payload A v ex d :=
  match ex with
  | ExitNormal => exists use, HasValType [] v A PhaseRuntime use
  | ExitResultErr => (exists n, v = VNat n) /\ NoActiveLocalLoans d
  | ExitReturnedLoan =>
      (exists id p, v = VReturnedView id p /\ returned_view_parent v d = Some p) /\
      NoActiveLocalLoans d
  | ExitBreak | ExitContinue => v = VUnit /\ NoActiveLocalLoans d
  end.

Theorem accepted : forall sig auth d G c body A Q E st,
  CmdJudg sig (mkGamma G auth) d c A Q E ->
  closing G c body -> entry st d ->
  exists v ex out after actual,
    eval_cmd sig st d body = Some (v,ex,out,after,actual) /\
    eval_cmd sig st d (erase_proofs body) = Some (v,ex,out,after,actual) /\
    entry out after /\ payload A v ex after /\ Q ex after /\ EffSub actual E /\
    (forall p, ~ In p (eff_writes actual) -> store_get p out = store_get p st).
Proof. exact SourceSafety.safety. Qed.

Theorem every_prefix : forall sig auth d G c body A Q E st mid D next trace,
  CmdJudg sig (mkGamma G auth) d c A Q E ->
  closing G c body -> entry st d -> prefix sig st d body mid D next trace ->
  entry mid D /\
  (forall p, ~ In p (eff_writes trace) -> store_get p mid = store_get p st) /\
  EffSub trace E /\
  exists budget v ex out after actual,
    CmdJudg sig (mkGamma [] auth) D next A Q budget /\
    EffSub (eff_union trace budget) E /\
    (finished sig mid D next v ex out after actual \/
      exists s delta cmd cost, step sig mid D next s delta cmd cost) /\
    eval_cmd sig mid D next = Some (v,ex,out,after,actual) /\
    eval_cmd sig st d body = Some (v,ex,out,after,eff_union trace actual) /\
    eval_cmd sig st d (erase_proofs body) = Some (v,ex,out,after,eff_union trace actual) /\
    entry out after /\ payload A v ex after /\ Q ex after /\
    EffSub actual budget /\
    (forall p, ~ In p (eff_writes (eff_union trace actual)) -> store_get p out = store_get p st).
Proof. exact SourceSteps.prefixes. Qed.

Theorem completion : forall sig gam st d c A Q E,
  CmdJudg sig gam d c A Q E -> entry st d ->
  exists mid D next trace v ex out after actual,
    prefix sig st d c mid D next trace /\
    finished sig mid D next v ex out after actual /\
    eval_cmd sig st d c = Some (v,ex,out,after,eff_union trace actual).
Proof. exact SourceSteps.termination. Qed.

Definition input := mkDelta [(1,Init)] [(1,OwnerOwned)] [] [].
Definition authority := mkGamma [] [AuthMemoryLoan;AuthEffect].
Definition unchanged d : ExitPred := fun ex after => ex = ExitNormal /\ after = d.
Definition reads := CmdJudg (mkSigma []) authority input (CRead 1) TyNat
  (unchanged input) (eff_read 1).

Lemma readable : reads.
Proof.
  apply CJ_Read; try reflexivity; [apply can_discharge_reflect; reflexivity|now split].
Qed.

Theorem read n :
  reads /\ represented [(1,n)] input /\
  eval_cmd (mkSigma []) [(1,n)] input (CRead 1) =
    Some (VNat n,ExitNormal,[(1,n)],input,eff_read 1).
Proof.
  split; [apply readable|]. split; [|reflexivity]. split.
  - intros p. cbn. destruct (p =? 1); [now exists n|discriminate].
  - constructor; cbn; try constructor; easy.
Qed.

Theorem missing :
  reads /\ ~ represented [] input /\ eval_cmd (mkSigma []) [] input (CRead 1) = None.
Proof.
  split; [apply readable|]. split; [|reflexivity].
  intros [backing _]. destruct (backing 1 eq_refl) as [n absent]. discriminate.
Qed.

Definition loan id shared token := mkLoan id 1 shared true true token.
Definition on_loan ls ds := mkDelta [(1,Init)] [(1,OwnerSuspended)] ls ds.

Theorem malformed :
  ~ resources (on_loan [loan 7 true 8] []) /\
  ~ resources (on_loan [loan 7 true 8;loan 9 true 8] [8;8]) /\
  ~ resources (on_loan [loan 7 false 8;loan 9 true 10] [8;10]).
Proof.
  split.
  - intro ok. pose proof (Permutation_length (exact_duties _ ok)). discriminate.
  - split.
    + intro ok. pose proof (unique_duties _ ok) as nodup. inversion nodup. cbn in *. tauto.
    + intro ok. pose proof (compatible _ ok (loan 7 false 8) (loan 9 true 10)
        (or_introl eq_refl) (or_intror (or_introl eq_refl)) ltac:(discriminate) eq_refl).
      discriminate.
Qed.

(* Exercise both shared readers through a signature call. A closed view
   goes stale even while the other reader still suspends the owner. *)
Definition api := mkSigma [(4,(AuthEffect,eff_read 1))].
Definition first := add_loan_entry (loan 7 true 8) input.
Definition returned := on_loan [mkLoan 7 1 true false true 8] [8].
Definition borrowed := add_loan_entry (loan 9 true 10) returned.
Definition second := on_loan [mkLoan 9 1 true false true 10;mkLoan 7 1 true false true 8] [10;8].
Definition view := CReadView (VReturnedView 9 1).
Definition inspect := CSeq (CCall 4 AuthEffect) view.
Definition update := CWrite 1 (VNat 3).

Theorem reborrow :
  can_acquire (loan 7 true 8) input = true /\
  transfer_shared_loan 7 first = Some (1,returned) /\
  can_acquire (loan 9 true 10) returned = true /\
  transfer_shared_loan 9 borrowed = Some (1,second) /\
  represented [(1,7)] second /\
  CmdJudg api authority second inspect TyNat (unchanged second) (mkEffects [1;1] [] [4]) /\
  eval_cmd api [(1,7)] second inspect =
    Some (VNat 7,ExitNormal,[(1,7)],second,mkEffects [1;1] [] [4]) /\
  eval_cmd api [(1,7)] second update = None /\
  close_loan_in_delta 9 second = Some returned /\
  eval_cmd api [(1,7)] returned view = None /\
  eval_cmd api [(1,7)] returned update = None /\
  close_loan_in_delta 7 returned = Some input /\
  eval_cmd api [(1,7)] input update =
    Some (VUnit,ExitNormal,[(1,3)],input,eff_write 1).
Proof.
  do 4 (split; [reflexivity|]). split.
  - destruct (read 7) as [_ [[backing initial] _]]. split; [exact backing|].
    assert (one : resources first) by (apply acquire; [assumption|reflexivity]).
    assert (ret : resources returned) by
      exact (proj1 (handoff 7 first 1 returned one eq_refl)).
    assert (two : resources borrowed) by (apply acquire; [assumption|reflexivity]).
    exact (proj1 (handoff 9 borrowed 1 second two eq_refl)).
  - split; [|repeat split].
    eapply CJ_Seq with (A1 := TyUnit) (Q1 := unchanged second)
      (E1 := eff_union (eff_call 4) (eff_read 1)) (E2 := eff_read 1).
    + apply CJ_Call; try reflexivity; try (apply can_discharge_reflect; reflexivity). now split.
    + intros d [_ ->]. apply CJ_ReadView; try reflexivity.
      * apply can_discharge_reflect. reflexivity.
      * now split.
    + intros ex d _ post. exact post.
Qed.

End SourceReview.
