(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List.
Require Import sync_core source_contracts source_contracts_core source_safety_review
  source_safety_calls source_safety_execution source_safety_calls_review.
Import ListNotations SyncCore ContractCore SourceCalls SourceExecution.

Module CallVC.

Definition post := Val -> ExitKind -> Store -> Delta -> EffectFootprint -> Prop.

Definition decode k :=
  match k with
  | Contracts.Next => ExitNormal | Contracts.Return => ExitReturnedLoan
  | Contracts.Error => ExitResultErr | Contracts.Break => ExitBreak
  | Contracts.Continue => ExitContinue
  end.

Definition local sig st d c (R : post) :=
  Contracts.verifies (fun s => s = initial st d) (lower sig c) []
    (fun k s => R (value s) (decode k) (memory s) (resources s) (trace s)).

Theorem blocks sig st d c R :
  local sig st d c R <->
  exists v ex out after actual,
    eval_cmd sig st d c = Some (v,ex,out,after,actual) /\ R v ex out after actual.
Proof.
  unfold local. rewrite ContractCore.exact. unfold delivers.
  split; intros (v & ex & out & after & actual & E & H);
    exists v,ex,out,after,actual; split; [exact E| |exact E|]; now destruct ex.
Qed.

(* Only the public specification is available at a call. Include its entry
   event once and require the continuation for every allowed response. *)
Definition allows (weight : op_id -> nat) st d op spec : post :=
  fun v ex out after actual =>
    SourceReview.entry out after /\ SourceReview.payload (returns spec) v ex after /\
    ensures spec d ex after /\
    EffSub actual (eff_union (eff_call op) (effects spec)) /\
    (forall q, ~ In q (eff_writes actual) -> store_get q out = store_get q st) /\
    let g := charge (weight op) (allowance spec) in
    floor g ex <= units weight (eff_calls actual) <= ceiling g.

Fixpoint generate weight sig auth (api : interface) p st d (R : post) : Prop :=
  match p with
  | Block c => local sig st d c R
  | Invoke op n =>
      exists spec, api op n = Some spec /\ requires spec d /\
        lookup_sig_op (sig_ops sig) op = Some (AuthEffect,eff_empty) /\
        CanDischarge AuthEffect auth /\ SourceReview.entry st d /\
        forall v ex out after actual, allows weight st d op spec v ex out after actual ->
          R v ex out after actual
  | Then first rest =>
      generate weight sig auth api first st d (fun v ex mid D cost =>
        match ex with
        | ExitNormal => generate weight sig auth api rest mid D
            (fun w k out after more => R w k out after (eff_union cost more))
        | _ => R v ex mid D cost
        end)
  | Choose test yes no =>
      if test then generate weight sig auth api yes st d R
      else generate weight sig auth api no st d R
  end.

Definition delivers_to sig impl p st d (R : post) :=
  exists v ex out after actual,
    runs sig impl st d p v ex out after actual /\ R v ex out after actual.

Theorem total weight sig auth api impl level p :
  CallReview.provider weight sig auth api impl -> scoped api level p ->
  forall st d R, generate weight sig auth api p st d R -> delivers_to sig impl p st d R.
Proof.
  intros link. induction p; cbn [scoped generate]; intros scope st d R goals.
  - apply blocks in goals. destruct goals as (v & ex & out & after & actual & E & H).
    exists v,ex,out,after,actual. split; [now constructor|assumption].
  - destruct goals as (spec & decl & pre & action & right & backed & use).
    pose proof (Dispatch weight sig auth api d op argument spec decl pre action right) as checked.
    destruct (CallReview.termination _ _ _ _ _ level _ (Invoke op argument) _ _ _ _ _ link scope checked backed)
      as (v & ex & out & after & actual & run & ok & payload & postcond & sub & frame & bound & _).
    exists v,ex,out,after,actual. split; [exact run|apply use].
    unfold allows. repeat (split; [assumption|]). exact bound.
  - destruct scope as [left right].
    destruct (IHp1 left st d _ goals) as (v & ex & mid & D & cost & run & next).
    destruct ex; try (eexists v,_,mid,D,cost; split; [eapply Leave; [exact run|discriminate]|exact next]).
    destruct (IHp2 right mid D _ next) as (w & k & out & after & more & tail & H).
    exists w,k,out,after,(eff_union cost more). split; [eapply Continue; eassumption|exact H].
  - destruct scope as [left right]. destruct test.
    + destruct (IHp1 left st d R goals) as (v & ex & out & after & actual & run & H).
      exists v,ex,out,after,actual. split; [now apply Select|exact H].
    + destruct (IHp2 right st d R goals) as (v & ex & out & after & actual & run & H).
      exists v,ex,out,after,actual. split; [now apply Select|exact H].
Qed.

Theorem link_client weight sig auth api impl level p st d R :
  CallReview.provider weight sig auth api impl -> scoped api level p ->
  generate weight sig auth api p st d R ->
  delivers_to sig impl p st d R /\
  (forall v ex out after actual, runs sig impl st d p v ex out after actual ->
    R v ex out after actual) /\
  forall fuel, level <= fuel ->
    exists c, expand impl fuel p = Some c /\
      local sig st d c R /\ local sig st d (erase_proofs (trim c)) R.
Proof.
  intros link scope goals. pose proof (total _ _ _ _ _ _ _ link scope st d R goals) as H.
  split; [exact H|]. destruct H as (v & ex & out & after & actual & run & ok). split.
  - intros w k mid D cost other.
    destruct (CallReview.stable_expansion _ _ _ _ _ link level level level p scope
      (le_n _) (le_n _)) as [c [built _]].
    pose proof (preserve _ _ _ _ _ _ _ _ _ _ run _ _ built) as E.
    rewrite (preserve _ _ _ _ _ _ _ _ _ _ other _ _ built) in E. now inversion E; subst.
  - intros fuel enough.
    destruct (CallReview.stable_expansion _ _ _ _ _ link fuel level level p scope
      enough (le_n _)) as [c [built _]].
    exists c. split; [exact built|]. rewrite !blocks.
    pose proof (preserve _ _ _ _ _ _ _ _ _ _ run _ _ built) as E.
    split; exists v,ex,out,after,actual; [|rewrite CallReview.erasure]; now split.
Qed.

End CallVC.
