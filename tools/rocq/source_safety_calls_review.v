(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Lia.
Require Import sync_core source_safety source_safety_steps source_safety_review
  source_safety_calls source_safety_execution source_safety_chain.
Import ListNotations SyncCore SourceSteps SourceCalls SourceExecution SharedChain.

Module CallReview.

Definition provider weight sig auth (api : interface) (impl : providers) :=
  forall op n spec, api op n = Some spec ->
    scoped api (rank spec) (impl op n) /\
    forall d, requires spec d ->
      typed weight sig auth api d (impl op n)
        (returns spec) (ensures spec d) (effects spec) (allowance spec).

Theorem termination : forall weight sig auth api impl level d p A Q E g st,
  provider weight sig auth api impl -> scoped api level p ->
  typed weight sig auth api d p A Q E g -> SourceReview.entry st d ->
  exists v ex out after actual,
    runs sig impl st d p v ex out after actual /\
    SourceReview.entry out after /\ SourceReview.payload A v ex after /\ Q ex after /\
    EffSub actual E /\ (forall q, ~ In q (eff_writes actual) -> store_get q out = store_get q st) /\
    floor g ex <= units weight (eff_calls actual) <= ceiling g /\
    forall w kind mid D cost, runs sig impl st d p w kind mid D cost ->
      (w,kind,mid,D,cost) = (v,ex,out,after,actual).
Proof. exact SourceExecution.execution. Qed.

Theorem stable_expansion : forall weight sig auth api impl,
  provider weight sig auth api impl ->
  forall fuel level extra p, scoped api level p -> level <= fuel -> level <= extra ->
    exists c, expand impl fuel p = Some c /\ expand impl extra p = Some c.
Proof. exact SourceCalls.sufficient. Qed.

Theorem every_prefix : forall weight sig auth api impl d p A Q E g st fuel c mid D next trace,
  provider weight sig auth api impl -> typed weight sig auth api d p A Q E g ->
  SourceReview.entry st d ->
  expand impl fuel p = Some c -> prefix sig st d c mid D next trace ->
  SourceReview.entry mid D /\
  (forall q, ~ In q (eff_writes trace) -> store_get q mid = store_get q st) /\
  EffSub trace E /\ units weight (eff_calls trace) <= ceiling g /\
  exists budget v ex out after actual,
    CmdJudg sig (mkGamma [] auth) D next A Q budget /\
    EffSub (eff_union trace budget) E /\
    (finished sig mid D next v ex out after actual \/
      exists s delta cmd cost, step sig mid D next s delta cmd cost) /\
    eval_cmd sig mid D next = Some (v,ex,out,after,actual) /\
    eval_cmd sig st d c = Some (v,ex,out,after,eff_union trace actual) /\
    eval_cmd sig st d (erase_proofs (trim c)) = Some (v,ex,out,after,eff_union trace actual) /\
    SourceReview.entry out after /\ SourceReview.payload A v ex after /\ Q ex after /\
    EffSub actual budget /\
    (forall q, ~ In q (eff_writes (eff_union trace actual)) -> store_get q out = store_get q st) /\
    floor g ex <= units weight (eff_calls trace) + units weight (eff_calls actual) <= ceiling g.
Proof. exact SourceCalls.prefixes. Qed.

Theorem correspondence : forall sig impl st d p v ex out after actual fuel c,
  expand impl fuel p = Some c ->
  (runs sig impl st d p v ex out after actual <->
   eval_cmd sig st d (erase_proofs (trim c)) = Some (v,ex,out,after,actual)).
Proof. exact SourceExecution.correspondence. Qed.

Theorem erasure : forall sig st d c,
  eval_cmd sig st d (erase_proofs (trim c)) = eval_cmd sig st d c.
Proof. exact SourceCalls.erasure. Qed.

Theorem duties : forall p base paid remaining d sig st,
  chain p base (paid ++ remaining) d ->
  exists mid,
    chain p base remaining mid /\
    eval_cmd sig st d (drain paid) = Some (VUnit,ExitNormal,st,mid,eff_empty) /\
    d_duties d = map snd paid ++ d_duties mid /\
    NoDup (map snd paid ++ map snd remaining ++ d_duties base) /\
    length paid + length (d_duties mid) = length (d_duties d).
Proof. exact SharedChain.accounting. Qed.

Theorem last_reader : forall p base xs d id token sig st n,
  chain p base xs d -> can_acquire (mkLoan id p true true true token) d = true ->
  eval_cmd sig st (extend p id token d) (CWrite p (VNat n)) = None /\
  close_loan_in_delta id (extend p id token d) = Some d /\
  close_loan_in_delta id d = None /\
  eval_cmd sig st d (CReadView (VReturnedView id p)) = None /\
  (xs <> [] -> eval_cmd sig st d (CWrite p (VNat n)) = None) /\
  eval_cmd sig st (extend p id token d)
    (CSeq (drain ((id,token)::xs)) (CWrite p (VNat n))) =
    Some (VUnit,ExitNormal,store_set p n st,
      mkDelta (set_init p Init (d_init base)) (d_owners base) (d_loans base) (d_duties base),
      eff_write p).
Proof. exact SharedChain.protection. Qed.

Theorem recursive_service : forall p xs id token,
  provider (fun _ => 1) Reborrow.sig [AuthMemoryLoan;AuthEffect]
    (Reborrow.api p xs id token) (Reborrow.body p xs id token).
Proof. exact Reborrow.implementation. Qed.

Theorem opaque : forall p base xs d id token n impl st old,
  provider (fun _ => 1) Reborrow.sig [AuthMemoryLoan;AuthEffect] (Reborrow.api p xs id token) impl ->
  chain p base xs d -> can_acquire (mkLoan id p true true true token) d = true ->
  (forall q, lookup_init (d_init base) q = Some Init -> exists v, store_get q st = Some v) ->
  store_get p st = Some old ->
  exists out actual,
    runs Reborrow.sig impl st d (Invoke 0 n) (VReturnedView id p) ExitReturnedLoan out
      (extend p id token d) actual /\
    units (fun _ => 1) (eff_calls actual) = S n /\
    (forall q, store_get q out = store_get q st) /\
    chain p base ((id,token)::xs) (extend p id token d) /\
    eval_cmd Reborrow.sig out (extend p id token d) (CReadView (VReturnedView id p)) =
      Some (VNat old,ExitNormal,out,extend p id token d,eff_read p).
Proof. exact Reborrow.opaque. Qed.

(* A real, nonempty history and a nested opaque call. Check the payload,
   restored value and ordered trace independently of the abstract proof. *)
Definition prior := [(7,8)].
Definition impl := Reborrow.body 1 prior 9 10.
Definition public := Reborrow.api 1 prior 9 10.
Definition call := Invoke 0 2.
Definition initial := [(1,7)].
Definition trace := mkEffects [1;1;1] [] [0;0;0].

Lemma prior_live : chain 1 SourceReview.input prior SourceReview.returned.
Proof.
  apply (Child 1 SourceReview.input [] SourceReview.input 7 8); [|reflexivity].
  apply Root; [exact (proj2 (proj1 (proj2 (SourceReview.read 7))))| |reflexivity|reflexivity].
  intros x [].
Qed.

Theorem history :
  runs Reborrow.sig impl initial SourceReview.returned call
    (VReturnedView 9 1) ExitReturnedLoan initial SourceReview.second trace /\
  eval_cmd Reborrow.sig initial SourceReview.second
    (CSeq (drain [(9,10);(7,8)]) (CWrite 1 (VNat 3))) =
    Some (VUnit,ExitNormal,[(1,3)],SourceReview.input,eff_write 1) /\
  can_acquire (request 1 9 8) SourceReview.returned = false /\
  can_acquire (request 1 7 10) SourceReview.returned = false.
Proof.
  split; [|repeat split].
  eapply (reflect Reborrow.sig impl 3 call); [reflexivity|reflexivity].
Qed.

Theorem short :
  expand impl 2 call = None /\ exists c, expand impl 3 call = Some c.
Proof. split; [reflexivity|eexists; reflexivity]. Qed.

Theorem stalled :
  ~ provider Reborrow.weight Reborrow.sig Reborrow.auth public (fun op n => Invoke op n).
Proof.
  intro link.
  destruct (proj1 (link 0 2 (Reborrow.service 1 prior 9 10 2) eq_refl)) as [spec [same below]].
  injection same as <-. cbn [Reborrow.service rank] in below. lia.
Qed.

Theorem undercharged A Q E :
  ~ typed Reborrow.weight Reborrow.sig Reborrow.auth public SourceReview.returned call A Q E (fixed 2).
Proof.
  intro client.
  destruct (sound _ _ _ _ _ (Reborrow.implementation 1 prior 9 10) 3 _ _ _ _ _ _ client _ eq_refl)
    as [_ limit].
  pose proof (proj1 history) as ran.
  destruct (proj2 short) as [c built].
  pose proof (preserve _ _ _ _ _ _ _ _ _ _ ran _ _ built) as evaluated.
  injection built as <-. specialize (limit _ _ _ _ _ _ evaluated). cbn in limit. lia.
Qed.

Definition discarded :=
  CSeq (CSeq (CWrite 1 (VNat 5))
         (CSeq (CAcquireLoan (request 1 7 8)) (CSeq (CRet (VNat 42)) (CErr 9))))
       (CWrite 1 (VNat 0)).

Theorem strict :
  erase discarded <> discarded /\
  eval_cmd Reborrow.sig initial SourceReview.input (erase discarded) =
    Some (VNat 9,ExitResultErr,[(1,5)],SourceReview.input,eff_write 1) /\
  eval_cmd Reborrow.sig initial SourceReview.input discarded =
    Some (VNat 9,ExitResultErr,[(1,5)],SourceReview.input,eff_write 1).
Proof. split; [discriminate|now split]. Qed.

End CallReview.
