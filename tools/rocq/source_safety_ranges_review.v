(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Lia.
Require Import sync_core source_safety_resources source_safety source_safety_steps
  source_safety_review source_safety_calls source_safety_execution source_safety_chain
  source_safety_calls_review source_safety_ranges source_safety_protected source_safety_range_call.
Import ListNotations SyncCore SourceResources SourceSteps SourceCalls SourceExecution RangeLoans.

Module RangeReview.

(* The order in the policy is newest first. The independent test on
   existing and new pairs does not inspect any intermediate state. *)
Definition apart x y :=
  ln_id x <> ln_id y /\ ln_duty x <> ln_duty y /\
  (ln_parent x = ln_parent y -> ln_shared x = true /\ ln_shared y = true).
Definition allowed d x :=
  ln_active x = true /\ ln_local x = true /\
  (lookup_owner (d_owners d) (ln_parent x) = Some OwnerOwned \/
    (lookup_owner (d_owners d) (ln_parent x) = Some OwnerSuspended /\
      exists y, In y (d_loans d) /\ ln_parent y = ln_parent x)) /\
  forall y, In y (d_loans d) -> apart x y.

Theorem decision : forall sig st d xs, resources d ->
  ((Forall (allowed d) xs /\ independent xs) /\
    eval_cmd sig st d (acquire_all xs) = Some (VUnit,ExitNormal,st,held d xs,eff_empty)) \/
  (~ (Forall (allowed d) xs /\ independent xs) /\ eval_cmd sig st d (acquire_all xs) = None).
Proof. exact RangeLoans.exact_batch. Qed.

Theorem separation : forall d p n q m id token a b,
  let first := span p n id token a in
  let second := span q m (id+n) (token+n) b in
  (Forall (allowed d) (second ++ first) /\ independent (second ++ first)) <->
  Forall (allowed d) first /\ Forall (allowed d) second /\
    (n = 0 \/ m = 0 \/ p+n <= q \/ q+m <= p \/ (a = true /\ b = true)).
Proof. exact RangeLoans.overlap. Qed.

Theorem typing : forall sig gam d xs, resources d -> Forall (allowed d) xs /\ independent xs ->
  CmdJudg sig gam d (acquire_all xs) TyUnit
    (fun ex after => ex = ExitNormal /\ after = held d xs) eff_empty /\
  CmdJudg sig gam (held d xs) (release_all xs) TyUnit
    (fun ex after => ex = ExitNormal /\ after = d) eff_empty.
Proof. exact RangeLoans.typing. Qed.

Theorem restoration : forall sig st d xs, resources d -> Forall (allowed d) xs /\ independent xs ->
  eval_cmd sig st (held d xs) (release_all xs) = Some (VUnit,ExitNormal,st,d,eff_empty).
Proof. exact RangeLoans.release. Qed.

(* Include the actual trace, even if a final store comparison alone
   would hide a temporary write to the borrowed cell. *)
Definition protected x st ex out after e :=
  SourceReview.entry out after /\
  (match ex with
   | ExitNormal => In x (d_loans after)
   | _ => if ln_local x
          then ~ In (ln_id x) (map ln_id (d_loans after)) /\ ~ In (ln_duty x) (d_duties after)
          else In x (d_loans after)
   end) /\
  (~ In (ln_parent x) (eff_writes e) /\ (ln_shared x = false -> ~ In (ln_parent x) (eff_reads e))) /\
  store_get (ln_parent x) out = store_get (ln_parent x) st.

Definition guard sig (impl : providers) p d x :=
  In x (d_loans d) /\ LoanFrame.guards sig x p /\
  forall op n, LoanFrame.guards sig x (impl op n).

Theorem every_prefix : forall weight sig auth api impl level d p A Q E g st,
  CallReview.provider weight sig auth api impl -> scoped api level p ->
  typed weight sig auth api d p A Q E g -> SourceReview.entry st d ->
  exists c v ex out after actual,
    (forall fuel, level <= fuel -> expand impl fuel p = Some c) /\
    runs sig impl st d p v ex out after actual /\
    SourceReview.entry out after /\ SourceReview.payload A v ex after /\ Q ex after /\ EffSub actual E /\
    (forall x, guard sig impl p d x -> protected x st ex out after actual) /\
    forall body, body = c \/ body = erase_proofs (trim c) ->
    forall mid D next trace, prefix sig st d body mid D next trace ->
      (forall x, guard sig impl p d x -> protected x st ExitNormal mid D trace) /\
      exists rest, eval_cmd sig mid D next = Some (v,ex,out,after,rest) /\
        actual = eff_union trace rest /\ units weight (eff_calls trace) <= ceiling g /\
        floor g ex <= units weight (eff_calls trace) + units weight (eff_calls rest) <= ceiling g.
Proof. exact LoanFrame.safety. Qed.

Theorem cleanup : forall ex d xs,
  resources d -> NoActiveLocalLoans d -> NoDup (map fst (d_owners d)) ->
  Forall (allowed d) xs /\ independent xs ->
  close_non_escaping_loans ex (held d xs) = Some d.
Proof. exact RangeCall.clear_batch. Qed.

Import RangeCall.

Theorem provider : forall l k,
  CallReview.provider (fun _ => 1) Reborrow.sig [AuthMemoryLoan;AuthEffect] (api l k) (body l k).
Proof. exact implementation. Qed.

Theorem privacy : forall l k x, ready l -> In x (d_loans (held (base l) (batch l))) ->
  forall op n, LoanFrame.guards Reborrow.sig x (body l k op n).
Proof. exact private. Qed.

Theorem exact_check : forall sig d c,
  LoanFrame.check_frame sig d c = true <->
  forall x, In x (d_loans d) -> LoanFrame.protects sig x c.
Proof. exact LoanFrame.checked. Qed.

Theorem certified : forall l k n fuel c, ready l ->
  expand (body l k) fuel (Invoke 0 n) = Some c ->
  LoanFrame.check_frame Reborrow.sig (held (base l) (batch l)) c = true.
Proof. exact scoped_call. Qed.

Theorem checked_invocation : forall l k n impl fuel c st,
  let d := held (base l) (batch l) in
  let final := match k with
    | ExitNormal => d
    | _ => match k with
           | ExitReturnedLoan => add_loan_entry (mkLoan (id l) (input l) true false true (token l)) (base l)
           | _ => base l end
    end in
  ready l -> SourceReview.entry st (base l) ->
  CallReview.provider (fun _ => 1) Reborrow.sig [AuthMemoryLoan;AuthEffect] (api l k) impl ->
  expand impl fuel (Invoke 0 n) = Some c ->
  LoanFrame.check_frame Reborrow.sig d c = true ->
  exists v out actual,
    runs Reborrow.sig impl st d (Invoke 0 n) v k out final actual /\
    (forall x, In x (d_loans d) -> protected x st k out final actual) /\
    forall cmd, cmd = c \/ cmd = erase_proofs (trim c) ->
      forall mid D next trace, prefix Reborrow.sig st d cmd mid D next trace ->
      (forall x, In x (d_loans d) -> protected x st ExitNormal mid D trace) /\
      exists rest, eval_cmd Reborrow.sig mid D next = Some (v,k,out,final,rest) /\
        actual = eff_union trace rest /\
        units (fun _ => 1) (eff_calls trace) + units (fun _ => 1) (eff_calls rest) = S n.
Proof. exact checked_call. Qed.

Theorem opaque : forall l k n impl st,
  ready l -> SourceReview.entry st (base l) ->
  CallReview.provider (fun _ => 1) Reborrow.sig [AuthMemoryLoan;AuthEffect] (api l k) impl ->
  let after := match k with
    | ExitReturnedLoan => add_loan_entry (mkLoan (id l) (input l) true false true (token l)) (base l)
    | _ => base l end in
  exists c v out actual,
    expand impl (S n) (client l n) = Some c /\
    runs Reborrow.sig impl st (base l) (client l n) v k out after actual /\
    eval_cmd Reborrow.sig st (base l) (erase_proofs (trim c)) = Some (v,k,out,after,actual) /\
    SourceReview.entry out after /\
    units (fun _ => 1) (eff_calls actual) = S n /\
    (forall r, r <> scratch l -> store_get r out = store_get r st) /\
    (k = ExitReturnedLoan -> v = VReturnedView (id l) (input l)).
Proof. exact dispatch. Qed.

Theorem reuse : forall l st n old, ready l -> store_get (input l) st = Some old ->
  let d := base l in let p := input l in let i := id l in
  let after := add_loan_entry (mkLoan i p true false true (token l)) d in
  eval_cmd Reborrow.sig st after (CReadView (VReturnedView i p)) =
    Some (VNat old,ExitNormal,st,after,eff_read p) /\
  eval_cmd Reborrow.sig st after (CWrite p (VNat n)) = None /\
  close_loan_in_delta i after = Some d /\
  close_loan_in_delta i d = None /\
  eval_cmd Reborrow.sig st d (CReadView (VReturnedView i p)) = None /\
  eval_cmd Reborrow.sig st after (CSeq (CCloseLoan i) (CWrite p (VNat n))) =
    Some (VUnit,ExitNormal,store_set p n st,
      mkDelta (set_init p Init (d_init d)) (d_owners d) (d_loans d) (d_duties d),eff_write p).
Proof. exact resume. Qed.

(* A preexisting returned loan at 7 is independent of the two readers
   at 2, the exclusive tail at 4 and 5, and the scratch cell at 6. *)
Definition initial :=
  mkDelta [(1,Init);(2,Init);(3,Init);(4,Init);(5,Init);(6,Init);(7,Init)]
    [(1,OwnerOwned);(2,OwnerOwned);(3,OwnerOwned);(4,OwnerOwned);(5,OwnerOwned);(6,OwnerOwned);
     (7,OwnerSuspended)] [mkLoan 9 7 true false true 19] [19].
Definition memory := [(1,21);(2,22);(3,23);(4,24);(5,25);(6,26);(7,27)].
Definition first := span 1 2 10 20 true.
Definition second := span 2 2 12 22 true.
Definition writer := span 4 2 14 24 false.
Definition mixed := writer ++ second ++ first.
Definition trial := Layout initial mixed 2 6 16 26.

Lemma entry : SourceReview.entry memory initial.
Proof.
  split.
  - intros p. cbn. do 7 (destruct (Nat.eqb p _); [intros; eexists; reflexivity|]). discriminate.
  - constructor.
    + repeat constructor; easy.
    + repeat constructor; easy.
    + reflexivity.
    + constructor; [split; [reflexivity|now right]|constructor].
    + now intros x [<-|[]].
    + intros x y [<-|[]] [<-|[]] ne. contradiction.
Qed.

Theorem inhabited : ready trial /\ SourceReview.entry memory initial.
Proof.
  split; [|exact entry]. constructor; try reflexivity.
  - exact (proj2 entry).
  - now intros x [<-|[]].
  - cbn. repeat constructor; cbn; intuition discriminate.
  - destruct (decision Reborrow.sig memory initial
      (SharedChain.request 2 16 26 :: mixed) (proj2 entry)) as [[ok _]|[_ bad]].
    + exact ok.
    + discriminate.
  - cbn. tauto.
  - cbn. intuition discriminate.
Qed.

Theorem reject :
  let attempt xs := eval_cmd Reborrow.sig memory initial (acquire_all xs) in
  attempt (span 2 2 12 22 false ++ first) = None /\
  attempt (span 2 2 12 22 true ++ span 1 2 10 20 false) = None /\
  attempt (span 2 2 12 22 false ++ span 1 2 10 20 false) = None /\
  attempt (span 4 2 11 22 false ++ first) = None /\
  attempt (span 4 2 12 21 false ++ first) = None /\
  attempt (span 7 1 17 27 false) = None /\
  attempt (span 8 1 17 27 true) = None /\
  attempt (span 2 0 10 20 false ++ first) =
    Some (VUnit,ExitNormal,memory,held initial first,eff_empty).
Proof. now repeat split. Qed.

Definition early_release := CSeq (CCloseLoan 14)
   (CSeq (CWrite 4 (VNat 99)) (CSeq (CWrite 4 (VNat 24))
       (CAcquireLoan (mkLoan 14 4 false true true 24)))).

Theorem temporary :
  let x := mkLoan 14 4 false true true 24 in
  let active := held initial [x] in
  eval_cmd Reborrow.sig memory active early_release =
    Some (VUnit,ExitNormal,memory,active,mkEffects [] [4;4] []) /\
  LoanFrame.check_frame Reborrow.sig active early_release = false /\
  ~ LoanFrame.protects Reborrow.sig x (CIf false (CReturnLoan 14) CNoop) /\
  ~ LoanFrame.protects (mkSigma [(0,(AuthEffect,eff_read 4))]) x (CCall 0 AuthEffect).
Proof.
  cbn. split; [reflexivity|]. split; [reflexivity|]. split; [tauto|].
  intros guard. exact (proj2 (guard _ _ eq_refl) eq_refl (or_introl eq_refl)).
Qed.

Definition output := [(1,21);(2,22);(3,23);(4,24);(5,25);(6,0);(7,27)].
Definition trace := mkEffects [2;2] [6;6] [0;0;0].
Theorem exits :
  let call k v D := runs Reborrow.sig (body trial k) memory initial (client trial 2) v k output D trace in
  call ExitNormal VUnit initial /\
  call ExitResultErr (VNat 13) initial /\
  call ExitBreak VUnit initial /\
  call ExitContinue VUnit initial /\
  call ExitReturnedLoan (VReturnedView 16 2) (add_loan_entry (mkLoan 16 2 true false true 26) initial).
Proof.
  cbv zeta. repeat split; eapply (reflect Reborrow.sig _ 3 (client trial 2)); reflexivity.
Qed.

End RangeReview.
