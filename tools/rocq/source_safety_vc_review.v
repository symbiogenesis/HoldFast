(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Lia.
Require Import sync_core source_contracts source_contracts_core source_safety_review
  source_safety_calls source_safety_execution source_safety_chain source_safety_calls_review
  source_safety_vc.
Import ListNotations SyncCore SourceCalls SourceExecution SharedChain CallVC.

Module ClientReview.

Theorem independent : forall weight sig auth api level p st d R,
  scoped api level p -> generate weight sig auth api p st d R ->
  forall impl, CallReview.provider weight sig auth api impl ->
    (exists v ex out after actual,
       runs sig impl st d p v ex out after actual /\ R v ex out after actual) /\
    (forall v ex out after actual, runs sig impl st d p v ex out after actual ->
       R v ex out after actual) /\
    forall fuel, level <= fuel ->
      exists c, expand impl fuel p = Some c /\
      (forall code, code = c \/ code = erase_proofs (trim c) ->
        Contracts.verifies (fun s => s = ContractCore.initial st d)
          (ContractCore.lower sig code) []
          (fun k s => R (ContractCore.value s) (decode k) (ContractCore.memory s)
            (ContractCore.resources s) (ContractCore.trace s))).
Proof.
  intros weight sig auth api level p st d R ranked vc impl linked.
  destruct (link_client _ _ _ _ _ _ _ _ _ _ linked ranked vc) as [exists_run [all complete]].
  split; [exact exists_run|]. split; [exact all|]. intros fuel bound.
  destruct (complete fuel bound) as (c & built & direct & erased).
  exists c. split; [exact built|]. intros code [-> | ->]; assumption.
Qed.

Definition client := Then (Block (CRead 1))
  (Choose true (Then CallReview.call (Block (CWrite 1 (VNat 0)))) (Invoke 0 1)).

(* The first read contributes to the trace. Neither the caller's late
   write nor any private write is permitted on the loan-return path. *)
Theorem public_only :
  scoped CallReview.public 3 client /\
  generate Reborrow.weight Reborrow.sig Reborrow.auth CallReview.public client
    CallReview.initial SourceReview.returned
    (fun _ ex out after e => ex = ExitReturnedLoan /\ after = SourceReview.second /\
      store_get 1 out = Some 7 /\ In 1 (eff_reads e) /\ eff_writes e = [] /\
      length (eff_calls e) = 3).
Proof.
  split.
  - split; [exact I|]. split.
    + split; [exists (Reborrow.service 1 CallReview.prior 9 10 2); split; [reflexivity|cbn; lia]|exact I].
    + exists (Reborrow.service 1 CallReview.prior 9 10 1). split; [reflexivity|cbn; lia].
  - unfold client. cbn [generate]. apply blocks.
    do 5 eexists. split; [reflexivity|]. cbn [generate CallReview.call].
    destruct (invariant _ _ _ _ CallReview.prior_live) as [ok [no [init [parent _]]]].
    exists (Reborrow.service 1 CallReview.prior 9 10 2). split; [reflexivity|]. split.
    + change (Reborrow.start 1 CallReview.prior 9 10 SourceReview.returned).
      unfold Reborrow.start. repeat (split; [assumption|]). reflexivity.
    + split; [reflexivity|]. split; [apply can_discharge_reflect; reflexivity|]. split.
      * split; [exact (proj1 (proj1 (proj2 (SourceReview.read 7))))|exact ok].
      * intros v ex out after e [_ [_ [[-> ->] [[_ [writes _]] [frame bound]]]]].
        assert (empty : eff_writes e = []).
        { destruct (eff_writes e) as [|x xs]; [reflexivity|].
          exfalso. apply (writes x). now left. }
        assert (same : store_get 1 out = Some 7).
        { rewrite frame; [reflexivity|rewrite empty; easy]. }
        change (3 <= units Reborrow.weight (eff_calls e) <= 3) in bound.
        assert (cost : forall xs, units Reborrow.weight xs = length xs).
        { induction xs; [reflexivity|]. cbn. now rewrite IHxs. }
        rewrite cost in bound. repeat split; [assumption|now left|exact empty|cbn; lia].
Qed.

Theorem no_summary :
  ~ generate Reborrow.weight Reborrow.sig Reborrow.auth CallReview.public (Invoke 1 0)
      CallReview.initial SourceReview.returned (fun _ _ _ _ _ => True).
Proof. intros [spec [decl _]]. discriminate. Qed.

Theorem required_error :
  ~ generate Reborrow.weight Reborrow.sig Reborrow.auth CallReview.public
    (Then (Block CallReview.discarded) CallReview.call)
    CallReview.initial SourceReview.input (fun _ ex _ _ _ => ex = ExitReturnedLoan).
Proof.
  cbn [generate]. rewrite blocks. intros (v & ex & out & after & e & E & H).
  rewrite (proj2 (proj2 CallReview.strict)) in E. inversion E; subst. discriminate.
Qed.

End ClientReview.
