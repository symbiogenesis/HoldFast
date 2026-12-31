(* SPDX-License-Identifier: Apache-2.0 *)

(* Compare [generated goals](source_contracts_core.v#lower) for a closed
   program and its erasure against the [safety proof](source_safety_review.v#accepted). *)
From Stdlib Require Import Lists.List.
Require Import sync_core source_contracts source_contracts_core source_safety source_safety_review.
Import ListNotations SyncCore Contracts ContractCore.

Module CoreReview.
Definition exact : forall sig st d c Q,
  ((forall s, s = initial st d -> entry (generate (lower sig c) [] Q) s) /\
   obligations (generate (lower sig c) [] Q)) <->
  exists v ex out after actual,
    eval_cmd sig st d c = Some (v,ex,out,after,actual) /\
    Q (reason ex) (State v out after actual) := ContractCore.exact.

Definition rules : forall sig st d c Q,
  derives (fun s => s = initial st d) (erase (lower sig c)) Q <->
  exists v ex out after actual,
    eval_cmd sig st d c = Some (v,ex,out,after,actual) /\
    Q (reason ex) (State v out after actual) := ContractCore.derivable.

Theorem all_exits sig auth d G c body A Q E st R :
  CmdJudg sig (mkGamma G auth) d c A Q E ->
  SourceSafety.closing G c body -> SourceReview.entry st d ->
  exists v ex out after actual,
    eval_cmd sig st d body = Some (v,ex,out,after,actual) /\
    eval_cmd sig st d (erase_proofs body) = Some (v,ex,out,after,actual) /\
    SourceReview.entry out after /\ SourceReview.payload A v ex after /\
    Q ex after /\ EffSub actual E /\
    (forall p, ~ In p (eff_writes actual) -> store_get p out = store_get p st) /\
    (verifies (fun s => s = initial st d) (lower sig body) [] R <->
     R (reason ex) (State v out after actual)) /\
    (verifies (fun s => s = initial st d) (lower sig (erase_proofs body)) [] R <->
     R (reason ex) (State v out after actual)).
Proof.
  intros J C H. destruct (SourceReview.accepted _ _ _ _ _ _ _ _ _ _ J C H)
    as (v & ex & out & after & actual & L & U & T & P & X & F & B).
  exists v,ex,out,after,actual. do 7 (split; [assumption|]).
  rewrite !ContractCore.exact. unfold delivers. rewrite L, U.
  split; split; try (intros (w & k & t & D & e & Eq & Rw); now inversion Eq; subst).
  all: intro; do 5 eexists; split; [reflexivity|assumption].
Qed.

Example read_view : verifies (fun s => s = initial [(1,7)] SourceReview.second)
  (lower SourceReview.api SourceReview.inspect) []
  (fun k s => k = Next /\ value s = VNat 7 /\ resources s = SourceReview.second /\
     trace s = mkEffects [1;1] [] [4]).
Proof. apply exact. do 5 eexists. split; [reflexivity|repeat split]. Qed.

Example writer_blocked : ~ verifies (fun s => s = initial [(1,7)] SourceReview.second)
  (lower SourceReview.api SourceReview.update) [] (fun _ _ => True).
Proof. rewrite ContractCore.exact. intros (? & ? & ? & ? & ? & E & _). discriminate. Qed.
End CoreReview.
