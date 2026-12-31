(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Lia.
Require Import sync_core source_safety_resources source_safety.
Import ListNotations SyncCore SourceResources SourceSafety.

Module SourceSteps.

Definition primitive c :=
  match c with CSeq _ _ | CIf _ _ _ => False | _ => True end.

(* A finished command takes its last primitive action. Abrupt exits
   propagate out of pending sequences without entering their right sides. *)
Inductive finished sig st d : Cmd -> Val -> ExitKind -> Store -> Delta -> EffectFootprint -> Prop :=
| Last c v ex st' d' e :
    primitive c -> eval_cmd sig st d c = Some (v,ex,st',d',e) ->
    finished sig st d c v ex st' d' e
| Escape first rest v ex st' d' e :
    ex <> ExitNormal -> finished sig st d first v ex st' d' e ->
    finished sig st d (CSeq first rest) v ex st' d' e.

Inductive step sig st d : Cmd -> Store -> Delta -> Cmd -> EffectFootprint -> Prop :=
| Branch b yes no :
    step sig st d (CIf b yes no) st d (if b then yes else no) eff_empty
| Inside first rest st' d' next e :
    step sig st d first st' d' next e ->
    step sig st d (CSeq first rest) st' d' (CSeq next rest) e
| Resume first rest v st' d' e :
    finished sig st d first v ExitNormal st' d' e ->
    step sig st d (CSeq first rest) st' d' rest e.

Lemma final sig st d c v ex st' d' e :
  finished sig st d c v ex st' d' e ->
  eval_cmd sig st d c = Some (v,ex,st',d',e).
Proof.
  induction 1; [assumption|]. cbn [eval_cmd]. rewrite IHfinished. now destruct ex.
Qed.

Lemma decompose sig st d c :
  forall v ex st' d' e, eval_cmd sig st d c = Some (v,ex,st',d',e) ->
  finished sig st d c v ex st' d' e \/
  exists mid D next cost, step sig st d c mid D next cost.
Proof.
  induction c; intros v0 ex st' d' e ran; try solve [left; apply Last; [exact I|exact ran]].
  - cbn [eval_cmd] in ran.
    destruct (eval_cmd sig st d c1) as [[[[[v1 ex1] st1] d1] e1]|] eqn:first; [|discriminate].
    destruct (IHc1 _ _ _ _ _ eq_refl) as [done|(mid & D & next & cost & moved)].
    + destruct ex1; [right; do 4 eexists; eapply Resume; exact done|..].
      all: injection ran as <- <- <- <- <-; left; apply Escape; [discriminate|exact done].
    + right. do 4 eexists. apply Inside. exact moved.
  - right. do 4 eexists. apply Branch.
Qed.

Lemma assoc a b c : eff_union (eff_union a b) c = eff_union a (eff_union b c).
Proof. unfold eff_union; cbn. now rewrite !app_assoc. Qed.

Lemma empty e : eff_union eff_empty e = e.
Proof. now destruct e. Qed.

Theorem preservation sig gam d c A Q E :
  CmdJudg sig gam d c A Q E ->
  forall st st' d' next e, represented st d -> step sig st d c st' d' next e ->
  represented st' d' /\ frame st st' e /\
  exists budget, CmdJudg sig gam d' next A Q budget /\ EffSub (eff_union e budget) E.
Proof.
  intros derive. induction derive; intros st st2 d2 next e valid move;
    try solve [inversion move].
  - inversion move; subst.
    + match goal with moved : step _ _ _ c1 _ _ _ _ |- _ =>
        destruct (IHderive _ _ _ _ _ valid moved) as [rep [outside [budget [typed bound]]]]
      end.
      split; [assumption|]. split; [assumption|]. exists (eff_union budget E2). split.
      * eapply CJ_Seq; eassumption.
      * rewrite <- assoc. apply eff_sub_union_mono; [assumption|apply eff_sub_refl].
    + match goal with done : finished _ _ _ c1 _ _ _ _ _ |- _ =>
        pose proof (final _ _ _ _ _ _ _ _ _ done) as ran
      end.
      destruct (cmd_judg_sound _ _ _ _ _ _ _ derive _ _ _ _ _ _ ran) as [post bound].
      destruct (progress _ _ _ _ _ _ _ derive _ valid)
        as (v1 & ex1 & s1 & D1 & e1 & actual & rep & value & outside).
      rewrite ran in actual. injection actual as <- <- <- <- <-.
      split; [assumption|]. split; [assumption|]. exists E2. split; [now apply H|].
      apply eff_sub_union_mono; [assumption|apply eff_sub_refl].
  - inversion move; subst. split; [assumption|]. split; [intros p _; reflexivity|].
    destruct b.
    + exists E1. split; [assumption|rewrite empty; apply eff_sub_union_l].
    + exists E2. split; [assumption|rewrite empty; apply eff_sub_union_r].
  - destruct (IHderive _ _ _ _ _ valid move) as [rep [outside [budget [typed bound]]]].
    split; [assumption|]. split; [assumption|]. exists budget. split; [assumption|].
    eapply eff_sub_trans; eassumption.
Qed.

Inductive prefix sig : Store -> Delta -> Cmd -> Store -> Delta -> Cmd -> EffectFootprint -> Prop :=
| Initial st d c : prefix sig st d c st d c eff_empty
| More st d c mid D next cost st' d' rest trace :
    step sig st d c mid D next cost ->
    prefix sig mid D next st' d' rest trace ->
    prefix sig st d c st' d' rest (eff_union cost trace).

Lemma replay_step sig st d c mid D next cost :
  step sig st d c mid D next cost ->
  forall v ex st' d' e, eval_cmd sig mid D next = Some (v,ex,st',d',e) ->
  eval_cmd sig st d c = Some (v,ex,st',d',eff_union cost e).
Proof.
  induction 1; intros w kind out after actual run; cbn [eval_cmd].
  - rewrite empty. now destruct b.
  - cbn [eval_cmd] in run.
    destruct (eval_cmd sig st' d' next) as [[[[[v1 ex1] s1] D1] e1]|] eqn:first_run; [|discriminate].
    rewrite (IHstep _ _ _ _ _ eq_refl). destruct ex1.
    + destruct (eval_cmd sig s1 D1 rest) as [[[[[v2 ex2] s2] D2] e2]|]; [|discriminate].
      injection run as <- <- <- <- <-. now rewrite assoc.
    + now injection run as <- <- <- <- <-.
    + now injection run as <- <- <- <- <-.
    + now injection run as <- <- <- <- <-.
    + now injection run as <- <- <- <- <-.
  - now rewrite (final _ _ _ _ _ _ _ _ _ H), run.
Qed.

Lemma replay sig st d c mid D next trace :
  prefix sig st d c mid D next trace ->
  forall v ex st' d' e, eval_cmd sig mid D next = Some (v,ex,st',d',e) ->
  eval_cmd sig st d c = Some (v,ex,st',d',eff_union trace e).
Proof.
  induction 1; intros v ex out after actual run.
  - now rewrite empty.
  - rewrite assoc. eapply replay_step; [exact H|]. now apply IHprefix.
Qed.

Lemma residual sig st d c mid D next trace :
  prefix sig st d c mid D next trace ->
  forall gam A Q E, CmdJudg sig gam d c A Q E -> represented st d ->
  represented mid D /\ frame st mid trace /\
  exists budget, CmdJudg sig gam D next A Q budget /\ EffSub (eff_union trace budget) E.
Proof.
  induction 1; intros gam A Q E derive valid.
  - split; [assumption|]. split; [intros p _; reflexivity|].
    exists E. split; [assumption|rewrite empty; apply eff_sub_refl].
  - destruct (preservation _ _ _ _ _ _ _ derive _ _ _ _ _ valid H)
      as [rep [outside [budget [typed bound]]]].
    destruct (IHprefix _ _ _ _ typed rep) as [rep2 [outside2 [remaining [typed2 bound2]]]].
    split; [assumption|]. split; [eapply compose; eassumption|].
    exists remaining. split; [assumption|]. rewrite assoc.
    eapply eff_sub_trans; [|exact bound]. apply eff_sub_union_mono; [apply eff_sub_refl|assumption].
Qed.

(* Every reachable residual either finishes with this result or takes
   another step. Its continuation, when run, accounts for exactly the
   suffix of the original ordered read, write, and call lists. *)
Theorem prefixes sig auth d G c body A Q E st mid D next trace :
  CmdJudg sig (mkGamma G auth) d c A Q E ->
  closing G c body -> represented st d -> prefix sig st d body mid D next trace ->
  represented mid D /\ frame st mid trace /\ EffSub trace E /\
  exists budget v ex out after actual,
    CmdJudg sig (mkGamma [] auth) D next A Q budget /\
    EffSub (eff_union trace budget) E /\
    (finished sig mid D next v ex out after actual \/
      exists s delta cmd cost, step sig mid D next s delta cmd cost) /\
    eval_cmd sig mid D next = Some (v,ex,out,after,actual) /\
    eval_cmd sig st d body = Some (v,ex,out,after,eff_union trace actual) /\
    eval_cmd sig st d (erase_proofs body) = Some (v,ex,out,after,eff_union trace actual) /\
    represented out after /\ result [] A v ex after /\ Q ex after /\
    EffSub actual budget /\ frame st out (eff_union trace actual).
Proof.
  intros derive env valid path.
  destruct (residual _ _ _ _ _ _ _ _ path _ _ _ _ (instantiate _ _ _ _ _ _ _ _ _ env derive) valid)
    as [rep [outside [budget [typed bound]]]].
  destruct (safety _ _ _ _ _ _ _ _ _ _ typed (Closed next) rep)
    as (v & ex & out & after & actual & run & _ & final_rep & value & post & limited & last_frame).
  split; [exact rep|]. split; [assumption|].
  split; [eapply eff_sub_trans; [apply eff_sub_union_l|exact bound]|].
  exists budget,v,ex,out,after,actual.
  pose proof (decompose _ _ _ _ _ _ _ _ _ run) as move.
  pose proof (replay _ _ _ _ _ _ _ _ path _ _ _ _ _ run) as all.
  rewrite eval_erase_proofs. repeat (split; [assumption|]). now apply compose with mid.
Qed.

Fixpoint size c :=
  match c with
  | CSeq a b | CIf _ a b => S (size a + size b)
  | _ => 0
  end.

Lemma decrease sig st d c mid D next e :
  step sig st d c mid D next e -> size next < size c.
Proof.
  induction 1; cbn.
  - destruct b; lia.
  - lia.
  - lia.
Qed.

(* This measure counts structural control nodes. Calls in this evaluator
   are signature actions, with no recursion or foreign implementation. *)
Theorem termination sig gam st d c A Q E :
  CmdJudg sig gam d c A Q E -> represented st d ->
  exists mid D next trace v ex out after actual,
    prefix sig st d c mid D next trace /\
    finished sig mid D next v ex out after actual /\
    eval_cmd sig st d c = Some (v,ex,out,after,eff_union trace actual).
Proof.
  remember (size c) as n eqn:count. assert (bound : size c <= n) by lia. clear count.
  revert st d c E bound. induction n as [|n ih]; intros st d c E bound typed valid;
    destruct (progress _ _ _ _ _ _ _ typed _ valid) as (v & ex & out & after & actual & run & _);
    destruct (decompose _ _ _ _ _ _ _ _ _ run) as [done|(mid & D & next & cost & move)].
  - exists st,d,c,eff_empty,v,ex,out,after,actual. rewrite empty. split; [constructor|now split].
  - pose proof (decrease _ _ _ _ _ _ _ _ move). lia.
  - exists st,d,c,eff_empty,v,ex,out,after,actual. rewrite empty. split; [constructor|now split].
  - destruct (preservation _ _ _ _ _ _ _ typed _ _ _ _ _ valid move)
      as [rep [_ [budget [derive _]]]].
    pose proof (decrease _ _ _ _ _ _ _ _ move).
    destruct (ih mid D next budget ltac:(lia) derive rep)
      as (s & D1 & last & trace & w & exit & final_st & final_d & e & path & done & all).
    exists s,D1,last,(eff_union cost trace),w,exit,final_st,final_d,e.
    split; [eapply More; eassumption|]. split; [assumption|].
    rewrite assoc. eapply replay_step; eassumption.
Qed.

End SourceSteps.
