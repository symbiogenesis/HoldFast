(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat.
Require Import sync_core source_safety_resources.
Import ListNotations SyncCore SourceResources.

Module SourceSafety.

Definition backed (st : Store) d := forall p,
  lookup_init (d_init d) p = Some Init -> exists n, store_get p st = Some n.

Definition represented st d := backed st d /\ resources d.

Definition frame st st' actual := forall p,
  ~ In p (eff_writes actual) -> store_get p st' = store_get p st.

(* A sequence passes an early exit through without running its continuation.
   Only a normal result therefore has the type of the full sequence. *)
Definition result G A v ex d :=
  match ex with
  | ExitNormal => exists u, HasValType G v A PhaseRuntime u
  | ExitResultErr => (exists n, v = VNat n) /\ NoActiveLocalLoans d
  | ExitReturnedLoan =>
      (exists id p, v = VReturnedView id p /\ returned_view_parent v d = Some p) /\
      NoActiveLocalLoans d
  | ExitBreak | ExitContinue => v = VUnit /\ NoActiveLocalLoans d
  end.

Lemma other_init p l m :
  p <> l -> lookup_init (set_init l Init m) p = lookup_init m p.
Proof.
  intros ne. induction m as [|[k s] rest ih]; cbn.
  - now rewrite (proj2 (Nat.eqb_neq _ _) ne).
  - destruct (Nat.eqb_spec l k) as [->|]; cbn.
    + now rewrite (proj2 (Nat.eqb_neq _ _) ne).
    + destruct (p =? k); auto.
Qed.

Lemma write st d l n :
  represented st d ->
  represented (store_set l n st) (mkDelta (set_init l Init (d_init d))
    (d_owners d) (d_loans d) (d_duties d)).
Proof.
  intros [values [ids tokens exacts valid owners compatible]]. split; [|now constructor].
  intros p init. destruct (Nat.eq_dec p l) as [->|ne].
  - exists n. apply store_get_set_eq.
  - rewrite store_get_set_neq by assumption. apply values.
    cbn in init. now rewrite other_init in init.
Qed.

Lemma reindex st d d' :
  represented st d -> resources d' -> d_init d' = d_init d -> represented st d'.
Proof.
  intros [values _] valid same. split; [|exact valid]. unfold backed. now rewrite same.
Qed.

Lemma compose st st1 st2 e1 e2 :
  frame st st1 e1 -> frame st1 st2 e2 -> frame st st2 (eff_union e1 e2).
Proof.
  intros left right p outside. cbn in outside.
  transitivity (store_get p st1).
  - apply right. intro member. apply outside, in_or_app. now right.
  - apply left. intro member. apply outside, in_or_app. now left.
Qed.

Theorem progress sig gam d c A Q E :
  CmdJudg sig gam d c A Q E ->
  forall st, represented st d ->
  exists v ex st' d' actual,
    eval_cmd sig st d c = Some (v,ex,st',d',actual) /\
    represented st' d' /\ result (gam_vals gam) A v ex d' /\ frame st st' actual.
Proof.
  intros derive. induction derive; intros st valid; cbn [eval_cmd].
  - do 5 eexists. split; [reflexivity|]. split; [exact valid|].
    split; [exists Unrestricted; constructor|intros p0 _; reflexivity].
  - do 5 eexists. split; [reflexivity|]. split; [exact valid|].
    split; [now exists u|intros p0 _; reflexivity].
  - rewrite H. destruct (finish _ _ _ (proj2 valid) H) as [ok [same clear]].
    do 5 eexists. split; [reflexivity|]. split; [eapply reindex; eassumption|].
    split; [split; [now exists code|assumption]|intros p0 _; reflexivity].
  - rewrite H. destruct (finish _ _ _ (proj2 valid) H) as [ok [same clear]].
    do 5 eexists. split; [reflexivity|]. split; [eapply reindex; eassumption|].
    split; [now split|intros p0 _; reflexivity].
  - rewrite H. destruct (finish _ _ _ (proj2 valid) H) as [ok [same clear]].
    do 5 eexists. split; [reflexivity|]. split; [eapply reindex; eassumption|].
    split; [now split|intros p0 _; reflexivity].
  - rewrite H. destruct (handoff _ _ _ _ (proj2 valid) H) as [ok [same [clear view]]].
    do 5 eexists. split; [reflexivity|]. split; [eapply reindex; eassumption|].
    split; [split; [exists lid,p; now split|assumption]|intros p0 _; reflexivity].
  - rewrite H1. do 5 eexists. split; [reflexivity|]. split; [now apply write|].
    split; [exists Unrestricted; constructor|].
    intros p outside. apply store_get_set_neq. cbn in outside. intuition.
  - destruct (proj1 valid _ H1) as [n read]. rewrite H0, H1, read.
    do 5 eexists. split; [reflexivity|]. split; [exact valid|].
    split; [exists Unrestricted; constructor|intros p0 _; reflexivity].
  - destruct (proj1 valid _ H1) as [n read]. rewrite H0, H1, read.
    do 5 eexists. split; [reflexivity|]. split; [exact valid|].
    split; [exists Unrestricted; constructor|intros p0 _; reflexivity].
  - rewrite H. do 5 eexists. split; [reflexivity|].
    split; [split; [exact (proj1 valid)|exact (acquire _ _ (proj2 valid) H)]|].
    split; [exists Unrestricted; constructor|intros p0 _; reflexivity].
  - rewrite H. destruct (close _ _ _ (proj2 valid) H) as [ok same].
    do 5 eexists. split; [reflexivity|]. split; [eapply reindex; eassumption|].
    split; [exists Unrestricted; constructor|intros p0 _; reflexivity].
  - rewrite H. do 5 eexists. split; [reflexivity|]. split; [exact valid|].
    split; [exists Unrestricted; constructor|intros p0 _; reflexivity].
  - do 5 eexists. split; [reflexivity|]. split; [exact valid|].
    split; [exists Unrestricted; constructor|intros p0 _; reflexivity].
  - destruct (IHderive _ valid) as (v & ex & st1 & d1 & e1 & ran & rep & typed & unchanged).
    rewrite ran. destruct ex.
    + pose proof (proj1 (cmd_judg_sound _ _ _ _ _ _ _ derive _ _ _ _ _ _ ran)) as post.
      destruct (H0 _ post _ rep) as (w & ex & st2 & d2 & e2 & more & rep2 & typed2 & unchanged2).
      rewrite more. do 5 eexists. split; [reflexivity|]. split; [assumption|].
      split; [assumption|eapply compose; eassumption].
    + do 5 eexists. split; [reflexivity|]. exact (conj rep (conj typed unchanged)).
    + do 5 eexists. split; [reflexivity|]. exact (conj rep (conj typed unchanged)).
    + do 5 eexists. split; [reflexivity|]. exact (conj rep (conj typed unchanged)).
    + do 5 eexists. split; [reflexivity|]. exact (conj rep (conj typed unchanged)).
  - destruct b; auto.
  - now apply IHderive.
Qed.

Fixpoint substitute x v c :=
  match c with
  | CRet w => CRet (subst_val x v w)
  | CWrite p w => CWrite p (subst_val x v w)
  | CReadView w => CReadView (subst_val x v w)
  | CSeq first rest => CSeq (substitute x v first) (substitute x v rest)
  | CIf b yes no => CIf b (substitute x v yes) (substitute x v no)
  | _ => c
  end.

Theorem substitution sig gam d c A Q E :
  CmdJudg sig gam d c A Q E ->
  forall G x T phase use w,
    gam_vals gam = (x,(T,phase,use)) :: G ->
    HasValType [] w T phase use ->
    CmdJudg sig (mkGamma G (gam_auths gam)) d (substitute x w c) A Q E.
Proof.
  induction 1; intros G x T phase use w env typed; cbn [substitute subst_val].
  - now apply CJ_Noop.
  - eapply CJ_Ret; [|assumption]. rewrite env in H.
    eapply value_substitution_preserves_phase_and_typing; eassumption.
  - now apply CJ_Err with d'.
  - now apply CJ_Break with d'.
  - now apply CJ_Continue with d'.
  - now apply CJ_ReturnLoan with d'.
  - now apply CJ_Write.
  - now apply CJ_Read.
  - destruct view; try discriminate. now apply CJ_ReadView.
  - now apply CJ_AcquireLoan.
  - now apply CJ_CloseLoan with d'.
  - now apply CJ_Call.
  - now apply CJ_InlineProof.
  - eapply CJ_Seq; [eapply IHCmdJudg; eassumption| |exact H2].
    intros d1 post. eapply H1; eassumption.
  - apply CJ_If; [eapply IHCmdJudg1|eapply IHCmdJudg2]; eassumption.
  - eapply CJ_SubEffect; [exact H|]. eapply IHCmdJudg; eassumption.
Qed.

Inductive closing : GammaVals -> Cmd -> Cmd -> Prop :=
| Closed c : closing [] c c
| Bind G x T phase use v c body :
    HasValType [] v T phase use ->
    closing G (substitute x v c) body ->
    closing ((x,(T,phase,use)) :: G) c body.

Theorem instantiate sig auth d G c body A Q E :
  closing G c body -> CmdJudg sig (mkGamma G auth) d c A Q E ->
  CmdJudg sig (mkGamma [] auth) d body A Q E.
Proof.
  induction 1; [auto|]. intro derive. apply IHclosing.
  exact (substitution _ _ _ _ _ _ _ derive _ _ _ _ _ _ eq_refl H).
Qed.

Theorem safety sig auth d G c body A Q E st :
  CmdJudg sig (mkGamma G auth) d c A Q E ->
  closing G c body -> represented st d ->
  exists v ex st' d' actual,
    eval_cmd sig st d body = Some (v,ex,st',d',actual) /\
    eval_cmd sig st d (erase_proofs body) = Some (v,ex,st',d',actual) /\
    represented st' d' /\ result [] A v ex d' /\ Q ex d' /\ EffSub actual E /\
    frame st st' actual.
Proof.
  intros derive env valid. pose proof (instantiate _ _ _ _ _ _ _ _ _ env derive) as typed.
  destruct (progress _ _ _ _ _ _ _ typed _ valid)
    as (v & ex & st' & d' & actual & ran & rep & value & outside).
  destruct (cmd_judg_sound _ _ _ _ _ _ _ typed _ _ _ _ _ _ ran) as [post bound].
  exists v,ex,st',d',actual. rewrite eval_erase_proofs. repeat (split; [assumption|]). exact outside.
Qed.

(* Every live loan, including a returned one, keeps its parent's write
   inaccessible. An exclusive loan also rules out a direct owner read. *)
Theorem blocked sig st d ln n :
  represented st d -> In ln (d_loans d) ->
  eval_cmd sig st d (CWrite (ln_parent ln) (VNat n)) = None /\
  (ln_shared ln = false -> eval_cmd sig st d (CRead (ln_parent ln)) = None).
Proof.
  intros [_ ok] member. cbn [eval_cmd]. unfold owner_can_read.
  rewrite (suspended _ ok _ member). split; [reflexivity|]. intro exclusive.
  unfold has_only_shared_loans_for.
  destruct (has_active_loan_for _ _); [|reflexivity]. cbn [andb].
  destruct (forallb _ _) eqn:shared; [|reflexivity].
  rewrite forallb_forall in shared. specialize (shared _ member).
  destruct (proj1 (Forall_forall _ _) (live _ ok) _ member) as [active _].
  rewrite active, Nat.eqb_refl, exclusive in shared. discriminate.
Qed.

End SourceSafety.
