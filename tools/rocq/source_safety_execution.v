(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Lia.
Require Import sync_core source_safety source_safety_calls.
Import ListNotations SyncCore SourceSafety SourceCalls.

Module SourceExecution.

(* Execute the private body at the call, independently of expansion fuel,
   static measures, grade annotations and postconditions. A call records
   the signature action before the effects of the body. *)
Inductive runs sig (impl : providers) :
    Store -> Delta -> program -> Val -> ExitKind -> Store -> Delta -> EffectFootprint -> Prop :=
| Primitive st d c v ex out after actual :
    eval_cmd sig st d c = Some (v,ex,out,after,actual) ->
    runs sig impl st d (Block c) v ex out after actual
| Enter st d op n kind overhead v ex out after actual :
    lookup_sig_op (sig_ops sig) op = Some (kind,overhead) ->
    runs sig impl st d (impl op n) v ex out after actual ->
    runs sig impl st d (Invoke op n) v ex out after
      (eff_union (eff_union (eff_call op) overhead) actual)
| Continue st d first rest w mid D cost v ex out after actual :
    runs sig impl st d first w ExitNormal mid D cost ->
    runs sig impl mid D rest v ex out after actual ->
    runs sig impl st d (Then first rest) v ex out after (eff_union cost actual)
| Leave st d first rest v ex out after actual :
    runs sig impl st d first v ex out after actual -> ex <> ExitNormal ->
    runs sig impl st d (Then first rest) v ex out after actual
| Select st d (test : bool) yes no v ex out after actual :
    runs sig impl st d (if test then yes else no) v ex out after actual ->
    runs sig impl st d (Choose test yes no) v ex out after actual.

Lemma preserve sig impl st d p v ex out after actual :
  runs sig impl st d p v ex out after actual ->
  forall fuel c, expand impl fuel p = Some c ->
    eval_cmd sig st d c = Some (v,ex,out,after,actual).
Proof.
  induction 1; intros fuel c0 built; unfold expand in built; cbn [inline] in built.
  - now injection built as <-.
  - destruct fuel; [discriminate|]. cbn [unfold_call] in built.
    destruct (inline (unfold_call impl fuel) (impl op n)) as [body|] eqn:compiled; [|discriminate].
    injection built as <-. cbn [eval_cmd]. now rewrite H, (IHruns _ _ compiled).
  - destruct (inline _ first) as [x|] eqn:left; [|discriminate].
    destruct (inline _ rest) as [y|] eqn:right; [|discriminate].
    injection built as <-. cbn [eval_cmd]. now rewrite (IHruns1 _ _ left), (IHruns2 _ _ right).
  - destruct (inline _ first) as [x|] eqn:left; [|discriminate].
    destruct (inline _ rest) as [y|]; [|discriminate].
    injection built as <-. cbn [eval_cmd]. rewrite (IHruns _ _ left). now destruct ex.
  - destruct (inline _ yes) as [x|] eqn:left; [|discriminate].
    destruct (inline _ no) as [y|] eqn:right; [|discriminate].
    injection built as <-. destruct test; [exact (IHruns _ _ left)|exact (IHruns _ _ right)].
Qed.

Definition reflects sig impl p c :=
  forall st d v ex out after actual,
    eval_cmd sig st d c = Some (v,ex,out,after,actual) ->
    runs sig impl st d p v ex out after actual.

Lemma inline_reflects sig impl resolve :
  (forall op n c, resolve op n = Some c -> reflects sig impl (Invoke op n) c) ->
  forall p c, inline resolve p = Some c -> reflects sig impl p c.
Proof.
  intros one p. induction p; intros c compiled; cbn [inline] in compiled.
  - injection compiled as <-. intros st d v ex out after actual ran. now constructor.
  - now apply one.
  - destruct (inline resolve p1) as [left|]; [|discriminate].
    destruct (inline resolve p2) as [right|]; [|discriminate].
    injection compiled as <-. intros st d v ex out after actual. cbn [eval_cmd].
    destruct (eval_cmd sig st d left) as [[[[[w kind] mid] D] cost]|] eqn:first; [|discriminate].
    pose proof (IHp1 _ eq_refl _ _ _ _ _ _ _ first) as start.
    destruct kind; try (injection 1 as <- <- <- <- <-; apply Leave; [assumption|discriminate]).
    destruct (eval_cmd sig mid D right) as [[[[[z exit] s] delta] more]|] eqn:rest; [|discriminate].
    injection 1 as <- <- <- <- <-. eapply Continue; [exact start|].
    exact (IHp2 _ eq_refl _ _ _ _ _ _ _ rest).
  - destruct (inline resolve p1) as [left|]; [|discriminate].
    destruct (inline resolve p2) as [right|]; [|discriminate].
    injection compiled as <-. intros st d v ex out after actual ran. apply Select.
    destruct test; [exact (IHp1 _ eq_refl _ _ _ _ _ _ _ ran)|exact (IHp2 _ eq_refl _ _ _ _ _ _ _ ran)].
Qed.

Lemma reflect sig impl fuel :
  forall p c, expand impl fuel p = Some c -> reflects sig impl p c.
Proof.
  induction fuel as [|fuel ih]; apply inline_reflects; intros op n c built; [discriminate|].
  cbn [unfold_call] in built.
  destruct (inline _ (impl op n)) as [body|] eqn:compiled; [|discriminate].
  injection built as <-. intros st d v ex out after actual. cbn [eval_cmd].
  destruct (lookup_sig_op (sig_ops sig) op) as [[k overhead]|] eqn:lookup; [|discriminate].
  destruct (eval_cmd sig st d body) as [[[[[w exit] s] delta] more]|] eqn:ran; [|discriminate].
  injection 1 as <- <- <- <- <-. eapply Enter; [exact lookup|].
  exact (ih _ _ compiled _ _ _ _ _ _ _ ran).
Qed.

Theorem correspondence sig impl st d p v ex out after actual fuel c :
  expand impl fuel p = Some c ->
  (runs sig impl st d p v ex out after actual <->
   eval_cmd sig st d (erase c) = Some (v,ex,out,after,actual)).
Proof.
  intros built. rewrite erasure. split.
  - intro run. exact (preserve _ _ _ _ _ _ _ _ _ _ run _ _ built).
  - exact (reflect _ _ _ _ _ built _ _ _ _ _ _ _).
Qed.

Theorem execution weight sig auth api impl level d p A Q E g st :
  linked weight sig auth api impl -> scoped api level p ->
  typed weight sig auth api d p A Q E g -> represented st d ->
  exists v ex out after actual,
    runs sig impl st d p v ex out after actual /\
    represented out after /\ result [] A v ex after /\ Q ex after /\
    EffSub actual E /\ frame st out actual /\
    floor g ex <= uses weight actual <= ceiling g /\
    forall w kind mid D cost,
      runs sig impl st d p w kind mid D cost ->
      (w,kind,mid,D,cost) = (v,ex,out,after,actual).
Proof.
  intros link well client valid.
  destruct (total _ _ _ _ _ _ _ _ _ _ _ _ _ link well client valid)
    as (c & mid & D & next & trace & v & ex & out & after & actual & stable &
      _ & _ & evaluated & _ & rep & value & post & bound & outside & limit).
  pose proof (stable level (le_n _)) as built.
  exists v,ex,out,after,(eff_union trace actual). split.
  - exact (reflect _ _ _ _ _ built _ _ _ _ _ _ _ evaluated).
  - do 5 (split; [assumption|]). split.
    + unfold uses. cbn [eff_calls eff_union]. now rewrite units_app.
    + intros w kind s delta cost alternative.
      pose proof (preserve _ _ _ _ _ _ _ _ _ _ alternative _ _ built). congruence.
Qed.

End SourceExecution.
