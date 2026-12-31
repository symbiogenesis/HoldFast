(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
Require Import sync_core source_safety_resources source_safety source_safety_steps.
Import ListNotations SyncCore SourceSafety SourceSteps.

(* [Opaque calls](../../docs/language/core-design.md#dependency-and-joins)
   use an entry-indexed contract. A provider supplies an actual body for
   each operation and natural argument. Its own calls may use only smaller
   ranks, including calls to other operations. The signature action marks
   entry in the ordered call trace and has no primitive effects of its own. *)
Module SourceCalls.

Inductive program :=
| Block (body : Cmd)
| Invoke (op : op_id) (argument : nat)
| Then (first rest : program)
| Choose (test : bool) (yes no : program).

Definition providers := op_id -> nat -> program.

(* Invocation demand weights actual dispatches, including calls in private
   bodies. Unit weights count all calls. An indicator selects a callback.
   The floor can vary by exit. A floor equal to the ceiling demands exact
   use on that exit. Neither number measures uses in types. *)
Record grade := Grade {
  ceiling : nat;
  floor : ExitKind -> nat
}.

Definition fixed n := Grade n (fun _ => n).
Definition charge n g := Grade (n + ceiling g) (fun ex => n + floor g ex).

Section Demand.
Context (weight : op_id -> nat).

Fixpoint units (ops : list op_id) : nat :=
  match ops with [] => 0 | op :: rest => weight op + units rest end.

Lemma units_app xs ys : units (xs ++ ys) = units xs + units ys.
Proof. induction xs; cbn; [reflexivity|lia]. Qed.

Definition uses e := units (eff_calls e).

Record contract := Contract {
  rank : nat;
  requires : Delta -> Prop;
  ensures : Delta -> ExitPred;
  returns : Ty;
  effects : EffectFootprint;
  allowance : grade
}.

Definition interface := op_id -> nat -> option contract.

Fixpoint scoped (api : interface) level p : Prop :=
  match p with
  | Block _ => True
  | Invoke op n => exists spec, api op n = Some spec /\ rank spec < level
  | Then a b | Choose _ a b => scoped api level a /\ scoped api level b
  end.

(* Body-independent client rules. An early exit skips the continuation,
   so it must pay the promised minimum from the first command alone. *)
Inductive typed sig auth (api : interface) :
    Delta -> program -> Ty -> ExitPred -> EffectFootprint -> grade -> Prop :=
| Local d G c body A Q E :
    CmdJudg sig (mkGamma G auth) d c A Q E ->
    closing G c body -> eff_calls E = [] ->
    typed sig auth api d (Block body) A Q E (fixed 0)
| Dispatch d op n spec :
    api op n = Some spec -> requires spec d ->
    lookup_sig_op (sig_ops sig) op = Some (AuthEffect,eff_empty) ->
    CanDischarge AuthEffect auth ->
    typed sig auth api d (Invoke op n) (returns spec) (ensures spec d)
      (eff_union (eff_call op) (effects spec)) (charge (weight op) (allowance spec))
| Sequence d first rest A B Q R E F g h (minimum : ExitKind -> nat) :
    typed sig auth api d first A Q E g ->
    (forall D, Q ExitNormal D -> typed sig auth api D rest B R F h) ->
    (forall ex D, ex <> ExitNormal -> Q ex D -> R ex D /\ minimum ex <= floor g ex) ->
    (forall ex, minimum ex <= floor g ExitNormal + floor h ex) ->
    typed sig auth api d (Then first rest) B R (eff_union E F)
      (Grade (ceiling g + ceiling h) minimum)
| Choice d test yes no A Q E F g :
    typed sig auth api d yes A Q E g ->
    typed sig auth api d no A Q F g ->
    typed sig auth api d (Choose test yes no) A Q (eff_union E F) g
| Relax d p A Q E g h :
    typed sig auth api d p A Q E g ->
    ceiling g <= ceiling h -> (forall ex, floor h ex <= floor g ex) ->
    typed sig auth api d p A Q E h.

Definition linked sig auth (api : interface) (impl : providers) :=
  forall op n spec, api op n = Some spec ->
    scoped api (rank spec) (impl op n) /\
    forall d, requires spec d ->
      typed sig auth api d (impl op n)
        (returns spec) (ensures spec d) (effects spec) (allowance spec).

Definition join (build : Cmd -> Cmd -> Cmd) (a b : option Cmd) :=
  match a,b with Some x,Some y => Some (build x y) | _,_ => None end.

Fixpoint inline (resolve : op_id -> nat -> option Cmd) p :=
  match p with
  | Block body => Some body
  | Invoke op n => resolve op n
  | Then a b => join CSeq (inline resolve a) (inline resolve b)
  | Choose test a b => join (CIf test) (inline resolve a) (inline resolve b)
  end.

Fixpoint unfold_call (impl : providers) fuel op n : option Cmd :=
  match fuel with
  | 0 => None
  | S k => option_map (CSeq (CCall op AuthEffect))
      (inline (unfold_call impl k) (impl op n))
  end.

Definition expand impl fuel := inline (unfold_call impl fuel).

Lemma stable api level (f h : op_id -> nat -> option Cmd) :
  (forall op n spec, api op n = Some spec -> rank spec < level ->
     exists c, f op n = Some c /\ h op n = Some c) ->
  forall p, scoped api level p -> exists c, inline f p = Some c /\ inline h p = Some c.
Proof.
  intros one p. induction p; cbn.
  - intros _. now exists body.
  - intros [spec [declared below]]. eapply one; eassumption.
  - intros [a b]. destruct (IHp1 a) as [x [xf xh]], (IHp2 b) as [y [yf yh]].
    rewrite xf, xh, yf, yh. now exists (CSeq x y).
  - intros [a b]. destruct (IHp1 a) as [x [xf xh]], (IHp2 b) as [y [yf yh]].
    rewrite xf, xh, yf, yh. now exists (CIf test x y).
Qed.

Theorem sufficient sig auth api impl :
  linked sig auth api impl ->
  forall fuel level extra p, scoped api level p -> level <= fuel -> level <= extra ->
    exists c, expand impl fuel p = Some c /\ expand impl extra p = Some c.
Proof.
  intros link fuel. induction fuel as [|fuel ih]; intros level extra p well lower upper;
    apply (stable api level); [|exact well| |exact well];
    intros op n spec decl below; [lia|].
  destruct extra as [|extra]; [lia|].
  destruct (ih (rank spec) extra (impl op n) (proj1 (link _ _ _ decl)) ltac:(lia) ltac:(lia))
    as [body [first second]].
  unfold expand in *. cbn [unfold_call]. rewrite first, second.
  now exists (CSeq (CCall op AuthEffect) body).
Qed.

Definition counted sig d c g :=
  forall st v ex out after actual,
    eval_cmd sig st d c = Some (v,ex,out,after,actual) ->
    floor g ex <= units (eff_calls actual) <= ceiling g.

Definition checked sig auth d c A Q E g :=
  CmdJudg sig (mkGamma [] auth) d c A Q E /\ counted sig d c g.

Lemma sequence_checked sig auth d first rest A B Q R E F g h (minimum : ExitKind -> nat) :
  checked sig auth d first A Q E g ->
  (forall D, Q ExitNormal D -> checked sig auth D rest B R F h) ->
  (forall ex D, ex <> ExitNormal -> Q ex D -> R ex D /\ minimum ex <= floor g ex) ->
  (forall ex, minimum ex <= floor g ExitNormal + floor h ex) ->
  checked sig auth d (CSeq first rest) B R (eff_union E F)
    (Grade (ceiling g + ceiling h) minimum).
Proof.
  intros [typed1 limit] tail early both. split.
  - eapply CJ_Seq; [exact typed1| |].
    + intros D ok. exact (proj1 (tail _ ok)).
    + intros ex D ne ok. exact (proj1 (early _ _ ne ok)).
  - intros st v ex out after actual. cbn [eval_cmd].
    destruct (eval_cmd sig st d first) as [[[[[w kind] mid] D] cost]|] eqn:ran; [|discriminate].
    pose proof (proj1 (cmd_judg_sound _ _ _ _ _ _ _ typed1 _ _ _ _ _ _ ran)) as post.
    specialize (limit _ _ _ _ _ _ ran). cbn [floor ceiling].
    destruct kind; try (injection 1 as <- <- <- <- <-;
      match type of post with Q ?ex0 ?delta =>
        pose proof (proj2 (early ex0 delta ltac:(discriminate) post)); lia end).
    destruct (eval_cmd sig mid D rest) as [[[[[z which] s] delta] more]|] eqn:done; [|discriminate].
    injection 1 as <- <- <- <- <-.
    pose proof (proj2 (tail _ post) _ _ _ _ _ _ done). specialize (both which).
    cbn [eff_union eff_calls]. rewrite units_app. lia.
Qed.

Lemma marker sig auth d op body A Q E g :
  lookup_sig_op (sig_ops sig) op = Some (AuthEffect,eff_empty) ->
  CanDischarge AuthEffect auth ->
  checked sig auth d body A Q E g ->
  checked sig auth d (CSeq (CCall op AuthEffect) body)
    A Q (eff_union (eff_call op) E) (charge (weight op) g).
Proof.
  intros lookup right [derive limit]. split.
  - eapply CJ_Seq with (A1 := TyUnit) (Q1 := fun ex D => ex = ExitNormal /\ D = d)
      (E1 := eff_union (eff_call op) eff_empty) (E2 := E).
    + apply CJ_Call; [exact lookup|exact right|exact right|now split].
    + intros D [_ ->]. assumption.
    + intros ex D ne [eq _]. contradiction.
  - intros st v ex out after actual. cbn [eval_cmd]. rewrite lookup.
    destruct (eval_cmd sig st d body) as [[[[[w which] s] delta] more]|] eqn:done; [|discriminate].
    injection 1 as <- <- <- <- <-. specialize (limit _ _ _ _ _ _ done).
    cbn [eff_calls eff_union eff_call eff_empty charge ceiling floor app units]. lia.
Qed.

Lemma inlining sig auth api (resolve : op_id -> nat -> option Cmd) :
  (forall op n spec d c,
    api op n = Some spec -> requires spec d ->
    lookup_sig_op (sig_ops sig) op = Some (AuthEffect,eff_empty) ->
    CanDischarge AuthEffect auth -> resolve op n = Some c ->
    checked sig auth d c (returns spec) (ensures spec d)
      (eff_union (eff_call op) (effects spec)) (charge (weight op) (allowance spec))) ->
  forall d p A Q E g, typed sig auth api d p A Q E g ->
  forall c, inline resolve p = Some c -> checked sig auth d c A Q E g.
Proof.
  intros call d p A Q E g proof. induction proof; intros image compiled; cbn [inline] in compiled.
  - injection compiled as <-.
    pose proof (instantiate _ _ _ _ _ _ _ _ _ H0 H) as derive. split; [assumption|].
    intros st v ex out after actual ran.
    destruct (cmd_judg_sound _ _ _ _ _ _ _ derive _ _ _ _ _ _ ran) as [_ [_ [_ within]]].
    rewrite H1 in within. destruct (eff_calls actual) as [|op rest].
    + now split.
    + exact (False_rect _ (within op (or_introl eq_refl))).
  - eapply call; eassumption.
  - destruct (inline resolve first) as [a|] eqn:one; [|discriminate].
    destruct (inline resolve rest) as [b|] eqn:two; [|discriminate].
    injection compiled as <-. eapply sequence_checked.
    + exact (IHproof _ eq_refl).
    + intros D q. exact (H0 _ q _ eq_refl).
    + exact H1.
    + exact H2.
  - destruct (inline resolve yes) as [a|]; [|discriminate].
    destruct (inline resolve no) as [b|]; [|discriminate].
    injection compiled as <-.
    destruct (IHproof1 _ eq_refl) as [left l], (IHproof2 _ eq_refl) as [right r].
    split; [now apply CJ_If|]. destruct test; [exact l|exact r].
  - destruct (IHproof _ compiled) as [derive limit]. split; [assumption|].
    intros st v ex out after actual ran. specialize (limit _ _ _ _ _ _ ran).
    specialize (H0 ex). lia.
Qed.

(* Any successful expansion suffices for safety. Decreasing measures are
   used separately to rule out exhaustion, even inside untaken branches. *)
Theorem sound sig auth api impl :
  linked sig auth api impl ->
  forall fuel d p A Q E g, typed sig auth api d p A Q E g ->
  forall c, expand impl fuel p = Some c -> checked sig auth d c A Q E g.
Proof.
  intros link fuel. induction fuel as [|fuel ih]; apply inlining;
    intros op n spec d c declared pre lookup right resolved; [discriminate|].
  cbn [unfold_call] in resolved.
  destruct (inline (unfold_call impl fuel) (impl op n)) as [body|] eqn:built; [|discriminate].
  injection resolved as <-. apply marker; [assumption|assumption|].
  exact (ih _ _ _ _ _ _ (proj2 (link _ _ _ declared) _ pre) _ built).
Qed.

(* Eliminate pure result construction in zero-demand positions. A read,
   write, error, loan transfer or cleanup remains executable, even if its
   normal result will be discarded. *)
Fixpoint discard c :=
  match c with
  | CRet _ => CNoop
  | CIf b x y => CIf b (discard x) (discard y)
  | CSeq x y => CSeq (discard x) (discard y)
  | _ => c
  end.

Fixpoint trim c :=
  match c with
  | CSeq x y => CSeq (discard x) (trim y)
  | CIf b x y => CIf b (trim x) (trim y)
  | _ => c
  end.

Definition erase c := erase_proofs (trim c).

Lemma reassociate sig st d x y z :
  eval_cmd sig st d (CSeq (CSeq x y) z) = eval_cmd sig st d (CSeq x (CSeq y z)).
Proof.
  cbn [eval_cmd].
  destruct (eval_cmd sig st d x) as [[[[[v ex] mid] D] e]|]; [destruct ex|]; try reflexivity.
  destruct (eval_cmd sig mid D y) as [[[[[w kind] s] delta] cost]|]; [destruct kind|]; try reflexivity.
  destruct (eval_cmd sig s delta z) as [[[[[result exit] out] after] more]|]; [|reflexivity].
  now rewrite assoc.
Qed.

Lemma unused sig c : forall st d rest,
  eval_cmd sig st d (CSeq (discard c) rest) = eval_cmd sig st d (CSeq c rest).
Proof.
  induction c; intros st d rest; cbn [discard]; try reflexivity.
  - rewrite !reassociate, IHc1. cbn [eval_cmd].
    destruct (eval_cmd sig st d c1) as [[[[[v ex] mid] D] e]|]; [destruct ex|]; try reflexivity.
    specialize (IHc2 mid D rest). cbn [eval_cmd] in IHc2. now rewrite IHc2.
  - destruct cond; [apply IHc1|apply IHc2].
Qed.

Theorem erasure sig st d c :
  eval_cmd sig st d (erase c) = eval_cmd sig st d c.
Proof.
  unfold erase. rewrite eval_erase_proofs. revert st d.
  induction c; intros st d; cbn [trim]; try reflexivity.
  - rewrite unused. cbn [eval_cmd].
    destruct (eval_cmd sig st d c1) as [[[[[v ex] mid] D] e]|]; [destruct ex|]; try reflexivity.
    now rewrite IHc2.
  - destruct cond; [apply IHc1|apply IHc2].
Qed.

Theorem prefixes sig auth api impl d p A Q E g st fuel c mid D next trace :
  linked sig auth api impl -> typed sig auth api d p A Q E g -> represented st d ->
  expand impl fuel p = Some c -> prefix sig st d c mid D next trace ->
  represented mid D /\ frame st mid trace /\ EffSub trace E /\ uses trace <= ceiling g /\
  exists budget v ex out after actual,
    CmdJudg sig (mkGamma [] auth) D next A Q budget /\
    EffSub (eff_union trace budget) E /\
    (finished sig mid D next v ex out after actual \/
      exists s delta cmd cost, step sig mid D next s delta cmd cost) /\
    eval_cmd sig mid D next = Some (v,ex,out,after,actual) /\
    eval_cmd sig st d c = Some (v,ex,out,after,eff_union trace actual) /\
    eval_cmd sig st d (erase c) = Some (v,ex,out,after,eff_union trace actual) /\
    represented out after /\ result [] A v ex after /\ Q ex after /\ EffSub actual budget /\
    frame st out (eff_union trace actual) /\
    floor g ex <= uses trace + uses actual <= ceiling g.
Proof.
  intros link client valid built path.
  destruct (sound _ _ _ _ link _ _ _ _ _ _ _ client _ built) as [derive limit].
  destruct (SourceSteps.prefixes _ _ _ _ _ _ _ _ _ _ _ _ _ _ derive (Closed c) valid path)
    as (rep & outside & limited & budget & v & ex & out & after & actual &
        residual & bound & move & suffix & ran & _ & post & value & ok & local & final).
  specialize (limit _ _ _ _ _ _ ran). cbn [eff_calls eff_union] in limit.
  rewrite units_app in limit. unfold uses. do 3 (split; [assumption|]). split; [lia|].
  exists budget,v,ex,out,after,actual. rewrite erasure. repeat (split; [assumption|]). exact limit.
Qed.

Theorem total sig auth api impl level d p A Q E g st :
  linked sig auth api impl -> scoped api level p ->
  typed sig auth api d p A Q E g -> represented st d ->
  exists c mid D next trace v ex out after actual,
    (forall fuel, level <= fuel -> expand impl fuel p = Some c) /\
    prefix sig st d c mid D next trace /\
    finished sig mid D next v ex out after actual /\
    eval_cmd sig st d c = Some (v,ex,out,after,eff_union trace actual) /\
    eval_cmd sig st d (erase c) = Some (v,ex,out,after,eff_union trace actual) /\
    represented out after /\ result [] A v ex after /\ Q ex after /\
    EffSub (eff_union trace actual) E /\ frame st out (eff_union trace actual) /\
    floor g ex <= uses trace + uses actual <= ceiling g.
Proof.
  intros link well client valid.
  pose proof (sufficient _ _ _ _ link level level) as enough.
  destruct (enough level p well (le_n _) (le_n _)) as [c [built _]].
  destruct (sound _ _ _ _ link _ _ _ _ _ _ _ client _ built) as [derive limit].
  destruct (termination _ _ _ _ _ _ _ _ derive valid)
    as (mid & D & next & trace & v & ex & out & after & actual & path & done & ran).
  destruct (safety _ _ _ _ _ _ _ _ _ _ derive (Closed c) valid)
    as (w & exit & s & delta & cost & evaluated & _ & rep & value & post & bound & outside).
  rewrite ran in evaluated. injection evaluated as -> -> -> -> <-.
  specialize (limit _ _ _ _ _ _ ran). cbn [eff_calls eff_union] in limit. rewrite units_app in limit.
  exists c,mid,D,next,trace,w,exit,s,delta,actual. split.
  - intros fuel below. destruct (enough fuel p well (le_n _) below) as [other [same final]].
    congruence.
  - rewrite erasure. repeat (split; [assumption|]). exact limit.
Qed.

End Demand.

End SourceCalls.
