(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Wf_nat Lia.
Require Import packet_steps packet_progress.
Import ListNotations PacketSteps PacketProgress.

(* A target can take extra steps, for instance at a trap boundary. Its
   owner supplies the state relation and a natural number of outstanding
   extra steps. All choices must refine the packet. A successful path
   alone cannot certify another path that aborts or stalls. *)
Module PacketTransport.
Section Transfer.
Context {A T : Type}.
Context (step : T -> option Sample -> T -> Prop)
        (answer : T -> option A)
        (reserve : T -> nat)
        (relates : T -> Execution A -> Prop).

Record Laws : Prop := laws {
  ready : forall t e, relates t e -> e <> Fault ->
    (exists value, answer t = Some value) \/ exists event u, step t event u;
  returns : forall t e value, relates t e -> answer t = Some value ->
    e = Return value /\ forall event u, ~ step t event u;
  matches : forall t e event u, relates t e -> step t event u ->
    match event with
    | None => reserve u < reserve t /\ relates u e
    | Some row => reserve u <= reserve t /\
        exists next, e = Retire row next /\ relates u (next tt)
    end
}.

Definition emit (event : option Sample) :=
  match event with Some row => [row] | None => [] end.

(* Count even the steps whose projection is empty. *)
Inductive Path : T -> nat -> list Sample -> T -> Prop :=
| Empty t : Path t 0 [] t
| Via t event u n rest v : step t event u -> Path u n rest v ->
    Path t (S n) (emit event ++ rest) v.

Definition remaining t rows value :=
  exists e, relates t e /\ completes e rows value.

Context (laws_hold : Laws).

Lemma advance t rows value event u :
  remaining t rows value -> step t event u ->
  exists rest, rows = emit event ++ rest /\
    remaining u rest value /\
    S (length rest + reserve u) <= length rows + reserve t.
Proof.
  intros [e [rel full]] move.
  pose proof (matches laws_hold _ _ _ _ rel move) as result.
  destruct event as [row|]; simpl in result.
  - destruct result as [bound [next [-> after]]].
    unfold completes in full. inversion full; subst.
    match goal with
    | run : Prefix (next tt) ?rest _ |- _ =>
      exists rest; split; [reflexivity|]; split; [exists (next tt); now split|simpl; lia]
    end.
  - destruct result as [bound after]. exists rows. split; [reflexivity|].
    split; [now exists e|lia].
Qed.

Lemma finish t rows value :
  remaining t rows value ->
  exists n v, Path t n rows v /\ answer v = Some value /\ n <= length rows + reserve t.
Proof.
  remember (length rows + reserve t) as cost.
  revert t rows Heqcost. induction cost as [cost ih] using lt_wf_ind.
  intros t rows bound [e [rel full]].
  assert (safe : e <> Fault) by (intros ->; inversion full).
  destruct (ready laws_hold _ _ rel safe) as [[a done]|[event [u move]]].
  - destruct (returns laws_hold _ _ _ rel done) as [-> _].
    inversion full; subst. exists 0,t. split; [constructor|]. split; [assumption|lia].
  - destruct (advance _ _ _ _ _ (ex_intro _ e (conj rel full)) move)
      as [rest [eq [more smaller]]].
    destruct (ih (length rest + reserve u) ltac:(lia) u rest eq_refl more)
      as [n [v [path [result within]]]].
    exists (S n),v. split; [rewrite eq; econstructor; eassumption|]. split; [exact result|lia].
Qed.

Lemma preserve t n seen u :
  Path t n seen u -> forall rows value, remaining t rows value ->
  exists rest, rows = seen ++ rest /\ remaining u rest value /\
    n + (length rest + reserve u) <= length rows + reserve t.
Proof.
  induction 1 as [t|t event u n log v move path ih]; intros rows value valid.
  - exists rows. auto.
  - destruct (advance _ _ _ _ _ valid move) as [tail [front [leftover decrease]]].
    destruct (ih _ _ leftover) as [rest [back [still size]]].
    exists rest. split; [now rewrite <- app_assoc, <- back|]. split; [exact still|lia].
Qed.

(* All maximal runs terminate with the same answer and ordered effects.
   The total step bound excludes unbounded silent executions as well. *)
Definition total t rows value :=
  forall n seen u, Path t n seen u ->
    n <= length rows + reserve t /\
    (forall a, answer u = Some a -> a = value /\ seen = rows) /\
    exists rest k v, rows = seen ++ rest /\ Path u k rest v /\
      answer v = Some value /\ n + k <= length rows + reserve t.

Theorem transfer t e rows value :
  relates t e -> guaranteed e rows value -> total t rows value.
Proof.
  intros rel [_ every] n seen u path.
  destruct (every [] e (Pause _)) as [_ [_ [full _]]].
  destruct (preserve _ _ _ _ path rows value (ex_intro _ e (conj rel full)))
    as [rest [eq [valid size]]].
  split; [lia|]. split.
  - intros a done. destruct valid as [state [same run]].
    destruct (returns laws_hold _ _ _ same done) as [-> _].
    inversion run; subst. now rewrite app_nil_r.
  - destruct (finish _ _ _ valid) as [k [v [suffix [answer_v left]]]].
    exists rest,k,v. split; [exact eq|]. split; [exact suffix|]. split; [exact answer_v|lia].
Qed.
End Transfer.

(* An inhabited instance allows arbitrary placement of extra work
   between retirements. The budget need not be spent. The trap reserve
   is additional to the decoded saves, callback, reloads and scrub. *)
Section Delay.
Context {A : Type}.
Definition State := (Execution A * nat)%type.

Inductive Tick : State -> option Sample -> State -> Prop :=
| Wait row next n : Tick (Retire row next, S n) None (Retire row next,n)
| Issue row next n : Tick (Retire row next,n) (Some row) (next tt,n).

Definition result (s : State) :=
  match fst s with Return a => Some a | _ => None end.

Definition projects (s : State) e := fst s = e.

Theorem bounded : Laws Tick result snd projects.
Proof.
  constructor.
  - intros [[|value|row next] n] e same ok; unfold projects in same; subst e.
    + contradiction.
    + left. now exists value.
    + right. do 2 eexists. apply Issue.
  - intros [[|a|row next] n] e value same done; try discriminate.
    injection done as ->. split; [symmetry; exact same|]. intros event u move. inversion move.
  - intros s e event u same move. unfold projects in same. subst e. destruct move; simpl.
    + split; [lia|reflexivity].
    + split; [lia|]. eexists. now split.
Qed.

Theorem delayed e rows (value : A) extra :
  guaranteed e rows value -> total Tick result snd (e,extra) rows value.
Proof. exact (transfer _ _ _ _ bounded (e,extra) e rows value eq_refl). Qed.

Lemma retain (other : State -> option Sample -> State -> Prop) :
  (forall s event u, Tick s event u -> other s event u) ->
  forall s n rows u, Path Tick s n rows u -> Path other s n rows u.
Proof.
  intros include_all s n rows u path. induction path; [constructor|].
  econstructor; [apply include_all; eassumption|assumption].
Qed.

(* Admitting an uncharged silent loop preserves every completed run but
   permits arbitrarily long executions from the identical start. *)
Definition looping (s : State) event u :=
  Tick s event u \/ (event = None /\ s = u).

Lemma repeat_delay t n : Path looping t n [] t.
Proof.
  induction n as [|n ih]; [constructor|].
  exact (Via looping t None t n [] t (or_intror (conj eq_refl eq_refl)) ih).
Qed.

Theorem divergent e rows (value : A) extra :
  guaranteed e rows value ->
  (exists n v, Path looping (e,extra) n rows v /\ result v = Some value) /\
  ~ total looping result snd (e,extra) rows value.
Proof.
  intro all. split.
  - destruct (delayed _ _ _ extra all _ _ _ (Empty _ _))
      as [_ [_ [rest [n [v [eq [path [done _]]]]]]]].
    simpl in eq. subst rest. exists n,v. split; [|exact done].
    eapply retain; [intros; now left|exact path].
  - intro claim. pose proof (proj1 (claim _ _ _ (repeat_delay _ (S (length rows + extra))))) as bad.
    simpl in bad. lia.
Qed.

Definition abort (s : State) event u :=
  Tick s event u \/ (event = None /\ u = (Fault,0)).

Theorem aborted e rows (value : A) extra :
  guaranteed e rows value ->
  (exists n v, Path abort (e,extra) n rows v /\ result v = Some value) /\
  ~ total abort result snd (e,extra) rows value.
Proof.
  intro all. split.
  - destruct (delayed _ _ _ extra all _ _ _ (Empty _ _))
      as [_ [_ [rest [n [v [eq [path [done _]]]]]]]].
    simpl in eq. subst rest. exists n,v. split; [|exact done].
    eapply retain; [intros; now left|exact path].
  - assert (failed : Path abort (e,extra) 1 [] (Fault,0)).
    { exact (Via abort _ None (Fault,0) 0 [] _ (or_intror (conj eq_refl eq_refl)) (Empty _ _)). }
    intro claim. destruct (claim _ _ _ failed) as [_ [_ [rest [k [v [_ [path [done _]]]]]]]].
    clear claim. remember (Fault,0) as start in path.
    induction path as [s|s event u n tail v move suffix ih].
    + subst s. discriminate.
    + subst s. destruct move as [tick|[_ ->]]; [inversion tick|now apply ih].
Qed.
End Delay.

End PacketTransport.
