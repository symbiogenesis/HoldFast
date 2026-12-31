(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import source_machine.
Import ListNotations SourceMachine.

Module MachineProgress.

Definition event := (state * nat * state)%type.
Definition source (e : event) := fst (fst e).
Definition action (e : event) := snd (fst e).
Definition target (e : event) := snd e.

Definition same (x y : state) := if list_eq_dec Nat.eq_dec x y then true else false.

Lemma same_iff x y : same x y = true <-> x = y.
Proof. unfold same. destruct (list_eq_dec _ _ _); intuition congruence. Qed.

Definition allows m s a := existsb (Nat.eqb a) (actions m) && guard m a s.

Lemma allows_iff m s a : allows m s a = true <-> enabled m s a.
Proof.
  unfold allows, enabled. rewrite andb_true_iff, existsb_exists. split.
  - intros [[b [declared eq]] ok]. apply Nat.eqb_eq in eq. now subst.
  - intros [declared ok]. split; [exists a; now rewrite Nat.eqb_refl|assumption].
Qed.

Inductive path m : state -> list event -> state -> Prop :=
| Stay s : path m s [] s
| Move s a t rest finish : transition m s a t -> path m t rest finish ->
    path m s ((s,a,t) :: rest) finish.

Fixpoint follows m s log finish :=
  match log with
  | [] => same s finish
  | (x,a,t)::rest =>
      same s x && allows m x a && same t (update m x a) && follows m t rest finish
  end.

Theorem replay m s log t : follows m s log t = true <-> path m s log t.
Proof.
  revert s. induction log as [|[[x a] y] rest ih]; intros s; cbn [follows].
  - rewrite same_iff. split; [intros ->; constructor|inversion 1; reflexivity].
  - rewrite !andb_true_iff, !same_iff, allows_iff, ih. split.
    + intros [[[-> ok] eq] more]. constructor; [now apply simultaneous|exact more].
    + inversion 1; subst. match goal with tr : transition _ _ _ _ |- _ =>
        rewrite simultaneous in tr; tauto
      end.
Qed.

Lemma reaches m s log t :
  path m s log t -> reachable m s -> reachable m t.
Proof.
  induction 1; [auto|]. intro reached. apply IHpath. eapply Follow; eassumption.
Qed.

Definition happens a log := existsb (fun e => action e =? a) log.
Definition taken a log := exists e, In e log /\ action e = a.

Lemma happens_iff a log : happens a log = true <-> taken a log.
Proof.
  unfold happens, taken. rewrite existsb_exists. split;
    intros [e [member eq]]; exists e; split; [assumption|now apply Nat.eqb_eq|assumption|now apply Nat.eqb_eq].
Qed.

Definition continuous m a log := forall e, In e log -> enabled m (source e) a.
Definition intermittent m a log := exists e, In e log /\ enabled m (source e) a.

(* Enabling is tested in the full machine. In particular an edge to a goal
   outside the proposed walk can invalidate a fairness claim. *)
Definition fair m weak strong log :=
  (forall a, In a weak -> continuous m a log -> taken a log) /\
  (forall a, In a strong -> intermittent m a log -> taken a log).

Definition fairb m weak strong log :=
  forallb (fun a => implb (forallb (fun e => allows m (source e) a) log) (happens a log)) weak &&
  forallb (fun a => implb (existsb (fun e => allows m (source e) a) log) (happens a log)) strong.

Lemma continuously m a log :
  forallb (fun e => allows m (source e) a) log = true <-> continuous m a log.
Proof.
  rewrite forallb_forall. split; intros all e member; apply allows_iff; now apply all.
Qed.

Lemma sometimes m a log :
  existsb (fun e => allows m (source e) a) log = true <-> intermittent m a log.
Proof.
  rewrite existsb_exists. split; intros [e [member ok]]; exists e; split;
    [assumption|now apply allows_iff|assumption|now apply allows_iff].
Qed.

Theorem fairness m weak strong log : fairb m weak strong log = true <-> fair m weak strong log.
Proof.
  unfold fairb, fair. rewrite andb_true_iff, !forallb_forall. split; intros [w s]; split; intros a listed.
  - specialize (w a listed). now rewrite implb_true_iff, continuously, happens_iff in w.
  - specialize (s a listed). now rewrite implb_true_iff, sometimes, happens_iff in s.
  - rewrite implb_true_iff, continuously, happens_iff. now apply w.
  - rewrite implb_true_iff, sometimes, happens_iff. now apply s.
Qed.

Definition pending (goal : state -> bool) log :=
  forall e, In e log -> goal (source e) = false.

Definition avoids (goal : state -> bool) log := forallb (fun e => negb (goal (source e))) log.

Lemma avoids_iff goal log : avoids goal log = true <-> pending goal log.
Proof.
  unfold avoids. rewrite forallb_forall.
  split; intros all e member; specialize (all e member); now rewrite ?negb_true_iff in *.
Qed.

Definition fair_end m weak strong stop loop :=
  match loop with
  | [] => forall a t, ~ transition m stop a t
  | _::_ => path m stop loop stop /\ fair m weak strong loop
  end.

Definition ends m weak strong stop loop :=
  match loop with
  | [] => negb (active m stop)
  | _::_ => follows m stop loop stop && fairb m weak strong loop
  end.

Lemma ends_iff m weak strong stop loop :
  ends m weak strong stop loop = true <-> fair_end m weak strong stop loop.
Proof.
  destruct loop; cbn [ends fair_end].
  - rewrite negb_true_iff. split.
    + intros dead a t tr. assert (active m stop = true) by
        (apply active_iff; now exists a,t). congruence.
    + intro none. destruct (active m stop) eqn:test; [|reflexivity].
      apply active_iff in test as (a & t & tr). now destruct (none a t tr).
  - now rewrite andb_true_iff, replay, fairness.
Qed.

Record recording := witness {
  before : list event;
  start : state;
  waiting : list event;
  stop : state;
  loop : list event
}.

Definition violation m (trigger goal : state -> bool) weak strong r :=
  path m (reset m) (before r) (start r) /\ trigger (start r) = true /\
  path m (start r) (waiting r) (stop r) /\ goal (stop r) = false /\
  pending goal (waiting r) /\ pending goal (loop r) /\
  fair_end m weak strong (stop r) (loop r).

Definition verify m (trigger goal : state -> bool) weak strong r :=
  follows m (reset m) (before r) (start r) && trigger (start r) &&
  follows m (start r) (waiting r) (stop r) && negb (goal (stop r)) &&
  avoids goal (waiting r) && avoids goal (loop r) &&
  ends m weak strong (stop r) (loop r).

Theorem counterexample m trigger goal weak strong r :
  verify m trigger goal weak strong r = true <-> violation m trigger goal weak strong r.
Proof.
  unfold verify, violation. rewrite !andb_true_iff, !replay, negb_true_iff,
    !avoids_iff, ends_iff. tauto.
Qed.

(* A sufficient progress certificate. While waiting for a response, either
   the rank falls, or one designated weakly fair action at that rank stays
   enabled and has not been taken. Strict descent needs no fair action. *)
Record policy := ranking {
  rank : state -> nat;
  response : nat -> nat
}.

Definition descent m weak p s a t :=
  rank p t < rank p s \/
  (rank p t = rank p s /\
   In (response p (rank p s)) weak /\
   enabled m s (response p (rank p s)) /\
   a <> response p (rank p s)).

Definition valid m (goal : state -> bool) weak p :=
  (forall s, reachable m s -> goal s = false -> exists a t, transition m s a t) /\
  (forall s a t, reachable m s -> transition m s a t ->
    goal s = false -> goal t = false -> descent m weak p s a t).

Definition descends m weak p s a t :=
  let b := response p (rank p s) in
  (rank p t <? rank p s) ||
  ((rank p t =? rank p s) && existsb (Nat.eqb b) weak && allows m s b && negb (a =? b)).

Lemma descends_iff m weak p s a t :
  descends m weak p s a t = true <-> descent m weak p s a t.
Proof.
  unfold descends, descent.
  rewrite orb_true_iff, !andb_true_iff, Nat.ltb_lt, Nat.eqb_eq, existsb_exists,
    allows_iff, negb_true_iff, Nat.eqb_neq.
  split; intros [lt|other]; try (now left).
  - destruct other as [[[eq [b [member same]]] ok] ne].
    apply Nat.eqb_eq in same. subst b. right. tauto.
  - destruct other as [eq [member [ok ne]]]. right. split; [|exact ne]. split; [|exact ok]. split; [exact eq|].
    exists (response p (rank p s)). now rewrite Nat.eqb_refl.
Qed.

Definition prod_eq_dec {A B : Type}
  (eqA : forall x y : A, {x = y} + {x <> y})
  (eqB : forall x y : B, {x = y} + {x <> y}) :
  forall x y : A * B, {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition identical (xs ys : list event) :=
  if list_eq_dec
    (prod_eq_dec (prod_eq_dec (list_eq_dec Nat.eq_dec) Nat.eq_dec) (list_eq_dec Nat.eq_dec))
    xs ys then true else false.

Definition certify m fuel given trigger (goal : state -> bool) weak p :=
  match explore m fuel with
  | None => false
  | Some xs =>
    identical (edges m xs) given && covered m xs && existsb trigger xs &&
    forallb (fun s => goal s || active m s) xs &&
    forallb (fun e => goal (source e) || goal (target e) ||
      descends m weak p (source e) (action e) (target e)) given
  end.

Theorem certificate m fuel given trigger goal weak p :
  certify m fuel given trigger goal weak p = true ->
  (exists xs, explore m fuel = Some xs /\ given = edges m xs /\ covered m xs = true) /\
  match_reached m trigger /\ valid m goal weak p.
Proof.
  unfold certify. destruct (explore m fuel) as [xs|] eqn:done; [|discriminate].
  unfold identical. match goal with |- context [list_eq_dec ?d ?xs given] =>
    destruct (list_eq_dec d xs given) as [<-|]; [|discriminate] end.
  rewrite !andb_true_iff, !forallb_forall, (matches_iff _ _ _ _ done).
  intros [[[[_ all] hit] states] pairs].
  split; [exists xs; auto|]. split; [exact hit|]. split.
  - intros s reached no. apply active_iff.
    specialize (states _ (proj2 (proj2 (exact_states _ _ _ done) s) reached)).
    now rewrite no in states.
  - intros s a t reached tr x y. apply descends_iff.
    specialize (pairs (s,a,t) (proj2 (exact_edges _ _ _ done s a t) (conj reached tr))).
    change (goal s || goal t || descends m weak p s a t = true) in pairs.
    now rewrite x, y in pairs.
Qed.

Definition weakly_fair m weak (states : nat -> state) (acts : nat -> nat) :=
  forall a, In a weak -> forall k,
    (forall i, k <= i -> enabled m (states i) a) ->
    exists i, k <= i /\ acts i = a.

(* No fair infinite suffix can avoid the response. Use a negative
   formulation so this argument does not require excluded middle for
   unbounded searches through an arbitrary stream. *)
Lemma infinite m goal weak p states acts :
  valid m goal weak p ->
  (forall i, reachable m (states i)) ->
  (forall i, transition m (states i) (acts i) (states (S i))) ->
  weakly_fair m weak states acts ->
  ~ (forall i, goal (states i) = false).
Proof.
  intros [_ less] reaches_all steps scheduled absent.
  assert (order : forall i, descent m weak p (states i) (acts i) (states (S i))).
  { intros i. now apply less. }
  assert (above : forall n i, n <= rank p (states i)).
  { induction n as [|n ih]; [intros; lia|]. intros k. destruct (Nat.eq_dec n (rank p (states k))) as [eq|ne].
    - assert (plateau : forall i, k <= i -> rank p (states i) = n).
      { intros i at_least. induction at_least as [|i more prev]; [congruence|].
        specialize (ih (S i)). destruct (order i) as [lt|[same _]]; lia. }
      assert (wait : forall i, k <= i ->
        In (response p n) weak /\ enabled m (states i) (response p n) /\ acts i <> response p n).
      { intros i limit. destruct (order i) as [lt|[same waiting]].
        - pose proof (plateau i limit). pose proof (plateau (S i) (le_S _ _ limit)). lia.
        - now rewrite (plateau i limit) in waiting. }
      destruct (scheduled _ (proj1 (wait k (le_n _))) k
        (fun i later => proj1 (proj2 (wait i later)))) as [i [later taken]].
      now destruct (proj2 (proj2 (wait i later)) taken).
    - specialize (ih k). lia. }
  specialize (above (S (rank p (states 0))) 0). lia.
Qed.

Theorem progress m fuel given trigger goal weak p states acts :
  certify m fuel given trigger goal weak p = true ->
  reachable m (states 0) -> trigger (states 0) = true ->
  (forall i, transition m (states i) (acts i) (states (S i))) ->
  weakly_fair m weak states acts ->
  ~ (forall i, goal (states i) = false).
Proof.
  intros ok start _ steps scheduled.
  destruct (certificate _ _ _ _ _ _ _ ok) as [_ [_ sound]].
  eapply infinite; [exact sound| |exact steps|exact scheduled].
  induction i; [assumption|eapply Follow; [exact IHi|apply steps]].
Qed.

Lemma monotone m goal weak p s log t :
  valid m goal weak p -> path m s log t ->
  reachable m s -> pending goal log -> goal t = false ->
  rank p t <= rank p s.
Proof.
  intros ok route. induction route; intros seen absent last; [lia|].
  assert (next : goal t = false).
  { destruct rest as [|[[x b] y] more].
    - inversion route; subst. exact last.
    - inversion route; subst. exact (absent (x,b,y) (or_intror (or_introl eq_refl))). }
  assert (less : rank p finish <= rank p t).
  { apply IHroute; [eapply Follow; eassumption| |assumption].
    intros e member. apply absent. now right. }
  destruct (proj2 ok _ _ _ seen H (absent (s,a,t) (or_introl eq_refl)) next) as [lt|[eq _]]; lia.
Qed.

Lemma flat m goal weak p s log t :
  valid m goal weak p -> path m s log t ->
  reachable m s -> pending goal log -> goal t = false ->
  rank p t = rank p s ->
  forall e, In e log ->
    let b := response p (rank p s) in
    In b weak /\ enabled m (source e) b /\ action e <> b.
Proof.
  intros ok route. induction route; intros seen absent last same e member; [contradiction|].
  assert (next : goal t = false).
  { destruct rest as [|[[x b] y] more].
    - inversion route; subst. exact last.
    - inversion route; subst. exact (absent (x,b,y) (or_intror (or_introl eq_refl))). }
  assert (arrived : reachable m t) by (eapply Follow; eassumption).
  assert (still : pending goal rest) by (intros x present; apply absent; now right).
  pose proof (monotone _ _ _ _ _ _ _ ok route arrived still last) as lower.
  destruct (proj2 ok _ _ _ seen H (absent (s,a,t) (or_introl eq_refl)) next)
    as [lt|[eq required]]; [lia|].
  destruct member as [<-|more]; [exact required|].
  rewrite <- eq. exact (IHroute arrived still last ltac:(lia) e more).
Qed.

Theorem excludes m fuel given trigger goal weak strong p r :
  certify m fuel given trigger goal weak p = true ->
  verify m trigger goal weak strong r = false.
Proof.
  intros certified. apply not_true_is_false. rewrite counterexample.
  intros [prefix [_ [route [last [_ [absent end_ok]]]]]].
  destruct (certificate _ _ _ _ _ _ _ certified) as [_ [_ ok]].
  pose proof (reaches _ _ _ _ route (reaches _ _ _ _ prefix (Initial m))) as seen.
  destruct (loop r) as [|head tail].
  - destruct (proj1 ok _ seen last) as [a [t moves]]. exact (end_ok a t moves).
  - destruct end_ok as [walk [scheduled _]].
    pose proof (flat _ _ _ _ _ _ _ ok walk seen absent last eq_refl) as wait.
    destruct (scheduled _ (proj1 (wait head (or_introl eq_refl)))
      (fun e member => proj1 (proj2 (wait e member)))) as [e [member done]].
    exact (proj2 (proj2 (wait e member)) done).
Qed.

Definition nth_event t (log : list event) i := nth i log (t,0,t).

Lemma first m s log t : path m s log t -> source (nth_event t log 0) = s.
Proof. inversion 1; reflexivity. Qed.

Lemma indexed m s log t : path m s log t ->
  forall i, i < length log ->
  transition m (source (nth_event t log i)) (action (nth_event t log i))
    (source (nth_event t log (S i))).
Proof.
  induction 1; intros i bound; [cbn in bound; lia|].
  destruct i.
  - change (transition m s a (source (nth_event finish rest 0))).
    now rewrite (first _ _ _ _ H0).
  - apply IHpath. cbn in bound. lia.
Qed.

Definition repeat_event s (log : list event) i := nth_event s log (i mod length log).

Lemma recurs s log e : In e log ->
  forall k, exists i, k <= i /\ repeat_event s log i = e.
Proof.
  intros member k. destruct (In_nth _ _ (s,0,s) member) as [i [bound equal]].
  exists (i + k * length log). split.
  - eapply Nat.le_trans; [|apply Nat.le_add_l].
    rewrite <- (Nat.mul_1_r k) at 1. apply Nat.mul_le_mono_l.
    eapply Nat.le_trans; [|exact bound]. lia.
  - unfold repeat_event. now rewrite Nat.Div0.mod_add, Nat.mod_small by assumption.
Qed.

Definition strongly_fair m strong (states : nat -> state) (acts : nat -> nat) :=
  forall a, In a strong ->
    (forall k, exists i, k <= i /\ enabled m (states i) a) ->
    forall k, exists i, k <= i /\ acts i = a.

Definition streett m strong (states : nat -> state) (acts : nat -> nat) :=
  forall a, In a strong ->
    (exists j, forall i, j <= i -> ~ enabled m (states i) a) \/
    (forall k, exists i, k <= i /\ acts i = a).

Lemma recurring m strong states acts :
  streett m strong states acts -> strongly_fair m strong states acts.
Proof.
  intros scheduled a listed often.
  destruct (scheduled _ listed) as [[j off]|taken]; [|exact taken].
  destruct (often j) as [i [later on]]. now destruct (off i later on).
Qed.

(* A replayed nonempty closed walk yields an actual fair infinite suffix.
   Index each occurrence separately, even when a state repeats. *)
Theorem repeat_walk m trigger goal weak strong r :
  verify m trigger goal weak strong r = true -> loop r <> [] ->
  exists states acts,
    states 0 = stop r /\ reachable m (states 0) /\
    (forall i, transition m (states i) (acts i) (states (S i))) /\
    (forall i, goal (states i) = false) /\
    weakly_fair m weak states acts /\ streett m strong states acts.
Proof.
  rewrite counterexample. intros [prefix [_ [route [_ [_ [absent end_ok]]]]]] nonempty.
  pose proof (reaches _ _ _ _ route (reaches _ _ _ _ prefix (Initial m))) as reached.
  remember (loop r) as log. assert (positive : length log <> 0).
  { now destruct log. }
  assert (good : path m (stop r) log (stop r) /\ fair m weak strong log).
  { destruct log; [contradiction|exact end_ok]. }
  destruct good as [walk [weak_ok strong_ok]].
  assert (member : forall i, In (repeat_event (stop r) log i) log).
  { intros i. apply nth_In, Nat.mod_upper_bound. exact positive. }
  exists (fun i => source (repeat_event (stop r) log i)),
    (fun i => action (repeat_event (stop r) log i)).
  assert (initial : source (repeat_event (stop r) log 0) = stop r).
  { unfold repeat_event. rewrite Nat.mod_small by lia. exact (first _ _ _ _ walk). }
  split; [assumption|]. split; [now rewrite initial|]. split.
  - intros i. unfold repeat_event. pose proof (Nat.mod_upper_bound i _ positive) as bound.
    pose proof (indexed _ _ _ _ walk _ bound) as tr.
    replace (S i mod length log) with ((i mod length log + 1) mod length log)
      by now rewrite Nat.Div0.add_mod_idemp_l, Nat.add_1_r.
    rewrite Nat.add_1_r.
    destruct (Nat.eq_dec (S (i mod length log)) (length log)) as [last|more].
    + rewrite last, Nat.Div0.mod_same, (first _ _ _ _ walk).
      unfold nth_event in tr.
      rewrite last, (@nth_overflow event log (length log) (stop r,0,stop r) (le_n _)) in tr.
      exact tr.
    + rewrite (Nat.mod_small (S (i mod length log)) (length log)) by lia. exact tr.
  - split; [intros i; apply absent, member|]. split.
    + intros a listed k continuously_enabled.
      assert (all : continuous m a log).
      { intros e occurs. destruct (recurs (stop r) _ _ occurs k) as [i [late <-]].
        now apply continuously_enabled. }
      destruct (weak_ok _ listed all) as [e [occurs taken]].
      destruct (recurs (stop r) _ _ occurs k) as [i [late same]].
      exists i. now rewrite same.
    + intros a listed.
      destruct (existsb (fun e => allows m (source e) a) log) eqn:on.
      * apply sometimes in on. destruct (strong_ok _ listed on) as [e [occurs taken]].
        right. intros k. destruct (recurs (stop r) _ _ occurs k) as [j [late same]].
        exists j. now rewrite same.
      * left. exists 0. intros i _ enabled_now.
        assert (some : intermittent m a log).
        { exists (repeat_event (stop r) log i). split; [apply member|exact enabled_now]. }
        apply sometimes in some. congruence.
Qed.

Theorem periodic m trigger goal weak strong r :
  verify m trigger goal weak strong r = true -> loop r <> [] ->
  exists states acts,
    states 0 = stop r /\ reachable m (states 0) /\
    (forall i, transition m (states i) (acts i) (states (S i))) /\
    (forall i, goal (states i) = false) /\
    weakly_fair m weak states acts /\ strongly_fair m strong states acts.
Proof.
  intros ok nonempty. destruct (repeat_walk _ _ _ _ _ _ ok nonempty)
    as (states & acts & begins & seen & steps & absent & weak_ok & strong_ok).
  exists states,acts. split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [assumption|]. split; [assumption|now apply recurring].
Qed.

End MachineProgress.
