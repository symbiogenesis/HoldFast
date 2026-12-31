(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import source_machine source_machine_progress.
Import ListNotations SourceMachine MachineProgress.

(* A reference decision procedure for [progress](../../docs/tooling/model-checking.md#checking-progress).
   Search sets of edges. A tour can traverse an edge more than once, so
   enumerating only simple cycles would lose fair executions. *)
Module MachineSearch.

Definition event_eq := prod_eq_dec
  (prod_eq_dec (list_eq_dec Nat.eq_dec) Nat.eq_dec) (list_eq_dec Nat.eq_dec).

Lemma join m s xs t ys u :
  path m s xs t -> path m t ys u -> path m s (xs ++ ys) u.
Proof. induction 1; cbn; [auto|intro; constructor; auto]. Qed.

Lemma history m s : reachable m s -> exists log, path m (reset m) log s.
Proof.
  induction 1 as [|s a t _ [log prefix] tr].
  - exists []. constructor.
  - exists (log ++ [(s,a,t)]). eapply join; [exact prefix|]. now constructor; [|constructor].
Qed.

Definition usable m pool :=
  forall e, In e pool -> transition m (source e) (action e) (target e).

Definition route m pool s t :=
  exists log, path m s log t /\ incl log pool.

Fixpoint walk (fuel : nat) (pool : list event) (s t : state) :=
  same s t ||
  match fuel with
  | 0 => false
  | S n => existsb (fun e => same s (source e) && walk n pool (target e) t) pool
  end.

Lemma walk_sound m pool fuel s t : usable m pool ->
  walk fuel pool s t = true -> route m pool s t.
Proof.
  intros ok. revert s. induction fuel as [|n ih]; intros s; cbn [walk];
    rewrite orb_true_iff, same_iff; intros [->|next];
    try (exists []; split; [constructor|intros e bad; contradiction]); [discriminate|].
  apply existsb_exists in next as [[[x a] y] [member next]].
  rewrite andb_true_iff, same_iff in next. destruct next as [-> more].
  destruct (ih _ more) as [log [steps used]].
  exists ((x,a,y)::log). split; [constructor; [apply (ok _ member)|exact steps]|now apply incl_cons].
Qed.

(* A shortest route never needs the same edge twice. Starting just
   after the chosen edge, drop the prefix up to its last occurrence. *)
Lemma skip_repeated m pool x a y s log t :
  path m s log t -> incl log pool ->
  (exists rest, path m y rest t /\ incl rest (remove event_eq (x,a,y) pool)) \/
  incl log (remove event_eq (x,a,y) pool).
Proof.
  induction 1 as [s|s b u rest t tr step ih]; intros used; [right; intros e bad; contradiction|].
  destruct (ih (fun e p => used e (or_intror p))) as [short|remaining]; [now left|].
  destruct (event_eq (s,b,u) (x,a,y)) as [eq|ne].
  - injection eq as -> -> ->. left. now exists rest.
  - right. apply incl_cons; [apply in_in_remove; [exact ne|apply used; now left]|assumption].
Qed.

Lemma bounded_walk m fuel allowed pool s t : incl pool allowed -> length pool <= fuel ->
  route m pool s t -> walk fuel allowed s t = true.
Proof.
  revert pool s. induction fuel as [|n ih]; intros pool s sub bound [log [steps used]];
    inversion steps as [|x a y rest u tr more]; subst; cbn [walk]; rewrite orb_true_iff;
    try (left; now apply same_iff).
  - destruct pool; [now destruct (used _ (or_introl eq_refl))|cbn in bound; lia].
  - right. apply existsb_exists. assert (first : In (s,a,y) pool) by (apply used; now left).
    exists (s,a,y). split; [now apply sub|]. rewrite andb_true_iff. split; [now apply same_iff|].
    assert (short : length (remove event_eq (s,a,y) pool) <= n).
    { apply le_S_n. eapply Nat.le_trans; [|exact bound]. exact (remove_length_lt event_eq pool (s,a,y) first). }
    assert (smaller : route m (remove event_eq (s,a,y) pool) y t).
    { destruct (skip_repeated m pool s a y _ _ _ more (fun e p => used e (or_intror p))) as [ok|ok];
        [exact ok|now exists rest]. }
    refine (ih _ y _ short smaller).
    intros e found. apply sub. now apply in_remove in found as [ok _].
Qed.

Definition connects pool s t := walk (length pool) pool s t.

Lemma connects_iff m pool s t : usable m pool ->
  (connects pool s t = true <-> route m pool s t).
Proof.
  intro ok. split; [now apply walk_sound|apply (bounded_walk m _ _ pool); [apply incl_refl|lia]].
Qed.

Lemma portion m pool s log t e : path m s log t -> incl log pool -> In e log ->
  route m pool s (source e) /\ route m pool (target e) t.
Proof.
  induction 1 as [|s a y rest t tr more ih]; [intros _ bad; contradiction|].
  intros used [<-|member].
  - split.
    + exists []. split; [constructor|intros x bad; contradiction].
    + exists rest. split; [exact more|intros x p; apply used; now right].
  - destruct (ih (fun x p => used x (or_intror p)) member) as [[log [steps subset]] back].
    split; [|assumption]. exists ((s,a,y) :: log).
    split; [now constructor|apply incl_cons; [apply used; now left|assumption]].
Qed.

Definition tour pool center :=
  forallb (fun e => connects pool center (source e) && connects pool (target e) center) pool.

Lemma assemble m pool center : usable m pool -> tour pool center = true ->
  forall requested, incl requested pool ->
  exists log, path m center log center /\ incl log pool /\ incl requested log.
Proof.
  intros valid covers. unfold tour in covers. rewrite forallb_forall in covers.
  induction requested as [|[[x a] y] rest ih]; intros included.
  - exists []. split; [constructor|]. split; [intros e bad; contradiction|apply incl_refl].
  - destruct (ih (fun e p => included e (or_intror p))) as [suffix [steps [subset seen]]].
    assert (member : In (x,a,y) pool) by (apply included; now left).
    specialize (covers _ member).
    rewrite andb_true_iff, !(connects_iff _ _ _ _ valid) in covers.
    destruct covers as [[there [outward first]] [back [inward last]]].
    exists (there ++ (x,a,y) :: (back ++ suffix)).
    split.
    + eapply join; [exact outward|]. constructor; [apply (valid _ member)|].
      eapply join; [exact inward|exact steps].
    + split.
      * apply incl_app; [assumption|]. apply incl_cons; [assumption|now apply incl_app].
      * apply incl_cons.
        -- apply in_app_iff. right. now left.
        -- intros e present. apply in_app_iff. right. right. apply in_app_iff. right. now apply seen.
Qed.

Lemma chain m pool s t u :
  route m pool s t -> route m pool t u -> route m pool s u.
Proof.
  intros [xs [outward subset]] [ys [rest more]]. exists (xs ++ ys).
  split; [eapply join; eassumption|now apply incl_app].
Qed.

Lemma stay m pool s : route m pool s s.
Proof. exists []. split; [constructor|intros e bad; contradiction]. Qed.

Lemma single m pool e : usable m pool -> In e pool -> route m pool (source e) (target e).
Proof.
  destruct e as [[x a] y]. intros valid member. exists [(x,a,y)].
  split; [constructor; [apply (valid _ member)|constructor]|].
  intros f [<-|[]]. assumption.
Qed.

Definition member xs x := existsb (same x) xs.

Lemma member_iff xs x : member xs x = true <-> In x xs.
Proof.
  unfold member. rewrite existsb_exists. split.
  - intros [y [present eq]]. apply same_iff in eq. now subst.
  - intro present. exists x. split; [assumption|now apply same_iff].
Qed.

Definition fresh (pool : list event) from dest xs :=
  nodup (list_eq_dec Nat.eq_dec)
    (map dest (filter (fun e => member xs (from e) && negb (member xs (dest e))) pool)).

Definition expand pool from dest xs := fresh pool from dest xs ++ xs.

Fixpoint close fuel (pool : list event) from dest xs :=
  match fuel with
  | 0 => xs
  | S n =>
      match fresh pool from dest xs with
      | [] => xs
      | y::ys => close n pool from dest ((y::ys) ++ xs)
      end
  end.

Lemma expand_iff pool from dest xs x :
  In x (expand pool from dest xs) <->
    In x xs \/ exists e, In e pool /\ In (from e) xs /\ dest e = x.
Proof.
  unfold expand, fresh. rewrite in_app_iff, nodup_In, in_map_iff.
  split.
  - intros [[e [eq found]]|old]; [|now left]. right. exists e.
    rewrite filter_In, andb_true_iff, member_iff in found. tauto.
  - intros [old|[e [used [seen eq]]]]; [now right|].
    destruct (member xs (dest e)) eqn:already.
    + right. subst x. now apply member_iff.
    + left. exists e. rewrite filter_In, andb_true_iff, member_iff, already. auto.
Qed.

Lemma closes n pool from dest xs :
  close (S n) pool from dest xs = close n pool from dest (expand pool from dest xs).
Proof.
  cbn [close]. unfold expand. destruct (fresh pool from dest xs) eqn:new; [|reflexivity].
  destruct n; [reflexivity|cbn [app close]; now rewrite new].
Qed.

Lemma closed n pool from dest xs :
  close (S n) pool from dest xs = expand pool from dest (close n pool from dest xs).
Proof.
  revert xs. induction n as [|n ih]; intros xs; rewrite closes; [reflexivity|].
  rewrite ih, (closes n pool from dest xs). reflexivity.
Qed.

Lemma stays n pool from dest xs : incl xs (close n pool from dest xs).
Proof.
  intros s initially. induction n; [assumption|rewrite closed; apply expand_iff; now left].
Qed.

Lemma forward m pool xs t : usable m pool ->
  (In t (close (length pool) pool source target xs) <->
    exists s, In s xs /\ route m pool s t).
Proof.
  intro valid. split.
  - generalize (length pool) as n. intros n. revert t. induction n as [|n ih]; intros t.
    + intros present. exists t. split; [assumption|apply stay].
    + rewrite closed, expand_iff. intros [old|[e [present [seen <-]]]]; [now apply ih|].
      destruct (ih _ seen) as [s [found path]]. exists s. split; [assumption|].
      exact (chain _ _ _ _ _ path (single _ _ _ valid present)).
  - intros [s [initial route_to]].
    pose proof (bounded_walk _ _ _ _ _ _ (incl_refl pool) (le_n _) route_to) as route_b.
    clear route_to. remember (length pool) as n. clear Heqn.
    revert xs s initial route_b. induction n as [|n ih]; intros xs s initial route_b;
      cbn [walk] in route_b; rewrite orb_true_iff, same_iff in route_b;
      destruct route_b as [->|next]; try (now apply stays); try discriminate.
    apply existsb_exists in next as [e [used next]]. rewrite andb_true_iff, same_iff in next.
    destruct next as [-> more]. rewrite closes. refine (ih _ _ _ more).
    apply expand_iff. right. now exists e.
Qed.

Lemma backward m pool t s : usable m pool ->
  (In s (close (length pool) pool target source [t]) <-> route m pool s t).
Proof.
  intro valid. split.
  - generalize (length pool) as n. intros n. revert s. induction n as [|n ih]; intros s.
    + intros [<-|[]]. apply stay.
    + rewrite closed, expand_iff. intros [old|[e [present [seen <-]]]]; [now apply ih|].
      exact (chain _ _ _ _ _ (single _ _ _ valid present) (ih _ seen)).
  - intro route_to. pose proof (bounded_walk _ _ _ _ _ _ (incl_refl pool) (le_n _) route_to) as route_b.
    clear route_to. remember (length pool) as n. clear Heqn.
    revert s route_b. induction n as [|n ih]; intros s route_b;
      cbn [walk] in route_b; rewrite orb_true_iff, same_iff in route_b;
      destruct route_b as [->|next]; try (apply stays; now left); try discriminate.
    apply existsb_exists in next as [e [used next]]. rewrite andb_true_iff, same_iff in next.
    destruct next as [-> more]. rewrite closed. apply expand_iff. right.
    exists e. split; [assumption|]. split; [now apply ih|reflexivity].
Qed.

Definition component pool center :=
  let outwards := close (length pool) pool source target [center] in
  let inwards := close (length pool) pool target source [center] in
  filter (fun e => member outwards (source e) && member inwards (target e)) pool.

Lemma interior m pool center e : usable m pool ->
  (In e (component pool center) <->
    In e pool /\ route m pool center (source e) /\ route m pool (target e) center).
Proof.
  intro valid. unfold component.
  rewrite filter_In, andb_true_iff, !member_iff, (forward _ _ _ _ valid), (backward _ _ _ _ valid).
  split.
  - intros [member [[s [[<-|[]] path]] back]]. auto.
  - intros [member [path back]]. split; [assumption|]. split; [exists center; now split; [left|]|assumption].
Qed.

Lemma visits m pool center : usable m pool -> tour (component pool center) center = true.
Proof.
  intro valid. assert (works : usable m (component pool center)).
  { intros e p. apply valid. now apply filter_In in p as [p _]. }
  assert (inside : forall s t, route m pool center s -> route m pool t center ->
    route m pool s t -> route m (component pool center) s t).
  { intros s t pre post [log [steps used]]. exists log. split; [assumption|].
    intros e found. apply (interior _ _ _ _ valid). split; [now apply used|].
    destruct (portion _ _ _ _ _ _ steps used found) as [there back].
    split; eapply chain; eassumption. }
  unfold tour. rewrite forallb_forall. intros e member.
  apply (interior _ _ _ _ valid) in member as [present [there back]].
  rewrite andb_true_iff, !(connects_iff _ _ _ _ works).
  pose proof (single _ _ _ valid present) as step.
  split.
  - apply inside; [apply stay|eapply chain; [exact step|exact back]|assumption].
  - apply inside; [eapply chain; [exact there|exact step]|apply stay|assumption].
Qed.

Lemma fair_transfer m weak strong xs ys :
  incl xs ys -> incl ys xs -> fair m weak strong xs -> fair m weak strong ys.
Proof.
  intros forward back [w s].
  assert (taken_in : forall a, taken a xs -> taken a ys).
  { intros a [e [member same]]. exists e. split; [now apply forward|assumption]. }
  split; intros a listed enabled; apply taken_in.
  - apply (w _ listed). intros e member. apply enabled. now apply forward.
  - apply (s _ listed). destruct enabled as [e [member ok]]. exists e. split; [now apply back|assumption].
Qed.

Definition nonempty (log : list event) := match log with [] => false | _::_ => true end.

Lemma populated xs ys : incl xs ys -> xs <> [] -> nonempty ys = true.
Proof.
  intros subset many. destruct xs; [contradiction|].
  destruct ys; [now destruct (subset _ (or_introl eq_refl))|reflexivity].
Qed.

(* Guess only which strongly fair actions the walk omits. These must
   remain disabled on it. Enlarge the walk to the full component after
   removing those sources. A weak action enabled everywhere in the larger
   component was enabled throughout the original walk too. *)
Fixpoint choices (xs : list nat) : list (list nat) :=
  match xs with
  | [] => [[]]
  | a :: rest => let tail := choices rest in tail ++ map (cons a) tail
  end.

Definition restrict m pool omitted :=
  filter (fun e => forallb (fun a => negb (allows m (source e) a)) omitted) pool.

Lemma restricted_iff m pool omitted e :
  In e (restrict m pool omitted) <->
    In e pool /\ forall a, In a omitted -> ~ enabled m (source e) a.
Proof.
  unfold restrict. rewrite filter_In, forallb_forall.
  split; intros [found off]; split; try assumption; intros a listed.
  - rewrite <- allows_iff. specialize (off _ listed). rewrite negb_true_iff in off. congruence.
  - apply negb_true_iff, not_true_is_false. rewrite allows_iff. now apply off.
Qed.

Definition circle m pool center weak strong :=
  existsb (fun omitted =>
    let xs := component (restrict m pool omitted) center in
    nonempty xs && fairb m weak strong xs) (choices strong).

Theorem circle_iff m pool center weak strong :
  usable m pool ->
  (circle m pool center weak strong = true <->
    exists log, log <> [] /\ path m center log center /\ incl log pool /\ fair m weak strong log).
Proof.
  intro valid.
  assert (works : forall omitted, usable m (restrict m pool omitted)).
  { intros omitted e p. apply valid. now apply filter_In in p as [p _]. }
  unfold circle. rewrite existsb_exists. split.
  - intros [omitted [_ good]].
    set (xs := component (restrict m pool omitted) center) in *.
    rewrite andb_true_iff, fairness in good. destruct good as [many ok].
    assert (subset : incl xs pool).
    { intros e member. apply (interior _ _ _ _ (works _)) in member as [found _].
      now apply filter_In in found as [found _]. }
    assert (legal : usable m xs) by (intros e p; apply valid; now apply subset).
    destruct (assemble _ _ _ legal (visits _ _ _ (works _)) xs (incl_refl _)) as [log [steps [included seen]]].
    exists log. split.
    + intros empty. subst log. destruct xs; [discriminate|now destruct (seen _ (or_introl eq_refl))].
    + split; [assumption|]. split; [intros e p; apply subset; now apply included|].
      exact (fair_transfer _ _ _ _ _ seen included ok).
  - intros [log [many [steps [used [w s]]]]].
    set (omitted := filter (fun a => negb (happens a log)) strong).
    assert (selected : In omitted (choices strong)).
    { unfold omitted. clear s. induction strong as [|a rest ih]; [now left|].
      cbn [choices filter]. rewrite in_app_iff.
      destruct (negb (happens a log)); [right; now apply in_map|now left]. }
    assert (possible : incl log (restrict m pool omitted)).
    { intros e p. apply restricted_iff. split; [now apply used|]. intros a listed on.
      unfold omitted in listed. rewrite filter_In, negb_true_iff in listed. destruct listed as [listed miss].
      apply not_true_iff_false in miss. apply miss, happens_iff, (s _ listed). now exists e. }
    set (xs := component (restrict m pool omitted) center).
    assert (included : incl log xs).
    { intros e member. apply (interior _ _ _ _ (works _)). split; [now apply possible|].
      exact (portion _ _ _ _ _ _ steps possible member). }
    assert (copied : forall a, taken a log -> taken a xs).
    { intros a [e [member eq]]. exists e. split; [now apply included|assumption]. }
    exists omitted. split; [assumption|]. rewrite andb_true_iff, fairness.
    split; [exact (populated _ _ included many)|].
    split; intros a listed.
    + intro all. apply copied, (w _ listed). intros e member. apply all. now apply included.
    + intros [e [p on]]. apply copied, happens_iff, not_false_is_true. intro missed.
      apply (interior _ _ _ _ (works _)) in p as [p _]. apply restricted_iff in p as [_ off].
      refine (off a _ on). unfold omitted. rewrite filter_In, missed. auto.
Qed.

Definition available m xs (goal : state -> bool) :=
  filter (fun e => negb (goal (source e))) (edges m xs).

Lemma legitimate m xs goal : usable m (available m xs goal).
Proof.
  intros [[s a] t] member. apply filter_In in member as [used _].
  now apply edge in used as [_ ok].
Qed.

Lemma restricted m xs goal log :
  incl log (available m xs goal) -> pending goal log.
Proof.
  intros subset e member. specialize (subset _ member).
  unfold available in subset. rewrite filter_In, negb_true_iff in subset. tauto.
Qed.

Lemma retained m fuel xs goal s log t :
  explore m fuel = Some xs -> reachable m s -> path m s log t ->
  pending goal log -> incl log (available m xs goal).
Proof.
  intros done seen steps. revert seen. induction steps as [|s a y rest t tr more ih]; intros seen absent.
  - intros e bad; contradiction.
  - apply incl_cons.
    + unfold available. rewrite filter_In, negb_true_iff, (exact_edges _ _ _ done).
      split; [auto|apply absent; now left].
    + apply ih; [eapply Follow; eassumption|intros e member; apply absent; now right].
Qed.

Definition search m xs trigger goal weak strong :=
  let pool := available m xs goal in
  let waiting := close (length pool) pool source target (filter trigger xs) in
  existsb (fun t => negb (active m t) || circle m pool t weak strong)
    (filter (fun t => negb (goal t)) waiting).

Theorem search_iff m fuel xs trigger goal weak strong :
  explore m fuel = Some xs ->
  (search m xs trigger goal weak strong = true <->
    exists r, verify m trigger goal weak strong r = true).
Proof.
  intro done. unfold search. rewrite existsb_exists.
  pose proof (proj2 (exact_states _ _ _ done)) as states.
  pose proof (legitimate m xs goal) as valid.
  split.
  - intros [t [reached test]].
    rewrite filter_In, negb_true_iff, (forward _ _ _ _ valid) in reached.
    destruct reached as [[s [found [wait [steps used]]]] last].
    rewrite filter_In, states in found. destruct found as [seen hit].
    destruct (history _ _ seen) as [prefix begins].
    rewrite orb_true_iff, (circle_iff _ _ _ _ _ valid) in test.
    destruct test as [dead|[log [many [walked [subset ok]]]]].
    + exists (witness prefix s wait t []). apply counterexample.
      unfold violation. cbn [before start waiting stop loop].
      split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
      split; [now apply (restricted m xs)|]. split; [intros e bad; contradiction|now apply ends_iff].
    + exists (witness prefix s wait t log). apply counterexample.
      unfold violation. cbn [before start waiting stop loop].
      split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
      split; [now apply (restricted m xs)|]. split; [now apply (restricted m xs)|].
      destruct log; [contradiction|now split].
  - intros [r ok]. rewrite counterexample in ok.
    destruct ok as [prefix [hit [wait [last [absent [missing end_ok]]]]]].
    pose proof (reaches _ _ _ _ prefix (Initial m)) as seen.
    exists (stop r). split.
    + rewrite filter_In, negb_true_iff, (forward _ _ _ _ valid).
      split; [|assumption]. exists (start r). split; [rewrite filter_In, states; now split|].
      exists (waiting r). split; [assumption|]. exact (retained _ _ _ _ _ _ _ done seen wait absent).
    + rewrite orb_true_iff, (circle_iff _ _ _ _ _ valid).
      destruct (loop r) as [|e rest].
      * left. exact (proj2 (ends_iff _ _ _ _ []) end_ok).
      * right. destruct end_ok as [walked fair_loop]. exists (e::rest).
        split; [discriminate|]. split; [assumption|]. split; [|assumption].
        exact (retained _ _ _ _ _ _ _ done (reaches _ _ _ _ wait seen) walked missing).
Qed.

End MachineSearch.
