(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import source_machine source_machine_progress source_machine_search source_machine_fair.
Import ListNotations SourceMachine MachineProgress MachineSearch MachineFair.

Module MachineDecision.

Lemma minimum (f : state -> nat) xs x :
  exists y, (y = x \/ In y xs) /\ forall z, In z xs -> f y <= f z.
Proof.
  revert x. induction xs as [|a xs ih]; intros x.
  - exists x. split; [now left|intros z bad; contradiction].
  - destruct (ih x) as [y [member smallest]].
    destruct (Nat.leb_spec0 (f y) (f a)) as [le|gt].
    + exists y. split; [cbn; tauto|]. intros z [<-|listed]; [assumption|now apply smallest].
    + exists a. split; [right; now left|].
      intros z [<-|listed]; [lia|specialize (smallest z listed); lia].
Qed.

(* A reachable state with a smallest forward closure sits in a bottom
   component. Every edge from that component can return to its center. *)
Lemma bottom m fuel xs s :
  explore m fuel = Some xs -> reachable m s ->
  exists t, route m (edges m xs) s t /\
    forall u, route m (edges m xs) t u -> route m (edges m xs) u t.
Proof.
  intros done seen. destruct (exact_states _ _ _ done) as [unique states].
  set (pool := edges m xs).
  assert (valid : usable m pool).
  { intros [[x a] y] member. now apply edge in member as [_ tr]. }
  set (zone := fun x => filter (connects pool x) xs).
  assert (zone_iff : forall x y, In y (zone x) <-> reachable m y /\ route m pool x y).
  { intros x y. unfold zone. now rewrite filter_In, states, (connects_iff _ _ _ _ valid). }
  destruct (minimum (fun x => length (zone x)) (zone s) s) as [t [member least]].
  assert (found : In t (zone s)).
  { destruct member as [->|present]; [apply zone_iff; split; [assumption|apply stay]|assumption]. }
  apply zone_iff in found as [arrived path]. exists t. split; [assumption|]. intros u next.
  assert (possible : In u (zone s)).
  { apply zone_iff. split; [destruct next as [log [steps _]]; exact (reaches _ _ _ _ steps arrived)|].
    eapply chain; eassumption. }
  assert (equal : incl (zone t) (zone u)).
  { apply NoDup_length_incl; [now apply NoDup_filter|now apply least|].
    intros v reached. apply zone_iff in reached as [known more]. apply zone_iff.
    split; [assumption|]. eapply chain; eassumption. }
  apply (proj1 (zone_iff u t)). apply equal. apply zone_iff. split; [assumption|apply stay].
Qed.

Definition never (_ : state) := false.

Theorem continuation m fuel xs s weak strong :
  explore m fuel = Some xs -> reachable m s ->
  terminal m never s \/ infinite_from m never weak strong s.
Proof.
  intros done known.
  destruct (bottom _ _ _ _ done known) as [t [[wait [steps _]] closed]].
  pose proof (reaches _ _ _ _ steps known) as seen.
  set (pool := edges m xs).
  assert (valid : usable m pool).
  { intros [[x a] y] member. now apply edge in member as [_ tr]. }
  assert (outgoing : forall x a y, route m pool t x -> transition m x a y ->
    In (x,a,y) (component pool t)).
  { intros x a y there tr. assert (listed : In (x,a,y) pool).
    { apply (exact_edges _ _ _ done). split; [|assumption].
      destruct there as [log [path _]]. exact (reaches _ _ _ _ path seen). }
    apply (interior _ _ _ _ valid). split; [assumption|]. split; [assumption|].
    apply closed. exact (chain _ _ _ _ _ there (single _ _ _ valid listed)). }
  pose proof (visits _ _ t valid) as tours.
  assert (legal : usable m (component pool t)).
  { intros e member. apply valid. now apply filter_In in member as [p _]. }
  destruct (assemble _ _ _ legal tours _ (incl_refl _)) as [log [walk [sub all]]].
  destruct log as [|e log].
  - left. exists t,wait. split; [assumption|]. split; [intros f proof; reflexivity|].
    split; [reflexivity|]. intros a u step. now destruct (all _ (outgoing _ _ _ (stay _ _ _) step)).
  - assert (takes : forall a, intermittent m a (e::log) -> taken a (e::log)).
    { intros a [f [member on]]. pose proof (sub f member) as inside.
      apply (interior _ _ _ _ valid) in inside as [_ [there _]].
      exists (source f,a,update m (source f) a). split; [|reflexivity].
      apply all, outgoing; [exact there|now apply simultaneous]. }
    destruct (history _ _ known) as [prefix begins].
    set (r := witness prefix s wait t (e::log)).
    assert (ok : verify m (same s) never weak strong r = true).
    { apply counterexample. unfold violation, r. cbn [before start waiting stop loop fair_end].
      split; [assumption|]. split; [now apply same_iff|]. split; [assumption|].
      split; [reflexivity|]. split; [intros f proof; reflexivity|]. split; [intros f proof; reflexivity|].
      split; [assumption|]. split.
      - intros a _ every. apply takes. exists e. split; [now left|apply every; now left].
      - intros a _. apply takes. }
    right. eapply prepend; [exact steps|intros f proof; reflexivity|].
    destruct (repeat_walk _ _ _ _ _ _ ok ltac:(discriminate))
      as (states & acts & same_state & _ & moves & absent & w & f).
    exists states,acts. change (states 0 = t) in same_state. tauto.
Qed.

(* Reject a different edge list even if the altered graph would agree on
   the answer. Require a safe closed graph with all actions exercised. *)
Definition decide m fuel given inv always trigger goal weak strong :=
  match explore m fuel with
  | None => None
  | Some xs =>
      if identical (edges m xs) given && check m xs inv always &&
         covered m xs && existsb trigger xs
      then Some (negb (search m xs trigger goal weak strong))
      else None
  end.

Definition eligible m fuel given inv always trigger :=
  (exists xs, explore m fuel = Some xs /\ given = edges m xs) /\
  safe m inv always /\
  (forall a, In a (actions m) -> exists s, reachable m s /\ enabled m s a) /\
  match_reached m trigger.

Lemma same_edges xs ys : identical xs ys = true <-> ys = xs.
Proof. unfold identical. destruct (list_eq_dec _ _ _); intuition congruence. Qed.

Theorem decision m fuel given inv always trigger goal weak strong answer :
  decide m fuel given inv always trigger goal weak strong = Some answer <->
  eligible m fuel given inv always trigger /\
  (answer = false <-> failure m trigger goal weak strong).
Proof.
  unfold decide, eligible. destruct (explore m fuel) as [xs|] eqn:done.
  - remember (identical _ _ && _ && _ && _) as gate eqn:test.
    assert (guarded : gate = true <->
      (exists ys, Some xs = Some ys /\ given = edges m ys) /\ safe m inv always /\
      (forall a, In a (actions m) -> exists s, reachable m s /\ enabled m s a) /\ match_reached m trigger).
    { rewrite test, !andb_true_iff, same_edges, (safety _ _ _ _ _ done),
        (coverage _ _ _ done), (matches_iff _ _ _ _ done).
      split.
      - intros [[[same good] all] hit]. split; [now exists xs|tauto].
      - intros [[ys [eq same]] rest]. injection eq as <-. tauto. }
    rewrite <- guarded, <- (exact_search _ _ _ _ _ _ _ done).
    destruct gate, (search _ _ _ _ _ _), answer; cbn; intuition congruence.
  - split; [discriminate|intros [[[ys [bad _]] _] _]; discriminate].
Qed.

Theorem budget m domain fuel :
  finite m domain -> length domain <= fuel -> exists xs, explore m fuel = Some xs.
Proof.
  intros finite_domain sufficient. apply (enough _ _ _ finite_domain).
  - intros s [<-|[]]. constructor.
  - cbn. lia.
Qed.

Lemma extra m fuel larger xs ys :
  fuel <= larger -> saturate m fuel xs = Some ys -> saturate m larger xs = Some ys.
Proof.
  revert larger xs. induction fuel as [|fuel ih]; intros [|larger] xs enough; try lia;
    cbn [saturate]; destruct (length (grow m xs) <=? length xs); try easy.
  apply ih. lia.
Qed.

Theorem settled m fuel larger xs given inv always trigger goal weak strong :
  fuel <= larger -> explore m fuel = Some xs ->
  decide m larger given inv always trigger goal weak strong =
  decide m fuel given inv always trigger goal weak strong.
Proof.
  intros limit done.
  assert (same : explore m larger = Some xs) by (eapply extra; eassumption).
  unfold decide. now rewrite same, done.
Qed.

Theorem refusal m fuel given inv always trigger goal weak strong :
  decide m fuel given inv always trigger goal weak strong = None <->
  ~ eligible m fuel given inv always trigger.
Proof.
  split.
  - intros refused [[xs [done ->]] [safe_all [coverage_all triggers]]].
    unfold decide in refused.
    rewrite done, (proj2 (same_edges _ _) eq_refl), (proj2 (safety _ _ _ _ _ done) safe_all),
      (proj2 (coverage _ _ _ done) coverage_all), (proj2 (matches_iff _ _ _ _ done) triggers) in refused.
    discriminate.
  - intros no. destruct (decide _ _ _ _ _ _ _ _ _) eqn:verdict; [|reflexivity].
    apply decision in verdict as [ok _]. contradiction.
Qed.

End MachineDecision.
