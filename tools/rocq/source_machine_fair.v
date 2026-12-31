(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import source_machine source_machine_progress source_machine_search.
Import ListNotations SourceMachine MachineProgress MachineSearch.

Module MachineFair.

(* Infinitely often means no suffix excludes the event. This negative
   formulation lets the finite search answer the question without deciding
   which events recur on an arbitrary infinite input stream. *)
Definition unbounded (p : nat -> Prop) := forall k, ~ (forall i, k <= i -> ~ p i).

Definition scheduled m strong (states : nat -> state) (acts : nat -> nat) :=
  forall a, In a strong ->
    unbounded (fun i => enabled m (states i) a) ->
    unbounded (fun i => acts i = a).

Lemma served m strong states acts :
  streett m strong states acts -> scheduled m strong states acts.
Proof.
  intros fair a listed often k absent.
  destruct (fair _ listed) as [[j off]|taken]; [exact (often _ off)|].
  destruct (taken k) as [i [later yes]]. exact (absent _ later yes).
Qed.

(* A verified repeating suffix can be prefixed by the entire waiting
   path. In particular the infinite run starts at the triggering state. *)
Definition cons_stream {A : Type} (x : A) (f : nat -> A) i :=
  match i with 0 => x | S j => f j end.

Definition infinite_from m (goal : state -> bool) weak strong s :=
  exists states acts,
    states 0 = s /\
    (forall i, transition m (states i) (acts i) (states (S i))) /\
    (forall i, goal (states i) = false) /\
    weakly_fair m weak states acts /\ streett m strong states acts.

Lemma prepend m goal weak strong s wait t :
  path m s wait t -> pending goal wait ->
  infinite_from m goal weak strong t -> infinite_from m goal weak strong s.
Proof.
  induction 1 as [|s a y rest t tr more ih]; [auto|]. intros absent suffix.
  destruct (ih (fun e p => absent e (or_intror p)) suffix)
    as (states & acts & begins & steps & missing & w & fair).
  exists (cons_stream s states),(cons_stream a acts). split; [reflexivity|]. split.
  - intros [|i]; [now rewrite <- begins in tr|apply steps].
  - split; [intros [|i]; [exact (absent _ (or_introl eq_refl))|apply missing]|].
    split.
    + intros b listed k on.
      destruct (w _ listed k (fun i late => on (S i) (le_S _ _ late))) as [i [late taken]].
      exists (S i). split; [lia|exact taken].
    + intros b listed. destruct (fair _ listed) as [[j off]|taken].
      * left. exists (S j). intros [|i] later; [lia|apply off; lia].
      * right. intros k. destruct (taken k) as [i [late ok]]. exists (S i). split; [lia|exact ok].
Qed.

Definition terminal m (goal : state -> bool) s :=
  exists t wait, path m s wait t /\ pending goal wait /\
    goal t = false /\ forall a u, ~ transition m t a u.

Theorem realize m trigger goal weak strong r :
  verify m trigger goal weak strong r = true ->
  reachable m (start r) /\ trigger (start r) = true /\
    (terminal m goal (start r) \/ infinite_from m goal weak strong (start r)).
Proof.
  intro ok. pose proof (proj1 (counterexample _ _ _ _ _ _) ok)
    as [prefix [hit [wait [last [absent [_ end_ok]]]]]].
  split; [exact (reaches _ _ _ _ prefix (Initial m))|]. split; [assumption|].
  destruct (loop r) eqn:log.
  - left. exists (stop r),(waiting r). cbn [fair_end] in end_ok. tauto.
  - right. eapply prepend; [exact wait|assumption|].
    destruct (repeat_walk _ _ _ _ _ _ ok ltac:(congruence))
      as (states & acts & begins & _ & steps & missing & w & fair).
    exists states,acts. tauto.
Qed.

Section Stream.

Context (m : machine) (goal : state -> bool) (weak strong : list nat)
  (states : nat -> state) (acts : nat -> nat).

Definition edge_at i := (states i,acts i,states (S i)).
Definition segment i j := map edge_at (seq i (j-i)).

Lemma contains i j e : In e (segment i j) <->
  exists k, i <= k < j /\ edge_at k = e.
Proof.
  unfold segment. rewrite in_map_iff. split.
  - intros [k [eq interval]]. rewrite in_seq in interval. exists k. split; [lia|assumption].
  - intros [k [interval eq]]. exists k. split; [assumption|rewrite in_seq; lia].
Qed.

Context (steps : forall i, transition m (states i) (acts i) (states (S i)))
  (missing : forall i, goal (states i) = false).

Lemma piece i j : i <= j -> path m (states i) (segment i j) (states j).
Proof.
  unfold segment. intros ordered. replace (states j) with (states (i + (j-i))) by (f_equal; lia).
  generalize (j-i) as n. clear ordered. intros n. revert i.
  induction n as [|n ih]; intro i.
  - rewrite Nat.add_0_r. constructor.
  - cbn [seq map edge_at]. rewrite Nat.add_succ_r, <- Nat.add_succ_l.
    constructor; [apply steps|apply ih].
Qed.

Lemma absent i j : pending goal (segment i j).
Proof.
  intros e member. apply contains in member as [k [_ <-]]. apply missing.
Qed.

(* For each strong assumption either the action ceases to be enabled
   or it keeps occurring. A continuation that derives False from either
   alternative needs no excluded middle on the infinite sequence. *)
Definition stable_after (xs : list nat) b :=
  forall a, In a xs ->
    (forall i, b <= i -> ~ enabled m (states i) a) \/
    unbounded (fun i => acts i = a).

Lemma cutoff xs :
  scheduled m xs states acts -> ~ ~ exists b, stable_after xs b.
Proof.
  induction xs as [|a xs ih]; intros fair reject.
  - apply reject. exists 0. intros b bad. contradiction.
  - apply (ih (fun b listed => fair b (or_intror listed))). intros [k tail].
    assert (not_taken : ~ unbounded (fun i => acts i = a)).
    { intro taken. apply reject. exists k. intros b [<-|listed]; [now right|now apply tail]. }
    apply not_taken, (fair a (or_introl eq_refl)). intros j off.
    apply reject. exists (k+j). intros b [<-|listed].
    + left. intros i late. apply off; lia.
    + destruct (tail _ listed) as [old|taken]; [left; intros i late; apply old; lia|now right].
Qed.

Context (weak_ok : weakly_fair m weak states acts).

Lemma weak_window xs i : incl xs weak ->
  ~ ~ exists j, i < j /\ forall l, j <= l ->
    forall a, In a xs -> continuous m a (segment i l) -> taken a (segment i l).
Proof.
  induction xs as [|a xs ih]; intros subset reject.
  - apply reject. exists (S i). split; [lia|intros l late b bad; contradiction].
  - apply (ih (fun b p => subset b (or_intror p))). intros [j [later covered]].
    assert (on : forall k, i <= k -> enabled m (states k) a).
    { intros k late. apply allows_iff, not_false_is_true. intros off.
      apply reject. exists (j+k). split; [lia|]. intros l after b [<-|listed] all.
      - assert (member : In (edge_at k) (segment i l)) by (apply contains; exists k; split; [lia|reflexivity]).
        pose proof (proj2 (allows_iff _ _ _) (all _ member)) as yes.
        change (allows m (states k) a = true) in yes. congruence.
      - exact (covered l ltac:(lia) b listed all). }
    destruct (weak_ok _ (subset a (or_introl eq_refl)) i on) as [k [late yes]].
    apply reject. exists (j+k). split; [lia|]. intros l after b [<-|listed] all.
    + exists (edge_at k). split; [apply contains; exists k; split; [lia|reflexivity]|assumption].
    + exact (covered l ltac:(lia) b listed all).
Qed.

Lemma strong_window xs i : stable_after xs i ->
  ~ ~ exists j, i < j /\ forall l, j <= l ->
    forall a, In a xs -> intermittent m a (segment i l) -> taken a (segment i l).
Proof.
  induction xs as [|a xs ih]; intros stable reject.
  - apply reject. exists (S i). split; [lia|intros l late b bad; contradiction].
  - apply (ih (fun b p => stable b (or_intror p))). intros [j [later covered]].
    destruct (stable _ (or_introl eq_refl)) as [off|often].
    + apply reject. exists j. split; [assumption|]. intros l after b [<-|listed] some.
      * destruct some as [e [member on]]. apply contains in member as [k [[late _] <-]].
        now destruct (off k late on).
      * exact (covered _ after b listed some).
    + apply (often i). intros k late yes. apply reject. exists (j+k). split; [lia|].
      intros l after b [<-|listed] some.
      * exists (edge_at k). split; [apply contains; exists k; split; [lia|reflexivity]|assumption].
      * exact (covered l ltac:(lia) b listed some).
Qed.


Context (strong_ok : scheduled m strong states acts).

(* If no fair closed segment exists then the state at the start of
   a sufficiently late window cannot recur past that window. Discard
   that state and repeat on a strictly smaller finite domain. *)
Lemma extract domain :
  (forall i, In (states i) domain) ->
  ~ ~ exists i j, i < j /\ states i = states j /\ fair m weak strong (segment i j).
Proof.
  intros bounded reject. apply (cutoff _ strong_ok). intros [b stable].
  assert (shrink : forall xs : list state, forall k, b <= k ->
    (forall i, k <= i -> In (states i) xs) -> False).
  { induction xs as [|x xs ih]; intros k late tail; [now destruct (tail k (le_n _))|].
    assert (away : forall i, k <= i -> x <> states i).
    { intros i later eq.
      assert (still : stable_after strong i).
      { intros a member. destruct (stable _ member) as [off|taken]; [|now right].
        left. intros j limit. apply off; lia. }
      apply (weak_window weak i (incl_refl _)). intros [u [long w]].
      apply (strong_window strong i still). intros [v [enough s]].
      apply (ih (u+v) ltac:(lia)). intros j limit.
      destruct (tail j ltac:(lia)) as [hit|other]; [|assumption].
      apply False_ind, reject. exists i,j. split; [lia|]. split; [congruence|].
      split; [apply w|apply s]; lia. }
    apply (ih k late). intros i later.
    destruct (tail i later) as [hit|other]; [now destruct (away _ later hit)|assumption]. }
  exact (shrink domain b (le_n _) (fun i _ => bounded i)).
Qed.

Theorem complete_run fuel xs trigger :
  explore m fuel = Some xs ->
  reachable m (states 0) -> trigger (states 0) = true ->
  search m xs trigger goal weak strong = true.
Proof.
  intros done seen hit. apply not_false_is_true. intros refused.
  assert (bounded : forall i, In (states i) xs).
  { intros i. apply (proj2 (exact_states _ _ _ done)).
    induction i; [assumption|eapply Follow; [exact IHi|apply steps]]. }
  apply (extract xs bounded). intros (i & j & later & closed & fair_loop).
  destruct (history _ _ seen) as [prefix begins].
  assert (many : segment i j <> []).
  { intro empty. assert (member : In (edge_at i) (segment i j))
      by (apply contains; exists i; split; [lia|reflexivity]).
    now rewrite empty in member. }
  apply not_true_iff_false in refused. apply refused, (search_iff _ _ _ _ _ _ _ done).
  exists (witness prefix (states 0) (segment 0 i) (states i) (segment i j)).
  apply counterexample. unfold violation. cbn [before start waiting stop loop].
  split; [assumption|]. split; [assumption|]. split; [apply piece; lia|].
  split; [apply missing|]. split; [apply absent|]. split; [apply absent|].
  pose proof (piece i j (Nat.lt_le_incl _ _ later)) as walk.
  rewrite <- closed in walk. destruct (segment i j); [contradiction|now split].
Qed.

End Stream.

Definition failure m trigger goal weak strong :=
  exists s, reachable m s /\ trigger s = true /\
    (terminal m goal s \/
     exists states acts, states 0 = s /\
       (forall i, transition m (states i) (acts i) (states (S i))) /\
       (forall i, goal (states i) = false) /\
       weakly_fair m weak states acts /\ scheduled m strong states acts).

Theorem exact_search m fuel xs trigger goal weak strong :
  explore m fuel = Some xs ->
  (search m xs trigger goal weak strong = true <-> failure m trigger goal weak strong).
Proof.
  intro done. split.
  - rewrite (search_iff _ _ _ _ _ _ _ done). intros [r ok].
    destruct (realize _ _ _ _ _ _ ok) as [seen [hit failed]].
    exists (start r). split; [assumption|]. split; [assumption|].
    destruct failed as [dead|(states & acts & begins & steps & missing & w & fair)]; [now left|].
    right. exists states,acts. split; [assumption|]. split; [assumption|].
    split; [assumption|]. split; [assumption|now apply served].
  - intros (s & seen & hit & [(t & wait & steps & absent & last & none)
      |(states & acts & begins & steps & missing & w & fair)]).
    + apply (search_iff _ _ _ _ _ _ _ done).
      destruct (history _ _ seen) as [prefix start].
      exists (witness prefix s wait t []). apply counterexample.
      unfold violation. cbn [before MachineProgress.start waiting stop loop fair_end].
      split; [assumption|]. split; [assumption|]. split; [assumption|].
      split; [assumption|]. split; [assumption|]. split; [intros e bad; contradiction|assumption].
    + subst s. exact (complete_run _ _ _ _ _ _ steps missing w fair _ _ _ done seen hit).
Qed.

Theorem equivalence m domain trigger goal weak strong :
  finite m domain ->
  (failure m trigger goal weak strong <->
    exists r, verify m trigger goal weak strong r = true).
Proof.
  intros bounded. destruct (termination _ _ bounded) as [xs done].
  rewrite <- (search_iff _ _ _ _ _ _ _ done). symmetry. now apply (exact_search _ _ _ _ _ _ _ done).
Qed.

End MachineFair.
