(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import source_machine source_machine_progress source_machine_fair
  source_machine_decision source_machine_model.
Import ListNotations SourceMachine MachineProgress MachineFair MachineDecision MachineModel.

(* [Forward simulation](../../docs/tooling/model-checking.md#extension-contract)
   erases only the actions whose image is explicitly absent. *)
Module MachineRefinement.

Record mapping := project {
  view : state -> state;
  label : nat -> option nat
}.

Section Simulation.
Context (c a : machine) (p : mapping).

Definition agrees s i t :=
  match label p i with
  | None => view p s = view p t
  | Some j => transition a (view p s) j (view p t)
  end.

Definition simulation :=
  view p (reset c) = reset a /\
  forall s i t, reachable c s -> transition c s i t -> agrees s i t.

Definition step_ok (e : event) :=
  let '(s,i,t) := e in
  match label p i with
  | None => same (view p s) (view p t)
  | Some j => allows a (view p s) j && same (view p t) (update a (view p s) j)
  end.

Definition refines xs :=
  same (view p (reset c)) (reset a) && forallb step_ok (edges c xs).

Theorem exact fuel xs :
  explore c fuel = Some xs -> (refines xs = true <-> simulation).
Proof.
  intros done. unfold refines, simulation.
  rewrite andb_true_iff, same_iff, forallb_forall.
  assert (step : forall s i t, step_ok (s,i,t) = true <-> agrees s i t).
  { intros s i t. unfold step_ok, agrees. destruct (label p i).
    - now rewrite andb_true_iff, allows_iff, same_iff, simultaneous.
    - apply same_iff. }
  split; intros [start ok]; split; try assumption.
  - intros s i t seen tr. apply step, ok, (exact_edges _ _ _ done). auto.
  - intros [[s i] t] member. apply (exact_edges _ _ _ done) in member as [seen tr].
    apply step. now apply ok.
Qed.

Fixpoint erase (log : list event) : list event :=
  match log with
  | [] => []
  | (s,i,t)::rest =>
      match label p i with
      | None => erase rest
      | Some j => (view p s,j,view p t)::erase rest
      end
  end.

Context (sim : simulation).

Theorem traces s log t :
  path c s log t -> reachable c s -> path a (view p s) (erase log) (view p t).
Proof.
  induction 1 as [|s i u rest t tr more ih]; intro known; [constructor|].
  specialize (ih (Follow _ _ _ _ known tr)).
  pose proof (proj2 sim _ _ _ known tr) as ok. unfold agrees in ok.
  cbn [erase]. destruct (label p i); [now constructor|now rewrite ok].
Qed.

(* Require strict descent only on erased actions. Each fairness promise
   uses one visible concrete action enabled whenever its image is enabled. *)
Definition obligations (height : state -> nat) (pairs : list (nat * nat)) :=
  (forall s, reachable c s -> active a (view p s) = true -> active c s = true) /\
  (forall s i t, reachable c s -> transition c s i t ->
     label p i = None -> height t < height s) /\
  (forall i j, In (i,j) pairs ->
     label p i = Some j /\
     forall s, reachable c s -> enabled a (view p s) j -> enabled c s i).

Definition paired xs (ij : nat * nat) :=
  let '(i,j) := ij in
  match label p i with
  | None => false
  | Some k => (k =? j) && forallb (fun s => implb (allows a (view p s) j) (allows c s i)) xs
  end.

Definition progress_ok xs (height : state -> nat) pairs :=
  forallb (fun s => implb (active a (view p s)) (active c s)) xs &&
  forallb (fun e => match label p (action e) with
                    | None => height (target e) <? height (source e)
                    | Some _ => true
                    end) (edges c xs) &&
  forallb (paired xs) pairs.

Theorem obligations_checked fuel xs height pairs :
  explore c fuel = Some xs ->
  progress_ok xs height pairs = true -> obligations height pairs.
Proof.
  intros done. unfold progress_ok. rewrite !andb_true_iff, !forallb_forall.
  intros [[live down] linked]. pose proof (proj2 (exact_states _ _ _ done)) as states.
  split.
  - intros s seen. apply implb_true_iff, live, states, seen.
  - split.
    + intros s i t seen tr hidden.
      specialize (down (s,i,t) (proj2 (exact_edges _ _ _ done s i t) (conj seen tr))).
      unfold action, target, source in down. cbn in down. rewrite hidden in down.
      now apply Nat.ltb_lt.
    + intros i j member. specialize (linked _ member). unfold paired in linked.
      destruct (label p i) as [k|]; [|discriminate].
      rewrite andb_true_iff, Nat.eqb_eq, forallb_forall in linked.
      destruct linked as [-> covered]. split; [reflexivity|].
      intros s seen on. specialize (covered s (proj2 (states s) seen)).
      rewrite implb_true_iff, !allows_iff in covered. now apply covered.
Qed.

Lemma members s log t :
  path c s log t -> reachable c s ->
  forall e, In e log -> reachable c (source e).
Proof.
  induction 1 as [|s i u rest t tr more ih]; intros seen e member; [contradiction|].
  destruct member as [<-|later]; [assumption|].
  exact (ih (Follow _ _ _ _ seen tr) e later).
Qed.

Lemma sources log :
  forall e, In e (erase log) ->
    exists f, In f log /\ source e = view p (source f).
Proof.
  induction log as [|[[s i] t] rest ih]; intros e member; [contradiction|].
  cbn [erase] in member. destruct (label p i).
  - destruct member as [<-|member].
    + exists (s,i,t). split; [now left|reflexivity].
    + destruct (ih e member) as [f [later eq]]. exists f. now split; [right|].
  - destruct (ih e member) as [f [later eq]]. exists f. now split; [right|].
Qed.

Lemma waiting_preserved goal log :
  pending (fun s => goal (view p s)) log -> pending goal (erase log).
Proof.
  intros absent e member. destruct (sources _ _ member) as [f [seen ->]]. now apply absent.
Qed.

Lemma taken_visible i j log :
  label p i = Some j -> taken i log -> taken j (erase log).
Proof.
  intro mapped. induction log as [|[[s b] t] rest ih]; intros [e [member eq]]; [contradiction|].
  cbn [erase]. destruct member as [<-|member].
  - change (b = i) in eq. rewrite eq, mapped. exists (view p s,j,view p t). now split; [left|].
  - destruct (ih (ex_intro _ e (conj member eq))) as [f [later same_action]].
    exists f. split; [destruct (label p b); simpl; auto|assumption].
Qed.

(* Every state on a closed walk has the view of a visible source. For
   the final run of hidden actions use the first visible source again. *)
Lemma first s log t :
  path c s log t -> reachable c s -> erase log <> [] ->
  exists e, In e (erase log) /\ source e = view p s.
Proof.
  intros walk seen some. pose proof (traces _ _ _ walk seen) as visible.
  destruct (erase log) as [|e rest]; [contradiction|].
  exists e. split; [now left|]. inversion visible; reflexivity.
Qed.

Lemma throughout s log t j :
  path c s log t -> reachable c s ->
  continuous a j (erase log) -> enabled a (view p t) j ->
  (forall e, In e log -> enabled a (view p (source e)) j) /\ enabled a (view p s) j.
Proof.
  induction 1 as [|s i u rest t tr more ih]; intros seen cont last.
  - split; [intros e bad; contradiction|assumption].
  - cbn [erase] in cont.
    pose proof (proj2 sim _ _ _ seen tr) as ok. unfold agrees in ok.
    assert (tail : continuous a j (erase rest)).
    { intros e member. apply cont. destruct (label p i); simpl; auto. }
    destruct (ih (Follow _ _ _ _ seen tr) tail last) as [all at_u].
    assert (at_s : enabled a (view p s) j).
    { destruct (label p i) as [b|].
      - exact (cont _ (or_introl eq_refl)).
      - now rewrite ok. }
    split; [intros e [<-|later]; [assumption|now apply all]|assumption].
Qed.

Context (height : state -> nat) (weak strong : list (nat * nat)).
Context (checked : obligations height (weak ++ strong)).

Lemma descends s log t :
  path c s log t -> reachable c s -> erase log = [] ->
  log = [] \/ height t < height s.
Proof.
  induction 1 as [|s i u rest t tr more ih]; intros seen empty; [now left|].
  cbn [erase] in empty. destruct (label p i) eqn:hidden; [discriminate|].
  pose proof (proj1 (proj2 checked) _ _ _ seen tr hidden) as lower.
  specialize (ih (Follow _ _ _ _ seen tr) empty). right.
  destruct ih as [nil|lt]; [subst; inversion more; subst|]; lia.
Qed.

Theorem endings s log :
  reachable c s -> fair_end c (map fst weak) (map fst strong) s log ->
  fair_end a (map snd weak) (map snd strong) (view p s) (erase log).
Proof.
  intro seen. destruct log as [|e rest].
  - intros dead j t tr. assert (on : active a (view p s) = true).
    { apply active_iff. now exists j,t. }
    destruct (proj1 (active_iff _ _) (proj1 checked s seen on)) as (i & u & step).
    exact (dead i u step).
  - set (log := e::rest). intros [walk [w f]].
    assert (some : erase log <> []).
    { intro empty. destruct (descends _ _ _ walk seen empty); [discriminate|lia]. }
    assert (result : path a (view p s) (erase log) (view p s) /\
      fair a (map snd weak) (map snd strong) (erase log)).
    { split; [now apply traces|]. split; intros j listed.
      - apply in_map_iff in listed as [[i b] [<- member]].
        destruct (proj2 (proj2 checked) i b (in_or_app _ _ _ (or_introl member))) as [mapped on].
        intro cont. destruct (first _ _ _ walk seen some) as [x [inside eq]].
        pose proof (cont x inside) as last. rewrite eq in last.
        destruct (throughout _ _ _ b walk seen cont last) as [all _].
        apply (taken_visible i); [exact mapped|].
        apply w; [exact (in_map fst weak _ member)|].
        intros y hy. apply on; [exact (members _ _ _ walk seen y hy)|now apply all].
      - apply in_map_iff in listed as [[i b] [<- member]].
        destruct (proj2 (proj2 checked) i b (in_or_app _ _ _ (or_intror member))) as [mapped on].
        intros [x [inside enabled_x]]. destruct (sources _ _ inside) as [y [hy eq]].
        rewrite eq in enabled_x. apply (taken_visible i); [exact mapped|].
        apply f; [exact (in_map fst strong _ member)|].
        exists y. split; [assumption|]. now apply on; [apply (members _ _ _ walk seen y)|]. }
    change (fair_end a (map snd weak) (map snd strong) (view p s) (erase log)).
    destruct (erase log); [contradiction|exact result].
Qed.

Theorem transfer domain trigger goal :
  finite c domain ->
  failure c (fun s => trigger (view p s)) (fun s => goal (view p s))
    (map fst weak) (map fst strong) ->
  failure a trigger goal (map snd weak) (map snd strong).
Proof.
  intro bounded. rewrite (equivalence c domain _ _ _ _ bounded).
  intros [r ok]. apply counterexample in ok.
  destruct ok as [prefix [hit [wait [last [absent [looping finish]]]]]].
  pose proof (reaches _ _ _ _ prefix (Initial c)) as at_start.
  pose proof (traces _ _ _ prefix (Initial c)) as route. rewrite (proj1 sim) in route.
  set (image := witness (erase (before r)) (view p (start r))
    (erase (waiting r)) (view p (stop r)) (erase (loop r))).
  assert (valid : verify a trigger goal (map snd weak) (map snd strong) image = true).
  { apply counterexample. unfold violation, image. cbn [before start waiting stop loop].
    split; [assumption|]. split; [assumption|]. split; [now apply traces|].
    split; [assumption|]. split; [now apply waiting_preserved|].
    split; [now apply waiting_preserved|]. apply endings; [eapply reaches; eassumption|assumption]. }
  destruct (realize _ _ _ _ _ _ valid) as [known [active_trigger result]].
  exists (start image). split; [assumption|]. split; [assumption|].
  destruct result as [dead|(states & acts & initial & steps & missing & weakly & often)]; [now left|].
  right. exists states,acts. split; [assumption|]. split; [assumption|].
  split; [assumption|]. split; [assumption|now apply served].
Qed.
End Simulation.

Definition binding (fields : list nat) (labels : list (option nat)) :=
  project (fun s => map (fun i => nth i s 0) fields) (fun i => nth i labels None).

Definition heights (table : list (state * nat)) s :=
  match find (fun row => same (fst row) s) table with
  | None => 0
  | Some row => snd row
  end.

Definition validated d graph :=
  eligible (interpret d) (length graph) graph (invariant d) (preserved d) (fun _ => true).

Definition checked_graph d graph :=
  match explore (interpret d) (length graph) with
  | None => false
  | Some xs =>
      identical (edges (interpret d) xs) graph &&
      check (interpret d) xs (invariant d) (preserved d) && covered (interpret d) xs
  end.

Lemma validated_graph d graph : checked_graph d graph = true -> validated d graph.
Proof.
  unfold checked_graph, validated, eligible.
  destruct (explore (interpret d) (length graph)) as [xs|] eqn:done; [|discriminate].
  rewrite !andb_true_iff, same_edges, (safety _ _ _ _ _ done), (coverage _ _ _ done).
  intros [[eq ok] used]. split; [now exists xs|]. split; [assumption|].
  split; [assumption|]. exists (reset (interpret d)). split; [constructor|reflexivity].
Qed.

Definition compare_models c a concrete abstract p :=
  checked_graph c concrete && checked_graph a abstract &&
  same (view p (reset (interpret c))) (reset (interpret a)) &&
  forallb (step_ok (interpret a) p) concrete.

Theorem refinement c a concrete abstract p :
  compare_models c a concrete abstract p = true ->
  validated c concrete /\ validated a abstract /\ simulation (interpret c) (interpret a) p.
Proof.
  unfold compare_models. rewrite !andb_true_iff.
  intros [[[left right] init] steps].
  apply validated_graph in left. apply validated_graph in right.
  split; [assumption|]. split; [assumption|].
  destruct left as [[xs [done ->]] _].
  apply (exact _ _ _ _ _ done). unfold refines. now rewrite init, steps.
Qed.

Definition compare_progress c a concrete abstract p height weak strong :=
  compare_models c a concrete abstract p &&
  match explore (interpret c) (length concrete) with
  | None => false
  | Some xs => progress_ok (interpret c) (interpret a) p xs height (weak ++ strong)
  end.

Theorem transport c a concrete abstract p height weak strong :
  compare_progress c a concrete abstract p height weak strong = true ->
  validated c concrete /\ validated a abstract /\ simulation (interpret c) (interpret a) p /\
  forall trigger goal,
    failure (interpret c) (fun s => trigger (view p s)) (fun s => goal (view p s))
        (map fst weak) (map fst strong) ->
    failure (interpret a) trigger goal (map snd weak) (map snd strong).
Proof.
  unfold compare_progress. rewrite andb_true_iff. intros [models extra].
  destruct (refinement _ _ _ _ _ models) as [left [right sim]].
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  destruct (explore (interpret c) (length concrete)) as [xs|] eqn:done; [|discriminate].
  intros trigger goal failed.
  pose proof (obligations_checked _ _ _ _ _ _ _ done extra) as valid.
  apply (transfer _ _ _ sim height weak strong valid xs trigger goal); [|exact failed].
  intros s seen. now apply (proj2 (exact_states _ _ _ done)).
Qed.

End MachineRefinement.
