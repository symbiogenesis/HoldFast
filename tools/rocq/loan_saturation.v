(* SPDX-License-Identifier: Apache-2.0 *)
(* Least closure for the finite [loan rules](loan_semantics.v#polonius_flow).
   The input contains table never supplies a seed, an edge or a fuel bound. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
Require Import loan_semantics.
Import ListNotations LoanSemantics.

Module FiniteFlow.

Section Saturation.
Context {X : Type} (mem : X -> list X -> bool)
  (member : forall x xs, mem x xs = true <-> In x xs)
  (seeds : list X) (next : X -> list X).

Inductive derives : X -> Prop :=
| seed x : In x seeds -> derives x
| step x y : derives x -> In y (next x) -> derives y.

Definition candidates seen := seeds ++ flat_map next seen.
Definition missing seen := find (fun x => negb (mem x seen)) (candidates seen).

Fixpoint run fuel seen :=
  match fuel with
  | 0 => None
  | S k => match missing seen with
           | None => Some seen
           | Some x => run k (x :: seen)
           end
  end.

Lemma fresh seen x :
  (forall y, In y seen -> derives y) -> missing seen = Some x ->
  derives x /\ ~ In x seen.
Proof.
  intros good hit. apply find_some in hit as [candidate absent].
  split.
  - apply in_app_or in candidate as [start|later]; [now apply seed|].
    apply in_flat_map in later as [y [inside edge]]. exact (step y x (good y inside) edge).
  - rewrite <- member. now apply negb_true_iff in absent; rewrite absent.
Qed.

Lemma closed seen :
  missing seen = None -> forall y, derives y -> In y seen.
Proof.
  intro done. assert (all : incl (candidates seen) seen).
  { intros x present. apply member. apply find_none with (x := x) in done; [|assumption].
    now apply negb_false_iff in done. }
  intros y proof. induction proof as [x hit|x y source previous edge]; apply all;
    apply in_or_app; [now left|right; apply in_flat_map; now exists x].
Qed.

Theorem exact fuel seen result :
  (forall x, In x seen -> derives x) -> run fuel seen = Some result ->
  forall x, In x result <-> derives x.
Proof.
  revert seen. induction fuel as [|k ih]; intros seen good H; [discriminate|].
  cbn [run] in H. destruct (missing seen) as [x|] eqn:E.
  - eapply ih; [|exact H]. intros y [<-|inside]; [exact (proj1 (fresh _ _ good E))|now apply good].
  - injection H as <-. intro x. split; [apply good|exact (closed _ E x)].
Qed.

Theorem sufficient universe fuel seen :
  (forall x, derives x -> In x universe) ->
  (forall x, In x seen -> derives x) -> NoDup seen -> length universe < length seen + fuel ->
  exists result, run fuel seen = Some result.
Proof.
  intros cover. revert seen. induction fuel as [|k ih]; intros seen good unique budget.
  - assert (le : length seen <= length universe).
    { apply NoDup_incl_length; [assumption|intros x hit; now apply cover,good]. }
    lia.
  - cbn [run]. destruct (missing seen) as [x|] eqn:E; [|eauto].
    destruct (fresh _ _ good E) as [proof absent].
    apply ih; [intros y [<-|hit]; auto|now constructor|cbn; lia].
Qed.

Theorem stable fuel more seen result :
  run fuel seen = Some result -> run (fuel + more) seen = Some result.
Proof.
  revert seen. induction fuel; intros seen H; [discriminate|].
  cbn [Nat.add run] in *. destruct (missing seen); [now apply IHfuel|exact H].
Qed.
End Saturation.
End FiniteFlow.

Module LoanSaturation.
Definition fact := (point_id * origin_id * loan_id)%type.

Definition via_subset (g : polonius_cfg) p o l : list fact :=
  map (fun row => (p,snd row,l))
    (filter (fun row => pair_beq (p,o) (fst row)) (cfg_subsets g)).

Definition via_edge g p o l : list fact :=
  match find_cfg_node g p with
  | None => []
  | Some node => map (fun q => (q,o,l))
      (filter (fun q => negb (mem_pair (q,l) (cfg_kills g)) &&
                         mem_pair (q,o) (cfg_live g)) (cn_succs node))
  end.

Definition next g (x : fact) :=
  let '(p,o,l) := x in via_subset g p o l ++ via_edge g p o l.

Lemma sub g p o l y :
  In y (via_subset g p o l) <-> exists k, y = (p,k,l) /\ subset_at g p o k.
Proof.
  unfold via_subset,subset_at. rewrite in_map_iff. split.
  - intros [[[q k] j] [<- hit]]. apply filter_In in hit as [row eq].
    apply pair_beq_eq in eq. cbn in eq. injection eq as -> ->. now exists j.
  - intros [k [-> row]]. exists (p,o,k). split; [reflexivity|].
    apply filter_In. split; [assumption|now apply pair_beq_eq].
Qed.

Lemma edge g p o l y :
  In y (via_edge g p o l) <->
  exists q, y = (q,o,l) /\ cfg_edge g p q /\ ~ loan_killed_at g q l /\ origin_live_at g q o.
Proof.
  unfold via_edge,cfg_edge,loan_killed_at,origin_live_at.
  destruct (find_cfg_node g p) as [node|] eqn:E.
  - rewrite in_map_iff. split.
    + intros [q [<- hit]]. apply filter_In in hit as [inside H].
      rewrite andb_true_iff,negb_true_iff,mem_pair_In in H. destruct H as [absent live].
      exists q. split; [reflexivity|]. split; [now exists node|]. split; [|assumption].
      intro killed. apply mem_pair_In in killed. unfold point_id,loan_id in *. congruence.
    + intros [q [-> [[n [eq hit]] [safe live]]]]. injection eq as <-.
      exists q. split; [reflexivity|]. apply filter_In. split; [assumption|].
      rewrite andb_true_iff,negb_true_iff,mem_pair_In. split; [|assumption].
      unfold point_id,loan_id in *. destruct (mem_pair (q,l) (cfg_kills g)) eqn:H; [|reflexivity].
      exfalso. now apply safe,mem_pair_In.
  - split; [contradiction|intros [q [_ [[n [H _]] _]]]; discriminate].
Qed.

Definition derives g := FiniteFlow.derives (cfg_issues g) (next g).

Lemma corresponds g p o l : derives g (p,o,l) <-> polonius_flow g p o l.
Proof.
  split.
  - assert (forward : forall x, derives g x -> let '(q,k,j) := x in polonius_flow g q k j).
    { intros x H. induction H as [[[q k] j] issued|[[q k] j] y source IH hit].
      - now apply PFIssue.
      - apply in_app_or in hit as [local|across].
        + apply sub in local as [r [-> h]]. exact (PFSubset _ _ _ _ _ IH h).
        + apply edge in across as [r [-> [path [ok live]]]]. exact (PFEdge _ _ _ _ _ IH path ok live). }
    exact (forward (p,o,l)).
  - intro H. induction H as [p o l issued|p o k l src IH flow|p q o l src IH path ok live].
    + now apply FiniteFlow.seed.
    + eapply FiniteFlow.step; [exact IH|]. apply in_or_app. left. apply sub. now exists k.
    + eapply FiniteFlow.step; [exact IH|]. apply in_or_app. right. apply edge. now exists q.
Qed.

(* A generated fact uses an issued loan and its point and origin come
   from the issue, a subset target or a live destination. Numeric gaps
   between identifiers do not enlarge the bound. *)
Definition endpoints g :=
  map (fun x => (fst (fst x),snd x)) (cfg_subsets g) ++ cfg_live g.

Definition universe g :=
  cfg_issues g ++ flat_map (fun x => map (fun po => (po,snd x)) (endpoints g)) (cfg_issues g).

Lemma provenance g p o l : polonius_flow g p o l ->
  (exists q k, issued_at g q k l) /\ (issued_at g p o l \/ In (p,o) (endpoints g)).
Proof.
  induction 1 as [p o l issued|p a b l src IH subset|p q o l src IH path ok live].
  - split; [now exists p,o|auto].
  - split; [apply IH|right]. apply in_or_app. left.
    apply in_map_iff. exists (p,a,b). now split.
  - split; [apply IH|right]. apply in_or_app. now right.
Qed.

Lemma finite g : forall x, derives g x -> In x (universe g).
Proof.
  intros [[p o] l] H. apply corresponds in H.
  destruct (provenance _ _ _ _ H) as [[q [k seed]] [issue|endpoint]].
  - apply in_or_app. now left.
  - apply in_or_app. right. apply in_flat_map. exists (q,k,l). split; [exact seed|].
    apply in_map_iff. exists (p,o). now split.
Qed.

Definition saturate g fuel := FiniteFlow.run mem_triple (cfg_issues g) (next g) fuel [].
Definition budget g := S (length (universe g)).
Definition precise g rows := forall p o l, In (p,o,l) rows <-> polonius_flow g p o l.

Theorem exact g fuel rows : saturate g fuel = Some rows -> precise g rows.
Proof.
  intros H p o l. rewrite <- corresponds.
  exact (FiniteFlow.exact mem_triple mem_triple_In (cfg_issues g) (next g) fuel [] rows (fun _ h => False_ind _ h) H _).
Qed.

Theorem terminates g :
  exists rows, precise g rows /\ forall fuel, budget g <= fuel -> saturate g fuel = Some rows.
Proof.
  destruct (FiniteFlow.sufficient mem_triple mem_triple_In _ _ _ (budget g) [] (finite g))
    as [rows done]; [intros x []|apply NoDup_nil|exact (Nat.lt_succ_diag_r _)|].
  exists rows. split; [now apply (exact _ _ _ done)|].
  intros fuel bound. replace fuel with (budget g + (fuel - budget g)) by lia.
  exact (FiniteFlow.stable _ _ _ _ _ _ _ done).
Qed.

Definition decide g fuel x :=
  option_map (fun rows => mem_triple x rows) (saturate g fuel).

Theorem answers g fuel p o l b :
  decide g fuel (p,o,l) = Some b -> (b = true <-> polonius_flow g p o l).
Proof.
  unfold decide. destruct (saturate g fuel) eqn:E; [|discriminate].
  injection 1 as <-. rewrite mem_triple_In. exact (exact _ _ _ E p o l).
Qed.

Theorem decision g fuel p o l :
  budget g <= fuel ->
  (decide g fuel (p,o,l) = Some true <-> polonius_flow g p o l) /\
  (decide g fuel (p,o,l) = Some false <-> ~ polonius_flow g p o l).
Proof.
  intros enough. destruct (terminates g) as [rows [good done]].
  unfold decide. rewrite done by assumption. cbn [option_map].
  rewrite <- (good p o l), <- mem_triple_In. destruct (mem_triple _ _); intuition discriminate.
Qed.

Definition included (xs ys : list fact) := forallb (fun x => mem_triple x ys) xs.
Definition validate g :=
  match saturate g (budget g) with
  | None => false
  | Some rows => included (cfg_contains g) rows && included rows (cfg_contains g)
  end.

Lemma included_iff xs ys : included xs ys = true <-> incl xs ys.
Proof.
  unfold included, incl. rewrite forallb_forall. split; intros H x hit; now apply mem_triple_In,H.
Qed.

Theorem validates_iff g : validate g = true <-> precise g (cfg_contains g).
Proof.
  destruct (terminates g) as [rows [good done]].
  unfold validate. rewrite done by lia. rewrite andb_true_iff,!included_iff. split.
  - intros [H K] p o l. rewrite <- (good p o l). split; [apply H|apply K].
  - intro claimed. split; intros [[p o] l] hit.
    + now apply good,claimed.
    + now apply claimed,good.
Qed.

Theorem least g fuel rows :
  saturate g fuel = Some rows -> check_polonius_closure g = true -> incl rows (cfg_contains g).
Proof.
  intros exact_rows closed [[p o] l] hit. apply (polonius_closure_sound g p o l closed).
  now apply (exact _ _ _ exact_rows).
Qed.

End LoanSaturation.
