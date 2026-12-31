(* SPDX-License-Identifier: Apache-2.0 *)
(* The [region solver](../toolchain/regions.py#RegionSolver) applies a kill
   on leaving its source. The [certificate rule](loan_semantics.v#polonius_flow)
   tests a kill on entering its destination. Split each point to preserve
   the distinction even at joins and on back edges. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
Require Import loan_semantics loan_saturation.
Import ListNotations LoanSemantics.

Module LoanExit.
Definition entry p := p+p.
Definition leave p := S (entry p).

Inductive flow (g : polonius_cfg) : point_id -> origin_id -> loan_id -> Prop :=
| issue p o l : issued_at g p o l -> flow g p o l
| subset p o k l : flow g p o l -> subset_at g p o k -> flow g p k l
| edge p q o l : flow g p o l -> cfg_edge g p q ->
    ~ loan_killed_at g p l -> origin_live_at g q o -> flow g q o l.

Definition first n := Build_cfg_node (entry (cn_point n)) INop [leave (cn_point n)].
Definition last n := Build_cfg_node (leave (cn_point n)) INop (map entry (cn_succs n)).
Definition nodes ns := flat_map (fun n => [first n; last n]) ns.
Definition lift (x : LoanSaturation.fact) := (entry (fst (fst x)), snd (fst x), snd x).

Definition expand g :=
  {| cfg_entry := entry (cfg_entry g); cfg_exits := map entry (cfg_exits g);
     cfg_nodes := nodes (cfg_nodes g);
     cfg_issues := map lift (cfg_issues g);
     cfg_subsets := map lift (cfg_subsets g);
     cfg_live := map (fun x => (entry (fst x),snd x)) (cfg_live g) ++
       flat_map (fun n => map (fun x => (leave (cn_point n),snd x)) (cfg_live g)) (cfg_nodes g);
     cfg_kills := map (fun x => (leave (fst x),snd x)) (cfg_kills g);
     cfg_contains := [] |}.

Ltac parity := unfold leave, entry, point_id in *; lia.

Lemma side t : exists p, t = entry p \/ t = leave p.
Proof.
  induction t as [|t [p [-> | ->]]]; [now exists 0; left|now exists p; right|].
  exists (S p). left. parity.
Qed.

Lemma lifted p o l rows : In (entry p,o,l) (map lift rows) <-> In (p,o,l) rows.
Proof.
  rewrite in_map_iff. split.
  - intros [[[q k] j] [eq hit]]. injection eq as E -> ->.
    replace p with q by parity. exact hit.
  - intro H. exists (p,o,l). now split.
Qed.

Lemma killed g p l : loan_killed_at (expand g) (leave p) l <-> loan_killed_at g p l.
Proof.
  unfold loan_killed_at. cbn [expand cfg_kills]. rewrite in_map_iff. split.
  - intros [[q j] [eq hit]]. injection eq as E ->. replace p with q by parity. exact hit.
  - intro H. exists (p,l). now split.
Qed.

Lemma live g p o : origin_live_at (expand g) (entry p) o <-> origin_live_at g p o.
Proof.
  unfold origin_live_at. cbn [expand cfg_live]. rewrite in_app_iff,in_map_iff,in_flat_map. split.
  - intros [[[q k] [eq hit]]|[n [_ through]]].
    + injection eq as E ->. replace p with q by parity. exact hit.
    + apply in_map_iff in through as [[q k] [eq _]]. injection eq as E _. parity.
  - intro H. left. exists (p,o). now split.
Qed.

Lemma find_split ns p :
  let old := find (fun n => Nat.eqb (cn_point n) p) ns in
  find (fun n => Nat.eqb (cn_point n) (entry p)) (nodes ns) = option_map first old /\
  find (fun n => Nat.eqb (cn_point n) (leave p)) (nodes ns) = option_map last old.
Proof.
  induction ns as [|n ns [IH K]]; [now split|].
  cbn [nodes flat_map app find first last cn_point].
  destruct (Nat.eqb (cn_point n) p) eqn:H.
  - apply Nat.eqb_eq in H. rewrite H, !Nat.eqb_refl.
    rewrite (proj2 (Nat.eqb_neq (entry p) (leave p))) by parity. now split.
  - apply Nat.eqb_neq in H.
    repeat match goal with
    | |- context[if ?a =? ?b then _ else _] => rewrite (proj2 (Nat.eqb_neq a b)) by parity
    end. now split.
Qed.

Lemma before g p t :
  cfg_edge (expand g) (entry p) t <->
  (exists n, find_cfg_node g p = Some n) /\ t = leave p.
Proof.
  unfold cfg_edge,find_cfg_node. cbn [expand cfg_nodes]. rewrite (proj1 (find_split _ _)).
  destruct (find (fun n => cn_point n =? p) (cfg_nodes g)) as [n|] eqn:E.
  - apply find_some in E as [_ H]. apply Nat.eqb_eq in H. split.
    + intros [x [eq hit]]. injection eq as <-. cbn [first cn_succs] in hit.
      rewrite H in hit. destruct hit as [<-|[]]. split; [now exists n|reflexivity].
    + intros [_ ->]. exists (first n). split; [reflexivity|]. cbn. now rewrite H; left.
  - split; [intros [n [H _]]|intros [[n H] _]]; discriminate.
Qed.

Lemma after g p t :
  cfg_edge (expand g) (leave p) t <-> exists q, t = entry q /\ cfg_edge g p q.
Proof.
  unfold cfg_edge,find_cfg_node. cbn [expand cfg_nodes]. rewrite (proj2 (find_split _ _)).
  destruct (find (fun n => cn_point n =? p) (cfg_nodes g)) as [n|].
  - split.
    + intros [x [eq hit]]. injection eq as <-. apply in_map_iff in hit as [q [<- hit]].
      exists q. split; [reflexivity|now exists n].
    + intros [q [-> [x [eq hit]]]]. injection eq as <-.
      exists (last n). split; [reflexivity|now apply in_map].
  - split; [intros [n [H _]]|intros [q [_ [n [H _]]]]]; discriminate.
Qed.

Lemma forward g p o l : flow g p o l -> polonius_flow (expand g) (entry p) o l.
Proof.
  induction 1 as [p o l issued|p o k l H IH row|p q o l H IH edge ok needed].
  - apply PFIssue. now apply lifted.
  - eapply PFSubset; [exact IH|now apply lifted].
  - destruct edge as [n [hit has]].
    eapply PFEdge with (pt1 := leave p).
    + eapply PFEdge; [exact IH|apply before; split; [now exists n|reflexivity]|now rewrite killed|].
      unfold origin_live_at. apply in_or_app. right. apply in_flat_map.
      exists n. apply find_some in hit as [inside eq]. apply Nat.eqb_eq in eq.
      split; [assumption|]. apply in_map_iff. exists (q,o). now rewrite eq.
    + apply after. exists q. split; [reflexivity|now exists n].
    + unfold loan_killed_at. intros bad. apply in_map_iff in bad as [[t j] [E _]].
      injection E as E _. parity.
    + now apply live.
Qed.

Lemma backward g t o l : polonius_flow (expand g) t o l ->
  forall p, (t = entry p -> flow g p o l) /\
            (t = leave p -> flow g p o l /\ ~ loan_killed_at g p l).
Proof.
  induction 1 as [t o l issued|t o k l H IH row|s t o l H IH step ok needed]; intro p.
  - split.
    + intros ->. apply issue. now apply lifted.
    + intros ->. apply in_map_iff in issued as [[[q k] j] [E _]]. injection E as E _ _. parity.
  - split.
    + intros ->. eapply subset; [exact (proj1 (IH p) eq_refl)|now apply lifted].
    + intros ->. apply in_map_iff in row as [[[q a] b] [E _]]. injection E as E _ _. parity.
  - destruct (side s) as [q [-> | ->]].
    + apply before in step as [_ ->]. split; [intro; parity|].
      intro eq. replace p with q by parity. split; [exact (proj1 (IH q) eq_refl)|now rewrite <- killed].
    + apply after in step as [r [-> path]]. split; [|intro; parity].
      intro eq. replace p with r by parity. destruct (proj2 (IH q) eq_refl) as [source safe].
      eapply edge; [exact source|exact path|exact safe|now apply live].
Qed.

Theorem correspondence g p o l : polonius_flow (expand g) (entry p) o l <-> flow g p o l.
Proof.
  split; [intro H; exact (proj1 (backward _ _ _ _ H p) eq_refl)|apply forward].
Qed.

(* Compare the solver's table only at the original points. Synthetic
   post-kill facts are internal to saturation. *)
Definition inputs rows := filter (fun x : LoanSaturation.fact => Nat.even (fst (fst x))) rows.
Definition validate g :=
  match LoanSaturation.saturate (expand g) (LoanSaturation.budget (expand g)) with
  | Some rows => let claim := map lift (cfg_contains g) in
      LoanSaturation.included claim (inputs rows) && LoanSaturation.included (inputs rows) claim
  | None => false
  end.

Lemma parity_test t : Nat.even t = true <-> exists p, t = entry p.
Proof.
  rewrite Nat.even_spec. unfold Nat.Even. split; intros [p E]; exists p; parity.
Qed.

Theorem validation g : validate g = true <-> forall p o l, In (p,o,l) (cfg_contains g) <-> flow g p o l.
Proof.
  destruct (LoanSaturation.terminates (expand g)) as [rows [good done]].
  unfold validate. rewrite done by lia. rewrite andb_true_iff,!LoanSaturation.included_iff.
  assert (real : forall p o l, In (entry p,o,l) (inputs rows) <-> flow g p o l).
  { intros p o l. unfold inputs. rewrite filter_In, (good (entry p) o l), correspondence.
    split; [now intros [H _]|intro H; split; [exact H|apply parity_test; now exists p]]. }
  split.
  - intros [H K] p o l. rewrite <- (real p o l), <- (lifted p o l (cfg_contains g)).
    split; intro h; [exact (H _ h)|exact (K _ h)].
  - intro table. split.
    + intros x hit. apply in_map_iff in hit as [[[p o] l] [<- row]].
      now apply real, table.
    + intros [[t o] l] hit. pose proof hit as even. apply filter_In in even as [_ even].
      apply parity_test in even as [p eq]. cbn in eq. subst t. now apply lifted,table,real.
Qed.

Definition decide g fuel p o l := LoanSaturation.decide (expand g) fuel (entry p,o,l).
Theorem decision g fuel p o l : LoanSaturation.budget (expand g) <= fuel ->
  (decide g fuel p o l = Some true <-> flow g p o l) /\
  (decide g fuel p o l = Some false <-> ~ flow g p o l).
Proof.
  intro H. unfold decide. rewrite <- correspondence. now apply LoanSaturation.decision.
Qed.
End LoanExit.

Module LoanExitAudit.
Definition correspondence : forall g p o l,
  polonius_flow (LoanExit.expand g) (p+p) o l <-> LoanExit.flow g p o l := LoanExit.correspondence.
Definition validation : forall g, LoanExit.validate g = true <->
  forall p o l, In (p,o,l) (cfg_contains g) <-> LoanExit.flow g p o l := LoanExit.validation.
Definition decision : forall g fuel p o l, LoanSaturation.budget (LoanExit.expand g) <= fuel ->
  (LoanSaturation.decide (LoanExit.expand g) fuel (p+p,o,l) = Some true <-> LoanExit.flow g p o l) /\
  (LoanSaturation.decide (LoanExit.expand g) fuel (p+p,o,l) = Some false <-> ~ LoanExit.flow g p o l) :=
  LoanExit.decision.
End LoanExitAudit.
