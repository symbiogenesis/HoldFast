(* SPDX-License-Identifier: Apache-2.0 *)
(* A reference procedure for [finite arithmetic obligations](../../PLAN.md#q25tf).
   All coordinates have inclusive mathematical bounds. Infeasible assumptions
   and empty intervals are allowed. The proof enumerates values rather than
   machine encodings. No claim about practical search cost follows. *)
From Stdlib Require Import List ZArith Bool Lia.
Require Import source_width.
Import ListNotations Width.
Open Scope Z_scope.

Module WidthDecision.

Definition interval (a b : Z) :=
  map (fun i => a + Z.of_nat i) (seq 0 (Z.to_nat (b - a + 1))).

Lemma interval_exact : forall a b x, In x (interval a b) <-> a <= x <= b.
Proof.
  intros. unfold interval. rewrite in_map_iff. split.
  - intros [i [E H]]. apply in_seq in H. lia.
  - intro H. exists (Z.to_nat (x - a)). rewrite in_seq. lia.
Qed.

Definition domain c := filter (fits (kind c)) (interval (lower c) (upper c)).

Lemma domain_exact : forall c x, In x (domain c) <-> legal c x.
Proof. intros. unfold domain, legal. rewrite filter_In, interval_exact. tauto. Qed.

Fixpoint rows (g : list column) : list (list Z) :=
  match g with
  | [] => [[]]
  | c :: rest => flat_map (fun x => map (cons x) (rows rest)) (domain c)
  end.

Theorem exhaustive : forall g r, In r (rows g) <-> valuation g r.
Proof.
  induction g as [|c g IH]; intro r; unfold valuation in *; cbn [rows].
  - split.
    + intros [E|F]; [subst; constructor|contradiction].
    + intro H. inversion H; subst. left. reflexivity.
  - rewrite in_flat_map. split.
    + intros [x [A B]]. apply domain_exact in A. apply in_map_iff in B.
      destruct B as [tail [E C]]. subst. constructor; [exact A|apply IH; exact C].
    + intro H. inversion H; subst. eexists. split; [apply domain_exact; eassumption|].
      apply in_map. apply IH. assumption.
Qed.

Fixpoint admissible (g : list column) (r : list Z) :=
  match g, r with
  | [], [] => true
  | c :: rest, x :: tail =>
      (lower c <=? x) && (x <=? upper c) && fits (kind c) x && admissible rest tail
  | _, _ => false
  end.

Lemma admissible_exact : forall g r, admissible g r = true <-> valuation g r.
Proof.
  induction g as [|c g IH]; intros [|x r]; unfold valuation in *; cbn [admissible];
    try (split; intro H; [discriminate|inversion H]).
  - split; [constructor|reflexivity].
  - rewrite !andb_true_iff, !Z.leb_le, IH. split.
    + intros [A B]. constructor; assumption.
    + intro H. inversion H; subst. auto.
Qed.

Definition yes (answer : option bool) :=
  match answer with Some true => true | _ => false end.

Lemma yes_exact : forall a, yes a = true <-> a = Some true.
Proof. intros [[]|]; simpl; intuition congruence. Qed.

Definition passes {g} (p : formula g) r := yes (direct p r).
Definition fails {g} (p : formula g) r := negb (yes (compiled p r)).

Lemma passes_exact : forall g (p : formula g) r, passes p r = true <-> means p r true.
Proof. intros. unfold passes. rewrite yes_exact, direct_exact. reflexivity. Qed.

Lemma fails_exact : forall g (p : formula g) r, fails p r = true <-> ~ means p r true.
Proof.
  intros. unfold fails. rewrite <- preserves_reflects. destruct (compiled p r) as [[]|];
    simpl; intuition congruence.
Qed.

(* A total proof contains the exhaustive trace. Its generator may propose rows
   in any order. The replay tests coverage and proves each row directly from
   the original typed expression. A witness needs no domain enumeration. *)
Inductive proposal := Cover (trace : list (list Z)) | Witness (r : list Z).

Definition member (r : list Z) rs := if in_dec (list_eq_dec Z.eq_dec) r rs then true else false.

Definition replay {g} (p : formula g) evidence :=
  match evidence with
  | Cover trace =>
      forallb (fun r => member r trace) (rows g) && forallb (passes p) trace
  | Witness r => admissible g r && negb (passes p r)
  end.

Definition certifies {g} (p : formula g) evidence : Prop :=
  match evidence with Cover _ => valid p | Witness r => counter p r end.

Lemma membership : forall r rs, member r rs = true <-> In r rs.
Proof. intros. unfold member. destruct (in_dec _ _ _); intuition congruence. Qed.

Theorem witness_exact : forall g (p : formula g) r,
  replay p (Witness r) = true <-> counter p r.
Proof.
  intros. unfold counter. cbn [replay]. rewrite andb_true_iff, admissible_exact, <- passes_exact.
  destruct (passes p r); simpl; intuition congruence.
Qed.

Theorem replay_sound : forall g (p : formula g) e,
  replay p e = true -> certifies p e.
Proof.
  intros g p [trace|r]; [|apply witness_exact].
  cbn [replay certifies]. rewrite andb_true_iff, !forallb_forall.
  intros [A B] r H. apply passes_exact. apply B. apply membership.
  apply A. apply exhaustive. exact H.
Qed.

Theorem proof_exact : forall g (p : formula g), replay p (Cover (rows g)) = true <-> valid p.
Proof.
  intros g p. split; [apply (replay_sound g p (Cover (rows g)))|].
  intro V. cbn [replay]. rewrite andb_true_iff, !forallb_forall.
  split; intros r H.
  - apply membership. exact H.
  - apply passes_exact. apply V. apply exhaustive. exact H.
Qed.

Definition decide {g} (p : formula g) :=
  match find (fails p) (rows g) with
  | Some r => Witness r
  | None => Cover (rows g)
  end.

Theorem checks : forall g (p : formula g), replay p (decide p) = true.
Proof.
  intros g p. unfold decide. destruct (find (fails p) (rows g)) eqn:E.
  - apply find_some in E. destruct E as [A B]. apply witness_exact. split.
    + apply exhaustive. exact A.
    + apply fails_exact. exact B.
  - apply proof_exact. intros r H. apply exhaustive in H.
    pose proof (find_none _ _ E r H) as F. unfold fails in F.
    rewrite compile_exact, negb_false_iff, yes_exact in F. apply direct_exact. exact F.
Qed.

Theorem correct : forall g (p : formula g), certifies p (decide p).
Proof. intros. apply replay_sound. apply checks. Qed.

Theorem exact_decision : forall g (p : formula g),
  decide p = Cover (rows g) <-> valid p.
Proof.
  intros g p. split.
  - intro H. pose proof (correct g p) as E. rewrite H in E. exact E.
  - intro V. unfold decide. destruct (find (fails p) (rows g)) eqn:E; [|reflexivity].
    apply find_some in E. destruct E as [A B]. apply exhaustive in A.
    apply fails_exact in B. contradiction (B (V l A)).
Qed.


Theorem refutes : forall g (p : formula g),
  ~ valid p <-> exists r, decide p = Witness r /\ counter p r.
Proof.
  intros. split.
  - intro N. pose proof (correct g p) as C. destruct (decide p).
    + exact (False_rect _ (N C)).
    + exists r. split; [reflexivity|exact C].
  - intros [r [_ [A B]]] V. exact (B (V r A)).
Qed.

(* The producer may arbitrarily rewrite either context or formula. The
   checker takes only the reported evidence and the original obligation. *)
Theorem preprocessing : forall g (p : formula g) h (q : formula h),
  replay p (decide q) = true -> certifies p (decide q).
Proof. intros. apply replay_sound. assumption. Qed.

Definition linear_valid {g} (p : condition g) := forall r, valuation g r -> interpreted p r.

Lemma bridge : forall g (p : condition g), valid (render p) <-> linear_valid p.
Proof.
  intros. split; intros V r H; apply (proj1 (linear_exact g p r H)); apply V; exact H.
Qed.

Theorem decide_linear : forall g (p : condition g),
  decide (render p) = Cover (rows g) <-> linear_valid p.
Proof. intros. rewrite exact_decision. apply bridge. Qed.

Theorem replay_linear : forall g (p : condition g) evidence,
  replay (render p) evidence = true ->
  match evidence with
  | Cover _ => linear_valid p
  | Witness r => valuation g r /\ ~ interpreted p r
  end.
Proof.
  intros g p e H. apply replay_sound in H.
  destruct e.
  - apply bridge. exact H.
  - destruct H as [V N]. split; [exact V|]. rewrite <- (proj1 (linear_exact g p r V)). exact N.
Qed.

(* This fuel counts attempted valuations only. The complete reference
   decision above always terminates. Fuel exhaustion yields no certificate. *)
Fixpoint scan {g} (p : formula g) (rs : list (list Z)) (fuel : nat) : option proposal :=
  match rs with
  | [] => Some (Cover (rows g))
  | r :: tail =>
      match fuel with
      | O => None
      | S k => if fails p r then Some (Witness r) else scan p tail k
      end
  end.

Definition answer {g} (p : formula g) fuel := scan p (rows g) fuel.

Lemma scan_spec : forall g (p : formula g) rs fuel,
  let result := match find (fails p) rs with
                | Some r => Witness r | None => Cover (rows g)
                end in
  scan p rs fuel = Some result \/
    (scan p rs fuel = None /\ (fuel < length rs)%nat).
Proof.
  intros g p. induction rs as [|r rs IH]; intros [|fuel]; cbn [scan find length]; auto.
  - right; split; [reflexivity|lia].
  - destruct (fails p r); [left; reflexivity|].
    specialize (IH fuel). destruct IH as [E|[A B]]; [left; exact E|].
    right; split; [exact A|lia].
Qed.

Theorem definitive : forall g (p : formula g) fuel e,
  answer p fuel = Some e -> e = decide p /\ replay p e = true.
Proof.
  intros g p fuel e H. unfold answer in H.
  assert (E : e = decide p) by
    (unfold decide; destruct (scan_spec g p (rows g) fuel) as [E|[A B]]; congruence).
  subst. split; [reflexivity|apply checks].
Qed.

Theorem sufficient : forall g (p : formula g) fuel,
  (length (rows g) <= fuel)%nat -> answer p fuel = Some (decide p).
Proof.
  intros g p fuel H. unfold answer, decide.
  destruct (scan_spec g p (rows g) fuel) as [E|[A B]]; [exact E|lia].
Qed.

End WidthDecision.
