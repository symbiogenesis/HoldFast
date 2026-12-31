(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.

(* [Finite machines](../../docs/language/reference.md#finite-state-model-checking)
   after field and action resolution. Expressions here are total functions
   on the selected domain. A field has at most one right-hand side. *)
Module SourceMachine.

Definition state := list nat.
Record machine := program {
  reset : state;
  actions : list nat;
  guard : nat -> state -> bool;
  assignment : nat -> nat -> option (state -> nat)
}.

Definition value m s a i :=
  match assignment m a i with Some f => f s | None => nth i s 0 end.

Definition update m s a := map (value m s a) (seq 0 (length s)).

Definition enabled m s a := In a (actions m) /\ guard m a s = true.

Definition transition m s a t :=
  enabled m s a /\ length t = length s /\
  forall i, i < length s ->
    nth i t 0 = match assignment m a i with
                | Some rhs => rhs s
                | None => nth i s 0
                end.

Lemma fields m s a :
  length (update m s a) = length s /\
  forall i, i < length s -> nth i (update m s a) 0 = value m s a i.
Proof.
  unfold update. split; [now rewrite length_map, length_seq|].
  intros i bound. rewrite (nth_indep _ _ (value m s a 0)) by now rewrite length_map, length_seq.
  now rewrite map_nth, seq_nth by assumption.
Qed.

Theorem simultaneous m s a t :
  transition m s a t <-> enabled m s a /\ t = update m s a.
Proof.
  destruct (fields m s a) as [width at_index]. split.
  - intros [ok [len values]]. split; [assumption|].
    apply (nth_ext _ _ 0 0); [congruence|]. rewrite len. intros i bound.
    rewrite values, at_index by assumption. reflexivity.
  - intros [ok ->]. now split; [|split].
Qed.

Inductive reachable m : state -> Prop :=
| Initial : reachable m (reset m)
| Follow s a t : reachable m s -> transition m s a t -> reachable m t.

Definition outgoing m s := filter (fun a => guard m a s) (actions m).

Lemma enabled_iff m s a : In a (outgoing m s) <-> enabled m s a.
Proof. apply filter_In. Qed.

Definition edges m xs :=
  flat_map (fun s => map (fun a => (s,a,update m s a)) (outgoing m s)) xs.

Lemma edge m xs s a t :
  In (s,a,t) (edges m xs) <-> In s xs /\ transition m s a t.
Proof.
  unfold edges. rewrite in_flat_map, simultaneous. split.
  - intros [x [member pair]]. rewrite in_map_iff in pair.
    destruct pair as [b [eq ok]]. injection eq as -> -> <-.
    now rewrite enabled_iff in ok.
  - intros [member [ok ->]]. exists s. split; [assumption|].
    apply in_map_iff. exists a. split; [reflexivity|now apply enabled_iff].
Qed.

Definition grow m xs :=
  rev (nodup (list_eq_dec Nat.eq_dec) (rev (xs ++ map snd (edges m xs)))).

Lemma layer m xs t :
  In t (grow m xs) <-> In t xs \/ exists s a, In s xs /\ transition m s a t.
Proof.
  unfold grow. rewrite <- in_rev, nodup_In, <- in_rev, in_app_iff, in_map_iff. split.
  - intros [member|[[[s a] u] [<- found]]]; [now left|].
    right. exists s,a. now apply edge.
  - intros [member|(s & a & from & step)]; [now left|].
    right. exists (s,a,t). split; [reflexivity|]. now apply edge.
Qed.

Lemma extends_layer m xs : incl xs (grow m xs).
Proof. intros t old. apply layer. now left. Qed.

Definition sound m xs := forall s, In s xs -> reachable m s.

Lemma grows_sound m xs : sound m xs -> sound m (grow m xs).
Proof.
  intros valid t member. rewrite layer in member.
  destruct member as [old|(s & a & from & step)]; [now apply valid|].
  eapply Follow; [apply valid|]; eassumption.
Qed.

(* A final complete layer is required even when the state budget is
   exhausted. New states on that layer force an incomplete result. *)
Fixpoint saturate m fuel xs :=
  let ys := grow m xs in
  if length ys <=? length xs then Some xs
  else match fuel with
       | 0 => None
       | S rest => saturate m rest ys
       end.

Definition explore m fuel := saturate m fuel [reset m].
Definition finite m domain := forall s, reachable m s -> In s domain.

Lemma enough m domain fuel :
  finite m domain -> forall xs, sound m xs -> length domain <= length xs + fuel ->
  exists ys, saturate m fuel xs = Some ys.
Proof.
  intros bounded. induction fuel as [|fuel ih]; intros xs valid room; cbn [saturate];
    destruct (length (grow m xs) <=? length xs) eqn:full; try (now exists xs).
  - assert (covered : incl (grow m xs) domain).
    { intros t member. apply bounded. now apply (grows_sound _ _ valid). }
    assert (short : length (grow m xs) <= length domain).
    { apply NoDup_incl_length; [apply NoDup_rev, NoDup_nodup|exact covered]. }
    apply Nat.leb_gt in full. lia.
  - apply ih; [now apply grows_sound|]. apply Nat.leb_gt in full.
    eapply Nat.le_trans; [exact room|]. rewrite Nat.add_succ_r, <- Nat.add_succ_l.
    now apply Nat.add_le_mono_r.
Qed.

Theorem termination m domain :
  finite m domain -> exists xs, explore m (length domain) = Some xs.
Proof.
  intro bounded. apply (enough _ _ _ bounded); [|cbn; lia].
  intros s [<-|[]]. constructor.
Qed.

Lemma stable m fuel xs ys :
  NoDup xs -> In (reset m) xs -> sound m xs -> saturate m fuel xs = Some ys ->
  NoDup ys /\ In (reset m) ys /\ sound m ys /\ incl (grow m ys) ys.
Proof.
  revert xs. induction fuel as [|fuel ih]; intros xs unique initial valid; cbn [saturate];
    destruct (length (grow m xs) <=? length xs) eqn:full.
  - injection 1 as <-. repeat (split; [assumption|]).
    apply NoDup_length_incl; [assumption|now apply Nat.leb_le|apply extends_layer].
  - discriminate.
  - injection 1 as <-. repeat (split; [assumption|]).
    apply NoDup_length_incl; [assumption|now apply Nat.leb_le|apply extends_layer].
  - apply ih; [apply NoDup_rev, NoDup_nodup|now apply extends_layer|now apply grows_sound].
Qed.

Theorem exact_states m fuel xs :
  explore m fuel = Some xs -> NoDup xs /\ forall s, In s xs <-> reachable m s.
Proof.
  intro done. destruct (stable m fuel [reset m] xs) as [uniq [init [valid closed]]].
  - constructor; [easy|constructor].
  - now left.
  - intros s [<-|[]]. constructor.
  - exact done.
  - split; [assumption|]. intro s. split; [apply valid|]. induction 1; [assumption|].
    apply closed, layer. right. now exists s,a.
Qed.

Theorem exact_edges m fuel xs :
  explore m fuel = Some xs ->
  forall s a t, In (s,a,t) (edges m xs) <-> reachable m s /\ transition m s a t.
Proof.
  intros done s a t. now rewrite edge, (proj2 (exact_states _ _ _ done)).
Qed.

Definition safe m (invariant : state -> bool) (always : state -> state -> bool) :=
  always (reset m) (reset m) = true /\
  (forall s, reachable m s -> invariant s = true) /\
  (forall s a t, reachable m s -> transition m s a t -> always s t = true).

Definition check m xs invariant (always : state -> state -> bool) :=
  always (reset m) (reset m) && forallb invariant xs &&
  forallb (fun e => always (fst (fst e)) (snd e)) (edges m xs).

Theorem safety m fuel xs invariant always :
  explore m fuel = Some xs ->
  (check m xs invariant always = true <-> safe m invariant always).
Proof.
  intro done. unfold check, safe. rewrite !andb_true_iff, !forallb_forall.
  pose proof (proj2 (exact_states _ _ _ done)) as states.
  pose proof (exact_edges _ _ _ done) as graph.
  split.
  - intros [[init all] pairs]. split; [exact init|]. split.
    + intros s reached. apply all. now apply states.
    + intros s a t reached step. apply (pairs (s,a,t)). now apply graph.
  - intros [init [all pairs]]. split; [split|].
    + exact init.
    + intros s found. apply all. now apply states.
    + intros [[s a] t] found. rewrite graph in found. exact (pairs s a t (proj1 found) (proj2 found)).
Qed.

Definition covered m xs :=
  forallb (fun a => existsb (fun s => guard m a s) xs) (actions m).

Theorem coverage m fuel xs :
  explore m fuel = Some xs ->
  (covered m xs = true <->
    forall a, In a (actions m) -> exists s, reachable m s /\ enabled m s a).
Proof.
  intro done. unfold covered. rewrite forallb_forall.
  pose proof (proj2 (exact_states _ _ _ done)) as states. split.
  - intros all a declared. specialize (all _ declared). rewrite existsb_exists in all.
    destruct all as [s [seen ok]]. exists s. rewrite <- states. now split; [|split].
  - intros all a declared. destruct (all a declared) as [s [reached [_ ok]]].
    apply existsb_exists. exists s. now rewrite states.
Qed.

Definition match_reached m (matches : state -> bool) :=
  exists s, reachable m s /\ matches s = true.

Lemma matches_iff m fuel xs matches :
  explore m fuel = Some xs -> (existsb matches xs = true <-> match_reached m matches).
Proof.
  intro done. rewrite existsb_exists. unfold match_reached.
  pose proof (proj2 (exact_states _ _ _ done)) as states. split;
    intros [s [seen ok]]; exists s; [rewrite <- states|rewrite states]; now split.
Qed.

Definition active m s := existsb (fun a => guard m a s) (actions m).

Lemma active_iff m s : active m s = true <-> exists a t, transition m s a t.
Proof.
  unfold active. rewrite existsb_exists. split.
  - intros [a ok]. exists a,(update m s a). now apply simultaneous.
  - intros (a & t & ok & _). now exists a.
Qed.

Definition deadlock_free m xs matches :=
  existsb matches xs && forallb (fun s => negb (matches s) || active m s) xs.

Theorem deadlocks m fuel xs matches :
  explore m fuel = Some xs ->
  (deadlock_free m xs matches = true <->
    match_reached m matches /\
    forall s, reachable m s -> matches s = true -> exists a t, transition m s a t).
Proof.
  intro done. unfold deadlock_free.
  rewrite andb_true_iff, (matches_iff _ _ _ _ done), forallb_forall.
  pose proof (proj2 (exact_states _ _ _ done)) as states. split; intros [witness all];
    split; [assumption| |assumption|].
  - intros s reached yes. specialize (all s (proj2 (states _) reached)).
    rewrite yes in all. now apply active_iff.
  - intros s found. destruct (matches s) eqn:test; [|reflexivity].
    cbn. apply active_iff, all; [now apply states|assumption].
Qed.

End SourceMachine.
