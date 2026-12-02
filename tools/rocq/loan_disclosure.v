(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia Sorting.Permutation Sorting.Sorted.
Require Import loan_restoration_interface.
Import ListNotations LoanRestorationInterface.

Module LoanDisclosure.

(* Complete cleanup runs the [restoration checker](loan_restoration_interface.v#check_script)
   from an empty closed set, once per listed handle. *)
Definition complete_cleanup (world : route) (public order : list nat) : Prop :=
  Permutation public order /\ check_script world public [] (map Close order) = true.

Fixpoint position (handle : nat) (order : list nat) : nat :=
  match order with
  | [] => 0
  | first :: rest =>
      if Nat.eq_dec handle first then 0 else S (position handle rest)
  end.

Definition edge := nat -> nat -> Prop.

Definition precedes (needs : edge) (public order : list nat) : Prop :=
  forall parent, In parent public -> forall child, needs child parent ->
    In child public /\ position child order < position parent order.

Fixpoint ready (needs : edge) (closed order : list nat) : Prop :=
  match order with
  | [] => True
  | first :: rest =>
      (forall child, needs child first -> In child closed) /\ ready needs (first :: closed) rest
  end.

Lemma contains_true items handle : contains items handle = true <-> In handle items.
Proof.
  unfold contains. rewrite existsb_exists. split.
  - intros (x & Hx & Heq). apply Nat.eqb_eq in Heq. now subst.
  - intros Hin. exists handle. now rewrite Nat.eqb_refl.
Qed.

Lemma replay_ready world public closed order :
  NoDup order -> incl order public -> (forall h, In h order -> ~ In h closed) ->
  (check_script world public closed (map Close order) = true <->
   ready (fun c p => In c (close_prerequisites world p)) closed order).
Proof.
  revert closed. induction order as [|first rest IH]; intros closed Hnodup Hpublic Hfresh.
  - cbn. tauto.
  - inversion Hnodup as [|? ? Hfirst Hrest]; subst.
    assert (Hpub : contains public first = true) by (apply contains_true, Hpublic; now left).
    assert (Hopen : contains closed first = false).
    { destruct (contains closed first) eqn:H; [|reflexivity].
      apply contains_true in H. exfalso. apply (Hfresh first); [now left | exact H]. }
    cbn [map check_script ready].
    unfold can_step. cbn [eligible required after].
    rewrite Hpub, Hopen. cbn [negb andb]. rewrite andb_true_iff, forallb_forall.
    rewrite IH.
    + split; intros [Hstep Hlater]; split; try assumption.
      * intros child Hin. apply contains_true, Hstep, Hin.
      * intros child Hin. apply contains_true, Hstep, Hin.
    + exact Hrest.
    + intros x Hx. apply Hpublic. now right.
    + intros x Hx [Heq | Hold].
      * subst. contradiction.
      * apply (Hfresh x); [now right | exact Hold].
Qed.

Lemma ready_positions needs closed order : NoDup order ->
  (ready needs closed order <->
   forall parent, In parent order -> forall child, needs child parent ->
     In child closed \/ (In child order /\ position child order < position parent order)).
Proof.
  revert closed. induction order as [|first rest IH]; intros closed Hdup.
  - cbn. tauto.
  - inversion Hdup as [|? ? Habs Hrest]; subst.
    cbn [ready]. rewrite IH by exact Hrest. split.
    + intros [Hfirst Htail] parent [Heq | Hin] child Hneed.
      * subst. left. now apply Hfirst.
      * assert (Hp : parent <> first) by (intros ->; contradiction).
        specialize (Htail parent Hin child Hneed).
        destruct Htail as [[Hsame | Hclosed] | [Hmember Hbefore]].
        -- subst child. right. split; [now left |].
           cbn [position]. destruct (Nat.eq_dec first first), (Nat.eq_dec parent first); lia.
        -- now left.
        -- right. split; [now right |].
           cbn [position]. destruct (Nat.eq_dec child first), (Nat.eq_dec parent first); lia.
    + intros Hall. split.
      * intros child Hneed.
        specialize (Hall first (or_introl eq_refl) child Hneed).
        destruct Hall as [Hclosed | [_ Hbefore]]; [exact Hclosed |].
        cbn [position] in Hbefore. destruct (Nat.eq_dec first first); lia.
      * intros parent Hparent child Hneed.
        specialize (Hall parent (or_intror Hparent) child Hneed).
        destruct Hall as [Hclosed | [Hmember Hbefore]]; [left; now right |].
        destruct (Nat.eq_dec child first) as [-> | Hchild]; [left; now left |].
        right. cbn [position] in Hbefore.
        destruct (Nat.eq_dec child first), (Nat.eq_dec parent first); try lia.
        split; [destruct Hmember; congruence | lia].
Qed.

Theorem complete_cleanup_exact world public order : NoDup public ->
  (complete_cleanup world public order <->
   Permutation public order /\ precedes (fun c p => In c (close_prerequisites world p)) public order).
Proof.
  intros Hpublic. unfold complete_cleanup. split; intros [Hperm Hcheck]; split; try assumption.
  - apply replay_ready in Hcheck.
    + pose proof (Permutation_NoDup Hperm Hpublic) as Horder.
      pose proof (proj1 (ready_positions _ _ _ Horder) Hcheck) as Hpositions.
      intros parent Hp child Hneed.
      specialize (Hpositions parent (Permutation_in parent Hperm Hp) child Hneed).
      destruct Hpositions as [Hnil | [Hc Hbefore]]; [contradiction |].
      split; [eapply Permutation_in; [apply Permutation_sym, Hperm | exact Hc] | exact Hbefore].
    + eapply Permutation_NoDup; eassumption.
    + intros x Hx. eapply Permutation_in; [apply Permutation_sym, Hperm | exact Hx].
    + intros x Hx. simpl. tauto.
  - apply replay_ready.
    + eapply Permutation_NoDup; eassumption.
    + intros x Hx. eapply Permutation_in; [apply Permutation_sym, Hperm | exact Hx].
    + intros x Hx. simpl. tauto.
    + apply (proj2 (ready_positions _ _ _ (Permutation_NoDup Hperm Hpublic))).
      intros parent Hp child Hneed. right.
      apply (Permutation_in parent (Permutation_sym Hperm)) in Hp.
      destruct (Hcheck parent Hp child Hneed) as [Hc Hbefore].
      split; [eapply Permutation_in; eassumption | exact Hbefore].
Qed.

Fixpoint insert_handle (rank : nat -> nat) (handle : nat) (order : list nat) : list nat :=
  match order with
  | [] => [handle]
  | first :: rest =>
      if rank handle <=? rank first then handle :: order else first :: insert_handle rank handle rest
  end.

Fixpoint sort_handles (rank : nat -> nat) (public : list nat) : list nat :=
  match public with
  | [] => []
  | first :: rest => insert_handle rank first (sort_handles rank rest)
  end.

Lemma insert_permutation rank handle order : Permutation (handle :: order) (insert_handle rank handle order).
Proof.
  induction order as [|first rest IH]; cbn [insert_handle]; [reflexivity |].
  destruct (rank handle <=? rank first); [reflexivity |].
  eapply perm_trans; [apply perm_swap | now apply perm_skip].
Qed.

Lemma sort_permutation rank public : Permutation public (sort_handles rank public).
Proof.
  induction public as [|first rest IH]; cbn [sort_handles]; [reflexivity |].
  eapply perm_trans; [now apply perm_skip, IH | apply insert_permutation].
Qed.

Definition rank_sorted rank := StronglySorted (fun x y : nat => rank x <= rank y).

Lemma insert_sorted rank handle order : rank_sorted rank order -> rank_sorted rank (insert_handle rank handle order).
Proof.
  intros Hsort. induction Hsort as [|first rest Hsort IH Hfloor]; cbn [insert_handle].
  - repeat constructor.
  - destruct (rank handle <=? rank first) eqn:Hcompare.
    + apply Nat.leb_le in Hcompare. constructor; [now constructor |].
      constructor; [exact Hcompare |].
      rewrite Forall_forall in Hfloor |- *. intros x Hin. specialize (Hfloor x Hin). lia.
    + apply Nat.leb_gt in Hcompare. constructor; [exact IH |].
      apply Forall_forall. intros x Hin.
      apply (Permutation_in x (Permutation_sym (insert_permutation rank handle rest))) in Hin.
      destruct Hin as [<- | Hin]; [lia |].
      rewrite Forall_forall in Hfloor. now apply Hfloor.
Qed.

Lemma sort_sorted rank public : rank_sorted rank (sort_handles rank public).
Proof.
  induction public; cbn [sort_handles]; [constructor | now apply insert_sorted].
Qed.

Lemma increasing_positions rank order : rank_sorted rank order ->
  forall child parent, In child order -> In parent order -> rank child < rank parent ->
    position child order < position parent order.
Proof.
  intros Hsort. induction Hsort as [|first rest Hsort IH Hfloor]; intros c p Hc Hp Hlt.
  - contradiction.
  - cbn [position]. destruct (Nat.eq_dec c first), (Nat.eq_dec p first); subst; try lia.
    + destruct Hc as [Heq | Hin]; [congruence |].
      rewrite Forall_forall in Hfloor. specialize (Hfloor c Hin). lia.
    + apply -> Nat.succ_lt_mono. apply IH; try assumption; destruct Hc, Hp; congruence.
Qed.

Section Disclosure.
Context {I Tag : Type}.
Variable feasible : I -> Prop.
Variable world : I -> route.
Variable tag : I -> Tag.

Definition tag_edge (label : Tag) (child parent : nat) : Prop :=
  exists i, feasible i /\ tag i = label /\ In child (close_prerequisites (world i) parent).

Definition tagged_cleanup (public : list nat) (order : Tag -> list nat) : Prop :=
  (forall label, Permutation public (order label)) /\
  forall i, feasible i -> complete_cleanup (world i) public (order (tag i)).

Theorem tagged_cleanup_exact public order : NoDup public ->
  (tagged_cleanup public order <->
   (forall label, Permutation public (order label)) /\
   forall label, precedes (tag_edge label) public (order label)).
Proof.
  intros Hdup. split; intros [Hperm Hsafe]; split; try assumption.
  - intros label parent Hp child (i & Hi & <- & Hneed).
    pose proof (proj1 (complete_cleanup_exact _ _ _ Hdup) (Hsafe i Hi)) as Hsafe_i.
    exact (proj2 Hsafe_i parent Hp child Hneed).
  - intros i Hi. apply complete_cleanup_exact; [exact Hdup |].
    split; [apply Hperm |].
    intros parent Hp child Hneed. apply Hsafe; [exact Hp |].
    exists i. auto.
Qed.

Definition ranked_tags (public : list nat) (rank : Tag -> nat -> nat) : Prop :=
  forall label parent, In parent public -> forall child, tag_edge label child parent ->
    In child public /\ rank label child < rank label parent.

Theorem ranked_tag_schedules_exact public : NoDup public ->
  ((exists order, tagged_cleanup public order) <-> exists rank, ranked_tags public rank).
Proof.
  intros Hdup. split.
  - intros [order Hsafe]. apply (proj1 (tagged_cleanup_exact _ _ Hdup)) in Hsafe as [_ Hbefore].
    exists (fun label h => position h (order label)). exact Hbefore.
  - intros [rank Hr]. exists (fun label => sort_handles (rank label) public).
    apply tagged_cleanup_exact; [exact Hdup |]. split; [intros; apply sort_permutation |].
    intros label parent Hp child Hedge.
    destruct (Hr label parent Hp child Hedge) as [Hc Hlt]. split; [exact Hc |].
    apply (increasing_positions _ _ (sort_sorted (rank label) public)); try assumption;
      apply (Permutation_in _ (sort_permutation (rank label) public)); assumption.
Qed.

End Disclosure.

Example missing_prerequisite_prevents_completion :
  check_script (nested_route 0 1) [0] [] [] = true /\
  ~ exists order, complete_cleanup (nested_route 0 1) [0] order.
Proof.
  split; [reflexivity |]. intros [order Hcomplete].
  assert (Hunique : NoDup [0]) by (constructor; [simpl; tauto | constructor]).
  destruct (proj1 (complete_cleanup_exact _ _ _ Hunique) Hcomplete) as [_ Hbefore].
  specialize (Hbefore 0 (or_introl eq_refl) 1 (or_introl eq_refl)) as [Hin _].
  cbn in Hin. lia.
Qed.

End LoanDisclosure.
