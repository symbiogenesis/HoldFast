(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia Sorting.Permutation.
Require Import loan_restoration_interface loan_disclosure.
Import ListNotations LoanRestorationInterface LoanDisclosure.

Module LoanDisclosureObstruction.

Definition common_cleanup (worlds : list route) (public order : list nat) : Prop :=
  Permutation public order /\ forall w, In w worlds -> complete_cleanup w public order.

Definition blocks (worlds : list route) (remaining : list nat) (parent : nat) : Prop :=
  exists w, In w worlds /\ exists child, In child remaining /\ In child (close_prerequisites w parent).

Definition blocked (worlds : list route) (remaining : list nat) (parent : nat) : bool :=
  existsb (fun w => existsb (contains remaining) (close_prerequisites w parent)) worlds.

Lemma blocked_spec worlds remaining parent :
  blocked worlds remaining parent = true <-> blocks worlds remaining parent.
Proof.
  unfold blocked, blocks. rewrite existsb_exists. split.
  - intros (w & Hw & H). apply existsb_exists in H as (c & Hedge & Hc).
    apply contains_true in Hc. now exists w; split; [|exists c].
  - intros (w & Hw & c & Hc & Hneeds). exists w. split; [exact Hw |].
    apply existsb_exists. exists c. split; [exact Hneeds | now apply contains_true].
Qed.

Lemma collect_blockers worlds remaining targets :
  (forall p, In p targets -> blocks worlds remaining p) ->
  exists witnesses, length witnesses = length targets /\ incl witnesses worlds /\
    forall p, In p targets -> blocks witnesses remaining p.
Proof.
  induction targets as [|p ps IH]; intros Hall.
  - exists []. split; [reflexivity |]. split.
    + intros w [].
    + intros p [].
  - destruct (Hall p (or_introl eq_refl)) as (w & Hw & c & Hc & Hneed).
    destruct IH as (ws & Hlen & Hincl & Hblock); [intros; apply Hall; now right |].
    exists (w :: ws). split; [cbn; lia |]. split.
    + intros x [<- | Hx]; [exact Hw | now apply Hincl].
    + intros x [<- | Hx].
      * exists w. split; [now left | now exists c].
      * destruct (Hblock x Hx) as (w' & Hw' & c' & Hc' & Hneed').
        exists w'. split; [now right | now exists c'].
Qed.

Lemma minimum_member (rank : nat -> nat) items : items <> [] ->
  exists x, In x items /\ forall y, In y items -> rank x <= rank y.
Proof.
  induction items as [|a tail IH]; intros Hne; [contradiction |].
  destruct tail as [|b bs].
  - exists a. split; [now left |]. intros y [<- | []]. lia.
  - destruct IH as (m & Hm & Hmin); [discriminate |].
    destruct (rank a <=? rank m) eqn:Hcmp.
    + apply Nat.leb_le in Hcmp. exists a. split; [now left |].
      intros y [<- | Hy]; [lia |]. specialize (Hmin y Hy). lia.
    + apply Nat.leb_gt in Hcmp. exists m. split; [now right |].
      intros y [<- | Hy]; [lia | now apply Hmin].
Qed.

Lemma stalled_refutes worlds public remaining : NoDup public -> incl remaining public ->
  remaining <> [] -> (forall p, In p remaining -> blocks worlds remaining p) ->
  ~ exists order, common_cleanup worlds public order.
Proof.
  intros Hdup Hincl Hnonempty Hblocked (order & _ & Hsafe).
  destruct (minimum_member (fun h => position h order) remaining Hnonempty) as (p & Hp & Hmin).
  destruct (Hblocked p Hp) as (w & Hw & c & Hc & Hedge).
  pose proof (proj1 (complete_cleanup_exact _ _ _ Hdup) (Hsafe w Hw)) as [_ Hearlier].
  specialize (Hearlier p (Hincl p Hp) c Hedge) as [_ Hlt].
  specialize (Hmin c Hc). lia.
Qed.

Section Peeling.

Variable worlds : list route.
Variable public : list nat.
Hypothesis unique_inventory : NoDup public.
Hypothesis public_prerequisites : forall w, In w worlds -> forall p, In p public ->
  incl (close_prerequisites w p) public.

Lemma peel_or_obstruction fuel remaining closed : length remaining <= fuel ->
  incl remaining public -> (forall c, In c public -> In c closed \/ In c remaining) ->
  (exists order, Permutation remaining order /\
    forall w, In w worlds -> ready (fun c p => In c (close_prerequisites w p)) closed order) \/
  (exists witnesses, incl witnesses worlds /\ length witnesses <= length remaining /\
    ~ exists order, common_cleanup witnesses public order).
Proof.
  revert remaining closed. induction fuel as [|fuel IH]; intros remaining closed Hfuel Hincl Hcovered.
  all: destruct remaining as [|first rest]; try (left; exists []; split; [reflexivity | intros; exact I]).
  - cbn in Hfuel. lia.
  - set (remaining := first :: rest) in *.
    destruct (existsb (fun p => negb (blocked worlds remaining p)) remaining) eqn:Hsource.
    + apply existsb_exists in Hsource as (p & Hp & Hfree). apply negb_true_iff in Hfree.
      destruct (in_split _ _ Hp) as (prefix & suffix & Hsplit).
      set (others := prefix ++ suffix).
      assert (Hperm : Permutation remaining (p :: others)).
      { rewrite Hsplit. apply Permutation_sym, Permutation_middle. }
      assert (Hsize : length remaining = S (length others)) by (apply (Permutation_length Hperm)).
      assert (Hsub : incl others public).
      { intros c Hc. apply Hincl. apply (Permutation_in c (Permutation_sym Hperm)). now right. }
      destruct (IH others (p :: closed)) as [(ord & Hord & Hready) | (ws & Hws & Hlen & Hbad)].
      * lia.
      * exact Hsub.
      * intros c Hc. destruct (Hcovered c Hc) as [Hclosed | Hremaining]; [left; now right |].
        apply (Permutation_in c Hperm) in Hremaining as [<- | Hother]; [left; now left | now right].
      * left. exists (p :: ord). split; [eapply perm_trans; [exact Hperm | now apply perm_skip] |].
        intros w Hw. split; [| now apply Hready].
        intros c Hneed.
        destruct (Hcovered c (public_prerequisites w Hw p (Hincl p Hp) c Hneed)) as [Hc | Hc];
          [exact Hc |].
        assert (Hblocked : blocked worlds remaining p = true).
        { apply blocked_spec. exists w. split; [exact Hw | now exists c]. }
        congruence.
      * right. exists ws. split; [exact Hws |]. split; [lia | exact Hbad].
    + assert (Hall : forall p, In p remaining -> blocks worlds remaining p).
      { intros p Hp. apply blocked_spec. destruct (blocked worlds remaining p) eqn:H; [reflexivity |].
        assert (Hsome : existsb (fun p => negb (blocked worlds remaining p)) remaining = true).
        { apply existsb_exists. exists p. now rewrite H. } congruence. }
      destruct (collect_blockers worlds remaining remaining Hall) as (ws & Hsize & Hsub & Hblock).
      right. exists ws. split; [exact Hsub |]. split; [lia |].
      apply (stalled_refutes ws public remaining); [exact unique_inventory | exact Hincl | discriminate | exact Hblock].
Qed.

Theorem bounded_cleanup_obstruction :
  (~ exists order, common_cleanup worlds public order) ->
  exists witnesses, incl witnesses worlds /\ length witnesses <= length public /\
    ~ exists order, common_cleanup witnesses public order.
Proof.
  intros Hno. destruct (peel_or_obstruction (length public) public []) as
    [(ord & Hp & Hready) | Hobstruction]; try (solve [apply incl_refl | intros; now right | lia]).
  - exfalso. apply Hno. exists ord. split; [exact Hp |].
    intros w Hw. split; [exact Hp |]. apply replay_ready.
    + exact (Permutation_NoDup Hp unique_inventory).
    + intros x Hx. now apply (Permutation_in x (Permutation_sym Hp)).
    + intros x Hx. simpl. tauto.
    + now apply Hready.
  - exact Hobstruction.
Qed.

End Peeling.

Definition step01 := nested_route 1 0.
Definition step12 := nested_route 2 1.
Definition step20 := nested_route 0 2.

Definition pair_replay (left right : route) (order : list nat) : bool :=
  check_script (summarize {| first_route := left; other_routes := [right] |})
    [0; 1; 2] [] (map Close order).

Example three_cycle_pairs_replay :
  pair_replay step01 step12 [0; 1; 2] = true /\
  pair_replay step12 step20 [1; 2; 0] = true /\
  pair_replay step20 step01 [2; 0; 1] = true.
Proof. repeat split; reflexivity. Qed.

Example three_cycle_has_no_common_cleanup :
  ~ exists order, common_cleanup [step01; step12; step20] [0; 1; 2] order.
Proof.
  eapply stalled_refutes with (remaining := [0; 1; 2]).
  - repeat constructor; cbn; intuition congruence.
  - apply incl_refl.
  - discriminate.
  - intros p [<- | [<- | [<- | []]]].
    + exists step20. split; [now right; right; left |]. exists 2. cbn. auto.
    + exists step01. split; [now left |]. exists 0. cbn. auto.
    + exists step12. split; [now right; left |]. exists 1. cbn. auto.
Qed.

End LoanDisclosureObstruction.
