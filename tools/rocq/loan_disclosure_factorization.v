(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia Sorting.Permutation.
Require Import loan_restoration_interface loan_disclosure.
Import ListNotations LoanRestorationInterface LoanDisclosure.

Module LoanDisclosureFactorization.

Section MinimalLabels.
Context {Choice Tag : Type}.
Variable equal_tag : forall a b : Tag, {a = b} + {a <> b}.
Variable live : Choice -> Prop.
Variable world : Choice -> route.
Variable public : list nat.

Definition sound_labels (emit : Choice -> Tag) (script : Tag -> list nat) : Prop :=
  forall c, live c -> complete_cleanup (world c) public (script (emit c)).

Definition covers (labels : list Tag) (emit : Choice -> Tag) : Prop :=
  forall c, live c -> In (emit c) labels.

Definition shared_script (emit : Choice -> Tag) (a b : Tag) (order : list nat) : Prop :=
  forall c, live c -> emit c = a \/ emit c = b -> complete_cleanup (world c) public order.

Theorem minimum_alphabet_separates emit labels original a b :
  covers labels emit -> sound_labels emit original ->
  (forall labels' emit' script', covers labels' emit' -> sound_labels emit' script' ->
    length labels <= length labels') ->
  In a labels -> In b labels -> a <> b -> ~ exists order, shared_script emit a b order.
Proof.
  intros Hcover Hsound Hminimum Ha Hb Hdiff (order & Hshared).
  set (merged := fun c => if equal_tag (emit c) b then a else emit c).
  set (dispatch := fun t => if equal_tag t a then order else original t).
  assert (Hcover' : covers (remove equal_tag b labels) merged).
  { intros c Hc. unfold merged. destruct (equal_tag (emit c) b);
      apply in_in_remove; try congruence; auto. }
  assert (Hsound' : sound_labels merged dispatch).
  { intros c Hc. unfold merged, dispatch. destruct (equal_tag (emit c) b) as [Hb' | Hkeep].
    - destruct (equal_tag a a); [apply Hshared; auto | contradiction].
    - destruct (equal_tag (emit c) a); [apply Hshared; auto | now apply Hsound]. }
  specialize (Hminimum _ _ _ Hcover' Hsound').
  pose proof (remove_length_lt equal_tag labels b Hb). lia.
Qed.
End MinimalLabels.

Lemma filter_positions (keep : nat -> bool) order c p :
  keep c = true -> keep p = true -> position c order < position p order ->
  position c (filter keep order) < position p (filter keep order).
Proof.
  intros Hc Hp. induction order as [|a tail IH]; [cbn; lia |].
  cbn [filter]. destruct (keep a) eqn:Hkeep.
  - cbn [position]. destruct (Nat.eq_dec c a), (Nat.eq_dec p a); lia.
  - cbn [position]. destruct (Nat.eq_dec c a), (Nat.eq_dec p a); try congruence.
    intros H. apply IH. lia.
Qed.

Section IndependentProduct.
Context {Site Choice Tag Tuple Code : Type}.
Variable equal_site : forall a b : Site, {a = b} + {a <> b}.
Variable equal_tag : forall a b : Tag, {a = b} + {a <> b}.
Variable sites : list Site.
Variable local_public : Site -> list nat.
Variable local_live : Site -> Choice -> Prop.
Variable local_world : Site -> Choice -> route.
Variable local_tag : Site -> Choice -> Tag.
Variable component : Tuple -> Site -> Tag.
Variable encode : Tuple -> Code.

Definition public := flat_map local_public sites.

(* Each local route contributes dependencies only for its own public parents.
   Uniqueness of the combined inventory enforces disjoint component handles. *)
Definition joint_world (choices : Site -> Choice) : route :=
  {| close_prerequisites := fun p => flat_map (fun s =>
       if contains (local_public s) p then close_prerequisites (local_world s (choices s)) p else []) sites;
     access_blockers := fun _ => [] |}.

Definition realizes (tuple : Tuple) (choices : Site -> Choice) : Prop :=
  forall s, In s sites -> local_live s (choices s) /\ local_tag s (choices s) = component tuple s.

Hypothesis global_unique : NoDup public.
Hypothesis local_unique : forall s, In s sites -> NoDup (local_public s).
Hypothesis local_closed : forall s c, In s sites -> local_live s c -> forall p, In p (local_public s) ->
  incl (close_prerequisites (local_world s c) p) (local_public s).

Definition project (s : Site) (order : list nat) := filter (contains (local_public s)) order.

Theorem project_joint_cleanup choices order s :
  In s sites -> local_live s (choices s) -> complete_cleanup (joint_world choices) public order ->
  complete_cleanup (local_world s (choices s)) (local_public s) (project s order).
Proof.
  intros Hs Hlive Hjoint.
  destruct (proj1 (complete_cleanup_exact _ _ _ global_unique) Hjoint) as [Hperm Hprecedes].
  assert (Hsub : incl (local_public s) public).
  { intros x Hx. unfold public. apply in_flat_map. now exists s. }
  apply complete_cleanup_exact; [now apply local_unique |]. split.
  - apply NoDup_Permutation; [now apply local_unique | |].
    + apply NoDup_filter. exact (Permutation_NoDup Hperm global_unique).
    + intros x. unfold project. rewrite filter_In, contains_true.
      split; [intros Hx; split; [apply (Permutation_in x Hperm), Hsub |]; exact Hx | tauto].
  - intros p Hp c Hneed. pose proof (local_closed _ _ Hs Hlive _ Hp _ Hneed) as Hc.
    assert (Hcombined : In c (close_prerequisites (joint_world choices) p)).
    { cbn [joint_world close_prerequisites]. apply in_flat_map. exists s. split; [exact Hs |].
      apply contains_true in Hp. now rewrite Hp. }
    specialize (Hprecedes p (Hsub _ Hp) c Hcombined) as [_ Hearlier].
    split; [exact Hc |]. apply filter_positions; [now apply contains_true | now apply contains_true | exact Hearlier].
Qed.

Definition sound_postencoding (script : Code -> list nat) : Prop :=
  forall tuple choices, realizes tuple choices ->
    complete_cleanup (joint_world choices) public (script (encode tuple)).

Lemma expose_one_coordinate script tuple choices s c :
  sound_postencoding script -> realizes tuple choices -> In s sites ->
  local_live s c -> local_tag s c = component tuple s ->
  complete_cleanup (local_world s c) (local_public s) (project s (script (encode tuple))).
Proof.
  intros Hsound Hreal Hs Hlive Htag.
  set (updated := fun at_site => if equal_site at_site s then c else choices at_site).
  assert (Hupdated : realizes tuple updated).
  { intros i Hi. unfold updated. destruct (equal_site i s) as [-> | Hne]; [auto | now apply Hreal]. }
  assert (Hat : updated s = c) by (unfold updated; destruct (equal_site s s); congruence).
  pose proof (Hsound tuple updated Hupdated) as Hjoint.
  rewrite <- Hat. apply project_joint_cleanup; [exact Hs | now rewrite Hat | exact Hjoint].
Qed.

Theorem postencoding_injective_on_realizable_tuples script :
  sound_postencoding script ->
  (forall s a b, In s sites -> a <> b -> (exists c, local_live s c /\ local_tag s c = a) ->
    (exists c, local_live s c /\ local_tag s c = b) ->
    ~ exists order, shared_script (local_live s) (local_world s) (local_public s) (local_tag s) a b order) ->
  (forall x y, (forall s, In s sites -> component x s = component y s) -> x = y) ->
  forall x y, (exists xs, realizes x xs) -> (exists ys, realizes y ys) -> encode x = encode y -> x = y.
Proof.
  intros Hsound Hseparate Htuple x y (xs & Hx) (ys & Hy) Hsame. apply Htuple.
  intros s Hs. destruct (equal_tag (component x s) (component y s)) as [Heq | Hdiff]; [exact Heq |].
  exfalso. apply (Hseparate s _ _ Hs Hdiff); [exists (xs s); now apply Hx | exists (ys s); now apply Hy |].
  exists (project s (script (encode x))). intros c Hlive [Hcx | Hcy].
  - now apply (expose_one_coordinate script x xs).
  - rewrite Hsame. now apply (expose_one_coordinate script y ys).
Qed.

End IndependentProduct.
End LoanDisclosureFactorization.
