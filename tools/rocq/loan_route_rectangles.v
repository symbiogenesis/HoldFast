(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.

Module LoanRouteRectangles.

Section RectangleCover.

Context {Route Grade : Type} (spend : Route -> Grade).

Definition rectangle : Type := (Route -> Prop) * (Grade -> Prop).

Definition contains (r : rectangle) (route : Route) (grade : Grade) : Prop :=
  fst r route /\ snd r grade.

Definition sound_rectangle (r : rectangle) : Prop :=
  forall route grade, contains r route grade -> grade = spend route.

Lemma rectangle_contains_at_most_one
    (spend_injective : forall x y, spend x = spend y -> x = y) r x y :
  sound_rectangle r ->
  contains r x (spend x) -> contains r y (spend y) -> x = y.
Proof.
  intros sound [includes_x _] [_ includes_spend_y].
  symmetry. apply spend_injective.
  apply sound. now split.
Qed.

Theorem exact_rectangle_cover_lower_bound
    (spend_injective : forall x y, spend x = spend y -> x = y) routes rectangles :
  NoDup routes ->
  Forall sound_rectangle rectangles ->
  (forall route, In route routes ->
    exists r, In r rectangles /\ contains r route (spend route)) ->
  length routes <= length rectangles.
Proof.
  revert rectangles.
  induction routes as [| route remaining IH]; intros rectangles unique sound cover.
  - simpl. lia.
  - inversion unique as [| found rest fresh unique_remaining]; subst.
    destruct (cover route (or_introl eq_refl)) as [picked [picked_in picked_covers]].
    apply in_split in picked_in as [before [after ->]].
    rewrite Forall_forall in sound.
    assert (picked_sound : sound_rectangle picked).
    { apply sound, in_app_iff. right. now left. }
    assert (deletion_sound : Forall sound_rectangle (before ++ after)).
    { apply Forall_forall. intros r member.
      apply sound. apply in_app_iff in member as [in_before | in_after].
      - apply in_app_iff. now left.
      - apply in_app_iff. right. now right. }
    assert (deletion_covers : forall other, In other remaining ->
      exists r, In r (before ++ after) /\ contains r other (spend other)).
    { intros other other_in.
      destruct (cover other (or_intror other_in)) as [r [member r_covers]].
      exists r. split; [| exact r_covers].
      apply in_app_iff in member as [in_before | in_picked_or_after].
      - apply in_app_iff. now left.
      - destruct in_picked_or_after as [same | in_after].
        + subst r. exfalso. apply fresh.
          pose proof (rectangle_contains_at_most_one spend_injective picked route other
            picked_sound picked_covers r_covers) as same_route.
          now rewrite same_route.
        + apply in_app_iff. now right. }
    specialize (IH _ unique_remaining deletion_sound deletion_covers).
    rewrite length_app in IH |- *.
    simpl. lia.
Qed.

Definition singleton_rectangle (route : Route) : rectangle :=
  (eq route, eq (spend route)).

Lemma singleton_rectangle_sound route : sound_rectangle (singleton_rectangle route).
Proof.
  intros other grade [same_route same_grade].
  cbn in same_route, same_grade. now subst.
Qed.

Lemma singleton_rectangles_cover routes route :
  In route routes ->
  exists r, In r (map singleton_rectangle routes) /\ contains r route (spend route).
Proof.
  intro member. exists (singleton_rectangle route).
  split; [now apply in_map | split; reflexivity].
Qed.

End RectangleCover.

Definition lane_credit (right : bool) : nat * nat :=
  if right then (0, 1) else (1, 0).

Definition spend_mask (route : list bool) : list (nat * nat) :=
  map lane_credit route.

Lemma spend_mask_injective x y : spend_mask x = spend_mask y -> x = y.
Proof.
  revert y.
  induction x as [| x xs IH]; destruct y as [| y ys]; intro equal;
    try discriminate; [reflexivity |].
  assert (heads : lane_credit x = lane_credit y) by now inversion equal.
  assert (tails : spend_mask xs = spend_mask ys) by now inversion equal.
  assert (bits : x = y) by (destruct x, y; discriminate || reflexivity).
  subst y. now rewrite (IH ys tails).
Qed.

Definition lane_closed (spent : nat * nat) (right : bool) : Prop :=
  let next := lane_credit (negb right) in
  fst spent + fst next = 1 /\ snd spent + snd next = 1.

Lemma lane_closed_exact spent right :
  lane_closed spent right <-> spent = lane_credit right.
Proof.
  destruct spent as [left_used right_used], right;
    unfold lane_closed, lane_credit; simpl; split.
  all: try solve [intros [left_count right_count]; f_equal; lia].
  all: intros equal; inversion equal; subst; split; reflexivity.
Qed.

Lemma route_closed_exact route spent :
  Forall2 lane_closed spent route <-> spent = spend_mask route.
Proof.
  split.
  - intro closed.
    induction closed as [| used lane spent route head tail IH].
    + reflexivity.
    + simpl. now rewrite (proj1 (lane_closed_exact used lane) head), IH.
  - intros ->.
    induction route as [| lane route IH].
    + constructor.
    + constructor; [apply lane_closed_exact; reflexivity | exact IH].
Qed.

Fixpoint route_masks (width : nat) : list (list bool) :=
  match width with
  | 0 => [[]]
  | S remaining =>
      map (cons false) (route_masks remaining) ++ map (cons true) (route_masks remaining)
  end.

Lemma prepend_preserves_unique (lane : bool) routes :
  NoDup routes -> NoDup (map (cons lane) routes).
Proof.
  intro unique. induction unique as [| route routes fresh unique IH].
  - constructor.
  - simpl. constructor; [| exact IH].
    intro duplicate. apply in_map_iff in duplicate as [other [equal other_in]].
    apply fresh. now inversion equal; subst.
Qed.

Lemma route_masks_unique width : NoDup (route_masks width).
Proof.
  induction width as [| width IH]; simpl.
  - constructor; [simpl; tauto | constructor].
  - apply NoDup_app; try (now apply prepend_preserves_unique).
    intros route in_left in_right.
    apply in_map_iff in in_left as [left [<- _]].
    apply in_map_iff in in_right as [right [different _]].
    discriminate.
Qed.

Lemma route_masks_iff_width width route :
  In route (route_masks width) <-> length route = width.
Proof.
  split.
  - revert route. induction width as [| width IH]; intros route member.
    + destruct member as [<- | []]. reflexivity.
    + cbn [route_masks] in member.
      apply in_app_iff in member as [member | member];
        apply in_map_iff in member as [tail [<- present]];
        simpl; now rewrite (IH tail present).
  - intros <-.
    induction route as [| lane route IH]; simpl.
    + now left.
    + apply in_app_iff. destruct lane.
      * right. now apply in_map.
      * left. now apply in_map.
Qed.

Lemma route_masks_length width : length (route_masks width) = 2 ^ width.
Proof.
  induction width as [| width IH]; [reflexivity |].
  cbn [route_masks]. rewrite length_app, !length_map, IH, Nat.pow_succ_r'. lia.
Qed.

Definition complementary_rectangle_sound r : Prop :=
  forall route spent, contains r route spent -> Forall2 lane_closed spent route.

Lemma complementary_rectangle_sound_iff r :
  complementary_rectangle_sound r <-> sound_rectangle spend_mask r.
Proof.
  split; intros sound route spent includes.
  - apply route_closed_exact. now apply sound.
  - apply route_closed_exact. now apply sound.
Qed.

Theorem complementary_lane_rectangle_lower_bound width rectangles :
  Forall complementary_rectangle_sound rectangles ->
  (forall route, length route = width ->
    exists r, In r rectangles /\ contains r route (spend_mask route)) ->
  2 ^ width <= length rectangles.
Proof.
  intros sound cover.
  rewrite <- route_masks_length.
  apply (exact_rectangle_cover_lower_bound spend_mask spend_mask_injective).
  - apply route_masks_unique.
  - rewrite Forall_forall in sound |- *.
    intros r member. apply complementary_rectangle_sound_iff. now apply sound.
  - intros route member. apply cover. now apply route_masks_iff_width.
Qed.

Theorem complementary_lane_rectangle_bound_attained width :
  exists rectangles,
    length rectangles = 2 ^ width /\
    Forall complementary_rectangle_sound rectangles /\
    forall route, length route = width ->
      exists r, In r rectangles /\ contains r route (spend_mask route).
Proof.
  exists (map (singleton_rectangle spend_mask) (route_masks width)).
  split; [rewrite length_map; apply route_masks_length |].
  split.
  - apply Forall_forall. intros r member.
    apply in_map_iff in member as [route [<- _]].
    apply complementary_rectangle_sound_iff, singleton_rectangle_sound.
  - intros route sized. apply singleton_rectangles_cover. now apply route_masks_iff_width.
Qed.

End LoanRouteRectangles.
