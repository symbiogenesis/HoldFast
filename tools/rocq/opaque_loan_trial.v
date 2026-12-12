(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool micromega.Lia.
Import ListNotations.

(* Opaque loan interface trial formalization for Q25fg.
   Models fixed-ABI handle inventories, backing owners, private routes,
   public outcome tags, independent-origin summaries, joint route summaries,
   forwarding composition, aliased actuals, and downward-closed maximal subsets. *)
Module OpaqueLoanTrial.

Definition HandleId := nat.
Definition OwnerId := nat.
Definition OutcomeTag := nat.

Record Route := {
  route_outcome : OutcomeTag;
  route_close_prereqs : HandleId -> list HandleId;
  route_backing_handles : OwnerId -> list HandleId;
  route_handle_events : HandleId -> nat;
}.

Record OriginSummary := {
  os_public_handles : list HandleId;
  os_close_prereqs : HandleId -> list HandleId;
  os_possible_origin : OwnerId -> HandleId -> bool;
  os_required_origin : OwnerId -> HandleId -> bool;
  os_handle_max_events : HandleId -> nat;
}.

Record JointSummary := {
  js_public_handles : list HandleId;
  js_routes : list Route;
}.

Definition contains (items : list HandleId) (h : HandleId) : bool :=
  existsb (Nat.eqb h) items.

Lemma contains_true_iff : forall items h,
  contains items h = true <-> In h items.
Proof.
  intros items h. unfold contains.
  rewrite existsb_exists. split.
  - intros [x [Hin Heq]]. apply Nat.eqb_eq in Heq. subst. exact Hin.
  - intros Hin. exists h. split; [exact Hin | apply Nat.eqb_refl].
Qed.

Definition eligible (public closed : list HandleId) (h : HandleId) : bool :=
  contains public h && negb (contains closed h).

Definition can_close_prereqs
    (prereqs : HandleId -> list HandleId)
    (public closed : list HandleId)
    (h : HandleId) : bool :=
  eligible public closed h && forallb (contains closed) (prereqs h).

Fixpoint check_close_script
    (prereqs : HandleId -> list HandleId)
    (public closed script : list HandleId) : bool :=
  match script with
  | [] => true
  | h :: rest =>
      can_close_prereqs prereqs public closed h &&
      check_close_script prereqs public (h :: closed) rest
  end.

Definition check_close_script_route
    (r : Route) (public closed script : list HandleId) : bool :=
  check_close_script (route_close_prereqs r) public closed script.

Definition js_routes_for_tag (js : JointSummary) (tag : OutcomeTag) : list Route :=
  filter (fun r => Nat.eqb (route_outcome r) tag) (js_routes js).

Definition joint_close_prereqs (rs : list Route) (h : HandleId) : list HandleId :=
  nodup Nat.eq_dec (flat_map (fun r => route_close_prereqs r h) rs).

Definition check_close_script_joint
    (js : JointSummary) (tag : OutcomeTag)
    (public closed script : list HandleId) : bool :=
  match js_routes_for_tag js tag with
  | [] => false
  | routes => check_close_script (joint_close_prereqs routes) public closed script
  end.

Definition origin_summary_of
    (public : list HandleId) (rs : list Route) : OriginSummary :=
  {| os_public_handles := public;
     os_close_prereqs := joint_close_prereqs rs;
     os_possible_origin := fun o h =>
       existsb (fun r => contains (route_backing_handles r o) h) rs;
     os_required_origin := fun o h =>
       match rs with
       | [] => false
       | routes => forallb (fun r => contains (route_backing_handles r o) h) routes
       end;
     os_handle_max_events := fun h =>
       fold_right Nat.max 0 (map (fun r => route_handle_events r h) rs) |}.

Lemma required_origin_iff : forall public rs o h,
  os_required_origin (origin_summary_of public rs) o h = true <->
  rs <> [] /\ forall r, In r rs -> In h (route_backing_handles r o).
Proof.
  intros public [|r rest] o h.
  - split; [discriminate | intros [Hne _]; contradiction].
  - cbn [os_required_origin origin_summary_of]. rewrite forallb_forall. split.
    + intros Hall. split; [discriminate|].
      intros route Hin. apply contains_true_iff. exact (Hall route Hin).
    + intros [_ Hall] route Hin. apply contains_true_iff. exact (Hall route Hin).
Qed.

Definition check_close_script_origin
    (os : OriginSummary) (public closed script : list HandleId) : bool :=
  check_close_script (os_close_prereqs os) public closed script.

Lemma joint_close_prereqs_in : forall rs h p,
  In p (joint_close_prereqs rs h) <->
  exists r, In r rs /\ In p (route_close_prereqs r h).
Proof.
  intros rs h p. unfold joint_close_prereqs.
  now rewrite nodup_In, in_flat_map.
Qed.

Lemma joint_prereqs_forallb : forall rs closed h,
  forallb (contains closed) (joint_close_prereqs rs h) = true <->
  forall r, In r rs -> forallb (contains closed) (route_close_prereqs r h) = true.
Proof.
  intros rs closed h.
  rewrite forallb_forall. split.
  - intros Hall r Hr. apply forallb_forall. intros p Hp.
    apply Hall, joint_close_prereqs_in. exists r. split; assumption.
  - intros Hall p Hp. apply joint_close_prereqs_in in Hp as [r [Hr Hp]].
    specialize (Hall r Hr). rewrite forallb_forall in Hall.
    exact (Hall p Hp).
Qed.

Lemma can_close_joint_exact : forall rs public closed h,
  rs <> [] ->
  (can_close_prereqs (joint_close_prereqs rs) public closed h = true <->
   forall r, In r rs -> can_close_prereqs (route_close_prereqs r) public closed h = true).
Proof.
  intros rs public closed h Hne.
  unfold can_close_prereqs. rewrite andb_true_iff, joint_prereqs_forallb.
  split.
  - intros [Helig Hall] r Hr. apply andb_true_iff. split; [exact Helig | exact (Hall r Hr)].
  - intros Hall. split.
    + destruct rs as [|r0 rest]; [contradiction |].
      assert (Hr0 : In r0 (r0 :: rest)) by (left; reflexivity).
      specialize (Hall r0 Hr0). apply andb_true_iff in Hall as [Helig _]. exact Helig.
    + intros r Hr. specialize (Hall r Hr).
      apply andb_true_iff in Hall as [_ Hreq]. exact Hreq.
Qed.

Lemma check_script_joint_list_exact : forall rs public closed script,
  rs <> [] ->
  (check_close_script (joint_close_prereqs rs) public closed script = true <->
   forall r, In r rs -> check_close_script_route r public closed script = true).
Proof.
  intros rs public closed script Hne. revert closed.
  induction script as [|h rest IH]; intros closed.
  - cbn. split; reflexivity.
  - cbn [check_close_script]. unfold check_close_script_route in *.
    cbn [check_close_script].
    rewrite andb_true_iff, can_close_joint_exact by exact Hne.
    rewrite IH. split.
    + intros [Hhead Htail] r Hr. apply andb_true_iff.
      split; [exact (Hhead r Hr) | exact (Htail r Hr)].
    + intros Hall. split; intros r Hr;
        specialize (Hall r Hr); apply andb_true_iff in Hall as [Hhead Htail]; assumption.
Qed.

Theorem safe_close_order_accepted_all_routes :
  forall js tag public closed script,
    check_close_script_joint js tag public closed script = true <->
    js_routes_for_tag js tag <> [] /\
    forall r, In r (js_routes_for_tag js tag) ->
      check_close_script_route r public closed script = true.
Proof.
  intros js tag public closed script. unfold check_close_script_joint.
  destruct (js_routes_for_tag js tag) as [|r rest].
  - split; [discriminate | intros [Hne _]; contradiction].
  - rewrite check_script_joint_list_exact by discriminate.
    split; [intros Hall; split; [discriminate | exact Hall] | intros [_ Hall]; exact Hall].
Qed.

Theorem unsafe_close_order_refused :
  forall js tag public closed script r,
    In r (js_routes_for_tag js tag) ->
    check_close_script_route r public closed script = false ->
    check_close_script_joint js tag public closed script = false.
Proof.
  intros js tag public closed script r Hin Hfalse.
  destruct (check_close_script_joint js tag public closed script) eqn:Hres; [|reflexivity].
  apply safe_close_order_accepted_all_routes in Hres as [_ Hall].
  rewrite (Hall r Hin) in Hfalse. discriminate.
Qed.

(* Per-backing source-event bounds *)

Definition backing_handles_in
    (public : list HandleId) (r : Route) (o : OwnerId) : list HandleId :=
  filter (fun h => contains (route_backing_handles r o) h) (nodup Nat.eq_dec public).

Fixpoint sum_handle_events (events : HandleId -> nat) (hs : list HandleId) : nat :=
  match hs with
  | [] => 0
  | h :: rest => events h + sum_handle_events events rest
  end.

Definition route_backing_events
    (public : list HandleId) (r : Route) (o : OwnerId) : nat :=
  sum_handle_events (route_handle_events r) (backing_handles_in public r o).

Definition max_backing_events (js : JointSummary) (o : OwnerId) : nat :=
  fold_right Nat.max 0
    (map (fun r => route_backing_events (js_public_handles js) r o) (js_routes js)).

Definition origin_max_backing_events (os : OriginSummary) (o : OwnerId) : nat :=
  sum_handle_events
    (fun h => if os_possible_origin os o h then os_handle_max_events os h else 0)
    (nodup Nat.eq_dec (os_public_handles os)).

Lemma fold_right_max_ge : forall (A : Type) (f : A -> nat) rs r,
  In r rs -> f r <= fold_right Nat.max 0 (map f rs).
Proof.
  intros A f rs r Hin. induction rs as [|x xs IH].
  - contradiction.
  - simpl in *. destruct Hin as [-> | Hin].
    + apply Nat.le_max_l.
    + specialize (IH Hin). eapply Nat.le_trans; [exact IH | apply Nat.le_max_r].
Qed.

Lemma route_backing_events_le_max : forall js r o,
  In r (js_routes js) ->
  route_backing_events (js_public_handles js) r o <= max_backing_events js o.
Proof.
  intros js r o Hin. unfold max_backing_events.
  exact (fold_right_max_ge Route
           (fun r0 => route_backing_events (js_public_handles js) r0 o)
           (js_routes js) r Hin).
Qed.

(* Forwarding composition through a second opaque call *)

Definition max_outcome (rs : list Route) : nat :=
  fold_right Nat.max 0 (map route_outcome rs).

Definition compose_backing_handles (r1 r2 : Route) (o : OwnerId) : list HandleId :=
  nodup Nat.eq_dec (flat_map (route_backing_handles r2) (route_backing_handles r1 o)).

Definition compose_route (stride : nat) (r1 r2 : Route) : Route :=
  {| route_outcome := route_outcome r1 * stride + route_outcome r2;
     route_close_prereqs := route_close_prereqs r2;
     route_backing_handles := compose_backing_handles r1 r2;
     route_handle_events := route_handle_events r2 |}.

Definition compose_opaque_summaries (first second : JointSummary) : JointSummary :=
  let stride := S (max_outcome (js_routes second)) in
  {| js_public_handles := js_public_handles second;
     js_routes :=
       flat_map (fun r1 => map (compose_route stride r1) (js_routes second))
         (js_routes first) |}.

Lemma compose_opaque_in : forall first second r1 r2,
  let stride := S (max_outcome (js_routes second)) in
  In r1 (js_routes first) ->
  In r2 (js_routes second) ->
  In (compose_route stride r1 r2) (js_routes (compose_opaque_summaries first second)).
Proof.
  intros first second r1 r2 stride H1 H2.
  simpl. apply in_flat_map. exists r1. split; [exact H1 |].
  apply in_map. exact H2.
Qed.

Theorem forwarded_opaque_composition_sound :
  forall first second,
    let composed := compose_opaque_summaries first second in
    let stride := S (max_outcome (js_routes second)) in
    (forall r1 r2 o h2,
       In h2 (route_backing_handles (compose_route stride r1 r2) o) <->
       exists h1, In h1 (route_backing_handles r1 o) /\ In h2 (route_backing_handles r2 h1)) /\
    (forall r1 r2 o,
       In r1 (js_routes first) ->
       In r2 (js_routes second) ->
       route_backing_events (js_public_handles composed) (compose_route stride r1 r2) o <=
       max_backing_events composed o) /\
    (forall r1 r2 closed script,
       In r1 (js_routes first) ->
       In r2 (js_routes second) ->
       check_close_script_joint composed (route_outcome r1 * stride + route_outcome r2)
         (js_public_handles composed) closed script = true ->
       check_close_script_route r2 (js_public_handles composed) closed script = true).
Proof.
  intros first second composed stride. split; [|split].
  - intros r1 r2 o h2. simpl. unfold compose_backing_handles.
    now rewrite nodup_In, in_flat_map.
  - intros r1 r2 o H1 H2.
    apply route_backing_events_le_max.
    apply compose_opaque_in; assumption.
  - intros r1 r2 closed script H1 H2 Hcheck.
    assert (Hin : In (compose_route stride r1 r2)
                     (js_routes_for_tag composed (route_outcome r1 * stride + route_outcome r2))).
    { unfold js_routes_for_tag. apply filter_In. split.
      - apply compose_opaque_in; assumption.
      - simpl. apply Nat.eqb_refl. }
    apply safe_close_order_accepted_all_routes in Hcheck as [_ Hall].
    exact (Hall _ Hin).
Qed.

(* Coincident / aliased shared actuals *)

Definition alias_route_owners
    (alias : OwnerId -> OwnerId) (owners : list OwnerId) (r : Route) : Route :=
  {| route_outcome := route_outcome r;
     route_close_prereqs := route_close_prereqs r;
     route_backing_handles := fun actual =>
       nodup Nat.eq_dec
         (flat_map
            (fun formal =>
               if Nat.eqb (alias formal) actual then route_backing_handles r formal else [])
            owners);
     route_handle_events := route_handle_events r |}.

Definition alias_owners
    (alias : OwnerId -> OwnerId) (owners : list OwnerId) (js : JointSummary) : JointSummary :=
  {| js_public_handles := js_public_handles js;
     js_routes := map (alias_route_owners alias owners) (js_routes js) |}.

Lemma sum_handle_events_app : forall f xs ys,
  sum_handle_events f (xs ++ ys) = sum_handle_events f xs + sum_handle_events f ys.
Proof.
  intros f xs ys. induction xs as [|x xs IH]; simpl; lia.
Qed.

Lemma NoDup_app_remove : forall (A : Type) (l1 l2 : list A) (a : A),
  NoDup (l1 ++ a :: l2) -> NoDup (l1 ++ l2) /\ ~ In a (l1 ++ l2).
Proof.
  intros A l1 l2 a. induction l1 as [|x xs IH]; intros Hnd; simpl in *.
  - inversion Hnd; subst; split; assumption.
  - inversion Hnd as [|? ? Hnx Hxs]; subst.
    destruct (IH Hxs) as [Hnd' Hnot]. split.
    + constructor; [|exact Hnd'].
      intros Hinx. apply Hnx. apply in_app_or in Hinx as [Hin1 | Hin2].
      * apply in_or_app. left. exact Hin1.
      * apply in_or_app. right. right. exact Hin2.
    + intros [<- | Hina].
      * apply Hnx. apply in_or_app. right. left. reflexivity.
      * exact (Hnot Hina).
Qed.

Lemma sum_handle_events_incl_le : forall f l1 l2,
  NoDup l1 ->
  NoDup l2 ->
  (forall x, In x l1 -> In x l2) ->
  sum_handle_events f l1 <= sum_handle_events f l2.
Proof.
  intros f l1. induction l1 as [|a l1' IH]; intros l2 Hnd1 Hnd2 Hincl.
  - simpl. lia.
  - inversion Hnd1 as [|? ? Hnot Hnd1']; subst.
    assert (Ha : In a l2) by (apply Hincl; left; reflexivity).
    destruct (in_split a l2 Ha) as [prefix [suffix ->]].
    pose proof (NoDup_app_remove _ prefix suffix a Hnd2) as [Hnd2' Hnot2].
    assert (Hincl' : forall x, In x l1' -> In x (prefix ++ suffix)).
    { intros x Hx.
      assert (Hx2 : In x (prefix ++ a :: suffix)) by (apply Hincl; right; exact Hx).
      apply in_app_or in Hx2 as [Hp | [<- | Hs]].
      - apply in_or_app. left. exact Hp.
      - contradiction.
      - apply in_or_app. right. exact Hs. }
    specialize (IH (prefix ++ suffix) Hnd1' Hnd2' Hincl').
    simpl. rewrite !sum_handle_events_app in *. simpl in *. lia.
Qed.

(* Swapped-route & private-branch fixtures inside OpaqueLoanTrial *)

Definition swapped_close_route (tag p c : nat) : Route :=
  {| route_outcome := tag;
     route_close_prereqs := fun h => if Nat.eqb h p then [c] else [];
     route_backing_handles := fun o =>
       if Nat.eqb o 0 then [p] else if Nat.eqb o 1 then [c] else [];
     route_handle_events := fun _ => 1 |}.

Definition swapped_pair_untagged : list Route :=
  [swapped_close_route 0 1 0; swapped_close_route 0 0 1].

Definition swapped_pair_tagged : list Route :=
  [swapped_close_route 0 1 0; swapped_close_route 1 0 1].

Example unknown_outcome_refused :
  let js := {| js_public_handles := [0; 1]; js_routes := swapped_pair_tagged |} in
  check_close_script_joint js 0 [0; 1] [] [] = true /\
  check_close_script_joint js 99 [0; 1] [] [] = false /\
  check_close_script_joint js 99 [0; 1] [] [0; 1] = false.
Proof. repeat split; reflexivity. Qed.

Theorem swapped_routes_require_outcome_tag :
  (forall h rest,
     check_close_script_origin
       (origin_summary_of [0; 1] swapped_pair_untagged) [0; 1] [] (h :: rest) = false /\
     check_close_script_joint
       {| js_public_handles := [0; 1]; js_routes := swapped_pair_untagged |} 0 [0; 1] [] (h :: rest) = false) /\
  (check_close_script_joint
     {| js_public_handles := [0; 1]; js_routes := swapped_pair_tagged |} 0 [0; 1] [] [0; 1] = true /\
   check_close_script_joint
     {| js_public_handles := [0; 1]; js_routes := swapped_pair_tagged |} 1 [0; 1] [] [1; 0] = true).
Proof.
  split.
  - intros [|[|h]] rest; split; reflexivity.
  - split; reflexivity.
Qed.

Definition route_with_backings (b0 b1 : list HandleId) : Route :=
  {| route_outcome := 0;
     route_close_prereqs := fun _ => [];
     route_backing_handles := fun o =>
       if Nat.eqb o 0 then b0 else if Nat.eqb o 1 then b1 else [];
     route_handle_events := fun _ => 1 |}.

Definition baseline_swapped_routes : list Route :=
  [route_with_backings [0] [1]; route_with_backings [1] [0]].

Definition branch_aliased_routes : list Route :=
  [route_with_backings [0] [1]; route_with_backings [1] [0]; route_with_backings [0; 1] []].

Theorem aliased_actuals_merge_backing_events :
  (forall alias owners r actual h,
     In h (route_backing_handles (alias_route_owners alias owners r) actual) <->
     exists formal, In formal owners /\ alias formal = actual /\ In h (route_backing_handles r formal)) /\
  (forall alias owners js r formal,
     In formal owners ->
     In r (js_routes js) ->
     route_backing_events (js_public_handles js) r formal <=
     route_backing_events (js_public_handles js) (alias_route_owners alias owners r) (alias formal) /\
     route_backing_events (js_public_handles js) (alias_route_owners alias owners r) (alias formal) <=
     max_backing_events (alias_owners alias owners js) (alias formal)) /\
  (max_backing_events
     {| js_public_handles := [0; 1]; js_routes := baseline_swapped_routes |} 0 = 1 /\
   max_backing_events
     (alias_owners (fun _ => 0) [0; 1]
        {| js_public_handles := [0; 1]; js_routes := baseline_swapped_routes |}) 0 = 2).
Proof.
  split; [|split].
  - intros alias owners r actual h. simpl.
    rewrite nodup_In, in_flat_map. split.
    + intros [formal [Hformal Hin]].
      destruct (Nat.eqb (alias formal) actual) eqn:Heq; [|contradiction].
      apply Nat.eqb_eq in Heq. exists formal. repeat split; assumption.
    + intros [formal [Hformal [Heq Hin]]].
      exists formal. split; [exact Hformal |].
      rewrite Heq, Nat.eqb_refl. exact Hin.
  - intros alias owners js r formal Hformal Hr. split.
    + unfold route_backing_events, backing_handles_in. simpl.
      apply sum_handle_events_incl_le.
      * apply NoDup_filter, NoDup_nodup.
      * apply NoDup_filter, NoDup_nodup.
      * intros h Hh. rewrite filter_In in *. destruct Hh as [Hpub Hmem].
        split; [exact Hpub |].
        apply contains_true_iff in Hmem. apply contains_true_iff.
        simpl. rewrite nodup_In, in_flat_map.
        exists formal. split; [exact Hformal |].
        rewrite Nat.eqb_refl. exact Hmem.
    + exact (route_backing_events_le_max
               (alias_owners alias owners js)
               (alias_route_owners alias owners r)
               (alias formal)
               (in_map _ _ _ Hr)).
  - split; reflexivity.
Qed.

Theorem private_branch_preserves_origins_violates_joint_bound :
  (forall o h,
     os_possible_origin (origin_summary_of [0; 1] baseline_swapped_routes) o h =
     os_possible_origin (origin_summary_of [0; 1] branch_aliased_routes) o h /\
     os_required_origin (origin_summary_of [0; 1] baseline_swapped_routes) o h =
     os_required_origin (origin_summary_of [0; 1] branch_aliased_routes) o h) /\
  (forall h,
     os_close_prereqs (origin_summary_of [0; 1] baseline_swapped_routes) h =
     os_close_prereqs (origin_summary_of [0; 1] branch_aliased_routes) h /\
     os_handle_max_events (origin_summary_of [0; 1] baseline_swapped_routes) h =
     os_handle_max_events (origin_summary_of [0; 1] branch_aliased_routes) h) /\
  max_backing_events {| js_public_handles := [0; 1]; js_routes := baseline_swapped_routes |} 0 <= 1 /\
  1 < max_backing_events {| js_public_handles := [0; 1]; js_routes := branch_aliased_routes |} 0.
Proof.
  split; [|split; [|split]].
  - intros [|[|o]] [|[|h]]; split; reflexivity.
  - intros [|[|h]]; split; reflexivity.
  - compute. lia.
  - compute. lia.
Qed.

(* Downward closure and inclusion-maximal subsets *)

Definition mask := list bool.

Definition included (smaller larger : mask) : Prop :=
  forall index, nth index smaller false = true -> nth index larger false = true.

Definition covers (routes : list mask) (positions : mask) : Prop :=
  exists route, In route routes /\ included positions route.

Fixpoint charge (weights : list nat) (route : mask) : nat :=
  match weights with
  | [] => 0
  | w :: rest => (if hd false route then w else 0) + charge rest (tl route)
  end.

Definition permits (routes : list mask) (weights : list nat) (budget : nat) : Prop :=
  forall route, In route routes -> charge weights route <= budget.

Fixpoint tight_budget (routes : list mask) (weights : list nat) : nat :=
  match routes with
  | [] => 0
  | route :: rest => Nat.max (charge weights route) (tight_budget rest weights)
  end.

Fixpoint included_b (smaller larger : mask) : bool :=
  match smaller, larger with
  | [], _ => true
  | s :: ss, [] => negb s && included_b ss []
  | s :: ss, l :: ls => (negb s || l) && included_b ss ls
  end.

Definition strict_included_b (smaller larger : mask) : bool :=
  included_b smaller larger && negb (included_b larger smaller).

Definition maximal_subsets (subsets : list mask) : list mask :=
  filter (fun s => negb (existsb (strict_included_b s) subsets)) subsets.

Fixpoint popcount (m : mask) : nat :=
  match m with
  | [] => 0
  | b :: rest => (if b then 1 else 0) + popcount rest
  end.

Lemma included_b_empty_left : forall m, included_b m [] = true ->
  forall i, nth i m false = false.
Proof.
  induction m as [|b m IH]; intros H i.
  - destruct i; reflexivity.
  - simpl in H. apply andb_true_iff in H as [Hb Hrest].
    destruct i as [|i].
    + destruct b; [discriminate | reflexivity].
    + apply IH. exact Hrest.
Qed.

Lemma included_b_true_iff : forall smaller larger,
  included_b smaller larger = true <-> included smaller larger.
Proof.
  induction smaller as [|s ss IH]; intros larger.
  - split.
    + intros _ [|i] H; discriminate.
    + intros _. reflexivity.
  - destruct larger as [|l ls].
    + split.
      * intros H i Hi.
        pose proof (included_b_empty_left (s :: ss) H i) as Hfalse.
        rewrite Hfalse in Hi. discriminate.
      * intros H. simpl. apply andb_true_iff. split.
        -- specialize (H 0). destruct s; [exfalso; specialize (H eq_refl); discriminate | reflexivity].
        -- apply IH. intros i Hi. specialize (H (S i) Hi). destruct i; exact H.
    + simpl. rewrite andb_true_iff, IH. split.
      * intros [Hhd Htl] [|i] Hi.
        -- simpl in Hi. subst s. destruct l; [reflexivity | discriminate].
        -- apply Htl. exact Hi.
      * intros H. split.
        -- specialize (H 0). destruct s; [simpl in H; rewrite H; [reflexivity | reflexivity] | reflexivity].
        -- intros i Hi. exact (H (S i) Hi).
Qed.

Lemma included_refl : forall m, included m m.
Proof. intros m i H. exact H. Qed.

Lemma included_trans : forall a b c,
  included a b -> included b c -> included a c.
Proof. intros a b c Hab Hbc i Ha. exact (Hbc i (Hab i Ha)). Qed.

Lemma popcount_included_le : forall a b,
  included a b -> popcount a <= popcount b.
Proof.
  induction a as [|x xs IH]; intros b Hincl.
  - simpl. lia.
  - destruct b as [|y ys].
    + assert (Hx : x = false).
      { destruct x; [exfalso; specialize (Hincl 0 eq_refl); discriminate | reflexivity]. }
      subst x.
      assert (Hxs : included xs []).
      { intros i Hi. specialize (Hincl (S i) Hi). destruct i; exact Hincl. }
      specialize (IH [] Hxs). simpl in *. lia.
    + assert (Hxy : (if x then 1 else 0) <= (if y then 1 else 0)).
      { destruct x, y; simpl; try lia. exfalso. specialize (Hincl 0 eq_refl). discriminate. }
      assert (Htl : included xs ys).
      { intros i Hi. exact (Hincl (S i) Hi). }
      specialize (IH ys Htl). simpl. lia.
Qed.

Lemma popcount_not_included_nil : forall m,
  ~ included m [] -> 0 < popcount m.
Proof.
  induction m as [|b m IH]; intros Hnot.
  - exfalso. apply Hnot. apply included_refl.
  - destruct b; simpl; [lia |].
    assert (Hm : ~ included m []).
    { intros Hm. apply Hnot. intros [|i] Hi; [discriminate | specialize (Hm i Hi); destruct i; exact Hm]. }
    specialize (IH Hm). lia.
Qed.

Lemma popcount_strict_lt : forall a b,
  included a b -> ~ included b a -> popcount a < popcount b.
Proof.
  induction a as [|x xs IH]; intros b Hab Hnba.
  - destruct b as [|y ys].
    + exfalso. apply Hnba. apply included_refl.
    + pose proof (popcount_not_included_nil (y :: ys) Hnba). simpl in *. lia.
  - destruct b as [|y ys].
    + exfalso. apply Hnba. intros [|i] H; discriminate.
    + assert (Htl : included xs ys) by (intros i Hi; exact (Hab (S i) Hi)).
      assert (Hxy : x = false /\ y = true \/ x = y).
      { destruct x, y; auto. exfalso. specialize (Hab 0 eq_refl). discriminate. }
      destruct Hxy as [[-> ->] | ->].
      * pose proof (popcount_included_le xs ys Htl). simpl. lia.
      * assert (Hnt : ~ included ys xs).
        { intros Hys. apply Hnba. intros [|i] Hi; [exact Hi | exact (Hys i Hi)]. }
        specialize (IH ys Htl Hnt). simpl. lia.
Qed.

Lemma strict_included_b_sound : forall a b,
  strict_included_b a b = true -> included a b /\ popcount a < popcount b.
Proof.
  intros a b H. unfold strict_included_b in H.
  apply andb_true_iff in H as [Hab Hnba].
  apply included_b_true_iff in Hab.
  assert (Hn : ~ included b a).
  { intros Hba. apply included_b_true_iff in Hba. rewrite Hba in Hnba. discriminate. }
  split; [exact Hab | apply popcount_strict_lt; assumption].
Qed.

Lemma exists_maximal_above_fuel : forall fuel subsets s,
  let bound := fold_right Nat.max 0 (map popcount subsets) in
  In s subsets ->
  bound - popcount s < fuel ->
  exists m, In m (maximal_subsets subsets) /\ included s m.
Proof.
  induction fuel as [|fuel IH]; intros subsets s bound Hs Hlt.
  - lia.
  - destruct (existsb (strict_included_b s) subsets) eqn:Hex.
    + apply existsb_exists in Hex as [t [Ht Hst]].
      apply strict_included_b_sound in Hst as [Hinc Hpop].
      assert (Ht_bound : popcount t <= bound).
      { unfold bound. exact (fold_right_max_ge mask popcount subsets t Ht). }
      assert (Hfuel : bound - popcount t < fuel) by lia.
      destruct (IH subsets t Ht Hfuel) as [m [Hm Htm]].
      exists m. split; [exact Hm | eapply included_trans; eassumption].
    + exists s. split.
      * unfold maximal_subsets. apply filter_In. split; [exact Hs | rewrite Hex; reflexivity].
      * apply included_refl.
Qed.

Lemma maximal_subsets_cover_each : forall subsets s,
  In s subsets -> exists m, In m (maximal_subsets subsets) /\ included s m.
Proof.
  intros subsets s Hs.
  set (bound := fold_right Nat.max 0 (map popcount subsets)).
  apply (exists_maximal_above_fuel (S bound) subsets s Hs). lia.
Qed.

Lemma nth_tail : forall index (route : mask),
  nth index (tl route) false = nth (S index) route false.
Proof.
  intros index [|present rest]; [destruct index |]; reflexivity.
Qed.

Lemma charge_monotone : forall weights smaller larger,
  included smaller larger -> charge weights smaller <= charge weights larger.
Proof.
  induction weights as [|weight rest IH]; intros smaller larger Hincluded.
  - reflexivity.
  - assert (Hhead : hd false smaller = true -> hd false larger = true).
    { destruct smaller, larger; exact (Hincluded 0). }
    assert (Htail : included (tl smaller) (tl larger)).
    { intros index. rewrite !nth_tail. apply Hincluded. }
    specialize (IH _ _ Htail).
    simpl. destruct (hd false smaller), (hd false larger); simpl in *; lia.
Qed.

Definition characteristic (positions : mask) : list nat :=
  map (fun present : bool => if present then 1 else 0) positions.

Lemma characteristic_upper : forall positions route,
  charge (characteristic positions) route <= charge (characteristic positions) positions.
Proof.
  induction positions as [|present rest IH]; intros route.
  - reflexivity.
  - specialize (IH (tl route)).
    simpl. destruct present, (hd false route); simpl; lia.
Qed.

Lemma characteristic_reaches_upper : forall positions route,
  charge (characteristic positions) positions <= charge (characteristic positions) route ->
  included positions route.
Proof.
  induction positions as [|present rest IH]; intros route Hcharge index Hindex.
  - destruct index; discriminate.
  - pose proof (characteristic_upper rest (tl route)) as Hupper.
    assert (Hhead : present = true -> hd false route = true).
    { intros ->. simpl in Hcharge.
      destruct (hd false route); [reflexivity | lia]. }
    assert (Htail : charge (characteristic rest) rest <= charge (characteristic rest) (tl route)).
    { simpl in Hcharge. destruct present, (hd false route); simpl in *; lia. }
    destruct index as [|index].
    + destruct route; exact (Hhead Hindex).
    + rewrite <- nth_tail. apply (IH _ Htail). exact Hindex.
Qed.

Lemma tight_budget_correct : forall routes weights budget,
  permits routes weights budget <-> tight_budget routes weights <= budget.
Proof.
  intros routes weights budget. induction routes as [|route rest IH].
  - unfold permits. simpl. intuition lia.
  - change (permits (route :: rest) weights budget <->
      Nat.max (charge weights route) (tight_budget rest weights) <= budget).
    rewrite Nat.max_lub_iff, <- IH. unfold permits. simpl. split.
    + intro Hpermit. split.
      * apply Hpermit. now left.
      * intros other Hin. apply Hpermit. now right.
    + intros [Hcharge Hrest] other [<- | Hin].
      * exact Hcharge.
      * now apply Hrest.
Qed.

Lemma tight_budget_attained : forall route rest weights,
  exists witness, In witness (route :: rest) /\
    charge weights witness = tight_budget (route :: rest) weights.
Proof.
  intros route rest. revert route.
  induction rest as [|next rest IH]; intros route weights.
  - exists route. simpl. rewrite Nat.max_0_r. auto.
  - change (exists witness, In witness (route :: next :: rest) /\
      charge weights witness = Nat.max (charge weights route) (tight_budget (next :: rest) weights)).
    destruct (Nat.le_ge_cases (charge weights route) (tight_budget (next :: rest) weights))
      as [Hrest | Hroute].
    + rewrite Nat.max_r by exact Hrest.
      destruct (IH next weights) as [witness [Hin Hcharge]].
      exists witness. split; [right |]; assumption.
    + rewrite Nat.max_l by exact Hroute.
      exists route. split; [left |]; reflexivity.
Qed.

Lemma permission_inclusion : forall left right,
  (forall positions, covers left positions -> covers right positions) ->
  forall weights budget, permits right weights budget -> permits left weights budget.
Proof.
  intros left right Hcover weights budget Hright route Hroute.
  assert (Hleft : covers left route).
  { exists route. split; [exact Hroute | apply included_refl]. }
  destruct (Hcover _ Hleft) as [witness [Hin Hsubset]].
  specialize (Hright _ Hin). pose proof (charge_monotone weights _ _ Hsubset). lia.
Qed.

Lemma budget_queries_recover_coverage : forall left right,
  right <> [] ->
  (forall weights budget, permits right weights budget -> permits left weights budget) ->
  forall positions, covers left positions -> covers right positions.
Proof.
  intros left right Hnonempty Hpermits positions [route [Hin Hsubset]].
  pose proof (charge_monotone (characteristic positions) _ _ Hsubset) as Hpart.
  assert (Hright : permits right (characteristic positions) (tight_budget right (characteristic positions))).
  { apply tight_budget_correct. reflexivity. }
  specialize (Hpermits _ _ Hright _ Hin).
  destruct right as [|head rest]; [contradiction |].
  destruct (tight_budget_attained head rest (characteristic positions)) as [witness [Hmember Hcharge]].
  exists witness. split; [exact Hmember |].
  apply characteristic_reaches_upper. lia.
Qed.

Lemma maximal_subsets_covers_iff : forall subsets pos,
  covers (maximal_subsets subsets) pos <-> covers subsets pos.
Proof.
  intros subsets pos. split.
  - intros [m [Hm Hinc]].
    unfold maximal_subsets in Hm. apply filter_In in Hm as [Hin _].
    exists m. split; assumption.
  - intros [s [Hs Hinc]].
    destruct (maximal_subsets_cover_each subsets s Hs) as [m [Hm Hsm]].
    exists m. split; [exact Hm | eapply included_trans; eassumption].
Qed.

Theorem downward_closure_maximal_subsets_exact :
  (forall subsets pos,
     covers (maximal_subsets subsets) pos <-> covers subsets pos) /\
  (forall subsets weights budget,
     permits (maximal_subsets subsets) weights budget <-> permits subsets weights budget) /\
  (forall left right,
     left <> [] -> right <> [] ->
     ((forall weights budget, permits left weights budget <-> permits right weights budget) <->
      (forall pos, covers left pos <-> covers right pos))).
Proof.
  split; [exact maximal_subsets_covers_iff | split].
  - intros subsets weights budget. split.
    + apply permission_inclusion. intros pos. apply maximal_subsets_covers_iff.
    + apply permission_inclusion. intros pos. apply maximal_subsets_covers_iff.
  - intros left right Hleft Hright. split.
    + intros Hbudget pos. split.
      * apply budget_queries_recover_coverage; [exact Hright |].
        intros w b. apply Hbudget.
      * apply budget_queries_recover_coverage; [exact Hleft |].
        intros w b. apply Hbudget.
    + intros Hcover w b. split.
      * apply permission_inclusion. intros pos. apply Hcover.
      * apply permission_inclusion. intros pos. apply Hcover.
Qed.

End OpaqueLoanTrial.
