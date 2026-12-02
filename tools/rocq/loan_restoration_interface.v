(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool.
Import ListNotations.

Module LoanRestorationInterface.

Inductive action :=
| Close (handle : nat)
| AccessOwner (place : nat).

Record route := {
  close_prerequisites : nat -> list nat;
  access_blockers : nat -> list nat;
}.

(* All routes in an outcome share the caller's public handle inventory. *)
Record outcome_routes := {
  first_route : route;
  other_routes : list route;
}.

Definition routes (outcome : outcome_routes) : list route :=
  first_route outcome :: other_routes outcome.

Definition required (world : route) (request : action) : list nat :=
  match request with
  | Close handle => close_prerequisites world handle
  | AccessOwner place => access_blockers world place
  end.

Definition union_requirements (outcome : outcome_routes) (needs : route -> list nat) : list nat :=
  nodup Nat.eq_dec (flat_map needs (routes outcome)).

Definition summarize (outcome : outcome_routes) : route :=
  {| close_prerequisites := fun handle =>
       union_requirements outcome (fun world => close_prerequisites world handle);
     access_blockers := fun place =>
       union_requirements outcome (fun world => access_blockers world place) |}.

Definition contains (items : list nat) (handle : nat) : bool :=
  existsb (Nat.eqb handle) items.

Definition eligible (public closed : list nat) (request : action) : bool :=
  match request with
  | Close handle => contains public handle && negb (contains closed handle)
  | AccessOwner _ => true
  end.

Definition can_step (world : route) (public closed : list nat) (request : action) : bool :=
  eligible public closed request && forallb (contains closed) (required world request).

Definition after (closed : list nat) (request : action) : list nat :=
  match request with
  | Close handle => handle :: closed
  | AccessOwner _ => closed
  end.

Fixpoint check_script (world : route) (public closed : list nat) (script : list action) : bool :=
  match script with
  | [] => true
  | request :: rest =>
      can_step world public closed request && check_script world public (after closed request) rest
  end.

Lemma summary_membership : forall outcome request handle,
  In handle (required (summarize outcome) request) <->
  exists world, In world (routes outcome) /\ In handle (required world request).
Proof.
  intros outcome request handle.
  assert (Hunion : required (summarize outcome) request =
      union_requirements outcome (fun world => required world request)).
  { destruct request; reflexivity. }
  rewrite Hunion. unfold union_requirements.
  now rewrite nodup_In, in_flat_map.
Qed.

Theorem summary_requirements_bounded : forall outcome public request,
  (forall world handle, In world (routes outcome) ->
    In handle (required world request) -> In handle public) ->
  length (required (summarize outcome) request) <= length public.
Proof.
  intros outcome public request Hpublic.
  apply NoDup_incl_length.
  - destruct request; apply NoDup_nodup.
  - intros handle Hneeded.
    apply summary_membership in Hneeded as [world [Hworld Hneeded]].
    exact (Hpublic world handle Hworld Hneeded).
Qed.

Lemma summary_requirements : forall outcome closed request,
  forallb (contains closed) (required (summarize outcome) request) = true <->
  forall world, In world (routes outcome) -> forallb (contains closed) (required world request) = true.
Proof.
  intros outcome closed request.
  rewrite forallb_forall.
  split.
  - intros Hall world Hin.
    apply forallb_forall.
    intros handle Hneeded.
    apply Hall, summary_membership.
    exists world. split; assumption.
  - intros Hall handle Hin.
    apply summary_membership in Hin as [world [Hworld Hneeded]].
    specialize (Hall world Hworld).
    apply forallb_forall with (x := handle) in Hall; assumption.
Qed.

Lemma summary_step_exact : forall outcome public closed request,
  can_step (summarize outcome) public closed request = true <->
  forall world, In world (routes outcome) -> can_step world public closed request = true.
Proof.
  intros outcome public closed request.
  unfold can_step.
  rewrite andb_true_iff, summary_requirements.
  split.
  - intros [Heligible Hrequired] world Hworld.
    apply andb_true_iff. split.
    + exact Heligible.
    + exact (Hrequired world Hworld).
  - intros Hall. split.
    + assert (Hfirst : In (first_route outcome) (routes outcome)).
      { left. reflexivity. }
      specialize (Hall (first_route outcome) Hfirst).
      now apply andb_true_iff in Hall as [Heligible _].
    + intros world Hworld.
      specialize (Hall world Hworld).
      now apply andb_true_iff in Hall as [_ Hrequired].
Qed.

Theorem summary_script_exact : forall outcome public closed script,
  check_script (summarize outcome) public closed script = true <->
  forall world, In world (routes outcome) -> check_script world public closed script = true.
Proof.
  intros outcome public closed script.
  revert closed.
  induction script as [|request rest IH]; intros closed.
  - cbn [check_script]. split.
    + reflexivity.
    + reflexivity.
  - cbn [check_script].
    rewrite andb_true_iff, summary_step_exact, IH.
    split.
    + intros [Hstep Hrest] world Hworld.
      apply andb_true_iff. split.
      * exact (Hstep world Hworld).
      * exact (Hrest world Hworld).
    + intros Hall. split; intros world Hworld;
        specialize (Hall world Hworld); apply andb_true_iff in Hall as [Hstep Hrest]; assumption.
Qed.

Definition route_blocking (blocked_place : nat) : route :=
  {| close_prerequisites := fun _ => [];
     access_blockers := fun place => if Nat.eqb place blocked_place then [0] else [] |}.

Definition left_origin := route_blocking 0.
Definition right_origin := route_blocking 1.

Definition one_route (world : route) : outcome_routes :=
  {| first_route := world; other_routes := [] |}.

Example visible_origins_release_the_other_place :
  check_script (summarize (one_route left_origin)) [0] [] [AccessOwner 1] = true /\
  check_script (summarize (one_route right_origin)) [0] [] [AccessOwner 0] = true.
Proof. split; reflexivity. Qed.

Definition hidden_origins : outcome_routes :=
  {| first_route := left_origin; other_routes := [right_origin] |}.

Example hidden_origins_block_both_places_until_close :
  check_script (summarize hidden_origins) [0] [] [AccessOwner 0] = false /\
  check_script (summarize hidden_origins) [0] [] [AccessOwner 1] = false /\
  check_script (summarize hidden_origins) [0] [] [Close 0; AccessOwner 0; AccessOwner 1] = true.
Proof. repeat split; reflexivity. Qed.

Definition nested_route (parent child : nat) : route :=
  {| close_prerequisites := fun handle => if Nat.eqb handle parent then [child] else [];
     access_blockers := fun _ => [parent] |}.

Definition hidden_nesting : outcome_routes :=
  {| first_route := nested_route 0 1; other_routes := [nested_route 1 0] |}.

Example visible_nesting_has_a_close_order :
  check_script (summarize (one_route (nested_route 0 1))) [0; 1] [] [Close 1; Close 0] = true /\
  check_script (summarize (one_route (nested_route 1 0))) [0; 1] [] [Close 0; Close 1] = true.
Proof. split; reflexivity. Qed.

Example hidden_nesting_has_no_safe_first_close : forall handle,
  check_script (summarize hidden_nesting) [0; 1] [] [Close handle] = false.
Proof. intros [|[|handle]]; reflexivity. Qed.

Example cannot_close_the_same_handle_twice :
  check_script (summarize hidden_origins) [0] [] [Close 0; Close 0] = false.
Proof. reflexivity. Qed.

End LoanRestorationInterface.
