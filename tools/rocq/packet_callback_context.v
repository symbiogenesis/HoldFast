(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_callback packet_context packet_context_roots packet_history packet_steps packet_execution.
Import ListNotations.

Module PacketCallbackContext.
Import PacketSteps PacketCallback.
Local Open Scope N_scope.

Lemma projection world v c :
  bounded world v -> C.project v = Some c ->
  forall q, R.spans c q -> A.covers world q.
Proof.
  destruct v; try discriminate. intros limited eq q hit. injection eq as <-.
  unfold R.spans in hit. cbn [C.E.arg_base C.E.arg_len] in hit. apply limited. lia.
Qed.

(* A newly created tagged slot can contain a narrowed grant, or a grant
   obtained from another such slot. Recompute the complete closure at
   every prefix with the same suspended banks. *)
Lemma reachable s waiting world :
  confined world s -> A.bounded_by (concat waiting) world ->
  A.bounded_by (grants (inventory s waiting)) world.
Proof.
  intros safe dormant q [c [member hit]].
  apply R.exact_closure in member. revert q hit.
  induction member as [c register|src addr c path ih bounds stored].
  - unfold R.seed in register. apply in_app_or in register as [active|parked].
    + cbn [inventory R.running] in active. apply in_flat_map in active as [r [reg contains]].
      destruct (C.project _) eqn:read; [|contradiction].
      destruct contains as [<-|[]]. apply numbered in reg.
      exact (projection _ _ _ (proj1 (roots _ _ safe _ reg)) read).
    + intros q hit. apply dormant. now exists c.
  - apply census in stored as [aligned [tag [b defined]]].
    exact (projection _ _ _ (cells _ _ safe _ _ (ih addr bounds) aligned defined) tag).
Qed.

Theorem retained s waiting text rows t :
  admitted s waiting -> Trace text s rows t ->
  admitted t waiting /\
    A.bounded_by (grants (inventory t waiting)) (grants (inventory s waiting)).
Proof.
  intros entry run. pose proof (proj1 (isolation _ _ _ _ _ entry run)) as safe.
  assert (subset : A.bounded_by (grants (inventory t waiting)) (grants (inventory s waiting))).
  { apply reachable; [exact safe|]. intros q [c [member hit]].
    exists c. split; [|exact hit]. apply R.included. unfold R.seed. apply in_or_app. now right. }
  split; [|exact subset]. split; [exact (zero _ _ safe)|].
  unfold check. rewrite andb_true_iff, forallb_forall. split.
  - destruct entry as [_ checked]. unfold check in checked.
    pose proof (separate _ (proj1 (proj1 (andb_true_iff _ _) checked))) as outside_before.
    apply R.decision. intros c reached q hit.
    assert (outside q).
    { apply outside_before, subset. exists c. split; [now apply R.exact_closure|exact hit]. }
    apply Bool.not_true_is_false. unfold R.owns. rewrite E.A.interval.
    change (~ (C.stack <= q < C.top)). unfold outside in *. lia.
  - intros r member. apply numbered in member.
    pose proof (proj2 (roots _ _ safe _ member)) as ok.
    destruct (bank t r); try reflexivity. apply N.leb_le. exact ok.
Qed.

(* Project the instruction effects to the byte-level callback semantics.
   An abstract reload makes the grant active just for the byte and the
   following selection returns to the original abstract bank. *)
Lemma bytes world e :
  visible world e -> Forall (fun event => A.covers world (E.A.address event)) (E.access e).
Proof.
  destruct e as [| |q n tag bits|q n tag bits]; try (intros; constructor).
  all: cbn [visible E.access]; remember (N.to_nat n) as count;
    replace n with (N.of_nat count) by lia; clear Heqcount n.
  all: revert q bits;
    induction count as [|k ih]; intros q bits allowed; [constructor|].
  all: cbn [E.expand]; constructor;
    [apply allowed; cbn [E.A.address]; lia|apply ih; intros a inside; apply allowed; lia].
Qed.

Lemma accesses inv events :
  Forall (fun e => A.covers (grants inv) (E.A.address e)) events ->
  A.Path (R.expose inv) events (R.expose inv).
Proof.
  induction 1 as [|e es [c [member hit]] rest ih]; [constructor|].
  eapply A.Next with (es := []) (rest := e :: es).
  - apply A.Reload. exact member.
  - eapply A.Next with (es := [e]) (rest := es).
    + apply A.Access. exists c. split; [now left|assumption].
    + eapply A.Next with (es := []) (rest := es); [|exact ih].
      apply A.Select. intros q [x [known bounds]]. exists x. split; [now right|assumption].
Qed.

Theorem refinement s waiting text rows t :
  admitted s waiting -> Trace text s rows t ->
  let exposed := R.expose (inventory s waiting) in
  A.Path exposed (E.transfers rows) exposed /\
  E.A.consistent (memory s) (E.transfers rows) /\
  E.H.effects (memory s) (E.transfers rows) = memory t.
Proof.
  intros entry trace exposed.
  destruct (isolation _ _ _ _ _ entry trace) as [_ [events [_ bytes_ok]]].
  split; [|exact bytes_ok]. apply accesses.
  apply Forall_forall. intros e inside.
  apply in_flat_map in inside as [row [seen projected]].
  apply in_flat_map in projected as [effect [member expanded]].
  rewrite Forall_forall in events. specialize (events row seen).
  rewrite Forall_forall in events.
  exact (proj1 (Forall_forall _ _) (bytes _ _ (events effect member)) e expanded).
Qed.

End PacketCallbackContext.
