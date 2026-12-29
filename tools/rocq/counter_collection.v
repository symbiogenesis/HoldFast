(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import mutation_cell_laws counter_word counter_history publication_order
  counter_publication counter_footprint counter_receipt counter_pending.
Import ListNotations.

(* Only a visible acknowledgment, the final loan and the private
   [pending record](counter_pending.v#Waiting) authorize collection. *)
Module CounterCollection.
Import MutationCellLaws CounterWord CounterHistory PublicationOrder
  CounterPublication CounterFootprint CounterReceipt CounterPending.

Definition take l t offered previous n :=
  let s := counter t in
  if has l s (fields offered) then
    match acknowledge previous (packet_slot t) (ticket offered) n,
          step (count l) (worker offered) s (Join (ticket offered)) with
    | Some writer, Some collected => Some (service_state writer (record l collected vacant))
    | _, _ => None
    end
  else None.

Definition join_record c s := state (cell s) (closed s) (ticket c :: joined s) (bank s).

Lemma ready l c t : Waiting l c t ->
  step (count l) (worker c) (counter t) (Join (ticket c)) = Some (join_record c (counter t)).
Proof.
  intros [_ _ _ owns done absent _ _]. unfold step. rewrite owns, (proj2 (mem_nat_In _ _) done).
  destruct (mem_nat _ (joined _)) eqn:spent; [|reflexivity].
  exfalso. now apply absent, mem_nat_In.
Qed.

Theorem take_exactly l c t offered previous n out :
  Waiting l c t ->
  (take l t offered previous n = Some out <->
   offered = c /\ marker previous < revision c /\ ticket c <= 255 /\
   Nat.even (ticket c) = true /\ 3 <= n /\
   exists last,
     publication_step (packet_slot t) (ReleasePayload (ticket c)) = Some last /\
     slot_mode last = PublishedPacket [] /\
     out = service_state
       (mkPacketSlot (slot_data last) (PrivatePacket true) (slot_retired last))
       (record l (join_record c (counter t)) vacant)).
Proof.
  intro inv. unfold take.
  assert (auth : has l (counter t) (fields offered) = true <-> offered = c).
  { split; [now apply (only_owner _ _ _ _ inv)|intros ->; apply has_iff; exact (saved _ _ _ inv)]. }
  destruct (has _ _ _) eqn:test; [|split; [discriminate|intros [eq _]; apply auth in eq; discriminate]].
  pose proof (proj1 auth eq_refl) as same. subst offered.
  rewrite (ready _ _ _ inv), <- (version _ _ _ inv).
  destruct (acknowledge _ _ _ _) as [writer|] eqn:ack; split.
  - intros result. inversion result; subst out. apply reuse_iff in ack.
    destruct ack as [fresh [fits [even [enough [last [released [empty ->]]]]]]].
    repeat split; try assumption. now exists last.
  - intros [_ [fresh [fits [even [enough [last [released [empty ->]]]]]]]].
    apply reuse_iff in ack. destruct ack as [_ [_ [_ [_ [last' [released' [_ ->]]]]]]].
    assert (last = last') by congruence. now subst.
  - discriminate.
  - intros [_ [fresh [fits [even [enough [last [released [empty _]]]]]]]].
    assert (ok : acknowledge previous (packet_slot t) (ticket c) n =
      Some (mkPacketSlot (slot_data last) (PrivatePacket true) (slot_retired last))).
    { apply reuse_iff. repeat split; try assumption. now exists last. }
    congruence.
Qed.

Theorem taken l c t previous n out :
  Waiting l c t -> take l t c previous n = Some out ->
  Valid (count l) (counter out) /\ check l (cell (counter out)) = true /\
  inspect l (counter out) = Some vacant /\
  joined (counter out) = ticket c :: joined (counter t) /\
  cell (counter out) = cell (counter t) /\
  Agrees (cursor (count l)) 8 (bank (counter t)) (bank (counter out)) /\
  slot_mode (packet_slot out) = PrivatePacket true /\
  slot_data (packet_slot out) = slot_data (packet_slot t) /\
  (forall other, ticket_live (packet_slot t) other -> other = ticket c) /\
  (forall trace later, publication_run (packet_slot out) trace = Some later ->
    publication_step later (AcquirePayload (ticket c)) = None /\
    packet_readable (slot_mode later) (Some (ticket c)) = false) /\
  (forall request image count, take l out request image count = None).
Proof.
  intro inv. unfold take at 1. destruct (has _ _ _); [|discriminate].
  pose proof (ready _ _ _ inv) as join. rewrite join.
  destruct (acknowledge _ _ _ _) as [writer|] eqn:ack; [|discriminate].
  intro accepted. inversion accepted; subst out.
  destruct (reuse_exact _ _ _ _ _ ack) as [private [data [last expired]]].
  pose proof (stable _ _ _ _ (one_step _ _ _ _ _ (valid _ _ _ inv) join)) as safe.
  pose proof (mapped _ _ _ inv) as ok.
  destruct (installed l (join_record c (counter t)) vacant safe ok eq_refl eq_refl)
    as [final [free keep]].
  cbn [packet_slot counter].
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact keep|].
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [assumption|]. intros request image count. unfold take. cbn [counter].
  destruct (has _ _ _) eqn:match_record; [|reflexivity].
  rewrite has_iff, free in match_record. discriminate.
Qed.

Theorem reset_after_take l c t previous n out next :
  Waiting l c t -> take l t c previous n = Some out ->
  retire (count l) (counter out) = Some next ->
  Valid (count l) next /\ inspect l next = Some vacant /\
  observe (count l) (bank next) = Some 0%N /\
  cc_gen (cell next) = S (ch_gen (worker c)) /\
  (forall later op, Sessions (count l) next later ->
    step (count l) (worker c) later op = None).
Proof.
  intros inv accepted reset.
  destruct (taken _ _ _ _ _ _ inv accepted) as [safe [ok [free [_ [id _]]]]].
  destruct (joined_reset _ _ _ safe reset) as [_ [_ [_ [gen [_ [fresh [zero [frame _]]]]]]]].
  pose proof (attached _ _ _ inv) as live. unfold handle_valid in live.
  rewrite andb_true_iff, Nat.eqb_eq in live. destruct live as [_ owner].
  rewrite id, <- owner in gen.
  split; [assumption|]. split.
  - rewrite <- free. apply same_words. exact (still_private _ _ _ _ ok frame).
  - split; [assumption|]. split; [assumption|]. intros later op trace.
    destruct (no_revival _ _ _ trace fresh) as [_ [_ stale]]. now apply stale; lia.
Qed.

Theorem packet_to_collection l h s b xs retired k timing old first events last offered previous n out :
  storage_valid b -> Valid (count l) s ->
  begin_charge l h s b xs retired k timing old = Some first ->
  replay l (expected h k b xs old) first events = Some last ->
  take l last offered previous n = Some out ->
  offered = expected h k b xs old /\ old = cc_committed (cell s) /\
  linearized (old + N.of_nat (length xs)) (flat_map command events) /\
  observe (count l) (bank (counter out)) =
    Some (old + N.of_nat (length xs) + credits (flat_map command events))%N /\
  In k (joined (counter out)) /\ inspect l (counter out) = Some vacant /\
  slot_mode (packet_slot out) = PrivatePacket true /\
  slot_data (packet_slot out) = slot_data (packet_slot first) /\
  storage_event (slot_data (packet_slot out)) = S (storage_event b).
Proof.
  intros good safe started traffic accepted.
  destruct (reserved _ _ _ _ _ _ _ _ _ _ good safe started) as [inv [seen [read free]]].
  destruct (pending_history _ _ _ _ _ inv traffic) as [final [same_data [_ [views total]]]].
  pose proof (proj1 (take_exactly _ _ _ _ _ _ _ final) accepted) as details.
  destruct details as [-> _]. destruct (taken _ _ _ _ _ _ final accepted)
    as [safe' [_ [spent [members [id [_ [private [data _]]]]]]]].
  pose proof (CounterHistory.represented _ _ (valid _ _ _ inv)) as old_value.
  unfold represents in old_value. rewrite old_value in read. injection read as value.
  rewrite value in views, total. rewrite members, data, same_data.
  split; [reflexivity|]. split; [assumption|]. split; [assumption|].
  split; [rewrite <- total, <- id; exact (CounterHistory.represented _ _ safe')|].
  split; [now left|]. split; [assumption|]. split; [assumption|]. split; [reflexivity|].
  exact (version _ _ _ inv).
Qed.

(* Two touching stores, one second worker and overlapping lifetimes
   of a CPU ticket and a device ticket. *)
Definition blank := record demo_layout demo_history vacant.
Definition right := claim a 2 8 2 0.
Definition request s :=
  match run demo_counter s work with
  | Some issued => begin_charge demo_layout a issued packet [1; 2] [] 2 (together 4) 0
  | None => None
  end.
Definition mixed :=
  [AccessPacket (AcquirePayload 3); ExternalWrite 0 31 1 85;
   AccessCount 2 b (Sample 2); AccessCount 2 b (Commit 4 3 2);
   ExternalWrite 1 104 8 4095; AccessCount 2 b (Join 4);
   AccessPacket (InspectPayload (Some 2) 8 [1; 2]); AccessPacket (ReleasePayload 3)].
Definition during events :=
  match request blank with Some t => replay demo_layout right t events | None => None end.
Definition attempt events c n :=
  match during events with Some t => take demo_layout t c old_packet n | None => None end.

Example joined_service :
  match during mixed, attempt mixed right 3 with
  | Some held, Some out =>
      let s := counter out in
      inspect demo_layout (counter held) = Some [1; 9; 7; 0; 2; 8; 2; 0]%N /\
      retire demo_counter (counter held) = None /\
      inspect demo_layout s = Some vacant /\ observe demo_counter (bank s) = Some 5%N /\
      bytes (bank s) 31%N = Some 85%N /\ bytes (bank s) 104%N = Some 255%N /\
      joined s = [2; 4] /\ slot_mode (packet_slot out) = PrivatePacket true /\
      storage_bytes (slot_data (packet_slot out)) = [1; 2; 9; 9] /\
      take demo_layout out right old_packet 3 = None /\
      match retire demo_counter s with
      | Some fresh =>
          inspect demo_layout fresh = Some vacant /\
          step demo_counter a fresh (Issue 2 2) = None /\
          check demo_layout (cell fresh) = false /\
          observe demo_counter (bank fresh) = Some 0%N
      | None => False
      end
  | _, _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example collection_controls :
  request demo_history = None /\ request seeded_record = None /\
  during [AccessCount 2 b (Join 2)] = None /\
  during [AccessCount 2 b (Commit 2 2 2)] = None /\
  during [AccessCount 2 b (Cancel 2 2)] = None /\
  during [AccessCount 0 b (Commit 4 3 2)] = None /\
  during [AccessPacket (ReleasePayload 2)] = None /\
  during [ExternalWrite 0 31 2 4] = None /\
  during [ExternalWrite 1 103 2 4] = None /\
  during [ExternalWrite 2 32 8 7] = None /\
  attempt [AccessPacket (AcquirePayload 3)] right 3 = None /\
  attempt [AccessPacket (AcquirePayload 4)] right 3 = None /\
  attempt [] right 2 = None /\
  attempt [] (claim b 2 8 2 0) 3 = None /\
  attempt [] (claim (mkCountHandle 9 6 0) 2 8 2 0) 3 = None /\
  attempt [] (claim (mkCountHandle 10 7 0) 2 8 2 0) 3 = None /\
  attempt [] (claim a 4 8 2 0) 3 = None /\
  attempt [] (claim a 2 7 2 0) 3 = None /\
  attempt [] (claim a 2 8 3 0) 3 = None /\
  attempt [] (claim a 2 8 2 1) 3 = None.
Proof. vm_compute. repeat split; reflexivity. Qed.

End CounterCollection.
