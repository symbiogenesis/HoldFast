(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import mutation_cell_laws counter_word counter_history publication_order
  counter_publication counter_footprint counter_receipt.
Import ListNotations.

(* One private completion slot per in-flight packet. A claim is a
   caller's expectation. The bytes decide whether the claim matches. *)
Module CounterPending.
Import MutationCellLaws CounterWord CounterHistory PublicationOrder
  CounterPublication CounterFootprint CounterReceipt.

Record Claim := claim {
  worker : CountHandle; ticket : nat; revision : nat; amount : nat; before : N
}.
Definition fields c := encode (worker c) (ticket c) (revision c) (amount c) (before c).

Record Service := service_state { packet_slot : PacketSlot; counter : State }.

Record Waiting l c t : Prop := waiting {
  valid : Valid (count l) (counter t);
  mapped : check l (cell (counter t)) = true;
  saved : inspect l (counter t) = Some (fields c);
  attached : handle_valid (cell (counter t)) (worker c) = true;
  completed : In (ticket c) (closed (counter t));
  pending_join : ~ In (ticket c) (joined (counter t));
  reading : ticket_live (packet_slot t) (ticket c);
  version : storage_event (slot_data (packet_slot t)) = revision c
}.

Theorem only_owner l c t other :
  Waiting l c t -> has l (counter t) (fields other) = true -> other = c.
Proof.
  intros inv. rewrite has_iff, (saved _ _ _ inv).
  intros eq. assert (same : fields c = fields other) by congruence.
  destruct c, other. apply distinct in same. cbn [worker ticket revision amount before] in same.
  destruct same as [-> [-> [-> [-> ->]]]]. reflexivity.
Qed.

Definition expected h k b (xs : list nat) old := claim h k (S (storage_event b)) (length xs) old.

(* Check all capacity, representation and layout conditions before touching
   the count. Installing the record after the commit cannot fail. *)
Definition begin_charge l h s b xs retired k timing old :=
  let receipt := fields (expected h k b xs old) in
  if check l (cell s) && has l s vacant && forallb (fun v => N.leb v U64_MAX) receipt then
    match consume (count l) h s b xs retired k timing old with
    | Some p => Some (service_state (slot p) (record l (ledger p) receipt))
    | None => None
    end
  else None.

Lemma same_layout l cc cc' :
  cc_id cc' = cc_id cc -> cc_gen cc' = cc_gen cc -> check l cc = true -> check l cc' = true.
Proof.
  intros id gen. unfold check. rewrite !andb_true_iff, !forallb_forall.
  intros [ok all]. split; [assumption|].
  intros g member. unfold compatible. rewrite id, gen. now apply all.
Qed.

Lemma still_active d h s op t :
  step d h s op = Some t -> cc_active (cell t) = true /\ handle_valid (cell s) h = true.
Proof.
  unfold step. destruct (handle_valid _ _) eqn:live; [|discriminate].
  unfold handle_valid in live. rewrite !andb_true_iff in live. destruct live as [[active _] _].
  destruct op; unfold cc_issue_allowance, cc_commit_add, cc_cancel_precommit;
    repeat match goal with
    | |- context [take_req ?k ?xs] => destruct (take_req k xs) as [[? ?]|]; try discriminate
    | |- context [execute ?a ?m ?op ?n] => destruct (execute a m op n) as [[? ?]|]; try discriminate
    | |- context [if ?b then _ else _] => destruct b; try discriminate
    | |- context [match ?x with Some _ => _ | None => _ end] => destruct x; try discriminate
    end; intros ok; inversion ok; subst; cbn [cell cc_active]; auto.
Qed.

Lemma follows d h s op t worker :
  Valid d s -> step d h s op = Some t ->
  handle_valid (cell s) worker = true -> handle_valid (cell t) worker = true.
Proof.
  intros safe ok owns.
  destruct (identity _ _ _ _ (one_step _ _ _ _ _ safe ok)) as [id gen].
  unfold handle_valid in *. rewrite (proj1 (still_active _ _ _ _ _ ok)), id, gen.
  rewrite !andb_true_iff in *. tauto.
Qed.

Theorem reserved l h s b xs retired k timing old t :
  storage_valid b -> Valid (count l) s ->
  begin_charge l h s b xs retired k timing old = Some t ->
  Waiting l (expected h k b xs old) t /\
  old = cc_committed (cell s) /\
  observe (count l) (bank (counter t)) = Some (old + N.of_nat (length xs))%N /\
  inspect l s = Some vacant.
Proof.
  intros good safe. unfold begin_charge. destruct (_ && _) eqn:guards; [|discriminate].
  rewrite !andb_true_iff, has_iff in guards. destruct guards as [[ok free] fits].
  destruct (consume _ _ _ _ _ _ _ _ _) as [p|] eqn:issued; [|discriminate].
  intros done. inversion done; subst t.
  destruct (charged _ _ _ _ _ _ _ _ _ _ good safe issued)
    as [_ [_ [_ [live [event [seen [read [_ [inv [closed' [unjoined _]]]]]]]]]]].
  unfold consume in issued. destruct (deliver _ _ _ _ _) as [[held data]|]; [|discriminate].
  destruct (step _ _ _ _) as [next|] eqn:accepted; [|discriminate]. inversion issued; subst p.
  cbn [slot ledger] in *.
  destruct (identity _ _ _ _ (one_step _ _ _ _ _ safe accepted)) as [id gen].
  pose proof (same_layout _ _ _ id gen ok) as checked.
  destruct (installed _ _ (fields (expected h k b xs old)) inv checked eq_refl fits) as [safe' [exact_bytes kept]].
  split.
  - constructor; cbn [packet_slot counter expected worker ticket revision]; try assumption.
    exact (follows _ _ _ _ _ _ safe accepted (proj2 (still_active _ _ _ _ _ accepted))).
  - split; [assumption|]. split; [|assumption].
    exact (eq_trans (still_observed _ _ _ kept) read).
Qed.

Inductive Event :=
| AccessPacket (op : PublicationAction)
| AccessCount (index : nat) (h : CountHandle) (op : Command)
| ExternalWrite (index : nat) (start : N) (width : nat) (value : N).

Definition other_packet k op :=
  match op with ReleasePayload j => negb (j =? k) | _ => true end.
Definition other_request k op :=
  match op with Join j => negb (j =? k) | _ => true end.

Definition uses_atomic l index :=
  match nth_error (peers l) index with
  | Some g => match kind g with Atomic _ _ => true | _ => false end
  | None => false
  end.

(* The scheduler holds the reservation while the worker fills in the
   receipt. Once the worker returns, [advance](counter_pending.v#advance)
   additionally checks the complete record before each interaction. *)
Definition peer l c t event :=
  let s := counter t in
  let held := packet_slot t in
  match event with
  | AccessPacket op =>
      if other_packet (ticket c) op
      then option_map (fun p => service_state p s) (publication_step held op)
      else None
  | AccessCount index h op =>
      if uses_atomic l index && other_request (ticket c) op
      then option_map (service_state held) (step (count l) h s op)
      else None
  | ExternalWrite i p w v =>
      option_map (fun m => service_state held (on_bank s m)) (interfere l (bank s) i p w v)
  end.

Definition advance l c t event :=
  if has l (counter t) (fields c) then peer l c t event else None.

Lemma unjoined_step d s t op h k :
  ~ In k (joined s) -> other_request k op = true -> step d h s op = Some t -> ~ In k (joined t).
Proof.
  intros absent other. unfold step. destruct (handle_valid _ _); [|discriminate].
  destruct op; repeat match goal with
  | |- context [take_req ?k ?xs] => destruct (take_req k xs) as [[? ?]|]; try discriminate
  | |- context [execute ?a ?m ?op ?n] => destruct (execute a m op n) as [[? ?]|]; try discriminate
  | |- context [match ?x with Some _ => _ | None => _ end] => destruct x; try discriminate
  | |- context [if ?b then _ else _] => destruct b; try discriminate
  end; intro ok; inversion ok; subst; cbn [joined]; try assumption.
  cbn [other_request] in other. rewrite negb_true_iff, Nat.eqb_neq in other.
  intros [same|earlier]; contradiction.
Qed.

Definition command event :=
  match event with AccessCount _ h op => [(h, op)] | _ => [] end.

Theorem survives l c t e t' :
  Waiting l c t -> advance l c t e = Some t' ->
  Waiting l c t' /\ slot_data (packet_slot t') = slot_data (packet_slot t) /\
  Agrees (address l) 64 (bank (counter t)) (bank (counter t')) /\
  linearized (cc_committed (cell (counter t))) (command e) /\
  cc_committed (cell (counter t')) = (cc_committed (cell (counter t)) + credits (command e))%N.
Proof.
  intros [safe ok read live done wait loan current]. unfold advance.
  destruct (has _ _ _); [|discriminate]. unfold peer. destruct e as [op|i h op|i p w v].
  - destruct (other_packet _ _) eqn:other; [|discriminate].
    destruct (publication_step _ _) as [p|] eqn:moved; [|discriminate].
    intro next. inversion next; subst t'. cbn [counter packet_slot command credits linearized].
    assert (exec : publication_run (packet_slot t) [op] = Some p)
      by (cbn [publication_run]; now rewrite moved).
    assert (no_release : ~ In (ReleasePayload (ticket c)) [op]).
    { intros [->|[]]. cbn [other_packet] in other. rewrite Nat.eqb_refl in other. discriminate. }
    destruct (mut_hold_stability _ _ _ _ exec loan no_release) as [active [unchanged _]].
    split; [constructor; cbn [packet_slot counter]; try assumption; now rewrite unchanged|].
    split; [assumption|]. split; [apply same|]. now rewrite N.add_0_r.
  - destruct (_ && _) eqn:gate; [|discriminate]. apply andb_true_iff in gate as [_ other].
    destruct (step _ _ _ _) as [s|] eqn:moved; [|discriminate].
    intro next. inversion next; subst t'. cbn [counter packet_slot command credits linearized].
    destruct (one_step _ _ _ _ _ safe moved) as [safe' keep seen balance' closed' [id gen]].
    pose proof (still_private _ _ _ _ ok keep) as record_kept.
    split.
    + constructor; cbn [counter packet_slot]; try assumption.
      * now apply (same_layout _ _ _ id gen).
      * rewrite <- read. now apply same_words.
      * exact (follows _ _ _ _ _ _ safe moved live).
      * rewrite closed'. apply in_or_app. now right.
      * exact (unjoined_step _ _ _ _ _ _ wait other moved).
    + split; [reflexivity|]. split; [assumption|]. rewrite N.add_0_r. auto.
  - destruct (interfere _ _ _ _ _ _) as [m|] eqn:moved; [|discriminate].
    intro next. inversion next; subst t'. cbn [counter packet_slot command credits linearized].
    destruct (isolated_store _ _ _ _ _ _ _ _ ok moved) as [_ [keep observed]].
    split.
    + constructor; cbn [counter packet_slot]; try assumption.
      * now apply changed_bank.
      * rewrite <- read. now apply same_words.
    + split; [reflexivity|]. split; [assumption|]. now rewrite N.add_0_r.
Qed.

Fixpoint replay l c t events :=
  match events with
  | [] => Some t
  | e :: rest =>
      match advance l c t e with
      | Some next => replay l c next rest
      | None => None
      end
  end.

Theorem pending_history l c t events out :
  Waiting l c t -> replay l c t events = Some out ->
  Waiting l c out /\ slot_data (packet_slot out) = slot_data (packet_slot t) /\
  Agrees (address l) 64 (bank (counter t)) (bank (counter out)) /\
  linearized (cc_committed (cell (counter t))) (flat_map command events) /\
  cc_committed (cell (counter out)) =
    (cc_committed (cell (counter t)) + credits (flat_map command events))%N.
Proof.
  revert t. induction events as [|e rest ih]; intros t inv ok.
  - inversion ok; subst out. split; [assumption|]. split; [reflexivity|].
    split; [apply same|]. cbn [flat_map linearized credits]. now rewrite N.add_0_r.
  - cbn [replay] in ok. destruct (advance _ _ _ _) as [next|] eqn:moved; [|discriminate].
    destruct (survives _ _ _ _ _ inv moved) as [mid [held [kept [seen total]]]].
    destruct (ih next mid ok) as [last [held' [kept' [seen' total']]]].
    split; [assumption|]. split; [congruence|].
    split; [exact (combine _ _ _ _ _ kept kept')|].
    rewrite total in seen', total'. destruct e;
      cbn [flat_map command linearized credits app] in *;
      rewrite N.add_0_r in seen', total'; split; try tauto; lia.
Qed.

(* Safety holds for a finite prefix even when collection never succeeds. *)
Theorem protected l c t :
  Waiting l c t ->
  retire (count l) (counter t) = None /\
  (forall h n v, step (count l) h (counter t) (Commit (ticket c) n v) = None /\
                 step (count l) h (counter t) (Cancel (ticket c) n) = None) /\
  publication_step (packet_slot t) ReclaimPayload = None /\
  (forall xs, publication_step (packet_slot t) (StorePayload xs) = None) /\
  (forall h b xs retired k timing old,
    begin_charge l h (counter t) b xs retired k timing old = None).
Proof.
  intros [safe ok read live done wait loan current].
  split.
  - destruct (retire _ _) as [next|] eqn:reset; [|reflexivity].
    apply joined_reset in reset as [_ [joined_all _]]; [|assumption].
    exfalso. now apply wait, joined_all.
  - split.
    + intros h n v. unfold step. destruct (handle_valid (cell (counter t)) h); [|split; reflexivity].
      destruct (take_req _ _) as [[tok rest]|] eqn:found; [|split; reflexivity].
      destruct (take_req_sound _ _ _ _ found) as [req [member _]].
      exfalso. apply (separate _ _ safe tok member). now rewrite req.
    + destruct (mut_hold_stability (ticket c) [] (packet_slot t) (packet_slot t) eq_refl loan ltac:(intros []))
        as [_ [_ [_ [busy no_store]]]].
      split; [assumption|]. split; [assumption|].
      intros h b xs retired k timing old. unfold begin_charge.
      destruct (has l (counter t) vacant) eqn:free; [|now rewrite andb_false_r].
      rewrite has_iff, read in free. discriminate.
Qed.

End CounterPending.
