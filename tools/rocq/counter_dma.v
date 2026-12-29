(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import mutation_cell_laws counter_word counter_history publication_order
  counter_publication counter_footprint counter_receipt counter_pending
  counter_collection counter_instructions counter_interference arena_systems_trial publication_dma.
Import ListNotations.

(* One [device transfer](publication_dma.v#submit) during the lifetime of a
   charged packet. The scheduler serializes both protected transitions.
   The arena and packet have separate backing. *)
Module CounterDma.
Import MutationCellLaws CounterWord CounterHistory PublicationOrder CounterPublication
  CounterFootprint CounterReceipt CounterPending CounterInstructions CounterInterference ArenaSystemsTrial.
Module D := PublicationDma.

Definition flight l c a t r :=
  Waiting l c t /\ D.holds a (packet_slot t) r /\ D.ticket (D.serial r) <> ticket c.

Lemma transfer l c t op p :
  Waiting l c t -> other_packet (ticket c) op = true ->
  publication_step (packet_slot t) op = Some p ->
  Waiting l c (service_state p (counter t)).
Proof.
  intros inv ok moved. eapply (survives l c t (AccessPacket op)); [exact inv|].
  unfold advance, peer. rewrite (proj2 (has_iff _ _ _) (saved _ _ _ inv)), ok, moved. reflexivity.
Qed.

Theorem submitted l c a t off align ready next p r :
  Waiting l c t -> Nat.even (ticket c) = true ->
  D.submit a (packet_slot t) off align ready = Some (next, p, r) ->
  flight l c next (service_state p (counter t)) r /\
  D.revision r = revision c /\ slot_data p = slot_data (packet_slot t).
Proof.
  intros inv even sent.
  destruct (D.issued _ _ _ _ _ _ _ _ sent) as [dev [_ [same _]]].
  unfold D.submit in sent. destruct (_ && _) in sent; [|discriminate].
  destruct (arena_submit_device_u32 _ _ _ _ _) as [g a'|] in sent; [|discriminate].
  destruct (_ <? _) in sent; [|discriminate].
  destruct (publication_step _ _) as [q|] eqn:held; [|discriminate].
  inversion sent; subst q a' r. split.
  - split; [exact (transfer _ _ _ (AcquirePayload (D.ticket g)) _ inv eq_refl held)|]. split; [assumption|].
    intro bad. rewrite <- bad in even. unfold D.ticket in even.
    now rewrite Nat.even_succ, Nat.odd_mul in even.
  - split; [exact (version _ _ _ inv)|assumption].
Qed.

(* While the device holds the grant, no ordinary peer can present its
   release. The controller alone may consume the confirmed receipt. *)
Definition allowed r e :=
  match e with
  | AccessPacket op => op <> ReleasePayload (D.ticket (D.serial r))
  | _ => True
  end.

Inductive During l c r : ArenaState -> Service -> ArenaState -> Service -> Prop :=
| idle a t : During l c r a t a t
| cancel a t z u :
    During l c r (arena_cancel_device a) t z u -> During l c r a t z u
| refused a t seen confirmed z u :
    D.complete a (packet_slot t) seen confirmed = None ->
    During l c r a t z u -> During l c r a t z u
| interact a t e mid z u :
    allowed r e -> advance l c t e = Some mid ->
    During l c r a mid z u -> During l c r a t z u.

Lemma next_packet l c r a t e mid z u :
  allowed r e -> advance l c t e = Some mid ->
  D.pending r a (packet_slot mid) z u -> D.pending r a (packet_slot t) z u.
Proof.
  intros ok. unfold advance, peer. destruct (has _ _ _); [|discriminate].
  destruct e as [op|i h op|i p w v].
  - destruct (other_packet _ _); [|discriminate].
    destruct (publication_step _ _) eqn:step; [|discriminate].
    intro moved. inversion moved; subst. eapply (D.other _ _ _ op); eassumption.
  - destruct (_ && _); [|discriminate]. destruct (step _ _ _ _); [|discriminate].
    intro moved. now inversion moved.
  - destruct (interfere _ _ _ _ _ _); [|discriminate]. intro moved. now inversion moved.
Qed.

Lemma paired l c r a t z u :
  During l c r a t z u -> Waiting l c t ->
  Waiting l c u /\ D.pending r a (packet_slot t) z (packet_slot u).
Proof.
  intro run. induction run as [a t|a t z u _ ih|a t seen confirm z u no _ ih|a t e m z u ok moved _ ih];
    intro inv.
  - split; [assumption|constructor].
  - destruct (ih inv). split; [assumption|now apply D.cancel].
  - destruct (ih inv). split; [assumption|eapply D.rejected; eassumption].
  - destruct (ih (proj1 (survives _ _ _ _ _ inv moved))). split; [assumption|].
    eapply next_packet; eassumption.
Qed.

Theorem withheld l c r a t z u :
  flight l c a t r -> During l c r a t z u ->
  flight l c z u r /\ slot_data (packet_slot u) = slot_data (packet_slot t) /\
  arena_try_reset z = None /\ retire (count l) (counter u) = None /\
  (forall offered prior n, CounterCollection.take l u offered prior n = None) /\
  forall seen confirmed,
    (exists done p, D.complete z (packet_slot u) seen confirmed = Some (done, p)) <->
    confirmed = true /\ seen = r.
Proof.
  intros [inv [dev different]] run.
  destruct (paired _ _ _ _ _ _ _ run inv) as [final pending].
  destruct (D.stable_until_completion _ _ _ _ _ pending dev) as [still [kept _]].
  split; [unfold flight; auto|]. split; [assumption|].
  split; [exact (proj1 (D.blocked _ _ _ still))|].
  split; [exact (proj1 (protected _ _ _ final))|]. split; [|exact (D.completion_exact _ _ _ still)].
  intros offered prior n. destruct (CounterCollection.take _ _ _ _ _) as [out|] eqn:taken; [|reflexivity].
  assert (eq : offered = c) by (exact (proj1 (proj1 (CounterCollection.take_exactly _ _ _ _ _ _ _ final) taken))).
  subst offered.
  destruct (CounterCollection.taken _ _ _ _ _ _ final taken)
    as [_ [_ [_ [_ [_ [_ [_ [_ [only _]]]]]]]]].
  destruct still as [_ [_ [_ [_ loan]]]]. contradiction (different (only _ loan)).
Qed.

Theorem confirmed l c r a t z u done p :
  flight l c a t r -> During l c r a t z u ->
  D.complete z (packet_slot u) r true = Some (done, p) ->
  let charged := service_state p (counter u) in
  Waiting l c charged /\ device_grant done = None /\
  slot_data p = slot_data (packet_slot t) /\ D.complete done p r true = None /\
  (forall ops final, publication_run p ops = Some final ->
     publication_step final (AcquirePayload (D.ticket (D.serial r))) = None) /\
  (forall prior n out, CounterCollection.take l charged c prior n = Some out ->
     inspect l (counter out) = Some vacant /\ slot_mode (packet_slot out) = PrivatePacket true /\
     forall reader, ticket_live p reader -> reader = ticket c).
Proof.
  intros active run finish charged.
  destruct (withheld _ _ _ _ _ _ _ active run) as [[inv [dev diff]] [same _]].
  destruct (D.confirmed_retirement _ _ _ _ _ dev finish) as [clear [_ [data stale]]].
  assert (live : Waiting l c charged).
  { unfold D.complete in finish. destruct (_ && _) in finish; [|discriminate].
    destruct (publication_step _ _) as [last|] eqn:moved; [|discriminate].
    inversion finish; subst last. eapply (transfer _ _ _ (ReleasePayload (D.ticket (D.serial r))) _ inv).
    - cbn [other_packet]. now rewrite negb_true_iff, Nat.eqb_neq.
    - exact moved. }
  split; [exact live|]. split; [assumption|]. split; [congruence|].
  split; [unfold D.complete, D.matches; now rewrite clear|]. split.
  - intros ops final trace. exact (proj1 (stale ops final trace)).
  - intros prior n out collected.
    destruct (CounterCollection.taken _ _ _ _ _ _ live collected)
      as [_ [_ [free [_ [_ [_ [private [_ [only _]]]]]]]]]. auto.
Qed.

Theorem history l c r a t z u events :
  Forall (allowed r) events -> replay l c t events = Some z ->
  During l c r a z a u -> During l c r a t a u.
Proof.
  revert t. induction events as [|e events ih]; intros t all run rest.
  - inversion run. assumption.
  - cbn [replay] in run. destruct (advance _ _ _ _) as [mid|] eqn:ok; [|discriminate].
    inversion all; subst. eapply interact; [eassumption|exact ok|]. now apply ih.
Qed.

Theorem from_instructions l h s b xs retired k timing old t rest signal path physical machine late
    a off align ready next p r :
  approved (opcode :: code path) = true ->
  storage_valid b -> Valid (count l) s ->
  begin_charge l h s b xs retired k timing old = Some t ->
  let c := expected h k b xs old in
  compete l c s t rest signal path = Some (physical, machine, late) ->
  D.submit a (packet_slot physical) off align ready = Some (next, p, r) ->
  let charged := service_state p (counter physical) in
  flight l c next charged r /\ bank (counter charged) = mem machine /\
  D.revision r = S (storage_event b) /\ D.extent r = length xs /\
  forall z u, During l c r next charged z u ->
    D.payload (slot_data (packet_slot u)) = xs /\
    (forall prior n, CounterCollection.take l u c prior n = None) /\
    arena_try_reset z = None.
Proof.
  intros ok good safe started c run sent charged.
  pose proof (concurrent_return _ _ _ _ _ _ _ _ _ _ rest signal path ok good safe started) as done.
  unfold c in run. cbv zeta in done.
  destruct (replay _ _ _ _) as [last|] eqn:trace; [|congruence].
  destruct done as [u [m [result [inv [slot [bank_eq _]]]]]].
  rewrite run in result. inversion result; subst u m.
  assert (even : Nat.even k = true).
  { unfold begin_charge, consume, deliver in started.
    destruct (_ && _) in started; [|discriminate].
    destruct (_ && _) eqn:checked in started; [|discriminate].
    rewrite !andb_true_iff in checked. tauto. }
  destruct (submitted _ _ _ _ _ _ _ _ _ _ inv even sent) as [active [event same]].
  pose proof (proj1 (reserved _ _ _ _ _ _ _ _ _ _ good safe started)) as initial.
  destruct (pending_history _ _ _ _ _ initial trace) as [_ [kept _]].
  assert (bytes : D.payload (slot_data p) = xs).
  { rewrite same, slot, kept. unfold begin_charge, consume, deliver in started.
    destruct (_ && _) in started; [|discriminate]. destruct (_ && _) in started; [|discriminate].
    destruct (store_payload _ _) as [fresh|] eqn:wrote; [|discriminate].
    destruct (publication_step _ _) as [held|] eqn:acquired; [|discriminate].
    destruct (receive _ _ _ _) in started; [|discriminate].
    destruct (step _ _ _ _) in started; [|discriminate]. inversion started; subst t.
    destruct (mut_publication_grant _ _ _ acquired) as [held_data _].
    destruct (mut_storage_frame _ _ _ good wrote) as [_ [_ [_ exact_bytes]]].
    specialize (exact_bytes 0). unfold stored_packet in exact_bytes. injection exact_bytes as _ prefix.
    cbn [packet_slot CounterPublication.slot]. rewrite held_data. exact prefix. }
  split; [exact active|]. split; [exact (eq_sym bank_eq)|]. split; [exact event|]. split.
  - destruct (D.issued _ _ _ _ _ _ _ _ sent) as [_ [_ [_ [_ [_ [_ [_ [_ [size _]]]]]]]]].
    now rewrite size, <- same, bytes.
  - intros z u pending. destruct (withheld _ _ _ _ _ _ _ active pending)
      as [_ [stable [busy [_ [blocked _]]]]].
    split; [rewrite stable; exact bytes|]. auto.
Qed.

Example cancellation_and_reuse :
  match demo_worker local_code with
  | Some (t, _, _) =>
      match D.submit (init_arena 0 16) (packet_slot t) 4 1 true with
      | Some (arena, p, r) =>
          let z := arena_cancel_device arena in
          let active := service_state p (counter t) in
          match replay demo_layout CounterCollection.right active CounterCollection.mixed with
          | Some u =>
              let held := packet_slot u in
              arena_try_reset z = None /\ CounterCollection.take demo_layout u CounterCollection.right old_packet 3 = None /\
              D.complete z held r false = None /\ D.complete z held (D.receipt 1 7 4 2) true = None /\
              match D.complete z held r true with
              | Some (done, q) =>
                  D.complete done q r true = None /\
                  match CounterCollection.take demo_layout (service_state q (counter u))
                          CounterCollection.right old_packet 3, arena_try_reset (arena_pass_release_gate done) with
                  | Some out, Some reset =>
                      generation reset = 1 /\ joined (counter out) = [2; 4] /\
                      inspect demo_layout (counter out) = Some vacant /\
                      observe demo_counter (bank (counter out)) = Some 5%N
                  | _, _ => False
                  end
              | None => False
              end
          | None => False
          end
      | None => False
      end
  | _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

End CounterDma.
