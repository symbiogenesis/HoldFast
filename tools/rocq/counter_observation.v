(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import mutation_cell_laws counter_word counter_history publication_order
  counter_publication counter_footprint counter_receipt counter_pending
  counter_collection counter_instructions counter_checkpoint counter_interference.
Import ListNotations.

(* Only the bytes of valid equal-length payloads vary. Count, timing,
   grants, ticket identities, lengths, history, register inputs and
   [peer actions](counter_pending.v#Event) are public. *)
Module CounterObservation.
Import MutationCellLaws CounterWord CounterHistory PublicationOrder CounterPublication
  CounterFootprint CounterReceipt CounterPending CounterInstructions CounterInterference.

Definition change_data ys b :=
  mkPacketStorage (storage_event b) (storage_length b)
    (ys ++ skipn (length ys) (storage_bytes b)).
Definition change_slot ys p :=
  mkPacketSlot (change_data ys (slot_data p)) (slot_mode p) (slot_retired p).
Definition change ys t := service_state (change_slot ys (packet_slot t)) (counter t).

Lemma new_storage b xs ys :
  bytes_valid xs = true -> bytes_valid ys = true -> length xs = length ys ->
  store_payload b ys = option_map (change_data ys) (store_payload b xs).
Proof.
  intros a d size. unfold store_payload. rewrite a, d, <- size.
  destruct (_ && _); [|reflexivity]. cbn [option_map]. unfold change_data. cbn [storage_length storage_bytes storage_event].
  now rewrite <- size, skipn_app, skipn_all, Nat.sub_diag.
Qed.

(* Equality covers failed acquisition, an early poll, stale requests,
   exhausted budgets and nonmatching old values as well as success. *)
Theorem start_pair l h s b xs ys retired k timing old :
  bytes_valid xs = true -> bytes_valid ys = true -> length xs = length ys ->
  begin_charge l h s b ys retired k timing old =
    option_map (change ys) (begin_charge l h s b xs retired k timing old).
Proof.
  intros a d size. unfold begin_charge, expected, consume, deliver.
  rewrite <- size, (new_storage _ _ _ a d size).
  destruct (check _ _ && _ && _); [|reflexivity].
  destruct (in_order _ _ && _ && _) eqn:gate; [|reflexivity].
  rewrite !andb_true_iff in gate. destruct gate as [[schedule _] _].
  destruct (store_payload b xs) as [next|] eqn:wrote; [|reflexivity].
  assert (fresh : marker (backing b) <> storage_event next).
  { unfold store_payload in wrote. destruct (_ && _) in wrote; [|discriminate].
    inversion wrote. cbn [marker backing storage_event]. lia. }
  cbn [option_map change_data storage_event publication_step slot_mode slot_data slot_retired].
  rewrite !coherent by (try assumption; try rewrite <- size; now apply checked_order).
  rewrite <- size.
  destruct (mem_nat k [] || mem_nat k retired); [reflexivity|].
  destruct (length xs + 2 <=? poll timing); [|reflexivity]. rewrite <- size.
  destruct (step _ _ _ _); reflexivity.
Qed.

(* Inspect records the bytes read by an authorized reader as a private
   output. The reader supplies the public ticket and revision. *)
Definition reading_event data e :=
  match e with
  | AccessPacket (InspectPayload reader revision _) =>
      AccessPacket (InspectPayload reader revision data)
  | _ => e
  end.
Definition resolve data a :=
  match a with Remote e => Remote (reading_event data e) | _ => a end.

Definition holds c xs t :=
  let p := packet_slot t in
  let b := slot_data p in
  ticket_live p (ticket c) /\ storage_length b = length xs /\
    firstn (storage_length b) (storage_bytes b) = xs.

Lemma holds_start l h s b xs retired k timing old t :
  storage_valid b -> Valid (count l) s ->
  begin_charge l h s b xs retired k timing old = Some t ->
  holds (expected h k b xs old) xs t.
Proof.
  intros good safe started.
  pose proof (reading _ _ _ (proj1 (reserved _ _ _ _ _ _ _ _ _ _ good safe started))) as live.
  split; [assumption|]. unfold begin_charge, consume, deliver in started.
  destruct (_ && _) in started; [|discriminate]. destruct (_ && _) in started; [|discriminate].
  unfold store_payload in started. destruct (_ && _) in started; [|discriminate].
  cbn [publication_step slot_mode slot_data slot_retired] in started.
  destruct (_ || _) in started; [discriminate|].
  destruct (receive _ _ _ _) in started; [|discriminate].
  destruct (step _ _ _ _) in started; [|discriminate]. inversion started; subst t.
  cbn [slot packet_slot slot_data storage_length storage_bytes]. split; [reflexivity|].
  now rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
Qed.

Lemma read_pair l c xs ys t e :
  holds c xs t -> length xs = length ys ->
  peer l c (change ys t) (reading_event ys e) =
    option_map (change ys) (peer l c t (reading_event xs e)).
Proof.
  destruct t as [[b [w|hs] retired] s]; intros [live [size data]] equal; [contradiction|].
  cbn [slot_data packet_slot] in size, data.
  destruct e as [op|i h op|i p width value]; unfold peer;
    cbn [change change_slot reading_event packet_slot counter].
  - destruct op; cbn [reading_event other_packet publication_step change_slot slot_data slot_mode slot_retired
      change_data storage_length storage_bytes storage_event]; try reflexivity.
    + destruct (_ || _); reflexivity.
    + destruct (negb _); [destruct (mem_nat _ _)|]; reflexivity.
    + destruct hs; [contradiction|reflexivity].
    + rewrite data, size, equal, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
      destruct (list_eq_dec Nat.eq_dec xs xs), (list_eq_dec Nat.eq_dec ys ys);
        try contradiction. destruct (_ && _); reflexivity.
  - destruct (_ && _); [|reflexivity]. destruct (step _ _ _ _); reflexivity.
  - destruct (interfere _ _ _ _ _ _); reflexivity.
Qed.

Lemma keeps l c xs t e u :
  holds c xs t -> peer l c t e = Some u -> holds c xs u.
Proof.
  intros [live data]. unfold peer. destruct e as [op|i h op|i p w v].
  - destruct (other_packet _ _) eqn:other; [|discriminate].
    destruct (publication_step _ _) as [p|] eqn:moved; [|discriminate].
    intro ok. inversion ok; subst u.
    assert (ran : publication_run (packet_slot t) [op] = Some p)
      by (cbn [publication_run]; now rewrite moved).
    assert (kept : ~ In (ReleasePayload (ticket c)) [op]).
    { intros [->|[]]. cbn [other_packet] in other. now rewrite Nat.eqb_refl in other. }
    destruct (mut_hold_stability _ _ _ _ ran live kept) as [held [same _]].
    split; [assumption|]. cbn [packet_slot]. now rewrite same.
  - destruct (_ && _); [|discriminate].
    destruct (step _ _ _ _); [|discriminate]. intro ok. inversion ok; subst. now split.
  - destruct (interfere _ _ _ _ _ _); [|discriminate]. intro ok. inversion ok; subst. now split.
Qed.

Definition vary ys (result : Service * Cpu * bool) :=
  let '(t, m, signal) := result in (change ys t, m, signal).

Theorem paired_steps l c xs ys t m latched path :
  holds c xs t -> length xs = length ys ->
  weave l c (change ys t) m latched (map (resolve ys) path) =
    option_map (vary ys) (weave l c t m latched (map (resolve xs) path)).
Proof.
  revert t m latched. induction path as [|a path ih]; intros t m latched data equal; [reflexivity|].
  destruct a as [w|e|]; cbn [weave map resolve].
  - destruct (decode w) as [op|]; [|reflexivity].
    destruct (issue _ _ _) as [next|]; [|reflexivity].
    exact (ih (install t (mem next)) next latched data equal).
  - rewrite (read_pair _ _ _ _ _ e data equal).
    destruct (peer _ _ _ _) as [u|] eqn:moved; [|reflexivity].
    exact (ih u _ latched (keeps _ _ _ _ _ _ data moved) equal).
  - now apply ih.
Qed.

Definition exercise l h s b xs retired k timing old rest latched path :=
  match begin_charge l h s b xs retired k timing old with
  | None => None
  | Some t => compete l (expected h k b xs old) s t rest latched (map (resolve xs) path)
  end.

Theorem paired_run l h s b xs ys retired k timing old rest latched path :
  storage_valid b -> Valid (count l) s ->
  bytes_valid xs = true -> bytes_valid ys = true -> length xs = length ys ->
  exercise l h s b ys retired k timing old rest latched path =
    option_map (vary ys) (exercise l h s b xs retired k timing old rest latched path).
Proof.
  intros good safe a d size. unfold exercise.
  rewrite (start_pair _ _ _ _ _ _ _ _ _ _ a d size).
  destruct (begin_charge _ _ _ _ _ _ _ _ _) as [t|] eqn:started; [|reflexivity].
  pose proof (holds_start _ _ _ _ _ _ _ _ _ _ good safe started) as data.
  assert (same : expected h k b ys old = expected h k b xs old) by (unfold expected; now rewrite size).
  rewrite same. cbn [option_map]. unfold compete.
  destruct (run_body _ _ _) as [post|]; [|reflexivity].
  exact (paired_steps _ _ _ _ (install t (mem post)) _ _ _ data size).
Qed.

Lemma paired_ack prior p ys k n :
  acknowledge prior (change_slot ys p) k n =
    option_map (change_slot ys) (acknowledge prior p k n).
Proof.
  destruct p as [b [w|hs] retired]; unfold acknowledge;
    cbn [change_slot change_data storage_event slot_data slot_mode slot_retired publication_step];
    destruct (_ && _); try reflexivity.
  destruct (mem_nat _ _); [|reflexivity].
  destruct (receive _ _ _ _) as [[|x [|y rest]]|]; try reflexivity.
  destruct (x =? k); [|reflexivity]. destruct (remove Nat.eq_dec k hs); reflexivity.
Qed.

Theorem paired_collection l t ys offered prior n :
  CounterCollection.take l (change ys t) offered prior n =
    option_map (change ys) (CounterCollection.take l t offered prior n).
Proof.
  unfold CounterCollection.take. cbn [change packet_slot counter].
  rewrite paired_ack. destruct (has _ _ _); [|reflexivity].
  destruct (acknowledge _ _ _ _); [|reflexivity]. destruct (step _ _ _ _); reflexivity.
Qed.

(* Compare complete architectural states after the AMO and at every
   subsequent boundary, including refused prefixes. The next address is
   computed from the instruction and live registers. *)
Definition next_address l m a :=
  match a with
  | Local w =>
      match decode w with
      | Some FetchAdd => Some (regs m 10%N)
      | Some (StoreWord _ off) => Some (regs m 12%N + off)%N
      | _ => None
      end
  | Remote (AccessCount _ _ (Commit _ _ _ | Sample _)) => Some (cursor (count l))
  | Remote (ExternalWrite _ p _ _) => Some p
  | _ => None
  end.

Definition public t :=
  let p := packet_slot t in
  (counter t, storage_event (slot_data p), storage_length (slot_data p),
    slot_mode p, slot_retired p).

Definition observe_cut l offered prior n suffix (result : Service * Cpu * bool) :=
  let '(t, m, late) := result in
  let after := if returned m then CounterCollection.take l t offered prior n else None in
  (public t, m, late, option_map (next_address l m) (hd_error suffix), option_map public after).

Definition observations l h s b xs retired k timing old rest latched path offered prior n :=
  map (fun i =>
    option_map (observe_cut l offered prior n (skipn i path))
      (exercise l h s b xs retired k timing old rest latched (firstn i path)))
    (seq 0 (S (length path))).

Theorem public_trace l h s b xs ys retired k timing old rest latched path offered prior n :
  storage_valid b -> Valid (count l) s ->
  bytes_valid xs = true -> bytes_valid ys = true -> length xs = length ys ->
  observations l h s b ys retired k timing old rest latched path offered prior n =
    observations l h s b xs retired k timing old rest latched path offered prior n.
Proof.
  intros good safe a d size. unfold observations. apply map_ext. intro i.
  rewrite (paired_run _ _ _ _ _ _ _ _ _ _ _ _ _ good safe a d size).
  destruct (exercise _ _ _ _ _ _ _ _ _ _ _ _) as [[[t m] late]|]; [|reflexivity].
  cbn [option_map vary observe_cut]. rewrite paired_collection.
  destruct (returned m); [destruct (CounterCollection.take _ _ _ _ _)|]; reflexivity.
Qed.

Definition sample xs path :=
  match run demo_counter CounterCollection.blank work with
  | Some s => exercise demo_layout a s packet xs [] 2 (together 4) 0 (fun _ => 0%N) false path
  | None => None
  end.

Definition joined_path := at_cut 4 ++ skipn 4 local_code.

Example private_reads :
  match sample [1; 2] joined_path, sample [255; 0] joined_path with
  | Some (left_t, left_m, true), Some (right_t, right_m, true) =>
      storage_bytes (slot_data (packet_slot left_t)) = [1; 2; 9; 9] /\
      storage_bytes (slot_data (packet_slot right_t)) = [255; 0; 9; 9] /\
      observe demo_counter (mem left_m) = Some 5%N /\
      observe demo_counter (mem right_m) = Some 5%N /\
      joined (counter left_t) = [4] /\ joined (counter right_t) = [4]
  | _, _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* Length and byte validity are essential. A live device reader also
   changes the public reuse verdict even with an identical payload. *)
Example public_controls :
  sample [1] joined_path = None /\ sample [256; 0] joined_path = None /\
  sample [1; 2] [Remote (AccessPacket (InspectPayload (Some 3) 8 []))] = None /\
  match sample [1; 2] local_code, sample [1; 2] (Remote (AccessPacket (AcquirePayload 3)) :: local_code) with
  | Some (free, _, _), Some (busy, _, _) =>
      CounterCollection.take demo_layout free CounterCollection.right old_packet 3 <> None /\
      CounterCollection.take demo_layout busy CounterCollection.right old_packet 3 = None
  | _, _ => False
  end.
Proof. vm_compute. repeat split; discriminate. Qed.

(* A decision may depend on all earlier observations, even refusals.
   The budget limits scheduling decisions, independent of local progress. *)
Definition Observation :=
  option ((State * nat * nat * PacketMode * list nat) * Cpu * bool *
    option (option N) * option (State * nat * nat * PacketMode * list nat)).

Fixpoint schedule_from (trace : list Action -> list Observation)
    (choose : list Action -> list Observation -> option Action) path fuel :=
  match fuel with
  | O => path
  | S n =>
      match choose path (trace path) with
      | None => path
      | Some a => schedule_from trace choose (path ++ [a]) n
      end
  end.

Lemma same_decisions trace1 trace2 choose path fuel :
  (forall p, trace1 p = trace2 p) ->
  let a := schedule_from trace1 choose path fuel in
  let b := schedule_from trace2 choose path fuel in
  a = b /\ trace1 a = trace2 b.
Proof.
  intro equal. revert path. induction fuel as [|fuel ih]; intro path; cbn [schedule_from].
  - split; [reflexivity|apply equal].
  - rewrite (equal path). destruct (choose _ _); [apply ih|split; [reflexivity|apply equal]].
Qed.

Theorem adaptive l h s b xs ys retired k timing old rest latched offered prior n choose path fuel :
  storage_valid b -> Valid (count l) s ->
  bytes_valid xs = true -> bytes_valid ys = true -> length xs = length ys ->
  let view := fun data p => observations l h s b data retired k timing old rest latched p offered prior n in
  let left_path := schedule_from (view xs) choose path fuel in
  let right_path := schedule_from (view ys) choose path fuel in
  left_path = right_path /\ view xs left_path = view ys right_path.
Proof.
  intros good safe a d size view.
  exact (same_decisions (view xs) (view ys) choose path fuel
    (fun p => eq_sym (public_trace l h s b xs ys retired k timing old rest latched p
      offered prior n good safe a d size))).
Qed.

Example different_public_input :
  let watch := fun c =>
    match sample [1; 2] [Remote (AccessCount 2 b (Sample c))] with
    | Some _ => true
    | None => false
    end in
  watch 0%N = false /\ watch 2%N = true.
Proof. vm_compute. split; reflexivity. Qed.

End CounterObservation.
