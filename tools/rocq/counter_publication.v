(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import mutation_cell_laws counter_word counter_history publication_order.
Import ListNotations.

(* The [scalar service](../../docs/extensions/interior-mutability.md#concrete-scalar-service-and-composed-client)
   allocates the same even identity for a request and its reader. The
   pending record and the live slot must remain private to the owner. *)
Module CounterPublication.
Import MutationCellLaws CounterWord CounterHistory PublicationOrder.

Definition in_order s n :=
  (poll s <=? size_load s) &&
  forallb (fun i => size_load s <=? data_load s i) (seq 0 n).

Lemma checked_order s n : in_order s n = true -> ordered s n.
Proof.
  unfold in_order. rewrite andb_true_iff, Nat.leb_le, forallb_forall.
  intros [first later]. split; [assumption|].
  intros i inside. apply Nat.leb_le, later, in_seq. lia.
Qed.

Definition deliver b xs retired k s :=
  if in_order s (length xs) && Nat.even k && (k <=? 255) then
    match store_payload b xs with
    | Some next =>
        let e := storage_event next in
        let available := mkPacketSlot next (PublishedPacket []) retired in
        match publication_step available (AcquirePayload k),
              receive (backing b) (send e xs) e s with
        | Some held, Some data => Some (held, data)
        | _, _ => None
        end
    | None => None
    end
  else None.

Theorem delivered b xs retired k s held data :
  storage_valid b -> deliver b xs retired k s = Some (held, data) ->
  data = xs /\ length xs + 2 <= poll s /\ k <= 255 /\
  storage_event (slot_data held) = S (storage_event b) /\
  ticket_live held k /\ storage_valid (slot_data held) /\
  publication_run (mkPacketSlot b (PrivatePacket true) retired)
    [StorePayload xs; PublishPayload; AcquirePayload k;
     InspectPayload (Some k) (S (storage_event b)) data] = Some held.
Proof.
  intro good. unfold deliver. destruct (_ && _) eqn:checks; [|discriminate].
  rewrite !andb_true_iff, Nat.leb_le in checks.
  destruct checks as [[order cpu] width]. apply checked_order in order.
  destruct (store_payload b xs) as [next|] eqn:stored; [|discriminate].
  assert (fresh : storage_event next = S (storage_event b)).
  { unfold store_payload in stored. destruct (_ && _) in stored; [|discriminate].
    inversion stored. reflexivity. }
  rewrite coherent by (cbn [marker backing]; lia || exact order).
  destruct (publication_step _ _) as [loan|] eqn:acquired; [|discriminate].
  destruct (length xs + 2 <=? poll s) eqn:ready; [|discriminate].
  intro accepted. inversion accepted; subst data loan. apply Nat.leb_le in ready.
  destruct (mut_publication_grant _ _ _ acquired) as [same [live [_ read]]].
  change (slot_data held = next) in same. rewrite cpu in read.
  destruct (mut_storage_frame _ _ _ good stored) as [valid [_ [_ exact_bytes]]].
  split; [reflexivity|]. split; [exact ready|]. split; [exact width|].
  split; [now rewrite same|]. split; [assumption|]. split; [now rewrite same|].
  cbn [publication_run]. change (publication_step (mkPacketSlot b (PrivatePacket true) retired)
    (StorePayload xs)) with
    (option_map (fun b' => mkPacketSlot b' (PrivatePacket true) retired) (store_payload b xs)).
  rewrite stored. cbn [option_map].
  change (publication_step (mkPacketSlot next (PrivatePacket true) retired) PublishPayload)
    with (Some (mkPacketSlot next (PublishedPacket []) retired)).
  cbn beta iota. rewrite acquired. cbn beta iota.
  specialize (exact_bytes 0). unfold stored_packet in exact_bytes.
  injection exact_bytes as _ prefix. unfold publication_step.
  rewrite read, same, fresh, Nat.eqb_refl, prefix.
  destruct (list_eq_dec Nat.eq_dec xs xs); [reflexivity|contradiction].
Qed.

Record Pending := pending {
  owner : CountHandle;
  key : nat;
  slot : PacketSlot;
  ledger : State;
  payload : list nat
}.

Definition consume d h initial b xs retired k s old :=
  match deliver b xs retired k s with
  | None => None
  | Some (held, data) =>
      match step d h initial (Commit k (N.of_nat (length data)) old) with
      | None => None
      | Some next => Some (pending h k held next data)
      end
  end.

Lemma waiting d h s k n old t :
  Valid d s -> step d h s (Commit k n old) = Some t ->
  In k (closed t) /\ ~ In k (joined t) /\ retire d t = None.
Proof.
  intros safe accepted.
  destruct (one_step _ _ _ _ _ safe accepted) as [next _ _ _ done _].
  change (closed t = k :: closed s) in done.
  assert (fresh : ~ In k (closed s)).
  { pose proof (unique _ _ next) as distinct. rewrite done in distinct. inversion distinct. assumption. }
  assert (unused : ~ In k (joined t)).
  { unfold step in accepted. destruct (handle_valid _ _) in accepted; [|discriminate].
    destruct (take_req _ _) as [[tok rest]|] in accepted; [|discriminate].
    destruct (cc_commit_add _ _ _) in accepted; [|discriminate].
    destruct (execute _ _ _ _) as [[seen after]|] in accepted; [|discriminate].
    destruct (_ && _) in accepted; [|discriminate]. inversion accepted; subst t.
    intro member. apply fresh. exact (terminal _ _ safe k member). }
  assert (present : In k (closed t)) by (rewrite done; now left).
  split; [assumption|]. split; [assumption|].
  destruct (retire d t) as [out|] eqn:reset; [|reflexivity].
  apply joined_reset in reset as [_ [all_joined _]]; [|assumption].
  exfalso. now apply unused, all_joined.
Qed.

Theorem charged d h initial b xs retired k s old p :
  storage_valid b -> Valid d initial ->
  consume d h initial b xs retired k s old = Some p ->
  owner p = h /\ key p = k /\ payload p = xs /\
  ticket_live (slot p) k /\
  storage_event (slot_data (slot p)) = S (storage_event b) /\
  old = cc_committed (cell initial) /\
  observe d (bank (ledger p)) = Some (old + N.of_nat (length xs))%N /\
  frame d (bank initial) (bank (ledger p)) /\
  Valid d (ledger p) /\ In k (closed (ledger p)) /\
  ~ In k (joined (ledger p)) /\ retire d (ledger p) = None.
Proof.
  intros valid_b safe. unfold consume.
  destruct (deliver _ _ _ _ _) as [[held data]|] eqn:received; [|discriminate].
  destruct (delivered _ _ _ _ _ _ _ valid_b received) as [-> [_ [_ [rev [live _]]]]].
  destruct (step _ _ _ _) as [next|] eqn:accepted; [|discriminate].
  intro ok. inversion ok; subst p. cbn [owner key payload ledger slot].
  destruct (one_step _ _ _ _ _ safe accepted) as [inv keep witness sum _ _].
  cbn [observed] in witness. cbn [contribution] in sum.
  pose proof (CounterHistory.represented _ _ inv) as read.
  unfold represents in read. rewrite sum, <- witness in read.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  exact (waiting _ _ _ _ _ _ _ safe accepted).
Qed.

(* Other requests may commit and new packet readers or device holders
   may arrive while the completion is pending. The caller receives both
   resources only after the reply is visible and quiescence is checked. *)
Definition collect d p traffic peers previous count :=
  match run d (ledger p) traffic, publication_run (slot p) peers with
  | Some other, Some current =>
      match acknowledge previous current (key p) count,
            step d (owner p) other (Join (key p)) with
      | Some writer, Some next => Some (writer, next)
      | _, _ => None
      end
  | _, _ => None
  end.

Lemma not_released slot0 peers current k :
  publication_run slot0 peers = Some current ->
  publication_step current (ReleasePayload k) <> None ->
  ~ In (ReleasePayload k) peers.
Proof.
  revert slot0. induction peers as [|a more ih]; intros slot0 run' live past; [contradiction|].
  destruct past as [same|earlier].
  - subst a. destruct (mut_ticket_retirement _ _ _ _ run') as [_ [_ [dead _]]]. contradiction.
  - cbn [publication_run] in run'. destruct (publication_step slot0 a) as [mid|] eqn:first; [|discriminate].
    exact (ih _ run' live earlier).
Qed.

Theorem collected d p traffic peers previous count writer next :
  Valid d (ledger p) -> ticket_live (slot p) (key p) ->
  collect d p traffic peers previous count = Some (writer, next) ->
  3 <= count /\ marker previous < storage_event (slot_data (slot p)) /\
  slot_mode writer = PrivatePacket true /\ slot_data writer = slot_data (slot p) /\
  In (key p) (joined next) /\ Valid d next /\
  linearized (cc_committed (cell (ledger p))) traffic /\
  cc_committed (cell next) = (cc_committed (cell (ledger p)) + credits traffic)%N /\
  frame d (bank (ledger p)) (bank next) /\
  (forall trace later, publication_run writer trace = Some later ->
    packet_readable (slot_mode later) (Some (key p)) = false).
Proof.
  intros safe active. unfold collect.
  destruct (run _ _ _) as [other|] eqn:ops; [|discriminate].
  destruct (publication_run _ _) as [current|] eqn:sim; [|discriminate].
  destruct (acknowledge _ _ _ _) as [out|] eqn:ack; [|discriminate].
  destruct (step _ _ _ _) as [t|] eqn:join; [|discriminate].
  intro ok. inversion ok; subst t out.
  destruct (history _ _ _ _ safe ops) as [inv [kept [reads [sum _]]]].
  destruct (one_step _ _ _ _ _ inv join) as [valid_next _ _ _ _ _].
  destruct (reuse_exact _ _ _ _ _ ack) as [private [same [_ expired]]].
  apply reuse_iff in ack as [fresh [_ [_ [visible [released [dropped _]]]]]].
  assert (preserved : ~ In (ReleasePayload (key p)) peers).
  { eapply not_released; [exact sim|]. rewrite dropped. discriminate. }
  destruct (mut_hold_stability _ _ _ _ sim active preserved) as [_ [immutable _]].
  rewrite immutable in fresh, same.
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  assert (effect : next = state (cell other) (closed other) (key p :: joined other) (bank other)).
  { unfold step in join. destruct (handle_valid _ _) in join; [|discriminate].
    destruct (_ && _) in join; [|discriminate]. now inversion join. }
  split; [rewrite effect; now left|]. split; [assumption|]. split; [assumption|].
  rewrite effect. split; [exact sum|]. split; [exact kept|].
  intros trace later replay. exact (proj2 (expired trace later replay)).
Qed.

Lemma preserves_joins d h s cmd t :
  step d h s cmd = Some t -> incl (joined s) (joined t).
Proof.
  unfold step. destruct (handle_valid _ _); [|discriminate].
  destruct cmd; repeat match goal with
  | |- context [take_req ?k ?xs] => destruct (take_req k xs) as [[? ?]|]; try discriminate
  | |- context [execute ?a ?m ?op ?n] => destruct (execute a m op n) as [[? ?]|]; try discriminate
  | |- context [match ?x with Some _ => _ | None => _ end] => destruct x; try discriminate
  | |- context [if ?b then _ else _] => destruct b; try discriminate
  end; intro ok; inversion ok; subst; cbn [joined]; intros j member; auto. now right.
Qed.

Lemma joined_later d s ops t : run d s ops = Some t -> incl (joined s) (joined t).
Proof.
  revert s. induction ops as [|[h cmd] ops ih]; intros s ok.
  - inversion ok. apply incl_refl.
  - cbn [run] in ok. destruct (step _ _ _ _) as [next|] eqn:moved; [|discriminate].
    eapply incl_tran; [exact (preserves_joins _ _ _ _ _ moved)|now apply ih].
Qed.

Lemma suffix d s prefix suffix mid final :
  run d s prefix = Some mid -> run d s (prefix ++ suffix) = Some final ->
  run d mid suffix = Some final.
Proof.
  revert s. induction prefix as [|[h cmd] more ih]; intros s before full.
  - inversion before; subst. exact full.
  - cbn [run app] in before, full. destruct (step _ _ _ _) as [next|] eqn:ok; [|discriminate].
    exact (ih _ before full).
Qed.

(* At every prefix of a successful collection the original request remains
   unjoined. Seeing another worker's commit never justifies reset or replay. *)
Theorem while_pending d p prefix rest mid peers previous count writer next :
  Valid d (ledger p) -> In (key p) (closed (ledger p)) ->
  run d (ledger p) prefix = Some mid ->
  collect d p (prefix ++ rest) peers previous count = Some (writer, next) ->
  In (key p) (closed mid) /\ ~ In (key p) (joined mid) /\
  retire d mid = None /\
  (forall h n old, step d h mid (Commit (key p) n old) = None).
Proof.
  intros safe known part. unfold collect.
  destruct (run d (ledger p) (prefix ++ rest)) as [other|] eqn:all; [|discriminate].
  destruct (publication_run _ _); [|discriminate].
  destruct (acknowledge _ _ _ _); [|discriminate].
  destruct (step _ _ _ _) eqn:join; [|discriminate]. intro ok.
  destruct (history _ _ _ _ safe part) as [inv [_ [_ [_ [done _]]]]].
  assert (present : In (key p) (closed mid)).
  { rewrite done. apply in_or_app. now right. }
  assert (not_joined : ~ In (key p) (joined mid)).
  { intro collected_early.
    pose proof (joined_later _ _ _ _ (suffix _ _ _ _ _ _ part all) _ collected_early) as spent.
    unfold step in join. destruct (handle_valid _ _) in join; [|discriminate].
    rewrite (proj2 (mem_nat_In _ _) spent) in join. cbn [negb] in join. rewrite andb_false_r in join. discriminate. }
  split; [assumption|]. split; [assumption|]. split.
  - destruct (retire d mid) as [out|] eqn:reset; [|reflexivity].
    apply joined_reset in reset as [_ [joined_all _]]; [|assumption].
    exfalso. now apply not_joined, joined_all.
  - intros h n old. unfold step. destruct (handle_valid _ _); [|reflexivity].
    destruct (take_req _ _) as [[tok tokens]|] eqn:found; [|reflexivity].
    destruct (take_req_sound _ _ _ _ found) as [same [member _]].
    exfalso. apply (separate _ _ inv tok member). now rewrite same.
Qed.

Theorem service d h initial b xs retired k s old p traffic peers previous count writer next :
  storage_valid b -> Valid d initial ->
  consume d h initial b xs retired k s old = Some p ->
  collect d p traffic peers previous count = Some (writer, next) ->
  old = cc_committed (cell initial) /\ payload p = xs /\
  storage_event (slot_data writer) = S (storage_event b) /\
  slot_mode writer = PrivatePacket true /\ In k (joined next) /\
  retire d (ledger p) = None /\
  observe d (bank next) = Some (old + N.of_nat (length xs) + credits traffic)%N /\
  frame d (bank initial) (bank next).
Proof.
  intros good safe got done.
  destruct (charged _ _ _ _ _ _ _ _ _ _ good safe got)
    as [_ [ticket [data [live [new [seen [charged_bytes [kept [inv [_ [_ wait]]]]]]]]]]].
  rewrite <- ticket in live.
  destruct (collected _ _ _ _ _ _ _ _ inv live done)
    as [_ [_ [private [same [joined_key [valid_next [_ [sum [framed' _]]]]]]]]].
  rewrite ticket in joined_key. rewrite same, new.
  pose proof (CounterHistory.represented _ _ inv) as now_read.
  pose proof (CounterHistory.represented _ _ valid_next) as after_read.
  unfold represents in now_read, after_read.
  rewrite now_read in charged_bytes. injection charged_bytes as eq.
  split; [assumption|]. split; [assumption|]. split; [reflexivity|].
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [now rewrite after_read, sum, eq|].
  intros q away. destruct (kept q away), (framed' q away). split; congruence.
Qed.

Definition packet := mkPacketStorage 7 4 [9; 9; 9; 9].
Definition work :=
  [(a, Issue 2 2); (b, Issue 4 3)].
Definition invoke tasks data k timing old :=
  match run example initial tasks with
  | Some outstanding => consume example a outstanding packet data [] k timing old
  | None => None
  end.
Definition active := invoke work [1; 2] 2 (together 4) 0.
Definition finish traffic peers n :=
  match active with Some p => collect example p traffic peers old_packet n | None => None end.

Example combined_client :
  match finish [(b, Commit 4 3 2); (b, Join 4)] [AcquirePayload 3; ReleasePayload 3] 3 with
  | Some (writer, final) =>
      slot_mode writer = PrivatePacket true /\
      storage_bytes (slot_data writer) = [1; 2; 9; 9] /\
      observe example (bank final) = Some 5%N /\
      joined final = [2; 4] /\
      match retire example final with
      | Some cleared => observe example (bank cleared) = Some 0%N
      | None => False
      end
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example refused_compositions :
  invoke work [1; 2] 2 (together 3) 0 = None /\
  invoke work [1; 2] 2 (schedule 4 4 (fun _ => 1)) 0 = None /\
  invoke work [1] 2 (together 4) 0 = None /\
  invoke work [1; 2] 2 (together 4) 3 = None /\
  invoke [(a, Issue 3 2)] [1; 2] 3 (together 4) 0 = None /\
  invoke (work ++ [(a, Cancel 2 2)]) [1; 2] 2 (together 4) 0 = None /\
  finish [] [] 2 = None /\
  finish [] [AcquirePayload 3] 3 = None /\
  finish [] [ReleasePayload 2; AcquirePayload 2] 3 = None /\
  finish [(a, Join 2)] [] 3 = None /\
  finish [(b, Commit 4 3 0)] [] 3 = None /\
  finish [(a, Commit 2 2 2)] [] 3 = None.
Proof. vm_compute. repeat split; reflexivity. Qed.

End CounterPublication.
