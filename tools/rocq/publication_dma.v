(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.NArith Lia.
Require Import arena_systems_trial mutation_cell_laws.
Import ListNotations ArenaSystemsTrial MutationCellLaws.

Module PublicationDma.

(* One queue uses odd packet tickets for arena submissions. A completion
   names both the submitted device view and the packet it came from. *)
Definition ticket g := S (2 * Nat.pred g).
Record Receipt := receipt { serial : nat; revision : nat; offset : nat; extent : nat }.
Definition payload b := firstn (storage_length b) (storage_bytes b).

Definition submit a s off align ready :=
  let b := slot_data s in
  if (storage_length b <=? length (storage_bytes b)) && bytes_valid (storage_bytes b) then
    match arena_submit_device_u32 a off (storage_length b) align ready with
    | SubmitFailed _ => None
    | SubmitOk g a' =>
        if ticket g <? 8 then
          match publication_step s (AcquirePayload (ticket g)) with
          | None => None
          | Some s' => Some (a', s', receipt g (storage_event b) off (storage_length b))
          end
        else None
    end
  else None.

Definition holds a s r :=
  generation a = serial r /\
  (exists align, device_grant a = Some (mkAllocView (offset r) (extent r) align)) /\
  storage_event (slot_data s) = revision r /\ storage_length (slot_data s) = extent r /\
  ticket_live s (ticket (serial r)).

Lemma submit_generation a off n align ready g next :
  arena_submit_device a off n align ready = SubmitOk g next -> generation next = g.
Proof.
  unfold arena_submit_device.
  repeat match goal with |- context [if ?b then _ else _] => destruct b; try discriminate end.
  intro H. inversion H. reflexivity.
Qed.

Theorem issued a s off align ready a' s' r :
  submit a s off align ready = Some (a', s', r) ->
  holds a' s' r /\ storage_valid (slot_data s) /\ slot_data s' = slot_data s /\
  serial r = S (generation a) /\ (N.of_nat (serial r) <= device_generation_max)%N /\
  ticket (serial r) < 8 /\ packet_readable (slot_mode s') (Some (ticket (serial r))) = false /\
  offset r = off /\ extent r = length (payload (slot_data s)) /\ 0 < extent r /\
  (base a + off) mod align = 0 /\ off + extent r <= capacity a /\
  Forall (fun v => av_size v = 0 \/ ranges_disjoint (av_offset v) (av_size v) off (extent r))
         (active_allocs a).
Proof.
  unfold submit. destruct (_ && _) eqn:valid; [|discriminate].
  destruct (arena_submit_device_u32 _ _ _ _ _) as [g next|] eqn:grant; [|discriminate].
  destruct (ticket g <? 8) eqn:fits; [|discriminate].
  destruct (publication_step _ _) as [out|] eqn:loan; [|discriminate].
  intro ok. inversion ok; subst a' s' r.
  apply andb_true_iff in valid as [size octets]. apply Nat.leb_le in size.
  apply Nat.ltb_lt in fits.
  pose proof (u32_device_submission_generation_increases_without_wrap _ _ _ _ _ _ _ grant)
    as [succ [_ bound]].
  unfold arena_submit_device_u32 in grant. destruct (_ <? _)%N in grant; [|discriminate].
  pose proof (submit_generation _ _ _ _ _ _ _ grant) as epoch.
  apply successful_device_submission_records_disjoint_extent in grant
    as [_ [view [positive [_ [aligned [within frame]]]]]].
  apply mut_publication_grant in loan as [stable [live [_ access]]].
  assert (Nat.even (ticket g) = false) as odd.
  { unfold ticket. rewrite Nat.even_succ, Nat.odd_mul. reflexivity. }
  rewrite odd in access. unfold holds, storage_valid, payload.
  cbn [serial revision offset extent]. rewrite stable, length_firstn, Nat.min_l by assumption.
  repeat split; eauto.
Qed.

Definition matches a s r :=
  match device_grant a with
  | None => false
  | Some v => (serial r =? generation a) && (revision r =? storage_event (slot_data s)) &&
              (offset r =? av_offset v) && (extent r =? av_size v) &&
              (extent r =? storage_length (slot_data s))
  end.

(* Confirmation is a device premise. Cancellation alone supplies none. *)
Definition complete a s r confirmed :=
  if confirmed && matches a s r then
    match publication_step s (ReleasePayload (ticket (serial r))) with
    | Some s' => Some (arena_complete_device a (serial r), s')
    | None => None
    end
  else None.

Theorem completion_exact a s r :
  holds a s r -> forall seen confirmed,
  (exists a' s', complete a s seen confirmed = Some (a', s')) <->
  confirmed = true /\ seen = r.
Proof.
  intros [gen [[al view] [event [size live]]]] [g e off n] confirmed.
  unfold complete, matches. rewrite view, gen, event, size. cbn [serial revision offset extent av_offset av_size].
  split.
  - intros [a' [s' ok]]. destruct (_ && _) eqn:ok_guard; [|discriminate].
    rewrite !andb_true_iff, !Nat.eqb_eq in ok_guard.
    destruct ok_guard as [C [[[[-> ->] ->] ->] _]]. destruct r. auto.
  - intros [-> eq]. subst r. cbn [serial].
    rewrite !Nat.eqb_refl. unfold ticket_live in live. unfold publication_step.
    destruct (slot_mode s) as [|hs]; [contradiction|].
    cbn [serial] in live. rewrite (proj2 (mem_nat_In _ _) live). do 2 eexists. reflexivity.
Qed.

Theorem confirmed_retirement a s r a' s' :
  holds a s r -> complete a s r true = Some (a', s') ->
  device_grant a' = None /\ generation a' = serial r /\ slot_data s' = slot_data s /\
  forall ops final, publication_run s' ops = Some final ->
    publication_step final (AcquirePayload (ticket (serial r))) = None /\
    publication_step final (ReleasePayload (ticket (serial r))) = None.
Proof.
  intros [gen [[al view] _]]. unfold complete.
  destruct (_ && _); [|discriminate]. destruct (publication_step _ _) as [out|] eqn:released;
    [|discriminate]. intro E. inversion E; subst a' s'.
  unfold arena_complete_device, device_grant_live. rewrite view, gen, Nat.eqb_refl.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - unfold publication_step in released. destruct (slot_mode s); [discriminate|].
    destruct (mem_nat _ _) in released; [|discriminate]. inversion released. reflexivity.
  - intros ops final run.
    assert (publication_run s (ReleasePayload (ticket (serial r)) :: ops) = Some final) as full.
    { cbn [publication_run]. now rewrite released. }
    apply mut_ticket_retirement in full. tauto.
Qed.

(* These are exactly the state changes available during a transfer.
   Refused completion and cancellation can interleave with CPU readers. *)
Inductive pending (r : Receipt) : ArenaState -> PacketSlot -> ArenaState -> PacketSlot -> Prop :=
| unchanged a s : pending r a s a s
| cancel a s a' s' : pending r (arena_cancel_device a) s a' s' -> pending r a s a' s'
| rejected a s seen confirmed a' s' :
    complete a s seen confirmed = None -> pending r a s a' s' -> pending r a s a' s'
| other a s op mid a' s' :
    op <> ReleasePayload (ticket (serial r)) ->
    publication_step s op = Some mid -> pending r a mid a' s' -> pending r a s a' s'.

Theorem stable_until_completion r a s a' s' :
  pending r a s a' s' -> holds a s r ->
  holds a' s' r /\ slot_data s' = slot_data s /\ base a' = base a /\
  capacity a' = capacity a /\ device_grant a' = device_grant a.
Proof.
  intro run. induction run as [a s|a s a' s' _ IH|a s seen c a' s' _ _ IH|a s op mid a' s' no step _ IH].
  - auto.
  - unfold arena_cancel_device, device_grant_live in IH.
    intros [gen [[al view] rest]]. rewrite view in IH.
    rewrite view. apply IH. split; [exact gen|]. split; [exists al; reflexivity|exact rest].
  - exact IH.
  - intros [gen [view [event [size live]]]].
    assert (publication_run s [op] = Some mid) as one by (cbn [publication_run]; now rewrite step).
    destruct (mut_hold_stability _ _ _ _ one live) as [still [stable _]]; [cbn; intuition|].
    rewrite <- stable. apply IH. unfold holds. rewrite stable. auto.
Qed.

Theorem blocked a s r :
  holds a s r ->
  arena_try_reset a = None /\ publication_step s ReclaimPayload = None /\
  (forall xs, publication_step s (StorePayload xs) = None).
Proof.
  intros [_ [[al view] [_ [_ live]]]].
  split; [apply reset_refused_while_grant_live; unfold device_grant_live; now rewrite view|].
  exact (proj2 (proj2 (proj2 (mut_hold_stability _ [] s s eq_refl live ltac:(auto))))).
Qed.

Theorem reissue old a s off align ready a' s' r :
  serial old <= generation a -> submit a s off align ready = Some (a', s', r) ->
  forall a'' s'', pending r a' s' a'' s'' -> complete a'' s'' old true = None.
Proof.
  intros older ok a'' s'' wait.
  apply issued in ok as [H [_ [_ [gen _]]]].
  destruct (stable_until_completion _ _ _ _ _ wait H) as [still _].
  destruct (complete a'' s'' old true) as [[x y]|] eqn:E; [|reflexivity].
  assert (exists x y, complete a'' s'' old true = Some (x, y)) as done by eauto.
  apply (completion_exact _ _ _ still) in done as [_ ->]. lia.
Qed.

Definition stage (before : nat -> nat) off (b : PacketStorage) q :=
  if (off <=? q) && (q <? off + storage_length b)
  then nth (q - off) (storage_bytes b) 0
  else before q.

(* The submitted range contains the immutable prefix, including when a
   shorter replacement left a nonzero tail in both allocations. *)
Theorem staged_bytes before a s off al ready a' s' r a'' s'' :
  submit a s off al ready = Some (a', s', r) ->
  pending r a' s' a'' s'' ->
  let after := stage before off (slot_data s) in
  map (fun i => after (offset r + i)) (seq 0 (extent r)) = payload (slot_data s'') /\
  (forall q, q < offset r \/ offset r + extent r <= q -> after q = before q).
Proof.
  intros issue wait. apply issued in issue as [H [[size _] [same [_ [_ [_ [_ [start _]]]]]]]].
  destruct (stable_until_completion _ _ _ _ _ wait H) as [still [unchanged _]].
  destruct H as [_ [_ [_ len]]]. destruct len as [len _].
  rewrite same in len. rewrite unchanged, same, start, <- len. cbv zeta. split.
  - unfold payload. rewrite <- prefix_by_index by assumption.
    apply map_ext_in. intros i inside. apply in_seq in inside. unfold stage.
    rewrite (proj2 (Nat.leb_le off (off+i)) ltac:(lia)),
            (proj2 (Nat.ltb_lt (off+i) (off+storage_length (slot_data s))) ltac:(lia)).
    replace (off + i - off) with i by lia. reflexivity.
  - intros q outside. unfold stage. destruct (_ && _) eqn:in_range; [|reflexivity].
    rewrite andb_true_iff, Nat.leb_le, Nat.ltb_lt in in_range. lia.
Qed.

Theorem joint_reuse a s r :
  holds a s r -> active_allocs a = [] -> slot_mode s = PublishedPacket [ticket (serial r)] ->
  exists done released reset writer,
    complete a s r true = Some (done, released) /\
    arena_try_reset (arena_pass_release_gate done) = Some reset /\
    generation reset = serial r /\ publication_step released ReclaimPayload = Some writer /\
    slot_data writer = slot_data s /\ slot_mode writer = PrivatePacket true /\
    In (ticket (serial r)) (slot_retired writer).
Proof.
  intros H empty only.
  destruct (proj2 (completion_exact _ _ _ H r true) (conj eq_refl eq_refl))
    as [done [released finish]].
  destruct H as [gen [[al view] _]].
  exists done, released. do 2 eexists. split; [exact finish|].
  unfold complete in finish. destruct (_ && _) in finish; [|discriminate].
  unfold publication_step in finish. rewrite only in finish.
  cbn [mem_nat remove] in finish. rewrite Nat.eqb_refl in finish.
  destruct (Nat.eq_dec (ticket (serial r)) (ticket (serial r))); [|contradiction].
  inversion finish; subst done released.
  unfold arena_complete_device, arena_pass_release_gate, arena_try_reset, device_grant_live.
  rewrite view, gen, Nat.eqb_refl. cbn. rewrite empty.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. left. reflexivity.
Qed.

Example cancelled_transfer :
  let s := mkPacketSlot (mkPacketStorage 2 1 [9;2;3;4]) (PublishedPacket [0]) [] in
  match submit (init_arena 0 16) s 4 1 true with
  | None => False
  | Some (a, p, r) =>
    let b := arena_cancel_device a in
    r = receipt 1 2 4 1 /\ complete b p r false = None /\
    complete b p (receipt 1 2 4 4) true = None /\ arena_try_reset b = None /\
    match complete b p r true with
    | Some (done, q) => device_grant done = None /\ publication_step q ReclaimPayload = None /\
        publication_run q [ReleasePayload 0; ReclaimPayload] =
          Some (mkPacketSlot (slot_data s) (PrivatePacket true) [0;1])
    | None => False end
  end.
Proof. repeat split; reflexivity. Qed.

End PublicationDma.
