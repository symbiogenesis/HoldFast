(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
Require Import mutation_cell_laws.
Import ListNotations.

(* One producer and one consumer with separate memory ranges for data
   and completion. Each observer can see an arbitrary prefix of the
   peer's FIFO buffer. No store-to-load edge is assumed.
   [Publication contract](../../docs/extensions/interior-mutability.md#immutable-publication-and-reclamation) *)
Module PublicationOrder.
Import MutationCellLaws.

Record Image := image { marker : nat; extent : nat; contents : nat -> nat }.
Inductive Write := Byte (index value : nat) | Length (n : nat) | Publish (revision : nat).
Definition apply_write m w :=
  match w with
  | Byte i v => image (marker m) (extent m) (fun j => if j =? i then v else contents m j)
  | Length n => image (marker m) n (contents m)
  | Publish e => image e (extent m) (contents m)
  end.

Fixpoint enqueue i xs :=
  match xs with
  | [] => []
  | x :: more => Byte i x :: enqueue (S i) more
  end.

Definition send e xs := enqueue 0 xs ++ [Length (length xs); Publish e].

Fixpoint drain m writes count :=
  match count, writes with
  | S n, w :: more => drain (apply_write m w) more n
  | _, _ => m
  end.

Lemma marker_at i xs n e k m :
  marker (drain m (enqueue i xs ++ [Length n; Publish e]) k) =
    if length xs + 2 <=? k then e else marker m.
Proof.
  revert k i m. induction xs as [|x xs ih]; intros k i m.
  - destruct k as [|[|k]]; [reflexivity|reflexivity|]. destruct k; reflexivity.
  - destruct k as [|k]; [reflexivity|].
    cbn [enqueue app drain length]. rewrite ih. reflexivity.
Qed.

Theorem visibility m e xs k : marker m <> e ->
  (marker (drain m (send e xs) k) = e <-> length xs + 2 <= k).
Proof.
  intro fresh. unfold send. rewrite marker_at. destruct (Nat.leb_spec0 (length xs + 2) k); intuition lia.
Qed.

(* The value of any byte after the entire buffer drains. The suffix,
   including old nonzero bytes left by a shorter message, is framed. *)
Lemma after_flush i xs n e k m :
  length xs + 2 <= k ->
  let after := drain m (enqueue i xs ++ [Length n; Publish e]) k in
  extent after = n /\
  (forall j, j < length xs -> contents after (i + j) = nth j xs 0) /\
  (forall j, j < i \/ i + length xs <= j -> contents after j = contents m j).
Proof.
  revert k i m. induction xs as [|x xs ih]; intros k i m enough.
  - destruct k as [|[|[|k]]]; cbn in enough; try lia; cbn; intuition lia.
  - destruct k as [|k]; [lia|].
    cbn [enqueue app drain]. cbn [length] in enough.
    destruct (ih k (S i) (apply_write m (Byte i x)) ltac:(lia)) as [size [data keep]].
    split; [assumption|]. split.
    + intros [|j] inside.
      * rewrite Nat.add_0_r, keep by lia. cbn [apply_write contents]. now rewrite Nat.eqb_refl.
      * replace (i + S j) with (S i + j) by lia. apply data. cbn [length] in inside. lia.
    + intros j away. cbn [length] in away. rewrite keep by lia.
      cbn [apply_write contents]. destruct (Nat.eqb_spec j i); [lia|reflexivity].
Qed.

(* Counts are the number of stores visible at each separate load.
   The observation never uses its own pending stores as peer evidence. *)
Record Schedule := schedule { poll : nat; size_load : nat; data_load : nat -> nat }.
Definition ordered s n :=
  poll s <= size_load s /\ forall i, i < n -> size_load s <= data_load s i.
Definition receive m writes e s :=
  if marker (drain m writes (poll s)) =? e then
    let n := extent (drain m writes (size_load s)) in
    Some (map (fun i => contents (drain m writes (data_load s i)) i) (seq 0 n))
  else None.

Theorem coherent m e xs s :
  marker m <> e -> ordered s (length xs) ->
  receive m (send e xs) e s = if length xs + 2 <=? poll s then Some xs else None.
Proof.
  intros fresh [size_order data_order].
  unfold receive. destruct (Nat.leb_spec0 (length xs + 2) (poll s)) as [ready|early].
  - rewrite (proj2 (visibility _ _ _ _ fresh) ready), Nat.eqb_refl.
    unfold send. rewrite (proj1 (after_flush 0 xs (length xs) e (size_load s) m ltac:(lia))).
    f_equal. transitivity (map (fun i => nth i xs 0) (seq 0 (length xs))).
    + apply map_ext_in. intros i index. apply in_seq in index as [_ inside].
      specialize (data_order i inside).
      exact (proj1 (proj2 (after_flush 0 xs (length xs) e (data_load s i) m ltac:(lia))) i inside).
    + rewrite prefix_by_index by lia. apply firstn_all.
  - destruct (Nat.eqb_spec (marker (drain m (send e xs) (poll s))) e) as [seen|]; [|reflexivity].
    apply (visibility _ _ _ _ fresh) in seen. lia.
Qed.

Definition backing b :=
  image (storage_event b) (storage_length b) (fun i => nth i (storage_bytes b) 0).

Lemma nth_skipn n i (xs : list nat) : nth i (skipn n xs) 0 = nth (n + i) xs 0.
Proof.
  revert xs. induction n as [|n ih]; intros [|x xs]; try reflexivity.
  - cbn. now destruct i.
  - apply ih.
Qed.

Theorem represented b xs b' k :
  store_payload b xs = Some b' ->
  length xs + 2 <= k ->
  let seen := drain (backing b) (send (storage_event b') xs) k in
  marker seen = storage_event b' /\ extent seen = storage_length b' /\
  (forall i, contents seen i = nth i (storage_bytes b') 0).
Proof.
  unfold store_payload. destruct (_ && _); [|discriminate]. intros ok enough.
  inversion ok; subst b'. cbn [storage_event storage_length storage_bytes].
  destruct (after_flush 0 xs (length xs) (S (storage_event b)) k (backing b) enough)
    as [size [data keep]].
  split; [apply visibility; [cbn [backing marker]; lia|assumption]|].
  split; [exact size|]. intros i. unfold send.
  destruct (Nat.lt_ge_cases i (length xs)) as [inside|away].
  - rewrite app_nth1 by assumption. exact (data i inside).
  - rewrite keep by lia. rewrite app_nth2 by assumption.
    rewrite nth_skipn. replace (length xs + (i - length xs)) with i by lia. reflexivity.
Qed.

(* Connect independent physical samples to the loaned bytes in the
   existing [packet protocol](mutation_cell_laws.v#mut_publication_copy). *)
Theorem through_reader b xs b' k before held states dst s :
  storage_valid b -> store_payload b xs = Some b' -> slot_data before = b' ->
  publication_step before (AcquirePayload k) = Some held ->
  Nat.even k = true ->
  (forall i, i < length xs -> exists trace, ~ In (ReleasePayload k) trace /\
    publication_run held trace = Some (states i)) ->
  ordered s (length xs) -> length xs + 2 <= poll s ->
  let data := sampled_prefix states (length xs) in
  receive (backing b) (send (storage_event b') xs) (storage_event b') s = Some data /\
  data = xs /\
  copy_packet (stored_packet 0 (slot_data held)) dst =
    if length xs <=? length dst then Some (xs ++ skipn (length xs) dst) else None.
Proof.
  intros valid wrote same took reader while_live order ready.
  destruct (mut_storage_frame _ _ _ valid wrote) as [fit [_ [_ exact_bytes]]].
  destruct (mut_publication_grant _ _ _ took) as [held_data [_ [_ read]]].
  rewrite reader in read. rewrite same in held_data.
  assert (meta : storage_event b' = S (storage_event b) /\ storage_length b' = length xs).
  { unfold store_payload in wrote. destruct (_ && _) in wrote; [|discriminate]. inversion wrote. auto. }
  destruct meta as [revision size].
  assert (valid' : storage_valid (slot_data held)) by (now rewrite held_data).
  pose proof (mut_publication_copy 0 held k states dst valid' read) as copy.
  rewrite held_data, size, exact_bytes in copy.
  destruct (copy while_live) as [_ [equal copied]].
  change (sampled_prefix states (length xs) = xs) in equal.
  cbv zeta. rewrite coherent, (proj2 (Nat.leb_le _ _) ready), equal, held_data, exact_bytes, copied, equal;
    [auto|cbn [backing marker]; lia|exact order].
Qed.

(* The consumer releases a ticket and enqueues a completion in its
   own FIFO. The producer must read the peer's new marker and the exact
   ticket before reclaiming. A device holder delays reclaim independently. *)
Definition acknowledge old s k count :=
  let e := storage_event (slot_data s) in
  if (marker old <? e) && (k <=? 255) && Nat.even k then
    match publication_step s (ReleasePayload k) with
    | None => None
    | Some released =>
        let reply := receive old (send e [k]) e (schedule count count (fun _ => count)) in
        match reply with
        | Some [actual] => if actual =? k then publication_step released ReclaimPayload else None
        | _ => None
        end
    end
  else None.

Theorem reuse_iff old s k count writer :
  acknowledge old s k count = Some writer <->
  marker old < storage_event (slot_data s) /\ k <= 255 /\ Nat.even k = true /\
  3 <= count /\
  exists released,
    publication_step s (ReleasePayload k) = Some released /\
    slot_mode released = PublishedPacket [] /\
    writer = mkPacketSlot (slot_data released) (PrivatePacket true) (slot_retired released).
Proof.
  unfold acknowledge. destruct (_ && _) eqn:checks.
  - rewrite !andb_true_iff, Nat.ltb_lt, Nat.leb_le in checks.
    destruct checks as [[fresh width] cpu].
    destruct (publication_step s (ReleasePayload k)) as [released|] eqn:outcome.
    + rewrite coherent by (unfold ordered; cbn; intuition lia).
      change (length [k] + 2) with 3. cbn [poll]. destruct (Nat.leb_spec0 3 count) as [enough|early].
      * rewrite Nat.eqb_refl, mut_reclaim_quiescent. split.
        -- intros [mode same]. repeat split; try assumption. eauto.
        -- intros [_ [_ [_ [_ [seen [ok rest]]]]]]. inversion ok. now subst.
      * split; [discriminate|]. intros [_ [_ [_ [enough _]]]]. lia.
    + split; [discriminate|]. intros [_ [_ [_ [_ [? [bad _]]]]]]. discriminate.
  - split; [discriminate|]. intros [fresh [width [cpu _]]].
    rewrite (proj2 (Nat.ltb_lt _ _) fresh), (proj2 (Nat.leb_le _ _) width), cpu in checks.
    discriminate.
Qed.

Theorem reuse_exact old s k count writer :
  acknowledge old s k count = Some writer ->
  slot_mode writer = PrivatePacket true /\ slot_data writer = slot_data s /\
  (forall other, ticket_live s other -> other = k) /\
  (forall trace later, publication_run writer trace = Some later ->
    publication_step later (AcquirePayload k) = None /\
    packet_readable (slot_mode later) (Some k) = false).
Proof.
  intro ok. apply reuse_iff in ok as [_ [_ [_ [_ [released [out [empty writer_state]]]]]]].
  assert (reclaim : publication_step released ReclaimPayload = Some writer)
    by (apply mut_reclaim_quiescent; auto).
  assert (kept : slot_data released = slot_data s /\
    forall other, ticket_live s other -> other = k).
  { destruct s as [b [private|holders] retired]; [discriminate|].
    cbn in out. destruct (mem_nat _ _) in out; [|discriminate]. inversion out; subst released.
    cbn in empty. split; [reflexivity|]. intros other live.
    destruct (Nat.eq_dec other k); [assumption|].
    assert (In other (remove Nat.eq_dec k holders)) as present by (apply in_in_remove; [assumption|exact live]).
    injection empty as gone. rewrite gone in present. contradiction. }
  split; [now rewrite writer_state|]. split; [rewrite writer_state; exact (proj1 kept)|].
  split; [exact (proj2 kept)|].
  intros trace later run.
  assert (all_steps : publication_run s (ReleasePayload k :: ReclaimPayload :: trace) = Some later).
  { cbn [publication_run]. now rewrite out, reclaim. }
  apply mut_ticket_retirement in all_steps. tauto.
Qed.

Definition old_packet := backing (mkPacketStorage 7 3 [11; 22; 33; 44]).
Definition reply_slot hs := mkPacketSlot (mkPacketStorage 8 1 [99; 22; 33; 44]) (PublishedPacket hs) [].
Definition together n := schedule n n (fun _ => n).

Example shortened :
  receive old_packet (send 8 [99]) 8 (together 2) = None /\
  receive old_packet (send 8 [99]) 8 (together 3) = Some [99] /\
  contents (drain old_packet (send 8 [99]) 3) 1 = 22 /\
  acknowledge old_packet (reply_slot [2]) 2 2 = None /\
  acknowledge old_packet (reply_slot [2; 3]) 2 3 = None /\
  acknowledge old_packet (reply_slot [3]) 3 3 = None /\
  acknowledge (backing (slot_data (reply_slot []))) (reply_slot [2]) 2 3 = None /\
  acknowledge old_packet (reply_slot [2]) 2 3 =
    Some (mkPacketSlot (slot_data (reply_slot [])) (PrivatePacket true) [2]).
Proof. repeat split; reflexivity. Qed.

(* The same bytes and descriptor yield different observations if a
   publisher moves its marker first, a consumer hoists either load, or
   a replacement repeats a marker. *)
Example ordering_matters :
  receive old_packet [Publish 8; Byte 0 99; Length 1] 8 (together 1) = Some [11; 22; 33] /\
  receive old_packet (send 8 [99]) 8 (schedule 3 0 (fun _ => 3)) = Some [99; 22; 33] /\
  receive old_packet (send 8 [99]) 8 (schedule 3 3 (fun _ => 0)) = Some [11] /\
  receive old_packet (send 7 [99]) 7 (together 0) = Some [11; 22; 33].
Proof. repeat split; reflexivity. Qed.

End PublicationOrder.
