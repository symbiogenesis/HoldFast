(* SPDX-License-Identifier: Apache-2.0 *)
(* [Submission contract](../../docs/language/systems-profile.md#device-ownership-across-a-foreign-boundary).
   A protected driver binds an allocation identity, a device address and
   a receipt to each doorbell. The scan sees only a shared read mapping.
   Device confirmation means quiescence. The queue supplies authentic events. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import mutation_cell_laws arena_systems_trial publication_dma find_byte find_byte_blocks.
Import ListNotations MutationCellLaws ArenaSystemsTrial FindByte SearchBlocks.
Module SearchDevice.
Module D := PublicationDma.

Record Binding := binding {
  identity : nat;
  origin : nat;
  span : nat
}.
Record Message := message {
  allocation : nat;
  pointer : nat;
  grant : D.Receipt;
  drained : bool
}.

Definition visible (bank : nat -> nat) r :=
  map (fun i => bank (D.offset r + i)) (seq 0 (D.extent r)).

(* Publish may expose prior writes. A subsequent write invalidates the
   barrier, even when it writes the same byte. The doorbell compares the
   proposed mapping and descriptor before allowing an external access. *)
Inductive Event := Store (address value : nat) | Publish | Ring (id addr count : nat).
Record State := state { data : nat -> nat; clean : bool; sent : bool }.

Definition step m r s e :=
  if sent s then None else
  match e with
  | Store p v =>
      if (D.offset r <=? p) && (p <? D.offset r + D.extent r) && (v <? 256)
      then Some (state (fun q => if q =? p then v else data s q) false false)
      else None
  | Publish => Some (state (data s) true false)
  | Ring id addr count =>
      if clean s && (id =? identity m) && (addr =? origin m + D.offset r) &&
         (count =? D.extent r) && (D.offset r + count <=? span m)
      then Some (state (data s) true true) else None
  end.

Fixpoint replay m r s es :=
  match es with
  | [] => Some s
  | e::more => match step m r s e with None => None | Some t => replay m r t more end
  end.

Lemma frame m r es s t q :
  replay m r s es = Some t ->
  q < D.offset r \/ D.offset r + D.extent r <= q ->
  data t q = data s q.
Proof.
  revert s. induction es as [|e es IH]; intros s R outside.
  - now inversion R.
  - cbn [replay] in R. destruct (step _ _ _ _) as [mid|] eqn:E; [|discriminate].
    rewrite (IH _ R outside). unfold step in E. destruct (sent s); [discriminate|].
    destruct e as [p v| |id addr count]; try destruct (_ && _) eqn:C; try discriminate;
      inversion E; subst; cbn [data]; try reflexivity.
    rewrite !andb_true_iff, Nat.leb_le, !Nat.ltb_lt in C.
    now rewrite (proj2 (Nat.eqb_neq q p) ltac:(lia)).
Qed.

Lemma ordered m r s id addr count t :
  step m r s (Ring id addr count) = Some t ->
  clean s = true /\ sent s = false /\ sent t = true /\ data t = data s /\
  id = identity m /\ addr = origin m + D.offset r /\ count = D.extent r /\
  D.offset r + count <= span m /\ forall e, step m r t e = None.
Proof.
  unfold step. destruct (sent s); [discriminate|]. destruct (_ && _) eqn:C; [|discriminate].
  rewrite !andb_true_iff, !Nat.eqb_eq, Nat.leb_le in C.
  intro H. inversion H. cbn [sent data]. intuition.
Qed.

Definition ring m r bank payload :=
  if list_eq_dec Nat.eq_dec (visible bank r) payload
  then replay m r (state bank false false)
      [Publish; Ring (identity m) (origin m + D.offset r) (D.extent r)]
  else None.

Theorem delivered code m limit before a s off al ready a' s' r z u feature key :
  code = body -> key < 256 -> origin m + span m <= limit -> capacity a <= span m ->
  D.submit a s off al ready = Some (a',s',r) -> D.pending r a' s' z u ->
  let bank := D.stage before off (slot_data s) in
  let payload := D.payload (slot_data u) in
  exists active out,
    ring m r bank payload = Some active /\ sent active = true /\
    invoke code 0 feature (key mod 256) (visible (data active) r) = Some out /\
    x0 out = first key payload /\ retired out <= 7 * D.extent r + 26 /\
    traffic (loads out) <= D.extent r + 32 /\
    (forall p w, In (p,w) (loads out) ->
      p+w <= D.extent r /\ origin m + D.offset r + p + w <= limit) /\
    (forall q, q < D.offset r \/ D.offset r + D.extent r <= q -> data active q = before q) /\
    arena_try_reset z = None.
Proof.
  intros exact_code byte_key limit_ok size issue pending bank payload.
  destruct (D.staged_bytes before _ _ _ _ _ _ _ _ _ _ issue pending) as [seen outside].
  change (visible bank r = payload) in seen.
  pose proof (D.issued _ _ _ _ _ _ _ _ issue) as
    [live [_ [_ [_ [_ [_ [_ [start [_ [_ [_ [room _]]]]]]]]]]]].
  destruct (D.stable_until_completion _ _ _ _ _ pending live) as [still _].
  pose proof (proj1 (D.blocked _ _ _ still)) as blocked.
  assert (len : length payload = D.extent r).
  { rewrite <- seen. unfold visible. now rewrite length_map, length_seq. }
  assert (within : (D.offset r + D.extent r <=? span m) = true) by (apply Nat.leb_le; lia).
  destruct (selection 0 feature key payload ltac:(left; lia)) as [res [run_eq [first_eq [safe [_ cost]]]]].
  destruct (simulation code 0 feature key payload exact_code) as [out [exec [match_eq bound]]].
  rewrite run_eq in match_eq. destruct match_eq as [index_eq [_ loads_eq]].
  exists (state bank true true), out. split.
  - unfold ring. destruct (list_eq_dec _ _ _); [|contradiction].
    cbn [replay step sent clean data]. rewrite !Nat.eqb_refl, within. reflexivity.
  - cbn [sent data]. rewrite (Nat.mod_small key 256 byte_key), seen, exec, index_eq, first_eq, loads_eq.
    rewrite len in safe, cost, bound. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [exact bound|]. split; [exact cost|]. split; [|auto].
    intros p w access. unfold in_bounds in safe. rewrite Forall_forall in safe.
    specialize (safe _ access). cbn in safe. lia.
Qed.

(* Consume one read-to-clear register per poll. Samples in the suffix
   belong to the caller after a successful match. *)
Definition pop m a s e :=
  if (allocation e =? identity m) && (pointer e =? origin m + D.offset (grant e))
  then D.complete a s (grant e) (drained e)
  else None.

Fixpoint poll m a s events :=
  match events with
  | [] => (0,None,[])
  | e::rest =>
      match pop m a s e with
      | Some done => (1,Some done,rest)
      | None => let '(n,res,leftover) := poll m a s rest in (S n,res,leftover)
      end
  end.

Definition confirmation m r := message (identity m) (origin m + D.offset r) r true.

Theorem exact m a s r e :
  D.holds a s r -> ((exists done, pop m a s e = Some done) <-> e = confirmation m r).
Proof.
  intro live. destruct e as [id ptr rec clear]. unfold pop. cbn [allocation pointer grant drained].
  split.
  - intros [[done p] H]. destruct (_ && _) eqn:E; [|discriminate].
    rewrite andb_true_iff, !Nat.eqb_eq in E. destruct E as [-> ->].
    destruct (proj1 (D.completion_exact _ _ _ live rec clear) (ex_intro _ done (ex_intro _ p H)))
      as [-> ->]. reflexivity.
  - unfold confirmation. intro E. inversion E. subst. rewrite !Nat.eqb_refl.
    destruct (proj2 (D.completion_exact _ _ _ live r true) (conj eq_refl eq_refl))
      as [done [p H]]. now exists (done,p).
Qed.

Theorem stale m a s r prefix suffix :
  D.holds a s r -> ~ In (confirmation m r) prefix ->
  poll m a s (prefix ++ suffix) =
    let '(n,res,rest) := poll m a s suffix in (length prefix + n,res,rest).
Proof.
  intro live. induction prefix as [|e es IH]; intro no.
  - cbn [app length]. now destruct (poll m a s suffix) as [[n opt] rest].
  - cbn [poll app]. destruct (pop _ _ _ _) eqn:P.
    + exfalso. apply no. left. apply (exact _ _ _ _ _ live). eauto.
    + rewrite IH by (intro H; apply no; now right).
      now destruct (poll m a s suffix) as [[n opt] rest].
Qed.

Theorem timeout m a s r es :
  D.holds a s r -> ~ In (confirmation m r) es ->
  poll m a s es = (length es,None,[]) /\ arena_try_reset a = None /\
    publication_step s ReclaimPayload = None.
Proof.
  intros live missing. pose proof (stale m a s r es [] live missing) as H.
  rewrite app_nil_r in H. cbn [poll] in H. rewrite Nat.add_0_r in H.
  destruct (D.blocked _ _ _ live) as [A [B _]]. auto.
Qed.

Theorem release m a s r es tail :
  D.holds a s r -> ~ In (confirmation m r) es ->
  exists done p, poll m a s (es ++ confirmation m r :: tail) = (S (length es),Some (done,p),tail) /\
    device_grant done = None /\ slot_data p = slot_data s /\
    (forall later, pop m done p later = None).
Proof.
  intros live missing.
  destruct (proj2 (D.completion_exact _ _ _ live r true) (conj eq_refl eq_refl)) as [done [p H]].
  destruct (D.confirmed_retirement _ _ _ _ _ live H) as [empty [_ [same _]]].
  exists done,p. split.
  - rewrite (stale _ _ _ _ _ _ live missing).
    cbn [poll]. unfold pop, confirmation.
    cbn [allocation pointer grant drained]. rewrite !Nat.eqb_refl, H. cbn. now rewrite Nat.add_1_r.
  - split; [assumption|]. split; [assumption|]. intro later.
    unfold pop, D.complete, D.matches. rewrite empty. now destruct (_ && _), (drained later).
Qed.

(* A delayed record cannot free replacement backing even when the new
   mapping has exactly the old numerical address and byte length. *)
Theorem reuse m prior old a s off al ready a' s' r z u :
  (identity prior <> identity m \/ D.serial old <= generation a) ->
  D.submit a s off al ready = Some (a',s',r) -> D.pending r a' s' z u ->
  pop m z u (confirmation prior old) = None.
Proof.
  intros changed issue pending.
  destruct (D.issued _ _ _ _ _ _ _ _ issue) as [live [_ [_ [next _]]]].
  destruct (D.stable_until_completion _ _ _ _ _ pending live) as [still _].
  destruct (pop _ _ _ _) as [value|] eqn:P; [|reflexivity].
  assert (same : confirmation prior old = confirmation m r).
  { apply (exact _ _ _ _ _ still). eauto. }
  unfold confirmation in same. injection same as id addr eq. subst old. lia.
Qed.

Example controls :
  let m := binding 9 128 64 in
  let r := D.receipt 1 5 4 32 in
  let s := state (fun _ => 0) false false in
  let send := Ring 9 132 32 in
  let slot := mkPacketSlot (mkPacketStorage 5 32 (repeat 7 32 ++ [2])) (PublishedPacket [0]) [] in
  replay m r s [send] = None /\
  replay m r s [Publish; Store 4 7; send] = None /\
  replay m r s [Publish; Ring 8 132 32] = None /\
  replay m r s [Publish; Ring 9 133 32] = None /\
  replay m r s [Publish; Ring 9 132 33] = None /\
  replay m r s [Publish; send; send] = None /\
  ring m r (data s) (repeat 7 32) = None /\
  match D.submit (init_arena 0 64) slot 4 4 true with
  | Some (a,p,issued) =>
    let z := arena_cancel_device a in
    let ok := confirmation m issued in
    let stale_events := [message 8 132 r true; message 9 133 r true;
      message 9 132 r false; message 9 132 (D.receipt 0 5 4 32) true] in
    issued = r /\ poll m z p stale_events = (4,None,[]) /\
    match poll m z p (stale_events ++ [ok;ok]) with
    | (5,Some (done,q),[last]) => device_grant done = None /\ pop m done q last = None
    | _ => False end
  | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

End SearchDevice.
