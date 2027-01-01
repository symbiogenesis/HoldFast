(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Sorting.Permutation Bool.Bool Arith.PeanoNat NArith.NArith.
Require Import sync_core packet_caller packet_steps packet_execution packet_history_claim
  packet_storage_reader packet_storage_dispatch packet_privacy.
Import ListNotations.

Module PacketStorageSharing.
Import SyncCore PacketSteps PacketExecution PacketStorageReader PacketStorageDispatch.

Definition loans b := T.state (map fst (active b)).

Section Readers.
Context (out : S.State) (lo hi : N) (cfg : D.Limits).

(* For an arbitrary raw register, including copies made by untrusted
   code, the packed bank cannot be used as a store authority. *)
Theorem confined b t : Matches out lo hi b t ->
  Forall (fun pair =>
    let p := snd pair in
    preserved out p /\ L.confined lo hi (S.expand p) /\
    (forall w r v base, F.bits w 0 7 = 0x23%N ->
      transfer (S.expand p) w r v (S.operand (S.registers p base)) = None))
    (active b).
Proof.
  intros [_ rel _ _ _].
  induction rel as [|[k p] [j s] xs ys [_ [rep [kept limited]]] _ ih]; [constructor|].
  constructor; [|exact ih]. cbn [snd] in *.
  assert (safe : L.confined lo hi (S.expand p)).
  { intro r. now rewrite (S.at_register _ _ rep). }
  split; [exact kept|]. split; [exact safe|exact (W.cannot_store _ _ _ safe)].
Qed.

(* Each successful step executes the matching source loan command,
   isolated consumer instruction or close. *)
Theorem realized s b t old quanta h r a c :
  D.Valid cfg s t old -> Matches out lo hi b t -> step cfg quanta b h r = Some (a,c) ->
  exists u, D.realized t h r a u /\ Matches out lo hi c u /\ loans b = D.delta t /\ loans c = D.delta u.
Proof.
  intros valid match_b executed. pose proof (agreement _ _ _ cfg quanta _ _ h r match_b) as result.
  rewrite executed in result. destruct (accepted quanta r); [|contradiction].
  destruct (D.step _ _ _ _) as [[a' u]|] eqn:ran; [|contradiction]. destruct result as [-> match_c].
  exists u. split; [exact (proj1 (D.refinement _ _ _ _ _ _ _ _ valid ran))|].
  split; [exact match_c|]. unfold loans, D.delta.
  now rewrite (keys _ _ _ _ _ (banks _ _ _ _ _ match_b)), (keys _ _ _ _ _ (banks _ _ _ _ _ match_c)).
Qed.

Definition permanent b :=
  forall quanta h a c, step cfg quanta b h D.Close = Some (a,c) ->
    forall inputs, let later := snd (dispatch cfg c inputs) in
      select (D.key h) (active later) = None /\
      (forall cuts r, step cfg cuts later h r = None) /\
      (forall sig st, eval_cmd sig st (loans later) (CCloseLoan (2+D.key h)) = None).

Theorem retired s b t old :
  (forall i, L.confined lo hi (L.isolated s i)) ->
  D.Valid cfg s t old -> Matches out lo hi b t -> permanent b.
Proof.
  intros start valid paired quanta h a c closed inputs.
  pose proof (agreement _ _ _ cfg quanta _ _ h D.Close paired) as both.
  rewrite closed in both. destruct (accepted quanta D.Close); [|contradiction].
  destruct (D.step _ _ _ _) as [[reply u]|] eqn:ran; [|contradiction].
  destruct both as [_ next]. pose proof (histories _ _ _ cfg _ _ inputs next) as trace.
  destruct (dispatch _ _ _) as [answers final]. cbn [snd]. destruct trace as [_ related].
  destruct (D.retired_forever _ _ _ _ _ _ _ _ _ start valid ran (requests inputs)) as [none [dead stale]].
  split.
  - pose proof (selected _ _ _ _ _ (D.key h) (banks _ _ _ _ _ related)) as lookup.
    rewrite none in lookup. now destruct (select _ _) as [[[pre p] post]|].
  - split.
    + intros cuts r. pose proof (agreement _ _ _ cfg cuts _ _ h r related) as observed.
      rewrite dead in observed. destruct (accepted cuts r);
        destruct (step cfg cuts final h r) as [[x y]|]; [contradiction|reflexivity|contradiction|reflexivity].
    + unfold loans. rewrite (keys _ _ _ _ _ (banks _ _ _ _ _ related)). exact stale.
Qed.

(* Different banks can be suspended at different instruction boundaries.
   The caller chooses the partition separately for every close. *)
Fixpoint drain (cuts : nat -> list nat) b order :=
  match order with
  | [] => Some b
  | k :: rest =>
    match step cfg (cuts k) b (D.handle (D.invocation cfg) k) D.Close with
    | Some (D.Closed,u) => drain cuts u rest
    | _ => None
    end
  end.

Lemma follows cuts order b t u :
  (forall k, In k order -> list_sum (cuts k) = 31) ->
  Matches out lo hi b t -> D.drain cfg t order = Some u ->
  exists final, drain cuts b order = Some final /\ Matches out lo hi final u.
Proof.
  revert b t. induction order as [|k order ih]; intros b t budgets paired.
  - injection 1 as <-. now exists b.
  - cbn [D.drain drain].
    pose proof (agreement _ _ _ cfg (cuts k) _ _ (D.handle (D.invocation cfg) k) D.Close paired) as both.
    cbn [accepted] in both. rewrite (budgets k (or_introl eq_refl)), Nat.eqb_refl in both.
    destruct (D.step _ _ _ _) as [[reply v]|]; [|discriminate].
    destruct (step _ _ _ _ _) as [[a c]|]; [|contradiction]. destruct both as [-> next].
    destruct reply; try discriminate. intro done. apply (ih c v); [|exact next|exact done].
    intros j member. apply budgets. now right.
Qed.

Theorem completion s b t old cuts order :
  D.Valid cfg s t old -> Matches out lo hi b t ->
  Permutation order (map fst (active b)) ->
  (forall k, In k order -> list_sum (cuts k) = 31) ->
  exists final, drain cuts b order = Some final /\
    active final = [] /\ loans final = PacketCaller.restored /\
    X.clean out (latch final) /\ forall h q r, step cfg q final h r = None.
Proof.
  intros valid paired permutation budgets. rewrite (keys _ _ _ _ _ (banks _ _ _ _ _ paired)) in permutation.
  destruct (D.completion _ _ _ _ _ valid permutation) as (u & dead & ran & _ & empty & _).
  destruct (follows _ _ _ _ _ budgets paired ran) as (final & done & matches).
  pose proof (banks _ _ _ _ _ matches) as rel. rewrite empty in rel.
  assert (idle : active final = []) by now inversion rel.
  pose proof (lock _ _ _ _ _ matches) as clean. rewrite idle in clean.
  exists final. split; [exact done|]. split; [exact idle|]. split; [unfold loans; now rewrite idle|].
  split; [exact clean|]. intros h q r. unfold step. rewrite idle.
  now destruct (accepted q r), (D.epoch h =? D.invocation cfg).
Qed.

End Readers.

Definition owner code raw a d b :=
  match active b with
  | [] => loans b = PacketCaller.restored /\ Y.available code raw (latch b) a d
  | _ => Y.blocked code raw (latch b) /\
         forall sig st value, eval_cmd sig st (loans b) (CWrite 1 (VNat value)) = None
  end.

Definition reuse code raw a d out :=
  forall idle, preserved out idle -> S.registers idle 15 = Some (false,0%N) ->
    Y.available code raw idle a d.

Theorem rights code raw a d out lo hi b t :
  Y.blocked code raw out -> reuse code raw a d out ->
  Matches out lo hi b t -> owner code raw a d b.
Proof.
  intros blocked release paired. pose proof (lock _ _ _ _ _ paired) as bit.
  unfold owner, loans. destruct (active b).
  - split; [reflexivity|]. apply release; [exact (proj1 bit)|exact (proj1 (proj2 bit) 15%N eq_refl)].
  - rewrite (proj1 bit). split; [exact blocked|reflexivity].
Qed.

Definition policy cfg out lo hi code raw a d s b :=
  permanent cfg b /\ owner code raw a d b /\
  (exists t old, D.Valid cfg s t old /\ Matches out lo hi b t) /\
  forall cuts order, Permutation order (map fst (active b)) ->
    (forall k, In k order -> list_sum (cuts k) = 31) ->
    exists final, drain cfg cuts b order = Some final /\
      active final = [] /\ loans final = PacketCaller.restored /\
      X.clean out (latch final) /\ Y.available code raw (latch final) a d /\
      forall h q r, step cfg q final h r = None.

Theorem recover cfg out lo hi code raw a d s b t old :
  (forall i, L.confined lo hi (L.isolated s i)) ->
  D.Valid cfg s t old -> Matches out lo hi b t ->
  Y.blocked code raw out -> reuse code raw a d out ->
  policy cfg out lo hi code raw a d s b.
Proof.
  intros start valid same blocked release.
  split; [exact (retired _ _ _ _ _ _ _ _ start valid same)|].
  split; [exact (rights _ _ _ _ _ _ _ _ _ blocked release same)|].
  split; [now exists t,old|].
  intros cuts order perm budgets.
  destruct (completion _ _ _ _ _ _ _ _ _ _ valid same perm budgets)
    as (final & ran & empty & restored & clean & stale).
  exists final. split; [exact ran|]. split; [exact empty|]. split; [exact restored|].
  split; [exact clean|]. split; [|exact stale].
  exact (release _ (proj1 clean) (proj1 (proj2 clean) 15%N eq_refl)).
Qed.

(* The owner receives exactly the latch of the drained packed table.
   With at least one reader both the instruction and the core write
   are blocked. A failed validator call cannot open a reader table. *)
Definition lifecycle out code raw a d inp :=
  if O.live inp then
    let '(lo,hi) := L.extent a d inp in
    forall cfg i, 0 < D.capacity cfg -> 0 < D.ceiling cfg -> (i < 2^64)%N ->
      exists b s, begin cfg out i = Some b /\ S.Represents out s /\ V.reads s a d inp /\
        forall inputs,
          (forall bytes flags, PacketPrivacy.same_bytes lo hi (S.bytes out) bytes ->
            exists other, begin cfg (replace_data out bytes flags) i = Some other /\
              fst (dispatch cfg other inputs) = fst (dispatch cfg b inputs)) /\
          policy cfg out lo hi code raw a d s (snd (dispatch cfg b inputs))
  else Y.available code raw out a d /\ forall cfg i, begin cfg out i = None.

Theorem ownership out code raw a d inp s :
  S.Represents out s -> V.reads s a d inp ->
  S.registers out 15 = Some (false,if O.live inp then 1%N else 0%N) ->
  Y.lifecycle code raw out a d inp -> reuse code raw a d out ->
  lifecycle out code raw a d inp.
Proof.
  intros rep view bit single release.
  unfold Y.lifecycle in single. unfold lifecycle.
  destruct (O.live inp).
  2: { split; [exact single|intros cfg i; unfold begin; now rewrite bit]. }
  destruct single as [blocked _]. pose proof (L.starts _ _ _ _ view) as start.
  destruct (L.extent _ _ _) as [lo hi].
  intros cfg i capacity ceiling small.
  assert (exists b, begin cfg out i = Some b).
  { unfold begin. rewrite bit. rewrite (proj2 (Nat.ltb_lt _ _) capacity),
      (proj2 (Nat.ltb_lt _ _) ceiling), (proj2 (N.ltb_lt _ _) small). eexists; reflexivity. }
  destruct H as [b opened]. exists b,s. split; [exact opened|]. split; [exact rep|]. split; [exact view|].
  intro inputs. split.
  - intros bytes flags. exact (privacy cfg out s lo hi i b inputs bytes flags rep start opened).
  - destruct (initial _ _ _ _ _ _ _ rep start opened) as [t [init paired]].
    pose proof (histories _ _ _ cfg _ _ inputs paired) as trace.
    destruct (dispatch _ _ _) as [answers last]. cbn [snd]. destruct trace as [_ same].
    destruct (D.histories _ _ _ _ (requests inputs) (D.initial _ _ _ _ init)) as [old [valid _]].
    exact (recover _ _ _ _ _ _ _ _ _ _ _ _ start valid same blocked release).
Qed.

Definition complete reader code f i log a m es :=
  exists p d pkt, agrees i true log a m es p /\ O.G.prepare a m = Some (d,pkt) /\
    forall prior old flags, exists raw reply rows out,
      K.admitted i a m d pkt p (R.reset prior old flags) raw /\
      K.segment (F.linked i) raw (body p) reply /\ S.address reply = F.resume i /\
      PacketHistoryClaim.postcondition f a m d pkt (S.bytes reply) /\
      K.segment reader (caller raw reply) rows out /\ preserved reply out /\
      let inp := O.G.snapshot a m d pkt in
      S.registers out 14 = grant a d inp /\
      S.registers out 15 = Some (false,if O.live inp then 1%N else 0%N) /\
      reads out inp /\ lifecycle out code raw a d inp.

Theorem through reader code f i log a m es :
  Y.complete reader code f i log a m es -> complete reader code f i log a m es.
Proof.
  intros (p & d & pkt & matching & prep & opening).
  exists p,d,pkt. split; [exact matching|]. split; [exact prep|].
  intros prior old flags.
  destruct (opening prior old flags)
    as (raw & reply & admitted & ran & resume & post & rows & out & issued & kept &
        word & flag & lookups & _ & single & [s [same view]] & available).
  exists raw,reply,rows,out. split; [exact admitted|]. split; [exact ran|]. split; [exact resume|].
  split; [exact post|]. split; [exact issued|]. split; [exact kept|].
  split; [exact word|]. split; [exact flag|]. split; [exact lookups|].
  exact (ownership _ _ _ _ _ _ _ same view flag single available).
Qed.

End PacketStorageSharing.
