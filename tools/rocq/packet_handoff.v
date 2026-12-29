(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat Sorting.Permutation Lia.
Require Import packet_steps packet_execution packet_authored_core packet_startup packet_roundtrip
  packet_abi packet_scratch packet_view packet_privacy packet_consumer packet_owner packet_dispatch
  packet_session packet_history_claim packet_readers packet_caller.
Import ListNotations PacketAuthoredCore.

(* Use the saved incoming arguments and the actual [resumed return](packet_roundtrip.v#finishes)
   for both trusted routines. Neither routine can recover a grant from the
   reference return instead. The dispatcher keeps the interrupted memory
   throughout consumption, close and the first subsequent owner write. *)
Module PacketHandoff.
Import PacketSteps PacketExecution.
Module ABI := PacketABI.
Module V := PacketView.
Module P := PacketPrivacy.
Module L := PacketConsumer.
Module O := PacketOwner.
Module T := PacketDispatch.
Module S := PacketSession.
Module J := PacketRoundtrip.
Module Q := PacketHistoryClaim.
Module U := PacketStartup.
Module M := O.G.
Module R := O.R.
Local Open Scope N_scope.

Definition resume p w :=
  path (prefix p) (entry p) (checks p) (checked p) (body p) w [] w.

Definition examined a code fuel s :=
  match run code (F.base + F.extent code) fuel s with
  | Some (rows,_) => ABI.checks a rows
  | None => false
  end.

Definition footprint reader owner p a d :=
  examined a reader 32 (V.caller p) &&
  forallb (fun i => examined a owner 8 (O.restore p (N.of_nat i) (C.Scalar 0)))
          (seq 0 (M.count d)).

Definition check reader code i a m :=
  match evaluate i true, M.prepare a m with
  | Some p, Some (d,_) => footprint reader (O.lock :: code) p a d
  | _,_ => false
  end.

Lemma restore p a d w code i :
  U.includes a (memory (returned p)) (memory w) ->
  examined a code 8 (O.restore p (N.of_nat i) (C.Scalar 0)) = true ->
  O.target code p (R.start (M.origin a) d) (Layout.length d) i = true ->
  O.target code (resume p w) (R.start (M.origin a) d) (Layout.length d) i = true.
Proof.
  intros more. unfold examined, O.target. cbv zeta.
  set (initial := O.restore p (N.of_nat i) (C.Scalar 0)).
  change (O.restore (resume p w) (N.of_nat i) (C.Scalar 0))
    with (P.install (memory w) (tags w) initial).
  destruct (run _ _ _ initial) as [[rows t]|] eqn:ran; [|discriminate].
  intro allowed. now rewrite (ABI.replay _ _ _ _ _ _ _ _ _ ran allowed more).
Qed.

Lemma owner p a d w reader code :
  U.includes a (memory (returned p)) (memory w) ->
  footprint reader code p a d = true ->
  O.ready code p a d = true -> O.ready code (resume p w) a d = true.
Proof.
  intros more. unfold footprint, O.ready, M.count. cbv zeta.
  rewrite !andb_true_iff, !forallb_forall. intros [_ allowed] [bounds targets].
  split; [exact bounds|]. intros i within.
  exact (restore _ _ _ _ _ _ more (allowed i within) (targets i within)).
Qed.

(* The source loan provides every initialized byte of the actual payload.
   No assumption that all padding or even all arena bytes agree is needed. *)
Theorem payload execute a m d pkt x y :
  Q.postcondition execute a m d pkt x -> U.includes a x y ->
  let '(lo,hi) := L.extent a d (M.snapshot a m d pkt) in
  P.same_bytes lo hi x y.
Proof.
  intros [_ post] more. cbv zeta in post.
  destruct (execute _ _) as [[result out]|]; [|contradiction].
  destruct post as [exit [_ [_ [_ [_ [rights _]]]]]].
  unfold L.extent. rewrite <- exit. destruct result as [err|[n view]].
  - destruct err as [|[|[|]]]; intros q bound; lia.
  - destruct rights as [[_ [[_ size] [_ bytes]]] _].
    change (let '(lo,hi) := match R.decode n with
      | 0%nat => (0,0)
      | S k => (V.payload a d, V.payload a d + N.of_nat (S k))
      end in P.same_bytes lo hi x y).
    cbn [Q.payload Layout.length] in size. rewrite Nat2N.id in size.
    destruct (R.decode n) as [|k]; intros q bound; [lia|].
    unfold V.payload in bound.
    set (j := N.to_nat (q - (M.origin a + Layout.cursor d + 4))).
    specialize (bytes j ltac:(unfold j; lia)).
    destruct bytes as [_ [region [_ loaded]]].
    unfold R.at_offset, R.start, Q.payload in region, loaded.
    cbn [M.snapshot pi_destination Layout.cursor M.bank R.load] in region, loaded.
    replace (M.origin a + (Layout.cursor d + 4) + N.of_nat j) with q in region, loaded
      by (unfold j; lia).
    destruct (B.last_write x q) as [v|] eqn:defined; [|discriminate].
    symmetry. apply more; [apply A.region; now left|exact defined].
Qed.

Lemma lookup s m saved i lo hi :
  L.confined lo hi (L.isolated s i) -> P.same_bytes lo hi (memory s) m ->
  V.lookup (P.install m saved s) i = V.lookup s i.
Proof.
  intros safe same. unfold V.lookup.
  assert (limited : L.confined lo hi (V.probe s i)).
  { intro r. cbn [V.probe bank].
    destruct (r =? 14); [exact (safe 14)|destruct (r =? 9); exact I]. }
  change (V.probe (P.install m saved s) i) with (P.install m saved (V.probe s i)).
  rewrite (T.run_private _ _ _ saved _ _ _ _ limited same).
  destruct (run _ _ _ _) as [[rows t]|]; reflexivity.
Qed.

Theorem reads s m saved a d inp :
  V.reads s a d inp ->
  (let '(lo,hi) := L.extent a d inp in P.same_bytes lo hi (memory s) m) ->
  V.reads (P.install m saved s) a d inp.
Proof.
  intro view. pose proof (L.starts _ _ _ _ view) as safe.
  unfold V.reads, L.extent in *.
  destruct (classifier_exit inp) as [| | | |[|k]]; try (intros; exact view).
  cbv zeta in *. intros same.
  destruct view as [grant [readonly [past all]]].
  split; [exact grant|]. split; [exact readonly|]. split.
  - now rewrite (lookup _ _ _ _ _ _ (safe _) same).
  - intros i inside. rewrite (lookup _ _ _ _ _ _ (safe _) same). now apply all.
Qed.

Definition retired reader cfg n b :=
  forall h, (T.epoch h <= n)%nat ->
    forall answers later, S.Chain reader cfg (S.state n (Some b)) answers later ->
      forall r, S.advance reader cfg later (S.Ask h r) = (None,later).

(* The table is the one produced by the actual interrupted invocation.
   At every prefix the live banks still protect the destination. Any
   permutation of the outstanding closes releases it and retires tickets. *)
Definition drainage reader code p a d cfg n b :=
  forall order, Permutation order (PacketReaders.keys (T.active b)) ->
    exists final,
      S.run_session reader cfg (S.state n (Some b))
        (map (fun k => S.Ask (T.handle n k) T.Close) order) =
        (map (fun _ => Some (S.Answer T.Closed)) order,S.state n (Some final)) /\
      T.delta final = PacketCaller.restored /\
      O.available (O.lock :: code) p a d (T.latch final) /\
      retired reader cfg n final.

Lemma release reader code p a d cfg n b s past :
  T.Valid (S.limits cfg n) s b past ->
  (forall table dead, T.Valid (S.limits cfg n) s table dead -> T.rights code p a d table) ->
  drainage reader code p a d cfg n b.
Proof.
  intros valid rights order perm.
  destruct (S.drain reader _ _ _ _ _ _ valid perm) as [final [done [idle [delta [dead checked]]]]].
  exists final. split; [exact done|]. split; [exact delta|]. split.
  - specialize (rights _ _ checked). unfold T.rights in rights. unfold S.idle in idle.
    cbn [S.current] in idle. destruct (T.active final); [exact (proj1 rights)|discriminate].
  - intros h earlier. exact (S.chain_stale _ _ _ h idle earlier).
Qed.

Definition uses reader code p a d inp s w :=
  let returned := resume p w in
  let actual := P.install (memory w) (tags w) s in
  forall cfg previous index, S.ready cfg previous = true ->
  let n := S (S.serial previous) in
  let limits := S.limits cfg n in
  if O.live inp then
    exists b, T.begin limits s index = Some b /\
      let table := T.install (memory w) (tags w) b in
      S.publish reader cfg previous index returned =
        (Some (S.Borrowed (T.handle n 0)),S.state n (Some table)) /\
      forall requests, let after := T.history limits table requests in
        S.run_session reader cfg (S.state n (Some table)) (S.requests_for requests) =
          (map (option_map S.Answer) (T.replies limits b requests), S.state n (Some after)) /\
        (exists past, T.Valid limits actual after past) /\
        T.rights code returned a d after /\ drainage reader code returned a d cfg n after
  else S.publish reader cfg previous index returned = (Some S.Rejected,S.state n None) /\
       O.available (O.lock :: code) returned a d actual.

Theorem dispatch reader code execute p a m d pkt rows s w :
  length code = 5%nat ->
  O.ready (O.lock :: code) (resume p w) a d = true ->
  V.inspect reader (resume p w) = Some (rows,P.install (memory w) (tags w) s) ->
  Q.postcondition execute a m d pkt (memory w) ->
  let inp := M.snapshot a m d pkt in
  O.status s = Some (O.live inp) -> V.reads s a d inp ->
  (let '(lo,hi) := L.extent a d inp in P.same_bytes lo hi (memory s) (memory w)) ->
  uses reader code p a d inp s w.
Proof.
  intros size ready inspect post inp flag view equal cfg previous index open n limits.
  set (actual := P.install (memory w) (tags w) s).
  pose proof (reads _ _ (tags w) _ _ _ view equal) as grant. fold actual in grant.
  pose proof (O.source _ _ _ _ _ _ post) as [_ [_ reuse]].
  unfold S.publish. rewrite inspect.
  change (O.status (P.install (memory w) (tags w) s)) with (O.status s). rewrite flag.
  apply O.flag_correct in flag. destruct (O.live inp) eqn:outcome.
  2: { split; [reflexivity|]. exact (O.restored _ _ _ _ _ _ actual ready reuse flag eq_refl eq_refl). }
  assert (blocked : O.blocked code (resume p w) actual).
  { intro i. change (bank actual 15) with (bank s 15). rewrite flag. exact (O.deny _ _ _ size). }
  assert (rights : forall b past, T.Valid limits actual b past -> T.rights code (resume p w) a d b).
  { intros b past valid. exact (T.owner_rights _ actual _ _ _ _ _ _ _ _ ready reuse
      eq_refl eq_refl grant blocked valid). }
  unfold S.ready in open. rewrite !andb_true_iff in open.
  destruct open as [[[_ _] room] ids].
  set (b := T.table 1 [(0%nat,L.isolated s index)] s).
  assert (issued : T.begin limits s index = Some b).
  { unfold T.begin. cbn [limits S.limits T.capacity T.ceiling]. now rewrite room, ids. }
  set (table := T.install (memory w) (tags w) b).
  assert (entered : T.begin limits actual index = Some table).
  { unfold T.begin. cbn [limits S.limits T.capacity T.ceiling]. now rewrite room, ids. }
  exists b. split; [exact issued|]. split; [unfold limits, n, actual in entered; now rewrite entered|].
  intro requests. pose proof (L.starts _ _ _ _ view) as safe.
  destruct (L.extent _ _ _) as [lo hi].
  pose proof (T.initial _ _ _ _ issued) as valid.
  destruct (T.privacy _ _ _ _ _ _ _ (tags w) requests safe valid equal) as [same _].
  destruct (T.histories _ _ _ _ requests (T.initial _ _ _ _ entered)) as [past [last _]].
  split; [rewrite S.route; rewrite <- same; reflexivity|].
  split; [now exists past|]. split; [exact (rights _ _ last)|].
  exact (release _ _ _ _ _ _ _ _ _ _ last rights).
Qed.

Definition applied reader code a m p d pkt w :=
  let inp := M.snapshot a m d pkt in
  exists rows s,
    V.inspect reader p = Some (rows,s) /\
    let actual := P.install (memory w) (tags w) s in
    V.inspect reader (resume p w) = Some (rows,actual) /\
    Steps reader (V.caller (resume p w)) rows actual /\
    O.status actual = Some (O.live inp) /\ V.reads actual a d inp /\
    uses reader code p a d inp s w.

Local Opaque run execute.

Theorem returned_view reader code execute i a m p d pkt w :
  O.check reader code i a m = true -> check reader code i a m = true ->
  evaluate i true = Some p -> M.prepare a m = Some (d,pkt) ->
  Q.postcondition execute a m d pkt (memory (returned p)) ->
  U.includes a (memory (returned p)) (memory w) ->
  Q.postcondition execute a m d pkt (memory w) ->
  applied reader code a m p d pkt w.
Proof.
  intros ok local ev prep post more result.
  unfold O.check in ok. unfold check in local. rewrite ev, prep in local, ok.
  destruct (V.inspect reader p) as [[rows s]|] eqn:canonical; [|discriminate].
  rewrite !andb_true_iff, Nat.eqb_eq in ok.
  destruct ok as [[[[[size quiet] _] valid] bit] available].
  destruct (O.status s) as [flag|] eqn:status; [|discriminate].
  apply Bool.eqb_prop in bit. subst flag.
  pose proof (V.grants _ _ _ _ valid) as view.
  pose proof (owner _ _ _ _ _ _ more local available) as ready.
  unfold footprint, examined in local. unfold V.inspect in canonical.
  rewrite canonical, andb_true_iff in local.
  pose proof (ABI.replay _ _ _ _ _ _ _ _ (tags w) canonical (proj1 local) more) as actual.
  exists rows,s. split; [exact canonical|]. split; [exact actual|].
  split; [exact (proj1 (sound _ _ _ _ _ _ actual))|]. split; [exact status|].
  pose proof (proj1 (PacketScratch.unchanged _ _ _ _ (proj1 (sound _ _ _ _ _ _ canonical)) quiet)) as same.
  pose proof (payload _ _ _ _ _ _ _ post more) as equal.
  change (memory s = memory (returned p)) in same. rewrite <- same in equal.
  split; [exact (reads _ _ _ _ _ _ view equal)|].
  exact (dispatch _ _ _ _ _ _ _ _ _ _ _ size ready actual result status view equal).
Qed.

Definition complete reader code execute i log a m es :=
  J.journey execute i log a m es (applied reader code a m).

Theorem through_close reader code i a m log es model execute words :
  U.S.check i = true -> U.witness i = Some a -> J.W.policy i a m words ->
  delivered model execute i log a m es -> PacketScratch.funded i a m = true ->
  O.check reader code i a m = true -> check reader code i a m = true ->
  complete reader code execute i log a m es.
Proof.
  intros layout supplied policy call funded gate local.
  apply (J.through _ _ _ _ _ _ _ _ _ layout supplied policy call funded).
  intros p d pkt ev prep post w more result.
  exact (returned_view _ _ _ _ _ _ _ _ _ _ gate local ev prep post more result).
Qed.

End PacketHandoff.
