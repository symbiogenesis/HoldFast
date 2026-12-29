(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool NArith.NArith Lia.
Require Import sync_core packet_caller packet_steps packet_execution packet_consumer packet_privacy
  packet_view packet_revocation packet_owner packet_readers packet_history_claim.
Import ListNotations.

(* The dispatcher keeps the [reader banks](packet_readers.v#Reach)
   private. Its caller presents an authenticated handle, never a saved
   machine. The invocation number must be fresh at each packet return. *)
Module PacketDispatch.
Import PacketSteps PacketExecution SyncCore.
Module R := PacketReaders.
Module U := PacketConsumer.
Module V := PacketRevocation.
Module O := PacketOwner.

Record Limits := limits { invocation : nat; capacity : nat; ceiling : nat }.
Record Handle := handle { epoch : nat; key : nat }.
Record Table := table { next : nat; active : R.Readers; latch : Machine }.
Inductive Request := Share (index : N) | Resume (text : list N) | Close.
Inductive Reply := Issued (ticket : Handle) | Executed (row : Sample) | Closed.

(* Even an empty successful view occupies one bank. Running out of
   identifiers stops further sharing without blocking an existing close. *)
Definition begin cfg s index :=
  if (0 <? capacity cfg) && (0 <? ceiling cfg)
  then Some (table 1 [(0, U.isolated s index)] s) else None.

Fixpoint select k (xs : R.Readers) : option (R.Readers * Machine * R.Readers) :=
  match xs with
  | [] => None
  | (j,t) :: rest =>
    if k =? j then Some ([],t,rest)
    else match select k rest with
         | Some (pre,u,post) => Some ((j,t) :: pre,u,post)
         | None => None end
  end.

Definition step cfg b h request : option (Reply * Table) :=
  let xs := active b in
  let n := next b in
  if epoch h =? invocation cfg then
    match select (key h) xs with
    | None => None
    | Some (pre,t,post) =>
      match request with
      | Share index =>
        if (length xs <? capacity cfg) && (n <? ceiling cfg)
        then Some (Issued (handle (invocation cfg) n),
                   table (S n) ((n,U.isolated (latch b) index) :: xs) (latch b))
        else None
      | Resume text =>
        if stopped t then None else
        match fetch text (pc t) with
        | Some w =>
          match execute t w with
          | Some (changes,u) =>
            Some (Executed (retired (pc t) w changes),
                  table n (pre ++ (key h,u) :: post) (latch b))
          | None => None end
        | None => None end
      | Close =>
        match V.clear V.wipe t with
        | Some (_,u) =>
          let left := pre ++ post in
          Some (Closed, table n left (match left with [] => u | _ => latch b end))
        | None => None end
      end
    end
  else None.

(* A refusal commits no state. Histories can contain any mix of accepted
   and refused requests. Only the proof retains the retired banks. *)
Fixpoint history cfg b (requests : list (Handle * Request)) :=
  match requests with
  | [] => b
  | (h,r) :: rest =>
    history cfg (match step cfg b h r with Some (_,u) => u | None => b end) rest
  end.

Lemma selected k xs pre t post :
  select k xs = Some (pre,t,post) -> xs = pre ++ (k,t) :: post /\ ~ In k (R.keys pre).
Proof.
  revert pre t post. induction xs as [|[j u] rest ih]; intros pre t post; [discriminate|].
  cbn [select]. destruct (Nat.eqb_spec k j) as [->|ne].
  - injection 1 as <- <- <-. split; [reflexivity|easy].
  - destruct (select k rest) as [[[l v] r]|]; [|discriminate].
    injection 1 as <- <- <-. destruct (ih _ _ _ eq_refl) as [-> absent].
    split; [reflexivity|]. intros [bad|bad]; [apply ne; now symmetry|exact (absent bad)].
Qed.

Lemma missing k xs : select k xs = None <-> ~ In k (R.keys xs).
Proof.
  induction xs as [|[j t] rest ih]; [easy|]. cbn [select R.keys map fst In].
  destruct (Nat.eqb_spec k j) as [->|ne]; [split; [discriminate|tauto]|].
  destruct (select k rest) as [[[pre u] post]|].
  - split; [discriminate|]. intro absent. pose proof (proj2 ih (fun h => absent (or_intror h))). discriminate.
  - split; [intros _ [bad|member]; [congruence|exact ((proj1 ih eq_refl) member)]|auto].
Qed.

Definition terminal s b (ys : R.Readers) :=
  match active b with
  | [] => exists k, In (k,latch b) ys
  | _ => latch b = s
  end.

Record Valid cfg s b ys : Prop := {
  reached : R.Reach s (active b) ys;
  limited : length (active b) <= capacity cfg;
  numbered : 0 < next b <= ceiling cfg;
  issued : forall k, In k (R.keys (active b) ++ R.keys ys) -> k < next b;
  status : terminal s b ys
}.

Lemma initial cfg s index b : begin cfg s index = Some b -> Valid cfg s b [].
Proof.
  unfold begin. destruct (_ && _) eqn:bounds; [|discriminate].
  rewrite andb_true_iff, !Nat.ltb_lt in bounds. injection 1 as <-.
  constructor; [constructor|cbn; lia|cbn; lia| |reflexivity].
  intros k [<-|[]]. cbn; lia.
Qed.

Definition delta b := R.state (R.keys (active b)).

(* The table determines the actual core command, the selected instruction
   and its effects. Prefix and suffix banks remain exactly as suspended. *)
Definition realized b h request reply b' :=
  forall sig st,
    let command cmd := eval_cmd sig st (delta b) cmd =
      Some (VUnit, ExitNormal, st, delta b', eff_empty) in
    match request, reply with
    | Share i, Issued granted =>
      active b' = (key granted, U.isolated (latch b) i)
        :: active b /\ command (CAcquireLoan (R.loan (key granted)))
    | Resume text, Executed row =>
      delta b' = delta b /\ exists pre t post u, active b = pre ++ (key h,t) :: post /\
        Steps text t [row] u /\ active b' = pre ++ (key h,u) :: post
    | Close, Closed =>
      command (CCloseLoan (2+key h)) /\
      exists pre t post log u, active b = pre ++ (key h,t) :: post /\
        Steps V.wipe (V.gate t) log u /\ V.revoked t u /\ active b' = pre ++ post
    | _, _ => False
    end.

Theorem refinement cfg s b ys h request reply b' :
  Valid cfg s b ys -> step cfg b h request = Some (reply,b') ->
  realized b h request reply b' /\
  exists ys', Valid cfg s b' ys' /\ incl ys ys' /\
    (request = Close -> In (key h) (R.keys ys')).
Proof.
  intros [path room bounds used gate].
  unfold step. cbv zeta. destruct (_ =? _); [|discriminate].
  destruct (select (key h) (active b)) as [[[pre t] post]|] eqn:pick; [|discriminate].
  destruct (selected _ _ _ _ _ pick) as [parts fresh].
  assert (live : active b <> []) by (rewrite parts; destruct pre; discriminate).
  unfold terminal in gate. destruct (active b) eqn:banks in gate; [contradiction|].
  destruct request as [index|text|].
  - destruct (_ && _) eqn:space; [|discriminate]. injection 1 as <- <-.
    rewrite andb_true_iff, !Nat.ltb_lt in space.
    assert (new : ~ In (next b) (R.keys (active b) ++ R.keys ys)).
    { intro inside. specialize (used _ inside). lia. }
    split.
    + intros sig st. split; [reflexivity|].
      exact (proj1 (R.share _ _ _ (next b) index sig st path live ltac:(lia) new)).
    + exists ys. split; [|split; [apply incl_refl|discriminate]].
      constructor; cbn [next active terminal latch].
      * rewrite gate. apply R.Add; auto; lia.
      * cbn [length]. lia.
      * lia.
      * intros j [<-|old]; [apply Nat.lt_succ_diag_r|specialize (used _ old); lia].
      * exact gate.
  - destruct (stopped t) eqn:running; [discriminate|].
    destruct (fetch text (pc t)) as [w|] eqn:fetched; [|discriminate].
    destruct (execute t w) as [[changes u]|] eqn:done; [|discriminate].
    injection 1 as <- <-.
    assert (instruction : Steps text t [retired (pc t) w changes] u).
    { econstructor; [exact running|exact fetched|exact done|constructor]. }
    split.
    + intros sig st. split.
      * unfold delta. cbn [active]. rewrite parts, !R.split_keys. reflexivity.
      * exists pre,t,post,u. auto.
    + exists ys. split; [|split; [apply incl_refl|discriminate]].
      rewrite parts in path, room, used. constructor; cbn [next active].
      * eapply R.Run; eassumption.
      * rewrite length_app in room |- *. exact room.
      * exact bounds.
      * rewrite R.split_keys in used |- *. exact used.
      * destruct pre; exact gate.
  - destruct (V.clear V.wipe t) as [[rows u]|] eqn:clear; [|discriminate].
    injection 1 as <- <-. split.
    + intros sig st. split.
      * unfold delta. cbn [active]. rewrite parts, R.split_keys. unfold R.keys.
        rewrite map_app. now apply R.close.
      * destruct (R.retired_step _ _ _ clear) as [ran empty].
        exists pre,t,post,rows,u. auto.
    + exists ((key h,u) :: ys). split; [|split; [intros j member; now right|intros; now left]].
      rewrite parts in path, room, used. constructor; cbn [next active].
      * eapply R.EndLoan; eassumption.
      * rewrite length_app in room |- *. cbn [length] in room. lia.
      * exact bounds.
      * rewrite R.split_keys in used. unfold R.keys. rewrite map_app.
        intros j inside. apply used. cbn [map fst] in inside.
        repeat rewrite in_app_iff in inside |- *. cbn [In] in inside |- *. tauto.
      * unfold terminal. cbn [active latch]. destruct (pre ++ post); [eexists; now left|exact gate].
Qed.

Theorem histories cfg s b ys requests :
  Valid cfg s b ys ->
  exists retired, Valid cfg s (history cfg b requests) retired /\ incl ys retired.
Proof.
  revert b ys. induction requests as [|[h r] tail ih]; intros b ys valid.
  - exists ys. split; [exact valid|apply incl_refl].
  - cbn [history]. destruct (step cfg b h r) as [[reply b']|] eqn:ran; [|now apply ih].
    destruct (refinement _ _ _ _ _ _ _ _ valid ran)
      as [_ [past [next_valid [retained _]]]].
    destruct (ih _ _ next_valid) as [last [final more]].
    exists last. split; [exact final|]. intros pair member. now apply more, retained.
Qed.

Theorem wrong_invocation cfg b h request :
  epoch h <> invocation cfg -> step cfg b h request = None.
Proof. intro ne. unfold step. now rewrite (proj2 (Nat.eqb_neq _ _) ne). Qed.

Theorem retired_forever cfg s b ys h reply b' lo hi :
  (forall i, U.confined lo hi (U.isolated s i)) ->
  Valid cfg s b ys -> step cfg b h Close = Some (reply,b') ->
  forall requests, let later := history cfg b' requests in
    select (key h) (active later) = None /\
    (forall request, step cfg later h request = None) /\
    (forall sig st, eval_cmd sig st (delta later) (CCloseLoan (2+key h)) = None).
Proof.
  intros start valid shut requests later.
  destruct (refinement _ _ _ _ _ _ _ _ valid shut)
    as [_ [past [next_valid [_ retired]]]].
  destruct (histories _ _ _ _ requests next_valid) as [last [final included]].
  pose proof (proj1 (R.invariant _ _ _ _ _ start (reached _ _ _ _ final))) as unique.
  assert (absent : ~ In (key h) (R.keys (active later))).
  { apply (R.already_closed _ _ _ unique). specialize (retired eq_refl).
    apply in_map_iff in retired as [pair [equal member]].
    apply in_map_iff. exists pair. split; [exact equal|now apply included]. }
  pose proof (proj2 (missing _ _) absent) as denied. split; [exact denied|]. split.
  - intro request. unfold step. now rewrite denied; destruct (_ =? _).
  - intros. now apply R.stale.
Qed.

(* Draining all outstanding banks succeeds for every permutation, even
   after exhausting the identifier space. No machine snapshot is needed. *)
Fixpoint drain cfg b order :=
  match order with
  | [] => Some b
  | k :: rest =>
    match step cfg b (handle (invocation cfg) k) Close with
    | Some (Closed,u) => drain cfg u rest
    | _ => None end
  end.

Theorem completion cfg s b ys order :
  Valid cfg s b ys -> Permutation order (R.keys (active b)) ->
  exists final dead, drain cfg b order = Some final /\ Valid cfg s final dead /\
    active final = [] /\ delta final = PacketCaller.restored.
Proof.
  revert b ys. induction order as [|k rest ih]; intros b ys valid perm.
  - apply Permutation_nil in perm. exists b,ys.
    assert (empty : active b = []) by (destruct (active b); [reflexivity|discriminate]).
    split; [reflexivity|]. split; [exact valid|]. split; [exact empty|].
    unfold delta. now rewrite empty.
  - pose proof (Permutation_in _ perm (or_introl eq_refl)) as member.
    destruct (select k (active b)) as [[[pre t] post]|] eqn:chosen.
    2: { apply missing in chosen. contradiction. }
    destruct (selected _ _ _ _ _ chosen) as [parts _].
    destruct (V.verify _ _ (V.erased t)) as [log [u [wipe _]]].
    set (next_bank := table (next b) (pre ++ post)
      (match pre ++ post with [] => u | _ => latch b end)).
    assert (accepted : step cfg b (handle (invocation cfg) k) Close = Some (Closed,next_bank)).
    { unfold step. cbn [epoch key]. now rewrite Nat.eqb_refl, chosen, wipe. }
    destruct (refinement _ _ _ _ _ _ _ _ valid accepted) as [_ [past [next_valid _]]].
    cbn [drain]. rewrite accepted. apply (ih _ _ next_valid).
    rewrite parts, R.split_keys in perm. unfold next_bank, R.keys. cbn [active].
    rewrite map_app. now apply Permutation_cons_app_inv in perm.
Qed.

(* A second run has the same dispatcher inputs, grants and payload, but
   can have completely different tag state and other memory. Compare the
   whole reply, including an unsuccessful request and every machine effect. *)
Module P := PacketPrivacy.

Definition install_banks m tags (xs : R.Readers) : R.Readers :=
  map (fun pair => (fst pair, P.install m tags (snd pair))) xs.

Definition install m tags b :=
  table (next b) (install_banks m tags (active b)) (P.install m tags (latch b)).

Lemma select_install m tags xs k :
  select k (install_banks m tags xs) =
  option_map (fun '(pre,t,post) =>
    (install_banks m tags pre, P.install m tags t, install_banks m tags post)) (select k xs).
Proof.
  induction xs as [|[j t] rest ih]; [reflexivity|].
  cbn [install_banks map fst snd select]. destruct (k =? j); [reflexivity|].
  unfold install_banks in ih. rewrite ih. destruct (select k rest) as [[[pre u] post]|]; reflexivity.
Qed.

Lemma run_private lo hi m tags text stop fuel s :
  U.confined lo hi s -> P.same_bytes lo hi (memory s) m ->
  run text stop fuel (P.install m tags s) =
    option_map (fun '(log,t) => (log,P.install m tags t)) (run text stop fuel s).
Proof.
  revert s. induction fuel as [|n ih]; intros s limited same;
    cbn [run P.install pc stopped]; destruct (N.eqb _ stop); try reflexivity.
  destruct (stopped s); [reflexivity|]. destruct (fetch text (pc s)) as [w|]; [|reflexivity].
  rewrite (P.instruction _ _ _ _ _ limited same).
  unfold P.transport. destruct (execute s w) as [[es t]|] eqn:step; [|reflexivity].
  cbn [option_map fst snd].
  destruct (U.instruction _ _ _ limited w _ _ step) as [safe [bytes _]].
  rewrite ih by (first [exact safe|rewrite bytes; exact same]).
  destruct (run text stop n t) as [[tail u]|]; reflexivity.
Qed.

Lemma wipe_private lo hi m tags t :
  U.confined lo hi t -> P.same_bytes lo hi (memory t) m ->
  V.clear V.wipe (P.install m tags t) =
    option_map (fun '(log,u) => (log,P.install m tags u)) (V.clear V.wipe t).
Proof.
  intros safe same. unfold V.clear.
  change (V.gate (P.install m tags t)) with (P.install m tags (V.gate t)).
  apply (run_private lo hi); [|exact same].
  intros r. cbn [V.gate bank]. unfold replace. destruct (_ =? _)%N; [exact I|apply safe].
Qed.

Definition mirror m tags (r : option (Reply * Table)) :=
  option_map (fun '(reply,b) => (reply,install m tags b)) r.

Theorem indistinguishable cfg s b ys lo hi m tags h request :
  (forall i, U.confined lo hi (U.isolated s i)) -> Valid cfg s b ys ->
  P.same_bytes lo hi (memory s) m ->
  step cfg (install m tags b) h request = mirror m tags (step cfg b h request).
Proof.
  intros start valid same.
  destruct (R.invariant _ _ _ _ _ start (reached _ _ _ _ valid)) as [_ [safe _]].
  unfold step, mirror. cbn [install next active latch]. rewrite select_install.
  destruct (epoch h =? invocation cfg); [|reflexivity].
  destruct (select (key h) (active b)) as [[[pre t] post]|] eqn:chosen; [|reflexivity].
  destruct (selected _ _ _ _ _ chosen) as [parts _].
  rewrite parts, Forall_app in safe. destruct safe as [_ pair].
  inversion pair as [|? ? [confined [bytes _]] _]. cbn [snd] in confined, bytes.
  assert (related : P.same_bytes lo hi (memory t) m) by (now rewrite bytes).
  cbn [option_map]. destruct request as [index|text|].
  - unfold install_banks. rewrite length_map. destruct (_ && _); reflexivity.
  - cbn [P.install pc stopped]. destruct (stopped t); [reflexivity|].
    destruct (fetch text (pc t)) as [w|]; [|reflexivity].
    rewrite (P.instruction _ _ _ _ _ confined related).
    unfold P.transport. destruct (execute t w) as [[es u]|]; [|reflexivity].
    cbn [option_map]. unfold install. cbn [active]. unfold install_banks. now rewrite map_app.
  - rewrite (wipe_private _ _ _ _ _ confined related).
    destruct (V.clear V.wipe t) as [[rows u]|]; [|reflexivity].
    cbn [option_map]. unfold install. cbn [active latch]. unfold install_banks.
    rewrite <- map_app. now destruct (pre ++ post).
Qed.

Fixpoint replies cfg b (requests : list (Handle * Request)) : list (option Reply) :=
  match requests with
  | [] => []
  | (h,r) :: rest =>
    match step cfg b h r with
    | Some (answer,u) => Some answer :: replies cfg u rest
    | None => None :: replies cfg b rest end
  end.

Theorem privacy cfg s b ys lo hi m tags requests :
  (forall i, U.confined lo hi (U.isolated s i)) -> Valid cfg s b ys ->
  P.same_bytes lo hi (memory s) m ->
  replies cfg (install m tags b) requests = replies cfg b requests /\
  history cfg (install m tags b) requests = install m tags (history cfg b requests).
Proof.
  intro start. revert b ys. induction requests as [|[h r] tail ih]; intros b ys valid same; [now split|].
  cbn [replies history]. rewrite (indistinguishable _ _ _ _ _ _ _ tags h r start valid same).
  destruct (step cfg b h r) as [[reply u]|] eqn:performed.
  - destruct (refinement _ _ _ _ _ _ _ _ valid performed) as [_ [past [next_valid _]]].
    destruct (ih _ _ next_valid same) as [answers final].
    cbn [mirror option_map]. now rewrite answers, final.
  - destruct (ih _ _ valid same) as [answers final].
    cbn [mirror option_map]. now rewrite answers, final.
Qed.

Definition rights code p a d b :=
  match active b with
  | [] => O.available (O.lock :: code) p a d (latch b) /\
          delta b = PacketCaller.restored
  | _ => O.blocked code p (latch b) /\
         forall sig st value, eval_cmd sig st (delta b) (CWrite 1 (VNat value)) = None
  end.

Definition dispatched reader code execute i log a m es :=
  exists p d pkt rows s,
    agrees i true log a m es p /\ O.G.prepare a m = Some (d,pkt) /\
    PacketHistoryClaim.postcondition execute a m d pkt (memory (returned p)) /\
    Steps reader (PacketView.caller p) rows s /\
    let inp := O.G.snapshot a m d pkt in
    O.observed reader i p rows s inp /\ PacketView.reads s a d inp /\
    if O.live inp then
      let '(lo,hi) := U.extent a d inp in
      forall cfg index b, begin cfg s index = Some b ->
        (forall bytes saved requests, P.same_bytes lo hi (memory s) bytes ->
          replies cfg (install bytes saved b) requests = replies cfg b requests) /\
        forall requests, let u := history cfg b requests in
          rights code p a d u /\ exists past, Valid cfg s u past /\ R.safe lo hi s (active u) past
    else O.available (O.lock :: code) p a d s.

(* The owner may recover a destination grant after draining any reachable
   table, including one initialized on an interrupted return. *)
Theorem owner_rights cfg s b past code p a m d pkt :
  O.ready (O.lock :: code) p a d = true ->
  @O.R.reuse (O.G.bank a d) (memory s) (O.G.origin a) (O.G.snapshot a m d pkt)
    O.R.Caller.restored ->
  memory s = memory (returned p) -> tags s = tags (returned p) ->
  PacketView.reads s a d (O.G.snapshot a m d pkt) ->
  O.blocked code p s -> Valid cfg s b past -> rights code p a d b.
Proof.
  intros ready reuse mem saved reads blocked final.
  pose proof (U.starts _ _ _ _ reads) as start.
  destruct (U.extent _ _ _) as [lo hi].
  pose proof (R.invariant _ _ _ _ _ start (reached _ _ _ _ final)) as checked.
  pose proof (status _ _ _ _ final) as gate.
  unfold rights, terminal, delta in *. destruct (active b) as [|pair rest].
  - destruct gate as [k member]. destruct checked as [_ [_ [closed _]]].
    rewrite Forall_forall in closed. specialize (closed (k,latch b) member).
    destruct closed as [t [[empty [same [tags_same _]]] [bytes kept]]].
    split; [|reflexivity]. rewrite mem in reuse. cbn [snd] in *.
    apply (O.restored _ _ _ _ _ _ _ ready reuse).
    + apply empty. reflexivity.
    + now rewrite same, bytes.
    + now rewrite tags_same, kept.
  - rewrite gate. split; [exact blocked|reflexivity].
Qed.

(* The gate gets the actual last wiped bank, including on empty success.
   Error returns bypass the reader table and permit immediate reuse. *)
Theorem handoff reader code execute i log a m es :
  O.qualified reader code execute i log a m es ->
  dispatched reader code execute i log a m es.
Proof.
  intros [p [d [pkt [rows [s [agree [prepared [post [steps [mem [saved [ready claims]]]]]]]]]]]].
  exists p, d, pkt, rows, s. split; [exact agree|]. split; [exact prepared|].
  split; [exact post|]. split; [exact steps|]. cbv zeta in claims |- *.
  destruct claims as [observed [reads [[_ [_ reuse]] lifecycle]]].
  split; [exact observed|]. split; [exact reads|].
  unfold O.lifecycle in lifecycle. destruct (O.live _); [|exact lifecycle].
  destruct lifecycle as [blocked _]. pose proof (U.starts _ _ _ _ reads) as start.
  destruct (U.extent _ _ _) as [lo hi].
  intros cfg index b open. pose proof (initial _ _ _ _ open) as valid. split.
  - intros bytes tags requests same.
    exact (proj1 (privacy _ _ _ _ _ _ _ tags requests start valid same)).
  - intro requests. set (u := history cfg b requests).
    destruct (histories _ _ _ _ requests valid) as [past [final _]].
    pose proof (R.invariant _ _ _ _ _ start (reached _ _ _ _ final)) as checked.
    split; [|now exists past].
    exact (owner_rights _ _ _ _ _ _ _ _ _ _ ready reuse mem saved reads blocked final).
Qed.

End PacketDispatch.
