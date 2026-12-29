(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool NArith.NArith Lia.
Require Import packet_steps packet_execution packet_dispatch packet_owner packet_view
  packet_readers packet_consumer packet_caller packet_history_claim.
Import ListNotations.

(* A single caller reuses one protected [dispatcher](packet_dispatch.v#step).
   Images have independent startup memory. Only the caller's allocation
   state and handles cross invocations. The counter is never reset. *)
Module PacketSession.
Import PacketSteps PacketExecution.
Module T := PacketDispatch.
Module O := PacketOwner.

Record Budget := budget { calls : nat; readers : nat; identifiers : nat }.
Record State := state { serial : nat; current : option T.Table }.
Definition initial := state 0 None.
Definition limits cfg n := T.limits n (readers cfg) (identifiers cfg).

Definition idle s :=
  match current s with
  | Some b => match T.active b with [] => true | _ => false end
  | None => true
  end.

Definition ready cfg s :=
  idle s && (serial s <? calls cfg) && (0 <? readers cfg) && (0 <? identifiers cfg).

Inductive Action := Invoke (image : F.Layout) (index : N) | Ask (h : T.Handle) (r : T.Request).
Inductive Response := Rejected | Borrowed (h : T.Handle) | Answer (r : T.Reply).

(* An ordinary call and a [resumed return](packet_handoff.v#complete)
   both enter the same reader and table allocator after the ready check. *)
Definition publish reader cfg s index p : option Response * State :=
  let refusal := (None,s) in
  match PacketView.inspect reader p with
  | Some (_,t) =>
    let n := S (serial s) in
    match O.status t with
    | Some true =>
      match T.begin (limits cfg n) t index with
      | Some b => (Some (Borrowed (T.handle n 0)),state n (Some b))
      | None => refusal end
    | Some false => (Some Rejected,state n None)
    | None => refusal end
  | None => refusal end.

(* Refuse before evaluating the next image if any prior bank remains.
   A validator error consumes a serial number and yields no reader.
   Failure to execute the checked image or read its status yields no handle. *)
Definition advance reader cfg s action : option Response * State :=
  let refusal := (None,s) in
  match action with
  | Invoke i index =>
    if ready cfg s then
      match evaluate i true with
      | Some p => publish reader cfg s index p
      | None => refusal end
    else refusal
  | Ask h r =>
    match current s with
    | Some b =>
      match T.step (limits cfg (serial s)) b h r with
      | Some (reply,b') => (Some (Answer reply),state (serial s) (Some b'))
      | None => refusal end
    | None => refusal end
  end.

Fixpoint run_session reader cfg s requests : list (option Response) * State :=
  match requests with
  | [] => ([],s)
  | request :: rest =>
    let '(response,next) := advance reader cfg s request in
    let '(replies,last) := run_session reader cfg next rest in
    (response :: replies,last)
  end.

Theorem unavailable reader cfg s i index :
  idle s = false \/ calls cfg <= serial s \/ readers cfg = 0 \/ identifiers cfg = 0 ->
  advance reader cfg s (Invoke i index) = (None,s).
Proof.
  intro blocked. cbn [advance]. destruct (ready cfg s) eqn:open; [|reflexivity].
  unfold ready in open. rewrite !andb_true_iff, !Nat.ltb_lt in open.
  destruct blocked as [busy|stopped]; [intuition congruence|lia].
Qed.

Theorem stale reader cfg s h r :
  T.epoch h < serial s \/ (T.epoch h = serial s /\ idle s = true) ->
  advance reader cfg s (Ask h r) = (None,s).
Proof.
  cbn [advance]. unfold idle. destruct (current s) as [b|]; [|reflexivity].
  intros [old|[_ free]].
  - rewrite T.wrong_invocation by (cbn [limits T.invocation]; lia). reflexivity.
  - unfold T.step. destruct (T.active b); [now destruct (_ =? _)|discriminate].
Qed.

Lemma transition reader cfg s action :
  let t := snd (advance reader cfg s action) in
  (serial t = serial s /\ (idle s = true -> t = s)) \/
  (idle s = true /\ serial s < calls cfg /\ serial t = S (serial s)).
Proof.
  destruct action as [i index|h r]; cbn [advance].
  - destruct (ready cfg s) eqn:open; [|now left].
    unfold ready in open. rewrite !andb_true_iff, !Nat.ltb_lt in open.
    destruct (evaluate i true) as [p|]; [|now left].
    unfold publish. destruct (PacketView.inspect reader p) as [[rows t]|]; [|now left].
    destruct (O.status t) as [[|]|]; [|right; cbn; tauto|now left].
    destruct (T.begin _ _ _); [right; cbn; tauto|now left].
  - unfold idle. destruct (current s) as [b|]; [|now left].
    destruct (T.step _ _ _ _) as [[reply t]|] eqn:accepted; [|now left].
    left. split; [reflexivity|]. intro empty. unfold T.step in accepted.
    destruct (T.active b); [destruct (_ =? _) in accepted; discriminate|discriminate].
Qed.

Theorem monotone reader cfg s requests :
  let last := snd (run_session reader cfg s requests) in
  serial s <= serial last <= Nat.max (serial s) (calls cfg) /\
  (serial s = serial last -> idle s = true -> last = s).
Proof.
  revert s. induction requests as [|request rest ih]; intro s; [cbn; intuition lia|].
  pose proof (transition reader cfg s request) as change.
  cbn [run_session]. destruct (advance reader cfg s request) as [reply t].
  specialize (ih t). destruct (run_session reader cfg t rest) as [responses u].
  cbn [snd] in *. destruct change as [[same keep]|advance]; [|intuition lia].
  destruct ih as [range fixed]. split; [lia|]. intros equal free.
  rewrite (keep free) in *. now apply fixed.
Qed.

(* The caller can retire every ticket from any completed invocation.
   A later invocation may use the same register bank and local key. *)
Theorem no_revival reader cfg s h :
  idle s = true -> T.epoch h <= serial s ->
  forall requests r, let later := snd (run_session reader cfg s requests) in
    advance reader cfg later (Ask h r) = (None,later).
Proof.
  intros free old requests r later. pose proof (monotone reader cfg s requests) as [range keep].
  fold later in range, keep. apply stale.
  destruct (Nat.eq_dec (serial s) (serial later)) as [same|ne].
  - rewrite (keep same free). destruct (Nat.eq_dec (T.epoch h) (serial s)); [right; auto|left; lia].
  - left. lia.
Qed.

Definition requests_for (requests : list (T.Handle * T.Request)) :=
  map (fun item => Ask (fst item) (snd item)) requests.

Lemma route reader cfg n b requests :
  let setting := limits cfg n in
  run_session reader cfg (state n (Some b)) (requests_for requests) =
    (map (option_map Answer) (T.replies setting b requests),state n (Some (T.history setting b requests))).
Proof.
  revert b. induction requests as [|[h r] tail ih]; intro b; [reflexivity|].
  cbn [requests_for map fst snd run_session advance serial current T.replies T.history].
  destruct (T.step _ _ _ _) as [[reply u]|]; unfold requests_for in ih; now rewrite ih.
Qed.

(* Counter exhaustion prevents a new invocation. It cannot interrupt
   retirement of the last invocation's readers. *)
Theorem drain reader cfg n b s past order :
  T.Valid (limits cfg n) s b past ->
  Permutation order (PacketReaders.keys (T.active b)) ->
  exists final,
    run_session reader cfg (state n (Some b))
      (map (fun k => Ask (T.handle n k) T.Close) order) =
      (map (fun _ => Some (Answer T.Closed)) order,state n (Some final)) /\
    idle (state n (Some final)) = true /\ T.delta final = PacketCaller.restored /\
    exists dead, T.Valid (limits cfg n) s final dead.
Proof.
  intros valid perm.
  destruct (T.completion _ _ _ _ _ valid perm) as [final [dead [done [last [empty restored]]]]].
  exists final. split.
  2: { split; [unfold idle; cbn [current]; now rewrite empty|]. split; [exact restored|now exists dead]. }
  clear last.
  clear valid perm. revert b done. induction order as [|k rest ih]; intros b done.
  - injection done as ->. reflexivity.
  - cbn [T.drain limits T.invocation] in done.
    cbn [run_session advance map current serial].
    destruct (T.step _ _ _ _) as [[[ticket|row|] u]|]; try discriminate.
    now rewrite (ih u done).
Qed.

Definition lifetime reader code execute i log a m es :=
  exists p d pkt rows s,
    agrees i true log a m es p /\ O.G.prepare a m = Some (d,pkt) /\
    PacketHistoryClaim.postcondition execute a m d pkt (memory (returned p)) /\
    Steps reader (PacketView.caller p) rows s /\
    let inp := O.G.snapshot a m d pkt in
    O.observed reader i p rows s inp /\ PacketView.reads s a d inp /\
    forall cfg previous index, ready cfg previous = true ->
      let n := S (serial previous) in
      if O.live inp then
        exists b, advance reader cfg previous (Invoke i index) =
            (Some (Borrowed (T.handle n 0)),state n (Some b)) /\
          forall requests, let after := T.history (limits cfg n) b requests in
            snd (run_session reader cfg (state n (Some b)) (requests_for requests)) =
              state n (Some after) /\
            T.rights code p a d after /\
            exists past, T.Valid (limits cfg n) s after past
      else advance reader cfg previous (Invoke i index) = (Some Rejected,state n None) /\
           O.available (O.lock :: code) p a d s.

Theorem invocation reader code execute i log a m es :
  T.dispatched reader code execute i log a m es ->
  lifetime reader code execute i log a m es.
Proof.
  intros [p [d [pkt [rows [s [agree [prepared [post [steps claims]]]]]]]]].
  exists p,d,pkt,rows,s. split; [exact agree|]. split; [exact prepared|].
  split; [exact post|]. split; [exact steps|].
  destruct claims as [observed [reads entered]]. split; [exact observed|]. split; [exact reads|].
  intros cfg previous index open n. destruct observed as [evaluated [inspected flag]].
  cbn [advance]. rewrite open, evaluated. unfold publish. rewrite inspected, flag.
  destruct (O.live _) eqn:success; [|now split].
  unfold ready in open. rewrite !andb_true_iff in open.
  destruct open as [[[_ _] room] ids].
  set (b := T.table 1 [(0,PacketConsumer.isolated s index)] s).
  assert (issued : T.begin (limits cfg n) s index = Some b).
  { unfold T.begin. cbn [limits T.capacity T.ceiling]. now rewrite room, ids. }
  exists b. split; [unfold n in issued; now rewrite issued|].
  destruct (PacketConsumer.extent _ _ _) as [lo hi].
  intro requests. split; [now rewrite route|].
  destruct (proj2 (entered _ _ _ issued) requests) as [rights [past [valid _]]].
  split; [exact rights|now exists past].
Qed.

(* Both the root issued on a successful return and every sibling
   returned by the dispatcher must use the protected serial. *)
Definition grants response h :=
  response = Some (Borrowed h) \/ response = Some (Answer (T.Issued h)).

Lemma new_ticket reader cfg s action h :
  let '(response,t) := advance reader cfg s action in
  grants response h -> T.epoch h = serial t.
Proof.
  destruct action as [i index|ticket r]; cbn [advance]; unfold grants.
  - destruct (ready cfg s); [|intros [bad|bad]; discriminate].
    destruct (evaluate i true) as [p|]; [|intros [bad|bad]; discriminate].
    unfold publish. destruct (PacketView.inspect reader p) as [[rows t]|]; [|intros [bad|bad]; discriminate].
    destruct (O.status t) as [[|]|]; try (intros [bad|bad]; discriminate).
    destruct (T.begin _ _ _); intros [bad|bad]; try discriminate.
    now injection bad as <-.
  - destruct (current s) as [b|]; [|intros [bad|bad]; discriminate].
    destruct (T.step _ _ _ _) as [[reply u]|] eqn:accepted; [|intros [bad|bad]; discriminate].
    intros [bad|grant]; [discriminate|]. injection grant as ->.
    unfold T.step in accepted. cbv zeta in accepted.
    destruct (_ =? _) in accepted; [|discriminate].
    destruct (T.select _ _) as [[[pre t] post]|] in accepted; [|discriminate].
    destruct r as [k|text|].
    + destruct (_ && _) in accepted; [|discriminate]. now injection accepted as <- <-.
    + destruct (stopped t) in accepted; [discriminate|].
      destruct (fetch text _) in accepted; [|discriminate].
      destruct (execute _ _) as [[changes v]|] in accepted; discriminate.
    + destruct (T.V.clear _ _) as [[rows v]|] in accepted; discriminate.
Qed.

Theorem issued_bound reader cfg s requests h :
  let '(responses,last) := run_session reader cfg s requests in
  Exists (fun response => grants response h) responses -> T.epoch h <= serial last.
Proof.
  revert s. induction requests as [|request rest ih]; intro s; [intro never; inversion never|].
  pose proof (new_ticket reader cfg s request h) as grant.
  cbn [run_session]. destruct (advance _ _ _ _) as [reply t].
  specialize (ih t). pose proof (monotone reader cfg t rest) as progress.
  destruct (run_session _ _ _ _) as [answers last].
  intro issued. inversion issued as [|? ? later]; [|now apply ih].
  cbn [snd] in progress. rewrite grant; [lia|assumption].
Qed.

Theorem all_retired reader cfg s prefix h :
  let '(responses,last) := run_session reader cfg s prefix in
  Exists (fun response => grants response h) responses -> idle last = true ->
  forall suffix r, let later := snd (run_session reader cfg last suffix) in
    advance reader cfg later (Ask h r) = (None,later).
Proof.
  pose proof (issued_bound reader cfg s prefix h) as bounded.
  destruct (run_session _ _ _ _) as [responses last].
  intros grant free. now apply no_revival; [|apply bounded].
Qed.

(* For freshness alone, allow the trusted side to present *any* path at
   each ready return. The [handoff proof](packet_handoff.v#through_close)
   separately establishes authority for the particular resumed path.
   Ordinary actions include all requests while the table is live. *)
Inductive Chain reader cfg : State -> list (option Response) -> State -> Prop :=
| Empty s : Chain reader cfg s [] s
| Segment s requests replies t tail u :
    run_session reader cfg s requests = (replies,t) ->
    Chain reader cfg t tail u -> Chain reader cfg s (replies ++ tail) u
| Return s index p reply t tail u :
    ready cfg s = true -> publish reader cfg s index p = (reply,t) ->
    Chain reader cfg t tail u -> Chain reader cfg s (reply :: tail) u.

Lemma publish_bound reader cfg s index p reply t :
  ready cfg s = true -> publish reader cfg s index p = (reply,t) ->
  (t = s \/ (serial t = S (serial s) /\ serial s < calls cfg)) /\
  (forall h, grants reply h -> T.epoch h = serial t).
Proof.
  unfold ready, publish, grants. rewrite !andb_true_iff, !Nat.ltb_lt. intros [[[_ room] _] _].
  destruct (PacketView.inspect reader p) as [[rows u]|];
    [destruct (O.status u) as [[|]|]; [destruct (T.begin _ _ _)| |]|];
    injection 1 as <- <-; cbn [serial];
    (split; [auto|intros h [issued|issued]; try discriminate; now injection issued as <-]).
Qed.

Theorem chain_bound reader cfg s answers t :
  Chain reader cfg s answers t ->
  serial s <= serial t <= Nat.max (serial s) (calls cfg) /\
  (serial s = serial t -> idle s = true -> t = s) /\
  (forall h, Exists (fun r => grants r h) answers -> T.epoch h <= serial t).
Proof.
  induction 1 as [s|s requests replies t tail u run _ [bound [fixed issued]]
                   |s index p reply t tail u ready_now published _ [bound [fixed issued]]].
  - split; [lia|]. split; [auto|intros h never; inversion never].
  - pose proof (monotone reader cfg s requests) as segment.
    rewrite run in segment. cbn [snd] in segment. destruct segment as [range keep].
    split; [lia|]. split.
    + intros eq free. assert (same : t = s) by (apply keep; [lia|exact free]).
      subst t. now apply fixed.
    + intros h member. apply Exists_app in member as [early|late]; [|now apply issued].
      pose proof (issued_bound reader cfg s requests h) as before.
      rewrite run in before. specialize (before early). lia.
  - destruct (publish_bound _ _ _ _ _ _ _ ready_now published) as [change fresh].
    split; [destruct change as [->|step]; lia|]. split.
    + intros eq free. destruct change as [->|step]; [now apply fixed|lia].
    + intros h member. inversion member as [|? ? late]; [rewrite (fresh h) by assumption; lia|now apply issued].
Qed.

Theorem chain_stale reader cfg s h :
  idle s = true -> T.epoch h <= serial s ->
  forall answers t, Chain reader cfg s answers t ->
    forall r, advance reader cfg t (Ask h r) = (None,t).
Proof.
  intros free old answers t run r.
  destruct (chain_bound _ _ _ _ _ run) as [bound [keep _]]. apply stale.
  destruct (Nat.eq_dec (serial s) (serial t)) as [same|ne]; [|left; lia].
  rewrite (keep same free). destruct (Nat.eq_dec (T.epoch h) (serial s)); [right; auto|left; lia].
Qed.

Theorem retired_across_returns reader cfg s replies t h :
  Chain reader cfg s replies t -> Exists (fun r => grants r h) replies -> idle t = true ->
  forall answers u, Chain reader cfg t answers u ->
    forall r, advance reader cfg u (Ask h r) = (None,u).
Proof.
  intros run issued free. apply chain_stale; [exact free|].
  exact (proj2 (proj2 (chain_bound _ _ _ _ _ run)) h issued).
Qed.

End PacketSession.
