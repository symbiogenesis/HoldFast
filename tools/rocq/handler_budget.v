(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_async_laws handler_request handler_reactions handler_storage handler_visitor handler_lease.
Import ListNotations HandlerAsyncLaws HandlerRequest HandlerReactions HandlerStorage HandlerVisitor HandlerLease.

(* [Per-path accounting](../../docs/extensions/handlers-async.md#bounds-and-progress-premises).
   Charge only executed rows here. Dispatch overhead and activation gaps are
   additional terms in the [serial schedule](handler_cadence.v#accounting). *)
Module HandlerBudget.

Definition visits z :=
  match z with 0 => 20 | 1 => 22 | 2 => 20 | 3 => 11 | _ => 21 end.
Definition limit z :=
  match z with 0 => 31 | 1 => 34 | 2 => 32 | 3 => 15 | _ => 33 end.

Fixpoint check_path t n w :=
  match t with
  | Stop r => (S n <=? visits (exit_code r)) && (S w <=? limit (exit_code r))
  | Emit e k => check_path k (S n) (w + charge e)
  | Ask _ l r => check_path l (S n) (S w) && check_path r (S n) (S w)
  end.

Lemma sound a t : forall n w,
  check_path t n w = true ->
  let z := exit_code (snd (path a t)) in
  n + length (transcript a t) <= visits z /\ w + elapsed a t <= limit z.
Proof.
  induction t as [r|e k IH|i l L r R]; intros n w H;
    cbn [check_path] in H; cbn [path elapsed transcript length snd].
  - apply andb_true_iff in H as [N W]. apply Nat.leb_le in N, W. lia.
  - specialize (IH _ _ H). destruct (path a k) as [es r]. cbn [snd] in *. lia.
  - apply andb_true_iff in H as [HL HR]. destruct (a i).
    + specialize (L _ _ HL). cbv zeta in *. lia.
    + specialize (R _ _ HR). cbv zeta in *. lia.
Qed.

Theorem classified x y r log :
  finished x y r log ->
  length log <= visits (status r) /\ ticks r <= limit (status r).
Proof.
  intros [a [_ [Z [T [L _]]]]]. rewrite Z,T,L.
  exact (sound a request 0 0 eq_refl).
Qed.

Definition witness r :=
  match r with
  | Success => 530 | Cancelled => 402 | Failure => 210 | NoSpace => 10 | Held => 2450
  end.

Theorem tight r :
  let a := Nat.testbit (witness r) in
  snd (path a request) = r /\
  length (transcript a request) = visits (exit_code r) /\
  elapsed a request = limit (exit_code r).
Proof. destruct r; vm_compute; auto. Qed.

Record Entry := record { generation : nat; row : Registers; trace : list nat }.

(* Observe the actual register contents on a successful take only. *)
Definition entry s reply :=
  match s, reply with
  | Active n r log, Receipt _ _ _ => [record n r log]
  | _, _ => []
  end.

Fixpoint ledger code x y i s actions :=
  match actions with
  | [] => []
  | a :: rest =>
      let '(t, reply) := route code x y i s a in
      entry s reply ++ ledger code x y i t rest
  end.

Definition certified x y e :=
  finished x y (row e) (trace e) /\
  length (trace e) <= visits (status (row e)) /\ ticks (row e) <= limit (status (row e)).

Lemma transition code x y i s a :
  code = binary request -> well code x y s ->
  let '(t, reply) := route code x y i s a in
  let es := entry s reply in
  floor t = floor s + length es /\
  map generation es = seq (floor s) (length es) /\ Forall (certified x y) es.
Proof.
  intros E W.
  destruct a as [|h m|h], s as [n|n r log|n r log]; cbn [route];
    try solve [cbn [entry floor map length seq]; rewrite Nat.add_0_r; repeat split; constructor].
  - destruct (255 <? n); cbn [entry floor map length seq]; rewrite Nat.add_0_r; repeat split; constructor.
  - destruct (check i n h), (done r); try destruct (visit code x y m r) as [[u e]|];
      cbn [entry floor map length seq]; rewrite Nat.add_0_r; repeat split; constructor.
  - destruct (check i n h); [|cbn; rewrite Nat.add_0_r; repeat split; constructor].
    destruct (done r) eqn:D; [|cbn; rewrite Nat.add_0_r; repeat split; constructor].
    destruct W as [_ [ms Run]]. pose proof (early_exit _ _ _ _ _ _ E Run D) as End.
    destruct (reusable (data r)); cbn [entry generation floor map length seq];
      rewrite Nat.add_1_r.
    all: split; [reflexivity|]; split; [reflexivity|];
      constructor; [split; [exact End|exact (classified x y _ _ End)]|constructor].
Qed.

Lemma budget code x y i actions :
  code = binary request -> forall s, well code x y s ->
  let t := history code x y i actions s in
  let es := ledger code x y i s actions in
  well code x y t /\ floor t = floor s + length es /\
  map generation es = seq (floor s) (length es) /\ Forall (certified x y) es.
Proof.
  intros E. induction actions as [|a rest IH]; intros s W.
  - cbn [history fold_left ledger length map seq]. rewrite Nat.add_0_r. auto.
  - specialize (IH _ (proj1 (healthy code x y i s a E W))).
    pose proof (transition code x y i s a E W) as Step.
    unfold history in *. cbn [fold_left ledger]. unfold move.
    unfold move in IH. destruct (route code x y i s a) as [t reply].
    cbn [fst] in *. destruct Step as [F [Ids Good]]. destruct IH as [End [N [Rest Valid]]].
    rewrite F in N. rewrite length_app, map_app, Ids, Rest, F, seq_app.
    split; [exact End|]. split; [lia|]. split; [reflexivity|].
    now apply Forall_app.
Qed.

Fixpoint total (charge : Entry -> nat) es :=
  match es with [] => 0 | e :: rest => charge e + total charge rest end.

Definition work e := ticks (row e).
Definition ceiling e := limit (status (row e)).

Lemma combined x y es :
  Forall (certified x y) es ->
  total work es <= total ceiling es /\ total ceiling es <= length es * 34.
Proof.
  induction 1 as [|e rest H Good IH]; [constructor; constructor|].
  destruct H as [_ [_ T]].
  assert (L : ceiling e <= 34) by
    (unfold ceiling; destruct (status (row e)) as [|[|[|[|z]]]]; cbn; lia).
  change (work e <= ceiling e) in T. cbn [total length]. lia.
Qed.

(* Arbitrary stale, repeated, premature and refused actions are permitted.
   A held terminal receipt consumes its generation just like a normal one.
   No uncollected generation is charged to this completed-work total. *)
Theorem campaign code x y i actions :
  code = binary request ->
  let es := ledger code x y i (Idle 0) actions in
  map generation es = seq 0 (length es) /\ length es <= 256 /\
  Forall (certified x y) es /\ total work es <= total ceiling es /\
  total ceiling es <= length es * 34.
Proof.
  intro E. pose proof (budget code x y i actions E (Idle 0) (Nat.le_0_l _)) as [W [N [M Good]]].
  split; [exact M|]. split.
  - cbn [floor Nat.add] in N. rewrite <- N.
    destruct (history code x y i actions (Idle 0)); cbn [well floor] in *; intuition lia.
  - split; [exact Good|]. now apply (combined x y).
Qed.

Definition incomplete s :=
  match s with Active _ _ log => length log | _ => 0 end.
Definition rows e := length (trace e).
Definition observed reply := match reply with Visited _ => 1 | _ => 0 end.

Fixpoint retired code x y i s actions :=
  match actions with
  | [] => 0
  | a :: rest =>
      let '(t, reply) := route code x y i s a in
      observed reply + retired code x y i t rest
  end.

Lemma step_rows code x y i s a :
  let '(t, reply) := route code x y i s a in
  incomplete s + observed reply = total rows (entry s reply) + incomplete t.
Proof.
  destruct a as [|h m|h], s as [n|n r log|n r log];
    cbn [route]; try solve [cbn [entry total incomplete observed]; lia].
  - destruct (255 <? n); reflexivity.
  - destruct (check i n h), (done r); try destruct (visit code x y m r) as [[u e]|];
      cbn [entry total incomplete observed]; try rewrite length_app; cbn [length]; lia.
  - destruct (check i n h), (done r); try destruct (reusable (data r));
      cbv [entry total rows trace incomplete observed]; lia.
Qed.

(* Polls which report completion or refuse stale handles cost no table row.
   Count a held record once, including when other calls follow quarantine. *)
Theorem conservation code x y i actions : forall s,
  incomplete s + retired code x y i s actions =
    total rows (ledger code x y i s actions) + incomplete (history code x y i actions s).
Proof.
  unfold history. induction actions as [|a rest IH]; intro s.
  - cbn [ledger retired fold_left total]. lia.
  - pose proof (step_rows code x y i s a) as H.
    cbn [fold_left retired ledger]. unfold move in *.
    destruct (route code x y i s a) as [t reply]. cbn [fst]. specialize (IH t).
    destruct s, reply; cbn [entry total app] in *; lia.
Qed.

End HandlerBudget.
