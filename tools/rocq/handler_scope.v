(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_async_laws.
Import ListNotations HandlerAsyncLaws.

(* [Ordered collection](../../docs/extensions/handlers-async.md#task-completion-and-scope-failure)
   starts with the fixed membership at cleanup entry. A child supplies a
   bounded terminal alternative for each still possible decision. *)
Module HandlerScope.

Inductive Status :=
| Live (normal : TaskOutcome) (work cancel : nat)
| Irreversible (value remaining : nat)
| Recorded (outcome : TaskOutcome).

Record Child := child {
  ticket : Handle;
  resources : list ResItem;
  status : Status;
  readers : nat;
  quiet : bool;
  swept : bool
}.

Record Receipt := receipt {
  owner : Handle;
  outcome : TaskOutcome;
  reply : option CancelControlReply;
  elapsed : nat
}.

Definition settle (marked : bool) (c : Child) : Receipt :=
  let h := ticket c in
  match status c with
  | Live result work cancel =>
      if marked then receipt h OutCancelled (Some CtrlCancelCancelled) cancel
      else receipt h result None work
  | Irreversible value remaining =>
      receipt h (OutOk value) (if marked then Some CtrlTooLate else None) remaining
  | Recorded result =>
      receipt h result (if marked then Some CtrlNotLive else None) 0
  end.

Definition failed r := match outcome r with OutFailed _ => true | _ => false end.

Definition observe marked r :=
  sc_cancel_latched (observe_child_outcome (mkScope marked true []) (outcome r)).

Lemma latch marked r : observe marked r = (marked || failed r).
Proof. unfold observe, failed. destruct (outcome r), marked; reflexivity. Qed.

Fixpoint collect marked cs : list Receipt :=
  match cs with
  | [] => []
  | c :: rest =>
      let r := settle marked c in r :: collect (observe marked r) rest
  end.

Lemma sticky rs marked :
  fold_left observe rs marked = (marked || existsb failed rs).
Proof.
  revert marked. induction rs as [|r rs IH]; intro m; cbn.
  - now rewrite orb_false_r.
  - rewrite IH, latch, orb_assoc. reflexivity.
Qed.

(* The same proof covers a prefix ending at a suspension or an observation.
   The suffix sees all failures, including ones in already completed records. *)
Theorem at_index before c after marked :
  let prior := collect marked before in
  let latched := marked || existsb failed prior in
  let r := settle latched c in
  collect marked (before ++ c :: after) =
    prior ++ r :: collect (observe latched r) after.
Proof.
  cbv zeta. rewrite <- sticky.
  revert marked. induction before as [|x xs IH]; intro m; cbn; [reflexivity|].
  now rewrite IH.
Qed.

Theorem every_ticket cs marked :
  map owner (collect marked cs) = map ticket cs.
Proof.
  revert marked. induction cs as [|c cs IH]; intro m; cbn; [reflexivity|].
  rewrite IH. unfold settle. destruct (status c), m; reflexivity.
Qed.

Definition budget c :=
  match status c with
  | Live _ work cancel => Nat.max work cancel
  | Irreversible _ remaining => remaining
  | Recorded _ => 0
  end.

Lemma costs cs marked :
  sum_nat (map elapsed (collect marked cs)) <= sum_nat (map budget cs).
Proof.
  unfold sum_nat. revert marked. induction cs as [|c cs IH]; intro m; cbn.
  - constructor.
  - apply Nat.add_le_mono; [|apply IH].
    unfold settle, budget. destruct (status c), m; cbn; lia.
Qed.

Theorem tail_cost cs marked plan :
  b_children_terminal plan = map budget cs ->
  sum_nat (map elapsed (collect marked cs)) + b_collect plan + b_cleanup plan
    + b_quiesce plan + b_publish plan <= b_tail plan.
Proof. intros E. unfold b_tail. rewrite E. pose proof (costs cs marked). lia. Qed.

Definition releasable c := (readers c =? 0) && quiet c && swept c.
Definition inventory cs := flat_map resources cs.

(* Release is an all-child gate, separate from terminal collection. The
   caller holds the ordered receipt list even if the backing is withheld. *)
Definition finish (cleanup_ok : bool) cs :=
  if cleanup_ok && forallb releasable cs then Some (dispose_delta (inventory cs)) else None.

Lemma kept d x :
  In x (exclusive_ids (dispose_delta d)) -> In x (exclusive_ids d).
Proof.
  induction d as [|r d IH]; [trivial|].
  destruct r; cbn in *; intuition.
Qed.

Lemma separated d : wf_delta d -> wf_delta (dispose_delta d).
Proof.
  unfold wf_delta. induction d as [|r d IH]; [trivial|].
  destruct r; cbn in *; intro N; try solve [apply IH; inversion N; assumption | auto].
  all: inversion N; subst; constructor; [intro M; apply (kept d) in M; contradiction|auto].
Qed.

Theorem release cs marked ok out :
  NoDup (map (fun c => h_slot (ticket c)) cs) ->
  wf_delta (inventory cs) ->
  finish ok cs = Some out ->
  NoDup (map h_slot (map owner (collect marked cs))) /\
  ok = true /\
  (forall c, In c cs -> readers c = 0 /\ quiet c = true /\ swept c = true) /\
  out = dispose_delta (inventory cs) /\ wf_delta out /\
  has_pending_erasure out = false /\ has_pending_verdicts out = false /\
  has_active_loans out = false.
Proof.
  intros Slots Sep Done. rewrite every_ticket, map_map.
  unfold finish in Done.
  destruct (ok && forallb releasable cs) eqn:E; [|discriminate].
  inversion Done; subst. apply andb_true_iff in E as [OK Safe].
  split; [exact Slots|]. split; [exact OK|]. split.
  - intros c I. apply forallb_forall with (x := c) in Safe; [|exact I].
    unfold releasable in Safe. rewrite !andb_true_iff, Nat.eqb_eq in Safe. tauto.
  - split; [reflexivity|]. split; [now apply separated|apply dispose_delta_clears_duties].
Qed.

Theorem withheld before c after ok :
  (ok = false \/ readers c <> 0 \/ quiet c = false \/ swept c = false) ->
  finish ok (before ++ c :: after) = None.
Proof.
  unfold finish. intro Held.
  destruct (ok && forallb releasable (before ++ c :: after)) eqn:E; [|reflexivity].
  apply andb_true_iff in E as [OK All].
  apply forallb_forall with (x := c) in All; [|apply in_or_app; right; now left].
  unfold releasable in All. rewrite !andb_true_iff, Nat.eqb_eq in All.
  destruct All as [[R Q] S]. rewrite OK, R, Q, S in Held. intuition discriminate.
Qed.

Definition worker i s := child (mkHandle i 2) [RKOwnedPacket i true] s 0 true true.

Example mixed :
  let jobs := [worker 0 (Recorded (OutErr 1)); worker 1 (Live (OutOk 8) 1 2);
               worker 2 (Recorded (OutFailed 3)); worker 3 (Irreversible 7 4);
               worker 4 (Live (OutOk 9) 1 2); worker 5 (Recorded (OutErr 2))] in
  map (fun r => (outcome r, reply r)) (collect false jobs) =
    [(OutErr 1, None); (OutOk 8, None); (OutFailed 3, None);
     (OutOk 7, Some CtrlTooLate); (OutCancelled, Some CtrlCancelCancelled);
     (OutErr 2, Some CtrlNotLive)] /\
  finish false jobs = None /\
  finish true jobs = Some (map (fun i => RKOwnedPacket i false) (seq 0 6)).
Proof. repeat split; reflexivity. Qed.

End HandlerScope.
