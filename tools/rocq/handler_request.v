(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_async_laws handler_scope.
Import ListNotations HandlerAsyncLaws HandlerScope.

(* [Sequential helper and structured child](../../docs/extensions/handlers-async.md#sequential-async-composition).
   Each test samples one external decision. Delayed paths resume once with
   authoritative data. A cleanup fault or a missing reuse gate retains ownership. *)
Module HandlerRequest.

Inductive Event :=
| EnterHelper | ParkHelper | TakeHelper | DropHelper
| Full | Spawn | ParkChild | JoinOk | JoinFailed | JoinCancelled
| Accept | Commit | TooLate | Cleanup | Repeated | Release.

Inductive Exit := Success | Cancelled | Failure | NoSpace | Held.

Inductive Term :=
| Stop (result : Exit)
| Emit (e : Event) (rest : Term)
| Ask (site : nat) (yes no : Term).

Definition gate result := Ask 11 (Stop Held) (Emit Release (Stop result)).
Definition cleanup result :=
  let tail := Ask 10 (Stop Held) (gate result) in
  Emit Cleanup (Ask 7 (Emit Repeated tail) tail).
Definition cancel := Emit Accept (cleanup Cancelled).
Definition unstarted := Emit DropHelper cancel.

Definition final_checkpoint :=
  Ask 8 cancel (Emit Commit (Ask 9 (Emit TooLate (gate Success)) (gate Success))).

(* Simultaneous completions remain visible even if the parent is marked.
   A still pending child can instead accept cancellation before its effects. *)
Definition joined (pending : bool) :=
  Ask 5
    (Ask 6 (Emit JoinFailed cancel)
      (if pending then Emit JoinCancelled cancel else Emit JoinOk cancel))
    (Ask 6 (Emit JoinFailed (cleanup Failure)) (Emit JoinOk final_checkpoint)).

Definition register :=
  Emit TakeHelper (Ask 3 (Emit Full (gate NoSpace))
    (Emit Spawn (Ask 4 (Emit ParkChild (joined true)) (joined false)))).

Definition request :=
  Ask 0 unstarted (Emit EnterHelper (Ask 1 (Emit ParkHelper (Ask 2 unstarted register)) register)).

Definition Answers := nat -> bool.
Fixpoint path (a : Answers) t : list Event * Exit :=
  match t with
  | Stop r => ([], r)
  | Emit e k => let '(es, r) := path a k in (e :: es, r)
  | Ask i l r => if a i then path a l else path a r
  end.

(* The resource automaton is checked independently of the decision tree.
   No parent exit is accepted with a child completion or helper still owed. *)
Inductive Phase :=
| Dormant | Reading | WaitingRead | ReadDone | Registered | WaitingChild
| Collected | Broken | ChildStopped | ReturnedInput | Accepted
| Committed | Late | Cleaning (r : Exit) | Cleaned (r : Exit)
| Exhausted | Released (r : Exit).

Definition advance (s : Phase) (e : Event) : option Phase :=
  match s, e with
  | Dormant, EnterHelper => Some Reading
  | Reading, ParkHelper => Some WaitingRead
  | (Reading | WaitingRead), TakeHelper => Some ReadDone
  | (Dormant | WaitingRead), DropHelper => Some ReturnedInput
  | ReadDone, Full => Some Exhausted
  | ReadDone, Spawn => Some Registered
  | Registered, ParkChild => Some WaitingChild
  | (Registered | WaitingChild), JoinOk => Some Collected
  | (Registered | WaitingChild), JoinFailed => Some Broken
  | WaitingChild, JoinCancelled => Some ChildStopped
  | (ReturnedInput | Broken | Collected | ChildStopped), Accept => Some Accepted
  | Collected, Commit => Some Committed
  | Committed, TooLate => Some Late
  | Accepted, Cleanup => Some (Cleaning Cancelled)
  | Broken, Cleanup => Some (Cleaning Failure)
  | Cleaning r, Repeated => Some (Cleaned r)
  | (Cleaning r | Cleaned r), Release => Some (Released r)
  | (Committed | Late), Release => Some (Released Success)
  | Exhausted, Release => Some (Released NoSpace)
  | _, _ => None
  end.

Definition terminal (s : Phase) r : Prop :=
  match r with
  | Held => match s with
            | Cleaning _ | Cleaned _ | Committed | Late | Exhausted => True
            | _ => False
            end
  | _ => s = Released r
  end.

Fixpoint follows s es r : Prop :=
  match es with
  | [] => terminal s r
  | e :: rest => exists t, advance s e = Some t /\ follows t rest r
  end.

Fixpoint valid s t : Prop :=
  match t with
  | Stop r => terminal s r
  | Ask _ l r => valid s l /\ valid s r
  | Emit e k => match advance s e with Some u => valid u k | None => False end
  end.

Theorem all_paths a t : forall s, valid s t -> follows s (fst (path a t)) (snd (path a t)).
Proof.
  induction t as [r|e k IH|i l L r R]; intros s V; cbn in *.
  - assumption.
  - destruct (advance s e) as [u|] eqn:E; [|contradiction].
    specialize (IH u V). destruct (path a k) as [es v]. exists u. now split.
  - destruct V. destruct (a i); auto.
Qed.

Theorem protocol a :
  follows Dormant (fst (path a request)) (snd (path a request)).
Proof. apply all_paths. repeat split. Qed.

Definition effect e :=
  match e with Spawn | Commit | TooLate => true | _ => false end.

Fixpoint effects (a : Answers) t : list Event :=
  match t with
  | Stop _ => []
  | Emit e k => if effect e then e :: effects a k else effects a k
  | Ask i l r => if a i then effects a l else effects a r
  end.

Lemma projection a t : filter effect (fst (path a t)) = effects a t.
Proof.
  induction t as [r|e k IH|i l L r R]; cbn; [reflexivity| |now destruct (a i)].
  destruct (path a k) as [es v]. cbn in *. now rewrite IH.
Qed.

(* The last cancellation test is before the unique commit. Neither a later
   control request nor withholding storage can undo the effect. *)
Definition commits (a : Answers) :=
  negb (a 0 || (a 1 && a 2) || a 3 || a 5 || a 6 || a 8).

Definition helper_cancelled (a : Answers) := a 0 || (a 1 && a 2).

Lemma cleanup_trace a result :
  path a (cleanup result) =
    (Cleanup :: (if a 7 then [Repeated] else []) ++
                (if a 10 || a 11 then [] else [Release]),
     if a 10 || a 11 then Held else result).
Proof. cbn. destruct (a 7), (a 10), (a 11); reflexivity. Qed.

Lemma no_cleanup_effects a r : effects a (cleanup r) = [].
Proof. cbn. destruct (a 7), (a 10), (a 11); reflexivity. Qed.

Lemma join_effects a pending :
  effects a (joined pending) =
    if a 5 || a 6 || a 8 then [] else Commit :: (if a 9 then [TooLate] else []).
Proof.
  unfold joined, final_checkpoint, cancel, gate. destruct pending.
  all: cbn [effects effect]; rewrite !no_cleanup_effects;
    destruct (a 5), (a 6), (a 8), (a 9), (a 11); reflexivity.
Qed.

Theorem commit_once a :
  filter effect (fst (path a request)) =
    (if helper_cancelled a || a 3 then [] else [Spawn]) ++
    (if commits a then Commit :: (if a 9 then [TooLate] else []) else []).
Proof.
  rewrite projection. unfold request, register, gate, unstarted, cancel, commits, helper_cancelled.
  cbn [effects effect]. rewrite !no_cleanup_effects, !join_effects.
  rewrite <- !orb_assoc. destruct (a 0), (a 1), (a 2), (a 3);
    cbn [andb orb negb app]; try reflexivity.
  all: destruct (a 4), (a 11), (a 5 || (a 6 || a 8)); reflexivity.
Qed.

Theorem early (a : Answers) : a 0 = true ->
  path a request = (DropHelper :: Accept :: fst (path a (cleanup Cancelled)),
                    snd (path a (cleanup Cancelled))).
Proof.
  intro E. unfold request, unstarted, cancel. cbn [path]. rewrite E.
  destruct (path a (cleanup Cancelled)); reflexivity.
Qed.

(* The one-child projection uses the same collection policy as the
   arbitrary-length scope. *)
Definition child_status (a : Answers) value :=
  if a 6 then Recorded (OutFailed 1)
  else if a 4 then Live (OutOk value) 1 1 else Recorded (OutOk value).

Definition observed r :=
  match outcome r with
  | OutOk _ => JoinOk
  | OutCancelled => JoinCancelled
  | _ => JoinFailed
  end.

Theorem child_result (a : Answers) value :
  let c := worker 1 (child_status a value) in
  map observed (collect (a 5) [c]) = firstn 1 (fst (path a (joined (a 4)))).
Proof.
  unfold joined, child_status, cancel. cbn [path].
  destruct (a 4), (a 5), (a 6); cbn [path]; repeat rewrite cleanup_trace;
    try destruct (path a final_checkpoint); reflexivity.
Qed.

End HandlerRequest.
