(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_request handler_reactions.
Import ListNotations HandlerRequest HandlerReactions.

(* [Fixed frame storage](../../docs/extensions/handlers-async.md#frames-child-ownership-and-reaction-execution).
   A terminal hold keeps the commit receipt, if any, and withholds reuse.
   Inactive data fields are scrubbed. A zero value is a valid receipt. *)
Module HandlerStorage.

Record Frame := frame {
  helper : bool;
  child : bool;
  left : nat;
  right : nat;
  published : bool;
  result : nat;
  reusable : bool
}.

Definition empty := frame false false 0 0 false 0 false.

Definition update x y s e :=
  match e with
  | EnterHelper => frame true false 0 0 false 0 false
  | TakeHelper => frame false false x 0 false 0 false
  | Spawn => frame false true (left s) 0 false 0 false
  | JoinOk => frame false false (left s) y false 0 false
  | Full | JoinFailed | JoinCancelled | Accept | DropHelper => empty
  | Commit => frame false false 0 0 true (left s + right s) false
  | Release => frame false false 0 0 (published s) (result s) true
  | ParkHelper | ParkChild | TooLate | Cleanup | Repeated => s
  end.

Definition layout x y p :=
  match p with
  | Reading | WaitingRead => frame true false 0 0 false 0 false
  | ReadDone => frame false false x 0 false 0 false
  | Registered | WaitingChild => frame false true x 0 false 0 false
  | Collected => frame false false x y false 0 false
  | Committed | Late => frame false false 0 0 true (x + y) false
  | Released Success => frame false false 0 0 true (x + y) true
  | Released _ => frame false false 0 0 false 0 true
  | _ => empty
  end.

(* A cleaning phase can only arise from the two cleanup entrances. *)
Definition consistent p :=
  match p with
  | Cleaning r | Cleaned r => r = Cancelled \/ r = Failure
  | _ => True
  end.

Lemma preservation x y p q e :
  consistent p -> advance p e = Some q ->
  consistent q /\ update x y (layout x y p) e = layout x y q.
Proof.
  destruct p, e; cbn; intros H E; try discriminate;
    inversion E; subst; cbn in *; try (destruct H as [H|H]; subst); intuition discriminate.
Qed.

Theorem every_prefix x y r before after :
  forall p, consistent p -> follows p (before ++ after) r ->
  exists q, consistent q /\ follows q after r /\
    fold_left (update x y) before (layout x y p) = layout x y q.
Proof.
  induction before as [|e es IH]; intros p C Path.
  - exists p. auto.
  - cbn in Path. destruct Path as [q [E F]].
    destruct (preservation x y p q e C E) as [K U].
    cbn [fold_left]. rewrite U. now apply IH.
Qed.

Theorem bounded x y p :
  x <= 255 -> y <= 255 ->
  let s := layout x y p in
  left s <= 255 /\ right s <= 255 /\ result s <= 510 /\
  (helper s && child s) = false /\
  (reusable s = true -> helper s = false /\ child s = false).
Proof.
  intros X Y. destruct p; try match goal with r : Exit |- _ => destruct r end; cbn; intuition lia.
Qed.

Definition returns x y r s :=
  helper s = false /\ child s = false /\ left s = 0 /\ right s = 0 /\
  match r with
  | Held => reusable s = false /\ (published s = true -> result s = x + y)
  | Success => reusable s = true /\ published s = true /\ result s = x + y
  | _ => reusable s = true /\ published s = false /\ result s = 0
  end.

Theorem returned x y es r :
  follows Dormant es r -> returns x y r (fold_left (update x y) es empty).
Proof.
  intro H. rewrite <- (app_nil_r es) in H.
  destruct (every_prefix x y r es [] Dormant I H) as [q [_ [End EQ]]].
  change empty with (layout x y Dormant). rewrite EQ.
  unfold returns. cbn [follows] in End. destruct r; cbn in End; try subst q; try solve [repeat split].
  destruct q; cbn in End; try contradiction; cbn; intuition discriminate.
Qed.

Theorem lowered_result x y a cut :
  cut <= length (lower request) ->
  let saved := run a cut (Running (lower request) [] 0) in
  match run a (length (lower request) - cut) saved with
  | Running _ _ _ => False
  | Halted r es _ => returns x y r (fold_left (update x y) es empty)
  end.
Proof.
  intro H. cbv zeta. rewrite every_cut by exact H. apply returned, protocol.
Qed.

End HandlerStorage.
