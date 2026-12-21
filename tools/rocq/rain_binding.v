(* SPDX-License-Identifier: Apache-2.0 *)
(* [Rain queue contract](../../docs/language/application-profile.md#rain-gauge-application). *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
Require Import Rain.
Import HoldFast_Rain.

Module RainQueue.
Local Open Scope bool_scope.

Record reading := sample {
  key : list (holdfast_int 0);
  rain : holdfast_int 1;
  band : holdfast_int 0
}.

Definition validated (r : reading) :=
  holdfast_d3_ValidRain (rain r) = true /\ band r = holdfast_d5_RainBand (rain r).

Record state := registration {
  generation : nat;
  live : bool;
  pending : list reading
}.

Definition close (s : state) := registration (generation s) false nil.

(* None covers exceptions and results that do not fit the input carrier. *)
Definition publish (s : state) (token : nat) (k : list (holdfast_int 0))
    (reply : option (holdfast_int 1)) (space : bool) : state :=
  if live s && Nat.eqb token (generation s) then
    match reply with
    | Some x =>
        if holdfast_d3_ValidRain x && (length (pending s) <? 4) && space then
          registration token true (pending s ++ sample k x (holdfast_d5_RainBand x) :: nil)
        else s
    | None => s
    end
  else s.

Theorem close_during_call : forall s t k reply space,
    publish (close s) t k reply space = close s.
Proof. reflexivity. Qed.

Theorem expired_after_reuse : forall s t k reply space,
    t <> generation s -> publish s t k reply space = s.
Proof.
  intros s t k reply space H. apply Nat.eqb_neq in H.
  unfold publish. rewrite H. destruct (live s); reflexivity.
Qed.

Theorem allocation_failure : forall s t k reply, publish s t k reply false = s.
Proof.
  intros s t k [x|]; unfold publish; destruct (live s && Nat.eqb t (generation s));
    try reflexivity. rewrite Bool.andb_false_r. reflexivity.
Qed.

Theorem rejected_result : forall s t k x space,
    holdfast_d3_ValidRain x = false -> publish s t k (Some x) space = s.
Proof.
  intros s t k x space H. unfold publish. rewrite H.
  destruct (live s && Nat.eqb t (generation s)); reflexivity.
Qed.

Theorem full_queue : forall s t k reply space,
    4 <= length (pending s) -> publish s t k reply space = s.
Proof.
  intros s t k [x|] space H; unfold publish; destruct (live s && Nat.eqb t (generation s));
    try reflexivity. apply Nat.ltb_ge in H. rewrite H, Bool.andb_false_r. reflexivity.
Qed.

Theorem publish_preserves : forall s t k reply space,
    Forall validated (pending s) -> length (pending s) <= 4 ->
    Forall validated (pending (publish s t k reply space)) /\
    length (pending (publish s t k reply space)) <= 4.
Proof.
  intros s t k [x|] space valid bound; unfold publish;
    destruct (live s && Nat.eqb t (generation s)); try (split; assumption).
  destruct (holdfast_d3_ValidRain x) eqn:H; try (split; assumption).
  destruct (length (pending s) <? 4) eqn:L; try (split; assumption).
  destruct space; try (split; assumption).
  cbn [pending andb]. split.
  - apply Forall_app. split. exact valid.
    constructor. split. exact H. reflexivity. constructor.
  - rewrite app_length, Nat.add_comm. apply Nat.ltb_lt in L. exact L.
Qed.

Theorem fifo_append : forall s k x,
    live s = true -> holdfast_d3_ValidRain x = true -> length (pending s) < 4 ->
    pending (publish s (generation s) k (Some x) true) =
    pending s ++ sample k x (holdfast_d5_RainBand x) :: nil.
Proof.
  intros s k x open valid room. apply Nat.ltb_lt in room. unfold publish.
  rewrite open, Nat.eqb_refl, valid, room. reflexivity.
Qed.

End RainQueue.
