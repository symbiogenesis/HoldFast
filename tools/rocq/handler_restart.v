(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_async_laws handler_request handler_storage handler_visitor handler_lease handler_dispatch.
Import ListNotations HandlerAsyncLaws HandlerRequest HandlerVisitor HandlerLease.

(* [Generation migration](../../docs/extensions/full-language-review.md#runtime-storage).
   A cooperative restart requires two idle seats. A crash or a lost namespace
   variable supplies no authority to take this step. *)
Module HandlerRestart.

Record Bank := bank { epoch : nat; first : Slot; second : Slot }.
Definition slot b (j : bool) := if j then second b else first b.
Definition index (j : bool) := if j then 1 else 0.
Definition fresh k := bank k (Idle 0) (Idle 0).
Definition quiet s := match s with Idle _ => true | _ => false end.

Inductive Verdict := Restarted | Occupied | OutOfEpochs.
Definition restart b :=
  if quiet (first b) && quiet (second b) then
    if epoch b <? 255 then (fresh (S (epoch b)),Restarted)
    else (b,OutOfEpochs)
  else (b,Occupied).

Theorem exact_gate b :
  (snd (restart b) = Restarted <->
   epoch b < 255 /\ exists l r, first b = Idle l /\ second b = Idle r) /\
  (snd (restart b) <> Restarted -> fst (restart b) = b).
Proof.
  unfold restart. destruct (first b) as [l|m u es|m u es], (second b) as [r|n v fs|n v fs]; cbn [quiet andb].
  1: { destruct (epoch b <? 255) eqn:L; cbn [fst snd].
    + apply Nat.ltb_lt in L. split; [split; [intros; split; [assumption|now exists l,r]|auto]|congruence].
    + apply Nat.ltb_ge in L. split; [split; [discriminate|intros [A _]; lia]|auto]. }
  all: split; [split; [discriminate|intros [_ [x [y [A B]]]]; discriminate]|auto].
Qed.

Inductive Command := Single (j : bool) (a : Action) | Reset.
Definition step code x y b cmd :=
  match cmd with
  | Reset => fst (restart b)
  | Single true a =>
      bank (epoch b) (first b) (move code x y 1 (second b) a)
  | Single false a =>
      bank (epoch b) (move code x y 0 (first b) a) (second b)
  end.
Definition run code x y b cmds := fold_left (step code x y) cmds b.

Definition healthy_bank code x y b :=
  epoch b <= 255 /\ well code x y (first b) /\ well code x y (second b).

Lemma safe code x y b cmd : code = binary request -> healthy_bank code x y b ->
  healthy_bank code x y (step code x y b cmd).
Proof.
  intros E [Limit [A B]]. unfold healthy_bank. destruct cmd as [[|] a|]; cbn [step epoch first second].
  - split; [assumption|]. split; [assumption|]. exact (proj1 (healthy _ _ _ 1 _ a E B)).
  - split; [assumption|]. split; [|assumption]. exact (proj1 (healthy _ _ _ 0 _ a E A)).
  - unfold restart. destruct (quiet (first b) && quiet (second b)); [|auto].
    destruct (epoch b <? 255) eqn:L; [|auto]. apply Nat.ltb_lt in L.
    cbn [fst fresh first second epoch well]. lia.
Qed.

Theorem protected code x y cmds :
  code = binary request -> healthy_bank code x y (run code x y (fresh 0) cmds).
Proof.
  intro E. assert (W : healthy_bank code x y (fresh 0)) by (cbv [healthy_bank fresh first second epoch well]; lia).
  unfold run. generalize dependent (fresh 0). induction cmds; intros b H; [exact H|].
  now apply IHcmds, safe.
Qed.

Definition advances b t :=
  epoch b < epoch t \/
  (epoch b = epoch t /\ forall j, floor (slot b j) <= floor (slot t j)).

Lemma advances_once code x y b cmd : advances b (step code x y b cmd).
Proof.
  unfold advances. destruct cmd as [[|] a|].
  - right. split; [reflexivity|]. intros [|]; [apply monotone|constructor].
  - right. split; [reflexivity|]. intros [|]; [constructor|apply monotone].
  - cbn [step]. unfold restart.
    destruct (quiet (first b) && quiet (second b)), (epoch b <? 255);
      cbn [fst fresh epoch]; try solve [left; lia]; right; split; auto.
Qed.

Theorem future code x y cmds : forall b, advances b (run code x y b cmds).
Proof.
  unfold run. induction cmds as [|c rest IH]; intro b.
  - right. split; [reflexivity|intro; constructor].
  - specialize (IH (step code x y b c)).
    pose proof (advances_once code x y b c) as H.
    cbn [fold_left]. destruct H as [A|[A M]], IH as [B|[B N]]; try solve [left; lia].
    right. split; [lia|]. intro j. specialize (M j). specialize (N j). lia.
Qed.

Record Key := key { namespace : nat; handle : Handle }.
Definition matches b j h :=
  match slot b j with
  | Active n _ _ => (namespace h =? epoch b) && check (index j) n (handle h)
  | _ => false
  end.

Definition retired b j h :=
  namespace h < epoch b \/
  (namespace h = epoch b /\ h_inc (handle h) < floor (slot b j)).

Lemma expired b j h : retired b j h -> matches b j h = false.
Proof.
  unfold retired,matches. destruct (slot b j) as [|n r log|]; try reflexivity.
  cbn [floor]. unfold check. intros H. apply not_true_is_false.
  intro A. repeat rewrite andb_true_iff in A. destruct A as [E [_ N]].
  apply Nat.eqb_eq in E,N. lia.
Qed.

Lemma forever code x y b j h cmds :
  retired b j h -> matches (run code x y b cmds) j h = false.
Proof.
  intro R. apply expired. pose proof (future code x y cmds b) as F.
  unfold retired in *. destruct F as [E|[E N]]; [lia|specialize (N j); lia].
Qed.

Theorem across_restart code x y b j h cmds :
  namespace h = epoch b -> snd (restart b) = Restarted ->
  matches (run code x y (fst (restart b)) cmds) j h = false.
Proof.
  intros E G. apply forever. unfold restart in *.
  destruct (quiet (first b) && quiet (second b)), (epoch b <? 255); try discriminate.
  left. cbn [fst fresh epoch]. lia.
Qed.

Theorem across_collection code x y b j h t z posted value cmds :
  namespace h = epoch b ->
  route code x y (index j) (slot b j) (Take (handle h)) = (t,Receipt z posted value) ->
  let next := step code x y b (Single j (Take (handle h))) in
  matches (run code x y next cmds) j h = false.
Proof.
  intros E TakeOk next. apply forever.
  assert (Here : slot next j = t) by
    (unfold next; destruct j; cbn [step slot index] in *; unfold move; now rewrite TakeOk).
  right. split; [unfold next; destruct j; exact E|]. rewrite Here.
  destruct (slot b j) as [|n r log|]; cbn [route] in TakeOk; try discriminate.
  destruct (check (index j) n (handle h)) eqn:C; [|discriminate].
  destruct (done r); [|discriminate]. injection TakeOk as T _ _ _. subst t.
  apply andb_true_iff in C as [_ N]. apply Nat.eqb_eq in N.
  destruct (HandlerStorage.reusable (data r)); cbn [floor]; lia.
Qed.

Lemma locked_step code x y b cmd j n r log :
  slot b j = Locked n r log -> slot (step code x y b cmd) j = Locked n r log.
Proof.
  destruct b as [k l h], j, cmd as [[|] a|]; cbn [slot step first second]; intro E;
    try solve [assumption | subst; destruct a; reflexivity].
  - subst h. unfold restart. cbn [first second quiet]. now rewrite andb_false_r.
  - subst l. reflexivity.
Qed.

Theorem held code x y j n r log cmds :
  forall b, slot b j = Locked n r log ->
    slot (run code x y b cmds) j = Locked n r log.
Proof.
  unfold run. induction cmds as [|c rest IH]; intros b H; [exact H|].
  now apply IH, locked_step.
Qed.

Example exhaustion :
  fst (restart (fresh 255)) = fresh 255 /\
  snd (restart (fresh 255)) = OutOfEpochs /\
  restart (bank 254 (Idle 256) (Idle 256)) = (fresh 255,Restarted) /\
  snd (restart (bank 254 (Active 2 initial []) (Idle 0))) = Occupied.
Proof. repeat split. Qed.

(* Four disjoint occupancy classes. Generation exhaustion and quarantine
   are distinct even when neither slot can accept a new binding. *)
Inductive Class := Free | Busy | HeldSlot | Spent.
Definition class s :=
  match s with
  | Idle n => if 255 <? n then Spent else Free
  | Active _ _ _ => Busy
  | Locked _ _ _ => HeldSlot
  end.

Theorem occupancy code x y i s :
  match class s with
  | Free => exists h, snd (route code x y i s Bind) = Issued h
  | Busy | HeldSlot => route code x y i s Bind = (s,Capacity)
  | Spent => route code x y i s Bind = (s,Exhausted)
  end.
Proof.
  destruct s as [n| |]; cbn [class route]; try reflexivity.
  destruct (255 <? n); [reflexivity|eexists; reflexivity].
Qed.

Definition used s :=
  match s with Idle n => n | Active n _ _ | Locked n _ _ => S n end.

Lemma debit code x y i s a :
  used (move code x y i s a) =
  used s + match snd (route code x y i s a) with Issued _ => 1 | _ => 0 end.
Proof.
  unfold move. destruct s as [n|n r log|n r log], a;
    cbn [route used fst snd]; try lia.
  - destruct (255 <? n); cbn [fst snd used]; lia.
  - destruct (check i n h), (done r); try destruct (visit code x y mask r) as [[v e]|];
      cbn [used fst snd]; lia.
  - destruct (check i n h), (done r), (HandlerStorage.reusable (data r));
      cbn [used fst snd]; lia.
Qed.

Definition issued code x y b cmd j :=
  match cmd with
  | Reset => 0
  | Single k a => if Bool.eqb k j then
       match snd (route code x y (index j) (slot b j) a) with Issued _ => 1 | _ => 0 end
      else 0
  end.
Definition consumed b j := epoch b * 256 + used (slot b j).

Lemma used_bound code x y s : well code x y s -> used s <= 256.
Proof. destruct s; cbn [well used]; intuition lia. Qed.

Lemma balance code x y b cmd j :
  healthy_bank code x y b ->
  consumed b j + issued code x y b cmd j <= consumed (step code x y b cmd) j.
Proof.
  intros [K [A B]]. unfold consumed.
  destruct cmd as [[|] a|].
  1,2: destruct j; cbn [issued step index slot epoch first second Bool.eqb];
    try rewrite debit; lia.
  cbn [issued step]. unfold restart.
  destruct (quiet (first b) && quiet (second b)), (epoch b <? 255);
    cbn [fst fresh epoch]; try lia.
  pose proof (used_bound _ _ _ _ A). pose proof (used_bound _ _ _ _ B).
  destruct j; cbn [slot first second used]; lia.
Qed.

Fixpoint count code x y b cmds j :=
  match cmds with
  | [] => 0
  | c::rest => issued code x y b c j + count code x y (step code x y b c) rest j
  end.

Theorem lifetime code x y j cmds :
  code = binary request -> count code x y (fresh 0) cmds j <= 256 * 256.
Proof.
  intro E.
  assert (Cap : forall b, healthy_bank code x y b ->
            consumed b j + count code x y b cmds j <= 256 * 256).
  { induction cmds as [|c rest IH]; intros b W.
    - destruct W as [K [A B]]. pose proof (used_bound _ _ _ _ A). pose proof (used_bound _ _ _ _ B).
      unfold consumed. destruct j; cbn [count slot first second]; lia.
    - specialize (IH _ (safe code x y b c E W)). pose proof (balance code x y b c j W).
      cbn [count]. lia. }
  specialize (Cap (fresh 0) ltac:(unfold healthy_bank; cbn [fresh epoch first second well]; lia)).
  destruct j; exact Cap.
Qed.

End HandlerRestart.
