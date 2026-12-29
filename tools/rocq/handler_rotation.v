(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_request handler_reactions handler_delivery handler_storage.
Import ListNotations HandlerRequest HandlerReactions HandlerDelivery.

(* [Activation cadence](../../docs/extensions/handlers-async.md#bounds-and-progress-premises).
   A visit advances exactly one row of a live request. The caller supplies
   disjoint slots and the elapsed gap and work bound for each visit. *)
Module HandlerRotation.

Definition Bank := nat -> State.
Definition Policy := nat -> Oracle.
Definition visit (o : Policy) (b : Bank) i : Bank :=
  fun j => if i =? j then step (o i (b i)) (b i) else b j.

Definition schedule o plan b := fold_left (visit o) plan b.
Definition visits i plan := count_occ Nat.eq_dec plan i.

(* Any interleaving projects to the isolated request, including its PC,
   branch observations and charge. No future visit is assumed. *)
Theorem isolated o plan b i :
  schedule o plan b i = drive (o i) (visits i plan) (b i).
Proof.
  unfold schedule, visits. revert b. induction plan as [|j rest IH]; intro b; [reflexivity|].
  cbn [fold_left count_occ]. rewrite IH. unfold visit at 1.
  destruct (Nat.eq_dec j i) as [E|N].
  - subst j. rewrite Nat.eqb_refl. reflexivity.
  - apply Nat.eqb_neq in N. now rewrite N.
Qed.

Fixpoint rounds (slots : list nat) n :=
  match n with 0 => [] | S k => slots ++ rounds slots k end.

Lemma covers slots i n : In i slots -> n <= visits i (rounds slots n).
Proof.
  intro M. unfold visits. induction n as [|n IH]; [constructor|].
  cbn [rounds]. rewrite count_occ_app.
  pose proof (proj1 (count_occ_In Nat.eq_dec slots i) M). lia.
Qed.

Lemma drive_add o s n m :
  drive o (n + m) s = drive o m (drive o n s).
Proof. revert s. induction n; intros; cbn; auto. Qed.

Lemma stable o r es t n : drive o n (Halted r es t) = Halted r es t.
Proof. induction n; cbn; auto. Qed.

Theorem sufficient o n : depth request <= n ->
  exists a, drive o n start = Halted (snd (path a request)) (fst (path a request)) (elapsed a request).
Proof.
  intros N. destruct (all_prefixes o) as [a A]. exists a.
  replace n with (depth request + (n - depth request)) by lia.
  rewrite drive_add, A by apply fits.
  pose proof (simulate a request _ [] [] 0 (Nat.le_refl _)) as E.
  rewrite app_nil_r in E. unfold start. rewrite E. apply stable.
Qed.

Definition safe x y state :=
  match state with
  | Running _ _ _ => False
  | Halted r es ticks =>
      follows Dormant es r /\ HandlerStorage.returns x y r
        (fold_left (HandlerStorage.update x y) es HandlerStorage.empty) /\
      ticks <= bound request
  end.

Theorem complete o plan i x y :
  depth request <= visits i plan ->
  safe x y (schedule o plan (fun _ => start) i).
Proof.
  intro V. destruct (sufficient (o i) _ V) as [a E].
  rewrite isolated, E. cbn [safe]. split; [apply protocol|].
  split; [apply HandlerStorage.returned, protocol|apply duration].
Qed.

Theorem rotation o slots x y :
  let plan := rounds slots (depth request) in
  length plan = length slots * depth request /\
  forall i, In i slots -> safe x y (schedule o plan (fun _ => start) i).
Proof.
  cbv zeta. split.
  - generalize (depth request). intro n. induction n as [|n IH]; cbn [rounds length].
    + now rewrite Nat.mul_0_r.
    + rewrite length_app, IH. lia.
  - intros i M. apply complete. now apply covers.
Qed.

(* One fewer visit really does leave the longest request unfinished. *)
Example tight :
  depth request = 22 /\
  match schedule (fun _ _ => worst) (rounds [0;1] 21) (fun _ => start) 1 with
  | Running _ _ _ => True
  | _ => False
  end.
Proof. split; [reflexivity|]. rewrite isolated. exact I. Qed.

End HandlerRotation.
