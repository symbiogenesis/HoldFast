(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import source_machine source_machine_progress.
Import ListNotations SourceMachine MachineProgress.

Module MachineReview.

Theorem complete : forall m (domain : list state),
  (forall s, reachable m s -> In s domain) ->
  exists xs, explore m (length domain) = Some xs.
Proof. exact SourceMachine.termination. Qed.

Theorem graph : forall m fuel xs,
  explore m fuel = Some xs ->
  NoDup xs /\ (forall s, In s xs <-> reachable m s) /\
  (forall s a t, In (s,a,t) (edges m xs) <-> reachable m s /\ transition m s a t) /\
  (forall inv always, check m xs inv always = true <->
     always (reset m) (reset m) = true /\
     (forall s, reachable m s -> inv s = true) /\
     (forall s a t, reachable m s -> transition m s a t -> always s t = true)) /\
  (forall query, deadlock_free m xs query = true <->
     (exists s, reachable m s /\ query s = true) /\
     forall s, reachable m s -> query s = true -> exists a t, transition m s a t).
Proof.
  intros m fuel xs ran. destruct (exact_states _ _ _ ran) as [uniq states].
  split; [assumption|]. split; [assumption|]. split; [exact (exact_edges _ _ _ ran)|].
  split; [intros; apply (safety _ _ _ _ _ ran)|intros; apply (deadlocks _ _ _ _ ran)].
Qed.

Theorem witness : forall m trigger goal weak strong r,
  verify m trigger goal weak strong r = true <->
  path m (reset m) (before r) (start r) /\ trigger (start r) = true /\
  path m (start r) (waiting r) (stop r) /\ goal (stop r) = false /\
  (forall e, In e (waiting r) -> goal (source e) = false) /\
  (forall e, In e (loop r) -> goal (source e) = false) /\
  match loop r with
  | [] => forall a t, ~ transition m (stop r) a t
  | _::_ => path m (stop r) (loop r) (stop r) /\
      (forall a, In a weak -> (forall e, In e (loop r) -> enabled m (source e) a) ->
        exists e, In e (loop r) /\ action e = a) /\
      (forall a, In a strong -> (exists e, In e (loop r) /\ enabled m (source e) a) ->
        exists e, In e (loop r) /\ action e = a)
  end.
Proof.
  intros m trigger goal weak strong r. rewrite counterexample.
  unfold violation, fair_end. destruct (loop r); reflexivity.
Qed.

Theorem guarantee : forall m fuel given trigger goal weak p states acts,
  certify m fuel given trigger goal weak p = true ->
  reachable m (states 0) -> trigger (states 0) = true ->
  (forall i, transition m (states i) (acts i) (states (S i))) ->
  (forall a, In a weak -> forall k, (forall i, k <= i -> enabled m (states i) a) ->
    exists i, k <= i /\ acts i = a) ->
  ~ (forall i, goal (states i) = false).
Proof. exact MachineProgress.progress. Qed.

(* Actions 0 and 1 stutter or swap the two old fields. Both delivery
   actions leave the pending region. Action 2 stays enabled throughout,
   while action 3 is enabled only on alternating visits to left. *)
Definition left : state := [0;1].
Definition right : state := [1;0].
Definition delivered : state := [2;2].
Definition head s := nth 0 s 0.
Definition trigger s := head s =? 0.
Definition goal s := head s =? 2.
Definition test a s := negb (goal s) && if a =? 3 then trigger s else true.
Definition write a i : option (state -> nat) :=
  match a with
  | 0 => None
  | 1 => Some (fun s => nth (1-i) s 0)
  | _ => Some (fun _ => 2)
  end.
Definition sample := program left [0;1;2;3] test write.
Definition complete_states := match explore sample 1 with Some xs => xs | None => [] end.
Definition recorded := edges sample complete_states.
Definition omit_delivery := filter (fun e => negb (action e =? 2)) recorded.
Definition policy2 := ranking (fun _ => 0) (fun _ => 2).
Definition swap := [(left,1,right); (right,1,left)].
Definition repeat_left := (left,0,left) :: swap.
Definition cycle log := MachineProgress.witness [] left [] left log.
Definition check_cycle weak strong log := verify sample trigger goal weak strong (cycle log).
Definition too_late := MachineProgress.witness [] left [(left,2,delivered)] delivered [].
Definition no_actions := program left [] test write.
Definition invariant s := head s <=? 2.

Theorem controls :
  update sample left 1 = right /\
  explore sample 0 = None /\
  length complete_states = 3 /\ length recorded = 7 /\
  covered sample complete_states = true /\
  check sample complete_states invariant (fun _ _ => true) = true /\
  check sample complete_states (fun s => negb (goal s)) (fun _ _ => true) = false /\
  check sample complete_states invariant (fun s t => negb (same s t) || trigger s) = false /\
  deadlock_free sample complete_states trigger = true /\
  deadlock_free sample complete_states goal = false /\
  deadlock_free sample complete_states (fun s => head s =? 4) = false /\
  check_cycle [] [] swap = true /\
  check_cycle [2] [] swap = false /\
  check_cycle [3] [] swap = true /\
  check_cycle [] [3] swap = false /\
  check_cycle [0;1] [] repeat_left = true /\
  check_cycle [] [] [(left,0,left)] = true /\
  check_cycle [] [] [(left,1,right)] = false /\
  check_cycle [] [] [(left,1,left)] = false /\
  check_cycle [] [] [] = false /\
  verify no_actions trigger goal [] [] (cycle []) = true /\
  verify sample trigger goal [] [] too_late = false /\
  certify sample 1 recorded trigger goal [2] policy2 = true /\
  certify sample 1 recorded trigger goal [] policy2 = false /\
  certify sample 1 omit_delivery trigger goal [2] policy2 = false /\
  certify sample 1 recorded (fun s => head s =? 4) goal [2] policy2 = false /\
  certify sample 0 recorded trigger goal [2] policy2 = false.
Proof. vm_compute. repeat split. Qed.

Theorem scheduler : forall m trigger goal weak strong r,
  verify m trigger goal weak strong r = true -> loop r <> [] ->
  exists states acts,
    states 0 = stop r /\ reachable m (states 0) /\
    (forall i, transition m (states i) (acts i) (states (S i))) /\
    (forall i, goal (states i) = false) /\
    (forall a, In a weak -> forall k, (forall i, k <= i -> enabled m (states i) a) ->
      exists i, k <= i /\ acts i = a) /\
    (forall a, In a strong ->
      (forall k, exists i, k <= i /\ enabled m (states i) a) ->
      forall k, exists i, k <= i /\ acts i = a).
Proof. exact MachineProgress.periodic. Qed.

Theorem sample_finite : finite sample [left;right;delivered].
Proof.
  assert (done : explore sample 1 = Some complete_states) by reflexivity.
  intros s reached. apply (proj2 (exact_states _ _ _ done)) in reached.
  vm_compute in reached. cbn. intuition congruence.
Qed.

Theorem sample_progress states acts :
  reachable sample (states 0) -> trigger (states 0) = true ->
  (forall i, transition sample (states i) (acts i) (states (S i))) ->
  weakly_fair sample [2] states acts ->
  ~ (forall i, goal (states i) = false).
Proof. exact (progress sample 1 recorded trigger goal [2] policy2 states acts eq_refl). Qed.

End MachineReview.
