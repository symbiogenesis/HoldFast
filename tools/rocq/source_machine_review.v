(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import source_machine source_machine_progress source_machine_search source_machine_fair
  source_machine_decision source_machine_model.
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

Import MachineSearch MachineFair MachineDecision.

(* State the recurrence condition directly. A fair action cannot cease
   while every suffix still permits another enabling. *)
Theorem arbitrary : forall m domain trigger goal weak strong,
  (forall s, reachable m s -> In s domain) ->
  ((exists s, reachable m s /\ trigger s = true /\
    ((exists t wait, path m s wait t /\
         (forall e, In e wait -> goal (source e) = false) /\
         goal t = false /\ (forall a u, ~ transition m t a u)) \/
     (exists states acts, states 0 = s /\
       (forall i, transition m (states i) (acts i) (states (S i))) /\
       (forall i, goal (states i) = false) /\
       (forall a, In a weak -> forall k, (forall i, k <= i -> enabled m (states i) a) ->
          exists i, k <= i /\ acts i = a) /\
       (forall a, In a strong ->
          (forall k, ~ (forall i, k <= i -> ~ enabled m (states i) a)) ->
          (forall k, ~ (forall i, k <= i -> acts i <> a)))))) <->
    exists r, verify m trigger goal weak strong r = true).
Proof. exact MachineFair.equivalence. Qed.

(* One can choose the stronger, positive scheduler witness. Each
   strongly fair action has an explicit cutoff or an occurrence after
   every supplied bound. Neither direction requires a stream oracle. *)
Theorem positive : forall m domain trigger goal weak strong,
  (forall s, reachable m s -> In s domain) ->
  (failure m trigger goal weak strong <->
    exists s, reachable m s /\ trigger s = true /\
    (terminal m goal s \/ exists states acts, states 0 = s /\
      (forall i, transition m (states i) (acts i) (states (S i))) /\
      (forall i, goal (states i) = false) /\ weakly_fair m weak states acts /\
      (forall a, In a strong ->
        (exists j, forall i, j <= i -> ~ enabled m (states i) a) \/
        (forall k, exists i, k <= i /\ acts i = a)))).
Proof.
  intros m domain trigger goal weak strong bounded. split.
  - rewrite (equivalence _ _ _ _ _ _ bounded). intros [r ok]. exists (start r).
    exact (realize _ _ _ _ _ _ ok).
  - intros [s [seen [hit [dead|(states & acts & first & moves & absent & w & f)]]]].
    + exists s. split; [assumption|]. split; [assumption|now left].
    + exists s. split; [assumption|]. split; [assumption|]. right. exists states,acts.
      split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|now apply served].
Qed.

Theorem nonvacuous : forall m fuel xs s weak strong,
  explore m fuel = Some xs -> reachable m s ->
  (exists t wait, path m s wait t /\ forall a u, ~ transition m t a u) \/
  (exists states acts, states 0 = s /\
    (forall i, transition m (states i) (acts i) (states (S i))) /\
    weakly_fair m weak states acts /\ strongly_fair m strong states acts).
Proof.
  intros m fuel xs s weak strong done seen.
  destruct (continuation _ _ _ _ weak strong done seen)
    as [(t & wait & path & _ & _ & dead)|(states & acts & begins & steps & _ & w & f)].
  - left. now exists t,wait.
  - right. exists states,acts. split; [assumption|]. split; [assumption|].
    split; [assumption|now apply recurring].
Qed.

Theorem checked : forall m fuel given inv always trigger goal weak strong answer,
  decide m fuel given inv always trigger goal weak strong = Some answer <->
  ((exists xs, explore m fuel = Some xs /\ given = edges m xs) /\
    safe m inv always /\
    (forall a, In a (actions m) -> exists s, reachable m s /\ enabled m s a) /\
    (exists s, reachable m s /\ trigger s = true)) /\
  (answer = false <-> failure m trigger goal weak strong).
Proof. exact MachineDecision.decision. Qed.

Theorem sufficient : forall m domain given inv always trigger goal weak strong,
  (forall s, reachable m s -> In s domain) ->
  exists xs, explore m (length domain) = Some xs /\
    forall fuel, length domain <= fuel ->
    decide m fuel given inv always trigger goal weak strong =
    decide m (length domain) given inv always trigger goal weak strong.
Proof.
  intros m domain given inv always trigger goal weak strong bounded.
  destruct (termination _ _ bounded) as [xs done]. exists xs. split; [assumption|].
  intros fuel limit. eapply settled; eassumption.
Qed.

Theorem resolved : forall d graph request response weak strong answer,
  MachineModel.audit d graph request response weak strong = Some answer <->
  eligible (MachineModel.interpret d) (length graph) graph
    (MachineModel.invariant d) (MachineModel.preserved d) (MachineModel.test request) /\
  (answer = false <-> failure (MachineModel.interpret d)
    (MachineModel.test request) (MachineModel.test response) weak strong).
Proof. exact MachineModel.correspondence. Qed.

Definition answer_for fuel given test :=
  decide sample fuel given invariant (fun _ _ => true) test goal.

Definition paired := program left [0;1;2] (fun _ _ => true)
  (fun a _ => if a =? 2 then Some (fun _ => 2) else None).

Theorem decisions :
  answer_for 1 recorded trigger [] [] = Some false /\
  answer_for 1 recorded trigger [1;3] [] = Some false /\
  answer_for 1 recorded trigger [1] [3] = Some true /\
  answer_for 1 recorded trigger [] [3] = Some false /\
  answer_for 1 recorded trigger [2] [] = Some true /\
  answer_for 1 omit_delivery trigger [2] [] = None /\
  answer_for 1 recorded (fun s => head s =? 4) [2] [] = None /\
  answer_for 0 recorded trigger [2] [] = None /\
  decide sample 1 recorded (fun s => negb (goal s)) (fun _ _ => true) trigger goal [] [] = None /\
  decide sample 1 recorded invariant (fun s t => negb (same s t)) trigger goal [] [] = None /\
  decide no_actions 0 [] invariant (fun _ _ => true) trigger goal [] [] = Some false /\
  decide paired 1 (edges paired [left;delivered]) invariant (fun _ _ => true) trigger goal [0] [1] = Some false /\
  decide paired 1 (edges paired [left;delivered]) invariant (fun _ _ => true) trigger goal [0] [1;2] = Some true.
Proof. vm_compute. repeat split. Qed.

Import MachineModel.

Definition increment := Binary Add (Current 0) (Literal 1).
Definition pending_first := Binary Eq (Current 0) (Literal 0).
Definition complete_first := Binary Eq (Current 0) (Literal 1).
Definition example_machine := resolved [Literal 0]
  [move pending_first [Some increment]; move (Literal 1) [None]]
  [Binary Le (Current 0) (Literal 1)] [Binary Le (Prior 0) (Current 0)].
Definition proposal : list event := [([0],0,[1]); ([0],1,[0]); ([1],1,[1])].

Theorem production_controls :
  audit example_machine proposal pending_first complete_first [0] [] = Some true /\
  audit example_machine proposal pending_first complete_first [] [] = Some false /\
  audit example_machine (tl proposal) pending_first complete_first [0] [] = None /\
  audit example_machine (([0],0,[0]) :: tl proposal) pending_first complete_first [0] [] = None /\
  eval [] [255] increment = None /\
  eval [] [] (Binary Sub (Literal 0) (Literal 1)) = None /\
  eval [] [] (Binary Mul (Literal 16) (Literal 16)) = None /\
  eval [] [255] (Binary And (Literal 0) increment) = Some 0 /\
  eval [] [255] (Choose (Literal 1) (Literal 5) increment) = Some 5.
Proof. vm_compute. repeat split. Qed.

End MachineReview.
