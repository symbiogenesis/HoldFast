(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_async_laws handler_request handler_reactions handler_storage handler_visitor.
Import ListNotations HandlerAsyncLaws HandlerRequest HandlerReactions HandlerStorage HandlerVisitor.

(* [Frame incarnations](../../docs/extensions/handlers-async.md#frames-child-ownership-and-reaction-execution)
   for one preassigned slot of the development visitor. A result is copied
   out once. The slot retains its backing on a held exit. *)
Module HandlerLease.

Inductive Slot :=
| Idle (next : nat)
| Active (inc : nat) (r : Registers) (log : list nat)
| Locked (inc : nat) (r : Registers) (log : list nat).

Inductive Action := Bind | Poll (h : Handle) (mask : nat) | Take (h : Handle).
Inductive Reply :=
| Issued (h : Handle)
| Visited (event : nat)
| Receipt (status : nat) (published : bool) (value : nat)
| Capacity | Exhausted | Stale | Pending | Complete | Fault.

Definition check i n h := (h_slot h =? i) && (h_inc h =? n).

Definition route code x y i s a : Slot * Reply :=
  match a, s with
  | Bind, Idle n =>
      if 255 <? n then (s, Exhausted)
      else (Active n initial [], Issued (mkHandle i n))
  | Bind, _ => (s, Capacity)
  | Poll h m, Active n r log =>
      if check i n h then
        if done r then (s, Complete)
        else match visit code x y m r with
             | Some (u,e) => (Active n u (log ++ [e]), Visited e)
             | None => (s, Fault)
             end
      else (s, Stale)
  | Take h, Active n r log =>
      if check i n h then
        if done r then
          let d := data r in
          (if reusable d then Idle (S n) else Locked n r log,
           Receipt (status r) (published d) (result d))
        else (s, Pending)
      else (s, Stale)
  | _, _ => (s, Stale)
  end.

Definition move code x y i s a := fst (route code x y i s a).
Definition history code x y i actions s := fold_left (move code x y i) actions s.

Definition well code x y s :=
  match s with
  | Idle n => n <= 256
  | Active n r log => n <= 255 /\ exists ms, execute code x y ms ready = Some (r,log)
  | Locked n r log => n <= 255 /\ done r = true /\ reusable (data r) = false /\
                       finished x y r log
  end.

(* A short terminating path is also a completed path of length at least 22:
   padding after the last row changes neither the record nor the transcript. *)
Lemma early_exit code x y masks r log :
  code = binary request -> execute code x y masks ready = Some (r,log) ->
  done r = true -> finished x y r log.
Proof.
  intros E Run D.
  destruct (terminal_state code x y (masks ++ repeat 0 22) E
    ltac:(rewrite length_app, repeat_length; lia)) as [u [t [Full End]]].
  unfold execute in *. rewrite fold_left_app, Run, stopped in Full by exact D.
  now injection Full as A B; subst.
Qed.

Theorem healthy code x y i s a :
  code = binary request -> well code x y s ->
  well code x y (move code x y i s a) /\ snd (route code x y i s a) <> Fault.
Proof.
  intros E W. unfold move.
  destruct a as [|h m|h], s as [n|n r log|n r log];
    cbn [route]; try solve [split; [exact W|discriminate]].
  - destruct (255 <? n) eqn:N; [split; [exact W|discriminate]|].
    apply Nat.ltb_ge in N. split; [|discriminate]. split; [exact N|]. now exists [].
  - destruct (check i n h); [|split; [exact W|discriminate]].
    destruct (done r) eqn:D; [split; [exact W|discriminate]|].
    destruct W as [N [ms Run]].
    destruct (replay code x y (ms ++ [m]) E) as [u [trace [Next _]]].
    unfold execute in *. rewrite fold_left_app, Run in Next.
    cbn [fold_left push] in Next. rewrite D in Next.
    destruct (visit code x y m r) as [[v e]|] eqn:V; [|discriminate].
    split; [|discriminate]. split; [exact N|]. exists (ms ++ [m]).
    unfold execute. now rewrite fold_left_app, Run; cbn [fold_left push]; rewrite D, V.
  - destruct (check i n h); [|split; [exact W|discriminate]].
    destruct (done r) eqn:D; [|split; [exact W|discriminate]].
    destruct W as [N [ms Run]]. split; [|discriminate].
    destruct (reusable (data r)) eqn:G.
    + cbn [well fst]. lia.
    + cbn [well fst]. split; [exact N|]. split; [exact D|]. split; [exact G|].
      eapply early_exit; eassumption.
Qed.

Theorem invariant code x y i actions :
  code = binary request -> well code x y (history code x y i actions (Idle 0)).
Proof.
  intro E. unfold history. generalize (Nat.le_0_l 256).
  change (well code x y (Idle 0) ->
    well code x y (fold_left (move code x y i) actions (Idle 0))).
  generalize (Idle 0). induction actions as [|a rest IH]; intros s W; [exact W|].
  apply IH. exact (proj1 (healthy code x y i s a E W)).
Qed.

(* The release event precedes the final instruction. Only a returned
   request may be collected. Withheld backing never returns to the pool. *)
Theorem receipt code x y i s h t z b v :
  code = binary request -> well code x y s ->
  route code x y i s (Take h) = (t, Receipt z b v) ->
  exists n r log,
    s = Active n r log /\ h = mkHandle i n /\ finished x y r log /\
    z = status r /\ b = published (data r) /\ v = result (data r) /\
    (b = true -> v = x + y) /\
    t = if z =? 4 then Locked n r log else Idle (S n).
Proof.
  intros E W. destruct s as [n|n r log|n r log]; cbn [route]; try discriminate.
  destruct (check i n h) eqn:C; [|discriminate]. destruct (done r) eqn:D; [|discriminate].
  intro H. injection H as T Z B V. subst t z b v.
  unfold check in C. apply andb_true_iff in C as [A F]. apply Nat.eqb_eq in A, F.
  destruct h as [j k]. cbn in A, F. subst j k.
  destruct W as [N [ms Run]].
  pose proof (early_exit code x y ms r log E Run D) as End.
  exists n,r,log. split; [reflexivity|]. split; [reflexivity|]. split; [exact End|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  destruct End as [a [_ [Status [_ [_ [_ Out]]]]]]. rewrite Status.
  unfold returns in Out. destruct Out as [_ [_ [_ [_ O]]]].
  destruct (snd (path a request)); cbn [exit_code] in *;
    destruct O as [G Q]; rewrite G; intuition congruence.
Qed.

Definition floor s :=
  match s with Idle n | Active n _ _ => n | Locked n _ _ => S n end.

Lemma monotone code x y i s a : floor s <= floor (move code x y i s a).
Proof.
  unfold move. destruct s as [n|n r log|n r log], a; cbn [route fst floor]; try lia.
  - destruct (255 <? n); cbn [floor fst]; lia.
  - destruct (check i n h), (done r); cbn [fst floor]; try lia.
    destruct (visit code x y mask r) as [[u e]|]; cbn [floor fst]; lia.
  - destruct (check i n h), (done r); cbn [fst floor]; try lia.
    destruct (reusable (data r)); cbn [floor fst]; lia.
Qed.

Theorem stale code x y i s h t z b v actions m :
  route code x y i s (Take h) = (t, Receipt z b v) ->
  let later := history code x y i actions t in
  route code x y i later (Poll h m) = (later, Stale) /\
  route code x y i later (Take h) = (later, Stale).
Proof.
  assert (Future : forall u, floor u <= floor (history code x y i actions u)).
  { unfold history. induction actions as [|a rest IH]; intro u; [constructor|].
    cbn [fold_left]. eapply Nat.le_trans; [apply monotone|apply IH]. }
  destruct s as [n|n r log|n r log]; cbn [route]; try discriminate.
  destruct (check i n h) eqn:C; [|discriminate]. destruct (done r); [|discriminate].
  intro H. injection H as T _ _ _. subst t. cbv zeta.
  apply andb_true_iff in C as [_ K]. apply Nat.eqb_eq in K.
  pose (u := if reusable (data r) then Idle (S n) else Locked n r log).
  specialize (Future u). assert (G : floor u = S n) by
    (unfold u; destruct (reusable (data r)); reflexivity).
  rewrite G in Future. fold u. destruct (history code x y i actions u) as [|j q tr|];
    try solve [split; reflexivity].
  rename Future into Bound.
  all: cbn [floor] in Bound;
    assert (Bad : check i j h = false) by
      (unfold check; rewrite (proj2 (Nat.eqb_neq (h_inc h) j) ltac:(lia)), andb_false_r; reflexivity);
    cbn [route]; rewrite Bad; split; reflexivity.
Qed.

Theorem quarantined code x y i actions n r log :
  history code x y i actions (Locked n r log) = Locked n r log.
Proof.
  induction actions as [|a rest IH]; [reflexivity|]. destruct a; exact IH.
Qed.

Definition polls i n masks := map (Poll (mkHandle i n)) masks.

Lemma forward code x y i n masks :
  forall r log u trace,
  execute code x y masks (Some (r,log)) = Some (u,trace) ->
  history code x y i (polls i n masks) (Active n r log) = Active n u trace.
Proof.
  unfold history, polls, execute. induction masks as [|m rest IH];
    intros r log u trace Run; [now injection Run as E F; subst|].
  cbn [map fold_left]. unfold move at 2. cbn [route]. unfold check. cbn [h_slot h_inc]. rewrite !Nat.eqb_refl.
  cbn [fold_left push] in Run. destruct (done r); [now apply IH|].
  destruct (visit code x y m r) as [[s e]|]; [now apply IH|].
  assert (Faulted : fold_left (push code x y) rest None = None).
  { clear IH Run. induction rest; cbn; auto. }
  congruence.
Qed.

Theorem lifecycle code x y i n masks :
  code = binary request -> n <= 255 -> 22 <= length masks ->
  let s := history code x y i (Bind :: polls i n masks) (Idle n) in
  exists r trace,
    s = Active n r trace /\ finished x y r trace /\
    route code x y i s (Take (mkHandle i n)) =
      (if reusable (data r) then Idle (S n) else Locked n r trace,
       Receipt (status r) (published (data r)) (result (data r))).
Proof.
  intros E Room L. cbv zeta.
  destruct (terminal_state code x y masks E L) as [r [trace [Run End]]].
  exists r, trace. pose proof (forward code x y i n masks initial [] r trace Run) as F.
  assert (H : history code x y i (Bind :: polls i n masks) (Idle n) = Active n r trace).
  { unfold history. cbn [fold_left]. unfold move at 2. cbn [route]. rewrite (proj2 (Nat.ltb_ge _ _) Room). exact F. }
  rewrite H. split; [reflexivity|]. split; [exact End|].
  destruct End as [a [D _]]. cbn [route]. unfold check. cbn [h_slot h_inc]. now rewrite D, !Nat.eqb_refl.
Qed.

(* A ready, uncancelled client really reaches incarnation exhaustion by
   running the image. No unproved reset or hypothetical release step. *)
Definition ready_call i n :=
  Bind :: polls i n (repeat 0 22) ++ [Take (mkHandle i n)].

Lemma ready_image : execute (binary request) 17 25 (repeat 0 22) ready =
      Some (regs 387 17 true 0 (layout 17 25 (Released Success)),
        [16;0;18;2;22;5;24;26;28;7;32;11;34;38;15;40]).
Proof. vm_compute. reflexivity. Qed.

Lemma cycle code x y i n masks r log :
  n <= 255 -> execute code x y masks ready = Some (r,log) ->
  done r = true -> reusable (data r) = true ->
  history code x y i (Bind :: polls i n masks ++ [Take (mkHandle i n)]) (Idle n) = Idle (S n).
Proof.
  intros Room Run D G. rewrite app_comm_cons. unfold history.
  rewrite fold_left_app. cbn [fold_left].
  assert (Claim : move code x y i (Idle n) Bind = Active n initial []).
  { unfold move. cbn [route]. now rewrite (proj2 (Nat.ltb_ge _ _) Room). }
  rewrite Claim.
  pose proof (forward code x y i n masks initial [] _ _ Run) as F.
  unfold history in F. rewrite F. unfold move. cbn [route]. unfold check.
  cbn [h_slot h_inc]. now rewrite !Nat.eqb_refl, D, G.
Qed.

Lemma next_ready i n : n <= 255 ->
  history (binary request) 17 25 i (ready_call i n) (Idle n) = Idle (S n).
Proof.
  intro Room. exact (cycle (binary request) 17 25 i n (repeat 0 22)
    _ _ Room ready_image eq_refl eq_refl).
Qed.

Lemma repeated code x y i (trial : nat -> list Action) :
  (forall n, n <= 255 -> history code x y i (trial n) (Idle n) = Idle (S n)) ->
  forall n, n <= 256 -> exists actions, history code x y i actions (Idle 0) = Idle n.
Proof.
  intros Run n. induction n as [|n IH]; intro N; [now exists []|].
  destruct (IH ltac:(lia)) as [actions H]. exists (actions ++ trial n).
  unfold history in *. rewrite fold_left_app, H. apply Run. lia.
Qed.

Theorem exhausted i :
  exists actions, history (binary request) 17 25 i actions (Idle 0) = Idle 256 /\
    route (binary request) 17 25 i (Idle 256) Bind = (Idle 256, Exhausted).
Proof.
  destruct (repeated (binary request) 17 25 i (ready_call i) (next_ready i)
    256 (Nat.le_refl _)) as [actions H].
  exists actions. split; [exact H|reflexivity].
Qed.

Example gate_controls :
  let at_release := regs 15 20 false 0 (layout 17 25 (Released Success)) in
  let s := Active 8 at_release [15] in
  route [] 17 25 1 s (Take (mkHandle 1 8)) = (s, Pending) /\
  route [] 17 25 1 s (Poll (mkHandle 0 8) 0) = (s, Stale) /\
  route [] 17 25 1 s Bind = (s, Capacity) /\
  route [] 17 25 1 (Idle 256) Bind = (Idle 256, Exhausted).
Proof. repeat split. Qed.

End HandlerLease.
