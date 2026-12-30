(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_async_laws handler_request handler_storage handler_visitor
  handler_lease handler_dispatch handler_restart.
Import ListNotations HandlerAsyncLaws HandlerRequest HandlerStorage HandlerVisitor
  HandlerLease HandlerDispatch HandlerRestart.

(* The [service interface](../toolchain/handler_dispatch.c#hf_rotation) adds
   a namespace to the slot ticket. A mismatched epoch projects to a generation
   outside the slot's issue range. *)
Module HandlerService.

Record Input := offered { env : nat; cancel : option Key }.
Definition project k o :=
  offer (env o)
    (match cancel o with
     | None => None
     | Some h =>
         if namespace h =? k then Some (handle h)
         else Some (mkHandle (h_slot (handle h)) 256)
     end).

Theorem control_key b j n r log env h :
  slot b j = Active n r log -> n <= 255 ->
  sent (index j) n (project (epoch b) (offered env (Some h))) = matches b j h.
Proof.
  intros S N. unfold matches. rewrite S.
  unfold sent,project. cbn [ticket cancel]. destruct (namespace h =? epoch b); [reflexivity|].
  unfold check. cbn [h_inc].
  rewrite (proj2 (Nat.eqb_neq 256 n) ltac:(lia)), andb_false_r. reflexivity.
Qed.

(* The PC carries the decision across the pause. Further offers during
   cleanup can only report another delivery. *)
Lemma kept i n p ts z :
  checked i n p ts z -> p <> Running ->
  exit_matches p z = true /\ ~ In CancelNow (map reply ts).
Proof.
  induction ts as [|t rest IH]; intros H Closed; [split; [exact H|intro Bad; contradiction]|].
  cbn [checked] in H. destruct H as [Q [R [_ [_ [_ [_ Rest]]]]]].
  assert (Stage : checkpoint t = 7 \/ checkpoint t = 9).
  { destruct p; try contradiction; destruct (checkpoint t) as
      [|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]; try discriminate; auto. }
  assert (M : mode p (checkpoint t) (sent i n (input t)) (events t) = p) by
    (destruct Stage as [E|E]; now rewrite E).
  rewrite M in Rest. destruct (IH Rest Closed) as [A B].
  split; [exact A|]. cbn [map]. intros [Bad|Bad]; [|contradiction].
  rewrite R in Bad. unfold decide in Bad.
  destruct (ticket (input t)) as [h|]; [|discriminate]. destruct (check i n h); [|discriminate].
  destruct Stage as [E|E]; rewrite E in Bad; discriminate.
Qed.

Definition decision_eq (a b : Decision) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Theorem cancellation i n p ts z :
  checked i n p ts z -> In CancelNow (map reply ts) ->
  (z = 1 \/ z = 4) /\ count_occ decision_eq (map reply ts) CancelNow = 1.
Proof.
  revert p. induction ts as [|t rest IH]; intros p H; [contradiction|].
  cbn [checked] in H. destruct H as [Q [R [_ [_ [_ [_ Rest]]]]]].
  cbn [map In]. destruct (reply t) eqn:D;
    try solve [intros [Bad|Hit]; [discriminate|now apply IH with (p := mode p (checkpoint t)
      (sent i n (input t)) (events t))]].
  intros _. assert (M : mode p (checkpoint t) (sent i n (input t)) (events t) = Cancelling).
  { unfold decide in R. unfold sent. destruct (ticket (input t)) as [h|]; [|discriminate].
    destruct (check i n h); [|discriminate].
    destruct (checkpoint t) as [|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]; try discriminate; reflexivity. }
  rewrite M in Rest. destruct (kept i n Cancelling rest z Rest ltac:(discriminate)) as [End No].
  split.
  - unfold exit_matches in End. apply orb_true_iff in End. rewrite !Nat.eqb_eq in End. tauto.
  - change (S (count_occ decision_eq (map reply rest) CancelNow) = 1).
    f_equal. now apply (proj1 (count_occ_not_In decision_eq _ _)).
Qed.

(* A pair has a fixed first seat and a fixed second seat. Each seat
   executes a complete burst before its peer. Finished seats add no rows. *)
Definition actions i n t :=
  polls i n (repeat (bits i n (input t)) (length (events t))).
Definition group j n t := map (Single j) (actions (index j) n t).

Fixpoint weave n m (a b : list Turn) :=
  match a,b with
  | [],_ => flat_map (group true m) b
  | _,[] => flat_map (group false n) a
  | t::l,u::r => group false n t ++ group true m u ++ weave n m l r
  end.

Lemma through code x y j turns n b :
  run code x y b (flat_map (group j n) turns) =
    if j then bank (epoch b) (first b) (history code x y 1 (polls 1 n (masks 1 n turns)) (second b))
    else bank (epoch b) (history code x y 0 (polls 0 n (masks 0 n turns)) (first b)) (second b).
Proof.
  assert (Pack : flat_map (group j n) turns =
    map (Single j) (polls (index j) n (masks (index j) n turns))).
  { unfold group, actions, masks, polls.
    induction turns as [|t ts IH]; [reflexivity|].
    cbn [flat_map]. now rewrite IH, !map_app. }
  rewrite Pack. destruct j; cbn [index].
  - generalize (polls 1 n (masks 1 n turns)). intros acts.
    unfold history,run. induction acts in b |- *; [now destruct b|].
    cbn [map fold_left]. now rewrite IHacts.
  - generalize (polls 0 n (masks 0 n turns)). intros acts.
    unfold history,run. induction acts in b |- *; [now destruct b|].
    cbn [map fold_left]. now rewrite IHacts.
Qed.

Theorem isolation code x y n m a b s :
  run code x y s (weave n m a b) =
  bank (epoch s) (history code x y 0 (polls 0 n (masks 0 n a)) (first s))
                 (history code x y 1 (polls 1 m (masks 1 m b)) (second s)).
Proof.
  induction a as [|t l IH] in b,s |- *.
  - apply (through code x y true b m s).
  - destruct b as [|u r]; [apply (through code x y false (t::l) n s)|].
    cbn [weave]. unfold run at 1. rewrite !fold_left_app.
    assert (SingleTurn : forall j i w b,
        run code x y b (group j i w) =
          if j then bank (epoch b) (first b) (history code x y 1 (actions 1 i w) (second b))
          else bank (epoch b) (history code x y 0 (actions 0 i w) (first b)) (second b)).
    { intros. pose proof (through code x y j [w] i b) as T.
      unfold masks in T. cbn [flat_map] in T. now rewrite !app_nil_r in T. }
    unfold run in IH,SingleTurn. rewrite IH, !SingleTurn.
    cbn [epoch first second]. unfold actions, history, masks, polls. cbn [flat_map].
    now rewrite !map_app,!fold_left_app.
Qed.

Definition cost a b gaps := work a + work b + fold_right Nat.add 0 gaps.

Theorem rotation code x y k n m a b gaps g :
  code = binary request -> n <= 255 -> m <= 255 ->
  length a = 5 -> length b = 5 -> length gaps = 10 -> Forall (fun d => d <= g) gaps ->
  exists v w l r,
    serve code x y 0 n (map (project k) a) initial = Some (v,l) /\
    serve code x y 1 m (map (project k) b) initial = Some (w,r) /\
    checked 0 n Running l (status v) /\ checked 1 m Running r (status w) /\
    finished x y v (rows l) /\ finished x y w (rows r) /\
    run code x y (bank k (Idle n) (Idle m))
      (Single false Bind :: Single true Bind :: weave n m l r) =
      bank k (Active n v (rows l)) (Active m w (rows r)) /\
    cost l r gaps <= 68 + 10*g.
Proof.
  intros E N M L R G Bounds.
  destruct (service code x y 0 n (map (project k) a) E N ltac:(now rewrite length_map))
    as [v [l [A [C [_ [W [F [U _]]]]]]]].
  destruct (service code x y 1 m (map (project k) b) E M ltac:(now rewrite length_map))
    as [w [r [B [D [_ [P [H [V _]]]]]]]].
  exists v,w,l,r. split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact D|].
  split; [exact F|]. split; [exact H|]. split.
  - change (run code x y (bank k (move code x y 0 (Idle n) Bind) (move code x y 1 (Idle m) Bind))
      (weave n m l r) = bank k (Active n v (rows l)) (Active m w (rows r))).
    rewrite isolation. cbn [epoch first second]. unfold history in *. cbn [fold_left] in U,V. now rewrite U,V.
  - assert (S : fold_right Nat.add 0 gaps <= length gaps * g) by
      (clear G; induction Bounds; cbn; lia).
    unfold cost. rewrite G in S. lia.
Qed.

Definition longest i :=
  [offer 2 None; offer 16 None; offer 0 None;
   offer 0 (Some (mkHandle i 0)); offer 0 (Some (mkHandle i 0))].

Example tight :
  match serve (binary request) 17 25 0 0 (longest 0) initial,
        serve (binary request) 17 25 1 0 (longest 1) initial with
  | Some (v,a), Some (w,b) =>
      length a = 5 /\ length b = 5 /\ cost a b (repeat 3 10) = 98 /\
      status v = 1 /\ status w = 1
  | _,_ => False
  end.
Proof. vm_compute. repeat split. Qed.

End HandlerService.
