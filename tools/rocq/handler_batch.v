(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_async_laws handler_request handler_storage handler_visitor
  handler_lease handler_budget handler_dispatch handler_restart handler_service.
Import ListNotations HandlerAsyncLaws HandlerRequest HandlerStorage HandlerVisitor
  HandlerLease HandlerDispatch HandlerRestart HandlerService.

(* [Paired owner calls](../toolchain/handler_dispatch.c#hf_start_pair).
   The owner serializes calls and keeps its keys and receipts separate from
   the bank. A refusal returns no output and consumes neither slot. *)
Module HandlerBatch.

Inductive Admission := BusyPair | SpentPair | Granted (left right : Key).
Definition token k i n := key k (mkHandle i n).
Definition binds := [Single false Bind; Single true Bind].
Definition start code x y b :=
  if quiet (first b) && quiet (second b) then
    let n := floor (first b) in let m := floor (second b) in
    if (255 <? n) || (255 <? m) then (b,SpentPair)
    else (run code x y b binds,Granted (token (epoch b) 0 n) (token (epoch b) 1 m))
  else (b,BusyPair).

Theorem admission code x y b :
  match first b, second b with
  | Idle n, Idle m =>
    (n <= 255 -> m <= 255 ->
      start code x y b =
        (bank (epoch b) (Active n initial []) (Active m initial []),
         Granted (token (epoch b) 0 n) (token (epoch b) 1 m))) /\
    (255 < n \/ 255 < m -> start code x y b = (b,SpentPair))
  | _,_ => start code x y b = (b,BusyPair)
  end.
Proof.
  destruct b as [k [n| |] [m| |]]; try reflexivity.
  cbv [start quiet first second andb floor run binds fold_left step epoch move route].
  split.
  - intros A B. now rewrite (proj2 (Nat.ltb_ge _ _) A), (proj2 (Nat.ltb_ge _ _) B).
  - intros [A|B]; [now rewrite (proj2 (Nat.ltb_lt _ _) A)|
      now rewrite (proj2 (Nat.ltb_lt _ _) B), orb_true_r].
Qed.

Inductive Collection := Invalid | Waiting | Collected (left right : Reply).
Definition returned_slot s := match s with Active _ r _ => done r | _ => false end.
Definition takes h g := [Single false (Take (handle h)); Single true (Take (handle g))].
Definition collect code x y b h g :=
  if matches b false h && matches b true g then
    if returned_slot (first b) && returned_slot (second b) then
      (run code x y b (takes h g),
       Collected (snd (route code x y 0 (first b) (Take (handle h))))
                 (snd (route code x y 1 (second b) (Take (handle g)))))
    else (b,Waiting)
  else (b,Invalid).

Theorem refusal code x y b h g :
  ((matches b false h = false \/ matches b true g = false) ->
    collect code x y b h g = (b,Invalid)) /\
  (matches b false h = true -> matches b true g = true ->
    (returned_slot (first b) = false \/ returned_slot (second b) = false) ->
    collect code x y b h g = (b,Waiting)).
Proof.
  unfold collect. split.
  - intros [A|B]; [now rewrite A|now rewrite B,andb_false_r].
  - intros A B [C|C]; [now rewrite A,B,C|now rewrite A,B,C,andb_false_r].
Qed.

Definition released n v log :=
  if status v =? 4 then Locked n v log else Idle (S n).
Definition report v := Receipt (status v) (published (data v)) (result (data v)).

Lemma take_one code x y i n v log :
  finished x y v log ->
  route code x y i (Active n v log) (Take (mkHandle i n)) =
    (released n v log,report v).
Proof.
  intros [a [D [Z [_ [_ [_ [_ [_ [_ [_ Outcome]]]]]]]]]].
  cbn [route]. unfold check, released, report. cbn [h_inc h_slot].
  rewrite !Nat.eqb_refl, D,Z.
  destruct (snd (path a request)); destruct Outcome as [G _]; now rewrite G.
Qed.

Theorem collection code x y k n m v w l r :
  finished x y v l -> finished x y w r ->
  let b := bank k (Active n v l) (Active m w r) in
  let h := token k 0 n in let g := token k 1 m in
  collect code x y b h g =
    (bank k (released n v l) (released m w r),Collected (report v) (report w)).
Proof.
  intros F G b h g.
  pose proof (take_one code x y 0 n v l F) as L.
  pose proof (take_one code x y 1 m w r G) as R.
  destruct F as [a [D _]], G as [c [E _]].
  cbv [b h g collect matches slot first second epoch index token namespace handle
    check h_inc h_slot returned_slot run takes fold_left step move].
  now rewrite !Nat.eqb_refl,D,E,L,R.
Qed.

(* Each old key invalidates the whole call, even when paired with a live
   replacement. Restart and arbitrary single-slot operations may intervene. *)
Theorem stale_pair code x y k n m v w l r cmds other :
  let b := run code x y (bank k (released n v l) (released m w r)) cmds in
  collect code x y b (token k 0 n) other = (b,Invalid) /\
  collect code x y b other (token k 1 m) = (b,Invalid).
Proof.
  intros b. split; apply (proj1 (refusal _ _ _ _ _ _)).
  - left. apply forever. right. split; [reflexivity|].
    unfold released. destruct (status v =? 4); exact (Nat.lt_succ_diag_r n).
  - right. apply forever. right. split; [reflexivity|].
    unfold released. destruct (status w =? 4); exact (Nat.lt_succ_diag_r m).
Qed.

Definition recovery k n m v w l r :=
  let b := bank k (released n v l) (released m w r) in
  if (status v =? 4) || (status w =? 4) then (b,Occupied)
  else if k <? 255 then (fresh (S k),Restarted)
       else (b,OutOfEpochs).

Theorem recovery_gate k n m v w l r :
  restart (bank k (released n v l) (released m w r)) = recovery k n m v w l r.
Proof.
  unfold restart, recovery, released.
  destruct (status v =? 4), (status w =? 4); reflexivity.
Qed.

(* Correspondence with the [C slot fields](../toolchain/handler_request.c#hf_matches).
   The bank has no log or previous generation field. The request memory is
   cleared on release and retained on quarantine. *)
Record Fields := fields { next : nat; live : bool; locked : bool; saved : Registers }.
Definition encode s :=
  match s with
  | Idle n => fields n false false initial
  | Active n r _ => fields (S n) true false r
  | Locked n r _ => fields (S n) false true r
  end.
Definition image b := (epoch b,encode (first b),encode (second b)).
Definition project_reply {A} (p : Bank * A) := (image (fst p),snd p).

Definition acquire s := fields (S (next s)) true (locked s) (saved s).
Definition open_pair k a b :=
  if live a || live b || locked a || locked b then ((k,a,b),BusyPair)
  else if (255 <? next a) || (255 <? next b) then ((k,a,b),SpentPair)
  else ((k,acquire a,acquire b),Granted (token k 0 (next a)) (token k 1 (next b))).

Theorem encoded_admission code x y k l r :
  project_reply (start code x y (bank k l r)) = open_pair k (encode l) (encode r).
Proof.
  destruct l as [n| |], r as [m| |]; try reflexivity.
  cbv [start quiet first second andb floor run binds fold_left step epoch move route
    open_pair live locked next encode].
  destruct (255 <? n), (255 <? m); reflexivity.
Qed.

Definition accepts k i s h :=
  let id := h_inc (handle h) in
  live s && (namespace h =? k) && (h_slot (handle h) =? i) &&
  (id <? next s) && (S id =? next s).

Lemma ticket_check k n r log i h :
  accepts k i (encode (Active n r log)) h =
    ((namespace h =? k) && check i n (handle h)).
Proof.
  cbv [accepts encode live next check]. rewrite andb_true_l.
  change (S (h_inc (handle h)) =? S n) with (h_inc (handle h) =? n).
  destruct (namespace h =? k), (h_slot (handle h) =? i); try reflexivity.
  destruct (h_inc (handle h) =? n) eqn:E.
  - apply Nat.eqb_eq in E. now rewrite E, (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r n)).
  - now rewrite andb_false_r.
Qed.

Theorem increment_bound code x y k i s h :
  well code x y s -> accepts k i (encode s) h = true ->
  S (h_inc (handle h)) <= 256.
Proof.
  destruct s as [|n r log|]; try discriminate. rewrite ticket_check.
  intros [N _] H. repeat rewrite andb_true_iff in H.
  destruct H as [_ C]. apply andb_true_iff in C as [_ E]. apply Nat.eqb_eq in E. lia.
Qed.

Definition release s :=
  if reusable (data (saved s)) then fields (next s) false false initial
  else fields (next s) false true (saved s).
Definition read_pair k a b h j :=
  if accepts k 0 a h && accepts k 1 b j then
    if done (saved a) && done (saved b) then
      ((k,release a,release b),Collected (report (saved a)) (report (saved b)))
    else ((k,a,b),Waiting)
  else ((k,a,b),Invalid).

Theorem encoded_collection code x y k l r h j :
  project_reply (collect code x y (bank k l r) h j) =
    read_pair k (encode l) (encode r) h j.
Proof.
  unfold collect,read_pair. cbv [matches slot index epoch first second].
  destruct l as [|n v es|]; try reflexivity. rewrite ticket_check.
  destruct r as [|m w fs|]; try solve [cbv [accepts encode live andb]; now destruct (namespace h =? k),
    (check 0 n (handle h))].
  rewrite ticket_check.
  destruct ((namespace h =? k) && check 0 n (handle h) &&
            ((namespace j =? k) && check 1 m (handle j))) eqn:E; [|reflexivity].
  repeat rewrite andb_true_iff in E. destruct E as [[_ A] [_ B]].
  cbv [returned_slot run takes fold_left step epoch first second move route project_reply
    image encode saved release next].
  rewrite A,B. destruct (done v), (done w); try reflexivity.
  destruct (reusable (data v)), (reusable (data w)); reflexivity.
Qed.

Definition clear_counter s := fields 0 (live s) (locked s) (saved s).
Definition reset_pair k a b :=
  if live a || locked a || live b || locked b then ((k,a,b),Occupied)
  else if k <? 255 then ((S k,clear_counter a,clear_counter b),Restarted)
  else ((k,a,b),OutOfEpochs).

Theorem encoded_restart k l r :
  project_reply (restart (bank k l r)) = reset_pair k (encode l) (encode r).
Proof.
  destruct l,r; try reflexivity.
  cbv [reset_pair restart quiet first second epoch live locked encode andb orb].
  destruct (k <? 255); reflexivity.
Qed.

(* Row work is charged by the numerical visitor. Count the extra owner
   actions directly from the execution, including a refused restart. *)
Record Prices := prices { issue : nat; readout : nat; reset : nat }.
Definition fee p c :=
  match c with
  | Single _ Bind => issue p
  | Single _ (Take _) => readout p
  | Single _ (Poll _ _) => 0
  | Reset => reset p
  end.
Definition charges p cmds := fold_right Nat.add 0 (map (fee p) cmds).
Definition script k n m l r :=
  binds ++ weave n m l r ++ takes (token k 0 n) (token k 1 m) ++ [Reset].

Lemma append p a b : charges p (a ++ b) = charges p a + charges p b.
Proof. unfold charges. rewrite map_app. induction (map (fee p) a); cbn; lia. Qed.

Lemma burst_cost p j n t : charges p (group j n t) = 0.
Proof.
  unfold charges, group, actions, polls.
  induction (repeat (bits (index j) n (input t)) (length (events t))); cbn; auto.
Qed.

Lemma rotations_cost p n m l r : charges p (weave n m l r) = 0.
Proof.
  assert (One : forall j i ts, charges p (flat_map (group j i) ts) = 0).
  { intros j i ts. induction ts; [reflexivity|].
    cbn [flat_map]. now rewrite append, burst_cost, IHts. }
  induction l as [|t ls IH] in r |- *.
  - apply (One true m r).
  - destruct r as [|u rs]; [apply (One false n (t::ls))|].
    cbn [weave]. now rewrite !append, !burst_cost, IH.
Qed.

Theorem overhead p k n m l r :
  charges p (script k n m l r) = 2 * issue p + 2 * readout p + reset p.
Proof.
  unfold script. rewrite !append, rotations_cost.
  cbn [charges binds takes map fee fold_right]. lia.
Qed.

Lemma per_exit code x y i n os v l :
  code = binary request -> length os = 5 ->
  serve code x y i n os initial = Some (v,l) -> finished x y v (rows l) ->
  work l = ticks v /\ work l <= HandlerBudget.limit (status v).
Proof.
  intros E L S F.
  destruct (progress code x y i n os initial Running)
    as [u [ts [A [_ [_ [W _]]]]]].
  { right. split; [reflexivity|]. rewrite E,L. exact certificate. }
  rewrite S in A. injection A as B C. subst u ts.
  pose proof (HandlerBudget.classified x y _ _ F) as [_ H].
  cbn [initial ticks Nat.add] in W. lia.
Qed.

Theorem batch code x y k n m a b gaps g p :
  code = binary request -> n <= 255 -> m <= 255 ->
  length a = 5 -> length b = 5 -> length gaps = 10 -> Forall (fun d => d <= g) gaps ->
  let start_bank := bank k (Idle n) (Idle m) in
  let h := token k 0 n in let j := token k 1 m in
  exists v w l r,
    let active := bank k (Active n v (rows l)) (Active m w (rows r)) in
    let final := bank k (released n v (rows l)) (released m w (rows r)) in
    let commands := script k n m l r in
    start code x y start_bank = (run code x y start_bank binds,Granted h j) /\
    serve code x y 0 n (map (project k) a) initial = Some (v,l) /\
    serve code x y 1 m (map (project k) b) initial = Some (w,r) /\
    checked 0 n Running l (status v) /\ checked 1 m Running r (status w) /\
    finished x y v (rows l) /\ finished x y w (rows r) /\
    run code x y start_bank (binds ++ weave n m l r) = active /\
    collect code x y active h j = (final,Collected (report v) (report w)) /\
    restart final = recovery k n m v w (rows l) (rows r) /\
    run code x y start_bank commands = fst (restart final) /\
    cost l r gaps + charges p commands <=
      HandlerBudget.limit (status v) + HandlerBudget.limit (status w) +
      10*g + 2*issue p + 2*readout p + reset p.
Proof.
  intros E N M L R G Bound s h j.
  destruct (rotation code x y k n m a b gaps g E N M L R G Bound)
    as [v [w [l [r [A [B [C [D [F [H [Run _]]]]]]]]]]].
  exists v,w,l,r. cbv zeta.
  split.
  { cbn [start s quiet first second andb floor epoch].
    now rewrite (proj2 (Nat.ltb_ge _ _) N), (proj2 (Nat.ltb_ge _ _) M). }
  split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact D|].
  split; [exact F|]. split; [exact H|]. split; [exact Run|].
  split; [now apply collection|]. split; [apply recovery_gate|]. split.
  - unfold script. rewrite !app_assoc.
    change (run code x y s (binds ++ weave n m l r) =
      bank k (Active n v (rows l)) (Active m w (rows r))) in Run.
    unfold run in *. rewrite fold_left_app, fold_left_app, Run.
    cbv [takes token handle fold_left step first second epoch move].
    now rewrite (take_one code x y 0 n v _ F), (take_one code x y 1 m w _ H).
  - pose proof (per_exit _ _ _ _ _ (map (project k) a) _ _ E ltac:(now rewrite length_map) A F) as [_ V].
    pose proof (per_exit _ _ _ _ _ (map (project k) b) _ _ E ltac:(now rewrite length_map) B H) as [_ W].
    assert (Sum : fold_right Nat.add 0 gaps <= length gaps * g)
      by (clear G; induction Bound; cbn; lia).
    rewrite G in Sum. rewrite overhead. unfold cost. lia.
Qed.

End HandlerBatch.
