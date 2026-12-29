(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_request handler_reactions handler_visitor handler_rotation.
Import ListNotations HandlerRequest HandlerReactions HandlerVisitor.

(* [Elapsed work](../../docs/extensions/handlers-async.md#bounds-and-progress-premises)
   for a serial bank. A visit charges the row's tick increment plus a supplied
   gap. This gap includes scheduling and inspection even at finished slots,
   and excludes any wait already included in the row. *)
Module HandlerCadence.

Record Job := job { target : nat; mask : nat; gap : nat }.
Definition Bank := nat -> Snapshot.
Definition replace (b : Bank) i s : Bank := fun j => if i =? j then s else b j.
Definition work (s : Snapshot) :=
  match s with Some (r, _) => ticks r | None => 0 end.
Record Clock := clock { bank : Bank; time : nat }.
Definition start := clock (fun _ => ready) 0.

Definition advance code x y c j :=
  let old := bank c (target j) in
  let next := push code x y old (mask j) in
  clock (replace (bank c) (target j) next)
    (time c + gap j + (work next - work old)).

Definition dispatch code x y jobs := fold_left (advance code x y) jobs start.
Definition inputs i jobs := map mask (filter (fun j => target j =? i) jobs).

Lemma snoc code x y jobs j :
  dispatch code x y (jobs ++ [j]) = advance code x y (dispatch code x y jobs) j.
Proof. unfold dispatch. now rewrite fold_left_app. Qed.

(* No restriction on how the next mask is chosen, even from other slots'
   histories. Only the selected register bank is modified. *)
Theorem projection code x y jobs i :
  bank (dispatch code x y jobs) i = execute code x y (inputs i jobs) ready.
Proof.
  induction jobs as [|j jobs IH] using rev_ind; [reflexivity|].
  rewrite snoc. cbn [advance bank]. unfold replace, inputs, execute.
  rewrite filter_app, map_app, fold_left_app. cbn [filter].
  destruct (target j =? i) eqn:E.
  - apply Nat.eqb_eq in E. rewrite E, IH. reflexivity.
  - exact IH.
Qed.

Lemma count jobs i :
  length (inputs i jobs) = HandlerRotation.visits i (map target jobs).
Proof.
  unfold inputs, HandlerRotation.visits. rewrite length_map.
  induction jobs as [|j jobs IH]; [reflexivity|].
  cbn [filter map count_occ]. destruct (Nat.eq_dec (target j) i) as [E|N].
  - rewrite E, Nat.eqb_refl. cbn [length]. now rewrite IH.
  - apply Nat.eqb_neq in N. now rewrite N.
Qed.

Theorem enough code x y jobs i :
  code = binary request -> 22 <= HandlerRotation.visits i (map target jobs) ->
  exists r trace, bank (dispatch code x y jobs) i = Some (r,trace) /\
    finished x y r trace.
Proof.
  intros E N. rewrite projection. apply terminal_state; [exact E|now rewrite count].
Qed.

Fixpoint total (slots : list nat) (b : Bank) :=
  match slots with [] => 0 | i :: rest => work (b i) + total rest b end.

Fixpoint gaps (jobs : list Job) :=
  match jobs with [] => 0 | j :: rest => gap j + gaps rest end.

Lemma untouched b slots i s :
  ~ In i slots -> total slots (replace b i s) = total slots b.
Proof.
  induction slots as [|j slots IH]; [reflexivity|].
  intro N. cbn [total]. rewrite IH by (intro E; apply N; now right).
  assert (D : (i =? j) = false) by (apply Nat.eqb_neq; intro E; apply N; now left).
  unfold replace. now rewrite D.
Qed.

Lemma balance b slots i s :
  NoDup slots -> In i slots ->
  total slots (replace b i s) + work (b i) = total slots b + work s.
Proof.
  intros Unique. induction Unique as [|j rest Fresh Distinct IH]; [contradiction|].
  intros [E|M]; cbn [total].
  - subst j. rewrite untouched by exact Fresh. unfold replace. rewrite Nat.eqb_refl. lia.
  - assert (D : (i =? j) = false) by (apply Nat.eqb_neq; intros Eq; now subst).
    specialize (IH M). unfold replace in *. rewrite D. lia.
Qed.

Lemma nondecreasing code x y old m r log :
  push code x y old m = Some (r,log) -> work old <= ticks r.
Proof.
  destruct old as [[s trace]|]; [|discriminate]. cbn [push work].
  destruct (done s); [now intros E; inversion E|].
  unfold visit. cbv zeta.
  destruct (nth_error code (pc s)) as [[[kind arg] n]|]; [|discriminate].
  destruct kind as [|[|[|kind]]]; try discriminate;
    match goal with |- context [if ?guard then Some _ else None] => destruct guard end;
    try discriminate; intro E; inversion E; cbn [ticks]; lia.
Qed.

Lemma gap_snoc jobs j : gaps (jobs ++ [j]) = gaps jobs + gap j.
Proof. induction jobs; cbn; lia. Qed.

(* The exact sum charges each pending wait once, no matter how many other
   slots run. An omitted or duplicated activation cannot introduce work
   outside its own row and declared gap. *)
Theorem accounting code x y slots jobs :
  code = binary request -> NoDup slots ->
  (forall j, In j jobs -> In (target j) slots) ->
  let c := dispatch code x y jobs in
  time c = total slots (bank c) + gaps jobs.
Proof.
  intros E Unique. induction jobs as [|j jobs IH] using rev_ind.
  - intros _. cbn [dispatch fold_left start time bank gaps].
    clear Unique. induction slots; cbn [total work ready initial ticks]; auto.
  - intro Member. cbv zeta in *.
    specialize (IH (fun k M => Member k (in_or_app _ _ _ (or_introl M)))).
    assert (Here : In (target j) slots) by
      (apply Member; apply in_or_app; right; now left).
    destruct (replay code x y (inputs (target j) (jobs ++ [j])) E)
      as [r [trace [OK _]]].
    rewrite <- projection, snoc in OK. cbn [advance bank] in OK.
    unfold replace in OK. rewrite Nat.eqb_refl in OK.
    pose proof (nondecreasing _ _ _ _ _ _ _ OK).
    pose proof (balance (bank (dispatch code x y jobs)) slots (target j)
      (Some (r,trace)) Unique Here) as Law.
    rewrite snoc, gap_snoc. cbn [advance bank time]. rewrite OK. cbn [work] in *. lia.
Qed.

Lemma ceiling code x y slots jobs :
  code = binary request ->
  total slots (bank (dispatch code x y jobs)) <= length slots * 34.
Proof.
  intro E. induction slots as [|i rest IH]; [constructor|].
  destruct (replay code x y (inputs i jobs) E) as [r [trace [Run [[_ [T _]] _]]]].
  cbn [total length]. rewrite projection, Run. cbn [work]. lia.
Qed.

Lemma gap_bound jobs limit :
  (forall j, In j jobs -> gap j <= limit) -> gaps jobs <= length jobs * limit.
Proof.
  induction jobs as [|j rest IH]; [constructor|].
  intros M. specialize (IH (fun k I => M k (or_intror I))).
  specialize (M j (or_introl eq_refl)). cbn [gaps length]. lia.
Qed.

Lemma rounds slots n :
  length (HandlerRotation.rounds slots n) = length slots * n /\
  forall i, In i (HandlerRotation.rounds slots n) -> In i slots.
Proof.
  induction n as [|n [Len Mem]]; cbn [HandlerRotation.rounds length].
  - rewrite Nat.mul_0_r. split; [reflexivity|contradiction].
  - rewrite length_app. split; [lia|]. intros i M. apply in_app_or in M. now destruct M; auto.
Qed.

Theorem rotation code x y slots jobs limit :
  code = binary request -> NoDup slots ->
  map target jobs = HandlerRotation.rounds slots 22 ->
  (forall j, In j jobs -> gap j <= limit) ->
  let c := dispatch code x y jobs in
  time c <= length slots * (34 + 22 * limit) /\
  forall i, In i slots -> exists r trace, bank c i = Some (r,trace) /\ finished x y r trace.
Proof.
  intros E U Plan Delay. cbv zeta.
  pose proof (rounds slots 22) as [Len Mem].
  rewrite <- Plan, length_map in Len. rewrite <- Plan in Mem.
  split.
  - rewrite (accounting code x y slots jobs); [|exact E|exact U|intros j M; apply Mem; now apply in_map].
    pose proof (ceiling code x y slots jobs E).
    pose proof (gap_bound jobs limit Delay). rewrite Len in H0. nia.
  - intros i M. apply enough; [exact E|]. rewrite Plan. now apply HandlerRotation.covers.
Qed.

Definition longest := repeat (job 0 402 3) 22.
Example exact_bound :
  time (dispatch (binary request) 17 25 longest) = 100 /\
  match bank (dispatch (binary request) 17 25 (firstn 21 longest)) 0 with
  | Some (r, _) => done r = false
  | None => False
  end.
Proof. vm_compute. auto. Qed.

End HandlerCadence.
