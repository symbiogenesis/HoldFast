(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_async_laws handler_request handler_storage handler_visitor
  handler_lease handler_dispatch handler_restart handler_service handler_batch.
Import ListNotations HandlerAsyncLaws HandlerRequest HandlerStorage HandlerVisitor
  HandlerLease HandlerDispatch HandlerRestart HandlerService HandlerBatch.

(* [Cancellation at a rotation boundary](../toolchain/handler_dispatch.c#hf_drain_pair).
   Check the actual displacements for every ordinary offer and separately
   bound the matching control branch at every reachable pause. *)
Module HandlerDrain.

Definition closing q := (q =? 7) || (q =? 9).
Definition cancel_exits code addr :=
  scan code 9 addr (fun _ z _ _ =>
    match z with Some k => (k =? 1) || (k =? 4) | _ => false end).

Definition contract code q j (z : option nat) w es :=
  negb (existsb (Nat.eqb 11) es) &&
  if closing q then
    (w <=? 6) && match z with Some _ => true | _ => false end
  else
    (w <=? 7) && cancel_exits code j && match z, site code j with None, Some 7 => true | _,_ => false end.

Fixpoint certify code fuel addr :=
  match fuel, site code addr with
  | S k, Some q =>
      scan code 9 addr (fun j z w es =>
        (w <=? 14) && implb (hd 0 es =? code_bit q true) (contract code q j z w es) &&
        match z with Some _ => true | None => certify code k j end)
  | _,_ => false
  end.

Theorem certificate : certify (binary request) 5 0 = true.
Proof. vm_compute. reflexivity. Qed.

Definition ready_at code r :=
  done r = true \/ exists k, certify code k (pc r) = true.

Lemma next_turn code x y i n o r :
  ready_at code r -> done r = false ->
  exists q u es,
    site code (pc r) = Some q /\
    burst code x y (bits i n o) 9 r = Some (u,es) /\
    ready_at code u /\ ticks r <= ticks u /\ ticks u - ticks r <= 14 /\
    (sent i n o = true ->
     contract code q (pc u) (outcome u) (ticks u - ticks r) es = true).
Proof.
  intros [D|[[|k] H]] F; [congruence|discriminate|].
  cbn [certify] in H. destruct (site code (pc r)) as [q|] eqn:S; [|discriminate].
  destruct (sound code x y (bits i n o) 9 r _ H) as [u [es [B [Post [T _]]]]].
  apply andb_true_iff in Post as [Plan Next].
  apply andb_true_iff in Plan as [W Charge]. apply Nat.leb_le in W.
  exists q,u,es. split; [reflexivity|]. split; [exact B|]. split.
  - unfold outcome in Next. destruct (done u) eqn:E; [now left|right; now exists k].
  - split; [exact T|]. split; [exact W|]. intro C. pose proof (head code x y i n o q r 9 u es S B) as Event.
    change (hd 0 es = code_bit q (sent i n o)) in Event.
    now rewrite Event,C,Nat.eqb_refl in Charge.
Qed.

(* The owner may have made any number of rotations with different offers,
   even after one or both seats returned. *)
Fixpoint prefix code x y i n offers r log : Snapshot :=
  match offers with
  | [] => Some (r,log)
  | o::rest =>
      if done r then Some (r,log)
      else match burst code x y (bits i n o) 9 r with
           | None => None
           | Some (u,es) => prefix code x y i n rest u (log ++ es)
           end
  end.

Definition reached code x y r log :=
  ready_at code r /\ exists ms, execute code x y ms ready = Some (r,log).

Lemma advance_one code x y r log u es mask :
  reached code x y r log -> done r = false ->
  burst code x y mask 9 r = Some (u,es) -> ready_at code u ->
  reached code x y u (log ++ es).
Proof.
  intros [_ [ms R]] F B U. split; [exact U|].
  exists (ms ++ repeat mask (length es)).
  unfold execute in *. rewrite fold_left_app,R. now apply (flatten _ _ _ _ 9).
Qed.

Theorem boundaries code x y i n offers :
  code = binary request ->
  exists r log, prefix code x y i n offers initial [] = Some (r,log) /\
                reached code x y r log.
Proof.
  intro E.
  assert (Start : reached code x y initial []).
  { split; [right; exists 5; now rewrite E|now exists []]. }
  generalize dependent initial. generalize (@nil nat).
  induction offers as [|o rest IH]; intros log r R.
  - now exists r,log.
  - cbn [prefix]. destruct (done r) eqn:D; [now exists r,log|].
    destruct (next_turn code x y i n o r (proj1 R) D) as [q [u [es [_ [B [U _]]]]]].
    rewrite B. apply IH. eapply advance_one; eassumption.
Qed.

Definition posted r := (published (data r),result (data r)).

Lemma untouched code x y mask r u e :
  visit code x y mask r = Some (u,e) -> e <> 11 -> posted u = posted r.
Proof.
  unfold visit. cbv zeta.
  destruct (nth_error code (pc r)) as [[[[|[|[|kind]]] i] delta]|]; try discriminate.
  - destruct ((i <? 12) && (S (pc r)+delta <? length code)); [|discriminate].
    now intro H; injection H as <- _.
  - destruct (i <? 16); [|discriminate].
    intro H. injection H as <- <-. intro Ne.
    destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]; congruence || reflexivity.
  - destruct (i <? 5); [|discriminate]. now intro H; injection H as <- _.
Qed.

Lemma keeps code x y mask fuel r u es :
  burst code x y mask fuel r = Some (u,es) ->
  existsb (Nat.eqb 11) es = false -> posted u = posted r.
Proof.
  induction fuel as [|k IH] in r,es |- *; [discriminate|].
  cbn [burst]. destruct (visit code x y mask r) as [[v e]|] eqn:V; [|discriminate].
  destruct (done v || pause code (pc v)).
  - intro H. injection H as <- <-. cbn [existsb]. rewrite orb_false_r,Nat.eqb_neq.
    intro N. eapply untouched; [exact V|congruence].
  - destruct (burst code x y mask k v) as [[w rest]|] eqn:B; [|discriminate].
    intro H. injection H as E <-. subst w. cbn [existsb].
    rewrite orb_false_iff,Nat.eqb_neq. intros [N A].
    rewrite (IH _ _ B A). eapply untouched; [exact V|congruence].
Qed.

Definition delivered i n env := offer env (Some (mkHandle i n)).
Lemma current i n env : sent i n (delivered i n env) = true.
Proof. cbv [sent delivered check ticket h_slot h_inc]. now rewrite !Nat.eqb_refl. Qed.

Lemma offer_key k i n a :
  project k (offered a (Some (token k i n))) = delivered i n a.
Proof. cbv [project token cancel env namespace]. now rewrite Nat.eqb_refl. Qed.

Definition delivery i n a b := [delivered i n a; delivered i n b].

(* The [owner check](../toolchain/handler_dispatch.c#hf_valid_pair) runs
   before either seat takes its first step. Even a valid key cannot start
   cancellation when its peer has gone stale. *)
Definition prepare k l r h g a b c d :=
  if accepts k 0 (encode l) h && accepts k 1 (encode r) g then
    Some (map (project k) [offered a (Some h); offered b (Some h)],
          map (project k) [offered c (Some g); offered d (Some g)])
  else None.

Lemma authorized k i n r log h :
  accepts k i (encode (Active n r log)) h = true <-> h = token k i n.
Proof.
  rewrite ticket_check. destruct h as [q [j m]].
  cbv [namespace check h_slot h_inc handle token].
  rewrite !andb_true_iff, !Nat.eqb_eq. split.
  - intros [A [B C]]. now subst.
  - intro E. now injection E as -> -> ->.
Qed.

Theorem gate k n m r l s t h g a b c d :
  let plan := prepare k (Active n r l) (Active m s t) h g a b c d in
  (h = token k 0 n -> g = token k 1 m ->
   plan = Some (delivery 0 n a b,delivery 1 m c d)) /\
  (h <> token k 0 n \/ g <> token k 1 m -> plan = None).
Proof.
  cbv [prepare]. split.
  - intros E F. subst h g.
    rewrite (proj2 (authorized k 0 n r l _) eq_refl),
            (proj2 (authorized k 1 m s t _) eq_refl).
    cbn [andb map]. now rewrite !offer_key.
  - intro Bad. destruct (accepts k 0 (encode (Active n r l)) h &&
                          accepts k 1 (encode (Active m s t)) g) eqn:A; [|reflexivity].
    rewrite andb_true_iff, !authorized in A. tauto.
Qed.

Definition draining code x y i n a b r log u ts :=
  serve code x y i n (delivery i n a b) r = Some (u,ts) /\
  history code x y i (polls i n (masks i n ts)) (Active n r log) =
    Active n u (log ++ rows ts) /\
  finished x y u (log ++ rows ts) /\ posted u = posted r /\
  work ts = ticks u - ticks r /\ work ts <= 13 /\ length ts <= 2 /\
  match map reply ts with
  | [] => done r = true
  | [InCleanup] | [TooLateNow] => work ts <= 6
  | [CancelNow; InCleanup] => status u = 1 \/ status u = 4
  | _ => False
  end.

(* A matching offer selects cleanup before commitment. It can also arrive
   while handling an earlier failure or after the sum was published. *)
Lemma select_turn code x y i n a r :
  ready_at code r -> done r = false ->
  exists q u es,
    site code (pc r) = Some q /\
    burst code x y (bits i n (delivered i n a)) 9 r = Some (u,es) /\
    ready_at code u /\ posted u = posted r /\ ticks r <= ticks u /\
    (if closing q then ticks u - ticks r <= 6 /\ done u = true
     else ticks u - ticks r <= 7 /\ cancel_exits code (pc u) = true /\
          done u = false /\ site code (pc u) = Some 7).
Proof.
  intros R D.
  destruct (next_turn code x y i n (delivered i n a) r R D)
    as (q & u & es & S & B & U & T & _ & P).
  specialize (P (current i n a)). unfold contract in P.
  apply andb_true_iff in P as [A H]. apply negb_true_iff in A.
  exists q,u,es. split; [exact S|]. split; [exact B|]. split; [exact U|].
  split; [eapply keeps; eassumption|]. split.
  - exact T.
  - unfold outcome in H. destruct (closing q).
    + apply andb_true_iff in H as [W H]. apply Nat.leb_le in W.
      destruct (done u); auto; discriminate.
    + repeat rewrite andb_true_iff in H. destruct H as [[W C] P]. apply Nat.leb_le in W.
      split; [exact W|]. split; [exact C|].
      destruct (done u); try discriminate.
      destruct (site code (pc u)) as [[|[|[|[|[|[|[|[|j]]]]]]]]|]; try discriminate; auto.
Qed.

Lemma reply_to i n a q :
  decide i n (delivered i n a) q =
    if closing q then (if q =? 7 then InCleanup else TooLateNow) else CancelNow.
Proof.
  cbv [decide delivered check ticket h_slot h_inc]. rewrite !Nat.eqb_refl.
  destruct q as [|[|[|[|[|[|[|[|[|[|q]]]]]]]]]]; reflexivity.
Qed.

Lemma cancelled code x y mask r u es :
  cancel_exits code (pc r) = true ->
  burst code x y mask 9 r = Some (u,es) ->
  status u = 1 \/ status u = 4.
Proof.
  unfold cancel_exits. intros C B.
  destruct (sound code x y mask 9 r _ C) as [v [fs [F [A _]]]].
  rewrite B in F. injection F as E _. subst v. unfold outcome in A.
  destruct (done u); [|discriminate]. now rewrite orb_true_iff, !Nat.eqb_eq in A.
Qed.

Lemma returned code x y i n r log u ts :
  code = binary request -> reached code x y r log ->
  execute code x y (masks i n ts) (Some (r,log)) = Some (u,log ++ rows ts) ->
  done u = true ->
  history code x y i (polls i n (masks i n ts)) (Active n r log) =
    Active n u (log ++ rows ts) /\ finished x y u (log ++ rows ts).
Proof.
  intros E [_ [ms Run]] X D. split; [now apply forward|].
  apply (early_exit code x y (ms ++ masks i n ts) u _ E); [|exact D].
  unfold execute in *. now rewrite fold_left_app, Run.
Qed.

Theorem drain code x y i n a b r log :
  code = binary request -> reached code x y r log ->
  exists u ts, draining code x y i n a b r log u ts.
Proof.
  intros E R. unfold draining,delivery.
  destruct (done r) eqn:D.
  { exists r,[]. cbn [serve work history polls masks rows flat_map map fold_left length].
    rewrite D,app_nil_r. split; [reflexivity|]. split; [reflexivity|]. split.
    - destruct R as [_ [ms Run]]. eapply early_exit; eassumption.
    - split; [reflexivity|]. lia. }
  destruct (select_turn code x y i n a r (proj1 R) D)
    as [q [u [es [S [B [U [P [T First]]]]]]]].
  pose (t := turn q (delivered i n a) (decide i n (delivered i n a) q) es (ticks u - ticks r)).
  pose proof (flatten _ _ _ _ _ _ _ _ D B log) as A.
  destruct (closing q) eqn:C.
  - destruct First as [W F]. exists u,[t].
    split; [cbn [serve]; now rewrite D,S,B,F|].
    assert (X : execute code x y (masks i n [t]) (Some (r,log)) = Some (u,log ++ rows [t])).
    { unfold masks,rows,t. cbn [flat_map input events]. now rewrite !app_nil_r. }
    destruct (returned _ _ _ i n _ _ _ _ E R X F) as [L Y].
    split; [exact L|]. split; [exact Y|]. split; [exact P|].
    unfold t. cbn [work price length map reply]. rewrite reply_to,C.
    destruct (q =? 7); lia.
  - destruct First as [W [G [F J]]].
    destruct (select_turn code x y i n b u U F)
      as [j [v [fs [Q [K [_ [V [M Second]]]]]]]].
    rewrite J in Q. injection Q as Q. subst j.
    change (ticks v - ticks u <= 6 /\ done v = true) in Second.
    destruct Second as [Z H].
    pose (s := turn 7 (delivered i n b) (decide i n (delivered i n b) 7) fs (ticks v - ticks u)).
    exists v,[t;s]. split; [cbn [serve]; now rewrite D,S,B,F,J,K,H|].
    assert (X : execute code x y (masks i n [t;s]) (Some (r,log)) = Some (v,log ++ rows [t;s])).
    { pose proof (flatten _ _ _ _ _ _ _ _ F K (log ++ es)) as Y.
      unfold masks,rows,t,s. cbn [flat_map input events]. rewrite !app_nil_r.
      unfold execute in *. now rewrite fold_left_app,A,app_assoc. }
    destruct (returned _ _ _ i n _ _ _ _ E R X H) as [L Y].
    split; [exact L|]. split; [exact Y|]. split; [congruence|].
    unfold s,t. cbn [work price length map reply]. rewrite !reply_to,C.
    split; [lia|]. split; [lia|]. split; [lia|]. eapply cancelled; eassumption.
Qed.

(* Pair collection includes both readout charges. A finished seat still
   incurs two dispatch gaps. The [slot order](handler_service.v#isolation)
   is the same for both rotations. *)
Theorem pair code x y k n m left right a b c d gaps g p :
  code = binary request -> n <= 255 -> m <= 255 ->
  length gaps = 4 -> Forall (fun j => j <= g) gaps ->
  exists r l s h u ts v us,
    let before := bank k (Active n r l) (Active m s h) in
    let after := bank k (Active n u (l ++ rows ts)) (Active m v (h ++ rows us)) in
    prefix code x y 0 n (map (project k) left) initial [] = Some (r,l) /\
    prefix code x y 1 m (map (project k) right) initial [] = Some (s,h) /\
    well code x y (first before) /\ well code x y (second before) /\
    prepare k (first before) (second before) (token k 0 n) (token k 1 m) a b c d =
      Some (delivery 0 n a b,delivery 1 m c d) /\
    draining code x y 0 n a b r l u ts /\
    draining code x y 1 m c d s h v us /\
    run code x y before (weave n m ts us) = after /\
    collect code x y after (token k 0 n) (token k 1 m) =
      (bank k (released n u (l ++ rows ts)) (released m v (h ++ rows us)),
       Collected (report u) (report v)) /\
    cost ts us gaps + charges p (weave n m ts us ++ takes (token k 0 n) (token k 1 m))
      <= 26 + 4*g + 2*readout p.
Proof.
  intros E N M Len Bound.
  destruct (boundaries code x y 0 n (map (project k) left) E) as [r [l [L R]]].
  destruct (boundaries code x y 1 m (map (project k) right) E) as [s [h [H S]]].
  destruct (drain code x y 0 n a b r l E R) as [u [ts U]].
  destruct (drain code x y 1 m c d s h E S) as [v [us V]].
  exists r,l,s,h,u,ts,v,us. cbv zeta.
  split; [exact L|]. split; [exact H|].
  split; [exact (conj N (proj2 R))|]. split; [exact (conj M (proj2 S))|].
  split; [apply (proj1 (gate k n m r l s h _ _ a b c d)); reflexivity|].
  split; [exact U|]. split; [exact V|].
  destruct U as [_ [A [F [_ [_ [W _]]]]]], V as [_ [B [D [_ [_ [P _]]]]]].
  split; [now rewrite isolation; cbn [epoch first second]; rewrite A,B|].
  split; [now apply collection|].
  assert (Max : fold_right Nat.add 0 gaps <= length gaps * g)
    by (clear Len; induction Bound; cbn; lia).
  rewrite Len in Max. rewrite append,rotations_cost. unfold cost.
  cbn [charges takes map fee fold_right]. lia.
Qed.

Definition peak i :=
  match prefix (binary request) 17 25 i 0 [offer 16 None] initial [] with
  | Some (r,_) => serve (binary request) 17 25 i 0 (delivery i 0 0 0) r
  | _ => None
  end.

Example tight :
  match peak 0, peak 1 with
  | Some (u,l), Some (v,r) =>
      map reply l = [CancelNow;InCleanup] /\ map reply r = [CancelNow;InCleanup] /\
      status u = 1 /\ status v = 1 /\ cost l r (repeat 3 4) + 2*3 = 44
  | _,_ => False
  end.
Proof. vm_compute. repeat split. Qed.

End HandlerDrain.
