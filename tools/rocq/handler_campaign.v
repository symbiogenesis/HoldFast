(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_async_laws handler_request handler_storage handler_visitor
  handler_lease handler_budget handler_dispatch handler_restart handler_service handler_batch.
Import ListNotations HandlerAsyncLaws HandlerRequest HandlerStorage HandlerVisitor
  HandlerLease HandlerDispatch HandlerRestart HandlerService HandlerBatch.

(* [Successive batches](../../docs/extensions/handlers-async.md#paired-admission-and-collection).
   An owner using only pairs starts a new namespace at generation exhaustion.
   A held receipt stops the stream, even if its peer could serve single calls. *)
Module HandlerCampaign.

Record Job := job { a : list Input; b : list Input; gaps : list nat }.
Definition offered_pair g j :=
  length (a j) = 5 /\ length (b j) = 5 /\ length (gaps j) = 10 /\
  Forall (fun d => d <= g) (gaps j).
Record Entry := entry {
  input_pair : Job; era : nat; number : nat;
  v : Registers; w : Registers; l : list Turn; r : list Turn
}.
Definition identity e := era e * 256 + number e.
Definition idle k n := bank k (Idle n) (Idle n).
Definition pending e := bank (era e)
  (Active (number e) (v e) (rows (l e))) (Active (number e) (w e) (rows (r e))).
Definition taken e := bank (era e)
  (released (number e) (v e) (rows (l e))) (released (number e) (w e) (rows (r e))).
Definition after e := if number e =? 255 then fst (restart (taken e)) else taken e.
Definition commands e :=
  binds ++ weave (number e) (number e) (l e) (r e) ++
  takes (token (era e) 0 (number e)) (token (era e) 1 (number e)) ++
    (if number e =? 255 then [Reset] else []).

Definition finished_pair code x y e :=
  let k := era e in let n := number e in let j := input_pair e in
  let h := token k 0 n in let t := token k 1 n in
  start code x y (idle k n) = (run code x y (idle k n) binds,Granted h t) /\
  serve code x y 0 n (map (project k) (a j)) initial = Some (v e,l e) /\
  serve code x y 1 n (map (project k) (b j)) initial = Some (w e,r e) /\
  checked 0 n Running (l e) (status (v e)) /\ checked 1 n Running (r e) (status (w e)) /\
  finished x y (v e) (rows (l e)) /\ finished x y (w e) (rows (r e)) /\
  run code x y (idle k n) (binds ++ weave n n (l e) (r e)) = pending e /\
  collect code x y (pending e) h t = (taken e,Collected (report (v e)) (report (w e))).

Definition blocked code x y s :=
  (start code x y s = (s,BusyPair) /\ restart s = (s,Occupied)) \/
  (start code x y s = (s,SpentPair) /\ restart s = (s,OutOfEpochs)).

Definition turnover k n u z ls rs :=
  let s := bank k (released n u ls) (released n z rs) in
  if n =? 255 then fst (restart s) else s.

Lemma advance_taken code x y k n u z ls rs :
  k <= 255 -> n <= 255 ->
  blocked code x y (turnover k n u z ls rs) \/
  exists q m, q <= 255 /\ m <= 255 /\ turnover k n u z ls rs = idle q m /\
    q*256 + m = S (k*256+n).
Proof.
  intros K N. cbv [turnover released].
  destruct (status u =? 4), (status z =? 4);
    try solve [left; left; destruct (n =? 255); split; reflexivity].
  destruct (n =? 255) eqn:M.
  - apply Nat.eqb_eq in M. subst n.
    cbv [restart quiet first second epoch andb].
    destruct (k <? 255) eqn:Q.
    + apply Nat.ltb_lt in Q. right. exists (S k),0. split; [lia|].
      split; [lia|]. split; [reflexivity|]. rewrite Nat.mul_succ_l. lia.
    + apply Nat.ltb_ge in Q. assert (k = 255) by lia. subst k. left. right. split; reflexivity.
  - apply Nat.eqb_neq in M. right. exists k,(S n). split; [lia|]. split; [lia|].
    split; [reflexivity|lia].
Qed.

Lemma advance code x y e :
  era e <= 255 -> number e <= 255 ->
  blocked code x y (after e) \/
  exists k n, k <= 255 /\ n <= 255 /\ after e = idle k n /\ k*256 + n = S (identity e).
Proof. apply (advance_taken code x y (era e) (number e) (v e) (w e) (rows (l e)) (rows (r e))). Qed.

Lemma execute_pair code x y e : finished_pair code x y e ->
  run code x y (idle (era e) (number e)) (commands e) = after e.
Proof.
  intros [_ [_ [_ [_ [_ [F [G [Run _]]]]]]]].
  unfold commands,after. rewrite !app_assoc.
  unfold run in *. rewrite fold_left_app, fold_left_app, Run.
  cbv [pending takes token handle fold_left step first second epoch move].
  rewrite (take_one code x y 0 _ _ _ F), (take_one code x y 1 _ _ _ G).
  destruct (number e =? 255); reflexivity.
Qed.

Definition bill p e := cost (l e) (r e) (gaps (input_pair e)) + charges p (commands e).
Definition cap g p e :=
  HandlerBudget.limit (status (v e)) + HandlerBudget.limit (status (w e)) +
  10*g + 2*issue p + 2*readout p + (if number e =? 255 then reset p else 0).

Lemma one code x y g p j k n :
  code = binary request -> k <= 255 -> n <= 255 -> offered_pair g j ->
  exists e, era e = k /\ number e = n /\ input_pair e = j /\
    finished_pair code x y e /\ bill p e <= cap g p e.
Proof.
  intros E K N [A [B [G D]]].
  destruct (batch code x y k n n (a j) (b j) (gaps j) g p E N N A B G D)
    as [u [z [ls [rs [Start [L [R [C [Q [F [H [Run [Take [_ [_ Price]]]]]]]]]]]]]]].
  exists (entry j k n u z ls rs).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - split; [exact Start|]. split; [exact L|]. split; [exact R|].
    split; [exact C|]. split; [exact Q|]. split; [exact F|]. split; [exact H|].
    split; [exact Run|exact Take].
  - rewrite overhead in Price.
    cbv [bill cap commands input_pair era number v w l r].
    rewrite !HandlerBatch.append, rotations_cost.
    destruct (n =? 255); cbn [charges binds takes map fee fold_right]; lia.
Qed.

(* Every admitted input contributes an actual pair of ordered receipts. The
   first unserved input and the entire suffix stay with the caller. *)
Theorem campaign code x y g p :
  code = binary request -> forall jobs, Forall (offered_pair g) jobs ->
  forall k n, k <= 255 -> n <= 255 ->
  exists entries rest final,
    jobs = map input_pair entries ++ rest /\
    map identity entries = seq (k*256+n) (length entries) /\
    k*256+n+length entries <= 256*256 /\
    Forall (fun e => era e <= 255 /\ number e <= 255 /\ finished_pair code x y e) entries /\
    run code x y (idle k n) (flat_map commands entries) = final /\
    (rest = [] \/ blocked code x y final) /\
    fold_right Nat.add 0 (map (bill p) entries) <= fold_right Nat.add 0 (map (cap g p) entries).
Proof.
  intros E jobs Jobs. induction Jobs as [|j jobs Accept Tail IH]; intros k n K N.
  - exists [],[],(idle k n). split; [reflexivity|]. split; [reflexivity|].
    split; [cbn [length]; lia|]. repeat split; auto.
  - destruct (one code x y g p j k n E K N Accept) as [e [Era [Id [J [F Cost]]]]].
    pose proof (execute_pair code x y e F) as Run. rewrite Era,Id in Run.
    assert (Number : identity e = k*256+n) by (unfold identity; now rewrite Era,Id).
    assert (Good : era e <= 255 /\ number e <= 255 /\ finished_pair code x y e)
      by (split; [lia|]; split; [lia|exact F]).
    destruct (advance code x y e ltac:(lia) ltac:(lia)) as [Stop|[q [m [Q [M [Next Step]]]]]].
    + exists [e],jobs,(after e). cbn [map flat_map app seq length fold_right].
      rewrite J, Number, app_nil_r. split; [reflexivity|]. split; [reflexivity|].
      split; [lia|]. split; [constructor; auto|]. split; [exact Run|]. split; [auto|lia].
    + destruct (IH q m Q M) as [es [rest [final [Used [Seq [Total [All [End [Stop Bill]]]]]]]]].
      exists (e::es),rest,final. cbn [map flat_map app seq length fold_right].
      split; [now rewrite J,<-Used|]. split; [now rewrite Seq,Step,Number|].
      split; [lia|]. split; [constructor; assumption|]. split.
      * unfold run in *. now rewrite fold_left_app, Run, Next.
      * split; [exact Stop|lia].
Qed.

End HandlerCampaign.
