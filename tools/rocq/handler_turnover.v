(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_request handler_storage handler_visitor handler_lease
  handler_budget handler_dispatch handler_restart handler_service handler_batch
  handler_campaign handler_drain.
Import ListNotations HandlerRequest HandlerStorage HandlerVisitor HandlerLease
  HandlerDispatch HandlerRestart HandlerService HandlerBatch HandlerDrain.

(* [Changing the drain boundary](../../docs/extensions/handlers-async.md#cancelling-and-collecting-a-pair)
   on successive requests. The owner charges every visit, including a gap
   for each offer to a seat which has already returned. *)
Module HandlerTurnover.
Module C := HandlerCampaign.

Record Job := job {
  left : list Input; right : list Input;
  a : nat; b : nat; c : nat; d : nat;
  normal_gaps : list nat; drain_gaps : list nat
}.

Definition bounded g j :=
  length (left j) = length (right j) /\
  length (normal_gaps j) = 2 * length (left j) /\ length (drain_gaps j) = 4 /\
  Forall (fun n => n <= g) (normal_gaps j ++ drain_gaps j).

Record Event := event {
  input : Job; era : nat; number : nat;
  u : Registers; v : Registers; l : list nat; r : list nat
}.
Definition identity e := era e * 256 + number e.
Definition before e := C.idle (era e) (number e).
Definition after e := C.turnover (era e) (number e) (u e) (v e) (l e) (r e).

Definition transition code x y g p e :=
  let j := input e in let k := era e in let n := number e in
  let first_key := token k 0 n in let second_key := token k 1 n in
  k <= 255 /\ n <= 255 /\ bounded g j /\
  start code x y (before e) =
    (bank k (Active n initial []) (Active n initial []),Granted first_key second_key) /\
  exists s h t m ts us,
    let active := bank k (Active n s h) (Active n t m) in
    let ready := bank k (Active n (u e) (l e)) (Active n (v e) (r e)) in
    prefix code x y 0 n (map (project k) (left j)) initial [] = Some (s,h) /\
    prefix code x y 1 n (map (project k) (right j)) initial [] = Some (t,m) /\
    prepare k (first active) (second active) first_key second_key (a j) (b j) (c j) (d j) =
      Some (delivery 0 n (a j) (b j),delivery 1 n (c j) (d j)) /\
    draining code x y 0 n (a j) (b j) s h (u e) ts /\
    draining code x y 1 n (c j) (d j) t m (v e) us /\
    l e = h ++ rows ts /\ r e = m ++ rows us /\
    run code x y active (weave n n ts us) = ready /\
    collect code x y ready first_key second_key =
      (bank k (released n (u e) (l e)) (released n (v e) (r e)),
       Collected (report (u e)) (report (v e))) /\
    cost ts us (drain_gaps j) + charges p (weave n n ts us ++ takes first_key second_key)
      <= 26 + 4*g + 2*readout p.

(* The final visitor counters already include the drain. Only add the
   owner overhead and actual gaps to those counters. *)
Definition fees p e :=
  2*issue p + 2*readout p + (if number e =? 255 then reset p else 0).
Definition bill p e :=
  ticks (u e) + ticks (v e) + fees p e +
  fold_right Nat.add 0 (normal_gaps (input e) ++ drain_gaps (input e)).
Definition cap g p e :=
  HandlerBudget.limit (status (u e)) + HandlerBudget.limit (status (v e)) +
  fees p e + (2*length (left (input e)) + 4)*g.

Lemma gaps_charge g gaps : Forall (fun n => n <= g) gaps ->
  fold_right Nat.add 0 gaps <= length gaps * g.
Proof. intro H. induction H; cbn; lia. Qed.

Theorem charged code x y g p e :
  transition code x y g p e -> bill p e <= cap g p e.
Proof.
  intros (_ & _ & (_ & L & J & Bounds) & _ & s & h & t & m & ts & us &
          _ & _ & _ & A & B & _).
  destruct A as [_ [_ [F _]]], B as [_ [_ [G _]]].
  pose proof (HandlerBudget.classified _ _ _ _ F) as [_ U].
  pose proof (HandlerBudget.classified _ _ _ _ G) as [_ V].
  pose proof (gaps_charge _ _ Bounds) as Sum. rewrite length_app,L,J in Sum. unfold bill,cap. lia.
Qed.

Lemma extend code x y i n offers o :
  forall s log r h, prefix code x y i n offers s log = Some (r,h) ->
  prefix code x y i n (offers ++ [o]) s log = prefix code x y i n [o] r h.
Proof.
  induction offers as [|a rest IH]; intros s log r h Run.
  - cbn [prefix] in Run. now injection Run as -> ->.
  - cbn [app prefix] in *. destruct (done s) eqn:D.
    + injection Run as <- <-. now rewrite D.
    + destruct (burst code x y (bits i n a) 9 s) as [[u es]|]; [|discriminate].
      now apply IH.
Qed.

Lemma last_charge code x y i n offers o r h :
  code = binary request ->
  prefix code x y i n (offers ++ [o]) initial [] = Some (r,h) ->
  exists s log, prefix code x y i n offers initial [] = Some (s,log) /\
    ticks r - ticks s <= 14.
Proof.
  intros E P.
  destruct (boundaries code x y i n offers E) as (s & log & Run & Ready & _).
  exists s,log. split; [exact Run|].
  rewrite (extend _ _ _ _ _ _ o _ _ _ _ Run) in P. cbn [prefix] in P.
  destruct (done s) eqn:D; [injection P as <- _; lia|].
  destruct (next_turn code x y i n o s Ready D) as (v & u & es & _ & B & _ & _ & W & _).
  rewrite B in P. now injection P as <- _.
Qed.

(* If an offer is latched during the last ordinary rotation, charge that
   entire rotation before the drain. Its commit is already authoritative. *)
Theorem latched code x y g p e ls rs o f gs d1 d2 :
  code = binary request -> transition code x y g p e ->
  left (input e) = ls ++ [o] -> right (input e) = rs ++ [f] ->
  normal_gaps (input e) = gs ++ [d1;d2] ->
  exists s h t m,
    prefix code x y 0 (number e) (map (project (era e)) ls) initial [] = Some (s,h) /\
    prefix code x y 1 (number e) (map (project (era e)) rs) initial [] = Some (t,m) /\
    (ticks (u e) - ticks s) + (ticks (v e) - ticks t) +
      fold_right Nat.add 0 (d1::d2::drain_gaps (input e)) + 2*readout p <=
      54 + 6*g + 2*readout p.
Proof.
  intros E (_ & _ & (_ & _ & Count & Bounds) & _ & s & h & t & m & ts & us &
            A & B & _ & D & F & _) L R G.
  rewrite L,map_app in A. rewrite R,map_app in B.
  destruct (last_charge _ _ _ _ _ _ _ _ _ E A) as (r1 & log1 & X & P).
  destruct (last_charge _ _ _ _ _ _ _ _ _ E B) as (r2 & log2 & Y & Q).
  exists r1,log1,r2,log2. split; [exact X|]. split; [exact Y|].
  rewrite G,<-app_assoc in Bounds. apply Forall_app in Bounds as [_ Budget].
  pose proof (gaps_charge _ _ Budget) as Sum. cbn [app length] in Sum. rewrite Count in Sum.
  destruct D as (_ & _ & _ & _ & W & M & _), F as (_ & _ & _ & _ & Z & N & _). lia.
Qed.

Example peak :
  match HandlerDrain.peak 0, HandlerDrain.peak 1 with
  | Some (s,_),Some (t,_) => ticks s + ticks t + 6*3 + 2*3 = 78
  | _,_ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Lemma one code x y g p j k n :
  code = binary request -> k <= 255 -> n <= 255 -> bounded g j ->
  exists e, transition code x y g p e /\ input e = j /\ era e = k /\ number e = n.
Proof.
  intros E K N Limits.
  destruct Limits as [Len [Normal [Count G]]]. apply Forall_app in G as [F D].
  destruct (pair code x y k n n (left j) (right j) (a j) (b j) (c j) (d j)
                 (drain_gaps j) g p E N N Count D)
    as (s & h & t & m & z & ts & w & us & A & B & _ & _ & Q & U & V & Run & Take & Cost).
  exists (event j k n z w (h ++ rows ts) (m ++ rows us)).
  split; [|repeat split]. unfold transition. cbn [era number input u v l r].
  split; [exact K|]. split; [exact N|]. split.
  - unfold bounded. repeat split; auto. now apply Forall_app.
  - split.
    + exact (proj1 (admission code x y (C.idle k n)) N N).
    + exists s,h,t,m,ts,us. cbv zeta.
      split; [exact A|]. split; [exact B|]. split; [exact Q|].
      split; [exact U|]. split; [exact V|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Run|]. split; assumption.
Qed.

Inductive Stream code x y g p : Bank -> list Event -> Bank -> Prop :=
| Empty s : Stream code x y g p s [] s
| More e rest final :
    transition code x y g p e ->
    Stream code x y g p (after e) rest final ->
    Stream code x y g p (before e) (e::rest) final.

Theorem campaign code x y g p :
  code = binary request -> forall jobs, Forall (bounded g) jobs ->
  forall k n, k <= 255 -> n <= 255 ->
  exists entries rest final,
    jobs = map input entries ++ rest /\
    map identity entries = seq (k*256+n) (length entries) /\
    k*256+n+length entries <= 256*256 /\
    Stream code x y g p (C.idle k n) entries final /\
    (rest = [] \/ C.blocked code x y final) /\
    fold_right Nat.add 0 (map (bill p) entries) <= fold_right Nat.add 0 (map (cap g p) entries).
Proof.
  intros E jobs Jobs. induction Jobs as [|j jobs Accept Tail IH]; intros k n K N.
  - exists [],[],(C.idle k n). split; [reflexivity|]. split; [reflexivity|].
    split; [cbn [length]; lia|]. split; [constructor|]. auto.
  - destruct (one code x y g p j k n E K N Accept) as (e & T & J & Era & Id).
    pose proof (charged _ _ _ _ _ _ T) as Cost.
    assert (Number : identity e = k*256+n) by (unfold identity; now rewrite Era,Id).
    assert (Start : before e = C.idle k n) by (unfold before; now rewrite Era,Id).
    destruct (C.advance_taken code x y (era e) (number e) (u e) (v e) (l e) (r e)
              ltac:(lia) ltac:(lia)) as [Stop|[q [m [Q [M [Next Step]]]]]].
    + exists [e],jobs,(after e). cbn [map app seq length fold_right].
      rewrite J, Number, <-Start. split; [reflexivity|]. split; [reflexivity|].
      split; [lia|]. split; [constructor; [exact T|constructor]|]. split; [now right|lia].
    + destruct (IH q m Q M) as (es & rest & final & Used & Seq & Total & Run & Stop & Bill).
      change (q*256+m = S (identity e)) in Step.
      exists (e::es),rest,final. cbn [map app seq length fold_right].
      split; [now rewrite J,<-Used|]. split; [now rewrite Seq,Step,Number|].
      split; [lia|]. split.
      * rewrite <-Start. constructor; [exact T|]. unfold after. now rewrite Next.
      * split; [exact Stop|lia].
Qed.

End HandlerTurnover.
