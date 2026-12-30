(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_async_laws handler_request handler_reactions handler_storage
  handler_visitor handler_lease handler_budget.
Import ListNotations HandlerAsyncLaws HandlerRequest HandlerReactions HandlerStorage
  HandlerVisitor HandlerLease.

(* [Serialized control delivery](../../docs/extensions/handlers-async.md#cancellation-commit-and-all-exits).
   The owner samples one control ticket at the start of each activation.
   Every other answer is supplied by the operation or the release gate. *)
Module HandlerDispatch.

Definition control i :=
  match i with 0 | 2 | 5 | 7 | 8 | 9 => true | _ => false end.

Definition site (code : Image) addr :=
  match nth_error code addr with
  | Some (0,i,_) => if control i then Some i else None
  | _ => None
  end.

Definition pause code addr :=
  match site code addr with Some _ => true | None => false end.

Definition answers env (sent : bool) :=
  Nat.lor (Nat.land env 3162) (if sent then 933 else 0).

Lemma masked env sent i : control i = true -> Nat.testbit (answers env sent) i = sent.
Proof.
  unfold answers. rewrite Nat.lor_spec, Nat.land_spec.
  destruct (Nat.testbit env i); destruct i as [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]; try discriminate;
    destruct sent; reflexivity.
Qed.

Record Offer := offer { environment : nat; ticket : option Handle }.
Definition sent i n o :=
  match ticket o with None => false | Some h => check i n h end.

Inductive Decision := NoControl | NotLive | CancelNow | TooLateNow | InCleanup.

Definition decide i n o q :=
  match ticket o with
  | None => NoControl
  | Some h => if check i n h then
      match q with 7 => InCleanup | 9 => TooLateNow | _ => CancelNow end
    else NotLive
  end.

Theorem wrong_ticket i n o q h :
  ticket o = Some h -> (h_slot h <> i \/ h_inc h <> n) ->
  decide i n o q = NotLive /\
  answers (environment o) (sent i n o) = answers (environment o) false.
Proof.
  intros H Bad. unfold decide, sent. rewrite H.
  destruct (check i n h) eqn:C; [|auto]. apply andb_true_iff in C as [A B].
  apply Nat.eqb_eq in A, B. intuition.
Qed.

(* A return or the next control site ends a burst. In particular the
   final cancellation test and its commit cannot be split by a caller. *)
Fixpoint burst (code : Image) x y mask fuel r : option (Registers * list nat) :=
  match fuel with
  | 0 => None
  | S n =>
      match visit code x y mask r with
      | None => None
      | Some (u,e) =>
          if done u || pause code (pc u) then Some (u,[e])
          else match burst code x y mask n u with
               | Some (v,es) => Some (v,e::es)
               | None => None
               end
      end
  end.

(* Branch over both displacements at ordinary tests and both possible
   control deliveries. The postcondition receives the next PC, optional
   exit code, work and complete event sequence of this activation. *)
Definition Post := nat -> option nat -> nat -> list nat -> bool.
Definition outcome r := if done r then Some (status r) else None.

Fixpoint scan (code : Image) fuel addr (post : Post) : bool :=
  match fuel with
  | 0 => false
  | S n =>
      let next j cost event :=
        if pause code j then post j None cost [event]
        else scan code n j (fun k z w es => post k z (cost+w) (event::es)) in
      match nth_error code addr with
      | Some (0,i,skip) =>
          (i <? 12) && (S addr + skip <? length code) &&
          next (S addr) 1 (16+2*i+1) && next (S addr+skip) 1 (16+2*i+0)
      | Some (1,e,cost) => (e <? 16) && next (S addr) cost e
      | Some (2,z,_) => (z <? 5) && post (S addr) (Some z) 1 [40+z]
      | _ => false
      end
  end.

Theorem sound code x y mask fuel :
  forall r post, scan code fuel (pc r) post = true ->
  exists u es,
    burst code x y mask fuel r = Some (u,es) /\
    post (pc u) (outcome u) (ticks u - ticks r) es = true /\
    ticks r <= ticks u /\ length es <= fuel.
Proof.
  induction fuel as [|n IH]; intros r post H; [discriminate|].
  cbn [scan] in H. cbn [burst]. unfold visit. cbv zeta in *.
  destruct (nth_error code (pc r)) as [[[kind i] delta]|]; [|discriminate].
  destruct kind as [|[|[|kind]]]; try discriminate.
  1: repeat rewrite andb_true_iff in H; destruct H as [[[A B] L] R];
     rewrite A,B; cbn [andb]; destruct (Nat.testbit mask i) eqn:M;
     [clear R; rename L into Step|clear L; rename R into Step].
  3: apply andb_true_iff in H as [A Step]; rewrite A.
  4: { apply andb_true_iff in H as [A Step]. rewrite A. cbn [done orb].
    eexists. eexists. split; [reflexivity|]. cbn [pc ticks outcome done status length].
    replace (S (ticks r) - ticks r) with 1 by lia. split; [exact Step|lia]. }
  all: cbn [pc done orb];
    match goal with
    | |- context [if pause ?code ?j then _ else _] =>
      destruct (pause code j) eqn:P
    end.
  all: try solve [
    eexists; eexists; split; [reflexivity|]; cbn [pc ticks outcome done length];
    try replace (S (ticks r) - ticks r) with 1 by lia;
    try replace (ticks r + delta - ticks r) with delta by lia;
    split; [exact Step|lia]].
  all: match goal with
    | |- context [burst _ _ _ _ _ ?s] =>
        destruct (IH s _ Step) as [u [es [Run [Check [T N]]]]];
        rewrite Run; exists u; eexists; split; [reflexivity|];
        cbn [ticks length] in *; split; [|lia]
    end.
  all: match type of Check with
    | ?post _ _ ?w _ = true => replace (ticks u - ticks r) with w by lia; exact Check
    end.
Qed.

Lemma head code x y i n o q r fuel u es :
  site code (pc r) = Some q ->
  burst code x y (answers (environment o) (sent i n o)) fuel r = Some (u,es) ->
  hd 0 es = 16+2*q+(if sent i n o then 1 else 0).
Proof.
  destruct fuel; [discriminate|]. unfold site. cbn [burst]. unfold visit. cbv zeta.
  destruct (nth_error code (pc r)) as [[[[|kind] j] delta]|]; try discriminate.
  destruct (control j) eqn:C; [|discriminate]. intro H. injection H as E. subst j.
  destruct ((q <? 12) && (S (pc r)+delta <? length code)); [|discriminate].
  rewrite masked by exact C.
  match goal with |- context [if ?g then Some _ else _] => destruct g end.
  - now intro H; injection H as _ P; subst es.
  - match goal with |- context [burst _ _ _ _ _ ?s] =>
      destruct (burst code x y (answers (environment o) (sent i n o)) fuel s)
        as [[v rest]|]; [|discriminate] end.
    now intro H; injection H as _ P; subst es.
Qed.

Lemma flatten code x y mask fuel :
  forall r u es, done r = false -> burst code x y mask fuel r = Some (u,es) ->
  forall log, execute code x y (repeat mask (length es)) (Some (r,log)) =
             Some (u,log ++ es).
Proof.
  induction fuel as [|n IH]; intros r u es D B log; [discriminate|].
  cbn [burst] in B. destruct (visit code x y mask r) as [[v e]|] eqn:V; [|discriminate].
  destruct (done v || pause code (pc v)) eqn:H.
  - injection B as A E. subst. cbn [execute length repeat fold_left push]. now rewrite D,V.
  - apply orb_false_iff in H as [F _].
    destruct (burst code x y mask n v) as [[w rest]|] eqn:R; [|discriminate].
    injection B as A E. subst. cbn [execute length repeat fold_left push]. rewrite D,V.
    specialize (IH _ _ _ F R (log ++ [e])). now rewrite <- app_assoc in IH.
Qed.

Definition code_bit q (b : bool) := 16+2*q+(if b then 1 else 0).

(* Decision, terminal and cleanup protocols are checked independently of
   the branch displacements, ordinary input bits and activation count. *)
Inductive Path := Running | Cancelling | Failing | Publishing | FullSlot.

Definition mode p q (b : bool) es :=
  match q with
  | 7 | 9 => p
  | _ => if b then Cancelling
         else if existsb (Nat.eqb 4) es then FullSlot
         else if existsb (Nat.eqb 8) es then Failing
         else if q =? 8 then Publishing
         else Running
  end.

Definition legal p q :=
  match p,q with
  | Running, (0|2|5|8) | Cancelling,7 | Failing,7 | Publishing,9 => true
  | _,_ => false
  end.

Definition exit_matches p z :=
  (z =? 4) || match p with
  | Running => false
  | Cancelling => z =? 1
  | Failing => z =? 2
  | Publishing => z =? 0
  | FullSlot => z =? 3
  end.

Definition critical e :=
  match e with 4 | 8 | 10 | 11 | 12 | 13 | 14 => true | _ => false end.

Definition acts q (b : bool) p es :=
  let visible := filter critical es in
  let expected :=
    match q with
    | 7 => if b then [14] else []
    | 9 => if b then [12] else []
    | _ => match p with
           | Cancelling => (if existsb (Nat.eqb 8) es then [8] else []) ++ [10;13]
           | Failing => [8;13]
           | Publishing => [11]
           | FullSlot => [4]
           | Running => []
           end
    end in
  if list_eq_dec Nat.eq_dec visible expected then true else false.

Fixpoint valid_plan (code : Image) turns addr p :=
  match turns with
  | 0 => false
  | S n =>
    match site code addr with
    | None => false
    | Some q =>
      legal p q && scan code 9 addr (fun j z w es =>
        let b := hd 0 es =? code_bit q true in
        let next := mode p q b es in
        (w <=? 14) && acts q b next es &&
        match z with
        | Some k => exit_matches next k
        | None => valid_plan code n j next
        end)
    end
  end.

Theorem certificate : valid_plan (binary request) 5 0 Running = true.
Proof. vm_compute. reflexivity. Qed.

Record Turn := turn {
  checkpoint : nat;
  input : Offer;
  reply : Decision;
  events : list nat;
  price : nat
}.

Definition bits i n o := answers (environment o) (sent i n o).

Fixpoint serve code x y i n offers r : option (Registers * list Turn) :=
  if done r then Some (r,[])
  else match offers, site code (pc r) with
       | o::rest, Some q =>
           match burst code x y (bits i n o) 9 r with
           | Some (u,es) =>
               match serve code x y i n rest u with
               | Some (v,ts) =>
                   Some (v,turn q o (decide i n o q) es (ticks u - ticks r)::ts)
               | None => None
               end
           | None => None
           end
       | _,_ => None
       end.

(* The trace includes the very offers consumed, including stale ones.
   An accepted decision constrains the cleanup path all the way to return. *)
Fixpoint checked i n p ts z : Prop :=
  match ts with
  | [] => exit_matches p z = true
  | t::rest =>
      let q := checkpoint t in let o := input t in let es := events t in
      let b := sent i n o in let next := mode p q b es in
      legal p q = true /\ reply t = decide i n o q /\
      hd 0 es = code_bit q b /\ acts q b next es = true /\
      length es <= 9 /\ price t <= 14 /\ checked i n next rest z
  end.

Definition rows ts := flat_map events ts.
Definition masks i n ts := flat_map (fun t => repeat (bits i n (input t)) (length (events t))) ts.
Fixpoint work ts := match ts with [] => 0 | t::rest => price t + work rest end.

Theorem progress code x y i n offers : forall r p,
  done r = true /\ exit_matches p (status r) = true \/
  done r = false /\ valid_plan code (length offers) (pc r) p = true ->
  exists v ts,
    serve code x y i n offers r = Some (v,ts) /\ done v = true /\
    checked i n p ts (status v) /\ ticks v = ticks r + work ts /\
    (exists suffix, offers = map input ts ++ suffix) /\
    forall log, execute code x y (masks i n ts) (Some (r,log)) = Some (v, log ++ rows ts).
Proof.
  induction offers as [|o rest IH]; intros r p [[D Z]|[D H]].
  all: try solve [exists r, []; cbn [serve checked map app work]; rewrite D;
    split; [reflexivity|]; split; [reflexivity|]; split; [assumption|];
    split; [lia|]; split; [eexists; reflexivity|intro log; now rewrite app_nil_r]].
  - discriminate.
  - cbn [valid_plan length] in H. destruct (site code (pc r)) as [q|] eqn:S; [|discriminate].
    apply andb_true_iff in H as [Legal Scan].
    destruct (sound code x y (bits i n o) 9 r _ Scan) as [u [es [B [Post [Cost Len]]]]].
    pose proof (head code x y i n o q r 9 u es S B) as First.
    change (hd 0 es = code_bit q (sent i n o)) in First.
    rewrite First in Post.
    assert (Bit : (code_bit q (sent i n o) =? code_bit q true) = sent i n o).
    { destruct (sent i n o); [apply Nat.eqb_refl|apply Nat.eqb_neq; unfold code_bit; lia]. }
    rewrite Bit in Post. repeat rewrite andb_true_iff in Post.
    destruct Post as [[W A] K]. apply Nat.leb_le in W.
    specialize (IH u (mode p q (sent i n o) es)).
    destruct IH as [v [ts [Run [Done [Safe [Charge [[suffix Used] E]]]]]]].
    { unfold outcome in K. destruct (done u); auto. }
    exists v, (turn q o (decide i n o q) es (ticks u - ticks r)::ts).
    split; [cbn [serve]; now rewrite D,S,B,Run|].
    split; [exact Done|]. split.
    + cbn [checked input reply checkpoint events price]. auto 9.
    + split; [cbn [work price]; lia|]. split.
      * exists suffix. cbn [map app input]. now rewrite Used.
      * intro log. unfold masks,rows,execute in *. cbn [flat_map events input].
        rewrite fold_left_app. pose proof (flatten code x y _ _ _ _ _ D B log) as F.
        unfold execute in F. rewrite F,E,<-app_assoc. reflexivity.
Qed.

(* Interpret the entire control run through the numerical visitor and the
   slot lifecycle. A terminal record remains owned until its actual take. *)
Theorem service code x y i n offers :
  code = binary request -> n <= 255 -> length offers = 5 ->
  exists v ts,
    serve code x y i n offers initial = Some (v,ts) /\
    checked i n Running ts (status v) /\
    (exists suffix, offers = map input ts ++ suffix) /\ work ts <= 34 /\
    finished x y v (rows ts) /\
    history code x y i (Bind :: polls i n (masks i n ts)) (Idle n) = Active n v (rows ts) /\
    route code x y i (Active n v (rows ts)) (Take (mkHandle i n)) =
      (if reusable (data v) then Idle (S n) else Locked n v (rows ts),
       Receipt (status v) (published (data v)) (result (data v))).
Proof.
  intros E N L.
  destruct (progress code x y i n offers initial Running)
    as [v [ts [R [D [Good [Work [Used Run]]]]]]].
  { right. split; [reflexivity|]. rewrite E,L. exact certificate. }
  specialize (Run []). cbn [app] in Run.
  pose proof (early_exit _ _ _ _ _ _ E Run D) as End.
  exists v,ts. split; [exact R|]. split; [exact Good|]. split; [exact Used|].
  split.
  - destruct End as [a [_ [_ [T _]]]]. pose proof (duration a request) as Max.
    change (elapsed a request <= 34) in Max. cbn [initial ticks] in Work. lia.
  - split; [exact End|]. split.
    + unfold history. cbn [fold_left]. unfold move at 2. cbn [route].
      rewrite (proj2 (Nat.ltb_ge _ _) N). apply forward. exact Run.
    + cbn [route]. unfold check. cbn [h_slot h_inc]. now rewrite !Nat.eqb_refl,D.
Qed.

End HandlerDispatch.
