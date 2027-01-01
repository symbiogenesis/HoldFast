(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import packet_steps packet_storage_reader packet_storage_cleanup packet_storage_owner
  packet_readers packet_dispatch packet_consumer packet_privacy.
Import ListNotations.

(* Compare [logical dispatch](packet_dispatch.v#step) with interleaved
   instructions on packed banks. A suspended close retains custody of
   its unfinished wipe. No other request runs until it returns. *)
Module PacketStorageDispatch.
Import PacketSteps PacketStorageReader.
Module D := PacketDispatch.
Module T := PacketReaders.
Module X := PacketStorageCleanup.
Module Y := PacketStorageOwner.

Definition Banks := list (nat * S.State).
Record Table := table { next : nat; active : Banks; latch : S.State }.

Definition begin cfg out i :=
  match S.registers out 15 with
  | Some (false,1%N) =>
    if (0 <? D.capacity cfg) && (0 <? D.ceiling cfg) && (i <? 2^64)%N
    then Some (table 1 [(0,isolate out i)] out) else None
  | _ => None
  end.

Fixpoint select k (xs : Banks) : option (Banks * S.State * Banks) :=
  match xs with
  | [] => None
  | (j,p) :: rest =>
    if k =? j then Some ([],p,rest)
    else match select k rest with
         | Some (pre,q,post) => Some ((j,p) :: pre,q,post)
         | None => None end
  end.

Definition accepted quanta request :=
  match request with
  | D.Share i => (i <? 2^64)%N
  | D.Resume _ => true
  | D.Close => list_sum quanta =? 31
  end.

Definition step cfg quanta b h request : option (D.Reply * Table) :=
  if accepted quanta request then
    if D.epoch h =? D.invocation cfg then
      match select (D.key h) (active b) with
      | None => None
      | Some (pre,p,post) =>
        match request with
        | D.Share i =>
          if (length (active b) <? D.capacity cfg) && (next b <? D.ceiling cfg)
          then Some (D.Issued (D.handle (D.invocation cfg) (next b)),
                      table (S (next b)) ((next b,isolate (latch b) i) :: active b) (latch b))
          else None
        | D.Resume text =>
          if S.halted p then None else
          match fetch text (S.address p) with
          | None => None
          | Some w =>
            match S.step p w with
            | Some (changes,q) =>
              Some (D.Executed (retired (S.address p) w changes),
                    table (next b) (pre ++ (D.key h,q) :: post) (latch b))
            | None => None end
          end
        | D.Close =>
          match X.publish quanta p with
          | None => None
          | Some q =>
            let remaining := pre ++ post in
            Some (D.Closed, table (next b) remaining
              (match remaining with [] => q | _ => latch b end))
          end
        end
      end
    else None
  else None.

Definition Input := (list nat * D.Handle * D.Request)%type.

Fixpoint dispatch cfg b (inputs : list Input) : list (option D.Reply) * Table :=
  match inputs with
  | [] => ([],b)
  | (quanta,h,r) :: rest =>
    let '(answer,next) :=
      match step cfg quanta b h r with Some (a,u) => (Some a,u) | None => (None,b) end in
    let '(replies,final) := dispatch cfg next rest in
    (answer :: replies,final)
  end.

(* Reject malformed word arguments and unfinished closes locally. They
   consume a reply slot but issue no logical command. *)
Fixpoint requests (inputs : list Input) :=
  match inputs with
  | [] => []
  | (quanta,h,r) :: rest =>
    if accepted quanta r then (h,r) :: requests rest else requests rest
  end.

Fixpoint replies (inputs : list Input) (answers : list (option D.Reply)) :=
  match inputs with
  | [] => []
  | (quanta,_,r) :: rest =>
    if accepted quanta r then hd None answers :: replies rest (tl answers)
    else None :: replies rest answers
  end.

Section Comparison.
Context (out : S.State) (lo hi : N).

Definition tracked p s := S.Represents p s /\ preserved out p /\ L.confined lo hi s.
Definition related : Banks -> T.Readers -> Prop :=
  Forall2 (fun x y => fst x = fst y /\ tracked (snd x) (snd y)).

Record Matches (b : Table) (t : D.Table) : Prop := {
  numbered : next b = D.next t;
  banks : related (active b) (D.active t);
  retained : S.Represents (latch b) (D.latch t);
  stable : preserved out (latch b);
  lock : match active b with
         | [] => X.clean out (latch b)
         | _ => latch b = out /\ forall i, L.confined lo hi (L.isolated (D.latch t) i)
         end
}.

Lemma keys xs ys : related xs ys -> map fst xs = T.keys ys.
Proof.
  induction 1 as [|x y xs ys [same _] _ ih]; [reflexivity|].
  cbn [map T.keys] in *. now rewrite same, ih.
Qed.

Lemma selected xs ys k :
  related xs ys ->
  match select k xs, D.select k ys with
  | Some (pre,p,post), Some (l,s,r) =>
    related pre l /\ tracked p s /\ related post r
  | None, None => True
  | _, _ => False
  end.
Proof.
  induction 1 as [|[j p] [l s] xs ys [same safe] tail ih]; [exact I|].
  cbn [fst snd] in same, safe. subst l.
  cbn [select D.select]. destruct (k =? j).
  - split; [constructor|now split].
  - destruct (select k xs) as [[[pre q] post]|], (D.select k ys) as [[[a t] z]|]; try exact ih.
    destruct ih as [before rest]. split; [constructor; [now split|exact before]|exact rest].
Qed.

Lemma fresh p s i :
  S.Represents p s -> preserved out p -> (i < 2^64)%N ->
  (forall index, L.confined lo hi (L.isolated s index)) ->
  tracked (isolate p i) (L.isolated s i).
Proof.
  intros same kept small limited. split; [now apply isolated|].
  split; [exact kept|apply limited].
Qed.

Lemma initial cfg i b s :
  S.Represents out s -> (forall j, L.confined lo hi (L.isolated s j)) ->
  begin cfg out i = Some b ->
  exists t, D.begin cfg s i = Some t /\ Matches b t.
Proof.
  intros same limited. unfold begin, D.begin.
  destruct (S.registers out 15) as [[[] [|[| |]]]|]; try discriminate.
  destruct ((_ <? _) && (_ <? _)); [|discriminate].
  destruct (N.ltb_spec0 i (2^64)) as [bound|]; [|discriminate].
  injection 1 as <-. eexists. split; [reflexivity|].
  constructor; try reflexivity; [|exact same|now split|now split].
  constructor; [split; [reflexivity|]|constructor].
  apply fresh; auto. now split.
Qed.

Lemma advance p s w es q t :
  tracked p s -> S.step p w = Some (es,q) -> execute s w = Some (es,t) ->
  tracked q t /\ Forall (L.visible lo hi) es.
Proof.
  intros [rep [kept limited]] stored ran.
  pose proof (R.instruction _ _ w rep) as agree. rewrite stored, ran in agree.
  destruct (L.instruction _ _ _ limited _ _ _ ran) as [safe [memory_ok [_ quiet]]].
  split; [|exact quiet]. split; [exact (proj2 agree)|]. split; [|exact safe].
  apply (Y.chain _ p); [exact kept|]. split.
  - now rewrite (S.at_memory _ _ (proj2 agree)), memory_ok, (S.at_memory _ _ rep).
  - unfold S.step in stored. destruct (execute (S.expand p) w) as [[changes u]|]; [|discriminate].
    injection stored as -> <-. intro g. cbn [S.marks S.commit].
    clear - quiet. induction quiet as [|e tail allowed _ ih]; [reflexivity|].
    destruct e; [exact ih|exact ih|exact ih|contradiction].
Qed.

Definition answer (x : option (D.Reply * Table)) y :=
  match x,y with
  | Some (a,b), Some (a',t) => a = a' /\ Matches b t
  | None, None => True
  | _, _ => False
  end.

(* Both dispatchers use the same instruction semantics. Compare their
   separate bank selection, representation, wipe and refusal paths. *)
Theorem agreement cfg quanta b t h request :
  Matches b t ->
  answer (step cfg quanta b h request)
    (if accepted quanta request then D.step cfg t h request else None).
Proof.
  intros [n rel rep keep gate]. unfold step, D.step. cbv zeta.
  destruct (accepted quanta request) eqn:ok; [|exact I].
  destruct (D.epoch h =? D.invocation cfg); [|exact I].
  pose proof (selected _ _ (D.key h) rel) as pair.
  destruct (select _ _) as [[[pre p] post]|] eqn:pick,
    (D.select _ _) as [[[l s] r]|] eqn:chosen; try exact I; try contradiction.
  destruct pair as (before & safe & after).
  assert (locked : latch b = out /\ forall i, L.confined lo hi (L.isolated (D.latch t) i)).
  { destruct (active b); [discriminate|exact gate]. }
  destruct request as [i|text|].
  - pose proof (f_equal (@length nat) (keys _ _ rel)) as len.
    unfold T.keys in len. rewrite !length_map in len. rewrite len,n.
    destruct ((_ <? _) && (_ <? _)); [|exact I]. split; [reflexivity|].
    constructor; cbn [next active latch D.next D.active D.latch]; try assumption; try reflexivity.
    constructor; [split; [reflexivity|]|exact rel].
    exact (fresh _ _ i rep keep (proj1 (N.ltb_lt _ _) ok) (proj2 locked)).
  - pose proof (proj1 safe) as same. rewrite (S.at_halt _ _ same), (S.at_pc _ _ same).
    destruct (stopped s); [exact I|]. destruct (fetch text (pc s)) as [w|]; [|exact I].
    pose proof (R.instruction _ _ w same) as both.
    destruct (S.step p w) as [[es q]|] eqn:stored, (execute s w) as [[changes u]|] eqn:ran;
      try exact I; try contradiction.
    destruct both as [-> _]. split; [reflexivity|].
    constructor; cbn [next active latch D.next D.active D.latch]; try assumption.
    + apply Forall2_app; [exact before|]. constructor; [split; [reflexivity|]|exact after].
      exact (proj1 (advance _ _ _ _ _ _ safe stored ran)).
    + destruct pre; exact locked.
  - destruct safe as [same [data limited]].
    destruct (X.completed _ _ same) as (rows & q & u & wipe & _ & final & clean & done).
    rewrite (proj2 (done quanta (proj1 (Nat.eqb_eq _ _) ok))), wipe.
    assert (cleared : X.clean out q).
    { split; [exact (Y.chain _ _ _ data (proj1 clean))|exact (proj2 clean)]. }
    assert (rest : related (pre ++ post) (l ++ r)) by now apply Forall2_app.
    split; [reflexivity|]. destruct (pre ++ post), (l ++ r);
      try (inversion rest; fail); constructor;
      cbn [next active latch D.next D.active D.latch]; try assumption; exact (proj1 cleared).
Qed.

Theorem histories cfg b t inputs :
  Matches b t ->
  let '(answers,final) := dispatch cfg b inputs in
  answers = replies inputs (D.replies cfg t (requests inputs)) /\
  Matches final (D.history cfg t (requests inputs)).
Proof.
  revert b t. induction inputs as [|[[quanta h] r] rest ih]; intros b t relate.
  - now split.
  - pose proof (agreement cfg quanta _ _ h r relate) as both.
    cbn [dispatch requests replies].
    destruct (accepted quanta r).
    + cbn [D.replies D.history].
      destruct (step _ _ _ _ _) as [[a c]|], (D.step _ _ _ _) as [[d u]|];
        try contradiction.
      * destruct both as [-> more]. specialize (ih _ _ more).
        destruct (dispatch _ _ _) as [answers final]. destruct ih as [-> done]. now split.
      * specialize (ih _ _ relate). destruct (dispatch _ _ _) as [answers final].
        destruct ih as [-> done]. now split.
    + destruct (step _ _ _ _ _) as [[a c]|]; [contradiction|].
      specialize (ih _ _ relate). destruct (dispatch _ _ _) as [answers final].
      destruct ih as [-> done]. now split.
Qed.

Definition replace_data bytes flags :=
  S.state (S.address out) (S.registers out) bytes flags (S.links out) (S.halted out).

End Comparison.

(* Both packed machines actually execute. Their tag maps and every
   byte outside the public payload are independent, including bytes
   underneath dormant or malformed capabilities. *)
Theorem privacy cfg out s lo hi i b inputs bytes flags :
  S.Represents out s -> (forall j, L.confined lo hi (L.isolated s j)) ->
  begin cfg out i = Some b ->
  PacketPrivacy.same_bytes lo hi (S.bytes out) bytes ->
  exists other,
    begin cfg (replace_data out bytes flags) i = Some other /\
    fst (dispatch cfg other inputs) = fst (dispatch cfg b inputs).
Proof.
  intros rep start opened equal.
  destruct (initial _ _ _ _ _ _ _ rep start opened) as [t [init related]].
  pose proof (histories _ _ _ cfg _ _ inputs related) as actual.
  set (alt := replace_data out bytes flags).
  set (saved := tags (S.expand alt)).
  set (u := PacketPrivacy.install bytes saved s).
  assert (same : S.Represents alt u).
  { destruct rep. constructor; try reflexivity; assumption. }
  assert (limited : forall j, L.confined lo hi (L.isolated u j)) by exact start.
  assert (ok : exists other, begin cfg alt i = Some other).
  { unfold begin in opened |- *. cbn [alt replace_data S.registers].
    destruct (S.registers out 15) as [[[] [|[| |]]]|]; try discriminate.
    destruct (_ && _); [eexists; reflexivity|discriminate]. }
  destruct ok as [other issued]. exists other. split; [exact issued|].
  destruct (initial _ _ _ _ _ _ _ same limited issued) as [t' [init' compared]].
  assert (image : t' = D.install bytes saved t).
  { unfold D.begin in init,init'. destruct (_ && _); [|discriminate].
    injection init as <-. injection init' as <-. reflexivity. }
  pose proof (histories _ _ _ cfg _ _ inputs compared) as alternate.
  assert (same_bytes : PacketPrivacy.same_bytes lo hi (memory s) bytes).
  { now rewrite <- (S.at_memory _ _ rep). }
  pose proof (proj1 (D.privacy _ _ _ _ _ _ _ saved (requests inputs) start
    (D.initial _ _ _ _ init) same_bytes)) as private.
  rewrite image, private in alternate.
  destruct (dispatch cfg b inputs), (dispatch cfg other inputs). cbn [fst].
  exact (eq_trans (proj1 alternate) (eq_sym (proj1 actual))).
Qed.

End PacketStorageDispatch.
