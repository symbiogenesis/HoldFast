(* SPDX-License-Identifier: Apache-2.0 *)
(* Reserve one control frame per simultaneous call. Sequential calls and
   loop iterations reuse that frame. Only a denial skips the restore. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_bank
  native_stage0_machine native_stage0_window native_stage0_overflow native_stage0_arguments
  native_stage0_activation native_stage0_path native_stage0_unwind native_stage0_delivery
  native_stage0_layout native_stage0_certificate native_stage0_branches native_stage0_cursors
  native_stage0_relocations.
Import ListNotations NativeStage0IR StageTrace StageBank StagePath.
Local Open Scope N_scope.

Module StageEnvelope.
Module B := StageBranches.
Module K := StageCursors.

Fixpoint count a :=
  match a with
  | Empty | Leaf => 0
  | Pair x y => count x + count y
  | Local _ x => count x
  | Call _ _ _ Stopped x => count x + 5
  | Call _ _ _ _ x => count x + 11
  end.

Theorem exact a : count a + B.calls a = 6 * B.edges a.
Proof.
  induction a as [| |x X y Y|ks a ih|op n child how a ih];
    cbn [count B.calls B.edges]; try lia.
  destruct how; lia.
Qed.

Theorem cost compact p depth search env n code st log :
  O.eligible compact search env code = true ->
  let x := profile compact p depth env n code st log in
  let a := snd x in let exit := status (fst x) in
  words a + count a + StageUnwind.credit exit a + 6 * B.skipped exit a =
    StageUnwind.complete a + 11 * B.calls a /\
  words a + count a + StageUnwind.credit exit a + 6 * B.skipped exit a <=
    A.limit compact search env n code + 11 * B.limit search env code.
Proof.
  intros eligible x a exit.
  destruct (B.cost compact p depth search env n code st log eligible) as [calls [refund upper]].
  assert (consistent : StageUnwind.consistent exit a) by (unfold exit,a,x; apply StageUnwind.propagation; now right).
  pose proof (exact a). pose proof (B.returns _ _ consistent).
  fold x in calls,refund,upper. fold a in calls,refund,upper. fold exit in refund,upper. split; lia.
Qed.

Theorem fits i j caller child :
  (j < 32)%nat -> (child <= 82)%nat ->
  let site := StageRelocations.site i j in
  let left := 4 * N.of_nat (A.enter caller child + length (K.before caller child)) in
  let right := 4 + 4 * N.of_nat (A.leave caller child + 2 + length (K.after caller child)) in
  StageRelocations.entry i <= site - left /\ site + right < StageRelocations.entry (S i) /\
  left < 512 /\ right < 512.
Proof.
  unfold StageRelocations.site,StageRelocations.entry,A.enter,A.leave,window.
  change (length (K.before caller child)) with 4%nat.
  change (length (K.after caller child)) with 5%nat. rewrite Nat2N.inj_succ. lia.
Qed.

Fixpoint height a :=
  match a with
  | Empty | Leaf => 0
  | Pair x y => N.max (height x) (height y)
  | Local _ x => height x
  | Call _ _ _ _ x => height x + 1
  end.

Fixpoint limit search (env : FuncEnv) code :=
  match search with
  | O => 0
  | S d =>
    let step := limit d env in
    match code with
    | IRSeq a b => N.max (step a) (step b)
    | IRBranch _ a b => N.max (step a) (step b)
    | IRLoop _ _ body => step body
    | IRFrame _ body => step body
    | IRCall f _ _ => let '(_,body,_) := env f in 1 + step body
    | _ => 0
    end
  end.

Lemma joined x next a b :
  height (snd x) <= a -> (forall st log, height (snd (next st log)) <= b) ->
  height (snd (join x next)) <= N.max a b.
Proof.
  destruct x as [[[[] log]|] tree]; intros H G; cbn [snd] in H; try (cbn [join snd height]; lia).
  specialize (G st log). cbn [join]. destruct (next st log). cbn [snd height] in *. lia.
Qed.

Theorem bound compact p depth search env n code st log :
  O.eligible compact search env code = true ->
  height (snd (profile compact p depth env n code st log)) <= limit search env code.
Proof.
  revert search n code st log.
  induction depth as [|d ih]; intros [|k] n code st log E; try discriminate; try apply N.le_0_l.
  destruct code; cbn [O.eligible] in E; cbn [profile limit]; try apply N.le_0_l; try discriminate.
  - apply andb_true_iff in E as [left right]. apply joined; [now apply ih|intros; now apply ih].
  - apply andb_true_iff in E as [left right]. destruct (eval_expr _ _) as [v|]; [|apply N.le_0_l].
    destruct (v =? 0).
    + pose proof (ih _ n _ st log right) as H. destruct (profile _ _ _ _ _ _ _ _).
      cbn [snd height] in *. lia.
    + pose proof (ih _ n _ st log left) as H. destruct (profile _ _ _ _ _ _ _ _).
      cbn [snd height] in *. lia.
  - destruct bound as [|m]; [apply N.le_0_l|].
    destruct (eval_expr _ _) as [v|]; [|apply N.le_0_l]. destruct (v =? 0); [apply N.le_0_l|].
    rewrite <- (N.max_id (limit k env code)). apply joined; [now apply ih|].
    intros. exact (ih (S k) n (IRLoop m cond code) _ _ E).
  - match goal with |- context [profile _ _ _ _ _ _ ?s _] =>
      pose proof (ih _ n _ s log E) as H
    end.
    now destruct (profile _ _ _ _ _ _ _ _).
  - destruct (env callee) as [[[|a ks] body] src]; [|discriminate].
    apply andb_true_iff in E as [_ child].
    match goal with |- context [profile _ _ _ _ ?m _ ?s _] =>
      pose proof (ih _ m _ s log child) as H
    end.
    destruct (profile _ _ _ _ _ _ _ _). cbn [snd height] in *. lia.
Qed.


Definition extra a := N.of_nat (peak a) + 16 * height a.

Fixpoint placed n cold pos top a : Prop :=
  match a with
  | Empty | Leaf => True
  | Pair x y => placed n cold pos top x /\ placed n cold pos top y
  | Local ks body =>
      let next := pos + N.of_nat (StageLayout.bytes ks) in
      next <= top /\ next mod 16 = 0 /\ placed n cold next top body
  | Call _ caller child _ body =>
      let next := K.high caller child pos in
      StageArguments.region caller cold pos /\ K.room caller child pos /\
      next <= top /\ next mod 16 = 0 /\
      StageArguments.region child (A.cursor caller pos) (K.guard caller child pos) /\
      placed child (A.cursor caller pos) next top body
  end.

Theorem layout a n cold pos top :
  shape n a -> StageArguments.region n cold pos ->
  pos mod 16 = 0 -> pos + extra a <= top -> top <= A.C.top ->
  placed n cold pos top a.
Proof.
  unfold extra. revert n cold pos top.
  induction a as [| |x X y Y|ks a ih|op caller child how a ih];
    intros n cold pos top valid region align size ceiling; cbn [placed shape peak height] in *; try exact I.
  - destruct valid as [left right]. split; [eapply X|eapply Y]; eauto; lia.
  - destruct valid as [pad sub]. pose proof (aligned _ _ align pad) as next.
    split; [lia|]. split; [exact next|]. apply ih; try assumption; try lia.
    destruct region as [R before]. split; [exact R|lia].
  - destruct valid as [-> [eligible sub]].
    assert (base : A.C.stack <= pos).
    { destruct region as [[ [origin _] _] before]. lia. }
    pose proof (space n child pos top base align eligible ltac:(lia) ceiling) as R.
    assert (room : K.room n child pos) by (split; [exact R|unfold K.high,K.guard; lia]).
    assert (next : K.high n child pos mod 16 = 0).
    { unfold K.high. replace 16 with (1*16) at 1 by reflexivity.
      rewrite N.Div0.mod_add. exact (proj1 (proj2 (K.area _ _ _ room))). }
    split; [assumption|]. split; [exact room|]. split; [unfold K.high,K.guard; lia|].
    split; [exact next|]. split; [now apply A.descend|]. apply ih; try assumption.
    + destruct (A.descend _ _ _ R) as [ok low]. split; [assumption|unfold K.high,K.guard; lia].
    + unfold K.high,K.guard. lia.
Qed.

Definition price compact search env n code :=
  A.limit compact search env n code + 11 * B.limit search env code.

Definition bounds compact env code :=
  let target := StageDelivery.target env in
  let body := StageDelivery.output env code in
  match StageCertificate.plan compact env code with
  | Some (n,room) =>
      if (n <=? 82)%nat then
        Some (N.of_nat room + 16 * limit 256 target body, price compact 256 target n body)
      else None
  | None => None
  end.

Definition report env (rows : list (string * IRStmt)) :=
  map (fun '(name,code) =>
    (name,limit 256 (StageDelivery.target env) (StageDelivery.output env code),
      bounds false env code,bounds true env code)) rows.

Example controls :
  let done := Call 0 24 24 Returned Leaf in
  let trap := Call 1 24 24 Trapped Leaf in
  let stop := Call 2 24 24 Stopped Leaf in
  let tree := Pair done (Call 3 24 24 Stopped stop) in
  height tree = 2 /\ extra tree = 800 /\ count tree = 21 /\
  height (Pair done trap) = 1 /\ extra (Pair done trap) = 400 /\ count (Pair done trap) = 22 /\
  count (Call 3 24 24 Trapped trap) = 22.
Proof. vm_compute. repeat split. Qed.

Local Opaque StageDelivery.target StageDelivery.output A.checks O.eligible A.padded
  StageMachine.peak profile limit A.limit B.limit.

Theorem coverage compact env d code p st bytes budget :
  StageDelivery.check env d code = true -> A.certified env code = true ->
  bounds compact env code = Some (bytes,budget) ->
  let target := StageDelivery.target env in
  let body := StageDelivery.output env code in
  let n := StageMachine.count compact body in
  let x := profile compact p d target n body st [] in
  let a := snd x in let exit := status (fst x) in
  fst x = StageGuard.run p d env code st [] /\
  height a <= limit 256 target body /\
  words a + count a + StageUnwind.credit exit a + 6 * B.skipped exit a <= budget /\
  N.of_nat (overflow n) + extra a <= bytes /\
  forall base, A.C.stack <= base -> base mod 16 = 0 -> base + bytes <= A.C.top ->
    placed n base (base + N.of_nat (overflow n)) (base + bytes) a.
Proof.
  intros valid checked. unfold bounds,StageCertificate.plan. cbn zeta.
  set (target := StageDelivery.target env).
  set (body := StageDelivery.output env code).
  set (n := StageMachine.count compact body).
  destruct (StageMachine.peak compact 256 target n body) as [room|] eqn:plan; [|discriminate].
  cbn [option_map]. destruct (n <=? 82)%nat eqn:width; [|discriminate].
  apply Nat.leb_le in width. injection 1 as <- <-. cbn zeta.
  destruct (A.selected compact 256 target body checked) as [eligible pad].
  pose proof (storage compact p d 256 target n body st [] room plan eligible pad) as [shape' enough].
  pose proof (bound compact p d 256 target n body st [] eligible) as depth.
  pose proof (proj2 (cost compact p d 256 target n body st [] eligible)) as work.
  split; [rewrite StagePath.exact; symmetry; now apply StageDelivery.execution|].
  split; [exact depth|]. split; [exact work|].
  assert (fits : N.of_nat (overflow n) + extra (snd (profile compact p d target n body st [])) <=
                   N.of_nat (overflow n + room) + 16 * limit 256 target body)
    by (unfold extra; lia).
  split; [exact fits|].
  intros base low align top. apply layout; try assumption; try lia.
  - split; [|reflexivity]. apply space with (endpos := base + N.of_nat (overflow n)); try assumption.
    + unfold StageMachine.bill. change (saved 0) with 0%nat. lia.
    + lia.
  - apply aligned; [assumption|]. unfold overflow. rewrite Nat.mul_comm,Nat.Div0.mod_mul. reflexivity.
  - rewrite <- N.add_assoc. apply N.add_le_mono_l. exact fits.
Qed.

End StageEnvelope.
