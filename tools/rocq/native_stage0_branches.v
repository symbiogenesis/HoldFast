(* SPDX-License-Identifier: Apache-2.0 *)
(* Charge the two control transfers in a [linked call](native_stage0_dispatch.v#linked).
   When policy stops execution the call has entered but cannot return. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_bank
  native_stage0_machine native_stage0_overflow native_stage0_activation native_stage0_path
  native_stage0_unwind native_stage0_delivery.
Import ListNotations NativeStage0IR StageTrace StageBank StagePath.
Local Open Scope N_scope.

Module StageBranches.

Fixpoint calls a :=
  match a with
  | Empty | Leaf => 0
  | Pair x y => calls x + calls y
  | Local _ x => calls x
  | Call _ _ _ _ x => calls x + 1
  end.

Fixpoint edges a :=
  match a with
  | Empty | Leaf => 0
  | Pair x y => edges x + edges y
  | Local _ x => edges x
  | Call _ _ _ Stopped x => edges x + 1
  | Call _ _ _ _ x => edges x + 2
  end.

Definition skipped exit a :=
  match exit with Stopped => StageUnwind.interrupted a | _ => 0 end.

Theorem returns exit a :
  StageUnwind.consistent exit a -> edges a + skipped exit a = 2 * calls a.
Proof.
  unfold skipped,StageUnwind.interrupted. revert exit.
  induction a as [| |x X y Y|ks x X|op n child how x X]; intros exit H;
    cbn [StageUnwind.consistent edges calls] in *; try solve [destruct exit; reflexivity].
  - destruct H as [L R]. specialize (X _ L). specialize (Y _ R).
    destruct exit; cbn [StageUnwind.pending]; lia.
  - now apply X.
  - destruct H as [[-> | ->] sub]; specialize (X _ sub);
      destruct exit; cbn [StageUnwind.pending]; lia.
Qed.

Fixpoint limit search (env : FuncEnv) code :=
  match search with
  | O => 0
  | S d =>
    let step := limit d env in
    match code with
    | IRSeq a b => step a + step b
    | IRBranch _ a b => N.max (step a) (step b)
    | IRLoop count _ body => N.of_nat count * step body
    | IRFrame _ body => step body
    | IRCall f _ _ => let '(_,body,_) := env f in 1 + step body
    | _ => 0
    end
  end.

Lemma joined x next a b :
  calls (snd x) <= a -> (forall st log, calls (snd (next st log)) <= b) ->
  calls (snd (join x next)) <= a+b.
Proof.
  destruct x as [[[[] log]|] tree]; intros H G; cbn [snd] in H; try (cbn [join snd calls]; lia).
  specialize (G st log). cbn [join]. destruct (next st log). cbn [snd calls] in *. lia.
Qed.

Theorem bound compact p depth search env n code st log :
  O.eligible compact search env code = true ->
  calls (snd (profile compact p depth env n code st log)) <= limit search env code.
Proof.
  revert search n code st log.
  induction depth as [|d ih]; intros [|k] n code st log E; try discriminate; try apply N.le_0_l.
  destruct code; cbn [O.eligible] in E; cbn [profile limit]; try apply N.le_0_l; try discriminate.
  - apply andb_true_iff in E as [left right]. apply joined; [now apply ih|intros; now apply ih].
  - apply andb_true_iff in E as [left right]. destruct (eval_expr _ _) as [v|]; [|apply N.le_0_l].
    destruct (v =? 0).
    + pose proof (ih _ n _ st log right) as H. destruct (profile _ _ _ _ _ _ _ _).
      cbn [snd calls] in *. lia.
    + pose proof (ih _ n _ st log left) as H. destruct (profile _ _ _ _ _ _ _ _).
      cbn [snd calls] in *. lia.
  - destruct bound as [|m]; [apply N.le_0_l|].
    destruct (eval_expr _ _) as [v|]; [|apply N.le_0_l]. destruct (v =? 0); [apply N.le_0_l|].
    rewrite Nat2N.inj_succ,N.mul_succ_l,N.add_comm. apply joined; [now apply ih|].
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
    destruct (profile _ _ _ _ _ _ _ _). cbn [snd calls] in *. lia.
Qed.

Definition report env (rows : list (string * IRStmt)) :=
  map (fun '(name,code) =>
    (name,limit 256 (StageDelivery.target env) (StageDelivery.output env code))) rows.

Theorem cost compact p depth search env n code st log :
  O.eligible compact search env code = true ->
  let x := profile compact p depth env n code st log in
  let a := snd x in let exit := status (fst x) in
  calls a <= limit search env code /\
  words a + edges a + StageUnwind.credit exit a + skipped exit a =
    StageUnwind.complete a + 2 * calls a /\
  words a + edges a + StageUnwind.credit exit a + skipped exit a <=
    A.limit compact search env n code + 2 * limit search env code.
Proof.
  intros eligible x a exit.
  pose proof (bound compact p depth search env n code st log eligible) as upper.
  pose proof (StageUnwind.bound compact p depth search env n code st log eligible) as cost.
  assert (consistent : StageUnwind.consistent exit a) by (unfold exit,a,x; apply StageUnwind.propagation; now right).
  pose proof (StageUnwind.refund _ _ consistent). pose proof (returns _ _ consistent).
  fold x in upper,cost. fold a in upper,cost.
  split; [exact upper|]. split; lia.
Qed.

Example controls :
  let done := Call 0 24 24 Returned Leaf in
  let fault := Call 1 24 24 Trapped Leaf in
  let stop := Call 2 24 24 Stopped Leaf in
  let path := Pair done (Call 3 24 24 Stopped stop) in
  calls path = 3 /\ edges path = 4 /\ skipped Stopped path = 2 /\
  edges (Call 3 24 24 Trapped fault) = 4 /\ skipped Trapped fault = 0 /\
  edges (Pair done done) = 4.
Proof. vm_compute. repeat split. Qed.

End StageBranches.
