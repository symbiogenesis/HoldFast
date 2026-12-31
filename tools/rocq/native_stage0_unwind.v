(* SPDX-License-Identifier: Apache-2.0 *)
(* Reprice only the calls reached on the [guarded path](native_stage0_path.v#profile).
   An earlier sibling has already finished. A failed call and all suspended
   ancestors share one exit, which determines the omitted instructions. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_bank
  native_stage0_overflow native_stage0_activation native_stage0_path.
Import ListNotations NativeStage0IR StageTrace StageBank StagePath.
Local Open Scope N_scope.

Module StageUnwind.

Fixpoint complete a :=
  match a with
  | Empty | Leaf => 0
  | Pair x y => complete x + complete y
  | Local _ x => complete x
  | Call _ n child _ x => complete x + block n child Returned
  end.

(* Sum a chosen cost over the calls interrupted by the exit. *)
Fixpoint pending (price : nat -> nat -> N) a :=
  match a with
  | Empty | Leaf => 0
  | Pair x y => pending price x + pending price y
  | Local _ x | Call _ _ _ Returned x => pending price x
  | Call _ n child _ x => pending price x + price n child
  end.

Definition interrupted := pending (fun _ _ => 1).
Definition cleanup := pending (fun n child => N.of_nat (A.leave n child)).
Definition credit how a :=
  2 * interrupted a + match how with Stopped => cleanup a | _ => 0 end.

Definition agrees result exit := result = Returned \/ result = exit.

Fixpoint consistent exit a : Prop :=
  match a with
  | Empty | Leaf => True
  | Pair x y => consistent exit x /\ consistent exit y
  | Local _ x => consistent exit x
  | Call _ _ _ result x => agrees result exit /\ consistent exit x
  end.

Definition tracked (x : observation) :=
  forall exit, agrees (status (fst x)) exit -> consistent exit (snd x).

Lemma joined x next :
  tracked x -> (forall s l, tracked (next s l)) -> tracked (join x next).
Proof.
  destruct x as [[[[] log]|] a]; unfold tracked; cbn [join status snd fst consistent]; intros first later.
  all: try solve [intros exit H; split; [now apply first|exact I]].
  specialize (later st log). destruct (next st log). cbn [snd fst consistent] in *.
  intros exit H. split; [apply first; now left|now apply later].
Qed.

Theorem propagation compact p depth env n code st log :
  tracked (profile compact p depth env n code st log).
Proof.
  revert n code st log. induction depth as [|d ih]; intros n code st log; [now intros exit _|].
  destruct code; cbn [profile]; try solve [now intros exit _].
  - apply joined; intros; apply ih.
  - destruct (eval_expr _ _) as [v|]; [|now intros exit _].
    match goal with |- context [profile _ _ _ _ _ ?c _ _] =>
      pose proof (ih n c st log) as H
    end.
    destruct (profile _ _ _ _ _ _ _ _). intros exit ok. split; [now apply H|exact I].
  - destruct bound; [now intros exit _|]. destruct (eval_expr _ _) as [v|]; [|now intros exit _].
    destruct (v =? 0); [now intros exit _|]. apply joined; intros; apply ih.
  - match goal with |- context [profile _ _ _ _ _ _ ?s _] =>
      pose proof (ih n code s log) as H
    end.
    destruct (profile _ _ _ _ _ _ _ _) as [[[[] l]|] a]; exact H.
  - destruct (env callee) as [[ks body] src].
    match goal with |- context [profile _ _ _ _ ?m _ ?s _] =>
      pose proof (ih m body s log) as H
    end.
    destruct (profile _ _ _ _ _ _ _ _) as [[[[] l]|] a]; intros exit ok.
    all: split; [exact ok|now apply H].
Qed.

Theorem refund exit a :
  consistent exit a -> complete a = words a + credit exit a.
Proof.
  unfold credit,interrupted,cleanup. revert exit.
  induction a as [| |x X y Y|ks x X|op n child how x X]; intros exit H;
    cbn [consistent complete words] in *; try solve [destruct exit; reflexivity].
  - destruct H as [L R]. rewrite (X _ L),(Y _ R). destruct exit; cbn [pending]; lia.
  - now apply X.
  - destruct H as [[-> | ->] sub]; rewrite (X _ sub); destruct exit; cbn [pending]; unfold block; lia.
Qed.

Lemma joined_bound x next a b :
  complete (snd x) <= a -> (forall st log, complete (snd (next st log)) <= b) ->
  complete (snd (join x next)) <= a+b.
Proof.
  destruct x as [[[[] log]|] tree]; intros H G; cbn [snd] in H; try (cbn [join snd complete]; lia).
  specialize (G st log). cbn [join]. destruct (next st log). cbn [snd complete] in *. lia.
Qed.

Theorem bound compact p depth search env n code st log :
  O.eligible compact search env code = true ->
  complete (snd (profile compact p depth env n code st log)) <= A.limit compact search env n code.
Proof.
  revert search n code st log.
  induction depth as [|d ih]; intros [|k] n code st log E; try discriminate; try apply N.le_0_l.
  destruct code; cbn [O.eligible] in E; cbn [profile A.limit]; try apply N.le_0_l; try discriminate.
  - apply andb_true_iff in E as [left right]. apply joined_bound; [now apply ih|intros; now apply ih].
  - apply andb_true_iff in E as [left right]. destruct (eval_expr _ _) as [v|]; [|apply N.le_0_l].
    destruct (v =? 0).
    + pose proof (ih _ n _ st log right) as H. destruct (profile _ _ _ _ _ _ _ _).
      cbn [snd complete] in *. lia.
    + pose proof (ih _ n _ st log left) as H. destruct (profile _ _ _ _ _ _ _ _).
      cbn [snd complete] in *. lia.
  - destruct bound as [|m]; [apply N.le_0_l|].
    destruct (eval_expr _ _) as [v|]; [|apply N.le_0_l]. destruct (v =? 0); [apply N.le_0_l|].
    rewrite Nat2N.inj_succ,N.mul_succ_l,N.add_comm. apply joined_bound; [now apply ih|].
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
    destruct (profile _ _ _ _ _ _ _ _). cbn [snd complete] in *. unfold block. rewrite Nat2N.inj_add. lia.
Qed.

End StageUnwind.
