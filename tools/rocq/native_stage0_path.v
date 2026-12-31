(* SPDX-License-Identifier: Apache-2.0 *)

(* Follow the [guarded interpreter](native_stage0_guard.v#run) once. Keep
   the nesting of the calls that actually execute, including denied prefixes.
   Work, transfer lengths and private storage are different projections. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_work
  native_stage0_bank native_stage0_layout native_stage0_machine native_stage0_realization
  native_stage0_certificate native_stage0_delivery native_stage0_window native_stage0_overflow
  native_stage0_arguments native_stage0_activation native_stage0_erasure.
Import ListNotations NativeStage0IR StageTrace StageBank StageMachine.
Local Open Scope N_scope.

Module StagePath.
Module A := StageActivation.
Module O := StageOverflow.
Module W := StageWindow.

Inductive finish := Returned | Trapped | Stopped.

Definition status (x : A.answer) :=
  match x with None => Stopped | Some (ResTrap _ _,_) => Trapped | _ => Returned end.

Inductive path :=
| Empty
| Leaf
| Pair (a b : path)
| Local (kinds : list SlotKind) (body : path)
| Call (op caller child : nat) (how : finish) (body : path).

Definition observation := (A.answer * path)%type.

Definition join (x : observation) (next : Stage0State -> list event -> observation) :=
  match x with
  | (Some (ResOk st,log),a) =>
    let '(result,b) := next st log in (result, Pair a b)
  | (result,a) => (result, Pair a Empty)
  end.

Fixpoint profile compact p depth (env : FuncEnv) n code st log : observation :=
  match depth with
  | O => (None,Empty)
  | S fuel =>
    let step := profile compact p fuel env n in
    match code with
    | IRSeq a b => join (step a st log) (step b)
    | IRBranch test yes no =>
      match eval_expr (st_regs st) test with
      | Some v =>
        let '(x,a) := step (if v =? 0 then no else yes) st log in (x,Pair a Empty)
      | None => (Some (ResTrap st 7,log),Leaf)
      end
    | IRLoop O _ _ => (Some (ResOk st,log),Leaf)
    | IRLoop (S k) test body =>
      match eval_expr (st_regs st) test with
      | Some v => if v =? 0 then (Some (ResOk st,log),Leaf)
                  else join (step body st log) (step (IRLoop k test body))
      | None => (Some (ResTrap st 8,log),Leaf)
      end
    | IRFrame kinds body =>
      let '(x,a) := step body (with_slots st (init_frame_slots kinds)) log in
      (option_map (fun '(r,l) => (leave (st_slots st) r,l)) x, Local kinds a)
    | IRCall f args dst =>
      let '(kinds,body,src) := env f in
      let child := span compact args body src in
      let initial := mkState (st_mem st) (init_callee_regs_list args (st_regs st) 0)
                             (init_frame_slots kinds) (fun _ => false) in
      let '(x,a) := profile compact p fuel env child body initial log in
      (option_map (fun '(r,l) => (resume st dst src r,l)) x, Call f n child (status x) a)
    | _ => (if StageGuard.gate p st code then traced 1 env code st log else None,Leaf)
    end
  end.

Fixpoint visits a :=
  match a with
  | Empty => 0
  | Leaf => 1
  | Pair x y => 1 + visits x + visits y
  | Local _ body | Call _ _ _ _ body => 1 + visits body
  end.

Definition block n child how :=
  N.of_nat (A.enter n child) +
    match how with
    | Stopped => 0
    | Trapped => N.of_nat (A.leave n child)
    | Returned => N.of_nat (A.leave n child) + 2
    end.

Fixpoint words a :=
  match a with
  | Empty | Leaf => 0
  | Pair x y => words x + words y
  | Local _ body => words body
  | Call _ n child how body => words body + block n child how
  end.

Definition project (measure : path -> N) (x : observation) := (fst x, measure (snd x)).

Lemma join_work x next :
  project visits (join x next) =
  StageWork.chain (project visits x) (fun st log => project visits (next st log)).
Proof.
  destruct x as [[[[] log]|] a]; unfold project; cbn [join StageWork.chain visits fst snd];
    try unfold StageWork.charge; cbn [fst snd];
    try (now rewrite N.add_0_r).
  now destruct (next _ _).
Qed.

Lemma join_words x next :
  project words (join x next) =
  A.chain (project words x) (fun st log => project words (next st log)).
Proof.
  destruct x as [[[[] log]|] a]; unfold project; cbn [join A.chain words fst snd];
    try (now rewrite N.add_0_r).
  now destruct (next _ _).
Qed.

Lemma charged n child x : block n child (status x) = A.charge n child x.
Proof.
  unfold block,A.charge. destruct x as [[[] log]|]; cbn [status]; try reflexivity.
  now rewrite N.add_0_r.
Qed.

Theorem work compact p depth env n code st log :
  project visits (profile compact p depth env n code st log) =
  StageWork.meter p depth env code st log.
Proof.
  revert n code st log. induction depth as [|d ih]; intros n code st log; [reflexivity|].
  destruct code; cbn [profile StageWork.meter]; try reflexivity.
  - rewrite join_work, ih.
    destruct (StageWork.meter _ _ _ _ _ _) as [[[[] seen]|] cost]; try reflexivity.
    cbn [StageWork.chain]. now rewrite ih.
  - destruct (eval_expr _ _) as [v|]; [|reflexivity]. rewrite <- (ih n).
    destruct (profile _ _ _ _ _ _ _ _). unfold project,StageWork.charge. cbn [visits fst snd].
    now rewrite N.add_0_r.
  - destruct bound as [|k]; [reflexivity|]. destruct (eval_expr _ _) as [v|]; [|reflexivity].
    destruct (v =? 0); [reflexivity|]. rewrite join_work, ih.
    destruct (StageWork.meter _ _ _ _ _ _) as [[[[] seen]|] cost]; try reflexivity.
    cbn [StageWork.chain]. now rewrite ih.
  - rewrite <- (ih n). now destruct (profile _ _ _ _ _ _ _ _).
  - destruct (env callee) as [[ks body] src]. rewrite <- (ih (span compact arg_regs body src)).
    now destruct (profile _ _ _ _ _ _ _ _).
Qed.

Theorem transfers compact p depth env n code st log :
  project words (profile compact p depth env n code st log) =
  A.meter compact p depth env n code st log.
Proof.
  revert n code st log. induction depth as [|d ih]; intros n code st log; [reflexivity|].
  destruct code; cbn [profile A.meter]; try reflexivity.
  - rewrite join_words, ih.
    destruct (A.meter _ _ _ _ _ _ _ _) as [[[[] seen]|] cost]; try reflexivity.
    cbn [A.chain]. now rewrite ih.
  - destruct (eval_expr _ _) as [v|]; [|reflexivity]. rewrite <- ih.
    destruct (profile _ _ _ _ _ _ _ _). unfold project. cbn [words fst snd]. now rewrite N.add_0_r.
  - destruct bound as [|k]; [reflexivity|]. destruct (eval_expr _ _) as [v|]; [|reflexivity].
    destruct (v =? 0); [reflexivity|]. rewrite join_words, ih.
    destruct (A.meter _ _ _ _ _ _ _ _) as [[[[] seen]|] cost]; try reflexivity.
    cbn [A.chain]. now rewrite ih.
  - rewrite <- ih. now destruct (profile _ _ _ _ _ _ _ _).
  - destruct (env callee) as [[ks body] src]. rewrite <- ih.
    destruct (profile _ _ _ _ _ _ _ _). unfold project. cbn [words fst snd]. now rewrite charged.
Qed.

Theorem exact compact p depth env n code st log :
  fst (profile compact p depth env n code st log) = StageGuard.run p depth env code st log.
Proof.
  rewrite <- StageWork.exact, <- (work compact p depth env n). reflexivity.
Qed.

Local Open Scope nat_scope.

(* The immediate caller's overflow stays live while a local frame uses the
   cursor. A call reserves its save window followed by the child's overflow.
   Siblings reuse storage, including consecutive iterations. *)
Fixpoint peak a :=
  match a with
  | Empty | Leaf => 0
  | Pair x y => Nat.max (peak x) (peak y)
  | Local ks body => StageLayout.bytes ks + peak body
  | Call _ n child _ body => bill n child + peak body
  end.

Fixpoint shape n a : Prop :=
  match a with
  | Empty | Leaf => True
  | Pair x y => shape n x /\ shape n y
  | Local ks body => StageLayout.bytes ks mod 16 = 0 /\ shape n body
  | Call _ caller child _ body => caller = n /\ child <= 82 /\ shape child body
  end.

Definition fits n room (x : observation) := shape n (snd x) /\ peak (snd x) <= room.

Lemma joined n x next a b :
  fits n a x -> (forall st log, fits n b (next st log)) ->
  fits n (Nat.max a b) (join x next).
Proof.
  unfold fits. destruct x as [[[[] log]|] tree]; intros [valid size] later;
    cbn [join snd shape peak] in *; try solve [repeat split; auto; lia].
  specialize (later st log). destruct (next st log). cbn [shape peak snd] in *. intuition lia.
Qed.

Theorem storage compact p depth search env n code st log room :
  StageMachine.peak compact search env n code = Some room ->
  O.eligible compact search env code = true -> A.padded env search code = true ->
  fits n room (profile compact p depth env n code st log).
Proof.
  revert search n code st log room.
  induction depth as [|fuel ih]; intros [|k] n code st log room P E L;
    try discriminate; try solve [split; [exact I|apply Nat.le_0_l]].
  destruct code; cbn [StageMachine.peak] in P; cbn [O.eligible] in E; cbn [A.padded] in L;
    cbn [profile]; try solve [split; [exact I|apply Nat.le_0_l]].
  - destruct (StageMachine.peak _ _ _ _ code1) as [x|] eqn:X,
             (StageMachine.peak _ _ _ _ code2) as [y|] eqn:Y; try discriminate.
    injection P as <-. apply andb_true_iff in E,L.
    apply joined; [eapply ih; [exact X|apply E|apply L]|intros; eapply ih; [exact Y|apply E|apply L]].
  - destruct (StageMachine.peak _ _ _ _ code1) as [x|] eqn:X,
             (StageMachine.peak _ _ _ _ code2) as [y|] eqn:Y; try discriminate.
    injection P as <-. apply andb_true_iff in E,L.
    destruct (eval_expr _ _) as [v|]; [|split; [exact I|apply Nat.le_0_l]].
    pose proof (ih k n code1 st log x X (proj1 E) (proj1 L)) as left.
    pose proof (ih k n code2 st log y Y (proj2 E) (proj2 L)) as right.
    unfold fits in *. destruct (N.eqb v 0).
    + destruct (profile compact p fuel env n code2 st log) as [x2 t2].
      cbn [snd shape peak] in right |- *. destruct right. split; [now split|lia].
    + destruct (profile compact p fuel env n code1 st log) as [x1 t1].
      cbn [snd shape peak] in left |- *. destruct left. split; [now split|lia].
  - destruct bound as [|m]; [split; [exact I|apply Nat.le_0_l]|].
    destruct (eval_expr _ _) as [v|]; [|split; [exact I|apply Nat.le_0_l]].
    destruct (N.eqb v 0); [split; [exact I|apply Nat.le_0_l]|].
    rewrite <- (Nat.max_id room). apply joined.
    + eapply ih; eassumption.
    + intros. eapply ih with (search := S k); eassumption.
  - destruct (StageMachine.peak _ _ _ _ code) as [x|] eqn:X; [|discriminate].
    injection P as <-. apply andb_true_iff in L as [aligned rest]. apply Nat.eqb_eq in aligned.
    match goal with |- context [profile _ _ _ _ _ _ ?s _] =>
      pose proof (ih k n code s log x X E rest) as inner
    end.
    unfold fits in *. destruct (profile _ _ _ _ _ _ _ _). cbn [snd shape peak] in *. intuition lia.
  - destruct (env callee) as [[[|a ks] body] src]; [|discriminate].
    destruct (StageMachine.peak _ _ _ _ body) as [x|] eqn:X; [|discriminate]. injection P as <-.
    rewrite !andb_true_iff,!Nat.leb_le in E.
    match goal with |- context [profile _ _ _ _ ?m _ ?s _] =>
      pose proof (ih k m body s log x X (proj2 E) L) as inner
    end.
    unfold fits in *. destruct (profile _ _ _ _ _ _ _ _). cbn [snd shape peak] in *. intuition lia.
Qed.

Local Open Scope N_scope.

(* Each descendant starts above its ancestors, including saved words,
   tags, overflow and local spill bytes. The child's overflow cursor is
   distinct from the cursor available to its own nested calls. *)
Fixpoint placed compact n cold pos top a : Prop :=
  match a with
  | Empty | Leaf => True
  | Pair x y => placed compact n cold pos top x /\ placed compact n cold pos top y
  | Local ks body =>
      let next := pos + N.of_nat (StageLayout.bytes ks) in
      pos mod 16 = 0 /\ next <= top /\ next mod 16 = 0 /\
      placed compact n cold next top body
  | Call _ caller child _ body =>
      let next := pos + N.of_nat (bill caller child) in
      let child_base := A.cursor caller pos in
      StageArguments.region caller cold pos /\
      O.reserved caller child pos /\ A.transfers compact caller child pos /\
      next <= top /\ next mod 16 = 0 /\
      StageArguments.region child child_base next /\
      (forall q, W.touches pos (W.active caller ++ O.area caller child) q -> pos <= q < next) /\
      (forall s t f, O.represents caller child pos f s -> A.changes next s t ->
          W.intact pos (W.active caller) s t /\ O.represents caller child pos f t) /\
      placed compact child child_base next top body
  end.

Lemma aligned pos bytes :
  pos mod 16 = 0 -> (bytes mod 16 = 0)%nat -> (pos + N.of_nat bytes) mod 16 = 0.
Proof.
  intros cursor size. rewrite N.Div0.add_mod,cursor,N.add_0_l.
  change 16 with (N.of_nat 16). rewrite <- Nat2N.inj_mod, size. reflexivity.
Qed.

Lemma space n child pos endpos :
  A.C.stack <= pos -> pos mod 16 = 0 -> (child <= 82)%nat ->
  pos + N.of_nat (bill n child) <= endpos -> endpos <= A.C.top ->
  O.reserved n child pos.
Proof.
  unfold O.reserved,W.reserved,bill. intros. repeat split; lia.
Qed.

Theorem layout compact a n cold pos top :
  shape n a -> StageArguments.region n cold pos ->
  pos mod 16 = 0 -> pos + N.of_nat (peak a) <= top -> top <= A.C.top ->
  placed compact n cold pos top a.
Proof.
  revert n cold pos top. induction a as [| |x X y Y|ks a ih|op caller child how a ih];
    intros n cold pos top valid region align bound ceiling; cbn [placed shape peak] in *; try exact I.
  - destruct valid as [left right]. split; [eapply X|eapply Y]; eauto; lia.
  - destruct valid as [pad sub].
    pose proof (aligned _ _ align pad) as next.
    split; [assumption|]. split; [lia|]. split; [assumption|]. apply ih; try assumption; try lia.
    destruct region as [R before]. split; [exact R|lia].
  - destruct valid as [-> [eligible sub]].
    assert (base : A.C.stack <= pos).
    { destruct region as [[ [origin _] _] before]. lia. }
    pose proof (space n child pos top base align eligible ltac:(lia) ceiling) as R.
    assert (next : (pos + N.of_nat (bill n child)) mod 16 = 0).
    { apply aligned; [assumption|]. unfold bill,saved,overflow. rewrite <- Nat.mul_add_distr_l.
      rewrite Nat.mul_comm,Nat.Div0.mod_mul. reflexivity. }
    split; [assumption|]. split; [assumption|]. split; [now apply A.dispatch|].
    split; [lia|]. split; [exact next|]. split; [now apply A.descend|]. split.
    + intros q [r [member near]]. apply in_app_or in member as [hot|outside].
      * destruct (W.footprint _ _ _ (proj1 R) hot) as [_ [_ [lo hi]]]. unfold bill. lia.
      * destruct (O.footprint _ _ _ _ R outside) as [_ [_ [lo hi]]]. unfold bill. lia.
    + split; [intros; eapply A.suspended; eassumption|].
      apply ih; try assumption; [now apply A.descend|lia].
Qed.

Theorem root compact a n base room :
  shape n a -> (n <= 82)%nat -> (overflow n + peak a <= room)%nat ->
  A.C.stack <= base -> base mod 16 = 0 -> base + N.of_nat room <= A.C.top ->
  placed compact n base (base + N.of_nat (overflow n)) (base + N.of_nat room) a.
Proof.
  intros valid width bound low align high. apply layout; try assumption; try lia.
  - split; [|reflexivity]. apply space with (endpos := base + N.of_nat room); try assumption.
    unfold bill. change (saved 0) with 0%nat. lia.
  - apply aligned; [assumption|]. unfold overflow. rewrite Nat.mul_comm,Nat.Div0.mod_mul. reflexivity.
Qed.

End StagePath.
