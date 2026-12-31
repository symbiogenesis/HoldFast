(* SPDX-License-Identifier: Apache-2.0 *)
(* Charge [argument initialization](native_stage0_arguments.v#prefix)
   and [result writeback](native_stage0_destination.v#suffix) along the
   guarded execution. These are decoded block lengths, excluding body
   instructions, control transfers and any later ABI adaptation. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_frames
  native_stage0_layout native_stage0_bank native_stage0_machine native_stage0_realization
  native_stage0_window native_stage0_return native_stage0_overflow packet_steps
  native_stage0_arguments native_stage0_destination
  native_stage0_certificate native_stage0_delivery native_stage0_erasure.
Import ListNotations NativeStage0IR StageBank StageMachine StageTrace.
Local Open Scope nat_scope.

Module StageActivation.
Module O := StageOverflow.
Module W := StageWindow.
Module A := StageArguments.
Module D := StageDestination.
Module C := PacketSteps.C.

Section Nesting.
Context (compact : bool) (env : FuncEnv).

(* A node identifies the caller width, the callee width and the displacement
   of c2 above the root's own overflow. A loop releases each activation. *)
Inductive site : nat -> IRStmt -> nat -> nat -> nat -> Prop :=
| direct n f args dst body src : env f = ([],body,src) ->
    site n (IRCall f args dst) 0 n (span compact args body src)
| nested n f args dst body src delta caller child : env f = ([],body,src) ->
    site (span compact args body src) body delta caller child ->
    site n (IRCall f args dst) (bill n (span compact args body src) + delta) caller child
| frame n ks body delta caller child : site n body delta caller child ->
    site n (IRFrame ks body) (StageLayout.bytes ks + delta) caller child
| seq n a b (take_first : bool) delta caller child : site n (if take_first then a else b) delta caller child ->
    site n (IRSeq a b) delta caller child
| branch n test a b (take_first : bool) delta caller child : site n (if take_first then a else b) delta caller child ->
    site n (IRBranch test a b) delta caller child
| loop n k test body delta caller child : site n body delta caller child ->
    site n (IRLoop k test body) delta caller child.

Fixpoint padded search code :=
  match search with
  | O => false
  | S d =>
    match code with
    | IRSeq a b | IRBranch _ a b => padded d a && padded d b
    | IRLoop _ _ body => padded d body
    | IRFrame ks body => (StageLayout.bytes ks mod 16 =? 0) && padded d body
    | IRCall f _ _ => let '(_,body,_) := env f in padded d body
    | _ => true
    end
  end.

Theorem covered search n code limit delta caller child :
  peak compact search env n code = Some limit ->
  O.eligible compact search env code = true ->
  padded search code = true ->
  site n code delta caller child ->
  delta mod 16 = 0 /\ delta + bill caller child <= limit /\ child <= 82.
Proof.
  revert n code limit delta caller child.
  induction search as [|d ih]; intros n code limit delta caller child cost ready alignment hit;
    [discriminate|]. destruct hit;
    cbn [peak O.eligible padded] in cost,ready,alignment.
  - rewrite H in cost,ready. rewrite !andb_true_iff,!Nat.leb_le in ready.
    destruct (peak _ _ _ _ _); [|discriminate]. injection cost as <-. split; [reflexivity|lia].
  - rewrite H in cost,ready,alignment. rewrite !andb_true_iff,!Nat.leb_le in ready.
    destruct (peak _ _ _ _ _) as [extra|] eqn:E; [|discriminate]. injection cost as <-.
    destruct (ih _ _ _ _ _ _ E (proj2 ready) alignment hit) as [multiple [bound fits]].
    split; [|lia]. unfold bill,saved,overflow.
    replace (16 * Nat.min window n + 16 * (span compact args body src - window) + delta)
      with (delta + (Nat.min window n + (span compact args body src - window))*16) by lia.
    now rewrite Nat.Div0.mod_add.
  - apply andb_true_iff in alignment as [A B]. apply Nat.eqb_eq in A.
    destruct (peak _ _ _ _ _) as [extra|] eqn:E; [|discriminate]. injection cost as <-.
    destruct (ih _ _ _ _ _ _ E ready B hit) as [multiple [bound fits]].
    split; [now rewrite Nat.Div0.add_mod,A,multiple|lia].
  - destruct (peak _ _ _ _ a) eqn:A,(peak _ _ _ _ b) eqn:B; try discriminate.
    injection cost as <-. apply andb_true_iff in ready,alignment.
    destruct take_first.
    + pose proof (ih _ _ _ _ _ _ A (proj1 ready) (proj1 alignment) hit). lia.
    + pose proof (ih _ _ _ _ _ _ B (proj2 ready) (proj2 alignment) hit). lia.
  - destruct (peak _ _ _ _ a) eqn:A,(peak _ _ _ _ b) eqn:B; try discriminate.
    injection cost as <-. apply andb_true_iff in ready,alignment.
    destruct take_first.
    + pose proof (ih _ _ _ _ _ _ A (proj1 ready) (proj1 alignment) hit). lia.
    + pose proof (ih _ _ _ _ _ _ B (proj2 ready) (proj2 alignment) hit). lia.
  - exact (ih _ _ _ _ _ _ cost ready alignment hit).
Qed.

Theorem stack search n code limit delta caller child base :
  peak compact search env n code = Some limit ->
  O.eligible compact search env code = true ->
  padded search code = true -> site n code delta caller child ->
  (C.stack <= base /\ base mod 16 = 0 /\ base + N.of_nat (overflow n + limit) <= C.top)%N ->
  let pos := (base + N.of_nat (overflow n + delta))%N in
  O.reserved caller child pos /\
  forall q, W.touches pos (W.active caller ++ O.area caller child) q ->
    (base + N.of_nat (overflow n) <= pos <= q /\
     q < pos + N.of_nat (bill caller child) <= base + N.of_nat (overflow n + limit))%N.
Proof.
  intros budget valid pad hit [lo [align hi]] pos.
  destruct (covered _ _ _ _ _ _ _ budget valid pad hit) as [aligned [size width]].
  assert (A : O.reserved caller child pos).
  { unfold O.reserved,W.reserved,pos. unfold bill in size.
    repeat split; try lia.
    rewrite N.Div0.add_mod,align, N.add_0_l. change 16%N with (N.of_nat 16).
    rewrite <- Nat2N.inj_mod, Nat.Div0.add_mod,aligned.
    unfold overflow. rewrite Nat.mul_comm,Nat.Div0.mod_mul. reflexivity. }
  split; [assumption|]. intros q [r [member near]].
  apply in_app_or in member as [hot|cold].
  - destruct (W.footprint _ _ _ (proj1 A) hot) as [_ [_ [start end_slot]]].
    unfold pos in *; unfold bill in *. lia.
  - destruct (O.footprint _ _ _ _ A cold) as [_ [_ [start end_slot]]].
    unfold pos in *; unfold bill in *. lia.
Qed.

End Nesting.

Definition enter n child := Nat.min window n + (child-window) + Nat.min window child.
Definition leave n child := 2 * Nat.min window n + (child-window).

Lemma prefix compact n child caller args s : length (A.prefix compact n child caller args s) = enter n child.
Proof.
  unfold A.prefix,A.words,O.prefix,O.clean,W.select,W.table,W.active,O.area,enter.
  rewrite !length_app,!length_map,!length_seq. reflexivity.
Qed.

Lemma suffix compact n child src out b s dst :
  length (D.suffix compact n child src out b s dst) =
    leave n child + match out with Fault _ => 0 | _ => 2 end.
Proof.
  unfold D.suffix,O.suffix,O.clean,W.select,W.table,W.active,O.area,leave.
  rewrite !length_app,!length_map,!length_seq. destruct out; cbn [length O.select D.finish D.result]; lia.
Qed.

Local Open Scope N_scope.

Definition answer := option (StepRes * list event).
Definition charge n child (x : answer) := N.of_nat (enter n child) +
  match x with
  | None => 0
  | Some (r,_) => N.of_nat (leave n child) + match r with ResTrap _ _ => 0 | _ => 2 end
  end.

Theorem measured compact n child src out b s x log caller args dst :
  StageRealization.outcome compact [] child x (Some (out,b,log)) ->
  charge n child x =
    N.of_nat (length (A.prefix compact n child caller args s) +
              length (D.suffix compact n child src out b s dst)).
Proof.
  rewrite prefix,suffix,!Nat2N.inj_add.
  destruct x as [[[] l]|], out; cbn [StageRealization.outcome]; try tauto.
  all: intros [_ [_ match_exit]]; try contradiction; reflexivity.
Qed.

Definition chain (x : answer * N) (next : Stage0State -> list event -> answer * N) :=
  match x with
  | (Some (ResOk st,log), cost) =>
    let '(out,more) := next st log in (out, cost + more)
  | _ => x
  end.

Fixpoint meter compact p depth (env : FuncEnv) n code st log : answer * N :=
  match depth with
  | O => (None,0)
  | S fuel =>
    let step := meter compact p fuel env n in
    match code with
    | IRSeq a b => chain (step a st log) (step b)
    | IRBranch test yes no =>
      match eval_expr (st_regs st) test with
      | Some v => step (if v =? 0 then no else yes) st log
      | None => (Some (ResTrap st 7,log),0)
      end
    | IRLoop O _ _ => (Some (ResOk st,log),0)
    | IRLoop (S k) test body =>
      match eval_expr (st_regs st) test with
      | Some v => if v =? 0 then (Some (ResOk st,log),0)
                  else chain (step body st log) (step (IRLoop k test body))
      | None => (Some (ResTrap st 8,log),0)
      end
    | IRFrame kinds body =>
      let '(x,cost) := step body (with_slots st (init_frame_slots kinds)) log in
      (option_map (fun '(r,l) => (StageTrace.leave (st_slots st) r,l)) x,cost)
    | IRCall f args dst =>
      let '(kinds,body,src) := env f in
      let child := span compact args body src in
      let initial := mkState (st_mem st) (init_callee_regs_list args (st_regs st) 0)
                             (init_frame_slots kinds) (fun _ => false) in
      let '(x,cost) := meter compact p fuel env child body initial log in
      (option_map (fun '(r,l) => (resume st dst src r,l)) x, cost + charge n child x)
    | _ => (if StageGuard.gate p st code then traced 1 env code st log else None,0)
    end
  end.

Lemma chain_result x next :
  fst (chain x next) =
  match fst x with
  | Some (ResOk st,log) => fst (next st log)
  | stopped => stopped
  end.
Proof.
  destruct x as [[[[] log]|] cost]; try reflexivity. cbn [chain fst]. now destruct (next _ _).
Qed.

Theorem exact compact p depth env n code st log :
  fst (meter compact p depth env n code st log) = StageGuard.run p depth env code st log.
Proof.
  revert n code st log. induction depth as [|d IH]; intros n code st log; [reflexivity|].
  destruct code; cbn [meter StageGuard.run]; try reflexivity.
  - rewrite chain_result, IH. destruct (StageGuard.run _ _ _ _ _ _) as [[[] seen]|]; auto.
  - destruct (eval_expr _ _); [apply IH|reflexivity].
  - destruct bound as [|k]; [reflexivity|].
    destruct (eval_expr _ _) as [v|]; [|reflexivity]. destruct (v =? 0); [reflexivity|].
    rewrite chain_result, IH. destruct (StageGuard.run _ _ _ _ _ _) as [[[] seen]|]; auto.
  - rewrite <- (IH n). now destruct (meter _ _ _ _ _ _ _ _).
  - destruct (env callee) as [[ks body] src]. rewrite <- (IH (span compact arg_regs body src)).
    now destruct (meter _ _ _ _ _ _ _ _).
Qed.

Fixpoint limit compact search (env : FuncEnv) n code :=
  match search with
  | O => 0
  | S d =>
    let step := limit compact d env n in
    match code with
    | IRSeq a b => step a + step b
    | IRBranch _ a b => N.max (step a) (step b)
    | IRLoop count _ body => N.of_nat count * step body
    | IRFrame _ body => step body
    | IRCall f args _ =>
      let '(_,body,src) := env f in
      let child := span compact args body src in
      limit compact d env child body + N.of_nat (enter n child + leave n child) + 2
    | _ => 0
    end
  end.

Lemma chain_cost x next a b :
  snd x <= a -> (forall st log, snd (next st log) <= b) ->
  snd (chain x next) <= a+b.
Proof.
  destruct x as [[[[] log]|] cost]; intros H G; cbn [snd] in H; try (cbn [chain snd]; lia).
  cbn [chain]. specialize (G st log). destruct (next st log). cbn [snd] in *. lia.
Qed.

Theorem bound compact p depth search env n code st log :
  O.eligible compact search env code = true ->
  snd (meter compact p depth env n code st log) <= limit compact search env n code.
Proof.
  revert search n code st log.
  induction depth as [|d ih]; intros [|k] n code st log E; try discriminate; try apply N.le_0_l.
  destruct code; cbn [O.eligible] in E; cbn [meter limit]; try apply N.le_0_l; try discriminate.
  - apply andb_true_iff in E as [left right]. apply chain_cost; [now apply ih|intros; now apply ih].
  - apply andb_true_iff in E as [left right]. destruct (eval_expr _ _) as [v|]; [|apply N.le_0_l].
    destruct (v =? 0).
    + eapply N.le_trans; [apply ih; exact right|apply N.le_max_r].
    + eapply N.le_trans; [apply ih; exact left|apply N.le_max_l].
  - destruct bound as [|m]; [apply N.le_0_l|].
    destruct (eval_expr _ _) as [v|]; [|apply N.le_0_l]. destruct (v =? 0); [apply N.le_0_l|].
    rewrite Nat2N.inj_succ,N.mul_succ_l,N.add_comm. apply chain_cost; [now apply ih|].
    intros. exact (ih (S k) n (IRLoop m cond code) _ _ E).
  - match goal with |- context [meter _ _ _ _ _ _ ?s _] =>
      pose proof (ih _ n _ s log E) as H
    end.
    now destruct (meter _ _ _ _ _ _ _ _).
  - destruct (env callee) as [[[|a ks] body] src]; [|discriminate].
    apply andb_true_iff in E as [_ child].
    match goal with |- context [meter _ _ _ _ ?m _ ?s _] =>
      pose proof (ih _ m _ s log child) as H
    end.
    destruct (meter _ _ _ _ _ _ _ _) as [[[[] l]|] cost]; cbn [snd] in *;
      unfold charge; rewrite Nat2N.inj_add; lia.
Qed.

(* A nested transfer may change a subset of the reservations at or
   above its own cursor. The relation allows arbitrary sequences of
   such blocks and does not constrain register contents. *)
Inductive changes (floor : N) : PacketSteps.Machine -> PacketSteps.Machine -> Prop :=
| keep s : changes floor s s
| next s t u pos rs : floor <= pos -> W.outside pos rs s t ->
    changes floor t u -> changes floor s u.

Theorem below floor s t q :
  changes floor s t -> q < floor -> W.unchanged s t q.
Proof.
  induction 1; intros low; [now split|].
  destruct (IHchanges low) as [bytes tags]. unfold W.unchanged. rewrite bytes,tags.
  apply H0. intros [r [_ range]]. unfold W.slot in range. lia.
Qed.

Theorem suspended n child pos s t f :
  O.reserved n child pos -> O.represents n child pos f s ->
  changes (pos + N.of_nat (bill n child)) s t ->
  W.intact pos (W.active n) s t /\ O.represents n child pos f t.
Proof.
  intros R represented steps. split.
  - intros q [r [hit near]]. apply (below _ _ _ _ steps).
    destruct (W.footprint _ _ _ (proj1 R) hit) as [_ [_ [_ last]]].
    unfold bill. lia.
  - intros i range. destruct (represented _ range) as [stored ok]. split; [|assumption].
    apply (W.keep _ _ _ _ stored). intros q near. apply (below _ _ _ _ steps).
    destruct (O.footprint _ _ _ _ R (O.location n _ _ range)) as [_ [_ [_ last]]].
    unfold bill. lia.
Qed.

Definition cursor n pos := pos + N.of_nat (saved n).

Lemma relocated n child pos f t :
  O.represents n child pos f t <-> O.represents 0 child (cursor n pos) f t.
Proof.
  unfold O.represents. assert (addr : forall i, W.slot pos (O.row n i) = W.slot (cursor n pos) (O.row 0 i)).
  { intro i. unfold W.slot,W.offset,O.row,O.first,cursor,saved. change (Nat.min window 0) with 0%nat.
    lia. }
  split; intros data i range; [rewrite <- addr|rewrite addr]; exact (data _ range).
Qed.

Theorem descend n child pos :
  O.reserved n child pos ->
  A.region child (cursor n pos) (pos + N.of_nat (bill n child)).
Proof.
  intros [[lo [align hi]] [width enough]]. unfold A.region,O.reserved,W.reserved,cursor,bill.
  change (saved 0) with 0%nat. repeat split; try lia.
  rewrite N.Div0.add_mod,align,N.add_0_l. change 16 with (N.of_nat 16).
  rewrite <- Nat2N.inj_mod. unfold saved. rewrite Nat.mul_comm,Nat.Div0.mod_mul. reflexivity.
Qed.

Lemma preserved n child cold pos f s t :
  A.region n cold pos -> O.reserved n child pos -> A.image n cold pos f s ->
  changes (cursor n pos) s t -> A.image n cold pos f t.
Proof.
  intros [R order] [start _] [overflow_data saves] steps. split.
  - intros i range. destruct (overflow_data i range) as [stored ok]. split; [|exact ok].
    apply (W.keep _ _ _ _ stored). intros q near. apply (below _ _ _ _ steps).
    destruct (O.footprint _ _ _ _ R (O.location 0 _ _ range)) as [_ [_ [_ last]]].
    change (saved 0) with 0%nat in last. unfold cursor. lia.
  - intros r hit. destruct (saves _ hit) as [stored ok]. split; [|exact ok].
    apply (W.keep _ _ _ _ stored). intros q near. apply (below _ _ _ _ steps).
    destruct (W.footprint _ _ _ start hit) as [_ [_ [_ last]]]. unfold cursor. lia.
Qed.

(* The call body may write its entire overflow area, then needs to supply
   its represented exit and restore both cursors. The frame property above
   derives preservation of the saves and the caller's lower overflow. *)
Definition transfers compact n child pos := forall cold ks a b args src dst s,
  A.region n cold pos -> StageRealization.same compact ks n a b ->
  D.represented n cold (regs b) s ->
  PacketSteps.pc s = PacketSteps.F.base -> PacketSteps.stopped s = false -> A.cursors cold pos s ->
  (length args <= window)%nat -> (arguments compact args <= n)%nat ->
  (place compact src < child)%nat -> (place compact dst < n)%nat ->
  let callee := O.callee compact n child b args in
  exists t, PacketBlock.ran (A.prefix compact n child b args s) s t /\
    D.represented child (cursor n pos) (regs callee) t /\
    StageRealization.same compact [] child
      (mkState (st_mem a) (init_callee_regs_list args (st_regs a) 0)
        (init_frame_slots []) (fun _ => false)) callee /\
    forall u out final log x,
      changes (cursor n pos) t u ->
      PacketSteps.pc u = PacketSteps.F.base -> PacketSteps.stopped u = false -> A.cursors cold pos u ->
      O.fits n child pos out final u ->
      StageRealization.outcome compact [] child x (Some (out,final,log)) ->
      exists v y, PacketBlock.ran (D.suffix compact n child src out final s dst) u v /\
        W.erased pos (O.area n child ++ W.active n) v /\
        StageRealization.outcome compact ks n (option_map (fun '(r,l) => (resume a dst src r,l)) x)
          (Some y) /\ D.represented n cold (D.file_of y) v /\
        charge n child x = N.of_nat (length (A.prefix compact n child b args s) +
          length (D.suffix compact n child src out final s dst)).

Theorem dispatch compact n child pos : O.reserved n child pos -> transfers compact n child pos.
Proof.
  intros R cold ks a b args src dst s region initial [hardware area] start live state
    short granted src_ok dst_ok callee.
  destruct (A.prologue compact ks n child pos cold a b args s region R live state
    initial hardware area short granted) as [t [ran [_ [_ [data [_ [active [overflowed same]]]]]]]].
  exists t. split; [exact (PacketBlock.from_words _ _ _ ran [] start)|].
  split; [split; [exact active|exact (proj1 (relocated n child pos _ t) overflowed)]|].
  split; [exact same|].
  intros u out final log x changed pc ready ptrs fit outcome.
  destruct (D.epilogue compact ks n child pos cold a b s src out final dst u region R initial hardware
    (preserved _ _ _ _ _ _ _ region R data changed) ready ptrs fit src_ok dst_ok)
    as [v [returning [_ [zero [_ exit_ok]]]]].
  destruct (exit_ok log x outcome) as [y [resumed stored]].
  exists v,y. split; [exact (PacketBlock.from_words _ _ _ returning [] pc)|]. split; [exact zero|]. split; [exact resumed|].
  split; [exact stored|]. exact (measured _ _ _ _ _ _ _ _ _ _ _ _ outcome).
Qed.

Definition cost_at compact search env code :=
  let compiled := StageDelivery.output env code in
  limit compact search (StageDelivery.target env) (count compact compiled) compiled.

Definition cost compact := cost_at compact 256.

Definition report env (rows : list (string * IRStmt)) :=
  map (fun '(name,code) => (name,(cost false env code,cost true env code))) rows.

Definition checks search env code :=
  O.eligible false search env code && O.eligible true search env code && padded env search code.

Definition certified env code :=
  checks 256 (StageDelivery.target env) (StageDelivery.output env code).

Definition accounted_at compact search env d code p st n room original :=
  let target := StageDelivery.target env in
  let compiled := StageDelivery.output env code in
  let observed := meter compact p d target n compiled st [] in
  fst observed = original /\
  StageRealization.outcome compact [] n (fst observed)
    (StageCertificate.execute compact env d p code st n room) /\
  snd observed <= cost_at compact search env code /\
  forall base, (C.stack <= base /\ base mod 16 = 0 /\ base + N.of_nat room <= C.top) ->
  forall delta caller child, site compact target n compiled delta caller child ->
    let pos := base + N.of_nat (overflow n + delta) in
    O.reserved caller child pos /\ transfers compact caller child pos /\
    A.region child (cursor caller pos) (pos + N.of_nat (bill caller child)) /\
    forall q, W.touches pos (W.active caller ++ O.area caller child) q ->
      base + N.of_nat (overflow n) <= pos <= q /\
      q < pos + N.of_nat (bill caller child) <= base + N.of_nat room.

Definition accounted compact := accounted_at compact 256.
Local Opaque StageDelivery.output StageDelivery.target peak.
Local Open Scope nat_scope.

Lemma unpack n (cost : option nat) s room :
  option_map (fun k => (n, overflow n + k)) cost = Some (s,room) ->
  exists k, cost = Some k /\ s = n /\ room = overflow n + k.
Proof. destruct cost; [|discriminate]. injection 1 as <- <-. eauto. Qed.

Lemma selected compact search env code :
  checks search env code = true ->
  O.eligible compact search env code = true /\ padded env search code = true.
Proof. unfold checks. rewrite !andb_true_iff. destruct compact; tauto. Qed.

Lemma generic compact search env d code p st n room :
  StageDelivery.check env d code = true ->
  checks search (StageDelivery.target env) (StageDelivery.output env code) = true ->
  (let output := StageDelivery.output env code in
   let width := count compact output in
   option_map (fun k => (width, overflow width + k))
     (peak compact search (StageDelivery.target env) width output)) = Some (n,room) ->
  StageRealization.outcome compact [] n (StageGuard.run p d env code st [])
    (StageCertificate.execute compact env d p code st n room) ->
  accounted_at compact search env d code p st n room (StageGuard.run p d env code st []).
Proof.
  intros valid checked plan run.
  destruct (selected compact search (StageDelivery.target env) (StageDelivery.output env code) checked)
    as [ok pad].
  destruct (unpack _ _ _ _ plan) as [size [budget [-> ->]]].
  unfold accounted_at. cbn zeta. rewrite exact, <- (StageDelivery.execution _ _ _ _ _ valid).
  split; [reflexivity|]. split; [assumption|]. split; [unfold cost_at; now apply bound|].
  intros base fits delta caller child hit.
  destruct (stack _ _ _ _ _ _ _ _ _ _ budget ok pad hit fits) as [reserve touches].
  split; [exact reserve|]. split; [now apply dispatch|]. split; [now apply descend|exact touches].
Qed.

Local Opaque checks O.eligible padded accounted_at.
Theorem execution compact env d code p st n room :
  StageDelivery.check env d code = true -> certified env code = true ->
  StageCertificate.plan compact env code = Some (n,room) ->
  accounted compact env d code p st n room (StageGuard.run p d env code st []).
Proof.
  intros valid checked plan.
  pose proof (StageCertificate.execution compact env d p code st n room room valid plan (Nat.le_refl _)) as run.
  unfold certified in checked. unfold StageCertificate.plan in plan. unfold accounted.
  exact (generic compact 256 env d code p st n room valid checked plan run).
Qed.

Theorem coverage env d rows name code p st :
  forallb (fun row => StageDelivery.check env d (snd row)) rows = true ->
  Forall (fun row => snd row <> None) (StageCertificate.report env rows) ->
  forallb (fun row => certified env (snd row)) rows = true ->
  find (fun row => String.eqb (fst row) name) rows = Some (name,code) ->
  exists n x m y,
    In (name,Some ((n,x),(m,y))) (StageCertificate.report env rows) /\
    In (name,(cost false env code,cost true env code)) (report env rows) /\
    let original := StageGuard.run p d env code st [] in
    accounted false env d code p st n x original /\
    accounted true env d code p st m y original.
Proof.
  intros checks register_rows selected found.
  destruct (StageCertificate.row _ _ _ _ _ register_rows found) as [n [x [m [y [member [_ [_ [A B]]]]]]]].
  apply find_some in found as [hit _]. rewrite forallb_forall in checks,selected.
  exists n,x,m,y. split; [exact member|]. split.
  - unfold report. now apply in_map_iff; exists (name,code).
  - split; eapply execution; [exact (checks _ hit)|exact (selected _ hit)|exact A|
      exact (checks _ hit)|exact (selected _ hit)|exact B].
Qed.

Example controls :
  let c := mkCapVal true 1 1 1 true true in
  let st := mkState (fun _ => 0%N) (fun _ => VCap c) (init_frame_slots []) (fun _ => false) in
  let env : FuncEnv := fun f =>
    ([],match f with
    | 0 => IRValAssign 81 (EConst 3)
    | 1 => IRFailExit 7
    | 2 => IRRead 81 0 (EConst 1)
    | 3 => IRWrite 0 (EConst 0) (EConst 1)
    | _ => IRNop
    end,81) in
  let one f := IRCall f [0] 0 in
  let run compact f := snd (meter compact (fun _ _ => false) 4 env 24 (one f) st []) in
  run false 0 = 214%N /\ run true 0 = 142%N /\
  run true 1 = 142%N /\ run true 2 = 140%N /\ run true 3 = 70%N /\
  limit true 4 env 24 (IRLoop 3 (EConst 1) (one 2)) = 426%N /\
  snd (meter true (fun _ _ => true) 8 env 24 (IRLoop 3 (EConst 1) (one 2)) st []) = 140%N /\
  padded env 4 (IRFrame [SlotInt] (one 1)) = false /\
  padded env 4 (IRFrame [SlotInt;SlotInt] (one 1)) = true.
Proof. vm_compute. repeat split. Qed.

End StageActivation.
