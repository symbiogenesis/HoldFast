(* SPDX-License-Identifier: Apache-2.0 *)
(* Transfer the [ordered semantics](native_stage0_trace.v#traced) from
   logical slots to [aligned spill locations](native_stage0_layout.v#position).
   Padding is private. No equality of inaccessible cells is required. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard
  native_stage0_layout native_stage0_frames.
Import NativeStage0IR StageTrace StageLayout ListNotations.
Local Open Scope nat_scope.

Module StageStack.

Definition bank := nat -> (SlotKind * IRVal).
Definition contents ks (left right : bank) :=
  forall i k, nth_error ks i = Some k -> left i = right (position ks k i).

Lemma init ks : contents ks (init_frame_slots ks) (init_frame_slots (cells ks)).
Proof.
  intros i k H. pose proof (storage _ _ _ H) as G. unfold init_frame_slots.
  now rewrite (nth_error_nth _ _ _ H), (nth_error_nth _ _ _ G).
Qed.

Lemma spill ks left right i k v :
  contents ks left right -> nth_error ks i = Some k ->
  contents ks (upd_slot left i k v) (upd_slot right (position ks k i) k v).
Proof.
  intros agree ok j h valid. unfold upd_slot.
  destruct (Nat.eq_dec j i) as [->|D].
  - rewrite ok in valid. injection valid as <-. now rewrite !Nat.eqb_refl.
  - pose proof (separate _ _ _ _ _ valid ok D) as apart.
    assert (N : position ks h j <> position ks k i).
    { destruct k,h; cbn [width] in apart; lia. }
    rewrite (proj2 (Nat.eqb_neq _ _) N), (proj2 (Nat.eqb_neq _ _) D). now apply agree.
Qed.

(* Check both arms, even in a zero-trip loop. Static call resolution
   and validation descend into the callee with its own slot environment. *)
Fixpoint ready search (env : FuncEnv) ks code :=
  match search with
  | 0 => false
  | S n =>
    let child := ready n env in
    match code with
    | IRSeq a b | IRBranch _ a b => child ks a && child ks b
    | IRFrame slots body => child slots body
    | IRLoop _ _ body => child ks body
    | IRCall f _ _ =>
      match env f with ([],body,_) => child [] body | _ => false end
    | _ => wf_purecap_frame ks code
    end
  end.

Definition aligned ks a b :=
  st_mem a = st_mem b /\ st_regs a = st_regs b /\ st_loans a = st_loans b /\
  contents ks (st_slots a) (st_slots b).

Definition result ks (x y : option (StepRes * list event)) :=
  match x, y with
  | Some (a,l), Some (b,r) =>
    l = r /\ match a,b with
    | ResOk s, ResOk t => aligned ks s t
    | ResErrExit s i, ResErrExit t j | ResTrap s i, ResTrap t j => i = j /\ aligned ks s t
    | _, _ => False
    end
  | None, None => True
  | _, _ => False
  end.

Lemma restore ks x y slots :
  result ks x y ->
  option_map (fun '(r,log) => (leave slots r,log)) x =
  option_map (fun '(r,log) => (leave slots r,log)) y.
Proof.
  destruct x as [[[] l]|], y as [[[] r]|]; cbn [result]; try contradiction; try tauto; try reflexivity.
  all: intros [-> H]; try destruct H as [-> H]; unfold aligned in H;
    destruct H as [M [R [L _]]]; cbn [option_map leave]; unfold with_slots; now rewrite M,R,L.
Qed.

Lemma caller ks a b dst src x y :
  aligned ks a b -> result [] x y ->
  result ks (option_map (fun '(r,log) => (resume a dst src r,log)) x)
            (option_map (fun '(r,log) => (resume b dst src r,log)) y).
Proof.
  intros [mem [regs [loans slots]]].
  destruct x as [[[] l]|], y as [[[] r]|]; cbn [result]; try contradiction; try tauto.
  all: intros [-> H]; try destruct H as [-> H]; unfold aligned in H;
    destruct H as [M [R [L _]]]; cbn [option_map resume result]; unfold aligned;
    cbn [st_mem st_regs st_slots st_loans]; rewrite M, ?R, regs, loans; repeat split; assumption.
Qed.

Theorem simulation env depth search ks code a b log :
  ready search env ks code = true -> aligned ks a b ->
  result ks (traced depth env code a log)
            (traced depth (link env) (lower ks code) b log).
Proof.
  revert search ks code a b log.
  induction depth as [|n IH]; intros [|d] ks code a b log ok eq; try discriminate; try exact I.
  destruct a as [m regs left loans], b as [m' regs' right loans'].
  unfold aligned in eq. cbn [st_mem st_regs st_slots st_loans] in eq.
  destruct eq as [<- [<- [<- slots]]].
  destruct code; cbn [ready wf_purecap_frame] in ok;
    cbn [lower traced eval_stage0 st_mem st_regs st_slots st_loans].
  all: try solve [
    repeat match goal with
    | |- context [eval_expr ?rs ?e] => destruct (eval_expr rs e) eqn:?
    | rs : nat -> IRVal |- _ => match goal with |- context [rs ?i] => destruct (rs i) end
    | |- context [eval_cap_op ?op ?c] => destruct (eval_cap_op op c)
    | |- context [(_ && _)%bool] => destruct (_ && _)%bool
    end;
    cbn [option_map leaf result aligned st_mem st_regs st_slots st_loans];
    unfold aligned; cbn [st_mem st_regs st_slots st_loans]; repeat split; assumption].
  1-4: apply slot in ok; rewrite <- (slots _ _ ok);
    destruct (left _) as [[] []];
    try match goal with rs : nat -> IRVal |- _ => match goal with |- context [rs ?r] => destruct (rs r) end end;
    cbn [option_map leaf result]; unfold aligned;
    cbn [st_mem st_regs st_slots st_loans]; repeat split; try assumption; now apply spill.
  - apply andb_true_iff in ok as [A B].
    match goal with
    | |- context [traced n env code1 ?s log] =>
      pose proof (IH d ks code1 s (with_slots s right) log A ltac:(repeat split; exact slots)) as H
    end.
    unfold with_slots in H. cbn [st_mem st_regs st_loans] in H.
    destruct (traced n env code1 _ log) as [[[] l]|],
      (traced n (link env) (lower ks code1) _ log) as [[[] r]|];
      cbn [result] in H; try contradiction; try tauto; try exact H.
    destruct H as [-> next]. eapply IH; eassumption.
  - apply andb_true_iff in ok as [A B]. destruct (eval_expr regs cond) as [v|].
    + destruct (N.eqb v 0); eapply IH; [exact B|repeat split; assumption|exact A|repeat split; assumption].
    + repeat split; exact slots.
  - destruct bound as [|bound]; [repeat split; exact slots|].
    destruct (eval_expr regs cond) as [v|]; [|repeat split; exact slots].
    destruct (N.eqb v 0); [repeat split; exact slots|].
    match goal with
    | |- context [traced n env code ?s log] =>
      pose proof (IH d ks code s (with_slots s right) log ok ltac:(repeat split; exact slots)) as H
    end.
    unfold with_slots in H. cbn [st_mem st_regs st_loans] in H.
    destruct (traced n env code _ log) as [[[] l]|],
      (traced n (link env) (lower ks code) _ log) as [[[] r]|];
      cbn [result] in H; try contradiction; try tauto; try exact H.
    destruct H as [-> next]. eapply (IH (S d) ks (IRLoop bound cond code)); eassumption.
  - match goal with
    | |- context [traced n env code ?s log] =>
      pose proof (IH d slot_kinds code s (with_slots s (init_frame_slots (cells slot_kinds))) log ok
        ltac:(repeat split; apply init)) as H
    end.
    unfold with_slots in *. cbn [st_mem st_regs st_loans] in *.
    destruct (traced n env code _ log) as [[[] l]|],
      (traced n (link env) (lower slot_kinds code) _ log) as [[[] r]|];
      cbn [result] in H; try contradiction; try tauto; try exact H.
    all: destruct H as [-> H]; try destruct H as [-> H]; unfold aligned in H;
      destruct H as [M [R [L _]]]; repeat split; assumption.
  - unfold link at 1. destruct (env callee) as [[[|k tail] body] src]; [|discriminate].
    apply caller; [repeat split; exact slots|]. apply (IH d); [exact ok|].
    repeat split; apply init.
Qed.

Theorem guarded p env depth search ks body st :
  ready search env ks body = true ->
  StageGuard.run p depth env (IRFrame ks body) st [] =
  StageGuard.run p depth (link env) (lower [] (IRFrame ks body)) st [].
Proof.
  intro H. rewrite !StageGuard.simulation by reflexivity. f_equal.
  destruct depth as [|n]; [reflexivity|]. cbn [traced lower].
  apply (restore ks), (simulation _ _ search); [exact H|repeat split; apply init].
Qed.

(* A scalar, two capabilities and a second scalar are intentionally
   interleaved. An incorrect scalar substitution and an alias in a
   capability reload are observable even when the cursors coincide. *)
Example controls :
  let ks := [SlotInt;SlotCap;SlotCap;SlotInt] in
  let env : FuncEnv := fun _ => ([], IRUnknownOp 0, 0) in
  let c := mkCapVal true 2 5 2 true true in
  let d := mkCapVal true 2 1 2 true false in
  let st := mkState (fun _ => 0%N) (fun r => if r =? 0 then VCap c else VCap d)
          (init_frame_slots []) (fun _ => false) in
  let probe kinds a b i := IRFrame kinds (IRSeq (IRSpillCap a 0)
      (IRSeq (IRSpillCap b 1) (IRReloadCap 2 i))) in
  let read code := option_map (fun r => st_regs (res_state r) 2) (eval_stage0 8 env code st) in
  reserve ks = 48 /\
  map (fun '(i,k) => offset ks k i) [(0,SlotInt);(1,SlotCap);(2,SlotCap);(3,SlotInt)] = [32;0;16;40] /\
  lower [] (probe ks 1 2 1) = probe (cells ks) 0 2 0 /\
  read (lower [] (probe ks 1 2 1)) = Some (VCap c) /\
  read (probe (cells ks) 0 2 2) = Some (VCap d) /\
  ready 8 env [] (probe ks 0 2 1) = false /\
  ready 8 env [] (IRLoop 0 (EConst 0) (IRSpillInt 0 0)) = false /\
  ready 8 env [] (IRBranch (EConst 1) IRNop (IRCall 1 [] 1)) = false /\
  StageFrames.peak env reserve 8 (IRFrame ks (IRFrame [SlotInt] IRNop)) = Some 64.
Proof. vm_compute. repeat split. Qed.

End StageStack.
