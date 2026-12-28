(* SPDX-License-Identifier: Apache-2.0 *)
(* Build a [guarded entry](native_stage0_guard.v#execute) from the
   caller's [last writes](packet_entry_bridge.v#last_write). *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_authority native_stage0_guard.
Import NativeStage0IR StageTrace StageAuthority StageGuard ListNotations.
Local Open Scope nat_scope.

Module StageEntry.

Definition roots (args : list IRVal) :=
  flat_map (fun v => match v with VCap c => [c] | _ => [] end) args.

Definition loaded origin history i :=
  match B.last_write history (address origin i) with Some v => v | None => 0%N end.

Definition initialized origin history i :=
  let a := address origin i in
  in_range a && match B.last_write history a with
                | Some v => (v <? 256)%N
                | None => false
                end.

Definition check origin history args :=
  forallb (fun c =>
    negb (cap_tag c) ||
    forallb (initialized origin history) (seq (cap_base c) (cap_length c))) (roots args).

(* Outstanding caller loans protect byte intervals in arena coordinates,
   independently of the register or slice through which a store is made. *)
Definition held (ranges : list (nat * nat)) i :=
  existsb (fun '(base, len) => (base <=? i) && (i <? base + len)) ranges.

Definition initial origin history args ranges slots :=
  mkState (loaded origin history) (fun i => nth i args (VInt 0)) slots (held ranges).

Lemma arguments args i :
  val_bounded_by_roots (roots args) (nth i args (VInt 0)).
Proof.
  destruct (nth i args (VInt 0)) as [n|c] eqn:E; [exact I|].
  intro tag. exists c. split; [|apply cap_authority_leq_refl].
  apply in_flat_map. exists (VCap c). split; [|now left].
  destruct (Nat.lt_ge_cases i (length args)) as [inside|outside].
  - rewrite <- E. apply nth_In. exact inside.
  - rewrite nth_overflow in E by lia. discriminate.
Qed.

Theorem initialized_roots origin history args :
  check origin history args = true ->
  represents (roots args) origin history (loaded origin history).
Proof.
  intros valid i access.
  unfold check in valid. rewrite forallb_forall in valid.
  assert (ok : initialized origin history i = true).
  { destruct access as [[c [member [tag [_ bounds]]]]|[c [member [tag [_ bounds]]]]];
      specialize (valid c member); rewrite tag in valid; cbn [negb orb] in valid;
      rewrite forallb_forall in valid; apply valid; now apply in_seq. }
  unfold initialized, loaded in *. apply andb_true_iff in ok as [_ byte].
  destruct (B.last_write _ _); [split; [reflexivity|now apply N.ltb_lt]|discriminate].
Qed.

Lemma guarded origin owner loans e :
  permits (byte_policy origin owner loans) e = true <-> allowed origin owner loans e.
Proof.
  destruct e; cbn [permits allowed byte_policy]; unfold address, in_range, byte_policy.
  - rewrite andb_true_r. reflexivity.
  - rewrite !andb_true_iff, (N.ltb_lt value 256), negb_true_iff. reflexivity.
Qed.

Theorem correspondence origin owner depth env code st r seen :
  execute origin owner depth env code st = Some (r, seen) <->
  traced depth env code st [] = Some (r, seen) /\
  Forall (allowed origin owner (st_loans st)) seen.
Proof.
  unfold execute. rewrite exact_run, !Forall_forall.
  split; intros [run ok]; split; auto; intros e member; apply guarded; auto.
Qed.

Lemma loan_frame origin ranges history seen after i :
  record origin (fun a => a) (held ranges) history seen = Some after ->
  held ranges i = true ->
  B.last_write after (address origin i) = B.last_write history (address origin i).
Proof.
  revert after. induction seen as [|e rest IH]; intros after H live.
  - injection H as <-. reflexivity.
  - cbn [record] in H.
    destruct (record _ _ _ _ rest) as [mid|] eqn:E; [|discriminate].
    specialize (IH mid eq_refl live). destruct e as [a v|a v].
    + destruct (B.last_write mid (address origin a)); [|discriminate].
      destruct (_ && _)%bool; [now injection H as <-|discriminate].
    + destruct (_ && _)%bool eqn:test; [|discriminate].
      apply andb_true_iff in test as [_ free]. apply negb_true_iff in free.
      assert (different : a <> i) by congruence.
      injection H as <-. cbn [B.last_write].
      rewrite (proj2 (N.eqb_neq (address origin a) (address origin i)) ltac:(unfold address; lia)).
      exact IH.
Qed.

Definition invoke origin history args ranges slots depth env code :=
  if check origin history args && framed code
  then execute origin (fun a => a) depth env code (initial origin history args ranges slots)
  else None.

Theorem publication origin history args ranges slots depth env code r seen :
  invoke origin history args ranges slots depth env code = Some (r, seen) ->
  let st := initial origin history args ranges slots in
  let final := res_state r in
  eval_stage0 depth env code st = Some r /\
  st_slots final = slots /\ st_loans final = held ranges /\
  (forall i, val_bounded_by_roots (roots args) (st_regs final i)) /\
  Forall (licensed (roots args)) seen /\
  exists after,
    record origin (fun a => a) (held ranges) history seen = Some after /\
    represents (roots args) origin after (st_mem final) /\
    preserved (roots args) origin history after /\
    forall base len i, In (base, len) ranges -> base <= i < base + len ->
      B.last_write after (address origin i) = B.last_write history (address origin i).
Proof.
  unfold invoke. destruct (_ && _)%bool eqn:ok; [|discriminate].
  apply andb_true_iff in ok as [init frame].
  intro E. set (st := initial origin history args ranges slots) in *. apply correspondence in E as [run policy].
  assert (bounded : forall i, val_bounded_by_roots (roots args) (st_regs st i)) by apply arguments.
  destruct (frame_trace _ _ _ _ _ _ _ frame bounded run) as [S [L [caps rights]]].
  pose proof (initialized_roots _ _ _ init) as memory.
  destruct (proj1 (checked_execution _ _ _ _ _ _ _ _ _ _ frame bounded memory run) policy)
    as [after [log [bytes outside]]].
  split; [exact (outcome _ _ _ _ _ _ _ run)|].
  split; [exact S|]. split; [exact L|]. split; [exact caps|]. split; [exact rights|].
  exists after. split; [exact log|]. split; [exact bytes|]. split; [exact outside|].
  intros base len i member bounds. eapply loan_frame; [exact log|].
  unfold held. apply existsb_exists. exists (base, len). split; [exact member|].
  apply andb_true_iff. split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia.
Qed.

(* A caller places two initialized spans next to one another. The input
   and optionally the destination have active loans. Caller slots
   deliberately contain a capability outside these spans. *)
Definition sample env code (dst src : list N) off count (block : bool) :=
  let bytes := dst ++ src in
  let p := length dst in
  let extent := length bytes in
  let span b n wr := VCap (mkCapVal true b n b true wr) in
  let args := [span 0 p true; span p (length src) false; VInt off; VInt count] in
  let ranges := (p, length src) :: (if block then [(0,p)] else []) in
  let slots := fun _ : nat => (SlotCap, span extent 1 true) in
  let places := seq 0 extent in
  let history := map (fun i => (address 4096 i, Some (nth i bytes 0%N))) places in
  match invoke 4096%N history args ranges slots 48 env code with
  | Some (r, log) =>
    let status := match r with
                  | ResOk _ => (0, 0%N)
                  | ResErrExit _ n => (1, n)
                  | ResTrap _ n => (2, n)
                  end in
    match record 4096 (fun a => a) (held ranges) history log with
    | Some after =>
      Some (status, length log, map (fun i => B.last_write after (address 4096 i)) places)
    | _ => None
    end
  | None => None
  end.

Example entry_controls :
  let args := [VCap (mkCapVal true 1 2 1 true true);
               VCap (mkCapVal true 2 1 2 true true)] in
  let h : B.Stores := [(11%N, Some 17%N); (12%N, Some 19%N)] in
  let env : FuncEnv := fun _ => ([], IRUnknownOp 0, 0) in
  let test c := invoke 10%N h args [(2,1)] (init_frame_slots []) 5 env (IRFrame [] c) in
  check 10%N h args = true /\
  check 10%N ((12%N,None) :: h) args = false /\
  check 10%N ((11%N,Some 256%N) :: h) args = false /\
  check 10%N (tl h) args = false /\
  check 68719476735%N [(68719476736%N,Some 1%N);(68719476737%N,Some 2%N)] args = false /\
  test (IRWrite 0 (EConst 1) (EConst 42)) = None /\
  test (IRWrite 1 (EConst 0) (EConst 42)) = None /\
  option_map snd (test (IRSeq (IRWrite 0 (EConst 0) (EConst 42)) (IRRead 0 1 (EConst 0)))) =
    Some [Read 2 19; Write 1 42].
Proof. vm_compute. repeat split. Qed.
End StageEntry.
