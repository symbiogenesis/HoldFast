(* SPDX-License-Identifier: Apache-2.0 *)
(* Replay the [projected payload transfers](../toolchain/native_payload_replay.py)
   in the [Stage 0 evaluator](native_stage0_ir.v). *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import native_stage0_ir emitted_payload.
Import NativeStage0IR ListNotations.
Open Scope nat_scope.

Module NativePayload.

Definition Mem := nat -> N.
Definition span b n wr := VCap (mkCapVal true b n b true wr).
Definition apart d s n := d + n <= s \/ s + n <= d.
Definition prefix (m after : Mem) d s count :=
  (forall j, j < count -> after (d + j) = m (s + j)) /\
  (forall k, k < d \/ d + count <= k -> after k = m k).

Lemma next m after d s n i :
  apart d s n -> i < n -> prefix m after d s i ->
  prefix m (upd_mem after (d + i) (after (s + i))) d s (S i).
Proof.
  unfold apart, prefix, upd_mem.
  intros disjoint lt [copied frame]. split; intros.
  - destruct (Nat.eqb_spec (d+j) (d+i)).
    + replace j with i by lia. apply frame; lia.
    + apply copied; lia.
  - destruct (Nat.eqb_spec k (d+i)); [lia|]. apply frame; lia.
Qed.

Definition ready st dst src d s n i :=
  st_regs st dst = span d n true /\
  st_regs st src = span s n false /\
  st_regs st 20 = VInt (N.of_nat i).

Lemma access base n i :
  i < n -> (Nat.leb base (base + i) && Nat.ltb (base + i) (base + n))%bool = true.
Proof. intro H. apply Bool.andb_true_iff; split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia. Qed.

Lemma loop_step env st dst src d s n i :
  dst < 20 -> src < 20 -> i < n -> ready st dst src d s n i ->
  forall more,
  exists mid, eval_stage0 (5 + more) env (iteration dst src) st = Some (ResOk mid) /\
    ready mid dst src d s n (S i) /\
    st_mem mid = upd_mem (st_mem st) (d + i) (st_mem st (s + i)) /\
    st_loans mid = st_loans st /\ st_slots mid = st_slots st.
Proof.
  intros D S I [W [R J]] more.
  cbn [Nat.add iteration eval_stage0 eval_expr]. rewrite J, R, Nat2N.id.
  cbn [span cap_addr cap_tag cap_perm_read cap_perm_write cap_length cap_base andb].
  rewrite (access s n i I).
  cbn [st_regs st_mem upd_reg Nat.eqb].
  unfold upd_reg. rewrite (proj2 (Nat.eqb_neq dst 21) ltac:(lia)), J, W, Nat2N.id.
  cbn [span cap_addr cap_tag cap_perm_read cap_perm_write cap_length cap_base andb].
  rewrite (access d n i I). cbn [st_regs Nat.eqb st_slots st_loans st_mem].
  rewrite J. eexists. split; [reflexivity|].
  unfold ready, upd_reg. cbn [st_regs st_mem st_slots st_loans Nat.eqb eval_binop].
  rewrite (proj2 (Nat.eqb_neq dst 20) ltac:(lia)), (proj2 (Nat.eqb_neq dst 21) ltac:(lia)),
          (proj2 (Nat.eqb_neq src 20) ltac:(lia)), (proj2 (Nat.eqb_neq src 21) ltac:(lia)).
  now rewrite W, R, Nat2N.inj_succ, N.add_1_r.
Qed.

Theorem copy_loop env m dst src d s n :
  dst < 20 -> src < 20 -> apart d s n ->
  forall rem i st extra, i + rem = n -> ready st dst src d s n i -> prefix m (st_mem st) d s i ->
  exists final, eval_stage0 (6 + (rem + extra)) env (IRLoop rem (EConst 1) (iteration dst src)) st =
                  Some (ResOk final) /\
    prefix m (st_mem final) d s n /\ st_loans final = st_loans st /\ st_slots final = st_slots st.
Proof.
  intros D S apartDS rem. induction rem as [|rem IH]; intros i st extra bound init partial.
  - replace n with i by lia. exists st. split; [reflexivity|]. auto.
  - destruct (loop_step env st dst src d s n i D S ltac:(lia) init (Datatypes.S (rem + extra)))
      as [mid [step [regs [writes [loans slots]]]]].
    assert (more : prefix m (st_mem mid) d s (Datatypes.S i)).
    { rewrite writes. exact (next _ _ _ _ n i apartDS ltac:(lia) partial). }
    destruct (IH (Datatypes.S i) mid extra ltac:(lia) regs more)
      as [final [done [copied [loans' slots']]]].
    exists final. rewrite <- loans, <- slots. split; [|auto].
    change (match eval_stage0 (5 + Datatypes.S (rem + extra)) env (iteration dst src) st with
      | Some (ResOk t) => eval_stage0 (6 + (rem + extra)) env (IRLoop rem (EConst 1) (iteration dst src)) t
      | other => other end = Some (ResOk final)).
    now rewrite step.
Qed.

Lemma start_transfer fuel e dst src n st :
  0 < fuel ->
  eval_stage0 (S fuel) e (transfer dst src n) st =
  eval_stage0 fuel e (IRLoop n (EConst 1) (iteration dst src))
    (mkState (st_mem st) (upd_reg (st_regs st) 20 (VInt 0)) (st_slots st) (st_loans st)).
Proof. destruct fuel; [lia|reflexivity]. Qed.

Lemma transfer_done e st dst src d s n :
  dst < 20 -> src < 20 -> apart d s n ->
  st_regs st dst = span d n true -> st_regs st src = span s n false ->
  exists final, eval_stage0 (7 + (n + 0)) e (transfer dst src n) st = Some (ResOk final) /\
    prefix (st_mem st) (st_mem final) d s n /\ st_loans final = st_loans st /\ st_slots final = st_slots st.
Proof.
  intros D S A W R.
  set (start := mkState (st_mem st) (upd_reg (st_regs st) 20 (VInt 0)) (st_slots st) (st_loans st)).
  assert (init : ready start dst src d s n 0).
  { unfold start, ready, upd_reg. cbn [st_regs].
    rewrite (proj2 (Nat.eqb_neq dst 20) ltac:(lia)), (proj2 (Nat.eqb_neq src 20) ltac:(lia)).
    now rewrite W, R. }
  assert (empty : prefix (st_mem st) (st_mem start) d s 0) by
    (split; intros; [lia|reflexivity]).
  rewrite (start_transfer (6 + (n + 0))) by lia.
  exact (copy_loop e (st_mem st) dst src d s n D S A n 0 start 0 eq_refl init empty).
Qed.

Definition submit_entry st b len off src cap n :=
  mkState (st_mem st)
    (fun r => match r with
     | 2 => span b len true | 6 => span src cap false
     | 8 => VInt (N.of_nat n) | 12 => VInt (N.of_nat off)
     | _ => st_regs st r end)
    (st_slots st) (st_loans st).

Definition take_entry st b len off dst cap n :=
  mkState (st_mem st)
    (fun r => match r with
     | 2 => span b len false | 3 => span dst cap true
     | 9 => VInt (N.of_nat off) | 10 => VInt (N.of_nat n)
     | _ => st_regs st r end)
    (st_slots st) (st_loans st).

Definition env off n : FuncEnv := fun _ => ([], loaded off n, 20).

Definition submit_run fuel st b len off src cap n :=
  eval_stage0 (5 + fuel) (env off n) (staged off n) (submit_entry st b len off src cap n).

Definition take_run fuel st b len off dst cap n :=
  eval_stage0 (6 + fuel) (env off n) take (take_entry st b len off dst cap n).

Definition copies st d s n run :=
  exists final, run = Some (ResOk final) /\ prefix (st_mem st) (st_mem final) d s n /\
    st_slots final = st_slots st /\ st_loans final = st_loans st.

Ltac enter :=
  cbn [Nat.add staged loaded take env submit_run take_run submit_entry take_entry span
       eval_stage0 eval_expr eval_cap_op cap_base cap_length cap_tag cap_perm_read cap_perm_write
       st_regs st_slots st_mem st_loans init_callee_regs_list init_frame_slots nth
       upd_slot upd_reg Nat.eqb spill_slot_store andb].

Lemma spill fuel e i st :
  0 < fuel -> eval_stage0 fuel e (IRSpillCap i i) st = eval_stage0 1 e (IRSpillCap i i) st.
Proof. destruct fuel; [lia|reflexivity]. Qed.

Ltac finish_transfer fuel d s sep :=
  rewrite (spill fuel) by lia; enter;
  match goal with
  | |- context [eval_stage0 fuel ?e (transfer ?dst ?src ?n) ?mid] =>
    destruct (transfer_done e mid dst src d s n ltac:(lia) ltac:(lia) sep eq_refl eq_refl)
      as [final [done [copied [loans slots]]]];
    match goal with | H : fuel = _ |- _ => rewrite <- H in done end; rewrite done
  end;
  eexists; split; [reflexivity |]; cbn [with_slots st_slots st_loans st_mem]; auto.

Theorem submit_copy st b len off src cap n fuel :
  fuel = 7 + (n + 0) ->
  off + n <= len -> n <= cap -> apart (b + off) src n ->
  copies st (b + off) src n (submit_run fuel st b len off src cap n).
Proof.
  intros budget room fits disjoint. apply Nat.leb_le in room, fits.
  unfold submit_run. enter. rewrite room. enter. rewrite fits. enter.
  rewrite (Nat.add_0_r src).
  finish_transfer fuel (b + off) src disjoint.
Qed.

Theorem take_copy st b len off dst cap n fuel :
  fuel = 7 + (n + 0) ->
  off + n <= len -> n <= cap -> apart dst (b + off) n ->
  copies st dst (b + off) n (take_run fuel st b len off dst cap n).
Proof.
  intros budget room fits disjoint. apply Nat.leb_le in room, fits.
  unfold take_run. enter. rewrite fits. enter. rewrite room. enter.
  rewrite (Nat.add_0_r dst).
  finish_transfer fuel dst (b + off) disjoint.
Qed.

Theorem round_trip st b len off src sc dst dc n :
  off + n <= len -> n <= sc -> n <= dc -> apart (b + off) src n -> apart dst (b + off) n ->
  exists mid final,
    submit_run (7 + (n + 0)) st b len off src sc n = Some (ResOk mid) /\
    take_run (7 + (n + 0)) mid b len off dst dc n = Some (ResOk final) /\
    (forall i, i < n -> st_mem final (dst + i) = st_mem st (src + i)) /\
    (forall k, (k < dst \/ dst + n <= k) -> (k < b + off \/ b + off + n <= k) ->
               st_mem final k = st_mem st k) /\
    st_slots final = st_slots st /\ st_loans final = st_loans st.
Proof.
  intros stage src_ok dst_ok ds dd.
  destruct (submit_copy st b len off src sc n _ eq_refl stage src_ok ds)
    as [mid [wrote [[prefix1 frame1] [slots1 loans1]]]].
  destruct (take_copy mid b len off dst dc n _ eq_refl stage dst_ok dd)
    as [final [read [[prefix2 frame2] [slots2 loans2]]]].
  exists mid, final. repeat split; try assumption.
  - intros. now rewrite prefix2, prefix1 by assumption.
  - intros. now rewrite frame2, frame1 by assumption.
  - congruence.
  - congruence.
Qed.

Definition refused st run :=
  exists final, run = Some (ResTrap final 4) /\ st_mem final = st_mem st /\
                st_slots final = st_slots st /\ st_loans final = st_loans st.

Theorem short_stage st b len off src cap n fuel :
  len < off + n ->
  refused st (eval_stage0 (6 + fuel) (env off n) (staged off n) (submit_entry st b len off src cap n)).
Proof.
  intro short. apply Nat.leb_gt in short.
  enter. rewrite short. now exists (submit_entry st b len off src cap n).
Qed.

Theorem short_destination st b len off dst cap n fuel :
  cap < n ->
  refused st (eval_stage0 (7 + fuel) (env off n) take (take_entry st b len off dst cap n)).
Proof.
  intro short. apply Nat.leb_gt in short.
  enter. rewrite short. now exists (take_entry st b len off dst cap n).
Qed.
End NativePayload.
