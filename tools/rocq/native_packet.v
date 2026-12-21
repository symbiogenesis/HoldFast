(* SPDX-License-Identifier: Apache-2.0 *)
(* Execute the [projected validator](../toolchain/native_packet_replay.py)
   under the [Stage 0 semantics](native_stage0_ir.v). *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import native_stage0_ir emitted_packet packet_span_layout packet_authored_core.
Import NativeStage0IR ListNotations.
Open Scope bool_scope.
Open Scope nat_scope.

Module NativePacket.

Definition Memory := nat -> N.
Definition span base len wr := mkCapVal true base len base true wr.
Definition entry st d dl p pl :=
  mkState (st_mem st)
    (fun r => match r with
       | 0 => VCap (span d dl true)
       | 1 => VCap (span p pl false)
       | _ => st_regs st r end)
    (st_slots st) (st_loans st).

Definition calls : FuncEnv := fun id =>
  match id with
  | 0 => ([], emitted_ComputePacketChecksum, 5)
  | 1 => ([], emitted_CopyPacketToDst, 5)
  | _ => ([], IRUnknownOp id, 0)
  end.

Inductive Outcome :=
| Refused (reason : N)
| Valid (count view : IRVal).

Definition observe (run : option StepRes) :=
  match run with
  | Some (ResErrExit st err) =>
      Some (Refused err, st_mem st, st_slots st, st_loans st)
  | Some (ResOk st) =>
      Some (Valid (st_regs st 8) (st_regs st 9), st_mem st, st_slots st, st_loans st)
  | _ => None
  end.

Definition execute st d dl p pl :=
  observe (eval_stage0 48 calls emitted_PrepareAndValidatePacket (entry st d dl p pl)).

Fixpoint put (m : Memory) base (f : Memory) count :=
  match count with
  | 0 => m
  | S i => upd_mem (put m base f i) (base + i) (f i)
  end.

Definition scrub m d := put m d (fun _ => 0%N) 8.
Definition copied (m : Memory) d p n :=
  let header := put (scrub m d) d (fun i => m (p + i)) 4 in
  put header (d + 4) (fun i => m (p + 4 + i)) n.

Fixpoint checksum (m : Memory) p count :=
  match count with
  | 0 => N.lxor 90 (m (p + 1))
  | S i => N.lxor (checksum m p i) (m (p + (4 + i)))
  end.

Definition classify (m : Memory) d dl p pl :=
  let len := m (p + 1) in
  let n := N.to_nat len in
  if (N.of_nat dl <? 8)%N then Refused 1 else
  if (N.of_nat pl <? 4)%N then Refused 1 else
  if ((N.of_nat d + N.of_nat dl <=? N.of_nat p) ||
      (N.of_nat p + N.of_nat pl <=? N.of_nat d))%N then
    if (m (p + 0)%nat =? 86)%N then
      if (m (p + 3)%nat =? 1)%N then
        if (4 <? len)%N then Refused 3 else
        if (N.of_nat pl <? 4 + len)%N then Refused 3 else
        if (N.of_nat dl <? 4 + len)%N then Refused 3 else
        if (checksum m p n =? m (p + 2)%nat)%N
        then Valid (VInt len) (VCap (span (d + 4) n false))
        else Refused 4
      else Refused 2
    else Refused 2
  else Refused 1.

Definition final_mem m d p outcome :=
  match outcome with
  | Refused 1 => m
  | Refused _ => scrub m d
  | Valid _ _ => copied m d p (N.to_nat (m (p + 1)))
  end.

Definition apart d dl p pl := d + dl <= p \/ p + pl <= d.

Lemma outside m base f count k :
  k < base \/ base + count <= k -> put m base f count k = m k.
Proof.
  intro free. induction count; [reflexivity |].
  cbn [put]. unfold upd_mem at 1.
  destruct (Nat.eqb_spec k (base + count)); [lia | apply IHcount; lia].
Qed.

Lemma inside m base f count i :
  i < count -> put m base f count (base + i) = f i.
Proof.
  intro used. induction count; [lia |].
  cbn [put]. unfold upd_mem at 1.
  destruct (Nat.eqb_spec (base + i) (base + count)).
  - now replace i with count by lia.
  - apply IHcount; lia.
Qed.

Lemma scrub_read m d dl p pl i :
  apart d dl p pl -> 8 <= dl -> i < pl ->
  scrub m d (p + i) = m (p + i).
Proof. unfold apart, scrub. intros. apply outside; lia. Qed.

Lemma bit_or a b :
  N.lor (bool_to_N a) (bool_to_N b) = bool_to_N (a || b).
Proof. destruct a, b; reflexivity. Qed.

Lemma away m addr byte k :
  addr <> k -> upd_mem m addr byte k = m k.
Proof. unfold upd_mem. intros. destruct (Nat.eqb_spec k addr); congruence. Qed.

Local Opaque scrub upd_mem N.lxor Nat.leb Nat.ltb.
Ltac step :=
  cbn [eval_stage0 eval_expr st_regs st_loans st_slots st_mem with_slots upd_reg Nat.eqb N.eqb N.to_nat Pos.to_nat Pos.iter
       init_frame_slots init_callee_regs_list calls eval_cap_op cap_tag cap_perm_read cap_perm_write
       cap_base cap_length cap_addr span eval_binop eval_unop andb bool_to_N observe
       emitted_ComputePacketChecksum emitted_CopyPacketToDst].

Ltac access :=
  repeat match goal with
  | |- context [Nat.leb ?x ?y] =>
      rewrite (proj2 (Nat.leb_le x y) ltac:(lia)); step
  | |- context [Nat.ltb ?x ?y] =>
      rewrite (proj2 (Nat.ltb_lt x y) ltac:(lia)); step
  end.

Ltac offsets :=
  change (PosDef.Pos.to_nat 1) with 1;
  change (PosDef.Pos.to_nat 2) with 2;
  change (PosDef.Pos.to_nat 3) with 3;
  change (PosDef.Pos.to_nat 4) with 4;
  change (PosDef.Pos.to_nat 5) with 5;
  change (PosDef.Pos.to_nat 6) with 6;
  change (PosDef.Pos.to_nat 7) with 7.

Theorem validator_execution st d dl p pl :
  let result := classify (st_mem st) d dl p pl in
  execute st d dl p pl = Some (result, final_mem (st_mem st) d p result, st_slots st, st_loans st).
Proof.
  unfold execute, entry, emitted_PrepareAndValidatePacket, classify.
  cbv [calls emitted_CopyPacketToDst width_case fold_right seq].
  step.
  destruct (N.of_nat dl <? 8)%N eqn:D; [reflexivity |].
  destruct (N.of_nat pl <? 4)%N eqn:P; [reflexivity |].
  rewrite bit_or.
  destruct ((N.of_nat d + N.of_nat dl <=? N.of_nat p) ||
            (N.of_nat p + N.of_nat pl <=? N.of_nat d))%N eqn:A; [| reflexivity].
  apply N.ltb_ge in D, P. apply Bool.orb_true_iff in A.
  assert (sep : apart d dl p pl) by
    (unfold apart; destruct A as [L | L]; apply N.leb_le in L; lia).
  step.
  access.
  offsets.
  let clear := eval cbv [scrub put] in (scrub (st_mem st) d) in
  change clear with (scrub (st_mem st) d).
  repeat rewrite (scrub_read _ _ _ _ _ _ sep) by lia.
  destruct (st_mem st (p + 0)%nat =? 86)%N; [|reflexivity]. step.
  destruct (st_mem st (p + 3)%nat =? 1)%N; [|reflexivity]. step.
  destruct (4 <? st_mem st (p + 1)%nat)%N eqn:len; [reflexivity|]. step.
  destruct (N.of_nat pl <? 4 + st_mem st (p + 1)%nat)%N eqn:plen; [reflexivity|]. step.
  destruct (N.of_nat dl <? 4 + st_mem st (p + 1)%nat)%N eqn:dlen; [reflexivity|]. step.
  apply N.ltb_ge in len, plen, dlen.
  remember (st_mem st (p + 1)) as n eqn:raw.
  assert (cases : n = 0%N \/ n = 1%N \/ n = 2%N \/ n = 3%N \/ n = 4%N) by lia.
  destruct cases as [-> | [-> | [-> | [-> | ->]]]]; cbn; access.
  all: do 4 (cbn; access).
  all: repeat rewrite (scrub_read _ _ _ _ _ _ sep) by lia.
  all: offsets; cbn [checksum Nat.add]; rewrite <- raw.
  all: match goal with
       | |- context [bool_to_N ?b] => destruct b; [| reflexivity]
       end.
  all: do 5 (cbn; access).
  all: unfold copied; rewrite <- raw.
  all: offsets; cbn [put N.to_nat]; offsets; cbn [put]; rewrite <- raw.
  all: unfold apart in sep; repeat rewrite away by lia.
  all: repeat rewrite <- (Nat.add_assoc p 4).
  all: repeat rewrite (scrub_read _ _ _ _ _ _ sep) by lia.
  all: reflexivity.
Qed.

Local Transparent scrub upd_mem N.lxor Nat.leb Nat.ltb.

Module C := PacketAuthoredCore.
Module L := PacketSpanLayout.

Definition base s := N.to_nat (L.logical_base s).
Definition linked (m : Memory) inp := forall i, i < C.pi_pkt_len inp ->
  N.to_nat (m (base (C.pi_packet inp) + i)) = C.packet_byte inp i.

Definition wire d exit :=
  match exit with
  | C.ExitFramingShort => Refused 1
  | C.ExitBadMagicOrFlags => Refused 2
  | C.ExitLengthOutOfBounds => Refused 3
  | C.ExitChecksumRejected => Refused 4
  | C.ExitAccepted n => Valid (VInt (N.of_nat n)) (VCap (span (d + 4) n false))
  end.

Lemma bit_nat n x :
  Nat.testbit (N.to_nat x) n = N.testbit x (N.of_nat n).
Proof.
  revert x. induction n as [|n IH]; intros x; rewrite (N.div2_odd x).
  all: rewrite N2Nat.inj_add, N2Nat.inj_mul;
    change (N.to_nat 2) with 2;
    replace (N.to_nat (N.b2n (N.odd x))) with (Nat.b2n (N.odd x)) by (destruct (N.odd x); reflexivity).
  - change (N.of_nat 0) with 0%N. now rewrite Nat.testbit_0_r, N.testbit_0_r.
  - now rewrite Nat2N.inj_succ, Nat.testbit_succ_r, N.testbit_succ_r, IH.
Qed.

Lemma xor_nat x y :
  N.to_nat (N.lxor x y) = Nat.lxor (N.to_nat x) (N.to_nat y).
Proof.
  apply Nat.bits_inj. intro i. now rewrite Nat.lxor_spec, !bit_nat, N.lxor_spec.
Qed.

Lemma checksum_agrees m inp :
  linked m inp -> C.pi_raw_len inp <= 4 -> 4 + C.pi_raw_len inp <= C.pi_pkt_len inp ->
  N.to_nat (checksum m (base (C.pi_packet inp)) (C.pi_raw_len inp)) = C.reference_checksum inp.
Proof.
  intros bytes H E. unfold C.reference_checksum.
  assert (L : N.to_nat (m (base (C.pi_packet inp) + 1)) = C.pi_raw_len inp) by (apply bytes; lia).
  remember (C.pi_raw_len inp) as n.
  destruct n as [|[|[|[|[|n]]]]]; try lia;
    cbn [Nat.ltb Nat.leb checksum];
    repeat rewrite xor_nat; rewrite L; repeat rewrite bytes by lia; reflexivity.
Qed.

Lemma disjoint_agrees d p :
  8 <= N.to_nat (L.length d) -> 4 <= N.to_nat (L.length p) ->
  ((L.logical_base d + L.length d <=? L.logical_base p) ||
   (L.logical_base p + L.length p <=? L.logical_base d))%N = L.disjoint_test d p.
Proof.
  intros. unfold L.disjoint_test.
  destruct (N.eqb_spec (L.length d) 0), (N.eqb_spec (L.length p) 0); try lia.
  cbn [orb]. destruct (N.leb_spec0 (L.logical_base d) (L.logical_base p));
    apply Bool.eq_true_iff_eq; rewrite Bool.orb_true_iff, !N.leb_le; lia.
Qed.

Lemma eq_nat a b : (a =? b)%N = (N.to_nat a =? N.to_nat b).
Proof. apply Bool.eq_true_iff_eq. rewrite N.eqb_eq, Nat.eqb_eq; lia. Qed.
Lemma lt_nat a b : (a <? b)%N = negb (N.to_nat b <=? N.to_nat a).
Proof. apply Bool.eq_true_iff_eq. rewrite N.ltb_lt, Bool.negb_true_iff, Nat.leb_gt; lia. Qed.

Theorem classifier_agrees m inp :
  linked m inp ->
  classify m (base (C.pi_destination inp)) (C.pi_dst_len inp) (base (C.pi_packet inp)) (C.pi_pkt_len inp) =
  wire (base (C.pi_destination inp)) (C.classifier_exit inp).
Proof.
  intros bytes.
  unfold classify, C.classifier_exit, C.framing_ok.
  rewrite !lt_nat, !Nat2N.id, !N2Nat.inj_add.
  change (N.to_nat 8) with 8. change (N.to_nat 4) with 4.
  destruct (8 <=? C.pi_dst_len inp) eqn:D; [|reflexivity].
  destruct (4 <=? C.pi_pkt_len inp) eqn:P; [|reflexivity].
  apply Nat.leb_le in D, P.
  assert (F : ((N.of_nat (base (C.pi_destination inp)) + N.of_nat (C.pi_dst_len inp)
                  <=? N.of_nat (base (C.pi_packet inp))) ||
               (N.of_nat (base (C.pi_packet inp)) + N.of_nat (C.pi_pkt_len inp)
                  <=? N.of_nat (base (C.pi_destination inp))))%N =
             L.disjoint_test (C.pi_destination inp) (C.pi_packet inp)).
  { unfold base, C.pi_dst_len, C.pi_pkt_len. rewrite !N2Nat.id. now apply disjoint_agrees. }
  rewrite F.
  destruct (L.disjoint_test _ _); [|reflexivity].
  unfold C.header_ok, C.length_ok, C.checksum_ok, C.pi_expected_checksum.
  rewrite !eq_nat. repeat rewrite bytes by lia.
  change (N.to_nat 86) with 86. change (N.to_nat 1) with 1.
  fold (C.pi_raw_len inp).
  destruct (C.packet_byte inp 0 =? 86); [|reflexivity].
  destruct (C.packet_byte inp 3 =? 1); [|reflexivity].
  destruct (C.pi_raw_len inp <=? 4) eqn:E; [|reflexivity].
  destruct (4 + C.pi_raw_len inp <=? C.pi_pkt_len inp) eqn:T; [|reflexivity].
  destruct (4 + C.pi_raw_len inp <=? C.pi_dst_len inp); [|reflexivity].
  apply Nat.leb_le in E, T.
  rewrite checksum_agrees by assumption.
  destruct (C.reference_checksum inp =? C.packet_byte inp 2); [|reflexivity].
  cbn [negb andb orb wire]. unfold C.pi_raw_len. rewrite <- (bytes 1) by lia. now rewrite N2Nat.id.
Qed.

Definition invoke st inp :=
  execute st (base (C.pi_destination inp)) (C.pi_dst_len inp)
    (base (C.pi_packet inp)) (C.pi_pkt_len inp).

Definition after m inp :=
  let d := base (C.pi_destination inp) in
  final_mem m d (base (C.pi_packet inp)) (wire d (C.classifier_exit inp)).

Theorem authored_execution model st inp :
  C.erase_proof_steps (C.core_steps model) = C.canonical_runtime_steps ->
  linked (st_mem st) inp ->
  exists exit,
    C.es_exited (C.eval_authored_core model inp) = Some exit /\
    invoke st inp = Some (wire (base (C.pi_destination inp)) exit, after (st_mem st) inp, st_slots st, st_loans st).
Proof.
  intros canonical bytes. exists (C.classifier_exit inp). split.
  - now apply C.authored_core_matches_five_exits.
  - unfold invoke, after. now rewrite validator_execution, classifier_agrees.
Qed.

Lemma success inp n :
  C.classifier_exit inp = C.ExitAccepted n ->
  C.framing_ok inp = true /\ n = C.pi_raw_len inp /\ n <= 4 /\ 4 + n <= C.pi_pkt_len inp.
Proof.
  unfold C.classifier_exit. destruct (C.framing_ok inp); [|discriminate].
  destruct (C.header_ok inp); [|discriminate].
  destruct (C.length_ok inp) eqn:bound; [|discriminate].
  destruct (C.checksum_ok inp); [|discriminate].
  intro H. inversion H; subst n.
  unfold C.length_ok in bound. rewrite !Bool.andb_true_iff, !Nat.leb_le in bound. tauto.
Qed.

Lemma cleared_byte m d i :
  N.to_nat (scrub m d (d + i)) = if i <? 8 then 0 else N.to_nat (m (d + i)).
Proof.
  unfold scrub. destruct (Nat.ltb_spec0 i 8).
  - rewrite inside by assumption. reflexivity.
  - now rewrite outside by lia.
Qed.

Lemma accepted_bytes m inp n :
  linked m inp -> C.classifier_exit inp = C.ExitAccepted n ->
  let d := base (C.pi_destination inp) in
  forall i, N.to_nat (copied m d (base (C.pi_packet inp)) (N.to_nat (m (base (C.pi_packet inp) + 1))) (d + i)) =
    C.reference_accepted_destination_byte inp n (fun j => N.to_nat (m (d + j))) i.
Proof.
  intros bytes accepted d i. destruct (success _ _ accepted) as [_ [-> [size len]]].
  unfold copied, C.reference_accepted_destination_byte. rewrite bytes by lia. fold (C.pi_raw_len inp).
  destruct (Nat.ltb_spec0 i (4 + C.pi_raw_len inp)).
  - destruct (Nat.lt_ge_cases i 4).
    + rewrite outside, inside by lia. apply bytes; lia.
    + replace (d + i) with (d + 4 + (i - 4)) by lia.
      rewrite inside by lia. rewrite <- Nat.add_assoc. replace (4 + (i - 4)) with i by lia.
      apply bytes; lia.
  - rewrite outside, outside by lia. apply cleared_byte.
Qed.

Theorem destination_bytes model m inp :
  C.erase_proof_steps (C.core_steps model) = C.canonical_runtime_steps ->
  linked m inp ->
  let d := base (C.pi_destination inp) in
  forall i, N.to_nat (after m inp (d + i)) =
    C.destination_byte_after_execution (C.eval_authored_core model inp) inp
      (fun j => N.to_nat (m (d + j))) i.
Proof.
  intros canonical bytes d i. unfold after. fold d.
  destruct (C.classifier_exit inp) eqn:exit.
  5: {
    destruct (C.authored_core_accepted_destination_matches_reference model inp _
      (fun j => N.to_nat (m (d + j))) canonical exit) as [_ [_ [_ [_ same]]]].
    rewrite same. now apply accepted_bytes.
  }
  all: rewrite <- C.authored_core_proof_erasure_preserves_semantics, canonical, C.eval_canonical_cases.
  all: unfold C.classifier_exit in exit.
  all: destruct (C.framing_ok inp), (C.header_ok inp), (C.length_ok inp), (C.checksum_ok inp);
        try discriminate; try reflexivity; apply cleared_byte.
Qed.

Theorem untouched_frame m inp k :
  linked m inp ->
  let d := base (C.pi_destination inp) in
  k < d \/ d + 8 <= k -> after m inp k = m k.
Proof.
  intros bytes d away. unfold after. fold d.
  destruct (C.classifier_exit inp) eqn:exit; cbn [wire final_mem]; try reflexivity.
  4: {
    destruct (success _ _ exit) as [_ [-> [size len]]].
    unfold copied. rewrite bytes by lia. fold (C.pi_raw_len inp).
    rewrite outside, outside by lia. unfold scrub. apply outside; lia.
  }
  all: unfold scrub; apply outside; lia.
Qed.

Theorem packet_unchanged m inp i :
  linked m inp -> i < C.pi_pkt_len inp ->
  let k := base (C.pi_packet inp) + i in after m inp k = m k.
Proof.
  intros bytes in_pkt k.
  destruct (C.framing_ok inp) eqn:framed.
  - unfold C.framing_ok in framed. rewrite !Bool.andb_true_iff, !Nat.leb_le in framed.
    destruct framed as [[D P] A]. apply untouched_frame; [assumption|].
    rewrite <- disjoint_agrees in A by assumption.
    unfold k, base, C.pi_dst_len, C.pi_pkt_len in *. apply Bool.orb_true_iff in A.
    destruct A as [L | L]; apply N.leb_le in L; lia.
  - unfold after, C.classifier_exit. now rewrite framed.
Qed.

Theorem view_authority model st inp n :
  C.erase_proof_steps (C.core_steps model) = C.canonical_runtime_steps ->
  linked (st_mem st) inp -> C.classifier_exit inp = C.ExitAccepted n ->
  let d := base (C.pi_destination inp) in
  let view := span (d + 4) n false in
  invoke st inp = Some (Valid (VInt (N.of_nat n)) (VCap view), after (st_mem st) inp, st_slots st, st_loans st) /\
  cap_authority_leq view (span d (C.pi_dst_len inp) true) /\
  C.es_returned_view (C.eval_authored_core model inp) = Some (C.mkViewCap true true false 4 n) /\
  forall i, i < n ->
    N.to_nat (after (st_mem st) inp (cap_addr view + i)) = C.packet_byte inp (4 + i).
Proof.
  intros canonical bytes accepted d view.
  destruct (C.authored_core_accepted_destination_matches_reference model inp n
    (fun j => N.to_nat (st_mem st (d + j))) canonical accepted) as [D [size [P [fit eq]]]].
  split.
  { unfold invoke, after. rewrite validator_execution, classifier_agrees, accepted by assumption. reflexivity. }
  split.
  { intro tagged. cbn [view span cap_perm_read cap_perm_write cap_tag cap_base cap_length].
    repeat split; auto; lia. }
  split.
  - now apply C.authored_core_accepted_returns_readonly_view.
  - intros i bound. cbn [view span cap_addr]. rewrite <- Nat.add_assoc.
    rewrite (destination_bytes model _ _ canonical bytes).
    fold d. rewrite eq. unfold C.reference_accepted_destination_byte.
    now rewrite (proj2 (Nat.ltb_lt (4 + i) (4 + n)) ltac:(lia)).
Qed.

End NativePacket.
