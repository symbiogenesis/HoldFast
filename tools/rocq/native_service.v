(* SPDX-License-Identifier: Apache-2.0 *)
(* Check [projected service frames](../toolchain/native_service_replay.py)
   against [logical live IDs](copy_service_laws.v) and caller observations. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import native_stage0_ir emitted_service copy_service_laws.
Import NativeStage0IR ListNotations.
Local Open Scope nat_scope.

Module NativeService.
Module C := CopyServiceLaws.

Definition span b len wr := VCap (mkCapVal true b len b true wr).
Definition represents st b rows :=
  forall i : N, (i < 1024)%N -> st_mem st (b + N.to_nat i) = C.scan_meta_byte rows i.

Definition ready st b len wr consumed request occ i found :=
  st_regs st 2 = VInt consumed /\ st_regs st 3 = span b len wr /\
  st_regs st 4 = VInt request /\ st_regs st 5 = VInt occ /\
  st_regs st 6 = VInt (bool_to_N found) /\ st_regs st 7 = VInt i.

Lemma readable b len off :
  1024 <= len -> (off < 1024)%N ->
  (Nat.leb b (b + N.to_nat off) && Nat.ltb (b + N.to_nat off) (b + len))%bool = true.
Proof. intros. apply Bool.andb_true_iff. split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia. Qed.

Lemma offset_bound consumed i : (C.scan_meta_offset consumed i <= 1008)%N.
Proof.
  rewrite C.scan_meta_offset_exact. unfold C.CAPACITY.
  pose proof (N.mod_lt (consumed + i) 64 ltac:(discriminate)). lia.
Qed.

Definition next rows request off found :=
  if (off <=? 1008)%N then
    if C.scan_state_live (C.scan_meta_byte rows (off + 12)) then
      if N.eqb (C.scan_read_u32 rows off) request then true else found
    else found
  else found.

Definition reg st i v :=
  mkState (st_mem st) (upd_reg (st_regs st) i (VInt v)) (st_slots st) (st_loans st).

Lemma decode_exec n :
  exists code, (code =? 0)%N = negb (C.scan_state_live n) /\
    forall st, st_regs st 24 = VInt n ->
    eval_stage0 20 service_calls (IRCall 2 [24] 12) st = Some (ResOk (reg st 12 code)).
Proof.
  exists (if C.scan_state_live n then n else 0%N).
  split.
  - destruct n as [|[[[]|[]|]|[[]|[]|]|]]; reflexivity.
  - intros st H.
    cbn [service_calls eval_stage0 init_callee_regs_list emitted_DecodeSlotState eval_expr eval_binop
         with_slots st_regs st_slots st_mem st_loans upd_reg Nat.eqb].
    rewrite H. destruct n as [|[[[]|[]|]|[[]|[]|]|]]; reflexivity.
Qed.

Ltac step :=
  cbn [eval_stage0 eval_expr eval_binop eval_unop init_callee_regs_list
       service_calls with_slots st_regs st_slots st_loans st_mem
       upd_reg Nat.eqb span cap_addr cap_tag cap_perm_read cap_base cap_length andb].

Lemma read_exec st b len wr off rows src dst :
  st_regs st 3 = span b len wr -> st_regs st src = VInt off ->
  1024 <= len -> (off <= 1020)%N -> represents st b rows ->
  eval_stage0 20 service_calls (IRCall 9 [3;src] dst) st =
    Some (ResOk (reg st dst (C.scan_read_u32 rows off))).
Proof.
  intros B H size fits bytes. unfold service_calls, service_ReadU32. step. rewrite B, H. step.
  rewrite (readable b len _ size) by lia. step.
  rewrite (readable b len _ size) by lia. step.
  rewrite (readable b len _ size) by lia. step.
  rewrite (readable b len _ size) by lia. step.
  rewrite !bytes by lia. rewrite N.add_0_r. reflexivity.
Qed.

Lemma index_exec st x :
  st_regs st 8 = VInt x ->
  eval_stage0 12 service_calls (IRCall 5 [8] 9) st =
    Some (ResOk (reg st 9 (C.scan_slot_index x))).
Proof.
  intro H. unfold service_calls, emitted_SlotIndex. step. rewrite H. step.
  unfold C.scan_slot_index, C.CAPACITY. destruct (N.land x 63 <? 64)%N; reflexivity.
Qed.

Lemma seq_exec fuel a b s t :
  eval_stage0 fuel service_calls a s = Some (ResOk t) ->
  eval_stage0 (S fuel) service_calls (IRSeq a b) s = eval_stage0 fuel service_calls b t.
Proof.
  intro H. cbn [eval_stage0]. now rewrite H.
Qed.

Lemma branch_exec fuel cond yes no st v :
  eval_expr (st_regs st) cond = Some v ->
  eval_stage0 (S fuel) service_calls (IRBranch cond yes no) st =
  eval_stage0 fuel service_calls (if N.eqb v 0 then no else yes) st.
Proof. intro H. cbn [eval_stage0]. rewrite H. now destruct (N.eqb v 0). Qed.

Ltac advance :=
  erewrite seq_exec; [|step; reflexivity].

Ltac clean :=
  cbn [reg st_regs st_slots st_loans st_mem upd_reg Nat.eqb eval_expr eval_binop eval_unop].

Lemma scan_one st b len wr consumed request occ i found rows :
  1024 <= len -> represents st b rows -> ready st b len wr consumed request occ i found ->
  exists mid, eval_stage0 40 service_calls scan_step st = Some (ResOk mid) /\
    ready mid b len wr consumed request occ (i + 1)
      (next rows request (C.scan_meta_offset consumed i) found) /\
    st_mem mid = st_mem st /\ st_slots mid = st_slots st /\ st_loans mid = st_loans st.
Proof.
  intros size bytes [A [B [D [E [F G]]]]].
  unfold scan_step.
  erewrite seq_exec; [|step; rewrite A, G; reflexivity].
  erewrite seq_exec; [|eapply eval_stage0_fuel_mono; [|apply index_exec; reflexivity]; lia].
  advance. clean.
  change 4294967295%N with (N.ones 32). rewrite N.land_ones.
  fold (C.scan_meta_offset consumed i). set (off := C.scan_meta_offset consumed i).
  assert (bound : (off <= 1008)%N) by apply offset_bound.
  unfold next. rewrite (proj2 (N.leb_le _ _) bound).
  remember (C.scan_meta_byte rows (off + 12)) as tag eqn:tagged.
  destruct (decode_exec tag) as [code [test done]].
  destruct (C.scan_state_live tag) eqn:live;
    [destruct (C.scan_read_u32 rows off =? request)%N eqn:hit |].
  all: erewrite seq_exec; [shelve|].
  all: erewrite branch_exec; [|reflexivity]; clean; rewrite (proj2 (N.leb_le _ _) bound).
  all: cbn [bool_to_N N.eqb].
  all: erewrite seq_exec; [|step; rewrite B; step; rewrite (readable b len _ size) by lia;
                           step; rewrite bytes by lia; rewrite <- tagged; reflexivity].
  all: advance.
  all: erewrite seq_exec; [|eapply eval_stage0_fuel_mono; [|apply done; reflexivity]; lia].
  all: erewrite seq_exec; [shelve|].
  all: erewrite branch_exec; [|reflexivity]; clean; rewrite test.
  all: cbn [bool_to_N N.eqb negb].
  3: reflexivity.
  all: erewrite seq_exec; [|eapply eval_stage0_fuel_mono;
          [|eapply (read_exec _ b len wr off rows); [exact B|reflexivity|exact size|lia|exact bytes]]; lia].
  all: erewrite seq_exec; [shelve|].
  all: erewrite branch_exec; [|clean; rewrite D; reflexivity].
  all: clean; rewrite hit; reflexivity.
  Unshelve.
  all: try reflexivity.
  all: try reflexivity.
  all: step; clean; rewrite G; eexists; split; [reflexivity|].
  all: unfold ready; clean; repeat split; assumption.
Qed.

Lemma loop_unroll fuel bound st n : eval_expr (st_regs st) scan_test = Some n ->
  eval_stage0 (S fuel) service_calls (IRLoop (S bound) scan_test scan_step) st =
    if N.eqb n 0 then Some (ResOk st)
    else match eval_stage0 fuel service_calls scan_step st with
         | Some (ResOk t) => eval_stage0 fuel service_calls (IRLoop bound scan_test scan_step) t
         | other => other end.
Proof. intro H. cbn [eval_stage0]. rewrite H. destruct (eval_stage0 _ _ _ _) as [[]|]; reflexivity. Qed.

Lemma scan_loop b len wr consumed request occ rows bound :
  forall left i found st, left <= bound -> (i + N.of_nat left = occ)%N ->
  1024 <= len -> represents st b rows -> ready st b len wr consumed request occ i found ->
  exists final, eval_stage0 (bound + 41) service_calls (IRLoop bound scan_test scan_step) st =
    Some (ResOk final) /\
    st_regs final 6 = VInt (bool_to_N (C.scan_live_id_steps left consumed i rows request found)) /\
    st_mem final = st_mem st /\ st_slots final = st_slots st /\ st_loans final = st_loans st.
Proof.
  induction bound as [|k IH]; intros left i found st fits endpt size bytes init.
  - assert (left = 0) by lia. subst left. exists st. destruct init as [_ [_ [_ [_ [F _]]]]]. auto.
  - pose proof init as [_ [_ [_ [E [F G]]]]].
    assert (test : eval_expr (st_regs st) scan_test = Some (bool_to_N (i <? occ)%N)).
    { unfold scan_test. clean. rewrite E, G. reflexivity. }
    change (S k + 41) with (S (k + 41)).
    rewrite (loop_unroll _ _ _ _ test).
    destruct left as [|left].
    + rewrite (proj2 (N.ltb_ge i occ) ltac:(lia)). exists st. auto.
    + rewrite (proj2 (N.ltb_lt i occ) ltac:(lia)).
      destruct (scan_one st b len wr consumed request occ i found rows size bytes init)
        as [mid [done [ready' [mem [slots loans]]]]].
      rewrite (eval_stage0_fuel_mono 40 (k + 41) _ _ _ _ ltac:(lia) done).
      destruct (IH left (i + 1)%N _ mid ltac:(lia) ltac:(lia) size
        ltac:(unfold represents; intros j lt; rewrite mem; apply bytes; exact lt) ready') as [final [run [res [m [s l]]]]].
      exists final. rewrite m, s, l, mem, slots, loans. repeat split; assumption.
Qed.

Lemma occupancy_exec st produced consumed dst :
  st_regs st 1 = VInt produced -> st_regs st 2 = VInt consumed ->
  eval_stage0 16 service_calls (IRCall 3 [1;2] dst) st =
    Some (ResOk (reg st dst (C.scan_occupancy produced consumed))).
Proof.
  intros P Q. unfold service_calls, emitted_RingOccupancy. step. rewrite P, Q. step.
  change 4294967295%N with (N.ones 32). rewrite N.land_ones.
  unfold C.scan_occupancy. change 4294967296%N with (2^32)%N.
  destruct (N.leb _ 255); reflexivity.
Qed.

Lemma enter_frame fuel layout body st :
  eval_stage0 (S fuel) service_calls (IRFrame layout body) st =
  match eval_stage0 fuel service_calls body (with_slots st (init_frame_slots layout)) with
  | Some (ResOk out) => Some (ResOk (with_slots out (st_slots st)))
  | Some (ResTrap out err) => Some (ResTrap (with_slots out (st_slots st)) err)
  | Some (ResErrExit out err) => Some (ResErrExit (with_slots out (st_slots st)) err)
  | None => None end.
Proof. reflexivity. Qed.

Definition entry st b len wr produced consumed request :=
  mkState (st_mem st)
    (fun r => match r with
      | 1 => VInt produced | 2 => VInt consumed | 3 => span b len wr | 4 => VInt request
      | _ => st_regs st r end)
    (st_slots st) (st_loans st).

Definition scan st :=
  match eval_stage0 111 service_calls service_HasLiveRequestId st with
  | Some (ResOk final) => Some (st_regs final 22, st_mem final, st_slots final, st_loans final)
  | _ => None
  end.

Definition returned st found := Some (VInt (bool_to_N found), st_mem st, st_slots st, st_loans st).

Lemma scan_state st b len wr produced consumed request rows :
  st_regs st 1 = VInt produced -> st_regs st 2 = VInt consumed ->
  st_regs st 3 = span b len wr -> st_regs st 4 = VInt request ->
  1024 <= len -> represents st b rows ->
  scan st = returned st (C.represented_live_id_scan produced consumed rows request).
Proof.
  intros P Q M R size bytes. unfold scan, service_HasLiveRequestId, C.represented_live_id_scan.
  rewrite enter_frame.
  erewrite seq_exec; [|eapply eval_stage0_fuel_mono; [|apply occupancy_exec; [exact P|exact Q]]; lia].
  erewrite branch_exec; [|reflexivity]. clean.
  set (occ := C.scan_occupancy produced consumed). unfold C.CAPACITY.
  destruct (64 <? occ)%N eqn:large.
  - reflexivity.
  - cbn [bool_to_N N.eqb]. advance. advance.
    match goal with
    | |- context [eval_stage0 _ _ (IRSeq _ _) ?s] =>
      apply N.ltb_ge in large;
      destruct (scan_loop b len wr consumed request occ rows 64 (N.to_nat occ) 0 false s
                  ltac:(lia) ltac:(lia) size bytes ltac:(unfold ready; clean; repeat split; assumption))
       as [final [ran [res [mem [slots loans]]]]];
      erewrite seq_exec; [|exact ran]
    end.
    step. rewrite res. step. rewrite mem, loans. reflexivity.
Qed.

Theorem scan_execution st b len wr produced consumed request rows :
  1024 <= len -> represents st b rows ->
  scan (entry st b len wr produced consumed request) =
    returned st (C.represented_live_id_scan produced consumed rows request).
Proof.
  intros size bytes.
  exact (scan_state (entry st b len wr produced consumed request) b len wr produced consumed request
                    rows eq_refl eq_refl eq_refl eq_refl size bytes).
Qed.

Theorem scan_membership st b len wr r request rows :
  1024 <= len -> represents st b rows -> C.ring_wf r -> C.live_id_metadata_represents r rows ->
  scan (entry st b len wr (C.rg_prod r) (C.rg_cons r) request) = returned st true <->
  In request (map C.it_id (C.rg_queue r)).
Proof.
  intros H M R L. rewrite (scan_execution _ _ _ _ _ _ _ rows H M).
  rewrite <- (C.represented_live_id_scan_membership r rows request R L).
  destruct (C.represented_live_id_scan _ _ _ _); split; intro E; try discriminate; reflexivity.
Qed.

Definition generation_run st r gen :=
  let regs := fun k => match k with
    | 0 => VInt (C.rg_gen r) | 1 => VInt (C.rg_prod r) | 2 => VInt (C.rg_cons r)
    | 3 => VInt gen | _ => st_regs st k end in
  match eval_stage0 20 service_calls service_InitGeneration
          (mkState (st_mem st) regs (st_slots st) (st_loans st)) with
  | Some (ResOk out) =>
    Some (map (st_regs out) [22;0;1;2], st_mem out, st_slots out, st_loans out)
  | _ => None end.

Theorem generation_execution st r gen :
  (C.rg_cons r < C.INDEX_SPAN)%N ->
  let '(ok, updated) := C.init_generation r gen in
  generation_run st r gen =
    Some (map VInt [bool_to_N ok; C.rg_gen updated; C.rg_prod updated; C.rg_cons updated],
          st_mem st, st_slots st, st_loans st).
Proof.
  intro limit. unfold generation_run, service_InitGeneration, C.init_generation.
  rewrite enter_frame. erewrite branch_exec; [|reflexivity]. clean.
  destruct (gen =? 0)%N; [reflexivity|]. cbn [bool_to_N N.eqb].
  erewrite seq_exec; [|eapply eval_stage0_fuel_mono; [|apply occupancy_exec; reflexivity]; lia].
  rewrite C.scan_occupancy_exact by assumption.
  erewrite branch_exec; [|reflexivity]. clean.
  destruct (C.ring_occupancy (C.rg_prod r) (C.rg_cons r) =? 0)%N; reflexivity.
Qed.

Definition blank := mkState (fun _ => 0%N) (fun _ => VInt 0)
  (init_frame_slots []) (fun _ => false).

Definition run body m regs :=
  eval_stage0 160 service_calls body
    (mkState m (fun k => nth k regs (VInt 0)) (st_slots blank) (st_loans blank)).

Definition staging := span 1100 (N.to_nat 262144).
Definition submit m gen p c id :=
  run service_Submit m
    [VInt 7; VInt p; VInt c; span 0 1024 true; staging true; VInt gen;
     VInt id; VInt 1; span 1024 4 false; VInt 4; VInt 3; VInt 99].

Definition take m p c capacity :=
  run service_Take m
    [VInt 7; VInt p; VInt c; span 0 1024 true; staging false;
     span 1030 4 true; VInt capacity; VInt 111; VInt 222].

Definition initial := upd_mem (upd_mem (upd_mem (upd_mem (st_mem blank)
  1024 17) 1025 86) 1026 238) 1033 66.

Definition wrapped := upd_mem (upd_mem (upd_mem (upd_mem (upd_mem (upd_mem initial
  1008 7) 1020 3) 0 9) 12 3) 16 12) 28 3.

Definition live m p c id :=
  match run service_HasLiveRequestId m [VInt 7; VInt p; VInt c; span 0 1024 false; VInt id] with
  | Some (ResOk st) => Some (st_regs st 22)
  | _ => None end.

Theorem scan_wrapped :
  [live wrapped 1 255 7; live wrapped 1 255 9; live wrapped 1 255 12;
   live wrapped 255 255 7; live wrapped 65 0 111] =
  map (fun n => Some (VInt n)) [1%N; 1%N; 0%N; 0%N; 1%N].
Proof. vm_compute. reflexivity. Qed.

Definition observe st outputs :=
  (map (st_regs st) ([22; 0; 1; 2] ++ outputs),
   map (st_mem st) (seq 0 16 ++ seq 1100 4 ++ seq 1030 4)).

(* Read both counters back from the submitted frame. Change the caller's
   source before retrieval and check the destination's untouched suffix. *)
Definition round_trip :=
  match submit initial 7 0 0 0x04030201 with
  | Some (ResOk sent) =>
    match st_regs sent 1, st_regs sent 2 with
    | VInt p, VInt c =>
      match take (upd_mem (st_mem sent) 1024 0) p c 4 with
      | Some (ResOk received) => Some (observe sent [11], observe received [7;8])
      | _ => None end
    | _, _ => None end
  | _ => None end.

Theorem service_round_trip :
  round_trip = Some
    ((map VInt [1;7;1;0;0]%N,
      [1;2;3;4;1;0;0;0;3;0;0;0;3;0;0;0; 17;86;238;0; 0;0;0;66]%N),
     (map VInt [1;7;1;1;3;0x04030201]%N,
      repeat 0%N 16 ++ [17;86;238;0; 17;86;238;66]%N)).
Proof. vm_compute. reflexivity. Qed.

Definition refused execution outputs :=
  match execution with
  | Some (ResOk st) => Some (map (st_regs st) ([22;0;1;2] ++ outputs), st_mem st)
  | _ => None end.

Definition denied p c outputs (m : nat -> N) := Some (map VInt ([0;7;p;c]%N ++ outputs), m).
Definition last_slot := upd_mem wrapped 1016 3.
Definition busy := upd_mem last_slot 1021 1.

Theorem service_refusals :
  refused (submit wrapped 7 2 255 9) [11] = denied 2 255 [99]%N wrapped /\
  refused (submit initial 8 0 0 9) [11] = denied 0 0 [99]%N initial /\
  refused (submit initial 7 64 0 9) [11] = denied 64 0 [99]%N initial /\
  refused (take busy 1 255 3) [7;8] = denied 1 255 [111;222]%N busy /\
  refused (take last_slot 1 255 2) [7;8] = denied 1 255 [111;222]%N last_slot /\
  refused (take initial 0 0 4) [7;8] = denied 0 0 [111;222]%N initial.
Proof. vm_compute. repeat split. Qed.

Definition generation p c g :=
  refused (run service_InitGeneration initial [VInt 7; VInt p; VInt c; VInt g]) [].

Theorem generation_exits :
  generation 255 255 0 = denied 255 255 [] initial /\
  generation 0 255 8 = denied 0 255 [] initial /\
  generation 255 255 8 = Some (map VInt [1;8;255;255]%N, initial).
Proof. vm_compute. repeat split. Qed.

Definition wrap_cycle :=
  match submit initial 7 255 255 19 with
  | Some (ResOk sent) =>
    match st_regs sent 1, st_regs sent 2 with
    | VInt p, VInt c =>
      match take (st_mem sent) p c 3 with
      | Some (ResOk got) =>
        Some (map (st_regs sent) [22;1;2;11], map (st_mem sent) [1008;1016;1020;0],
              map (st_regs got) [22;1;2;7;8], map (st_mem got) [1008;1016;1020;1030;1031;1032;1033])
      | _ => None end
    | _, _ => None end
  | _ => None end.

Theorem service_counter_wrap :
  wrap_cycle = Some (map VInt [1;0;255;0]%N, [19;3;3;0]%N,
    map VInt [1;0;0;3;19]%N, [0;0;0;17;86;238;66]%N).
Proof. vm_compute. reflexivity. Qed.

End NativeService.
