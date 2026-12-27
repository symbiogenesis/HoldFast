(* SPDX-License-Identifier: Apache-2.0 *)
(* The [copy service](../../examples/copy_service.hf) guards run the
   [live ID scan](native_service.v#scan_state) as an actual static call. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import native_stage0_ir emitted_service copy_service_laws native_service.
Import NativeStage0IR ListNotations NativeService.
Local Open Scope nat_scope.

Module NativeGuards.

Definition inspect fuel body st :=
  match eval_stage0 fuel service_calls body st with
  | Some (ResOk final) => Some (st_regs final 22, st_mem final, st_slots final, st_loans final)
  | _ => None
  end.

Definition args_state st args :=
  mkState (st_mem st) (init_callee_regs_list args (st_regs st) 0)
    (init_frame_slots []) (fun _ => false).

Lemma inspected_call k f args dst body st flag :
  service_calls f = ([], body, 22) ->
  inspect k body (args_state st args) = returned (args_state st args) flag ->
  eval_stage0 (S k) service_calls (IRCall f args dst) st =
    Some (ResOk (reg st dst (bool_to_N flag))).
Proof.
  intros env. unfold inspect, returned. cbn [eval_stage0]. rewrite env.
  unfold args_state.
  destruct (eval_stage0 k _ _ _) as [[final| |]|]; try discriminate.
  intros H. injection H as value mem _ _. rewrite value, mem. reflexivity.
Qed.

Local Opaque eval_stage0.
Lemma scan_call st b len wr p c req rows :
  st_regs st 1 = VInt p -> st_regs st 2 = VInt c ->
  st_regs st 3 = span b len wr -> st_regs st 5 = VInt req ->
  1024 <= len -> represents st b rows ->
  eval_stage0 112 service_calls (IRCall 12 [0;1;2;3;5] 27) st =
    Some (ResOk (reg st 27 (bool_to_N (C.represented_live_id_scan p c rows req)))).
Proof.
  intros P Q M R size bytes.
  apply (inspected_call 111 12 [0;1;2;3;5] 27 service_HasLiveRequestId st _ eq_refl).
  pose proof (scan_state (args_state st [0;1;2;3;5]) b len wr p c req rows P Q M R size bytes) as H.
  unfold scan in H. unfold inspect. exact H.
Qed.

Local Transparent eval_stage0.
Lemma slot_exec st src dst pos :
  st_regs st src = VInt pos ->
  eval_stage0 12 service_calls (IRCall 5 [src] dst) st =
    Some (ResOk (reg st dst (C.slot_index pos))).
Proof.
  intro H. unfold service_calls, emitted_SlotIndex. step. rewrite H. step.
  unfold C.slot_index, C.CAPACITY.
  change 63%N with (N.ones 6). rewrite N.land_ones. change (2^6)%N with 64%N.
  rewrite (proj2 (N.ltb_lt _ _) (N.mod_lt pos 64 ltac:(discriminate))). reflexivity.
Qed.

Lemma limit_exec st op :
  st_regs st 6 = VInt op ->
  eval_stage0 12 service_calls (IRCall 6 [6] 9) st =
    Some (ResOk (reg st 9 (C.payload_limit op))).
Proof.
  intros H. unfold service_calls, emitted_PayloadLimit. step. rewrite H.
  destruct op as [|[[[]|[]|]|[[]|[]|]|]]; reflexivity.
Qed.

Definition tag_code n := if C.scan_state_live n then n else 0%N.

Lemma tag_exec st src dst n :
  st_regs st src = VInt n ->
  eval_stage0 20 service_calls (IRCall 2 [src] dst) st =
    Some (ResOk (reg st dst (tag_code n))).
Proof.
  intro H. unfold service_calls, emitted_DecodeSlotState. step. rewrite H.
  destruct n as [|[[[]|[]|]|[[]|[]|]|]]; reflexivity.
Qed.

Lemma free_tag n : (tag_code n =? 0)%N = negb (C.scan_state_live n).
Proof. destruct n as [|[[[]|[]|]|[[]|[]|]|]]; reflexivity. Qed.

Lemma accepted_tag n : (tag_code n =? 3)%N = (n =? 3)%N.
Proof. destruct n as [|[[[]|[]|]|[[]|[]|]|]]; reflexivity. Qed.

Definition slot pos := (C.slot_index pos * 16)%N.
Definition state_at rows pos := C.scan_meta_byte rows (slot pos + 12).
Definition length_at rows pos := C.scan_read_u32 rows (slot pos + 8).

Lemma slot_bound pos : (slot pos <= 1008)%N.
Proof.
  unfold slot, C.slot_index, C.CAPACITY.
  pose proof (N.mod_lt pos 64 ltac:(discriminate)). lia.
Qed.

Definition permits_take rows p c cap :=
  let occ := C.scan_occupancy p c in
  let n := length_at rows c in
  (negb (occ =? 0)%N && negb (C.CAPACITY <? occ)%N &&
   (state_at rows c =? 3)%N && negb (C.MAX_PAYLOAD <? n)%N && negb (cap <? n)%N)%bool.

Ltac reduce_test := cbn [bool_to_N N.eqb].
Ltac test_branch := reduce_test; erewrite branch_exec; [|reflexivity]; clean.

Tactic Notation "invoke" uconstr(H) "using" tactic3(t) :=
  reduce_test; erewrite seq_exec; [|eapply eval_stage0_fuel_mono; [|eapply H; t]; lia].

Ltac load_byte b len size bytes M :=
  reduce_test; erewrite seq_exec; [|step; clean; cbn [with_slots st_regs nth]; try rewrite M; step; rewrite (readable b len _ size) by lia;
                       step; clean; cbn [with_slots st_mem]; rewrite bytes by lia; reflexivity].

Theorem can_take st b len wr p c cap rows :
  st_regs st 1 = VInt p -> st_regs st 2 = VInt c ->
  st_regs st 3 = span b len wr -> st_regs st 4 = VInt cap ->
  1024 <= len -> represents st b rows ->
  inspect 128 service_CanTake st = returned st (permits_take rows p c cap).
Proof.
  intros P Q M A size bytes. unfold inspect, service_CanTake, permits_take, C.CAPACITY, C.MAX_PAYLOAD.
  rewrite enter_frame.
  invoke (occupancy_exec _ p c) using assumption.
  test_branch. destruct (C.scan_occupancy p c =? 0)%N; [reflexivity|].
  test_branch. destruct (64 <? C.scan_occupancy p c)%N; [reflexivity|].
  invoke (slot_exec _ _ _ c) using assumption.
  advance. test_branch. fold (slot c).
  pose proof (slot_bound c) as bound. rewrite (proj2 (N.ltb_ge _ _) bound).
  load_byte b len size bytes M.
  advance. invoke (tag_exec _ _ _ (state_at rows c)) using reflexivity.
  test_branch. rewrite accepted_tag.
  destruct (state_at rows c =? 3)%N; [|reflexivity].
  reduce_test. advance.
  invoke (read_exec _ b len wr (slot c + 8)%N rows) using (first [assumption|reflexivity|lia]).
  advance. test_branch. fold (length_at rows c).
  destruct (4096 <? length_at rows c)%N; [reflexivity|].
  reduce_test. erewrite branch_exec; [|clean; cbn [with_slots st_regs]; rewrite A; reflexivity]. clean.
  destruct (cap <? length_at rows c)%N; reflexivity.
Qed.

Definition permits_submit rows generation p c gen req op extent n :=
  (negb (generation =? 0)%N && (gen =? generation)%N && negb (C.OPERATION_COUNT <=? op)%N &&
   negb (extent <? n)%N && negb (C.payload_limit op <? n)%N &&
   negb (C.CAPACITY <=? C.scan_occupancy p c)%N &&
   negb (C.represented_live_id_scan p c rows req) &&
   negb (C.scan_state_live (state_at rows p)))%bool.

Theorem can_submit st b len wr generation p c gen req op extent n rows :
  st_regs st 0 = VInt generation -> st_regs st 1 = VInt p -> st_regs st 2 = VInt c ->
  st_regs st 3 = span b len wr -> st_regs st 4 = VInt gen -> st_regs st 5 = VInt req ->
  st_regs st 6 = VInt op -> st_regs st 7 = VInt extent -> st_regs st 8 = VInt n ->
  1024 <= len -> represents st b rows ->
  inspect 128 service_CanSubmit st = returned st (permits_submit rows generation p c gen req op extent n).
Proof.
  intros G P Q M A R O E L size bytes.
  unfold inspect, service_CanSubmit, permits_submit, C.OPERATION_COUNT, C.CAPACITY.
  rewrite enter_frame.
  reduce_test. erewrite branch_exec; [|clean; cbn [with_slots st_regs]; rewrite G; reflexivity]. clean.
  destruct (generation =? 0)%N; [reflexivity|].
  reduce_test. erewrite branch_exec; [|clean; cbn [with_slots st_regs]; rewrite G, A; reflexivity]. clean.
  destruct (gen =? generation)%N; [|reflexivity].
  reduce_test. erewrite branch_exec; [|clean; cbn [with_slots st_regs]; rewrite O; reflexivity]. clean.
  destruct (5 <=? op)%N; [reflexivity|].
  invoke (limit_exec _ op) using assumption.
  reduce_test. erewrite branch_exec; [|clean; cbn [with_slots st_regs]; rewrite E, L; reflexivity]. clean.
  destruct (extent <? n)%N; [reflexivity|].
  reduce_test. erewrite branch_exec; [|clean; cbn [with_slots st_regs]; rewrite L; reflexivity]. clean.
  destruct (C.payload_limit op <? n)%N; [reflexivity|].
  invoke (occupancy_exec _ p c) using assumption.
  test_branch. destruct (64 <=? C.scan_occupancy p c)%N; [reflexivity|].
  invoke (scan_call _ b len wr p c req rows) using assumption.
  test_branch. destruct (C.represented_live_id_scan p c rows req); [reflexivity|].
  invoke (slot_exec _ _ _ p) using assumption.
  advance. test_branch. fold (slot p).
  pose proof (slot_bound p) as bound. rewrite (proj2 (N.ltb_ge _ _) bound).
  load_byte b len size bytes M.
  advance. invoke (tag_exec _ _ _ (state_at rows p)) using reflexivity.
  test_branch. rewrite free_tag.
  destruct (C.scan_state_live (state_at rows p)); reflexivity.
Qed.

Definition tail_free rows r :=
  (C.ring_occupancy (C.rg_prod r) (C.rg_cons r) < C.CAPACITY)%N ->
  C.scan_state_live (state_at rows (C.rg_prod r)) = false.

Theorem submission_law rows r gen req op extent n src :
  C.ring_wf r -> C.live_id_metadata_represents r rows -> tail_free rows r ->
  (permits_submit rows (C.rg_gen r) (C.rg_prod r) (C.rg_cons r) gen req op extent n &&
     C.vw_read src && (n <=? C.vw_len src)%N)%bool =
  C.can_submit_with_limit C.payload_limit r gen req op src extent n.
Proof.
  intros wf repr free.
  unfold permits_submit, C.can_submit_with_limit.
  rewrite C.represented_live_id_scan_exact by assumption.
  rewrite C.scan_occupancy_exact by apply wf.
  apply Bool.eq_true_iff_eq.
  rewrite !Bool.andb_true_iff, !Bool.negb_true_iff, !N.leb_gt, !N.ltb_ge, !N.ltb_lt, !N.leb_le.
  unfold tail_free in free. intuition.
Qed.

Definition head_ready rows r :=
  match C.rg_queue r with
  | [] => True
  | item :: _ =>
      state_at rows (C.rg_cons r) = 3%N /\
      length_at rows (C.rg_cons r) = N.of_nat (length (C.it_bytes item)) /\
      (N.of_nat (length (C.it_bytes item)) <= C.MAX_PAYLOAD)%N
  end.

Theorem retrieval_law rows r cap dst n req :
  C.ring_wf r -> head_ready rows r ->
  let '(ok, _, _, _, _) := C.take_step r dst cap n req in
  (C.vw_read dst && C.vw_write dst && permits_take rows (C.rg_prod r) (C.rg_cons r) cap &&
   (length_at rows (C.rg_cons r) <=? C.vw_len dst)%N)%bool = ok.
Proof.
  intros [_ [bound [count [fit _]]]] H.
  unfold permits_take, C.take_step, head_ready in *.
  rewrite C.scan_occupancy_exact by assumption.
  rewrite (proj2 (N.ltb_ge _ _) fit), <- count.
  destruct (C.rg_queue r) as [|item tail].
  - cbn [length N.of_nat N.eqb negb andb]. now rewrite Bool.andb_false_r.
  - destruct H as [tag [len size]]. rewrite tag, len, (proj2 (N.ltb_ge _ _) size).
    cbn [length N.of_nat N.eqb negb andb].
    assert (neg : negb (cap <? N.of_nat (length (C.it_bytes item)))%N =
       (N.of_nat (length (C.it_bytes item)) <=? cap)%N).
    { apply Bool.eq_true_iff_eq. now rewrite Bool.negb_true_iff, N.ltb_ge, N.leb_le. }
    rewrite neg.
    destruct (_ && _ && _ && _)%bool; reflexivity.
Qed.

Record Buffer := buf { base : nat; size : nat; rd : bool; wr : bool }.
Definition view a := VCap (mkCapVal true (base a) (size a) (base a) (rd a) (wr a)).
Definition width a := N.of_nat (size a).
Definition clear_of a b :=
  ((N.of_nat (base a) + width a <=? N.of_nat (base b))%N ||
   (N.of_nat (base b) + width b <=? N.of_nat (base a))%N)%bool.

Definition service_out fuel body st inputs outputs :=
  let call := mkState (st_mem st) (fun r => nth r inputs (VInt 0)) (st_slots st) (st_loans st) in
  match eval_stage0 fuel service_calls body call with
  | Some (ResOk final) => Some (map (st_regs final) ([22;0;1;2] ++ outputs),
                                st_mem final, st_slots final, st_loans final)
  | _ => None end.

Definition service_result := service_out 160.

Definition unchanged st generation p c out :=
  Some (map VInt ([0;generation;p;c]%N ++ out), st_mem st, st_slots st, st_loans st).

Definition submit_allowed rows generation p c meta stage src gen req op extent n :=
  (rd meta && wr meta && negb (width meta <? 1024)%N &&
   rd stage && wr stage && negb (width stage <? 262144)%N && clear_of stage meta &&
   rd src && clear_of src meta && clear_of src stage &&
   negb (C.MAX_PAYLOAD <? n)%N && negb (extent <? n)%N && negb (width src <? n)%N &&
   permits_submit rows generation p c gen req op extent n)%bool.

Definition take_allowed rows p c meta stage dst cap :=
  (rd meta && wr meta && negb (width meta <? 1024)%N &&
   rd stage && negb (width stage <? 262144)%N && clear_of stage meta &&
   rd dst && wr dst && clear_of dst meta && clear_of dst stage &&
   permits_take rows p c cap && negb (width dst <? length_at rows c)%N &&
   (C.scan_meta_byte rows (slot c + 13) =? 0)%N)%bool.

Lemma join_flags x y :
  N.lor (bool_to_N x) (bool_to_N y) = bool_to_N (x || y).
Proof. destruct x,y; reflexivity. Qed.

Ltac entry_branch :=
  reduce_test; erewrite branch_exec; [|reflexivity]; clean;
  cbn [separated eval_expr eval_binop eval_unop with_slots st_regs nth view cap_tag cap_perm_read cap_perm_write cap_base cap_length andb];
  try rewrite join_flags.

Ltac require_bound e H :=
  entry_branch; destruct e eqn:H; [reflexivity|].

Definition sender g p c meta stage src gen req op extent n signal :=
  [VInt g; VInt p; VInt c; view meta; view stage; VInt gen; VInt req; VInt op;
   view src; VInt extent; VInt n; VInt signal].

Definition receiver g p c meta stage dst cap len id :=
  [VInt g; VInt p; VInt c; view meta; view stage; view dst; VInt cap; VInt len; VInt id].

Lemma submission_call st b len g p c gen req op extent n rows :
  st_regs st 0 = VInt g -> st_regs st 1 = VInt p -> st_regs st 2 = VInt c ->
  st_regs st 3 = span b len true -> st_regs st 5 = VInt gen -> st_regs st 6 = VInt req ->
  st_regs st 7 = VInt op -> st_regs st 9 = VInt extent -> st_regs st 10 = VInt n ->
  1024 <= len -> represents st b rows ->
  eval_stage0 129 service_calls (IRCall 13 [0;1;2;3;5;6;7;9;10] 43) st =
    Some (ResOk (reg st 43 (bool_to_N (permits_submit rows g p c gen req op extent n)))).
Proof.
  intros G P Q M A R O E L room bytes.
  apply (inspected_call 128 13 [0;1;2;3;5;6;7;9;10] 43 service_CanSubmit st _ eq_refl).
  eapply (can_submit _ b len true); assumption.
Qed.

Lemma retrieval_call st b len p c cap rows :
  st_regs st 1 = VInt p -> st_regs st 2 = VInt c ->
  st_regs st 3 = span b len true -> st_regs st 6 = VInt cap ->
  1024 <= len -> represents st b rows ->
  eval_stage0 129 service_calls (IRCall 14 [0;1;2;3;6] 42) st =
    Some (ResOk (reg st 42 (bool_to_N (permits_take rows p c cap)))).
Proof.
  intros P Q M A room bytes.
  apply (inspected_call 128 14 [0;1;2;3;6] 42 service_CanTake st _ eq_refl).
  eapply (can_take _ b len true); assumption.
Qed.

Ltac need e :=
  let H := fresh "valid" in entry_branch; destruct e eqn:H; [|reflexivity].

Ltac separate a b :=
  entry_branch; fold (width a); fold (width b); fold (clear_of a b);
  let H := fresh "apart" in destruct (clear_of a b) eqn:H; [|reflexivity].

Ltac need_room a limit H :=
  entry_branch; fold (width a); destruct (width a <? limit)%N eqn:H; [reflexivity|].

Theorem submit_refused st rows g p c meta stage src gen req op extent n signal :
  (1024 <= size meta -> represents st (base meta) rows) ->
  submit_allowed rows g p c meta stage src gen req op extent n = false ->
  service_result service_Submit st (sender g p c meta stage src gen req op extent n signal) [11] =
  unchanged st g p c [signal].
Proof.
  intros bytes denied.
  unfold submit_allowed, C.MAX_PAYLOAD in denied.
  unfold service_result, service_out, sender, service_Submit. rewrite enter_frame.
  need (rd meta). need (wr meta). need_room meta 1024%N M.
  need (rd stage). need (wr stage). need_room stage 262144%N SS.
  separate stage meta. need (rd src). separate src meta. separate src stage.
  require_bound (4096 <? n)%N bound.
  require_bound (extent <? n)%N fits.
  need_room src n fit.
  assert (room : 1024 <= size meta) by (unfold width in M; apply N.ltb_ge in M; lia).
  specialize (bytes room).
  assert (meta_span : view meta = span (base meta) (size meta) true).
  { unfold view, span. congruence. }
  invoke (submission_call _ (base meta) (size meta) g p c gen req op extent n rows)
    using (first [reflexivity|assumption]).
  test_branch.
  cbn [andb negb] in denied. rewrite denied. reflexivity.
Qed.

Lemma stage_bound pos : (C.slot_index pos * 4096 <= 258048)%N.
Proof.
  unfold C.slot_index, C.CAPACITY.
  pose proof (N.mod_lt pos 64 ltac:(discriminate)). lia.
Qed.

Theorem take_refused st rows g p c meta stage dst cap len id :
  (1024 <= size meta -> represents st (base meta) rows) ->
  take_allowed rows p c meta stage dst cap = false ->
  service_result service_Take st (receiver g p c meta stage dst cap len id) [7;8] =
  unchanged st g p c [len;id].
Proof.
  intros bytes denied.
  unfold take_allowed in denied.
  unfold service_result, service_out, receiver, service_Take. rewrite enter_frame.
  need (rd meta). need (wr meta). need_room meta 1024%N M.
  need (rd stage). need_room stage 262144%N SS.
  separate stage meta. need (rd dst). need (wr dst). separate dst meta. separate dst stage.
  assert (room : 1024 <= size meta) by (unfold width in M; apply N.ltb_ge in M; lia).
  specialize (bytes room).
  assert (meta_span : view meta = span (base meta) (size meta) true).
  { unfold view, span. congruence. }
  invoke (retrieval_call _ (base meta) (size meta) p c cap rows)
    using (first [reflexivity|assumption]).
  test_branch. destruct (permits_take rows p c cap) eqn:ok; [|reflexivity].
  unfold permits_take, C.MAX_PAYLOAD in ok.
  rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in ok.
  destruct ok as [[[_ tag] limit] fit]. apply N.eqb_eq in tag.
  invoke (slot_exec _ _ _ c) using reflexivity.
  advance. advance. test_branch. fold (slot c).
  pose proof (slot_bound c) as bound. rewrite (proj2 (N.ltb_ge _ _) bound).
  test_branch. rewrite (proj2 (N.ltb_ge _ _) (stage_bound c)).
  reduce_test. advance.
  invoke (read_exec _ (base meta) (size meta) true (slot c + 8)%N rows)
    using (first [reflexivity|assumption|lia]).
  advance. test_branch. fold (length_at rows c). rewrite limit.
  need_room dst (length_at rows c) roomy.
  test_branch. rewrite fit.
  invoke (read_exec _ (base meta) (size meta) true (slot c) rows)
    using (first [reflexivity|assumption|lia]).
  load_byte (base meta) (size meta) room bytes meta_span.
  advance.
  load_byte (base meta) (size meta) room bytes meta_span.
  advance.
  invoke (tag_exec _ _ _ (state_at rows c)) using reflexivity.
  rewrite tag. cbn [andb negb] in denied.
  destruct (C.scan_meta_byte rows (slot c + 13)) as [|readers]; [discriminate|].
  reflexivity.
Qed.

End NativeGuards.
