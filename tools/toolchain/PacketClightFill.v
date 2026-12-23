(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String Bool.Bool.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Require Import packet_authored_core packet_resources PacketAuthoredBinding PacketClight PacketClightMemory
  PacketClightRead PacketClightLink PacketClightCaller PacketClightLoop PacketClightDecision
  PacketClightGuards PacketClightHeader PacketClightDisjoint.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The [observed fill](PacketFill.ml) reloads the descriptor cursor for
   every byte. Preserve the two additions and the signed scaling. *)
Definition fill_test :=
  Ssequence (Ssequence (move_to 214%positive "__vos_typed_55_1" 45%positive ulong)
    (move_to 215%positive "__vos_typed_55_2" 54%positive ulong))
    (Sifthenelse (Ebinop Olt (Etempvar 214%positive ulong) (Etempvar 215%positive ulong) type_int32s)
      Sskip Sbreak).
Definition fill_delta :=
  Ebinop Omul (Ecast (Ebinop Oadd
    (Ebinop Oadd (Etempvar 219%positive ulong) (Etempvar 220%positive ulong) ulong)
    (Etempvar 221%positive ulong) ulong) slong) (Econst_long Int64.one slong) slong.
Definition fill_address :=
  Ssequence (move_to 216%positive "__vos_typed_55_3" 43%positive byte_pointer)
    (Ssequence (Ssequence (Ssequence (Ssequence (Ssequence
      (move_to 217%positive "__vos_typed_55_4" 48%positive span_type)
      (emit 218%positive (op "__vos_typed_55_5" [span_type; slong] field_type)
        [Etempvar 217%positive span_type; Econst_long Int64.zero slong]))
      (emit 219%positive (op "__vos_typed_55_6" [field_type] ulong) [Etempvar 218%positive field_type]))
      (move_to 220%positive "__vos_typed_55_7" 53%positive ulong))
      (move_to 221%positive "__vos_typed_55_8" 45%positive ulong))
      (emit 222%positive (op "__vos_typed_55_9" [byte_pointer; slong] byte_pointer)
        [Etempvar 216%positive byte_pointer; fill_delta])).
Definition fill_store := op "__vos_typed_55_11" [byte_pointer; byte_type] Tvoid.
Definition fill_write :=
  Ssequence fill_address (Ssequence (move_to 223%positive "__vos_typed_55_10" 51%positive byte_type)
    (Sbuiltin None fill_store [byte_pointer; byte_type]
      [Etempvar 222%positive byte_pointer; Etempvar 223%positive byte_type])).
Definition fill_increment :=
  Ssequence (move_to 224%positive "__vos_typed_55_12" 45%positive ulong)
    (Sset 45%positive (Ebinop Oadd (Etempvar 224%positive ulong) (Econst_int Int.one type_int32s) ulong)).
Definition fill_iteration := Ssequence fill_test fill_write.
Definition fill_loop := Sloop fill_iteration fill_increment.
Definition fill_temps :=
  [(224%positive, ulong); (223%positive, byte_type); (222%positive, byte_pointer);
   (221%positive, ulong); (220%positive, ulong); (219%positive, ulong);
   (218%positive, field_type); (217%positive, span_type); (216%positive, byte_pointer);
   (215%positive, ulong); (214%positive, ulong); (45%positive, ulong)].
Definition fill_function cp := mkfunction cp Tvoid cc_default
  [(43%positive, byte_pointer); (48%positive, span_type); (53%positive, ulong);
   (54%positive, ulong); (51%positive, byte_type)] [] fill_temps
  (Ssequence (Sset 45%positive (Econst_long Int64.zero ulong)) fill_loop).
Definition fill_call :=
  Scall None (Evar 55%positive (Tfunction [byte_pointer; span_type; ulong; ulong; byte_type] Tvoid cc_default))
    [Etempvar 395%positive byte_pointer; Etempvar 396%positive span_type;
     Econst_long Int64.zero ulong; Econst_long (word 8) ulong; Ecast (Econst_int Int.zero uint) byte_type].
Definition scrub_code :=
  Ssequence (Ssequence (move_to 395%positive "__vos_typed_94_30" 43%positive byte_pointer)
    (move_to 396%positive "__vos_typed_94_31" 61%positive span_type)) fill_call.

Definition fill_operations :=
  [(typed_builtin "__vos_typed_94_30" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_94_31" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_55_1" Move64, Move64);
   (typed_builtin "__vos_typed_55_2" Move64, Move64);
   (typed_builtin "__vos_typed_55_3" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_55_4" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_55_5" Advance, Advance);
   (typed_builtin "__vos_typed_55_6" Load64, Load64);
   (typed_builtin "__vos_typed_55_7" Move64, Move64);
   (typed_builtin "__vos_typed_55_8" Move64, Move64);
   (typed_builtin "__vos_typed_55_9" Advance, Advance);
   (typed_builtin "__vos_typed_55_10" Move32, Move32);
   (typed_builtin "__vos_typed_55_12" Move64, Move64)].

Definition implements_fill (ge : genv) cp :=
  (forall name sg kind m args v,
    In (EF_builtin name sg, kind) fill_operations ->
    interpret cp m kind args = Some v ->
    external_functions_sem name sg ge cp args m E0 v m) /\
  (forall m ptr x after, Int.zero_ext 8 x = x ->
    Mem.storev Mint8unsigned m ptr (Vint x) cp = Some after ->
    external_functions_sem "__vos_typed_55_11" (ef_sig fill_store) ge cp [ptr; Vint x] m E0 Vundef after).

Theorem fill_operation_types ef kind cp m args v :
  In (ef, kind) fill_operations -> interpret cp m kind args = Some v ->
  Val.has_argtype_list args (sig_args (ef_sig ef)) /\ Val.has_rettype v (sig_res (ef_sig ef)).
Proof.
  intros found ran. cbn [fill_operations In] in found.
  repeat destruct found as [same|found]; try contradiction; injection same as <- <-.
  all: first [exact (operation_types pass_byte Move32 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types pass_index Move64 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types pass_packet MoveCap cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types cursor_address Advance cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types load_cursor Load64 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)].
Qed.

Theorem fill_store_types cp m ptr x after :
  Int.zero_ext 8 x = x ->
  Mem.storev Mint8unsigned m ptr (Vint x) cp = Some after ->
  Val.has_argtype_list [ptr; Vint x] (sig_args (ef_sig fill_store)) /\
  Val.has_rettype Vundef (sig_res (ef_sig fill_store)).
Proof. destruct ptr; try discriminate. intros byte stored. split; repeat constructor. exact (eq_sym byte). Qed.

Section Steps.
Context (p : Clight.program) (f : function).
Let ge := globalenv p.
Let cp := comp_of f.
Let main := comp_of_main p.
Context (laws : implements_fill ge cp).

Local Definition steps g code le m last after :=
  forall k, star (step2 main) ge (State g code k empty_env le m) E0 (State g Sskip k empty_env last after).

Lemma compose g a b le m mid next last after :
  steps g a le m mid next -> steps g b mid next last after -> steps g (Ssequence a b) le m last after.
Proof.
  intros first second k. eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply first | |reflexivity].
  eapply star_left; [apply step_skip_seq |apply second |reflexivity].
Qed.

Lemma fill_builtin g m le dst name ts result kind args vs v :
  comp_of g = cp -> In (op name ts result, kind) fill_operations ->
  eval_exprlist ge empty_env cp le m args ts vs -> interpret cp m kind vs = Some v ->
  steps g (Sbuiltin (Some dst) (op name ts result) ts args) le m (PTree.set dst v le) m.
Proof.
  intros same found evaluated ran k. apply star_one.
  eapply step_builtin with (optid := Some dst) (vres := v).
  - rewrite same. exact evaluated.
  - assert (dispatch : external_call (op name ts result) =
        external_functions_sem name (signature_of_type ts result cc_default)).
    { cbn [fill_operations In] in found.
      repeat destruct found as [eq|found]; try contradiction;
        unfold typed_builtin, op in eq; injection eq as <- _ _; reflexivity. }
    rewrite dispatch, same. eapply (proj1 laws); [exact found |exact ran].
  - reflexivity.
Qed.

Ltac token := cbn [fill_operations In]; repeat (first [left; reflexivity |right]).
Ltac long_cast := cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity.
Ltac lookup := repeat rewrite PTree.gso by discriminate; first [apply PTree.gss |eassumption].

Lemma copy_cap g m le dst name src t b ofs :
  comp_of g = cp -> In (op name [t] t, MoveCap) fill_operations ->
  PTree.get src le = Some (Vptr b ofs) -> sem_cast (Vptr b ofs) t t m = Some (Vptr b ofs) ->
  steps g (move_to dst name src t) le m (PTree.set dst (Vptr b ofs) le) m.
Proof.
  intros same found arg cast. eapply fill_builtin with (vs := [Vptr b ofs]); [exact same |exact found | |reflexivity].
  eapply eval_Econs; [apply eval_Etempvar; exact arg |exact cast |apply eval_Enil].
Qed.

Let helper := fill_function cp.
Lemma copy_long m le dst name src n :
  In (op name [ulong] ulong, Move64) fill_operations ->
  PTree.get src le = Some (Vlong (word n)) ->
  steps helper (move_to dst name src ulong) le m (PTree.set dst (Vlong (word n)) le) m.
Proof.
  intros found arg. eapply fill_builtin with (vs := [Vlong (word n)]); [reflexivity |exact found | |reflexivity].
  eapply eval_Econs; [apply eval_Etempvar; exact arg |long_cast |apply eval_Enil].
Qed.

Lemma delta_value m le base i :
  represented base -> represented i ->
  PTree.get 219%positive le = Some (Vlong (word base)) ->
  PTree.get 220%positive le = Some (Vlong Int64.zero) ->
  PTree.get 221%positive le = Some (Vlong (word i)) ->
  eval_expr ge empty_env cp le m fill_delta (Vlong (word (base + i))).
Proof.
  intros rb ri cursor offset idx.
  assert (sum : Int64.add (word base) (word i) = word (base + i)).
  { unfold word. rewrite Int64.add_unsigned, (Int64.unsigned_repr _ rb), (Int64.unsigned_repr _ ri),
      Nat2Z.inj_add. reflexivity. }
  eapply eval_Ebinop with (v1 := Vlong (word (base + i))) (v2 := Vlong Int64.one).
  - eapply eval_Ecast with (v1 := Vlong (word (base + i))); [|long_cast].
    eapply eval_Ebinop with (v1 := Vlong (word base)) (v2 := Vlong (word i)).
    + eapply eval_Ebinop; [apply eval_Etempvar; exact cursor |apply eval_Etempvar; exact offset |].
      cbn. unfold sem_binarith, sem_cast. cbn.
      destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) (Int64.add_zero (word base))).
    + apply eval_Etempvar. exact idx.
    + cbn. unfold sem_binarith, sem_cast. cbn.
      destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) sum).
  - apply eval_Econst_long.
  - cbn. unfold sem_mul, sem_binarith, sem_cast. cbn.
    destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) (Int64.mul_one (word (base + i)))).
Qed.
(* One loop iteration. *)
Context (b d : block) (doff : ptrofs) (arena : N) (base : nat).
Let backing := Vptr b (Ptrofs.repr (Z.of_N arena)).
Let descriptor := Vptr d doff.
Let start := (arena + N.of_nat base)%N.

Definition ready le i :=
  PTree.get 43%positive le = Some backing /\ PTree.get 48%positive le = Some descriptor /\
  PTree.get 53%positive le = Some (Vlong Int64.zero) /\ PTree.get 54%positive le = Some (Vlong (word 8)) /\
  PTree.get 51%positive le = Some (Vint Int.zero) /\ PTree.get 45%positive le = Some (Vlong (word i)).

Definition checked le i :=
  PTree.set 215%positive (Vlong (word 8)) (PTree.set 214%positive (Vlong (word i)) le).

Lemma check_steps m le i k : i <= 8 -> ready le i ->
  star (step2 main) ge (State helper fill_test k empty_env le m) E0
    (State helper (if i <? 8 then Sskip else Sbreak) k empty_env (checked le i) m).
Proof.
  intros bound [_ [_ [_ [count [_ index]]]]].
  assert (moves : steps helper (Ssequence (move_to 214%positive "__vos_typed_55_1" 45%positive ulong)
    (move_to 215%positive "__vos_typed_55_2" 54%positive ulong)) le m (checked le i) m).
  { unfold checked. eapply compose.
    - apply copy_long with (n := i); [token |exact index].
    - apply copy_long with (n := 8); [token |lookup]. }
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply moves | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  apply star_one. eapply step_ifthenelse with (v1 := Val.of_bool (i <? 8)).
  - eapply eval_Ebinop with (v1 := Vlong (word i)) (v2 := Vlong (word 8)).
    + apply eval_Etempvar. unfold checked. lookup.
    + apply eval_Etempvar. apply PTree.gss.
    + rewrite <- (unsigned_lt _ _ (small_word i ltac:(lia)) (small_word 8 ltac:(lia))).
      cbn. unfold sem_binarith, sem_cast. cbn. destruct Archi.ptr64; reflexivity.
  - destruct (i <? 8); reflexivity.
Qed.

Lemma increment_steps m le i : i < 8 -> ready le i ->
  exists last, steps helper fill_increment le m last m /\ ready last (S i).
Proof.
  intros inside [src [dst [zero [count [byte index]]]]].
  exists (PTree.set 45%positive (Vlong (word (S i))) (PTree.set 224%positive (Vlong (word i)) le)).
  split; [|repeat split; lookup].
  eapply compose.
  - apply copy_long with (n := i); [token |assumption].
  - intro k. apply star_one. apply step_set.
    eapply eval_Ebinop with (v1 := Vlong (word i)) (v2 := Vint Int.one).
    + apply eval_Etempvar. apply PTree.gss.
    + apply eval_Econst_int.
    + cbn. unfold sem_binarith, sem_cast. cbn.
      destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; try lia; destruct Archi.ptr64; reflexivity.
Qed.

Lemma write_steps m after le i :
  Archi.ptr64 = true -> (arena + N.of_nat (base + i) < 2 ^ 36)%N ->
  i < 8 -> ready le i ->
  Mem.loadv Mint64 m descriptor cp = Some (Vlong (word base)) ->
  store_byte b cp m (R.at_offset start i) 0 = Some after ->
  exists last, steps helper fill_write (checked le i) m last after /\ ready last i.
Proof.
  intros wide bound inside [src [dst [zero [count [byte index]]]]] cursor written.
  destruct (byte_pointer_offset _ _ _ b wide bound) as [address offset].
  unfold fill_write, fill_address, checked. eexists. split.
  - eapply compose.
    + eapply compose.
      * eapply copy_cap with (b := b) (ofs := Ptrofs.repr (Z.of_N arena)); [reflexivity |token |lookup |reflexivity].
      * repeat eapply compose.
        -- eapply copy_cap with (b := d) (ofs := doff); [reflexivity |token |lookup |reflexivity].
        -- eapply fill_builtin with (kind := Advance) (vs := [descriptor; Vlong Int64.zero])
             (v := descriptor); [reflexivity |token | |cbn; now rewrite Ptrofs.add_zero].
           eapply eval_Econs; [apply eval_Etempvar; lookup |reflexivity |].
           eapply eval_Econs; [apply eval_Econst_long |long_cast |apply eval_Enil].
        -- eapply fill_builtin with (kind := Load64) (vs := [descriptor]) (v := Vlong (word base));
             [reflexivity |token | |exact cursor].
           eapply eval_Econs; [apply eval_Etempvar; lookup |reflexivity |apply eval_Enil].
        -- apply copy_long with (n := 0); [token |lookup].
        -- apply copy_long with (n := i); [token |lookup].
        -- eapply fill_builtin with (kind := Advance) (vs := [backing; Vlong (word (base + i))])
             (v := advance b (Ptrofs.repr (Z.of_N arena)) (word (base + i))); [reflexivity |token | |reflexivity].
           eapply eval_Econs; [apply eval_Etempvar; lookup |reflexivity |].
           eapply eval_Econs with (v1 := Vlong (word (base + i))); [|long_cast |apply eval_Enil].
           apply delta_value; [unfold represented; change Int64.max_unsigned with 18446744073709551615%Z; lia
             |apply small_word; lia |lookup |lookup |lookup].
    + eapply compose.
      * eapply fill_builtin with (kind := Move32) (vs := [Vint Int.zero]) (v := Vint Int.zero);
          [reflexivity |token | |reflexivity].
        eapply eval_Econs; [apply eval_Etempvar; lookup |reflexivity |apply eval_Enil].
      * intro k. apply star_one. eapply step_builtin with (optid := None) (vres := Vundef)
          (vargs := [advance b (Ptrofs.repr (Z.of_N arena)) (word (base + i)); Vint Int.zero]).
        -- eapply eval_Econs; [apply eval_Etempvar; lookup |reflexivity |].
           eapply eval_Econs; [apply eval_Etempvar; lookup |reflexivity |apply eval_Enil].
        -- apply (proj2 laws); [reflexivity |]. rewrite address. unfold Mem.storev. rewrite offset.
           replace (Z.of_N arena + Z.of_nat (base + i))%Z with (Z.of_N (R.at_offset start i))
             by (unfold R.at_offset, start; lia).
           exact written.
        -- reflexivity.
  - cbn [set_opttemp]. repeat split; lookup.
Qed.
(* Execution of the complete loop. *)
Theorem fill_execution m after le :
  Archi.ptr64 = true -> (arena + N.of_nat base + 8 <= 2 ^ 36)%N -> d <> b ->
  Mem.loadv Mint64 m descriptor cp = Some (Vlong (word base)) ->
  stores b cp m start (fun _ => 0) 8 = Some after -> ready le 0 ->
  exists last, steps helper fill_loop le m last after.
Proof.
  intros wide bound other cursor stored initial.
  assert (reach : forall i current, i <= 8 -> stores b cp m start (fun _ => 0) i = Some current ->
    Mem.loadv Mint64 current descriptor cp = Some (Vlong (word base)) /\
    exists head, ready head i /\ forall k, star (step2 main) ge
      (State helper fill_loop k empty_env le m) E0 (State helper fill_loop k empty_env head current)).
  { induction i as [|i IH]; intros current inside prefix.
    - injection prefix as <-. split; [exact cursor |]. exists le. split; [assumption |intro; apply star_refl].
    - cbn [stores] in prefix.
      destruct (stores b cp m start (fun _ => 0) i) as [prev|] eqn:prior; [|discriminate].
      destruct (IH prev ltac:(lia) eq_refl) as (loaded & head & inv & runs).
      split.
      + unfold store_byte in prefix. unfold descriptor, Mem.loadv.
        rewrite (Mem.load_store_other _ _ _ _ _ _ _ prefix) by (left; exact other). exact loaded.
      + destruct (write_steps prev current head i wide ltac:(lia) inside inv loaded prefix)
          as (last & write & preserved).
        destruct (increment_steps current last i inside preserved) as (next & increment & updated).
        exists next. split; [exact updated |]. intro k.
        eapply star_trans; [apply runs | |reflexivity].
        eapply star_left; [apply step_loop | |reflexivity].
        eapply star_left; [apply step_seq | |reflexivity].
        pose proof (check_steps prev head i (Kseq fill_write (Kloop1 fill_iteration fill_increment k))
          ltac:(lia) inv) as test.
        rewrite (proj2 (Nat.ltb_lt i 8) inside) in test.
        eapply star_trans; [exact test | |reflexivity].
        eapply star_left; [apply step_skip_seq | |reflexivity].
        eapply star_trans; [apply write | |reflexivity].
        eapply star_left; [apply step_skip_or_continue_loop1; now left | |reflexivity].
        eapply star_trans; [apply increment | |reflexivity].
        apply star_one. apply step_skip_loop2. }
  destruct (reach 8 after ltac:(lia) stored) as (_ & head & inv & runs).
  exists (checked head 8). intro k. eapply star_trans; [apply runs | |reflexivity].
  eapply star_left; [apply step_loop | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply (check_steps after head 8 _ ltac:(lia) inv) | |reflexivity].
  eapply star_left; [apply step_break_seq | |reflexivity].
  apply star_one. apply step_break_loop1.
Qed.

Definition fill_definition :=
  exists prefix suffix,
    Ctypes.prog_defs p = (prefix ++ (55%positive, Gfun (Internal helper)) :: suffix)%list /\
    ~ In 55%positive (List.map fst suffix).

Definition arguments le := PTree.set 396%positive descriptor (PTree.set 395%positive backing le).
Definition fill_args := [backing; descriptor; Vlong Int64.zero; Vlong (word 8); Vint Int.zero].
Definition fill_regs :=
  PTree.set 51%positive (Vint Int.zero) (PTree.set 54%positive (Vlong (word 8))
    (PTree.set 53%positive (Vlong Int64.zero) (PTree.set 48%positive descriptor
      (PTree.set 43%positive backing (create_undef_temps fill_temps))))).

Theorem scrub_execution m after le :
  Archi.ptr64 = true -> (arena + N.of_nat base + 8 <= 2 ^ 36)%N -> d <> b -> fill_definition ->
  Mem.loadv Mint64 m descriptor cp = Some (Vlong (word base)) ->
  stores b cp m start (fun _ => 0) 8 = Some after ->
  PTree.get 43%positive le = Some backing -> PTree.get 61%positive le = Some descriptor ->
  steps f scrub_code le m (arguments le) after.
Proof.
  intros wide bound other (prefix & suffix & defs & unique) cursor stored source dst.
  eapply compose.
  - unfold arguments. eapply compose.
    + eapply copy_cap; [reflexivity |token |exact source |reflexivity].
    + eapply copy_cap; [reflexivity |token |lookup |reflexivity].
  - intro k.
    assert (linked : exists target, Genv.find_symbol ge 55%positive = Some target /\
      Genv.find_def ge target = Some (Gfun (Internal helper))).
    { apply (proj1 (Genv.find_def_symbol p 55%positive (Gfun (Internal helper)))).
      eapply (prog_defmap_unique p prefix _ _ suffix); assumption. }
    destruct linked as [target [symbol definition]].
    assert (found : Genv.find_funct ge (Vptr target Ptrofs.zero) = Some (Internal helper)).
    { unfold Genv.find_funct, Genv.find_funct_ptr. rewrite definition.
      destruct Ptrofs.eq_dec; [reflexivity |contradiction]. }
    assert (intra : Genv.type_of_call cp cp <> Genv.CrossCompartmentCall).
    { rewrite Genv.type_of_call_same_cp. discriminate. }
    eapply star_left with (t1 := E0) (t2 := E0); [| |reflexivity].
    + eapply step_call with (vf := Vptr target Ptrofs.zero) (m' := m) (vargs := fill_args).
      * reflexivity.
      * eapply eval_Elvalue; [apply eval_Evar_global; [reflexivity |exact symbol |] |apply deref_loc_reference; reflexivity].
        unfold Genv.allowed_addrof, Genv.allowed_addrof_b. now rewrite symbol, definition.
      * eapply eval_Econs; [apply eval_Etempvar; unfold arguments; lookup |reflexivity |].
        eapply eval_Econs; [apply eval_Etempvar; apply PTree.gss |reflexivity |].
        eapply eval_Econs; [apply eval_Econst_long |long_cast |].
        eapply eval_Econs; [apply eval_Econst_long |long_cast |].
        eapply eval_Econs with (v1 := Vint Int.zero); [|reflexivity |apply eval_Enil].
        eapply eval_Ecast; [apply eval_Econst_int |reflexivity].
      * exact found.
      * reflexivity.
      * left. rewrite (Genv.find_funct_find_comp_in_genv _ _ found). change (flowsto cp cp). auto with comps.
      * contradiction.
      * apply call_trace_intra. exact intra.
      * change (comp_of (Internal helper)) with cp. fold cp. destruct cp_eq_dec; congruence.
    + assert (entered : function_entry2 ge helper fill_args m empty_env fill_regs m).
      { constructor.
        - constructor.
        - cbn. repeat constructor; cbn; intuition discriminate.
        - unfold list_disjoint. cbn. intros x y px py. intuition congruence.
        - constructor.
        - reflexivity. }
      eapply star_left; [apply step_internal_function; exact entered | |reflexivity].
      eapply star_left; [apply step_seq | |reflexivity].
      eapply star_left; [apply step_set; apply eval_Econst_long | |reflexivity].
      eapply star_left; [apply step_skip_seq | |reflexivity].
      destruct (fill_execution m after (PTree.set 45%positive (Vlong Int64.zero) fill_regs)
        wide bound other cursor stored ltac:(repeat split; reflexivity)) as [last run].
      eapply star_trans; [apply run | |reflexivity].
      eapply star_left; [apply step_skip_call with (m' := after); [exact I |reflexivity] | |reflexivity].
      apply star_one. eapply step_returnstate with (optid := None).
      * contradiction.
      * apply return_trace_intra. exact intra.
      * change (comp_of helper) with cp. fold cp. destruct cp_eq_dec; congruence.
Qed.
End Steps.

(* Compose [framing](PacketClightGuards.v#framing_execution), the actual
   clear and the [header through checksum](PacketClightHeader.v#header_to_decision).
   At a short or overlapping frame the clear is never entered. *)
Section Validator.
Context (p : Clight.program) (f : function) (b d s : block) (doff off : ptrofs)
  (arena : N) (inp : PacketInput).
Let ge := globalenv p.
Let cp := comp_of f.
Let main := comp_of_main p.
Let start := R.start arena (pi_destination inp).

Theorem framing_to_decision h m capacity before le k bad_frame bad_header bad_length reject tail :
  Archi.ptr64 = true -> fill_definition p f -> reader_definition p cp -> checksum_definition p cp ->
  implements_fill ge cp -> implements_guards ge cp -> implements_header ge cp -> implements_decision ge cp ->
  (arena + capacity <= 2 ^ 36)%N -> @R.initialized (bank b cp) h arena capacity inp before ->
  s <> b -> descriptor_stores cp s off (pi_packet inp) h m ->
  d <> b -> field_read cp d doff (pi_destination inp) m Layout.LengthField ->
  (Ptrofs.unsigned off + 16 <= Ptrofs.max_unsigned)%Z ->
  (Ptrofs.unsigned doff + 16 <= Ptrofs.max_unsigned)%Z ->
  disjoint_definition p cp -> implements_disjoint ge cp ->
  (8 <= pi_dst_len inp -> 4 <= pi_pkt_len inp ->
    field_read cp d doff (pi_destination inp) m Layout.LogicalBaseField) ->
  (framing_ok inp = true -> field_read cp d doff (pi_destination inp) m Layout.CursorField) ->
  (framing_ok inp = true -> pi_pkt_len inp <= List.length (pi_packet_bytes inp)) ->
  PTree.get 43%positive le = Some (Vptr b (Ptrofs.repr (Z.of_N arena))) ->
  PTree.get 64%positive le = Some (Vptr s off) -> PTree.get 61%positive le = Some (Vptr d doff) ->
  let call := decision reject tail in
  let guards := guard_code bad_header bad_length call in
  let cleared := Ssequence scrub_code (header_code (Ssequence widen_length guards)) in
  exists after last code continuation,
    stores b cp m start (fun _ => 0) (if framing_ok inp then 8 else 0) = Some after /\
    star (step2 main) ge (State f (framing_code bad_frame cleared) k empty_env le m) E0
      (State f code continuation empty_env last after) /\
    (forall id, In id [43%positive; 44%positive; 61%positive; 64%positive] ->
      PTree.get id last = PTree.get id le) /\
    match es_exited (eval_authored_core extracted_model inp) with
    | Some ExitFramingShort => code = bad_frame /\ continuation = Kseq cleared k /\ after = m
    | Some ExitBadMagicOrFlags =>
        code = bad_header /\ continuation = Kseq (length_code bad_length call) k
    | Some ExitLengthOutOfBounds => code = bad_length /\ continuation = Kseq call k
    | Some ExitChecksumRejected =>
        code = reject /\ continuation = Kseq tail k /\
        PTree.get 85%positive last = Some (octet (evaluate_checksum extracted_checksum inp))
    | Some (ExitAccepted count) =>
        code = Sskip /\ continuation = Kseq tail k /\ count = pi_raw_len inp /\
        copied_registers inp last /\
        PTree.get 85%positive last = Some (octet (evaluate_checksum extracted_checksum inp))
    | None => False
    end.
Proof.
  intros wide fill_link read_link check_link fill_laws guard_laws header_laws decision_laws
    bound entry other written separate dst_field pkt_bound dst_bound disjoint_link disjoint_laws
    dst_base cursor present ptr pkt dst call guards cleared.
  pose proof (coordinate _ _ _ _ _ _ Layout.LengthField written ltac:(discriminate)) as pkt_field.
  pose proof (length_after_scrub cp b s off _ m start 0 m other pkt_bound pkt_field eq_refl) as pl.
  pose proof (length_after_scrub cp b d doff _ m start 0 m separate dst_bound dst_field eq_refl) as dl.
  assert (sizes : represented (pi_dst_len inp) /\ represented (pi_pkt_len inp)).
  { destruct entry as [[_ fits_dst] [[_ fits_pkt] _]].
    unfold represented, pi_pkt_len, pi_dst_len.
    change Int64.max_unsigned with 18446744073709551615%Z. lia. }
  assert (apart : 8 <= pi_dst_len inp -> 4 <= pi_pkt_len inp ->
    disjoint_helper p f m (Vptr d doff) (Vptr s off) (Layout.disjoint_test (pi_destination inp) (pi_packet inp))).
  { intros enough full. destruct entry as [dst_layout [pkt_layout _]].
    apply (disjoint_execution p f m disjoint_laws b d doff s off _ _ capacity disjoint_link
      separate other pkt_bound dst_bound ltac:(lia) dst_layout pkt_layout dst_field pkt_field
      (dst_base enough full) (coordinate _ _ _ _ _ _ Layout.LogicalBaseField written ltac:(discriminate))).
    all: unfold pi_dst_len in enough; unfold pi_pkt_len in full; lia. }
  destruct (framing_execution p f m guard_laws le inp s off d doff bad_frame cleared k dst pkt
    dl (fun _ => pl) (proj1 sizes) (proj2 sizes) apart) as (mid & keep & framed).
  destruct (framing_ok inp) eqn:ok.
  2: { exists m, mid, bad_frame, (Kseq cleared k). split; [reflexivity |]. split; [exact framed |].
       split; [intros id member; apply keep; cbn [In] in *; tauto |].
       rewrite binding_matches_five_exits. unfold classifier_exit. rewrite ok. repeat split. }
  set (next := arguments b d doff arena mid).
  assert (same : forall id, In id [43%positive; 44%positive; 61%positive; 64%positive] ->
      PTree.get id next = PTree.get id le).
  { intros id member. unfold next, arguments. rewrite !PTree.gso by (cbn [In] in member; intuition congruence).
    apply keep. cbn [In] in *. tauto. }
  destruct (header_to_decision p f b s off arena inp read_link decision_laws header_laws
    h m capacity before next d doff k bad_header bad_length reject tail wide check_link guard_laws
    bound entry other written separate dst_field pkt_bound dst_bound ok (present eq_refl)
    ltac:(rewrite same by (cbn [In]; tauto); assumption)
    ltac:(rewrite same by (cbn [In]; tauto); assumption)
    ltac:(rewrite same by (cbn [In]; tauto); assumption))
    as (after & last & code & continuation & stored & checked & preserved & verdict).
  set (base := N.to_nat (Layout.cursor (pi_destination inp))).
  assert (loaded : Mem.loadv Mint64 m (Vptr d doff) cp = Some (Vlong (word base))).
  { specialize (cursor eq_refl). unfold field_read, field_address in cursor.
    change (Z.of_N (Layout.descriptor_field_offset Layout.CursorField)) with 0%Z in cursor.
    rewrite Z.add_0_r in cursor. exact cursor. }
  assert (limit : (arena + N.of_nat base + 8 <= 2 ^ 36)%N).
  { unfold framing_ok in ok. rewrite !andb_true_iff, !Nat.leb_le in ok.
    destruct entry as [[_ fits] _]. unfold pi_dst_len in ok. unfold base. lia. }
  assert (clear : steps p f scrub_code mid m next after).
  { eapply scrub_execution with (base := base); [exact fill_laws |exact wide |exact limit |exact separate
      |exact fill_link |exact loaded | | |].
    - unfold base. rewrite N2Nat.id. exact stored.
    - rewrite keep by (cbn [In]; tauto). exact ptr.
    - rewrite keep by (cbn [In]; tauto). exact dst. }
  exists after, last, code, continuation. split; [exact stored |]. split.
  - eapply star_trans; [exact framed | |reflexivity].
    eapply star_left; [apply step_seq | |reflexivity].
    eapply star_trans; [apply clear | |reflexivity].
    eapply star_left; [apply step_skip_seq |exact checked |reflexivity].
  - split.
    + intros id member. rewrite preserved by exact member. now apply same.
    + destruct (es_exited (eval_authored_core extracted_model inp)) as [[]|]; tauto.
Qed.
End Validator.
