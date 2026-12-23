(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String Bool.Bool.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Require Import packet_authored_core packet_resources PacketAuthoredBinding PacketClight PacketClightMemory
  PacketClightRead PacketClightLink PacketClightCaller PacketClightLoop PacketClightDecision
  PacketClightGuards PacketClightHeader PacketClightDisjoint PacketClightFill PacketClightReject.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The [writer observation](PacketFill.ml) covers the entire helper
   and the first four statements after the checksum comparison. *)
Definition writer_delta :=
  Ebinop Omul (Ecast (Ebinop Oadd (Etempvar 210%positive ulong)
    (Etempvar 211%positive ulong) ulong) slong) (Econst_long Int64.one slong) slong.
Definition writer_store := op "__vos_typed_52_8" [byte_pointer; byte_type] Tvoid.
Definition writer_body :=
  Ssequence (Ssequence (move_to 207%positive "__vos_typed_52_1" 43%positive byte_pointer)
    (Ssequence (Ssequence (Ssequence (Ssequence
      (move_to 208%positive "__vos_typed_52_2" 48%positive span_type)
      (offset_to 209%positive "__vos_typed_52_3" 208%positive span_type field_type 0))
      (emit 210%positive (op "__vos_typed_52_4" [field_type] ulong) [Etempvar 209%positive field_type]))
      (move_to 211%positive "__vos_typed_52_5" 49%positive ulong))
      (emit 212%positive (op "__vos_typed_52_6" [byte_pointer; slong] byte_pointer)
        [Etempvar 207%positive byte_pointer; writer_delta])))
    (Ssequence (move_to 213%positive "__vos_typed_52_7" 51%positive byte_type)
      (Sbuiltin None writer_store [byte_pointer; byte_type]
        [Etempvar 212%positive byte_pointer; Etempvar 213%positive byte_type])).
Definition writer_temps :=
  [(213%positive, byte_type); (212%positive, byte_pointer); (211%positive, ulong);
   (210%positive, ulong); (209%positive, field_type); (208%positive, span_type); (207%positive, byte_pointer)].
Definition writer cp := mkfunction cp Tvoid cc_default
  [(43%positive, byte_pointer); (48%positive, span_type); (49%positive, ulong); (51%positive, byte_type)]
  [] writer_temps writer_body.
Definition writer_definition (p : Clight.program) cp :=
  exists prefix suffix,
    Ctypes.prog_defs p = (prefix ++ (52%positive, Gfun (Internal (writer cp))) :: suffix)%list /\
    ~ In 52%positive (List.map fst suffix).

Definition write_name i j := "__vos_typed_94_" ++ decimal (117 + 3 * i + j).
Definition write_id i j := Pos.of_nat (473 + 3 * i + j).
Definition write_moves i :=
  [(typed_builtin (write_name i 0) MoveCap, MoveCap);
   (typed_builtin (write_name i 1) MoveCap, MoveCap);
   (typed_builtin (write_name i 2) Move32, Move32)].
Definition writer_ops :=
  ([(typed_builtin "__vos_typed_52_1" MoveCap, MoveCap);
    (typed_builtin "__vos_typed_52_2" MoveCap, MoveCap);
    (typed_builtin "__vos_typed_52_3" Advance, Advance);
    (typed_builtin "__vos_typed_52_4" Load64, Load64);
    (typed_builtin "__vos_typed_52_5" Move64, Move64);
    (typed_builtin "__vos_typed_52_6" Advance, Advance);
    (typed_builtin "__vos_typed_52_7" Move32, Move32)] ++
    flat_map write_moves [0; 1; 2; 3])%list.

Definition write_call i :=
  Scall None (Evar 52%positive (Tfunction [byte_pointer; span_type; ulong; byte_type] Tvoid cc_default))
    [Etempvar (write_id i 0) byte_pointer; Etempvar (write_id i 1) span_type;
     Econst_long (word i) ulong; Etempvar (write_id i 2) byte_type].
Definition write_one i src :=
  Ssequence (Ssequence (move_to (write_id i 0) (write_name i 0) 43%positive byte_pointer)
    (Ssequence (move_to (write_id i 1) (write_name i 1) 61%positive span_type)
               (move_to (write_id i 2) (write_name i 2) src byte_type))) (write_call i).
Definition write_header tail :=
  Ssequence (write_one 0 82%positive) (Ssequence (write_one 1 78%positive)
    (Ssequence (write_one 2 83%positive) (Ssequence (write_one 3 84%positive) tail))).

Definition implements_writer (ge : genv) cp :=
  (forall name sg kind m args v,
    In (EF_builtin name sg, kind) writer_ops ->
    interpret cp m kind args = Some v ->
    external_functions_sem name sg ge cp args m E0 v m) /\
  (forall m ptr x after, Int.zero_ext 8 x = x ->
    Mem.storev Mint8unsigned m ptr (Vint x) cp = Some after ->
    external_functions_sem "__vos_typed_52_8" (ef_sig writer_store) ge cp [ptr; Vint x] m E0 Vundef after).

Theorem writer_operation_types ef kind cp m args v :
  In (ef, kind) writer_ops -> interpret cp m kind args = Some v ->
  Val.has_argtype_list args (sig_args (ef_sig ef)) /\ Val.has_rettype v (sig_res (ef_sig ef)).
Proof.
  intros found ran.
  assert (same : ef_sig ef = ef_sig (typed_builtin "" kind)).
  { cbn [writer_ops write_moves flat_map app In] in found.
    repeat destruct found as [eq|found]; try contradiction; injection eq as <- <-; reflexivity. }
  rewrite same. destruct kind.
  all: first [exact (operation_types pass_byte Move32 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types pass_index Move64 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types pass_packet MoveCap cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types cursor_address Advance cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types load_cursor Load64 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types load_octet Load8 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)].
Qed.

Theorem writer_store_types cp m ptr x after :
  Int.zero_ext 8 x = x ->
  Mem.storev Mint8unsigned m ptr (Vint x) cp = Some after ->
  Val.has_argtype_list [ptr; Vint x] (sig_args (ef_sig writer_store)) /\
  Val.has_rettype Vundef (sig_res (ef_sig writer_store)).
Proof. exact (fill_store_types cp m ptr x after). Qed.

Section Writes.
Context (p : Clight.program) (f : function).
Let ge := globalenv p.
Let cp := comp_of f.
Let main := comp_of_main p.
Let helper := writer cp.
Context (laws : implements_writer ge cp).
Local Abbreviation steps := (PacketClightFill.steps p).

Lemma writer_builtin g m le dst name ts result kind args vs v :
  comp_of g = cp -> In (op name ts result, kind) writer_ops ->
  eval_exprlist ge empty_env cp le m args ts vs -> interpret cp m kind vs = Some v ->
  steps g (Sbuiltin (Some dst) (op name ts result) ts args) le m (PTree.set dst v le) m.
Proof.
  intros same found evaluated ran k. apply star_one.
  eapply step_builtin with (optid := Some dst) (vres := v).
  - rewrite same. exact evaluated.
  - assert (dispatch : external_call (op name ts result) =
        external_functions_sem name (signature_of_type ts result cc_default)).
    { cbn [writer_ops write_moves flat_map app In] in found.
      repeat destruct found as [eq|found]; try contradiction;
        unfold typed_builtin, op in eq; injection eq as <- _ _; reflexivity. }
    rewrite dispatch, same. eapply (proj1 laws); [exact found |exact ran].
  - reflexivity.
Qed.

Ltac writer_token := cbn [writer_ops write_moves flat_map app In]; repeat (first [left; reflexivity |right]).
Ltac hit := repeat rewrite PTree.gso by discriminate; first [apply PTree.gss |eassumption].
Ltac as_long := cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity.

Lemma writer_byte g m le dst name src n :
  comp_of g = cp -> In (op name [byte_type] byte_type, Move32) writer_ops ->
  PTree.get src le = Some (octet n) -> n < 256 ->
  steps g (move_to dst name src byte_type) le m (PTree.set dst (octet n) le) m.
Proof.
  intros same found byte small. eapply writer_builtin with (vs := [octet n]); [exact same|exact found| |].
  - eapply eval_Econs; [apply eval_Etempvar; exact byte|now apply cast_byte|apply eval_Enil].
  - unfold octet. cbn [interpret]. destruct Int.eq_dec as [|wrong]; [reflexivity|].
    exfalso. apply wrong. symmetry. now apply byte_cast.
Qed.

Context (b d : block) (arena : N) (base : nat).
Let backing := Vptr b (Ptrofs.repr (Z.of_N arena)).
Let descriptor := Vptr d Ptrofs.zero.
Let start := (arena + N.of_nat base)%N.
Definition writer_regs i n :=
  PTree.set 51%positive (octet n) (PTree.set 49%positive (Vlong (word i))
    (PTree.set 48%positive descriptor (PTree.set 43%positive backing (create_undef_temps writer_temps)))).

Theorem writer_execution m after i n :
  Archi.ptr64 = true -> (arena + N.of_nat (base + i) < 2 ^ 36)%N -> n < 256 ->
  Mem.loadv Mint64 m descriptor cp = Some (Vlong (word base)) ->
  store_byte b cp m (R.at_offset start i) n = Some after ->
  exists last, steps helper writer_body (writer_regs i n) m last after.
Proof.
  intros wide bound small cursor stored.
  destruct (byte_pointer_offset _ _ _ b wide bound) as [address offset].
  assert (sum : Int64.add (word base) (word i) = word (base + i)).
  { unfold word. rewrite Int64.add_unsigned, !Int64.unsigned_repr, Nat2Z.inj_add
      by (change Int64.max_unsigned with 18446744073709551615%Z; lia). reflexivity. }
  unfold writer_body, writer_regs, offset_to. eexists. repeat eapply compose.
  - eapply writer_builtin with (kind := MoveCap) (vs := [backing]) (v := backing);
      [reflexivity|writer_token| |reflexivity].
    eapply eval_Econs; [apply eval_Etempvar; hit|reflexivity|apply eval_Enil].
  - eapply writer_builtin with (kind := MoveCap) (vs := [descriptor]) (v := descriptor);
      [reflexivity|writer_token| |reflexivity].
    eapply eval_Econs; [apply eval_Etempvar; hit|reflexivity|apply eval_Enil].
  - eapply writer_builtin with (kind := Advance) (vs := [descriptor; Vlong Int64.zero])
      (v := descriptor); [reflexivity|writer_token| |cbn; now rewrite Ptrofs.add_zero].
    eapply eval_Econs; [apply eval_Etempvar; hit|reflexivity|].
    eapply eval_Econs; [apply eval_Econst_long|as_long|apply eval_Enil].
  - eapply writer_builtin with (kind := Load64) (vs := [descriptor]) (v := Vlong (word base));
      [reflexivity|writer_token| |exact cursor].
    eapply eval_Econs; [apply eval_Etempvar; hit|reflexivity|apply eval_Enil].
  - eapply writer_builtin with (kind := Move64) (vs := [Vlong (word i)]) (v := Vlong (word i));
      [reflexivity|writer_token| |reflexivity].
    eapply eval_Econs; [apply eval_Etempvar; hit|as_long|apply eval_Enil].
  - eapply writer_builtin with (kind := Advance) (vs := [backing; Vlong (word (base + i))])
      (v := advance b (Ptrofs.repr (Z.of_N arena)) (word (base + i))); [reflexivity|writer_token| |reflexivity].
    eapply eval_Econs; [apply eval_Etempvar; hit|reflexivity|].
    eapply eval_Econs with (v1 := Vlong (word (base + i))); [|as_long|apply eval_Enil].
    eapply eval_Ebinop with (v1 := Vlong (word (base + i))) (v2 := Vlong Int64.one).
    + eapply eval_Ecast with (v1 := Vlong (word (base + i))); [|as_long].
      eapply eval_Ebinop; [apply eval_Etempvar; hit|apply eval_Etempvar; hit|].
      cbn. unfold sem_binarith, sem_cast. cbn.
      destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) sum).
    + apply eval_Econst_long.
    + cbn. unfold sem_mul, sem_binarith, sem_cast. cbn.
      destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) (Int64.mul_one (word (base + i)))).
  - apply writer_byte with (n := n); [reflexivity|writer_token|hit|exact small].
  - intro k. apply star_one. eapply step_builtin with (optid := None) (vres := Vundef)
      (vargs := [advance b (Ptrofs.repr (Z.of_N arena)) (word (base + i)); octet n]).
    + eapply eval_Econs; [apply eval_Etempvar; hit|reflexivity|].
      eapply eval_Econs; [apply eval_Etempvar; hit|now apply cast_byte|apply eval_Enil].
    + apply (proj2 laws); [now apply byte_cast|]. rewrite address. unfold Mem.storev. rewrite offset.
      replace (Z.of_N arena + Z.of_nat (base + i))%Z with (Z.of_N (R.at_offset start i))
        by (unfold R.at_offset, start; lia).
      exact stored.
    + reflexivity.
Qed.

Lemma call_writer m after le i n :
  Archi.ptr64 = true -> (arena + N.of_nat (base + i) < 2 ^ 36)%N -> n < 256 ->
  writer_definition p cp ->
  Mem.loadv Mint64 m descriptor cp = Some (Vlong (word base)) ->
  store_byte b cp m (R.at_offset start i) n = Some after ->
  PTree.get (write_id i 0) le = Some backing ->
  PTree.get (write_id i 1) le = Some descriptor ->
  PTree.get (write_id i 2) le = Some (octet n) ->
  steps f (write_call i) le m le after.
Proof.
  intros wide bound small (prefix & suffix & defs & unique) cursor stored ptr dst byte k.
  assert (linked : exists target, Genv.find_symbol ge 52%positive = Some target /\
    Genv.find_def ge target = Some (Gfun (Internal helper))).
  { apply (proj1 (Genv.find_def_symbol p 52%positive (Gfun (Internal helper)))).
    eapply (prog_defmap_unique p prefix _ _ suffix); assumption. }
  destruct linked as [target [symbol definition]].
  assert (found : Genv.find_funct ge (Vptr target Ptrofs.zero) = Some (Internal helper)).
  { unfold Genv.find_funct, Genv.find_funct_ptr. rewrite definition.
    destruct Ptrofs.eq_dec; [reflexivity |contradiction]. }
  assert (intra : Genv.type_of_call cp cp <> Genv.CrossCompartmentCall).
  { rewrite Genv.type_of_call_same_cp. discriminate. }
  eapply star_left with (t1 := E0) (t2 := E0); [| |reflexivity].
  - eapply step_call with (vf := Vptr target Ptrofs.zero) (m' := m) (vargs := [backing; descriptor; Vlong (word i); octet n]).
    + reflexivity.
    + eapply eval_Elvalue; [apply eval_Evar_global; [reflexivity |exact symbol |] |apply deref_loc_reference; reflexivity].
      unfold Genv.allowed_addrof, Genv.allowed_addrof_b. fold ge. now rewrite symbol, definition.
    + eapply eval_Econs; [apply eval_Etempvar; exact ptr |reflexivity |].
      eapply eval_Econs; [apply eval_Etempvar; exact dst |reflexivity |].
      eapply eval_Econs; [apply eval_Econst_long |as_long |].
      eapply eval_Econs; [apply eval_Etempvar; exact byte |now apply cast_byte |apply eval_Enil].
    + exact found.
    + reflexivity.
    + left. fold ge. rewrite (Genv.find_funct_find_comp_in_genv _ _ found). change (flowsto cp cp). auto with comps.
    + contradiction.
    + apply call_trace_intra. exact intra.
    + change (comp_of (Internal helper)) with cp. fold cp. destruct cp_eq_dec; congruence.
  - assert (entered : function_entry2 ge helper ([backing; descriptor; Vlong (word i); octet n]) m empty_env (writer_regs i n) m).
    { constructor.
      - constructor.
      - cbn. repeat constructor; cbn; intuition discriminate.
      - unfold list_disjoint. cbn. intros x y px py. intuition congruence.
      - constructor.
      - reflexivity. }
    eapply star_left; [apply step_internal_function; exact entered | |reflexivity].
    destruct (writer_execution m after i n wide bound small cursor stored) as [last run].
    eapply star_trans; [apply run | |reflexivity].
    eapply star_left; [apply step_skip_call with (m' := after); [exact I |reflexivity] | |reflexivity].
    apply star_one. eapply step_returnstate with (optid := None).
    + contradiction.
    + apply return_trace_intra. exact intra.
    + change (comp_of helper) with cp. fold cp. destruct cp_eq_dec; congruence.
Qed.

Lemma one_write m after le i src n :
  Archi.ptr64 = true -> (arena + N.of_nat base + 4 <= 2 ^ 36)%N -> i < 4 -> n < 256 ->
  writer_definition p cp ->
  Mem.loadv Mint64 m descriptor cp = Some (Vlong (word base)) ->
  store_byte b cp m (R.at_offset start i) n = Some after ->
  PTree.get 43%positive le = Some backing -> PTree.get 61%positive le = Some descriptor ->
  In src [82%positive; 78%positive; 83%positive; 84%positive] -> PTree.get src le = Some (octet n) ->
  exists last, steps f (write_one i src) le m last after /\ retained le last.
Proof.
  intros wide bound inside small link cursor stored ptr dst member byte.
  assert (different : forall j, j < 3 ->
    ~ In (write_id i j) [43%positive; 44%positive; 61%positive; 64%positive; 78%positive;
                         74%positive; 83%positive; 82%positive; 84%positive]).
  { intros j hj. unfold write_id. cbn [In]. intros cases.
    repeat destruct cases as [eq|cases]; try contradiction;
      apply (f_equal Pos.to_nat) in eq; rewrite Nat2Pos.id in eq by lia; cbn in eq; lia. }
  assert (fresh : forall j, j < 3 -> src <> write_id i j).
  { intros j hj ->. apply (different j hj). cbn [In] in *; tauto. }
  assert (ids : write_id i 0 <> write_id i 1 /\ write_id i 0 <> write_id i 2 /\
      write_id i 1 <> write_id i 2 /\ 61%positive <> write_id i 0).
  { destruct i as [|[|[|[|i]]]]; try lia; repeat split; discriminate. }
  assert (moves : forall j kind, In (typed_builtin (write_name i j) kind, kind) (write_moves i) ->
      In (typed_builtin (write_name i j) kind, kind) writer_ops).
  { intros j kind found. apply in_or_app. right. apply in_flat_map. exists i. split; [cbn [In]; lia|exact found]. }
  eexists. split.
  - unfold write_one. eapply compose.
    + eapply compose.
      * eapply writer_builtin with (kind := MoveCap) (vs := [backing]) (v := backing);
          [reflexivity|apply (moves 0 MoveCap); now left| |reflexivity].
        eapply eval_Econs; [apply eval_Etempvar; exact ptr|reflexivity|apply eval_Enil].
      * eapply compose.
        -- eapply writer_builtin with (kind := MoveCap) (vs := [descriptor]) (v := descriptor);
             [reflexivity|apply (moves 1 MoveCap); right; now left| |reflexivity].
           eapply eval_Econs; [apply eval_Etempvar; rewrite PTree.gso by tauto; exact dst|reflexivity|apply eval_Enil].
        -- apply writer_byte with (n := n); [reflexivity|apply (moves 2 Move32); right; right; now left| |exact small].
           rewrite !PTree.gso by (apply fresh; lia). exact byte.
    + eapply call_writer with (n := n); [exact wide|lia|exact small|exact link|exact cursor|exact stored| | |];
        repeat rewrite PTree.gso by tauto; apply PTree.gss.
  - intros id found. repeat rewrite PTree.gso by
      (intro same; subst id; revert found; apply different; lia). reflexivity.
Qed.

Theorem header_writes m after le inp k tail :
  Archi.ptr64 = true -> (arena + N.of_nat base + 4 <= 2 ^ 36)%N -> d <> b ->
  writer_definition p cp ->
  Mem.loadv Mint64 m descriptor cp = Some (Vlong (word base)) ->
  stores b cp m start (packet_byte inp) 4 = Some after ->
  (forall i, i < 4 -> packet_byte inp i < 256) ->
  PTree.get 43%positive le = Some backing -> PTree.get 61%positive le = Some descriptor ->
  copied_registers inp le ->
  exists last, retained le last /\
    star (step2 main) ge (State f (write_header tail) k empty_env le m) E0
      (State f tail k empty_env last after).
Proof.
  intros wide bound separate link loaded stored small ptr dst [magic [raw [expected [flags len]]]].
  cbn [stores] in stored.
  destruct (store_byte b cp m (R.at_offset start 0) (packet_byte inp 0)) as [m1|] eqn:w1; [|discriminate].
  destruct (store_byte b cp m1 (R.at_offset start 1) (packet_byte inp 1)) as [m2|] eqn:w2; [|discriminate].
  destruct (store_byte b cp m2 (R.at_offset start 2) (packet_byte inp 2)) as [m3|] eqn:w3; [|discriminate].
  assert (stable : forall h i next,
    Mem.loadv Mint64 h descriptor cp = Some (Vlong (word base)) ->
    store_byte b cp h (R.at_offset start i) (packet_byte inp i) = Some next ->
    Mem.loadv Mint64 next descriptor cp = Some (Vlong (word base))).
  { intros h i next read wrote. unfold store_byte in wrote. unfold descriptor, Mem.loadv.
    rewrite (Mem.load_store_other _ _ _ _ _ _ _ wrote) by (now left). exact read. }
  pose proof (stable _ _ _ loaded w1) as c1.
  pose proof (stable _ _ _ c1 w2) as c2.
  pose proof (stable _ _ _ c2 w3) as c3.
  destruct (one_write m m1 le 0 82%positive _ wide bound ltac:(lia) (small 0 ltac:(lia)) link loaded w1
    ptr dst ltac:(now left) magic) as (l1 & a & p1).
  destruct (one_write m1 m2 l1 1 78%positive _ wide bound ltac:(lia) (small 1 ltac:(lia)) link c1 w2)
    as (l2 & b2 & p2); try (rewrite p1 by (cbn [In]; tauto); assumption); try (cbn [In]; tauto).
  pose proof (retained_trans _ _ _ p1 p2) as keep2.
  destruct (one_write m2 m3 l2 2 83%positive _ wide bound ltac:(lia) (small 2 ltac:(lia)) link c2 w3)
    as (l3 & c & p3); try (rewrite keep2 by (cbn [In]; tauto); assumption); try (cbn [In]; tauto).
  pose proof (retained_trans _ _ _ keep2 p3) as keep3.
  destruct (one_write m3 after l3 3 84%positive _ wide bound ltac:(lia) (small 3 ltac:(lia)) link c3 stored)
    as (last & e & p4); try (rewrite keep3 by (cbn [In]; tauto); assumption); try (cbn [In]; tauto).
  exists last. split; [exact (retained_trans _ _ _ keep3 p4)|].
  unfold write_header.
  do 4 (eapply star_left; [apply step_seq| |reflexivity];
        eapply star_trans; [first [apply a|apply b2|apply c|apply e]| |reflexivity];
        eapply star_left; [apply step_skip_seq| |reflexivity]).
  apply star_refl.
Qed.
End Writes.

(* Separate the [modeled copy](PacketClightMemory.v#packet_memory) at
   exactly the memory state reached by the four Clight calls. *)
Lemma stores_split b cp m start value k n :
  stores b cp m start value (k + n) =
    match stores b cp m start value k with
    | Some after => stores b cp after (R.at_offset start k) (fun i => value (k + i)) n
    | None => None
    end.
Proof.
  induction n as [|n IH].
  - rewrite Nat.add_0_r. destruct (stores b cp m start value k); reflexivity.
  - rewrite Nat.add_succ_r. cbn [stores]. rewrite IH.
    replace (R.at_offset start (k + n)) with (R.at_offset (R.at_offset start k) n)
      by (unfold R.at_offset; lia).
    destruct (stores b cp m start value k); reflexivity.
Qed.

Definition grants m after :=
  forall chunk block pos mode cp, Mem.valid_access m chunk block pos mode cp ->
    Mem.valid_access after chunk block pos mode cp.

Lemma store_grants b cp m start value n after :
  stores b cp m start value n = Some after -> grants m after.
Proof.
  revert after. induction n as [|n IH]; intros after done; cbn [stores] in done.
  - injection done as <-. unfold grants. auto.
  - destruct (stores b cp m start value n) as [mid|]; [|discriminate].
    intros chunk obj pos mode reader valid.
    exact (Mem.store_valid_access_1 _ _ _ _ _ _ _ done _ _ _ _ _ (IH mid eq_refl _ _ _ _ _ valid)).
Qed.

Lemma store_blocks b cp m start value n after :
  stores b cp m start value n = Some after -> forall obj, Mem.valid_block m obj -> Mem.valid_block after obj.
Proof.
  revert after. induction n as [|n IH]; intros after done; cbn [stores] in done.
  - injection done as <-. auto.
  - destruct (stores b cp m start value n) as [mid|]; [|discriminate].
    intros obj old. exact (Mem.store_valid_block_1 _ _ _ _ _ _ _ done _ (IH mid eq_refl _ old)).
Qed.

Section Validator.
Context (p : Clight.program) (cp : compartment) (temps : list (ident * type)) (tail : statement)
  (b d s o : block) (off : ptrofs) (arena : N) (inp : PacketInput).
Let f := validator cp temps (write_header tail).
Let ge := globalenv p.
Let main := comp_of_main p.
Let start := R.start arena (pi_destination inp).
Let backing := Vptr b (Ptrofs.repr (Z.of_N arena)).
Let output := Vptr o Ptrofs.zero.
Let descriptor := Vptr d Ptrofs.zero.
Let source_ptr := Vptr s off.
Let args := [backing; output; descriptor; source_ptr].
Let le := PTree.set 64%positive source_ptr (PTree.set 61%positive descriptor
  (PTree.set 44%positive output (PTree.set 43%positive backing (create_undef_temps temps)))).

Theorem framing_to_payload h m capacity before k n dst pkt :
  Archi.ptr64 = true -> fill_definition p f -> reader_definition p cp -> checksum_definition p cp ->
  implements_fill ge cp -> implements_guards ge cp -> implements_header ge cp -> implements_decision ge cp ->
  (arena + capacity <= 2 ^ 36)%N -> @R.initialized (bank b cp) h arena capacity inp before ->
  s <> b -> put_fields cp s off (pi_packet inp)
    (HoldFastPrelude.holdfast_Span_PermWrite R.E.byte pkt) descriptor_fields h = Some m ->
  d <> b -> coordinates cp d (pi_destination inp) m ->
  (Ptrofs.unsigned off + 16 <= Ptrofs.max_unsigned)%Z ->
  disjoint_definition p cp -> implements_disjoint ge cp ->
  pi_pkt_len inp <= List.length (pi_packet_bytes inp) ->
  list_disjoint (var_names validator_params) (var_names temps) ->
  writer_definition p cp -> implements_writer ge cp ->
  R.represents dst pkt inp before -> classifier_exit inp = ExitAccepted n ->
  exists after last final result post,
    star (step2 main) ge (Callstate (Internal f) args k m) E0
      (State f tail k empty_env last after) /\
    PTree.get 43%positive last = Some backing /\ PTree.get 44%positive last = Some output /\
    PTree.get 61%positive last = Some descriptor /\ PTree.get 64%positive last = Some source_ptr /\
    PTree.get 74%positive last = Some (Vlong (word n)) /\
    (forall obj, Mem.valid_block m obj -> Mem.valid_block after obj) /\
    grants m after /\ framed b m after start 8 /\
    (forall i, i < pi_dst_len inp ->
       Mem.load Mint8unsigned after b (Z.of_N (R.at_offset start i)) cp =
         Some (octet (if i <? 4 then packet_byte inp i else if i <? 8 then 0 else before i))) /\
    (forall i, i < pi_pkt_len inp ->
       Mem.load Mint8unsigned after b (Z.of_N (R.at_offset (R.start arena (pi_packet inp)) i)) cp =
         Some (octet (packet_byte inp i))) /\
    stores b cp after (R.at_offset start 4) (fun i => packet_byte inp (4 + i)) n = Some final /\
    @R.preserves (bank b cp) m final arena inp before (eval_authored_core extracted_model inp) /\
    erased_run dst pkt = Some (result, post) /\ R.observe (R.C.observe result) = ExitAccepted n /\
    @R.backed (bank b cp) final arena capacity (pi_destination inp) post /\
    @R.backed (bank b cp) final arena capacity (pi_packet inp) pkt /\
    @R.access (bank b cp) final arena capacity inp result.
Proof.
  intros wide fill_link read_link check_link fill_laws guard_laws header_laws decision_laws
    bound entry other initialized_fields separate coords pkt_bound disjoint_link disjoint_laws present
    distinct write_link write_laws rep accepted.
  assert (written : descriptor_stores cp s off (pi_packet inp) h m) by (eexists; exact initialized_fields).
  assert (db : (Ptrofs.unsigned Ptrofs.zero + 16 <= Ptrofs.max_unsigned)%Z).
  { rewrite Ptrofs.unsigned_zero. pose proof (Ptrofs.unsigned_range off). lia. }
  assert (ptr : PTree.get 43%positive le = Some backing) by (unfold le; rewrite ?PTree.gso by discriminate; apply PTree.gss).
  assert (packet : PTree.get 64%positive le = Some source_ptr) by (unfold le; rewrite ?PTree.gso by discriminate; apply PTree.gss).
  assert (dest : PTree.get 61%positive le = Some descriptor) by (unfold le; rewrite ?PTree.gso by discriminate; apply PTree.gss).
  assert (out : PTree.get 44%positive le = Some output) by (unfold le; rewrite ?PTree.gso by discriminate; apply PTree.gss).
  destruct (framing_to_decision p f b d s Ptrofs.zero off arena inp h m capacity before le k
    (reject_code Short) (reject_code Header) (reject_code Length) (reject_code Checksum) (write_header tail)
    wide fill_link read_link check_link fill_laws guard_laws header_laws decision_laws bound entry
    other written separate (proj2 (proj2 coords)) pkt_bound db disjoint_link disjoint_laws
    (fun _ _ => proj1 (proj2 coords)) (fun _ => proj1 coords) (fun _ => present) ptr packet dest)
    as (cleared & mid & code & continuation & stored & run & same & outcome).
  rewrite binding_matches_five_exits, accepted in outcome.
  destruct outcome as (-> & -> & -> & bytes & _).
  assert (success : framing_ok inp = true /\
    R.copy_count (eval_authored_core extracted_model inp) inp = 4 + pi_raw_len inp).
  { rewrite <- authored_core_proof_erasure_preserves_semantics, binding_erasure_canonical, eval_canonical_cases.
    unfold classifier_exit in accepted.
    destruct (framing_ok inp), (header_ok inp), (length_ok inp), (checksum_ok inp);
      try discriminate; split; reflexivity. }
  destruct success as [ok count]. rewrite ok in stored.
  pose proof (descriptor_frame _ _ _ _ _ _ _ _ _ _ written other entry) as initialized.
  destruct (packet_memory b cp m arena capacity inp before dst pkt bound initialized rep)
    as (scrubbed & final & result & post & scrub & copy & frame & erased & verdict & kept &
        dst_bytes & _ & pkt_bytes & access).
  rewrite (proj1 (R.write_extents extracted_model inp before binding_erasure_canonical)), ok in scrub.
  change (stores b cp m (R.start arena (pi_destination inp)) (fun _ => 0) 8 = Some cleared) in stored.
  rewrite stored in scrub. injection scrub as same_scrub. subst scrubbed. rewrite count, stores_split in copy.
  destruct (binding_accepted_destination_matches_reference _ _ before accepted)
    as [fits [_ [enough _]]].
  destruct (scrub_extent b cp m arena capacity inp before initialized) as [_ ready].
  rewrite (proj1 (R.write_extents extracted_model inp before binding_erasure_canonical)), ok in ready.
  destruct (store_prefix b cp m start (fun _ => 0) 8 ready) as [zeroed [clean stable]].
  fold start in stored, copy. rewrite stored in zeroed.
  assert (eq : cleared = @R.prefix (bank b cp) m start (fun _ => 0) 8) by congruence.
  rewrite eq in run, copy.
  destruct initialized as [[_ extent] [_ [dst_init pkt_init]]].
  assert (valid : prefix_ready b cp (@R.prefix (bank b cp) m start (fun _ => 0) 8)
      start (packet_byte inp) 4).
  { intros i hi. split; [apply stable; exact (proj1 (dst_init i ltac:(lia)))|exact (proj2 (pkt_init i ltac:(lia)))]. }
  destruct (store_prefix b cp _ _ _ _ valid) as [copied [unchanged _]].
  rewrite copied in copy.
  set (base := N.to_nat (Layout.cursor (pi_destination inp))).
  assert (limit : (arena + N.of_nat base + 4 <= 2 ^ 36)%N).
  { unfold pi_dst_len in fits. unfold base. lia. }
  assert (cursor : Mem.loadv Mint64 (@R.prefix (bank b cp) m start (fun _ => 0) 8) descriptor cp =
      Some (Vlong (word base))).
  { destruct coords as [loaded _]. unfold descriptor, Mem.loadv. rewrite clean by (now left).
    unfold field_read, field_address in loaded.
    change (Z.of_N (Layout.descriptor_field_offset Layout.CursorField)) with 0%Z in loaded.
    rewrite Z.add_0_r in loaded. exact loaded. }
  destruct (header_writes p f write_laws b d arena base _ _ mid inp k tail wide limit separate write_link cursor
    ltac:(unfold base; rewrite N2Nat.id; exact copied)
    (fun i hi => proj2 (pkt_init i ltac:(lia)))
    ltac:(rewrite same by (cbn [In]; tauto); exact ptr)
    ltac:(rewrite same by (cbn [In]; tauto); exact dest) bytes) as (last & keep & writes).
  eexists. exists last, final, result, post. split.
  - eapply star_left; [apply step_internal_function; exact (validator_entry p cp temps (write_header tail) b d s o off arena m distinct)| |reflexivity].
    eapply star_trans; [exact run| |reflexivity].
    eapply star_left; [apply step_skip_seq|exact writes|reflexivity].
  - do 4 (split; [rewrite keep, same by (cbn [In]; tauto); assumption|]).
    split; [rewrite keep by (cbn [In]; tauto); exact (proj2 (proj2 (proj2 (proj2 bytes))))|].
    split.
    { intros obj old. apply (store_blocks _ _ _ _ _ _ _ copied).
      rewrite <- eq. exact (store_blocks _ _ _ _ _ _ _ stored _ old). }
    split.
    { intros ch obj pos mode rd grant.
      apply (store_grants _ _ _ _ _ _ _ copied).
      rewrite <- eq. exact (store_grants _ _ _ _ _ _ _ stored _ _ _ _ _ grant). }
    split.
    { intros ch obj pos reader apart. rewrite unchanged; [now apply clean|].
      destruct apart as [ne|disj]; [now left|right; lia]. }
    destruct (@R.prefix_law (bank b cp) m start (fun _ => 0) 8 ready) as [zero [outside _]].
    destruct (@R.prefix_law (bank b cp) _ start (packet_byte inp) 4 valid) as [header [beyond _]].
    split.
    { intros i hi. apply read_exact. change (read_byte b cp) with (@R.load (bank b cp)).
      rewrite header, zero. fold start. pose proof (proj1 (proj2 (dst_init i hi))) as old. fold start in old. rewrite old.
      destruct (i <? 4), (i <? 8); reflexivity. }
    split.
    { intros i hi. apply read_exact. change (read_byte b cp) with (@R.load (bank b cp)).
      destruct kept as [_ [_ [_ [apart _]]]].
      rewrite beyond, outside; [exact (proj1 (pkt_init i hi))| |];
        intros j hj; apply apart; assumption || lia. }
    rewrite accepted in verdict. split; [exact copy|]. split; [exact kept|].
    exact (conj erased (conj verdict (conj dst_bytes (conj pkt_bytes access)))).
Qed.
End Validator.
