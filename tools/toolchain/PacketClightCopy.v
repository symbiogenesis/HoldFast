(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String Bool.Bool.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Require Import packet_authored_core packet_resources PacketAuthoredBinding PacketClight PacketClightMemory
  PacketClightRead PacketClightLink PacketClightCaller PacketClightLoop PacketClightDecision
  PacketClightGuards PacketClightHeader PacketClightDisjoint PacketClightFill PacketClightReject PacketClightWrite.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Both sides of the [observed assignment](PacketFill.ml) reload the
   slice cursor and scale the byte displacement after the addition. *)
Definition copy_test :=
  Ssequence (Ssequence (move_to 307%positive "__vos_typed_63_1" 45%positive ulong)
    (move_to 308%positive "__vos_typed_63_2" 54%positive ulong))
    (Sifthenelse (Ebinop Olt (Etempvar 307%positive ulong) (Etempvar 308%positive ulong) type_int32s)
      Sskip Sbreak).
Definition copy_delta cursor index :=
  Ebinop Omul (Ecast (Ebinop Oadd (Etempvar cursor ulong) (Etempvar index ulong) ulong) slong)
    (Econst_long Int64.one slong) slong.
Definition copy_address src a b c d e f na nb nc nd ne nf :=
  Ssequence (move_to a na 43%positive byte_pointer)
    (Ssequence (Ssequence (Ssequence (Ssequence
      (move_to b nb src span_type)
      (offset_to c nc b span_type field_type 0))
      (emit d (op nd [field_type] ulong) [Etempvar c field_type]))
      (move_to e ne 45%positive ulong))
      (emit f (op nf [byte_pointer; slong] byte_pointer)
        [Etempvar a byte_pointer; copy_delta d e])).
Definition copy_store := op "__vos_typed_63_16" [byte_pointer; byte_type] Tvoid.
Definition copy_byte :=
  Ssequence
    (copy_address 61%positive 309%positive 310%positive 311%positive 312%positive 313%positive 314%positive
      "__vos_typed_63_3" "__vos_typed_63_4" "__vos_typed_63_5"
      "__vos_typed_63_6" "__vos_typed_63_7" "__vos_typed_63_8")
    (Ssequence (Ssequence
      (copy_address 62%positive 315%positive 316%positive 317%positive 318%positive 319%positive 320%positive
        "__vos_typed_63_9" "__vos_typed_63_10" "__vos_typed_63_11"
        "__vos_typed_63_12" "__vos_typed_63_13" "__vos_typed_63_14")
      (emit 321%positive (op "__vos_typed_63_15" [byte_pointer] byte_type)
        [Etempvar 320%positive byte_pointer]))
      (Sbuiltin None copy_store [byte_pointer; byte_type]
        [Etempvar 314%positive byte_pointer; Etempvar 321%positive byte_type])).
Definition copy_increment :=
  Ssequence (move_to 322%positive "__vos_typed_63_17" 45%positive ulong)
    (Sset 45%positive (Ebinop Oadd (Etempvar 322%positive ulong) (Econst_int Int.one type_int32s) ulong)).
Definition copy_iteration := Ssequence copy_test copy_byte.
Definition copy_loop := Sloop copy_iteration copy_increment.
Definition copy_temps :=
  [(322%positive, ulong); (321%positive, byte_type);
   (320%positive, byte_pointer); (319%positive, ulong); (318%positive, ulong);
   (317%positive, field_type); (316%positive, span_type); (315%positive, byte_pointer);
   (314%positive, byte_pointer); (313%positive, ulong); (312%positive, ulong);
   (311%positive, field_type); (310%positive, span_type); (309%positive, byte_pointer);
   (308%positive, ulong); (307%positive, ulong); (45%positive, ulong)].
Definition prefix_function cp := mkfunction cp Tvoid cc_default
  [(43%positive, byte_pointer); (61%positive, span_type); (62%positive, span_type); (54%positive, ulong)]
  [] copy_temps (Ssequence (Sset 45%positive (Econst_long Int64.zero ulong)) copy_loop).
Definition copy_ops :=
  [(typed_builtin "__vos_typed_63_1" Move64, Move64);
   (typed_builtin "__vos_typed_63_2" Move64, Move64);
   (typed_builtin "__vos_typed_63_3" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_63_4" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_63_5" Advance, Advance);
   (typed_builtin "__vos_typed_63_6" Load64, Load64);
   (typed_builtin "__vos_typed_63_7" Move64, Move64);
   (typed_builtin "__vos_typed_63_8" Advance, Advance);
   (typed_builtin "__vos_typed_63_9" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_63_10" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_63_11" Advance, Advance);
   (typed_builtin "__vos_typed_63_12" Load64, Load64);
   (typed_builtin "__vos_typed_63_13" Move64, Move64);
   (typed_builtin "__vos_typed_63_14" Advance, Advance);
   (typed_builtin "__vos_typed_63_15" Load8, Load8);
   (typed_builtin "__vos_typed_63_17" Move64, Move64)].

Definition implements_copy (ge : genv) cp :=
  (forall name sg kind m args v,
    In (EF_builtin name sg, kind) copy_ops ->
    interpret cp m kind args = Some v ->
    external_functions_sem name sg ge cp args m E0 v m) /\
  (forall m ptr x after, Int.zero_ext 8 x = x ->
    Mem.storev Mint8unsigned m ptr (Vint x) cp = Some after ->
    external_functions_sem "__vos_typed_63_16" (ef_sig copy_store) ge cp [ptr; Vint x] m E0 Vundef after).

Theorem copy_operation_types ef kind cp m args v :
  In (ef, kind) copy_ops -> interpret cp m kind args = Some v ->
  Val.has_argtype_list args (sig_args (ef_sig ef)) /\ Val.has_rettype v (sig_res (ef_sig ef)).
Proof.
  intros found ran.
  assert (same : ef_sig ef = ef_sig (typed_builtin "" kind)).
  { cbn [copy_ops In] in found.
    repeat destruct found as [eq|found]; try contradiction; injection eq as <- <-; reflexivity. }
  rewrite same. destruct kind.
  all: first [exact (operation_types pass_byte Move32 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types pass_index Move64 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types pass_packet MoveCap cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types cursor_address Advance cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types load_cursor Load64 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types load_octet Load8 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)].
Qed.

Theorem copy_store_types cp m ptr x after :
  Int.zero_ext 8 x = x ->
  Mem.storev Mint8unsigned m ptr (Vint x) cp = Some after ->
  Val.has_argtype_list [ptr; Vint x] (sig_args (ef_sig copy_store)) /\
  Val.has_rettype Vundef (sig_res (ef_sig copy_store)).
Proof. exact (fill_store_types cp m ptr x after). Qed.

Section Bytes.
Context (p : Clight.program) (f : function).
Let ge := globalenv p.
Let cp := comp_of f.
Let main := comp_of_main p.
Let helper := prefix_function cp.
Context (laws : implements_copy ge cp).
Local Abbreviation steps := (PacketClightFill.steps p).

Lemma copy_builtin g m le dst name ts result kind args vs v :
  comp_of g = cp -> In (op name ts result, kind) copy_ops ->
  eval_exprlist ge empty_env cp le m args ts vs -> interpret cp m kind vs = Some v ->
  steps g (Sbuiltin (Some dst) (op name ts result) ts args) le m (PTree.set dst v le) m.
Proof.
  intros same found evaluated ran k. apply star_one.
  eapply step_builtin with (optid := Some dst) (vres := v).
  - rewrite same. exact evaluated.
  - assert (dispatch : external_call (op name ts result) =
        external_functions_sem name (signature_of_type ts result cc_default)).
    { cbn [copy_ops In] in found.
      repeat destruct found as [eq|found]; try contradiction;
        unfold typed_builtin, op in eq; injection eq as <- _ _; reflexivity. }
    rewrite dispatch, same. eapply (proj1 laws); [exact found |exact ran].
  - reflexivity.
Qed.

Ltac copy_token := cbn [copy_ops In]; repeat (first [left; reflexivity |right]).
Ltac hit := repeat rewrite PTree.gso by discriminate; first [apply PTree.gss |eassumption].
Ltac as_long := cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity.

Lemma move_cap g m le dst name src t b ofs :
  comp_of g = cp -> In (op name [t] t, MoveCap) copy_ops ->
  PTree.get src le = Some (Vptr b ofs) -> sem_cast (Vptr b ofs) t t m = Some (Vptr b ofs) ->
  steps g (move_to dst name src t) le m (PTree.set dst (Vptr b ofs) le) m.
Proof.
  intros same found arg cast. eapply copy_builtin with (vs := [Vptr b ofs]); [exact same |exact found | |reflexivity].
  eapply eval_Econs; [apply eval_Etempvar; exact arg |exact cast |apply eval_Enil].
Qed.


Lemma move_long m le dst name src n :
  In (op name [ulong] ulong, Move64) copy_ops ->
  PTree.get src le = Some (Vlong (word n)) ->
  steps helper (move_to dst name src ulong) le m (PTree.set dst (Vlong (word n)) le) m.
Proof.
  intros found arg. eapply copy_builtin with (vs := [Vlong (word n)]); [reflexivity |exact found | |reflexivity].
  eapply eval_Econs; [apply eval_Etempvar; exact arg |as_long |apply eval_Enil].
Qed.

Lemma shift_value m le base i cursor index :
  represented base -> represented i ->
  PTree.get cursor le = Some (Vlong (word base)) ->
  PTree.get index le = Some (Vlong (word i)) ->
  eval_expr ge empty_env cp le m (copy_delta cursor index) (Vlong (word (base + i))).
Proof.
  intros rb ri base_reg idx.
  assert (sum : Int64.add (word base) (word i) = word (base + i)).
  { unfold word. rewrite Int64.add_unsigned, (Int64.unsigned_repr _ rb), (Int64.unsigned_repr _ ri),
      Nat2Z.inj_add. reflexivity. }
  eapply eval_Ebinop with (v1 := Vlong (word (base + i))) (v2 := Vlong Int64.one).
  - eapply eval_Ecast with (v1 := Vlong (word (base + i))); [|as_long].
    eapply eval_Ebinop with (v1 := Vlong (word base)) (v2 := Vlong (word i)).
    + apply eval_Etempvar. exact base_reg.
    + apply eval_Etempvar. exact idx.
    + cbn. unfold sem_binarith, sem_cast. cbn.
      destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) sum).
  - apply eval_Econst_long.
  - cbn. unfold sem_mul, sem_binarith, sem_cast. cbn.
    destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) (Int64.mul_one (word (base + i)))).
Qed.
Context (b d s : block) (arena : N) (dst src n : nat) (value : nat -> nat).
Let backing := Vptr b (Ptrofs.repr (Z.of_N arena)).
Let start := (arena + N.of_nat dst)%N.
Let source := (arena + N.of_nat src)%N.

Definition copy_ready le i :=
  PTree.get 43%positive le = Some backing /\ PTree.get 61%positive le = Some (Vptr d Ptrofs.zero) /\
  PTree.get 62%positive le = Some (Vptr s Ptrofs.zero) /\ PTree.get 54%positive le = Some (Vlong (word n)) /\
  PTree.get 45%positive le = Some (Vlong (word i)).

Definition copy_checked le i :=
  PTree.set 308%positive (Vlong (word n)) (PTree.set 307%positive (Vlong (word i)) le).

Lemma copy_check m le i k : n <= 4 -> i <= n -> copy_ready le i ->
  star (step2 main) ge (State helper copy_test k empty_env le m) E0
    (State helper (if i <? n then Sskip else Sbreak) k empty_env (copy_checked le i) m).
Proof.
  intros limit bound [_ [_ [_ [count index]]]].
  assert (moves : steps helper (Ssequence (move_to 307%positive "__vos_typed_63_1" 45%positive ulong)
    (move_to 308%positive "__vos_typed_63_2" 54%positive ulong)) le m (copy_checked le i) m).
  { unfold copy_checked. eapply compose.
    - apply move_long with (n := i); [copy_token |exact index].
    - apply move_long with (n := n); [copy_token |hit]. }
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply moves | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  apply star_one. eapply step_ifthenelse with (v1 := Val.of_bool (i <? n)).
  - eapply eval_Ebinop with (v1 := Vlong (word i)) (v2 := Vlong (word n)).
    + apply eval_Etempvar. unfold copy_checked. hit.
    + apply eval_Etempvar. apply PTree.gss.
    + rewrite <- (unsigned_lt _ _ (small_word i ltac:(lia)) (small_word n ltac:(lia))).
      cbn. unfold sem_binarith, sem_cast. cbn. destruct Archi.ptr64; reflexivity.
  - destruct (i <? n); reflexivity.
Qed.

Lemma copy_next m le i : n <= 4 -> i < n -> copy_ready le i ->
  exists last, steps helper copy_increment le m last m /\ copy_ready last (S i).
Proof.
  intros limit inside [arena_reg [dst_reg [src_reg [count index]]]].
  exists (PTree.set 45%positive (Vlong (word (S i))) (PTree.set 322%positive (Vlong (word i)) le)).
  split; [|repeat split; hit].
  eapply compose.
  - apply move_long with (n := i); [copy_token |assumption].
  - intro k. apply star_one. apply step_set.
    eapply eval_Ebinop with (v1 := Vlong (word i)) (v2 := Vint Int.one).
    + apply eval_Etempvar. apply PTree.gss.
    + apply eval_Econst_int.
    + cbn. unfold sem_binarith, sem_cast. cbn.
      destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; try lia; destruct Archi.ptr64; reflexivity.
Qed.

Local Ltac locate_byte obj base cursor i :=
  unfold copy_address, offset_to; repeat eapply compose;
  [ eapply move_cap with (b := b) (ofs := Ptrofs.repr (Z.of_N arena)); [reflexivity |copy_token |hit |reflexivity]
  | eapply move_cap with (b := obj) (ofs := Ptrofs.zero); [reflexivity |copy_token |hit |reflexivity]
  | eapply copy_builtin with (kind := Advance) (vs := [Vptr obj Ptrofs.zero; Vlong Int64.zero])
      (v := Vptr obj Ptrofs.zero); [reflexivity |copy_token | |reflexivity];
    eapply eval_Econs; [apply eval_Etempvar; hit |reflexivity |];
    eapply eval_Econs; [apply eval_Econst_long |as_long |apply eval_Enil]
  | eapply copy_builtin with (kind := Load64) (vs := [Vptr obj Ptrofs.zero]) (v := Vlong (word base));
      [reflexivity |copy_token | |exact cursor];
    eapply eval_Econs; [apply eval_Etempvar; hit |reflexivity |apply eval_Enil]
  | apply move_long with (n := i); [copy_token |hit]
  | eapply copy_builtin with (kind := Advance) (vs := [backing; Vlong (word (base + i))])
      (v := advance b (Ptrofs.repr (Z.of_N arena)) (word (base + i))); [reflexivity |copy_token | |reflexivity];
    eapply eval_Econs; [apply eval_Etempvar; hit |reflexivity |];
    eapply eval_Econs with (v1 := Vlong (word (base + i))); [|as_long |apply eval_Enil];
    apply shift_value; [unfold represented; change Int64.max_unsigned with 18446744073709551615%Z; lia
      |apply small_word; lia |hit |hit] ].

Lemma byte_steps m after le i :
  Archi.ptr64 = true -> (arena + N.of_nat (dst + i) < 2 ^ 36)%N ->
  (arena + N.of_nat (src + i) < 2 ^ 36)%N ->
  i < 4 -> value i < 256 -> copy_ready le i ->
  Mem.loadv Mint64 m (Vptr d Ptrofs.zero) cp = Some (Vlong (word dst)) ->
  Mem.loadv Mint64 m (Vptr s Ptrofs.zero) cp = Some (Vlong (word src)) ->
  Mem.load Mint8unsigned m b (Z.of_N (R.at_offset source i)) cp = Some (octet (value i)) ->
  store_byte b cp m (R.at_offset start i) (value i) = Some after ->
  exists last, steps helper copy_byte (copy_checked le i) m last after /\ copy_ready last i.
Proof.
  intros wide dst_limit src_limit inside small [arena_reg [dst_reg [src_reg [count index]]]] dc sc loaded written.
  destruct (byte_pointer_offset _ _ _ b wide dst_limit) as [da doff].
  destruct (byte_pointer_offset _ _ _ b wide src_limit) as [sa soff].
  unfold copy_byte, copy_checked. eexists. split.
  - eapply compose; [locate_byte d dst dc i|]. eapply compose.
    + eapply compose; [locate_byte s src sc i|].
      eapply copy_builtin with (kind := Load8) (vs := [advance b (Ptrofs.repr (Z.of_N arena)) (word (src+i))])
        (v := octet (value i)); [reflexivity |copy_token | |].
      * eapply eval_Econs; [apply eval_Etempvar; hit |reflexivity |apply eval_Enil].
      * rewrite sa. cbn [interpret Mem.loadv]. rewrite soff.
        replace (Z.of_N arena + Z.of_nat (src + i))%Z with (Z.of_N (R.at_offset source i))
          by (unfold R.at_offset, source; lia).
        exact loaded.
    + intro k. apply star_one. eapply step_builtin with (optid := None) (vres := Vundef)
        (vargs := [advance b (Ptrofs.repr (Z.of_N arena)) (word (dst + i)); octet (value i)]).
      * eapply eval_Econs; [apply eval_Etempvar; hit |reflexivity |].
        eapply eval_Econs; [apply eval_Etempvar; hit |now apply cast_byte |apply eval_Enil].
      * apply (proj2 laws); [now apply byte_cast |]. rewrite da. unfold Mem.storev. rewrite doff.
        replace (Z.of_N arena + Z.of_nat (dst + i))%Z with (Z.of_N (R.at_offset start i))
          by (unfold R.at_offset, start; lia).
        exact written.
      * reflexivity.
  - cbn [set_opttemp]. repeat split; hit.
Qed.

(* The source slice and both cursors must survive every preceding store.
   The loop count comes from the validator, including the zero-byte case. *)
Theorem prefix_execution m after le :
  Archi.ptr64 = true -> n <= 4 -> (arena + N.of_nat (dst + n) <= 2 ^ 36)%N ->
  (arena + N.of_nat (src + n) <= 2 ^ 36)%N -> d <> b -> s <> b ->
  (forall i j, i < n -> j < n -> R.at_offset source j <> R.at_offset start i) ->
  Mem.loadv Mint64 m (Vptr d Ptrofs.zero) cp = Some (Vlong (word dst)) ->
  Mem.loadv Mint64 m (Vptr s Ptrofs.zero) cp = Some (Vlong (word src)) ->
  (forall i, i < n -> Mem.load Mint8unsigned m b (Z.of_N (R.at_offset source i)) cp =
      Some (octet (value i)) /\ value i < 256) ->
  stores b cp m start value n = Some after -> copy_ready le 0 ->
  exists last, steps helper copy_loop le m last after.
Proof.
  intros wide limit dst_limit src_limit other separate apart dc sc bytes stored initial.
  assert (reach : forall i current, i <= n -> stores b cp m start value i = Some current ->
    Mem.loadv Mint64 current (Vptr d Ptrofs.zero) cp = Some (Vlong (word dst)) /\
    Mem.loadv Mint64 current (Vptr s Ptrofs.zero) cp = Some (Vlong (word src)) /\
    (forall j, j < n -> Mem.load Mint8unsigned current b (Z.of_N (R.at_offset source j)) cp =
      Some (octet (value j)) /\ value j < 256) /\
    exists head, copy_ready head i /\ forall k, star (step2 main) ge
      (State helper copy_loop k empty_env le m) E0 (State helper copy_loop k empty_env head current)).
  { induction i as [|i IH]; intros current inside prefix.
    - injection prefix as <-. do 3 (split; [assumption|]). exists le. split; [assumption |intro; apply star_refl].
    - cbn [stores] in prefix.
      destruct (stores b cp m start value i) as [prev|] eqn:prior; [|discriminate].
      destruct (IH prev ltac:(lia) eq_refl) as (dc' & sc' & reads & head & inv & runs).
      unfold store_byte in prefix. split.
      + unfold Mem.loadv. rewrite (Mem.load_store_other _ _ _ _ _ _ _ prefix) by (now left). exact dc'.
      + split.
        { unfold Mem.loadv. rewrite (Mem.load_store_other _ _ _ _ _ _ _ prefix) by (now left). exact sc'. }
        split.
        { intros j hj. rewrite (Mem.load_store_other _ _ _ _ _ _ _ prefix); [now apply reads |].
          pose proof (apart i j inside hj). right. change (size_chunk Mint8unsigned) with 1%Z. lia. }
        destruct (reads i inside) as [loaded small].
        destruct (byte_steps prev current head i wide ltac:(lia) ltac:(lia) ltac:(lia) small inv dc' sc' loaded prefix)
          as (last & write & preserved).
        destruct (copy_next current last i limit inside preserved) as (next & increment & updated).
        exists next. split; [exact updated |]. intro k.
        eapply star_trans; [apply runs | |reflexivity].
        eapply star_left; [apply step_loop | |reflexivity].
        eapply star_left; [apply step_seq | |reflexivity].
        pose proof (copy_check prev head i (Kseq copy_byte (Kloop1 copy_iteration copy_increment k))
          limit ltac:(lia) inv) as test.
        rewrite (proj2 (Nat.ltb_lt i n) inside) in test.
        eapply star_trans; [exact test | |reflexivity].
        eapply star_left; [apply step_skip_seq | |reflexivity].
        eapply star_trans; [apply write | |reflexivity].
        eapply star_left; [apply step_skip_or_continue_loop1; now left | |reflexivity].
        eapply star_trans; [apply increment | |reflexivity].
        apply star_one. apply step_skip_loop2. }
  destruct (reach n after ltac:(lia) stored) as (_ & _ & _ & head & inv & runs).
  exists (copy_checked head n). intro k. eapply star_trans; [apply runs | |reflexivity].
  eapply star_left; [apply step_loop | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  pose proof (copy_check after head n (Kseq copy_byte (Kloop1 copy_iteration copy_increment k)) limit ltac:(lia) inv) as test.
  rewrite Nat.ltb_irrefl in test.
  eapply star_trans; [exact test | |reflexivity].
  eapply star_left; [apply step_break_seq | |reflexivity].
  apply star_one. apply step_break_loop1.
Qed.
End Bytes.

(* The [payload helper](PacketFill.ml) allocates two addressable
   descriptors. Its slice calls use the packet and destination independently. *)
Definition span_record := Tstruct 1%positive noattr.
Definition local_addr r name id :=
  emit r (op name [span_type] span_type) [Eaddrof (Evar id span_record) span_type].
Definition slice_types := [span_type; span_type; ulong; ulong].
Definition copy_types := [byte_pointer; span_type; span_type; ulong].
Definition call_void id ts args := Scall None (Evar id (Tfunction ts Tvoid cc_default)) args.
Definition slice_call loc arg a b c na nb nc :=
  Ssequence (Ssequence (local_addr a na loc)
    (Ssequence (move_to b nb arg span_type) (move_to c nc 74%positive ulong)))
    (call_void 56%positive slice_types
      [Etempvar a span_type; Etempvar b span_type; Econst_long (word 4) ulong; Etempvar c ulong]).
Definition copy_args a b c d :=
  [Etempvar a byte_pointer; Etempvar b span_type; Etempvar c span_type; Etempvar d ulong].
Definition call_prefix :=
  Ssequence
    (Ssequence (move_to 353%positive "__vos_typed_77_7" 43%positive byte_pointer)
      (Ssequence (local_addr 354%positive "__vos_typed_77_8" 75%positive)
        (Ssequence (local_addr 355%positive "__vos_typed_77_9" 76%positive)
          (move_to 356%positive "__vos_typed_77_10" 74%positive ulong))))
    (call_void 63%positive copy_types (copy_args 353%positive 354%positive 355%positive 356%positive)).
Definition payload_body :=
  Ssequence (slice_call 75%positive 61%positive 347%positive 348%positive 349%positive
    "__vos_typed_77_1" "__vos_typed_77_2" "__vos_typed_77_3")
    (Ssequence (slice_call 76%positive 64%positive 350%positive 351%positive 352%positive
      "__vos_typed_77_4" "__vos_typed_77_5" "__vos_typed_77_6") call_prefix).
Definition payload_temps :=
  [(356%positive, ulong); (355%positive, span_type); (354%positive, span_type);
   (353%positive, byte_pointer); (352%positive, ulong); (351%positive, span_type);
   (350%positive, span_type); (349%positive, ulong); (348%positive, span_type); (347%positive, span_type)].
Definition payload_function cp := mkfunction cp Tvoid cc_default
  [(43%positive, byte_pointer); (61%positive, span_type); (64%positive, span_type); (74%positive, ulong)]
  [(75%positive, span_record); (76%positive, span_record)] payload_temps payload_body.
Definition call_payload :=
  Ssequence
    (Ssequence (move_to 485%positive "__vos_typed_94_129" 43%positive byte_pointer)
      (Ssequence (move_to 486%positive "__vos_typed_94_130" 61%positive span_type)
        (Ssequence (move_to 487%positive "__vos_typed_94_131" 64%positive span_type)
          (move_to 488%positive "__vos_typed_94_132" 74%positive ulong))))
    (call_void 77%positive copy_types (copy_args 485%positive 486%positive 487%positive 488%positive)).

Definition payload_ops :=
  [(typed_builtin "__vos_typed_77_2" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_77_3" Move64, Move64);
   (typed_builtin "__vos_typed_77_5" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_77_6" Move64, Move64);
   (typed_builtin "__vos_typed_77_7" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_77_10" Move64, Move64);
   (typed_builtin "__vos_typed_94_129" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_94_130" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_94_131" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_94_132" Move64, Move64)].
Definition locals_ops :=
  [("__vos_typed_77_1", FieldAddr); ("__vos_typed_77_4", FieldAddr);
   ("__vos_typed_77_8", FieldAddr); ("__vos_typed_77_9", FieldAddr)].
Definition implements_payload (ge : genv) cp :=
  (forall name sg kind m args v,
    In (EF_builtin name sg, kind) payload_ops ->
    interpret cp m kind args = Some v ->
    external_functions_sem name sg ge cp args m E0 v m) /\
  (forall name kind m args v after,
    In (name, kind) locals_ops -> reject_effect cp m kind args v after ->
    external_functions_sem name (ef_sig (reject_ef name kind)) ge cp args m E0 v after).

Theorem payload_operation_types ef kind cp m args v :
  In (ef, kind) payload_ops -> interpret cp m kind args = Some v ->
  Val.has_argtype_list args (sig_args (ef_sig ef)) /\ Val.has_rettype v (sig_res (ef_sig ef)).
Proof.
  intros found ran. cbn [payload_ops In] in found.
  repeat destruct found as [eq|found]; try contradiction; injection eq as <- <-.
  all: first [exact (operation_types pass_packet MoveCap cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types pass_index Move64 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)].
Qed.

Theorem local_address_types name kind cp m args v after :
  In (name, kind) locals_ops -> reject_effect cp m kind args v after ->
  Val.has_argtype_list args (sig_args (ef_sig (reject_ef name kind))) /\
  Val.has_rettype v (sig_res (ef_sig (reject_ef name kind))).
Proof.
  intros found ran. cbn [locals_ops In] in found.
  repeat destruct found as [eq|found]; try contradiction; injection eq as <- <-;
    inversion ran; subst; split; repeat constructor.
Qed.

Definition named (p : Clight.program) id g :=
  exists prefix suffix,
    Ctypes.prog_defs p = (prefix ++ (id, Gfun (Internal g)) :: suffix)%list /\ ~ In id (List.map fst suffix).

Section Calls.
Context (p : Clight.program) (cp : compartment).
Let ge := globalenv p.
Let main := comp_of_main p.

Definition completes g args m after :=
  forall k, is_call_cont k -> star (step2 main) ge (Callstate (Internal g) args k m) E0
    (Returnstate Vundef k after (rettype_of_type Tvoid) cp).
Definition executes (g : function) env code le m last after :=
  forall k, star (step2 main) ge (State g code k env le m) E0 (State g Sskip k env last after).
Lemma sequence_steps g env a b le m mid next last after :
  executes g env a le m mid next -> executes g env b mid next last after ->
  executes g env (Ssequence a b) le m last after.
Proof.
  intros first second k. eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply first | |reflexivity].
  eapply star_left; [apply step_skip_seq |apply second |reflexivity].
Qed.

Lemma invoke g env id ts args le m callee vs after :
  comp_of g = cp -> comp_of callee = cp ->
  named p id callee -> PTree.get id env = None ->
  type_of_function callee = Tfunction ts Tvoid cc_default ->
  eval_exprlist ge env cp le m args ts vs ->
  completes callee vs m after ->
  executes g env (call_void id ts args) le m le after.
Proof.
  intros caller callee_cp (prefix & suffix & defs & unique) local signature values run k.
  assert (linked : exists target, Genv.find_symbol ge id = Some target /\
    Genv.find_def ge target = Some (Gfun (Internal callee))).
  { apply (proj1 (Genv.find_def_symbol p id (Gfun (Internal callee)))).
    eapply (prog_defmap_unique p prefix _ _ suffix); assumption. }
  destruct linked as [target [symbol definition]].
  assert (found : Genv.find_funct ge (Vptr target Ptrofs.zero) = Some (Internal callee)).
  { unfold Genv.find_funct, Genv.find_funct_ptr. rewrite definition.
    destruct Ptrofs.eq_dec; [reflexivity |contradiction]. }
  assert (intra : Genv.type_of_call cp cp <> Genv.CrossCompartmentCall).
  { rewrite Genv.type_of_call_same_cp. discriminate. }
  eapply star_left with (t1 := E0) (t2 := E0); [| |reflexivity].
  - eapply step_call with (vf := Vptr target Ptrofs.zero) (m' := m) (vargs := vs).
    + reflexivity.
    + eapply eval_Elvalue; [apply eval_Evar_global; [exact local |exact symbol |] |apply deref_loc_reference; reflexivity].
      unfold Genv.allowed_addrof, Genv.allowed_addrof_b. now rewrite symbol, definition.
    + now rewrite caller.
    + exact found.
    + exact signature.
    + left. rewrite (Genv.find_funct_find_comp_in_genv _ _ found), caller.
      change (flowsto (comp_of callee) cp). rewrite callee_cp. auto with comps.
    + rewrite caller. change (comp_of (Internal callee)) with (comp_of callee). rewrite callee_cp. contradiction.
    + rewrite caller. apply call_trace_intra. change (comp_of (Internal callee)) with (comp_of callee).
      now rewrite callee_cp.
    + rewrite caller. change (comp_of (Internal callee)) with (comp_of callee).
      rewrite callee_cp. destruct cp_eq_dec; congruence.
  - eapply star_trans; [apply run; exact I | |reflexivity].
    apply star_one. eapply step_returnstate with (optid := None).
    + rewrite caller. contradiction.
    + rewrite caller. apply return_trace_intra. exact intra.
    + rewrite caller. destruct cp_eq_dec; congruence.
Qed.

Context (moves : implements_payload ge cp).
Lemma payload_move g env m le r name id t kind v :
  comp_of g = cp -> In (op name [t] t, kind) payload_ops ->
  PTree.get id le = Some v -> sem_cast v t t m = Some v -> interpret cp m kind [v] = Some v ->
  executes g env (move_to r name id t) le m (PTree.set r v le) m.
Proof.
  intros caller found loaded cast ran k. apply star_one.
  eapply step_builtin with (optid := Some r) (vargs := [v]) (vres := v).
  - rewrite caller. eapply eval_Econs; [apply eval_Etempvar; exact loaded |exact cast |apply eval_Enil].
  - assert (dispatch : external_call (op name [t] t) =
        external_functions_sem name (signature_of_type [t] t cc_default)).
    { cbn [payload_ops In] in found.
      repeat destruct found as [eq|found]; try contradiction;
        unfold typed_builtin, op in eq; injection eq as <- _ _; reflexivity. }
    rewrite dispatch, caller. eapply (proj1 moves); [exact found |exact ran].
  - reflexivity.
Qed.

Lemma local_step g env m le r name id loc :
  comp_of g = cp -> In (name, FieldAddr) locals_ops ->
  PTree.get id env = Some (loc, span_record) ->
  executes g env (local_addr r name id) le m (PTree.set r (Vptr loc Ptrofs.zero) le) m.
Proof.
  intros caller found local k. apply star_one.
  eapply step_builtin with (optid := Some r) (vargs := [Vptr loc Ptrofs.zero]) (vres := Vptr loc Ptrofs.zero).
  - rewrite caller. eapply eval_Econs; [apply eval_Eaddrof, eval_Evar_local; exact local |reflexivity |apply eval_Enil].
  - assert (dispatch : external_call (op name [span_type] span_type) =
        external_functions_sem name (ef_sig (reject_ef name FieldAddr))).
    { cbn [locals_ops In] in found.
      repeat destruct found as [eq|found]; try contradiction; injection eq as <-; reflexivity. }
    rewrite dispatch, caller. apply (proj2 moves); [exact found |constructor].
  - reflexivity.
Qed.
End Calls.

(* Only the [slice](../rocq/packet_span_layout.v#returned_payload_view)
   body is supplied by a separate proof. The two calls, allocations, loads,
   writes and deallocations belong to the copy proof. *)
Definition slice_args out src off n :=
  [Vptr out Ptrofs.zero; Vptr src off; Vlong (word 4); Vlong (word n)].
Definition slice_law (p : Clight.program) cp slice :=
  comp_of slice = cp /\ named p 56%positive slice /\ type_of_function slice = Tfunction slice_types Tvoid cc_default /\
  forall m out src off span bit n,
    out <> src -> (Ptrofs.unsigned off + 32 <= Ptrofs.max_unsigned)%Z ->
    (Layout.cursor span = Layout.logical_base span) ->
    (Layout.cursor span + Layout.length span <= 2 ^ 36)%N ->
    n <= 4 -> 4 + n <= N.to_nat (Layout.length span) ->
    (forall x, scalar_read cp src off span bit m x) ->
    (forall x, Mem.valid_access m (field_chunk x) out (field_address Ptrofs.zero x) Writable cp) ->
    exists after, put_fields cp out Ptrofs.zero (R.returned_layout span n) bit descriptor_fields m = Some after /\
      completes p cp slice (slice_args out src off n) m after.

Definition prefix_args b arena d s n :=
  [Vptr b (Ptrofs.repr (Z.of_N arena)); Vptr d Ptrofs.zero; Vptr s Ptrofs.zero; Vlong (word n)].
Definition prefix_regs b arena d s n :=
  PTree.set 54%positive (Vlong (word n)) (PTree.set 62%positive (Vptr s Ptrofs.zero)
    (PTree.set 61%positive (Vptr d Ptrofs.zero)
      (PTree.set 43%positive (Vptr b (Ptrofs.repr (Z.of_N arena))) (create_undef_temps copy_temps)))).

Theorem prefix_call (p : Clight.program) cp b arena d s n dst src value m after :
  implements_copy (globalenv p) cp -> Archi.ptr64 = true -> n <= 4 ->
  (arena + N.of_nat (dst + n) <= 2 ^ 36)%N ->
  (arena + N.of_nat (src + n) <= 2 ^ 36)%N -> d <> b -> s <> b ->
  let source := (arena + N.of_nat src)%N in let start := (arena + N.of_nat dst)%N in
  (forall i j, i < n -> j < n -> R.at_offset source j <> R.at_offset start i) ->
  Mem.loadv Mint64 m (Vptr d Ptrofs.zero) cp = Some (Vlong (word dst)) ->
  Mem.loadv Mint64 m (Vptr s Ptrofs.zero) cp = Some (Vlong (word src)) ->
  (forall i, i < n -> Mem.load Mint8unsigned m b (Z.of_N (R.at_offset source i)) cp =
      Some (octet (value i)) /\ value i < 256) ->
  stores b cp m start value n = Some after ->
  completes p cp (prefix_function cp) (prefix_args b arena d s n) m after.
Proof.
  intros laws wide limit dst_limit src_limit other separate source start apart dc sc bytes stored k cont.
  assert (entered : function_entry2 (globalenv p) (prefix_function cp) (prefix_args b arena d s n)
      m empty_env (prefix_regs b arena d s n) m).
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
  destruct (prefix_execution p (prefix_function cp) laws b d s arena dst src n value m after
    (PTree.set 45%positive (Vlong Int64.zero) (prefix_regs b arena d s n))
    wide limit dst_limit src_limit other separate apart dc sc bytes stored ltac:(repeat split; reflexivity))
    as [last run].
  eapply star_trans; [apply run | |reflexivity].
  apply star_one. apply step_skip_call; [exact cont|reflexivity].
Qed.

Definition locals d s :=
  PTree.set 76%positive (s, span_record) (PTree.set 75%positive (d, span_record) empty_env).
Definition payload_regs b arena d s off n :=
  PTree.set 74%positive (Vlong (word n)) (PTree.set 64%positive (Vptr s off)
    (PTree.set 61%positive (Vptr d Ptrofs.zero)
      (PTree.set 43%positive (Vptr b (Ptrofs.repr (Z.of_N arena))) (create_undef_temps payload_temps)))).
Definition payload_args b arena d s off n :=
  [Vptr b (Ptrofs.repr (Z.of_N arena)); Vptr d Ptrofs.zero; Vptr s off; Vlong (word n)].

Local Ltac token := cbn [payload_ops locals_ops In]; repeat (first [left; reflexivity |right]).
Local Ltac hit := repeat rewrite PTree.gso by discriminate; first [apply PTree.gss |eassumption |reflexivity].
Local Ltac as_long := cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity.
Local Ltac send cp law ptr :=
  eapply payload_move with (cp := cp) (kind := MoveCap) (v := ptr);
    [exact law |reflexivity |token |hit |reflexivity |reflexivity].
Local Ltac send_length cp law n :=
  eapply payload_move with (cp := cp) (kind := Move64) (v := Vlong (word n));
    [exact law |reflexivity |token |hit |as_long |reflexivity].
Local Ltac address cp law obj :=
  eapply local_step with (cp := cp) (loc := obj); [exact law |reflexivity |token |reflexivity].
Local Ltac argument := eapply eval_Econs; [apply eval_Etempvar; hit |reflexivity |].
Local Ltac arguments :=
  argument; argument; argument; eapply eval_Econs; [apply eval_Etempvar; hit |as_long |apply eval_Enil].

Theorem payload_steps (p : Clight.program) cp slice b arena d s off n a z m first second copied :
  implements_payload (globalenv p) cp -> slice_law p cp slice ->
  named p 63%positive (prefix_function cp) ->
  completes p cp slice (slice_args a d Ptrofs.zero n) m first ->
  completes p cp slice (slice_args z s off n) first second ->
  completes p cp (prefix_function cp) (prefix_args b arena a z n) second copied ->
  exists last, executes p (payload_function cp) (locals a z) payload_body (payload_regs b arena d s off n)
    m last copied.
Proof.
  intros law [same [linked [signature _]]] helper dst pkt run.
  unfold payload_body, slice_call, call_prefix, payload_regs. eexists.
  eapply sequence_steps with (next := first).
  - eapply sequence_steps.
    + repeat eapply sequence_steps.
      * address cp law a.
      * send cp law (Vptr d Ptrofs.zero).
      * send_length cp law n.
    + eapply invoke; [reflexivity|exact same|exact linked|reflexivity|exact signature| |exact dst].
      argument. argument. eapply eval_Econs; [apply eval_Econst_long |as_long |].
      eapply eval_Econs; [apply eval_Etempvar; hit |as_long |apply eval_Enil].
  - eapply sequence_steps with (next := second).
    + eapply sequence_steps.
      * repeat eapply sequence_steps.
        -- address cp law z.
        -- send cp law (Vptr s off).
        -- send_length cp law n.
      * eapply invoke; [reflexivity|exact same|exact linked|reflexivity|exact signature| |exact pkt].
        argument. argument. eapply eval_Econs; [apply eval_Econst_long |as_long |].
        eapply eval_Econs; [apply eval_Etempvar; hit |as_long |apply eval_Enil].
    + eapply sequence_steps.
      * repeat eapply sequence_steps.
        -- send cp law (Vptr b (Ptrofs.repr (Z.of_N arena))).
        -- address cp law a.
        -- address cp law z.
        -- send_length cp law n.
      * eapply invoke with (callee := prefix_function cp); [reflexivity|reflexivity|exact helper|reflexivity|reflexivity| |exact run].
        arguments.
Qed.

Definition unchanged obj m after :=
  forall ch pos reader, Mem.load ch after obj pos reader = Mem.load ch m obj pos reader.

Lemma descriptor_effects cp obj span bit fs m after :
  put_fields cp obj Ptrofs.zero span bit fs m = Some after ->
  grants m after /\ forall other, other <> obj -> unchanged other m after.
Proof.
  revert m. induction fs as [|f rest IH]; intros m done.
  - injection done as <-. split; [unfold grants; auto |intros; red; reflexivity].
  - cbn [put_fields] in done.
    destruct (Mem.store _ _ _ _ _ _) as [mid|] eqn:store; [|discriminate].
    destruct (IH _ done) as [keep stable]. split.
    + intros ch block pos mode reader valid. apply keep.
      exact (Mem.store_valid_access_1 _ _ _ _ _ _ _ store _ _ _ _ _ valid).
    + intros other apart ch pos reader. rewrite (stable _ apart).
      now apply (Mem.load_store_other _ _ _ _ _ _ _ store); left.
Qed.

Lemma old_block m chunk obj pos reader v :
  Mem.load chunk m obj pos reader = Some v -> Mem.valid_block m obj.
Proof.
  intro loaded. eapply Mem.valid_access_valid_block.
  eapply Mem.valid_access_implies; [exact (Mem.load_valid_access _ _ _ _ _ _ loaded)|constructor].
Qed.

Lemma free_span cp m obj :
  (forall i, (0 <= i < 40)%Z -> Mem.valid_access m Mint8unsigned obj i Freeable cp) ->
  exists after, Mem.free m obj 0 40 cp = Some after.
Proof.
  intro ready. destruct (Mem.range_perm_free m obj 0 40 cp) as [after released].
  - intros i hi. apply (proj1 (ready i hi)). change (size_chunk Mint8unsigned) with 1%Z. lia.
  - left. exact (proj1 (proj2 (ready 0%Z ltac:(lia)))).
  - now exists after.
Qed.

Lemma release_locals (ge : genv) cp a z before m :
  sizeof ge span_record = 40%Z -> a <> z ->
  ~ Mem.valid_block before a -> ~ Mem.valid_block before z ->
  (forall obj i, obj = a \/ obj = z -> (0 <= i < 40)%Z -> Mem.valid_access m Mint8unsigned obj i Freeable cp) ->
  exists after, Mem.free_list m (blocks_of_env ge (locals a z)) cp = Some after /\
    (forall obj, Mem.valid_block before obj -> unchanged obj m after) /\
    (forall obj, Mem.valid_block before obj -> forall ch pos mode reader,
       Mem.valid_access m ch obj pos mode reader -> Mem.valid_access after ch obj pos mode reader).
Proof.
  intros size apart fresh_a fresh_z grant.
  destruct (free_span cp m z (fun i => grant _ i (or_intror eq_refl))) as [mid free_z].
  destruct (free_span cp mid a) as [after free_a].
  { intros i hi. apply (Mem.valid_access_free_1 _ _ _ _ _ _ free_z); [apply grant; auto|now left]. }
  exists after. split.
  - change (Mem.free_list m [(z, 0%Z, sizeof ge span_record); (a, 0%Z, sizeof ge span_record)] cp = Some after).
    rewrite size. cbn [Mem.free_list]. now rewrite free_z, free_a.
  - split.
    + intros obj old ch pos reader. rewrite (Mem.load_free _ _ _ _ _ _ free_a) by (left; congruence).
      apply (Mem.load_free _ _ _ _ _ _ free_z). left. congruence.
    + intros obj old ch pos mode reader valid.
      apply (Mem.valid_access_free_1 _ _ _ _ _ _ free_a); [|left; congruence].
      apply (Mem.valid_access_free_1 _ _ _ _ _ _ free_z); [exact valid|left; congruence].
Qed.

Lemma lift_stores b cp m next start value n final :
  unchanged b m next -> grants m next -> prefix_ready b cp m start value n ->
  stores b cp m start value n = Some final ->
  exists copied, stores b cp next start value n = Some copied /\
    (forall q, read_byte b cp copied q = read_byte b cp final q) /\ framed b next copied start n.
Proof.
  intros same keep ready done.
  assert (ok : prefix_ready b cp next start value n).
  { intros i hi. destruct (ready i hi) as [w v]. split; [now apply keep|assumption]. }
  destruct (store_prefix b cp _ _ _ _ ok) as [stored [frame _]].
  destruct (store_prefix b cp _ _ _ _ ready) as [original _]. rewrite original in done. injection done as <-.
  eexists. split; [exact stored|]. split; [|exact frame].
  clear stored frame original. revert ready ok. induction n as [|i IH]; intros ready ok q; cbn [R.prefix].
  - unfold read_byte. now rewrite same.
  - assert (left_ready : prefix_ready b cp m start value i) by (intros j hj; apply ready; lia).
    assert (right_ready : prefix_ready b cp next start value i) by (intros j hj; apply ok; lia).
    specialize (IH left_ready right_ready q).
    destruct (store_prefix b cp _ _ _ _ left_ready) as [_ [_ left_grant]].
    destruct (store_prefix b cp _ _ _ _ right_ready) as [_ [_ right_grant]].
    destruct (ready i ltac:(lia)) as [access small].
    destruct (R.byte_law (bank b cp) _ _ _ (left_grant _ access) small) as [at1 [other1 _]].
    destruct (R.byte_law (bank b cp) _ _ _ (right_grant _ (keep _ _ _ _ _ access)) small) as [at2 [other2 _]].
    change (read_byte b cp) with (@R.load (bank b cp)).
    destruct (N.eq_dec q (R.at_offset start i)) as [->|apart].
    + now rewrite at1, at2.
    + rewrite other1, other2 by assumption. exact IH.
Qed.

Lemma slot_ready cp m fresh obj :
  Mem.alloc m cp 0 40 = (fresh, obj) ->
  (forall x, Mem.valid_access fresh (field_chunk x) obj (field_address Ptrofs.zero x) Writable cp) /\
  (forall i, (0 <= i < 40)%Z -> Mem.valid_access fresh Mint8unsigned obj i Freeable cp).
Proof.
  intros allocated. split.
  - intro x. apply Mem.valid_access_freeable_any.
    apply (Mem.valid_access_alloc_same _ _ _ _ _ _ allocated);
      unfold field_address; rewrite Ptrofs.unsigned_zero;
      destruct x; cbn; try lia; apply Z.mod_divide; solve [lia | reflexivity].
  - intros i bound. apply (Mem.valid_access_alloc_same _ _ _ _ _ _ allocated).
    + lia.
    + change (size_chunk Mint8unsigned) with 1%Z. lia.
    + apply Z.divide_1_l.
Qed.

Section Stack.
Context (p : Clight.program) (cp : compartment) (slice : function).
Let ge := globalenv p.
Context (b d s : block) (off : ptrofs) (arena : N) (inp : PacketInput) (n : nat).
Let dst := pi_destination inp.
Let pkt := pi_packet inp.
Let base := R.start arena dst.
Let start := R.at_offset base 4.
Let value i := packet_byte inp (4 + i).

Theorem payload_execution m final bit capacity :
  Archi.ptr64 = true -> sizeof ge span_record = 40%Z ->
  named p 63%positive (prefix_function cp) -> implements_copy ge cp -> implements_payload ge cp ->
  slice_law p cp slice -> (Ptrofs.unsigned off + 32 <= Ptrofs.max_unsigned)%Z ->
  (forall x, scalar_read cp d Ptrofs.zero dst true m x) ->
  (forall x, scalar_read cp s off pkt bit m x) ->
  (arena + capacity <= 2 ^ 36)%N -> Layout.represents capacity dst -> Layout.represents capacity pkt ->
  classifier_exit inp = ExitAccepted n -> R.separated arena inp ->
  (forall i, i < pi_pkt_len inp ->
    Mem.load Mint8unsigned m b (Z.of_N (R.at_offset (R.start arena pkt) i)) cp =
      Some (octet (packet_byte inp i)) /\ packet_byte inp i < 256) ->
  prefix_ready b cp m start value n -> stores b cp m start value n = Some final ->
  exists after, completes p cp (payload_function cp) (payload_args b arena d s off n) m after /\
    grants m after /\ (forall q, read_byte b cp after q = read_byte b cp final q) /\
    (forall obj, Mem.valid_block m obj -> forall ch pos reader,
      obj <> b \/ (pos + size_chunk ch <= Z.of_N start)%Z \/ (Z.of_N start + Z.of_nat n <= pos)%Z ->
      Mem.load ch after obj pos reader = Mem.load ch m obj pos reader).
Proof.
  intros wide size linked laws moves slices top d_fields s_fields bound [dc db] [sc sb] accepted apart bytes ready done.
  destruct (binding_accepted_destination_matches_reference _ _ (fun _ => 0) accepted)
    as [fits [limit [enough [room _]]]].
  unfold pi_dst_len in fits, room. unfold pi_pkt_len in enough. fold dst in fits, room. fold pkt in enough.
  assert (framed_ok : framing_ok inp = true).
  { unfold classifier_exit in accepted. destruct (framing_ok inp); [reflexivity|discriminate]. }
  assert (old_b : Mem.valid_block m b) by
    (eapply old_block; exact (proj1 (bytes 0 ltac:(unfold pi_pkt_len; fold pkt; lia)))).
  assert (old_d : Mem.valid_block m d) by (eapply old_block; exact (d_fields Layout.CursorField)).
  assert (old_s : Mem.valid_block m s) by (eapply old_block; exact (s_fields Layout.CursorField)).
  destruct (Mem.alloc m cp 0 40) as [tmp a] eqn:first.
  destruct (Mem.alloc tmp cp 0 40) as [fresh z] eqn:second.
  assert (fresh_a := Mem.fresh_block_alloc _ _ _ _ _ _ first).
  assert (new_z := Mem.fresh_block_alloc _ _ _ _ _ _ second).
  assert (fresh_z : ~ Mem.valid_block m z) by (intro old; apply new_z, (Mem.valid_block_alloc _ _ _ _ _ _ first); exact old).
  assert (az : a <> z) by (intro eq; apply new_z; rewrite <- eq; exact (Mem.valid_new_block _ _ _ _ _ _ first)).
  assert (allocated : grants m fresh).
  { intros ch obj pos mode reader valid. apply (Mem.valid_access_alloc_other _ _ _ _ _ _ second).
    now apply (Mem.valid_access_alloc_other _ _ _ _ _ _ first). }
  assert (alloc_frame : forall obj, Mem.valid_block m obj -> unchanged obj m fresh).
  { intros obj old ch pos reader. rewrite (Mem.load_alloc_unchanged _ _ _ _ _ _ second).
    - now apply (Mem.load_alloc_unchanged _ _ _ _ _ _ first).
    - now apply (Mem.valid_block_alloc _ _ _ _ _ _ first). }
  destruct (slot_ready _ _ _ _ first) as [grant_a free_a].
  destruct (slot_ready _ _ _ _ second) as [grant_z free_z].
  pose proof (proj2 (proj2 (proj2 slices))) as run.
  destruct (run fresh a d Ptrofs.zero dst true n ltac:(congruence)
    ltac:(rewrite Ptrofs.unsigned_zero; pose proof (Ptrofs.unsigned_range off); lia)
    dc ltac:(lia) limit room) as (one & stored_a & step_a).
  { intro x. unfold scalar_read. rewrite (alloc_frame _ old_d). exact (d_fields x). }
  { intro x. apply (Mem.valid_access_alloc_other _ _ _ _ _ _ second), grant_a. }
  destruct (descriptor_effects _ _ _ _ _ _ _ stored_a) as [keep_a same_a].
  destruct (run one z s off pkt bit n ltac:(congruence) top sc ltac:(lia) limit enough)
    as (two & stored_z & step_z).
  { intro x. unfold scalar_read. rewrite (same_a s ltac:(congruence)), (alloc_frame _ old_s). exact (s_fields x). }
  { intro x. apply keep_a, grant_z. }
  destruct (descriptor_effects _ _ _ _ _ _ _ stored_z) as [keep_z same_z].
  assert (same : forall obj, Mem.valid_block m obj -> unchanged obj m two).
  { intros obj old ch pos reader. rewrite (same_z obj ltac:(congruence)), (same_a obj ltac:(congruence)).
    now apply alloc_frame. }
  assert (keep : grants m two) by (intros ch obj pos mode reader granted; now apply keep_z, keep_a, allocated).
  destruct (lift_stores _ _ _ _ _ _ _ _ (same _ old_b) keep ready done) as (copied & stores_ok & equal & frame).
  set (dcursor := N.to_nat (Layout.cursor dst + 4)).
  set (scursor := N.to_nat (Layout.cursor pkt + 4)).
  assert (address : forall span i,
    R.at_offset (arena + N.of_nat (N.to_nat (Layout.cursor span + 4)))%N i =
    R.at_offset (R.start arena span) (4 + i)).
  { intros. unfold R.at_offset, R.start. lia. }
  assert (loop : completes p cp (prefix_function cp) (prefix_args b arena a z n) two copied).
  { eapply prefix_call with (dst := dcursor) (src := scursor) (value := value);
      [exact laws|exact wide|exact limit|unfold dcursor; lia|unfold scursor; lia|congruence|congruence| | | | |].
    - intros i j hi hj. unfold dcursor, scursor. rewrite !address. apply apart;
        [exact framed_ok|unfold pi_dst_len; fold dst; lia|unfold pi_pkt_len; fold pkt; lia].
    - unfold Mem.loadv. rewrite (same_z _ az).
      exact (descriptor_reads _ _ _ _ _ _ _ stored_a Layout.CursorField).
    - exact (descriptor_reads _ _ _ _ _ _ _ stored_z Layout.CursorField).
    - intros i hi. unfold scursor, value. rewrite address, (same _ old_b).
      apply bytes. unfold pi_pkt_len. fold pkt. lia.
    - unfold dcursor. rewrite N2Nat.id.
      replace (arena + (Layout.cursor dst + 4))%N with start by (unfold start, base, R.at_offset, R.start; lia).
      exact stores_ok. }
  pose proof (store_grants _ _ _ _ _ _ _ stores_ok) as copied_grants.
  destruct (release_locals ge cp a z m copied size az fresh_a fresh_z) as (after & released & restored & granted).
  { intros obj i which hi. apply copied_grants, keep_z, keep_a.
    destruct which as [-> | ->]; [apply (Mem.valid_access_alloc_other _ _ _ _ _ _ second); now apply free_a|now apply free_z]. }
  exists after. split.
  - intros k cont.
    assert (entered : function_entry2 ge (payload_function cp) (payload_args b arena d s off n)
      m (locals a z) (payload_regs b arena d s off n) fresh).
    { constructor.
      - cbn. repeat constructor; cbn; intuition discriminate.
      - cbn. repeat constructor; cbn; intuition discriminate.
      - unfold list_disjoint. cbn. intros x y px py. intuition congruence.
      - eapply alloc_variables_cons; [rewrite size; exact first|].
        eapply alloc_variables_cons; [rewrite size; exact second|constructor].
      - reflexivity. }
    destruct (payload_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ moves slices linked step_a step_z loop) as [last code].
    eapply star_left; [apply step_internal_function; exact entered| |reflexivity].
    eapply star_trans; [apply code| |reflexivity].
    apply star_one. apply step_skip_call; [exact cont|exact released].
  - split.
    + intros ch obj pos mode reader granted_before. apply granted; [|now apply copied_grants, keep].
      eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies; [exact granted_before|constructor].
    + split.
      * intro q. unfold read_byte. rewrite (restored _ old_b). exact (equal q).
      * intros obj old ch pos reader other. rewrite (restored _ old), (frame _ _ _ _ other). now apply same.
Qed.
End Stack.

(* The [entry proof](PacketClightWrite.v#framing_to_payload) already
   characterizes the arena after the remaining mathematical stores. Stack
   allocation changes the memory identity, so transfer by byte agreement. *)
Lemma lift_resources b cp h m arena capacity inp before dst pkt result post :
  (arena + capacity <= 2 ^ 36)%N -> R.represents dst pkt inp before ->
  classifier_exit inp <> ExitFramingShort -> erased_run dst pkt = Some (result, post) ->
  @R.preserves (bank b cp) h m arena inp before (eval_authored_core extracted_model inp) ->
  @R.backed (bank b cp) m arena capacity (pi_destination inp) post ->
  @R.backed (bank b cp) m arena capacity (pi_packet inp) pkt ->
  @R.access (bank b cp) m arena capacity inp result.
Proof.
  intros bound rep _ erased kept backing _.
  assert (same : erased_run dst pkt = Some (R.E.source_result dst pkt, R.E.source_destination dst pkt)).
  { rewrite <- binding_erased_execution, R.E.erase_steps_run. exact (binding_elaborated_execution dst pkt). }
  rewrite same in erased. injection erased as <- <-.
  assert (limit : (Layout.length (pi_destination inp) <= 2 ^ 36)%N).
  { destruct backing as [[_ fits] _]. lia. }
  destruct (R.post_represents extracted_model dst pkt inp before binding_erasure_canonical rep limit)
    as [_ [_ [_ [_ [_ [bytes _]]]]]].
  eapply R.caller_access; [exact binding_erasure_canonical |exact bound |exact rep |exact backing |exact bytes |].
  eapply R.resume_caller; [exact kept |exact (R.Caller.authored_caller_restoration _ _ _ binding_erasure_canonical)].
Qed.

Section Validator.
Context (p : Clight.program) (cp : compartment) (temps : list (ident * type)) (tail : statement)
  (b d s o : block) (off : ptrofs) (arena : N) (inp : PacketInput).
Let f := validator cp temps (write_header (Ssequence call_payload tail)).
Let ge := globalenv p.
Let main := comp_of_main p.
Let start := R.start arena (pi_destination inp).
Let backing := Vptr b (Ptrofs.repr (Z.of_N arena)).
Let output := Vptr o Ptrofs.zero.
Let descriptor := Vptr d Ptrofs.zero.
Let source_ptr := Vptr s off.
Let args := [backing; output; descriptor; source_ptr].

Theorem framing_to_publication h m capacity before k n dst pkt slice :
  Archi.ptr64 = true -> fill_definition p f -> reader_definition p cp -> checksum_definition p cp ->
  implements_fill ge cp -> implements_guards ge cp -> implements_header ge cp -> implements_decision ge cp ->
  (arena + capacity <= 2 ^ 36)%N -> @R.initialized (bank b cp) h arena capacity inp before ->
  s <> b -> put_fields cp s off (pi_packet inp)
    (HoldFastPrelude.holdfast_Span_PermWrite R.E.byte pkt) descriptor_fields h = Some m ->
  d <> b -> (forall x, scalar_read cp d Ptrofs.zero (pi_destination inp) true m x) ->
  (Ptrofs.unsigned off + 32 <= Ptrofs.max_unsigned)%Z ->
  disjoint_definition p cp -> implements_disjoint ge cp ->
  pi_pkt_len inp <= List.length (pi_packet_bytes inp) ->
  list_disjoint (var_names validator_params) (var_names temps) ->
  writer_definition p cp -> implements_writer ge cp ->
  sizeof ge span_record = 40%Z -> named p 77%positive (payload_function cp) ->
  named p 63%positive (prefix_function cp) -> implements_copy ge cp -> implements_payload ge cp ->
  slice_law p cp slice -> R.represents dst pkt inp before -> classifier_exit inp = ExitAccepted n ->
  exists after last result post,
    star (step2 main) ge (Callstate (Internal f) args k m) E0
      (State f tail k empty_env last after) /\
    PTree.get 43%positive last = Some backing /\ PTree.get 44%positive last = Some output /\
    PTree.get 61%positive last = Some descriptor /\ PTree.get 64%positive last = Some source_ptr /\
    PTree.get 74%positive last = Some (Vlong (word n)) /\
    (forall x, scalar_read cp d Ptrofs.zero (pi_destination inp) true after x) /\
    grants m after /\
    (forall obj, Mem.valid_block m obj -> forall ch pos reader,
      obj <> b \/ (pos + size_chunk ch <= Z.of_N start)%Z \/ (Z.of_N start + 8 <= pos)%Z ->
      Mem.load ch after obj pos reader = Mem.load ch m obj pos reader) /\
    erased_run dst pkt = Some (result, post) /\ R.observe (R.C.observe result) = ExitAccepted n /\
    @R.preserves (bank b cp) m after arena inp before (eval_authored_core extracted_model inp) /\
    @R.backed (bank b cp) after arena capacity (pi_destination inp) post /\
    @R.backed (bank b cp) after arena capacity (pi_packet inp) pkt /\
    @R.access (bank b cp) after arena capacity inp result.
Proof.
  intros wide fill_link read_link check_link fill_laws guard_laws header_laws decision_laws
    bound entry other initialized_fields separate fields top disjoint_link disjoint_laws present
    distinct write_link write_laws size linked helper laws moves slices rep accepted.
  assert (coords : coordinates cp d (pi_destination inp) m).
  { split; [exact (fields Layout.CursorField)|]. split; [exact (fields Layout.LogicalBaseField)|exact (fields Layout.LengthField)]. }
  destruct (framing_to_payload p cp temps (Ssequence call_payload tail) b d s o off arena inp h m capacity before k n dst pkt
    wide fill_link read_link check_link fill_laws guard_laws header_laws decision_laws bound entry other
    initialized_fields separate coords ltac:(lia) disjoint_link disjoint_laws present distinct write_link write_laws
    rep accepted) as (mid & le & final & result & post & prefix & ptr & out & dest & packet & count &
      blocks & granted & frame & _ & bytes & stored & kept & erased & verdict & db & pb & _).
  assert (written : descriptor_stores cp s off (pi_packet inp) h m) by (eexists; exact initialized_fields).
  pose proof (descriptor_frame _ _ _ _ _ _ _ _ _ _ written other entry) as [dl [pl [di pi]]].
  destruct (binding_accepted_destination_matches_reference _ _ before accepted)
    as [_ [limit [enough [room _]]]].
  destruct (payload_execution p cp slice b d s off arena inp n mid final
    (HoldFastPrelude.holdfast_Span_PermWrite R.E.byte pkt) capacity wide size helper laws moves slices top)
    as (after & run & grant & same & stable).
  - intro x. unfold scalar_read. rewrite frame by (now left). exact (fields x).
  - intro x. unfold scalar_read. rewrite frame by (now left). exact (descriptor_reads _ _ _ _ _ _ _ initialized_fields x).
  - exact bound.
  - exact dl.
  - exact pl.
  - exact accepted.
  - exact (proj1 (proj2 (proj2 (proj2 kept)))).
  - intros i hi. exact (conj (bytes i hi) (proj2 (pi i hi))).
  - intros i hi. split; [|exact (proj2 (pi (4+i) ltac:(lia)))].
    change (writable_byte b cp mid (R.at_offset (R.at_offset start 4) i)).
    replace (R.at_offset (R.at_offset start 4) i) with (R.at_offset start (4+i)) by (unfold R.at_offset; lia).
    apply granted. exact (proj1 (di (4+i) ltac:(lia))).
  - exact stored.
  - assert (call : exists last, executes p f empty_env call_payload le mid last after /\
        forall id, In id [43%positive; 44%positive; 61%positive; 64%positive; 74%positive] ->
          PTree.get id last = PTree.get id le).
    { unfold call_payload. eexists. split.
      - eapply sequence_steps.
        + repeat eapply sequence_steps.
          * send cp moves backing.
          * send cp moves descriptor.
          * send cp moves source_ptr.
          * send_length cp moves n.
        + eapply invoke with (cp := cp) (callee := payload_function cp);
            [reflexivity|reflexivity|exact linked|reflexivity|reflexivity| |exact run].
          arguments.
      - intros id inside. cbn [In] in inside. repeat destruct inside as [<-|inside]; try contradiction; now rewrite !PTree.gso by discriminate. }
    destruct call as (last & execute & unchanged_regs).
    exists after, last, result, post. split.
    { eapply star_trans; [exact prefix | |reflexivity].
      eapply star_left; [apply step_seq | |reflexivity].
      eapply star_trans; [apply execute | |reflexivity].
      apply star_one. apply step_skip_seq. }
    do 5 (split; [rewrite unchanged_regs by (cbn [In]; tauto); assumption|]).
    split.
    { intro x. unfold scalar_read.
      assert (old : Mem.valid_block mid d).
      { eapply old_block. rewrite frame by (now left). exact (fields x). }
      rewrite (stable _ old) by (now left). rewrite frame by (now left). exact (fields x). }
    split; [intros ch obj pos mode reader valid; now apply grant, granted|].
    split.
    { intros obj old ch pos reader outside.
      rewrite (stable obj (blocks obj old)), (frame ch obj pos reader outside); [reflexivity|].
      destruct outside as [ne|disj]; [now left|right; unfold R.at_offset; lia]. }
    split; [exact erased|]. split; [exact verdict|].
    assert (lift : forall layout val, @R.backed (bank b cp) final arena capacity layout val ->
        @R.backed (bank b cp) after arena capacity layout val).
    { intros layout val [fits [length [perm contents]]].
      split; [exact fits|]. split; [exact length|]. split; [exact perm|].
      intros i inside. cbn [R.load bank]. rewrite same. now apply contents. }
    assert (survives : @R.preserves (bank b cp) m after arena inp before (eval_authored_core extracted_model inp)).
    { destruct kept as [destination [outside [input [apart _]]]]. split.
      - intros i hi. split; [apply grant, granted; exact (proj1 (di _ hi))|].
        cbn [R.load bank]. rewrite same. exact (proj2 (destination i hi)).
      - split; [intros q hq; cbn [R.load bank]; rewrite same; now apply outside|].
        split; [intros j hj; cbn [R.load bank]; rewrite same; now apply input|].
        split; [exact apart|congruence]. }
    split; [exact survives|]. split; [now apply lift|]. split; [now apply lift|].
    exact (lift_resources _ _ _ _ _ _ _ _ _ _ _ _ bound rep ltac:(congruence) erased survives (lift _ _ db) (lift _ _ pb)).
Qed.
End Validator.
