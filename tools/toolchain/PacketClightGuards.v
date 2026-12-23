(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String Bool.Bool.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Require Import packet_authored_core packet_resources PacketAuthoredBinding PacketClight PacketClightMemory
  PacketClightRead PacketClightLink PacketClightCaller PacketClightLoop PacketClightDecision.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Preserve the [observed grouping](PacketHeader.ml) and both short circuits.
   The two error blocks and the checksum decision are continuations. *)
Definition byte_ne id n :=
  Ebinop One (Etempvar id byte_type) (Econst_int (Int.repr (Z.of_nat n)) uint) type_int32s.
Definition magic_flags :=
  Ssequence (move_to 410%positive "__vos_typed_94_45" 82%positive byte_type)
    (Sifthenelse (byte_ne 410%positive 86)
      (Sset 127%positive (Econst_int Int.one type_int32s))
      (Ssequence (move_to 411%positive "__vos_typed_94_46" 84%positive byte_type)
        (Sset 127%positive (Ecast (Ecast (byte_ne 411%positive 1) type_bool) type_int32s)))).
Definition reject_if dst name src reject :=
  Ssequence (move_to dst name src type_int32s) (Sifthenelse (Etempvar dst type_int32s) reject Sskip).
Definition limit_test :=
  Ssequence (move_to 425%positive "__vos_typed_94_63" 74%positive ulong)
    (Sset 90%positive (Ebinop Ogt (Etempvar 425%positive ulong) (Econst_long (word 4) ulong) type_int32s)).
Definition unless_set dst name src check :=
  Ssequence (move_to dst name src type_int32s)
    (Sifthenelse (Eunop Onotbool (Etempvar dst type_int32s) type_int32s) check Sskip).
Definition sum_step tmp name dst :=
  Ssequence (move_to tmp name 74%positive ulong)
    (Sset dst (Ebinop Oadd (Econst_long (word 4) ulong) (Etempvar tmp ulong) ulong)).
Definition extent_step ptr copy src addr delta loaded load dst :=
  Ssequence (Ssequence (Ssequence (move_to ptr copy src span_type)
    (emit addr (op delta [span_type; slong] field_type)
      [Etempvar ptr span_type; Econst_long (word 16) slong]))
    (emit loaded (op load [field_type] ulong) [Etempvar addr field_type]))
    (Sset dst (Etempvar loaded ulong)).
Definition compare_step x left a y right b dst :=
  Ssequence (Ssequence (move_to x left a ulong) (move_to y right b ulong))
    (Sset dst (Ebinop Ogt (Etempvar x ulong) (Etempvar y ulong) type_int32s)).
Definition packet_extent :=
  Ssequence (sum_step 427%positive "__vos_typed_94_65" 88%positive)
    (Ssequence (extent_step 428%positive "__vos_typed_94_66" 64%positive
      429%positive "__vos_typed_94_67" 430%positive "__vos_typed_94_68" 89%positive)
      (compare_step 431%positive "__vos_typed_94_69" 88%positive
        432%positive "__vos_typed_94_70" 89%positive 90%positive)).
Definition destination_extent :=
  Ssequence (sum_step 435%positive "__vos_typed_94_73" 91%positive)
    (Ssequence (extent_step 436%positive "__vos_typed_94_74" 61%positive
      437%positive "__vos_typed_94_75" 438%positive "__vos_typed_94_76" 92%positive)
      (compare_step 439%positive "__vos_typed_94_77" 91%positive
        440%positive "__vos_typed_94_78" 92%positive 93%positive)).
Definition forward_result :=
  Ssequence (move_to 433%positive "__vos_typed_94_71" 90%positive type_int32s)
    (Sset 93%positive (Etempvar 433%positive type_int32s)).
Definition length_code reject tail :=
  Ssequence limit_test
    (Ssequence (unless_set 426%positive "__vos_typed_94_64" 90%positive packet_extent)
      (Ssequence forward_result
        (Ssequence (unless_set 434%positive "__vos_typed_94_72" 93%positive destination_extent)
          (Ssequence (reject_if 441%positive "__vos_typed_94_79" 93%positive reject) tail)))).
Definition guard_code bad_header bad_length tail :=
  Ssequence (Ssequence magic_flags (reject_if 412%positive "__vos_typed_94_47" 127%positive bad_header))
    (length_code bad_length tail).

(* The entry prefix first checks destination capacity, then packet size.
   The call is needed only if both lengths are sufficient. *)
Definition threshold tmp name src minimum :=
  Ssequence (move_to tmp name src ulong)
    (Sset 87%positive (Ebinop Olt (Etempvar tmp ulong) (Econst_long (word minimum) ulong) type_int32s)).
Definition destination_length :=
  extent_step 369%positive "__vos_typed_94_1" 61%positive
    370%positive "__vos_typed_94_2" 371%positive "__vos_typed_94_3" 80%positive.
Definition packet_minimum :=
  Ssequence (extent_step 374%positive "__vos_typed_94_6" 64%positive
      375%positive "__vos_typed_94_7" 376%positive "__vos_typed_94_8" 86%positive)
    (threshold 377%positive "__vos_typed_94_9" 86%positive 4).
Definition disjoint_type := Tfunction [span_type; span_type] type_int32s cc_default.
Definition disjoint_call := Scall (Some 122%positive) (Evar 60%positive disjoint_type)
  [Etempvar 379%positive span_type; Etempvar 380%positive span_type].
Definition check_overlap :=
  Ssequence (Ssequence
      (Ssequence (move_to 379%positive "__vos_typed_94_11" 61%positive span_type)
                 (move_to 380%positive "__vos_typed_94_12" 64%positive span_type))
      disjoint_call)
    (Ssequence (move_to 381%positive "__vos_typed_94_13" 122%positive type_int32s)
      (Sset 121%positive (Ecast (Ecast
        (Eunop Onotbool (Etempvar 381%positive type_int32s) type_int32s) type_bool) type_int32s))).
Definition framing_flag :=
  Ssequence (move_to 378%positive "__vos_typed_94_10" 87%positive type_int32s)
    (Sifthenelse (Etempvar 378%positive type_int32s)
      (Sset 121%positive (Econst_int Int.one type_int32s)) check_overlap).
Definition framing_code reject scrub :=
  Ssequence destination_length
    (Ssequence (threshold 372%positive "__vos_typed_94_4" 80%positive 8)
      (Ssequence (unless_set 373%positive "__vos_typed_94_5" 87%positive packet_minimum)
        (Ssequence (Ssequence framing_flag (reject_if 382%positive "__vos_typed_94_14" 121%positive reject))
          scrub))).

(* The compiler records I32 for both bytes and branch results. The latter
   have an int signature and we only need the values zero and one. *)
Definition int_move name := op name [type_int32s] type_int32s.
Definition guard_operations :=
  [(typed_builtin "__vos_typed_94_1" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_94_2" Advance, Advance);
   (typed_builtin "__vos_typed_94_3" Load64, Load64);
   (typed_builtin "__vos_typed_94_4" Move64, Move64);
   (int_move "__vos_typed_94_5", Move32);
   (typed_builtin "__vos_typed_94_6" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_94_7" Advance, Advance);
   (typed_builtin "__vos_typed_94_8" Load64, Load64);
   (typed_builtin "__vos_typed_94_9" Move64, Move64);
   (int_move "__vos_typed_94_10", Move32);
   (typed_builtin "__vos_typed_94_11" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_94_12" MoveCap, MoveCap);
   (int_move "__vos_typed_94_13", Move32);
   (int_move "__vos_typed_94_14", Move32);
   (typed_builtin "__vos_typed_94_45" Move32, Move32);
   (typed_builtin "__vos_typed_94_46" Move32, Move32);
   (int_move "__vos_typed_94_47", Move32);
   (typed_builtin "__vos_typed_94_63" Move64, Move64);
   (int_move "__vos_typed_94_64", Move32);
   (typed_builtin "__vos_typed_94_65" Move64, Move64);
   (typed_builtin "__vos_typed_94_66" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_94_67" Advance, Advance);
   (typed_builtin "__vos_typed_94_68" Load64, Load64);
   (typed_builtin "__vos_typed_94_69" Move64, Move64);
   (typed_builtin "__vos_typed_94_70" Move64, Move64);
   (int_move "__vos_typed_94_71", Move32);
   (int_move "__vos_typed_94_72", Move32);
   (typed_builtin "__vos_typed_94_73" Move64, Move64);
   (typed_builtin "__vos_typed_94_74" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_94_75" Advance, Advance);
   (typed_builtin "__vos_typed_94_76" Load64, Load64);
   (typed_builtin "__vos_typed_94_77" Move64, Move64);
   (typed_builtin "__vos_typed_94_78" Move64, Move64);
   (int_move "__vos_typed_94_79", Move32)].

Definition implements_guards (ge : genv) cp :=
  forall name sg kind m args v,
    In (EF_builtin name sg, kind) guard_operations ->
    interpret cp m kind args = Some v ->
    external_functions_sem name sg ge cp args m E0 v m.

Theorem guard_operation_types ef kind cp m args v :
  In (ef, kind) guard_operations -> interpret cp m kind args = Some v ->
  Val.has_argtype_list args (sig_args (ef_sig ef)) /\ Val.has_rettype v (sig_res (ef_sig ef)).
Proof.
  intros found ran.
  assert (sig : ef_sig ef = ef_sig (typed_builtin "" kind) \/
                (kind = Move32 /\ ef_sig ef = ef_sig (int_move ""))).
  { cbn [guard_operations In] in found.
    repeat destruct found as [same|found]; try contradiction; injection same as <- <-;
      first [left; reflexivity |right; split; reflexivity]. }
  destruct sig as [->|[-> ->]].
  - destruct kind.
    all: first [exact (operation_types pass_byte Move32 cp m args v ltac:(cbn [packet_operations In]; eauto 12) ran)
               |exact (operation_types pass_index Move64 cp m args v ltac:(cbn [packet_operations In]; eauto 12) ran)
               |exact (operation_types pass_packet MoveCap cp m args v ltac:(cbn [packet_operations In]; eauto 12) ran)
               |exact (operation_types cursor_address Advance cp m args v ltac:(cbn [packet_operations In]; eauto 12) ran)
               |exact (operation_types load_cursor Load64 cp m args v ltac:(cbn [packet_operations In]; eauto 12) ran)
               |exact (operation_types load_octet Load8 cp m args v ltac:(cbn [packet_operations In]; eauto 12) ran)].
  - destruct args as [|x [|y rest]]; try discriminate.
    all: destruct x; try discriminate. cbn [interpret] in ran.
    destruct Int.eq_dec; [|discriminate]. injection ran as <-.
    split; repeat constructor.
Qed.

(* Read the length at the byte offset supplied by the descriptor layout.
   Keep the descriptor outside the arena across the eight-byte clear. *)
Lemma length_after_scrub cp b s off span m start count after :
  s <> b -> (Ptrofs.unsigned off + 16 <= Ptrofs.max_unsigned)%Z ->
  field_read cp s off span m Layout.LengthField ->
  stores b cp m start (fun _ => 0) count = Some after ->
  Mem.loadv Mint64 after (advance s off (word 16)) cp =
    Some (Vlong (word (N.to_nat (Layout.length span)))).
Proof.
  intros apart bound loaded. revert after.
  induction count as [|count IH]; intros after scrub; cbn [stores] in scrub.
  - injection scrub as <-. unfold advance, Ptrofs.of_int64s, Val.offset_ptr, Mem.loadv.
    change (Int64.signed (word 16)) with 16%Z.
    assert (sixteen : Ptrofs.unsigned (Ptrofs.repr 16) = 16%Z).
    { apply Ptrofs.unsigned_repr. pose proof (Ptrofs.unsigned_range off). lia. }
    rewrite Ptrofs.add_unsigned, sixteen, Ptrofs.unsigned_repr; [exact loaded |].
    pose proof (Ptrofs.unsigned_range off). lia.
  - destruct (stores b cp m start (fun _ => 0) count) as [mid |] eqn:first; [|discriminate].
    unfold store_byte in scrub. unfold advance, Val.offset_ptr, Mem.loadv.
    rewrite (Mem.load_store_other _ _ _ _ _ _ _ scrub) by (left; congruence).
    apply IH. reflexivity.
Qed.

Section Execution.
Context (p : Clight.program) (f : function) (m : mem).
Let ge := globalenv p.
Let cp := comp_of f.
Let main := comp_of_main p.
Context (laws : implements_guards ge cp).
Local Definition runs code le last :=
  forall k, star (step2 main) ge (State f code k empty_env le m) E0 (State f Sskip k empty_env last m).

Lemma guard_builtin le dst name tys result kind args vs v :
  In (op name tys result, kind) guard_operations ->
  eval_exprlist ge empty_env cp le m args tys vs ->
  interpret cp m kind vs = Some v ->
  runs (Sbuiltin (Some dst) (op name tys result) tys args) le (PTree.set dst v le).
Proof.
  intros found evaluated ran k. apply star_one.
  eapply step_builtin with (optid := Some dst) (vres := v).
  - exact evaluated.
  - assert (dispatch : external_call (op name tys result) =
        external_functions_sem name (signature_of_type tys result cc_default)).
    { cbn [guard_operations In] in found.
      repeat destruct found as [same|found]; try contradiction;
        unfold int_move, typed_builtin, op in same; injection same as <- _ _; reflexivity. }
    rewrite dispatch. eapply laws; [exact found |exact ran].
  - reflexivity.
Qed.

Lemma guard_move le dst name src t kind v :
  In (op name [t] t, kind) guard_operations ->
  PTree.get src le = Some v -> sem_cast v t t m = Some v ->
  interpret cp m kind [v] = Some v ->
  runs (move_to dst name src t) le (PTree.set dst v le).
Proof.
  intros found arg cast ran. eapply guard_builtin; [exact found | |exact ran].
  eapply eval_Econs; [apply eval_Etempvar; exact arg |exact cast |apply eval_Enil].
Qed.

Lemma move_bit le dst name src bit :
  In (int_move name, Move32) guard_operations ->
  PTree.get src le = Some (Val.of_bool bit) ->
  runs (move_to dst name src type_int32s) le (PTree.set dst (Val.of_bool bit) le).
Proof.
  intros found arg. eapply guard_move; [exact found |exact arg | |].
  - destruct bit; cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity.
  - destruct bit; reflexivity.
Qed.

Lemma move_byte le dst name src n :
  In (typed_builtin name Move32, Move32) guard_operations ->
  PTree.get src le = Some (octet n) -> n < 256 ->
  runs (move_to dst name src byte_type) le (PTree.set dst (octet n) le).
Proof.
  intros found arg small. eapply guard_move; [exact found |exact arg |now apply cast_byte |].
  unfold octet. cbn [interpret]. destruct Int.eq_dec as [|wrong]; [reflexivity |].
  exfalso. apply wrong. symmetry. now apply byte_cast.
Qed.

Lemma move_long le dst name src n :
  In (typed_builtin name Move64, Move64) guard_operations ->
  PTree.get src le = Some (Vlong (word n)) ->
  runs (move_to dst name src ulong) le (PTree.set dst (Vlong (word n)) le).
Proof.
  intros found arg. eapply guard_move; [exact found |exact arg | |reflexivity].
  cbn. unfold sem_cast. cbn. destruct Archi.ptr64; reflexivity.
Qed.

Lemma branch le last a yes no bit :
  eval_expr ge empty_env cp le m a (Val.of_bool bit) -> typeof a = type_int32s ->
  runs (if bit then yes else no) le last ->
  runs (Sifthenelse a yes no) le last.
Proof.
  intros evaluated ty ran k. eapply star_left with (t1 := E0); [|apply ran |reflexivity].
  eapply step_ifthenelse; [exact evaluated |rewrite ty; destruct bit; reflexivity].
Qed.

Lemma set_value le id a v :
  eval_expr ge empty_env cp le m a v -> runs (Sset id a) le (PTree.set id v le).
Proof. intros evaluated k. apply star_one. now apply step_set. Qed.

Lemma different le id x y :
  PTree.get id le = Some (octet x) -> x < 256 -> y < 256 ->
  eval_expr ge empty_env cp le m (byte_ne id y) (Val.of_bool (negb (x =? y))).
Proof.
  intros arg sx sy. eapply eval_Ebinop with (v1 := octet x) (v2 := octet y).
  - now apply eval_Etempvar.
  - apply eval_Econst_int.
  - rewrite <- (equal_bytes _ _ sx sy). cbn. unfold sem_binarith, sem_cast. cbn.
    destruct Archi.ptr64; reflexivity.
Qed.

Definition retained (le last : temp_env) :=
  forall id, In id [43%positive; 44%positive; 61%positive; 64%positive; 78%positive; 74%positive; 83%positive;
                82%positive; 84%positive] ->
    PTree.get id last = PTree.get id le.
Ltac keeps :=
  intros id [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]];
  now rewrite !PTree.gso by discriminate.
Ltac operation := cbn [guard_operations In]; repeat (first [left; reflexivity |right]).
Ltac seq := eapply (sequence_exec p f m).

Lemma header_flag le a b :
  PTree.get 82%positive le = Some (octet a) -> PTree.get 84%positive le = Some (octet b) ->
  a < 256 -> b < 256 ->
  exists last, runs magic_flags le last /\ retained le last /\
    PTree.get 127%positive last = Some (Val.of_bool (negb (a =? 86) || negb (b =? 1))).
Proof.
  intros magic flags sa sb.
  pose proof (different (PTree.set 410%positive (octet a) le) 410%positive a 86
    (PTree.gss _ _ _) sa ltac:(lia)) as first.
  destruct (negb (a =? 86)).
  - eexists. split.
    + unfold magic_flags. seq.
      * apply (move_byte _ _ _ _ a); [operation |exact magic |exact sa].
      * eapply branch; [exact first |reflexivity |]. apply set_value. apply eval_Econst_int.
    + split; [keeps |apply PTree.gss].
  - eexists. split.
    + unfold magic_flags. seq.
      * apply (move_byte _ _ _ _ a); [operation |exact magic |exact sa].
      * eapply branch; [exact first |reflexivity |]. seq.
        -- apply (move_byte _ _ _ _ b); [operation |reg |exact sb].
        -- apply set_value with (v := Val.of_bool (negb (b =? 1))).
           eapply eval_Ecast with (v1 := Val.of_bool (negb (b =? 1))).
           ++ eapply eval_Ecast with (v1 := Val.of_bool (negb (b =? 1)));
                [apply different; [reg |assumption |lia] |].
              destruct (negb (b =? 1)); cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity.
           ++ destruct (negb (b =? 1)); cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity.
    + split; [keeps |apply PTree.gss].
Qed.

Lemma limit_steps le n :
  PTree.get 74%positive le = Some (Vlong (word n)) -> n < 256 ->
  runs limit_test le (PTree.set 90%positive (Val.of_bool (4 <? n))
    (PTree.set 425%positive (Vlong (word n)) le)).
Proof.
  intros arg small. unfold limit_test. seq.
  - apply move_long; [operation |exact arg].
  - apply set_value.
    destruct (eval_comparison "$__vos_typed_94_63_result > 4LLU"
      ("$__vos_typed_94_63_result", 425%positive) None false n 4 eq_refl
      (conj eq_refl I) ltac:(auto) (small_word n ltac:(lia)) (small_word 4 ltac:(lia)))
      as [_ [_ evaluates]].
    apply evaluates; [apply PTree.gss |exact I].
Qed.

Lemma sum_steps le tmp name dst n :
  In (typed_builtin name Move64, Move64) guard_operations ->
  PTree.get 74%positive le = Some (Vlong (word n)) -> n <= 4 ->
  runs (sum_step tmp name dst) le
    (PTree.set dst (Vlong (word (4 + n))) (PTree.set tmp (Vlong (word n)) le)).
Proof.
  intros found arg small. unfold sum_step. seq.
  - apply move_long with (n := n); assumption.
  - apply set_value. eapply eval_Ebinop with (v1 := Vlong (word 4)) (v2 := Vlong (word n)).
    + apply eval_Econst_long.
    + apply eval_Etempvar. apply PTree.gss.
    + assert (add : Int64.add (word 4) (word n) = word (4 + n)).
      { unfold word. rewrite Int64.add_unsigned, !Int64.unsigned_repr, Nat2Z.inj_add;
          [reflexivity |change Int64.max_unsigned with 18446744073709551615%Z; lia
           |change Int64.max_unsigned with 18446744073709551615%Z; lia]. }
      cbn. unfold sem_binarith, sem_cast. cbn.
      destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) add).
Qed.

Lemma extent_steps le ptr copy src addr delta loaded load dst s off n :
  In (typed_builtin copy MoveCap, MoveCap) guard_operations ->
  In (typed_builtin delta Advance, Advance) guard_operations ->
  In (typed_builtin load Load64, Load64) guard_operations ->
  PTree.get src le = Some (Vptr s off) ->
  Mem.loadv Mint64 m (advance s off (word 16)) cp = Some (Vlong (word n)) ->
  runs (extent_step ptr copy src addr delta loaded load dst) le
    (PTree.set dst (Vlong (word n)) (PTree.set loaded (Vlong (word n))
      (PTree.set addr (advance s off (word 16)) (PTree.set ptr (Vptr s off) le)))).
Proof.
  intros token1 token2 token3 arg field. unfold extent_step. seq.
  - seq.
    + seq.
      * eapply guard_move; [exact token1 |exact arg |reflexivity |reflexivity].
      * eapply guard_builtin with (vs := [Vptr s off; Vlong (word 16)]); [exact token2 | |reflexivity].
        eapply eval_Econs; [apply eval_Etempvar; apply PTree.gss |reflexivity |].
        eapply eval_Econs; [apply eval_Econst_long | |apply eval_Enil].
        cbn. unfold sem_cast. cbn. destruct Archi.ptr64; reflexivity.
    + eapply guard_builtin with (vs := [advance s off (word 16)]); [exact token3 | |exact field].
      eapply eval_Econs; [apply eval_Etempvar; apply PTree.gss |reflexivity |apply eval_Enil].
  - apply set_value. apply eval_Etempvar. apply PTree.gss.
Qed.

Lemma compare_steps le x left a y right b dst n size :
  In (typed_builtin left Move64, Move64) guard_operations ->
  In (typed_builtin right Move64, Move64) guard_operations ->
  x <> y -> b <> x -> PTree.get a le = Some (Vlong (word (4 + n))) ->
  PTree.get b le = Some (Vlong (word size)) -> n <= 4 -> represented size ->
  runs (compare_step x left a y right b dst) le
    (PTree.set dst (Val.of_bool (size <? 4 + n)) (PTree.set y (Vlong (word size))
      (PTree.set x (Vlong (word (4 + n))) le))).
Proof.
  intros token1 token2 xy bx sum len small fits. unfold compare_step. seq.
  - seq.
    + apply move_long with (n := 4 + n); assumption.
    + apply move_long with (n := size); [assumption |now rewrite PTree.gso by assumption].
  - apply set_value. eapply eval_Ebinop with (v1 := Vlong (word (4 + n))) (v2 := Vlong (word size)).
    + apply eval_Etempvar. rewrite PTree.gso by assumption. apply PTree.gss.
    + apply eval_Etempvar. apply PTree.gss.
    + rewrite <- (unsigned_lt _ _ fits (small_word (4 + n) ltac:(lia))).
      cbn. unfold sem_binarith, sem_cast. cbn. destruct Archi.ptr64; reflexivity.
Qed.

Lemma unless_steps le dst name src code last bit :
  In (int_move name, Move32) guard_operations ->
  PTree.get src le = Some (Val.of_bool bit) ->
  runs (if bit then Sskip else code) (PTree.set dst (Val.of_bool bit) le) last ->
  runs (unless_set dst name src code) le last.
Proof.
  intros found arg body. unfold unless_set. seq.
  - apply (move_bit _ _ _ _ bit); assumption.
  - eapply branch with (bit := negb bit); [|reflexivity |destruct bit; exact body].
    eapply eval_Eunop with (v1 := Val.of_bool bit).
    + apply eval_Etempvar. apply PTree.gss.
    + destruct bit; reflexivity.
Qed.

(* Each extent check consumes the previous rejection bit. If set, neither
   the addition nor the descriptor load is executed. *)
Lemma packet_steps le n s off size :
  PTree.get 74%positive le = Some (Vlong (word n)) ->
  PTree.get 64%positive le = Some (Vptr s off) ->
  Mem.loadv Mint64 m (advance s off (word 16)) cp = Some (Vlong (word size)) ->
  represented size -> n < 256 ->
  exists last,
    runs limit_test le (PTree.set 90%positive (Val.of_bool (4 <? n))
      (PTree.set 425%positive (Vlong (word n)) le)) /\
    runs (unless_set 426%positive "__vos_typed_94_64" 90%positive packet_extent)
      (PTree.set 90%positive (Val.of_bool (4 <? n)) (PTree.set 425%positive (Vlong (word n)) le)) last /\
    retained le last /\
    PTree.get 90%positive last = Some (Val.of_bool ((4 <? n) || (size <? 4 + n))).
Proof.
  intros len ptr load fits small.
  pose proof (limit_steps le n len small) as limit.
  destruct (4 <? n) eqn:over.
  - eexists. split; [exact limit |]. split.
    + apply unless_steps with (bit := true); [operation |reg |intro k; apply star_refl].
    + split; [keeps |reg].
  - apply Nat.ltb_ge in over. eexists. split; [exact limit |]. split.
    + apply unless_steps with (bit := false); [operation |reg |].
      unfold packet_extent. seq.
      * apply sum_steps with (n := n); [operation |reg |exact over].
      * seq.
        -- eapply extent_steps; [operation |operation |operation | |exact load]. reg.
        -- apply compare_steps with (n := n) (size := size);
             [operation |operation |discriminate |discriminate |reg |reg |assumption |assumption].
    + split; [keeps |reg].
Qed.

Lemma destination_steps le n d off size bit :
  PTree.get 74%positive le = Some (Vlong (word n)) ->
  PTree.get 61%positive le = Some (Vptr d off) ->
  PTree.get 90%positive le = Some (Val.of_bool bit) ->
  Mem.loadv Mint64 m (advance d off (word 16)) cp = Some (Vlong (word size)) ->
  represented size -> (bit = false -> n <= 4) ->
  exists mid last, runs forward_result le mid /\
    runs (unless_set 434%positive "__vos_typed_94_72" 93%positive destination_extent) mid last /\
    retained le last /\
    PTree.get 93%positive last = Some (Val.of_bool (bit || (size <? 4 + n))).
Proof.
  intros len ptr flag load fits small.
  set (mid := PTree.set 93%positive (Val.of_bool bit) (PTree.set 433%positive (Val.of_bool bit) le)).
  assert (sent : runs forward_result le mid).
  { unfold forward_result, mid. seq.
    - apply move_bit with (bit := bit); [operation |assumption].
    - apply set_value. apply eval_Etempvar. reg. }
  exists mid. unfold mid in *. destruct bit.
  - eexists. split; [exact sent |]. split.
    + apply unless_steps with (bit := true); [operation |reg |intro k; apply star_refl].
    + split; [keeps |reg].
  - specialize (small eq_refl). eexists. split; [exact sent |]. split.
    + apply unless_steps with (bit := false); [operation |reg |].
      unfold destination_extent. seq.
      * apply sum_steps with (n := n); [operation |reg |exact small].
      * seq.
        -- eapply extent_steps; [operation |operation |operation | |exact load]. reg.
        -- apply compare_steps with (n := n) (size := size);
             [operation |operation |discriminate |discriminate |reg |reg |assumption |assumption].
    + split; [keeps |reg].
Qed.

Local Definition reaches code k le next k' last :=
  star (step2 main) ge (State f code k empty_env le m) E0 (State f next k' empty_env last m).

Lemma proceed a rest k le mid last code k' :
  runs a le mid -> reaches rest k mid code k' last ->
  reaches (Ssequence a rest) k le code k' last.
Proof.
  intros steps more. eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply steps | |reflexivity].
  eapply star_left; [apply step_skip_seq |exact more |reflexivity].
Qed.

Lemma reject_steps le dst name src bad rest k bit :
  In (int_move name, Move32) guard_operations ->
  PTree.get src le = Some (Val.of_bool bit) ->
  reaches (reject_if dst name src bad) (Kseq rest k) le
    (if bit then bad else rest) (if bit then Kseq rest k else k) (PTree.set dst (Val.of_bool bit) le).
Proof.
  intros found arg. unfold reject_if. eapply proceed; [apply (move_bit _ _ _ _ bit); assumption |].
  unfold reaches. eapply star_left with (t1 := E0) (t2 := E0); [| |reflexivity].
  - eapply step_ifthenelse with (v1 := Val.of_bool bit) (b := bit).
    + apply eval_Etempvar. apply PTree.gss.
    + destruct bit; reflexivity.
  - destruct bit; [apply star_refl |apply star_one; apply step_skip_seq].
Qed.

Lemma retained_trans le mid last : retained le mid -> retained mid last -> retained le last.
Proof. intros a b id member. now rewrite (b id member), (a id member). Qed.

Lemma length_steps le inp s off d doff bad tail k :
  PTree.get 74%positive le = Some (Vlong (word (pi_raw_len inp))) ->
  PTree.get 64%positive le = Some (Vptr s off) ->
  PTree.get 61%positive le = Some (Vptr d doff) ->
  Mem.loadv Mint64 m (advance s off (word 16)) cp = Some (Vlong (word (pi_pkt_len inp))) ->
  Mem.loadv Mint64 m (advance d doff (word 16)) cp = Some (Vlong (word (pi_dst_len inp))) ->
  represented (pi_pkt_len inp) -> represented (pi_dst_len inp) -> pi_raw_len inp < 256 ->
  let accepted := evaluate_length extracted_length inp in
  exists last, retained le last /\
    reaches (length_code bad tail) k le (if accepted then tail else bad)
      (if accepted then k else Kseq tail k) last.
Proof.
  intros len pkt dst pl dl ps ds small accepted.
  destruct (packet_steps _ _ _ _ _ len pkt pl ps small) as (first & limit & check & preserved & flag).
  destruct (destination_steps first (pi_raw_len inp) d doff _ _
    ltac:(rewrite preserved by (cbn [In]; tauto); exact len)
    ltac:(rewrite preserved by (cbn [In]; tauto); exact dst)
    flag dl ds ltac:(rewrite orb_false_iff; intros [ok _]; now apply Nat.ltb_ge))
    as (mid & last & forward & check_dst & kept & result).
  pose proof (reject_steps last 441%positive "__vos_typed_94_79" 93%positive bad tail k _
    ltac:(operation) result) as branch_step.
  exists (PTree.set 441%positive (Val.of_bool (((4 <? pi_raw_len inp) ||
    (pi_pkt_len inp <? 4 + pi_raw_len inp)) || (pi_dst_len inp <? 4 + pi_raw_len inp))) last).
  split.
  - eapply retained_trans; [exact preserved |]. eapply retained_trans; [exact kept |].
    unfold retained. intros id member. rewrite PTree.gso; [reflexivity |].
    cbn [In] in member. intuition congruence.
  - unfold length_code. eapply proceed; [exact limit |]. eapply proceed; [exact check |].
    eapply proceed; [exact forward |]. eapply proceed; [exact check_dst |].
    eapply star_left; [apply step_seq | |reflexivity].
    unfold accepted.
    change (evaluate_length extracted_length inp) with
      (negb (((4 <? pi_raw_len inp) || (pi_pkt_len inp <? 4 + pi_raw_len inp))
        || (pi_dst_len inp <? 4 + pi_raw_len inp))).
    destruct (((4 <? pi_raw_len inp) || (pi_pkt_len inp <? 4 + pi_raw_len inp)) ||
      (pi_dst_len inp <? 4 + pi_raw_len inp)); exact branch_step.
Qed.

Theorem guard_execution le inp s off d doff bad_header bad_length tail k :
  PTree.get 82%positive le = Some (octet (packet_byte inp 0)) ->
  PTree.get 84%positive le = Some (octet (packet_byte inp 3)) ->
  PTree.get 74%positive le = Some (Vlong (word (pi_raw_len inp))) ->
  PTree.get 64%positive le = Some (Vptr s off) ->
  PTree.get 61%positive le = Some (Vptr d doff) ->
  Mem.loadv Mint64 m (advance s off (word 16)) cp = Some (Vlong (word (pi_pkt_len inp))) ->
  Mem.loadv Mint64 m (advance d doff (word 16)) cp = Some (Vlong (word (pi_dst_len inp))) ->
  represented (pi_pkt_len inp) -> represented (pi_dst_len inp) ->
  packet_byte inp 0 < 256 -> packet_byte inp 3 < 256 -> pi_raw_len inp < 256 ->
  let valid := evaluate_length extracted_length inp in
  exists last, retained le last /\
    star (step2 main) ge (State f (guard_code bad_header bad_length tail) k empty_env le m) E0
      (if header_ok inp then
         if valid then State f tail k empty_env last m
         else State f bad_length (Kseq tail k) empty_env last m
       else State f bad_header (Kseq (length_code bad_length tail) k) empty_env last m).
Proof.
  intros magic flags len pkt dst pl dl ps ds sa sb small valid.
  destruct (header_flag _ _ _ magic flags sa sb) as [mid [prefix [kept flag]]].
  set (bit := negb (packet_byte inp 0 =? 86) || negb (packet_byte inp 3 =? 1)) in *.
  pose proof (reject_steps mid 412%positive "__vos_typed_94_47" 127%positive bad_header
    (length_code bad_length tail) k bit ltac:(operation) flag) as step.
  set (after := PTree.set 412%positive (Val.of_bool bit) mid) in *.
  assert (preserved : retained le after).
  { eapply retained_trans; [exact kept |]. unfold after. keeps. }
  assert (tests : reaches (guard_code bad_header bad_length tail) k le
    (if bit then bad_header else length_code bad_length tail)
    (if bit then Kseq (length_code bad_length tail) k else k) after).
  { eapply star_left; [apply step_seq | |reflexivity]. eapply proceed; [exact prefix |exact step]. }
  change (header_ok inp) with (negb bit).
  destruct bit.
  - exists after. split; assumption.
  - destruct (length_steps after inp s off d doff bad_length tail k
      ltac:(rewrite preserved by (cbn [In]; tauto); exact len)
      ltac:(rewrite preserved by (cbn [In]; tauto); exact pkt)
      ltac:(rewrite preserved by (cbn [In]; tauto); exact dst) pl dl ps ds small) as [last [same run]].
    exists last. split; [eapply retained_trans; eassumption |].
    eapply star_trans; [exact tests | |reflexivity].
    fold valid in run. destruct valid; exact run.
Qed.
Lemma threshold_steps le tmp name src minimum size :
  In (typed_builtin name Move64, Move64) guard_operations ->
  PTree.get src le = Some (Vlong (word size)) -> represented size -> minimum <= 8 ->
  runs (threshold tmp name src minimum) le
    (PTree.set 87%positive (Val.of_bool (size <? minimum)) (PTree.set tmp (Vlong (word size)) le)).
Proof.
  intros found arg fits bound. unfold threshold. seq.
  - apply move_long with (n := size); assumption.
  - apply set_value. eapply eval_Ebinop with (v1 := Vlong (word size)) (v2 := Vlong (word minimum)).
    + apply eval_Etempvar. apply PTree.gss.
    + apply eval_Econst_long.
    + rewrite <- (unsigned_lt _ _ fits (small_word minimum ltac:(lia))).
      cbn. unfold sem_binarith, sem_cast. cbn. destruct Archi.ptr64; reflexivity.
Qed.

(* Require only the internal helper execution on the actual arguments.
   Derive its call site's argument evaluation, linkage and return steps. *)
Definition disjoint_helper dst pkt answer :=
  exists target helper,
    Genv.find_symbol ge 60%positive = Some target /\
    Genv.find_def ge target = Some (Gfun (Internal helper)) /\
    type_of_function helper = disjoint_type /\ comp_of helper = cp /\
    forall k, star (step2 main) ge (Callstate (Internal helper) [dst; pkt] k m) E0
      (Returnstate (Val.of_bool answer) (call_cont k) m (rettype_of_type type_int32s) cp).

Lemma disjoint_steps le d doff s off answer :
  PTree.get 379%positive le = Some (Vptr d doff) ->
  PTree.get 380%positive le = Some (Vptr s off) ->
  disjoint_helper (Vptr d doff) (Vptr s off) answer ->
  runs disjoint_call le (PTree.set 122%positive (Val.of_bool answer) le).
Proof.
  intros dst pkt (target & helper & symbol & definition & signature & same & run) k.
  assert (found : Genv.find_funct ge (Vptr target Ptrofs.zero) = Some (Internal helper)).
  { unfold Genv.find_funct, Genv.find_funct_ptr. rewrite definition.
    destruct Ptrofs.eq_dec; [reflexivity |contradiction]. }
  assert (intra : Genv.type_of_call cp cp <> Genv.CrossCompartmentCall).
  { rewrite Genv.type_of_call_same_cp. discriminate. }
  specialize (run (Kcall (Some 122%positive) f empty_env le k)).
  eapply star_left with (t1 := E0) (t2 := E0); [|eapply star_trans; [exact run | |reflexivity] |reflexivity].
  - eapply step_call with (vf := Vptr target Ptrofs.zero).
    + reflexivity.
    + eapply eval_Elvalue; [apply eval_Evar_global; [reflexivity |exact symbol |] |apply deref_loc_reference; reflexivity].
      unfold Genv.allowed_addrof, Genv.allowed_addrof_b. now rewrite symbol, definition.
    + eapply eval_Econs; [apply eval_Etempvar; exact dst |reflexivity |].
      eapply eval_Econs; [apply eval_Etempvar; exact pkt |reflexivity |apply eval_Enil].
    + exact found.
    + exact signature.
    + left. rewrite (Genv.find_funct_find_comp_in_genv _ _ found).
      change (flowsto (comp_of helper) cp). rewrite same. auto with comps.
    + change (comp_of (Internal helper)) with (comp_of helper). rewrite same. contradiction.
    + apply call_trace_intra. change (comp_of (Internal helper)) with (comp_of helper). rewrite same. exact intra.
    + change (comp_of (Internal helper)) with (comp_of helper). rewrite same. fold cp.
      destruct cp_eq_dec; congruence.
  - apply star_one. eapply step_returnstate with (optid := Some 122%positive).
    + contradiction.
    + apply return_trace_intra. exact intra.
    + fold cp. destruct cp_eq_dec; congruence.
Qed.

Lemma framing_result le d doff s off short apart :
  PTree.get 61%positive le = Some (Vptr d doff) ->
  PTree.get 64%positive le = Some (Vptr s off) ->
  PTree.get 87%positive le = Some (Val.of_bool short) ->
  (short = false -> disjoint_helper (Vptr d doff) (Vptr s off) apart) ->
  exists last, runs framing_flag le last /\ retained le last /\
    PTree.get 121%positive last = Some (Val.of_bool (short || negb apart)).
Proof.
  intros dst pkt enough helper. unfold framing_flag.
  destruct short.
  - eexists. split.
    + seq.
      * apply move_bit with (bit := true); [operation |assumption].
      * eapply branch with (bit := true); [apply eval_Etempvar; reg |reflexivity |].
        apply set_value. apply eval_Econst_int.
    + split; [keeps |reg].
  - eexists. split.
    + seq.
      * apply move_bit with (bit := false); [operation |assumption].
      * eapply branch with (bit := false); [apply eval_Etempvar; reg |reflexivity |].
        unfold check_overlap. seq.
        -- seq.
           ++ seq.
              ** apply guard_move with (kind := MoveCap) (v := Vptr d doff); [operation |reg |reflexivity |reflexivity].
              ** apply guard_move with (kind := MoveCap) (v := Vptr s off); [operation |reg |reflexivity |reflexivity].
           ++ eapply disjoint_steps; [| |exact (helper eq_refl)]; reg.
        -- seq.
           ++ apply move_bit with (bit := apart); [operation |reg].
           ++ apply set_value with (v := Val.of_bool (negb apart)).
              eapply eval_Ecast with (v1 := Val.of_bool (negb apart)).
              ** eapply eval_Ecast with (v1 := Val.of_bool (negb apart)).
                 --- eapply eval_Eunop with (v1 := Val.of_bool apart);
                       [apply eval_Etempvar; reg |destruct apart; reflexivity].
                 --- destruct apart; cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity.
              ** destruct apart; cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity.
    + split; [keeps |reg].
Qed.

Lemma minimum_steps le d doff s off n size :
  PTree.get 61%positive le = Some (Vptr d doff) ->
  PTree.get 64%positive le = Some (Vptr s off) ->
  Mem.loadv Mint64 m (advance d doff (word 16)) cp = Some (Vlong (word n)) ->
  (8 <= n -> Mem.loadv Mint64 m (advance s off (word 16)) cp = Some (Vlong (word size))) ->
  represented n -> represented size ->
  exists first mid last, runs destination_length le first /\
    runs (threshold 372%positive "__vos_typed_94_4" 80%positive 8) first mid /\
    runs (unless_set 373%positive "__vos_typed_94_5" 87%positive packet_minimum) mid last /\
    retained le last /\ PTree.get 87%positive last = Some (Val.of_bool ((n <? 8) || (size <? 4))).
Proof.
  intros dst pkt dl pl ds ps.
  pose proof (extent_steps le 369%positive "__vos_typed_94_1" 61%positive
    370%positive "__vos_typed_94_2" 371%positive "__vos_typed_94_3" 80%positive d doff n
    ltac:(operation) ltac:(operation) ltac:(operation) dst dl) as length.
  pose proof (threshold_steps _ 372%positive "__vos_typed_94_4" 80%positive 8 n ltac:(operation)
    (PTree.gss _ _ (PTree.set 371%positive (Vlong (word n))
      (PTree.set 370%positive (advance d doff (word 16)) (PTree.set 369%positive (Vptr d doff) le))))
    ds ltac:(lia)) as minimum.
  destruct (n <? 8) eqn:short.
  - do 3 eexists. split; [exact length |]. split; [exact minimum |]. split.
    + apply unless_steps with (bit := true); [operation |reg |intro k; apply star_refl].
    + split; [keeps |reg].
  - apply Nat.ltb_ge in short. do 3 eexists. split; [exact length |]. split; [exact minimum |]. split.
    + apply unless_steps with (bit := false); [operation |reg |].
      unfold packet_minimum. seq.
      * eapply extent_steps; [operation |operation |operation | |exact (pl short)]. reg.
      * apply threshold_steps with (size := size); [operation |reg |exact ps |lia].
    + split; [keeps |reg].
Qed.

Theorem framing_execution le inp s off d doff reject scrub k :
  PTree.get 61%positive le = Some (Vptr d doff) ->
  PTree.get 64%positive le = Some (Vptr s off) ->
  Mem.loadv Mint64 m (advance d doff (word 16)) cp = Some (Vlong (word (pi_dst_len inp))) ->
  (8 <= pi_dst_len inp ->
    Mem.loadv Mint64 m (advance s off (word 16)) cp = Some (Vlong (word (pi_pkt_len inp)))) ->
  represented (pi_dst_len inp) -> represented (pi_pkt_len inp) ->
  (8 <= pi_dst_len inp -> 4 <= pi_pkt_len inp ->
    disjoint_helper (Vptr d doff) (Vptr s off) (Layout.disjoint_test (pi_destination inp) (pi_packet inp))) ->
  exists last, retained le last /\
    star (step2 main) ge (State f (framing_code reject scrub) k empty_env le m) E0
      (if framing_ok inp then State f scrub k empty_env last m
       else State f reject (Kseq scrub k) empty_env last m).
Proof.
  intros dst pkt dl pl ds ps helper.
  destruct (minimum_steps _ _ _ _ _ _ _ dst pkt dl pl ds ps)
    as (first & mid & after & load & minimum & check & same & flag).
  destruct (framing_result after d doff s off _ (Layout.disjoint_test (pi_destination inp) (pi_packet inp))
    ltac:(rewrite same by (cbn [In]; tauto); exact dst)
    ltac:(rewrite same by (cbn [In]; tauto); exact pkt)
    flag ltac:(rewrite orb_false_iff; intros [a b]; apply helper; now apply Nat.ltb_ge))
    as (last & tested & preserved & result).
  assert (matches : ((pi_dst_len inp <? 8) || (pi_pkt_len inp <? 4) ||
    negb (Layout.disjoint_test (pi_destination inp) (pi_packet inp))) = negb (framing_ok inp)).
  { assert (less : forall x y, (x <? y) = negb (y <=? x)).
    { intros x y. destruct (y <=? x) eqn:order.
      - apply Nat.leb_le in order. now apply Nat.ltb_ge.
      - apply Nat.leb_gt in order. now apply Nat.ltb_lt. }
    unfold framing_ok. rewrite !negb_andb, !less. reflexivity. }
  rewrite matches in result.
  pose proof (reject_steps last 382%positive "__vos_typed_94_14" 121%positive reject scrub k _
    ltac:(operation) result) as branch_step.
  exists (PTree.set 382%positive (Val.of_bool (negb (framing_ok inp))) last). split.
  - eapply retained_trans; [exact same |]. eapply retained_trans; [exact preserved |]. keeps.
  - unfold framing_code. destruct (framing_ok inp);
      (eapply proceed; [exact load |]; eapply proceed; [exact minimum |];
       eapply proceed; [exact check |]; eapply star_left; [apply step_seq | |reflexivity];
       eapply proceed; [exact tested |exact branch_step]).
Qed.
End Execution.
