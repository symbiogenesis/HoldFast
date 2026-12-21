(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String Bool.Bool.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Require Import packet_authored_core packet_resources PacketAuthoredBinding PacketClight PacketClightMemory
  PacketClightRead PacketClightLink PacketClightCaller PacketClightLoop PacketClightDecision
  PacketClightGuards PacketClightHeader.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Each [observed field read](PacketDisjoint.ml) moves the descriptor,
   computes the field address, then loads one unsigned word. *)
Record site := Site {
  ptr : ident; addr : ident; value : ident; copy : string; delta : string; load : string
}.
Definition r1 := Site 276%positive 277%positive 278%positive "__vos_typed_60_1" "__vos_typed_60_2" "__vos_typed_60_3".
Definition r4 := Site 279%positive 280%positive 281%positive "__vos_typed_60_4" "__vos_typed_60_5" "__vos_typed_60_6".
Definition r8 := Site 283%positive 284%positive 285%positive "__vos_typed_60_8" "__vos_typed_60_9" "__vos_typed_60_10".
Definition r11 := Site 286%positive 287%positive 288%positive "__vos_typed_60_11" "__vos_typed_60_12" "__vos_typed_60_13".
Definition r14 := Site 289%positive 290%positive 291%positive "__vos_typed_60_14" "__vos_typed_60_15" "__vos_typed_60_16".
Definition r17 := Site 292%positive 293%positive 294%positive "__vos_typed_60_17" "__vos_typed_60_18" "__vos_typed_60_19".
Definition r20 := Site 295%positive 296%positive 297%positive "__vos_typed_60_20" "__vos_typed_60_21" "__vos_typed_60_22".
Definition r23 := Site 298%positive 299%positive 300%positive "__vos_typed_60_23" "__vos_typed_60_24" "__vos_typed_60_25".
Definition r26 := Site 301%positive 302%positive 303%positive "__vos_typed_60_26" "__vos_typed_60_27" "__vos_typed_60_28".
Definition r29 := Site 304%positive 305%positive 306%positive "__vos_typed_60_29" "__vos_typed_60_30" "__vos_typed_60_31".
Definition sites := [r1; r4; r8; r11; r14; r17; r20; r23; r26; r29].
Definition read_ops r :=
  [(typed_builtin (copy r) MoveCap, MoveCap); (typed_builtin (delta r) Advance, Advance);
   (typed_builtin (load r) Load64, Load64)].
Definition flag_op := int_move "__vos_typed_60_7".
Definition operations := (flag_op, Move32) :: flat_map read_ops sites.
Definition implements_disjoint (ge : genv) cp :=
  forall name sg kind m args v,
    In (EF_builtin name sg, kind) operations ->
    interpret cp m kind args = Some v ->
    external_functions_sem name sg ge cp args m E0 v m.

Definition read_field r id n :=
  Ssequence (Ssequence (move_to (ptr r) (copy r) id span_type)
    (emit (addr r) (op (delta r) [span_type; slong] field_type)
      [Etempvar (ptr r) span_type; Econst_long (word n) slong]))
    (emit (value r) (op (load r) [field_type] ulong) [Etempvar (addr r) field_type]).
Definition zero_test r := Ebinop Oeq (Etempvar (value r) ulong) (Econst_long Int64.zero ulong) type_int32s.
Definition either_empty :=
  Ssequence (Ssequence (read_field r1 58%positive 16)
    (Sifthenelse (zero_test r1) (Sset 121%positive (Econst_int Int.one type_int32s))
      (Ssequence (read_field r4 59%positive 16)
        (Sset 121%positive (Ecast (Ecast (zero_test r4) type_bool) type_int32s)))))
    (Ssequence (move_to 282%positive "__vos_typed_60_7" 121%positive type_int32s)
      (Sifthenelse (Etempvar 282%positive type_int32s)
        (Sreturn (Some (Econst_int Int.one type_int32s))) Sskip)).
Definition bases := Ssequence (read_field r8 58%positive 8) (read_field r11 59%positive 8).
Definition test_order := Ebinop Ole (Etempvar 285%positive ulong) (Etempvar 288%positive ulong) type_int32s.
Definition gap size hi lo a b :=
  Ssequence (Ssequence (read_field size a 16) (Ssequence (read_field hi b 8) (read_field lo a 8)))
    (Sreturn (Some (Ebinop Ole (Etempvar (value size) ulong)
      (Ebinop Osub (Etempvar (value hi) ulong) (Etempvar (value lo) ulong) ulong) type_int32s))).
Definition forward := gap r14 r17 r20 58%positive 59%positive.
Definition reverse_gap := gap r23 r26 r29 59%positive 58%positive.
Definition body := Ssequence either_empty
  (Ssequence (Ssequence bases (Sifthenelse test_order forward Sskip)) reverse_gap).
Definition temps :=
  (flat_map (fun r => [(value r, ulong); (addr r, field_type); (ptr r, span_type)])
     [r29; r26; r23; r20; r17; r14; r11; r8] ++
   [(282%positive, type_int32s); (281%positive, ulong); (280%positive, field_type); (279%positive, span_type);
    (278%positive, ulong); (277%positive, field_type); (276%positive, span_type); (121%positive, type_int32s)])%list.
Definition helper cp := mkfunction cp type_int32s cc_default [(58%positive, span_type); (59%positive, span_type)]
  [] temps body.
Definition disjoint_definition (p : Clight.program) cp :=
  exists prefix suffix,
    Ctypes.prog_defs p = (prefix ++ (60%positive, Gfun (Internal (helper cp))) :: suffix)%list /\
    ~ In 60%positive (List.map fst suffix).

Theorem disjoint_operation_types ef kind cp m args v :
  In (ef, kind) operations -> interpret cp m kind args = Some v ->
  Val.has_argtype_list args (sig_args (ef_sig ef)) /\ Val.has_rettype v (sig_res (ef_sig ef)).
Proof.
  intros [same|member] ran.
  - injection same as <- <-. destruct args as [|x [|y rest]]; try discriminate.
    all: destruct x; try discriminate. cbn [interpret] in ran. destruct Int.eq_dec; [|discriminate].
    injection ran as <-. split; repeat constructor.
  - apply in_flat_map in member as [r [_ found]]. cbn [read_ops In] in found.
    repeat destruct found as [same|found]; try contradiction; injection same as <- <-.
    all: first [exact (operation_types pass_packet MoveCap cp m args v ltac:(cbn [packet_operations In]; eauto 12) ran)
               |exact (operation_types cursor_address Advance cp m args v ltac:(cbn [packet_operations In]; eauto 12) ran)
               |exact (operation_types load_cursor Load64 cp m args v ltac:(cbn [packet_operations In]; eauto 12) ran)].
Qed.

Definition num x := Vlong (word (N.to_nat x)).
Definition fits x := represented (N.to_nat x).

Section Disjoint.
Context (p : Clight.program) (f : function) (m : mem).
Let ge := globalenv p.
Let cp := comp_of f.
Let main := comp_of_main p.
Let g := helper cp.
Context (laws : implements_disjoint ge cp).
Local Definition runs code le last :=
  forall k, star (step2 main) ge (State g code k empty_env le m) E0 (State g Sskip k empty_env last m).

Lemma builtin le r dst name ts result kind args vs v :
  In r sites -> In (op name ts result, kind) (read_ops r) ->
  eval_exprlist ge empty_env cp le m args ts vs -> interpret cp m kind vs = Some v ->
  runs (Sbuiltin (Some dst) (op name ts result) ts args) le (PTree.set dst v le).
Proof.
  intros member found evaluated ran k. apply star_one.
  eapply step_builtin with (optid := Some dst) (vres := v).
  - exact evaluated.
  - assert (dispatch : external_call (op name ts result) =
        external_functions_sem name (signature_of_type ts result cc_default)).
    { cbn [sites In] in member. repeat destruct member as [<-|member]; try contradiction;
        cbn [read_ops In] in found; repeat destruct found as [eq|found]; try contradiction;
        unfold typed_builtin, op in eq; injection eq as <- _ _; reflexivity. }
    rewrite dispatch. eapply laws with (kind := kind);
      [right; apply in_flat_map; exists r; split; [exact member |exact found] |exact ran].
  - reflexivity.
Qed.

Definition loaded le r s off n x :=
  PTree.set (value r) (num x) (PTree.set (addr r) (advance s off (word n)) (PTree.set (ptr r) (Vptr s off) le)).
Ltac seq := eapply (sequence_exec p g m).
Ltac long_cast := cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity.
Lemma read_steps le r src s off n x :
  In r sites -> PTree.get src le = Some (Vptr s off) ->
  Mem.loadv Mint64 m (advance s off (word n)) cp = Some (num x) ->
  runs (read_field r src n) le (loaded le r s off n x).
Proof.
  intros member arg field. unfold read_field, loaded. seq.
  - seq.
    + eapply builtin with (vs := [Vptr s off]) (kind := MoveCap); [exact member |now left | |reflexivity].
      eapply eval_Econs; [apply eval_Etempvar; exact arg |reflexivity |apply eval_Enil].
    + eapply builtin with (vs := [Vptr s off; Vlong (word n)]) (kind := Advance);
        [exact member |right; now left | |reflexivity].
      eapply eval_Econs; [apply eval_Etempvar; apply PTree.gss |reflexivity |].
      eapply eval_Econs; [apply eval_Econst_long |long_cast |apply eval_Enil].
  - eapply builtin with (vs := [advance s off (word n)]) (kind := Load64);
      [exact member |right; right; now left | |exact field].
    eapply eval_Econs; [apply eval_Etempvar; apply PTree.gss |reflexivity |apply eval_Enil].
Qed.

Lemma nonzero le r x : fits x -> (0 < x)%N -> PTree.get (value r) le = Some (num x) ->
  eval_expr ge empty_env cp le m (zero_test r) (Val.of_bool false).
Proof.
  intros bounded positive loaded. eapply eval_Ebinop with (v1 := num x) (v2 := Vlong Int64.zero).
  - apply eval_Etempvar. exact loaded.
  - apply eval_Econst_long.
  - assert (different : Int64.eq (word (N.to_nat x)) Int64.zero = false).
    { unfold Int64.eq, word. rewrite Int64.unsigned_zero, (Int64.unsigned_repr _ bounded).
      destruct zeq; [lia |reflexivity]. }
    cbn. unfold sem_binarith, sem_cast. cbn.
    destruct Archi.ptr64; exact (f_equal (fun x => Some (Val.of_bool x)) different).
Qed.

Lemma compare x y :
  fits x -> fits y -> sem_binary_operation ge Ole (num x) ulong (num y) ulong m =
    Some (Val.of_bool (x <=? y)%N).
Proof.
  intros small_x small_y.
  assert (same : negb (Int64.ltu (word (N.to_nat y)) (word (N.to_nat x))) = (x <=? y)%N).
  { rewrite unsigned_lt by assumption. apply Bool.eq_true_iff_eq.
    rewrite negb_true_iff, Nat.ltb_ge, N.leb_le. lia. }
  cbn. unfold sem_binarith, sem_cast. cbn.
  destruct Archi.ptr64; exact (f_equal (fun x => Some (Val.of_bool x)) same).
Qed.

Lemma difference x y :
  fits x -> fits y -> (y <= x)%N ->
  sem_binary_operation ge Osub (num x) ulong (num y) ulong m = Some (num (x - y)%N).
Proof.
  intros small_x small_y order.
  assert (same : Int64.sub (word (N.to_nat x)) (word (N.to_nat y)) = word (N.to_nat (x-y))).
  { unfold Int64.sub, word. rewrite (Int64.unsigned_repr _ small_x), (Int64.unsigned_repr _ small_y).
    f_equal. lia. }
  cbn. unfold sem_sub, sem_binarith, sem_cast. cbn.
  destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) same).
Qed.
(* Executable interval cases. *)
Ltac reg := unfold loaded; repeat rewrite PTree.gso by discriminate; first [apply PTree.gss |eassumption].
Ltac member := cbn [sites In]; tauto.
Ltac read field := eapply read_steps; [member |reg |exact field].
Definition params le d doff s off :=
  PTree.get 58%positive le = Some (Vptr d doff) /\ PTree.get 59%positive le = Some (Vptr s off).

Lemma nonempty_steps le d doff s off n k :
  params le d doff s off -> fits n -> fits k -> (0 < n)%N -> (0 < k)%N ->
  Mem.loadv Mint64 m (advance d doff (word 16)) cp = Some (num n) ->
  Mem.loadv Mint64 m (advance s off (word 16)) cp = Some (num k) ->
  exists last, runs either_empty le last /\ params last d doff s off.
Proof.
  intros [a b] fn fk pn pk dn sk.
  eexists. split.
  - unfold either_empty. seq.
    + seq.
      * read dn.
      * eapply (branch p g m) with (bit := false); [eapply nonzero; [exact fn |exact pn |reg] |reflexivity |].
        seq.
        -- read sk.
        -- apply (set_value p g m) with (v := Val.of_bool false).
           eapply eval_Ecast with (v1 := Val.of_bool false).
           ++ eapply eval_Ecast with (v1 := Val.of_bool false).
              ** eapply nonzero; [exact fk |exact pk |reg].
              ** long_cast.
           ++ long_cast.
    + seq.
      * intro cont. apply star_one. eapply step_builtin with (optid := Some 282%positive)
          (vres := Val.of_bool false) (vargs := [Val.of_bool false]) (m' := m).
        -- eapply eval_Econs; [apply eval_Etempvar; apply PTree.gss |long_cast |apply eval_Enil].
        -- apply (laws "__vos_typed_60_7" (ef_sig flag_op) Move32 m [Val.of_bool false] (Val.of_bool false));
             [now left |reflexivity].
        -- reflexivity.
      * eapply (branch p g m) with (bit := false);
          [apply eval_Etempvar; apply PTree.gss |reflexivity |intro; apply star_refl].
  - cbn [set_opttemp]. split; reg.
Qed.

Lemma order_steps le d doff s off x y :
  params le d doff s off -> fits x -> fits y ->
  Mem.loadv Mint64 m (advance d doff (word 8)) cp = Some (num x) ->
  Mem.loadv Mint64 m (advance s off (word 8)) cp = Some (num y) ->
  exists last, runs bases le last /\ params last d doff s off /\
    eval_expr ge empty_env cp last m test_order (Val.of_bool (x <=? y)%N).
Proof.
  intros [a b] fx fy dx sy. eexists. split.
  - unfold bases. seq; [read dx |read sy].
  - split; [split; reg |]. eapply eval_Ebinop with (v1 := num x) (v2 := num y);
      [apply eval_Etempvar; reg |apply eval_Etempvar; reg |now apply compare].
Qed.

Lemma gap_steps le k size hi lo a b d doff s off x y n :
  In size sites -> In hi sites -> In lo sites ->
  (forall t, In t [size; hi; lo] -> (a <> ptr t /\ a <> addr t /\ a <> value t /\
    b <> ptr t /\ b <> addr t /\ b <> value t)) ->
  value size <> ptr hi -> value size <> addr hi -> value size <> value hi ->
  value size <> ptr lo -> value size <> addr lo -> value size <> value lo ->
  value hi <> ptr lo -> value hi <> addr lo -> value hi <> value lo ->
  PTree.get a le = Some (Vptr d doff) -> PTree.get b le = Some (Vptr s off) ->
  fits x -> fits y -> fits n -> (x <= y)%N ->
  Mem.loadv Mint64 m (advance d doff (word 16)) cp = Some (num n) ->
  Mem.loadv Mint64 m (advance d doff (word 8)) cp = Some (num x) ->
  Mem.loadv Mint64 m (advance s off (word 8)) cp = Some (num y) ->
  star (step2 main) ge (State g (gap size hi lo a b) k empty_env le m) E0
    (Returnstate (Val.of_bool (n <=? y - x)%N) (call_cont k) m (rettype_of_type type_int32s) cp).
Proof.
  intros ms mh ml distinct n1 n2 n3 n4 n5 n6 n7 n8 n9 arg1 arg2 fx fy fn order dn dx sy.
  destruct (distinct size ltac:(now left)) as (as1 & as2 & as3 & bs1 & bs2 & bs3).
  destruct (distinct hi ltac:(right; now left)) as (ah1 & ah2 & ah3 & _).
  assert (loads : runs (Ssequence (read_field size a 16) (Ssequence (read_field hi b 8) (read_field lo a 8))) le
    (loaded (loaded (loaded le size d doff 16 n) hi s off 8 y) lo d doff 8 x)).
  { seq.
    - eapply read_steps; [exact ms |exact arg1 |exact dn].
    - seq.
      + eapply read_steps; [exact mh |unfold loaded; rewrite !PTree.gso by assumption; exact arg2 |exact sy].
      + eapply read_steps; [exact ml |unfold loaded; rewrite !PTree.gso by assumption; exact arg1 |exact dx]. }
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply loads | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  apply star_one. eapply step_return_1 with (v := Val.of_bool (n <=? y - x)%N).
  - eapply eval_Ebinop with (v1 := num n) (v2 := num (y - x)).
    + apply eval_Etempvar. unfold loaded. repeat rewrite PTree.gso by assumption. apply PTree.gss.
    + eapply eval_Ebinop with (v1 := num y) (v2 := num x).
      * apply eval_Etempvar. unfold loaded. repeat rewrite PTree.gso by assumption. apply PTree.gss.
      * apply eval_Etempvar. apply PTree.gss.
      * now apply difference.
    + apply compare; [exact fn |]. clear -fy. unfold fits, represented in *. lia.
  - destruct (n <=? y - x)%N; long_cast.
  - reflexivity.
Qed.
(* The helper is reachable only for nonempty spans. *)
Lemma base_value s off span :
  (Ptrofs.unsigned off + 16 <= Ptrofs.max_unsigned)%Z ->
  field_read cp s off span m Layout.LogicalBaseField ->
  Mem.loadv Mint64 m (advance s off (word 8)) cp = Some (num (Layout.logical_base span)).
Proof.
  intros limit field. unfold advance, Ptrofs.of_int64s, Val.offset_ptr, Mem.loadv.
  change (Int64.signed (word 8)) with 8%Z.
  assert (eight : Ptrofs.unsigned (Ptrofs.repr 8) = 8%Z).
  { apply Ptrofs.unsigned_repr. pose proof (Ptrofs.unsigned_range off). lia. }
  rewrite Ptrofs.add_unsigned, eight, Ptrofs.unsigned_repr; [exact field |].
  pose proof (Ptrofs.unsigned_range off). lia.
Qed.

Ltac gap_ids := intros t [<-|[<-|[<-|[]]]]; repeat split; discriminate.
Theorem disjoint_execution b d doff s off dst pkt capacity :
  disjoint_definition p cp -> d <> b -> s <> b ->
  (Ptrofs.unsigned off + 16 <= Ptrofs.max_unsigned)%Z ->
  (Ptrofs.unsigned doff + 16 <= Ptrofs.max_unsigned)%Z ->
  (capacity <= 2 ^ 36)%N -> Layout.represents capacity dst -> Layout.represents capacity pkt ->
  field_read cp d doff dst m Layout.LengthField -> field_read cp s off pkt m Layout.LengthField ->
  field_read cp d doff dst m Layout.LogicalBaseField -> field_read cp s off pkt m Layout.LogicalBaseField ->
  (0 < Layout.length dst)%N -> (0 < Layout.length pkt)%N ->
  disjoint_helper p f m (Vptr d doff) (Vptr s off) (Layout.disjoint_test dst pkt).
Proof.
  intros (prefix & suffix & defs & unique) db sb ob dob cap [dc dl] [sc sl] dlen plen dbase pbase dn pn.
  assert (linked : exists target, Genv.find_symbol ge 60%positive = Some target /\
      Genv.find_def ge target = Some (Gfun (Internal g))).
  { apply (proj1 (Genv.find_def_symbol p 60%positive (Gfun (Internal g)))).
    eapply (prog_defmap_unique p prefix _ _ suffix); assumption. }
  destruct linked as [target [symbol definition]].
  exists target, g. split; [exact symbol |]. split; [exact definition |].
  split; [reflexivity |]. split; [reflexivity |]. intro k.
  set (le := PTree.set 59%positive (Vptr s off)
    (PTree.set 58%positive (Vptr d doff) (create_undef_temps temps))).
  assert (entered : function_entry2 ge g [Vptr d doff; Vptr s off] m empty_env le m).
  { constructor.
    - constructor.
    - cbn. repeat constructor; cbn; intuition discriminate.
    - unfold list_disjoint. cbn. intros x y px py. intuition congruence.
    - constructor.
    - reflexivity. }
  assert (sizes : fits (Layout.length dst) /\ fits (Layout.length pkt) /\
      fits (Layout.logical_base dst) /\ fits (Layout.logical_base pkt)).
  { unfold fits, represented. change Int64.max_unsigned with 18446744073709551615%Z. lia. }
  destruct sizes as (fn & fm & fx & fy).
  pose proof (length_after_scrub cp b d doff dst m 0%N 0 m db dob dlen eq_refl) as len1.
  pose proof (length_after_scrub cp b s off pkt m 0%N 0 m sb ob plen eq_refl) as len2.
  pose proof (base_value d doff dst dob dbase) as x.
  pose proof (base_value s off pkt ob pbase) as y.
  destruct (nonempty_steps le d doff s off _ _ ltac:(split; reflexivity) fn fm dn pn len1 len2)
    as (mid & nonempty & keep).
  destruct (order_steps mid d doff s off _ _ keep fx fy x y) as (last & load & [a arg] & comp).
  unfold Layout.disjoint_test.
  rewrite (proj2 (N.eqb_neq _ _) ltac:(exact (N.neq_sym _ _ (N.lt_neq _ _ dn)))),
    (proj2 (N.eqb_neq _ _) ltac:(exact (N.neq_sym _ _ (N.lt_neq _ _ pn)))).
  eapply star_left; [apply step_internal_function; exact entered | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply nonempty | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply load | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  eapply star_left; [eapply step_ifthenelse with (b := (Layout.logical_base dst <=? Layout.logical_base pkt)%N);
      [exact comp |destruct (Layout.logical_base dst <=? Layout.logical_base pkt)%N; reflexivity] | |reflexivity].
  destruct (Layout.logical_base dst <=? Layout.logical_base pkt)%N eqn:order.
  - apply N.leb_le in order.
    exact (gap_steps last (Kseq reverse_gap k) r14 r17 r20 58%positive 59%positive d doff s off _ _ _
      ltac:(member) ltac:(member) ltac:(member) ltac:(gap_ids)
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) a arg fx fy fn order len1 x y).
  - apply N.leb_gt in order. eapply star_left; [apply step_skip_seq | |reflexivity].
    exact (gap_steps last k r23 r26 r29 59%positive 58%positive s off d doff _ _ _
      ltac:(member) ltac:(member) ltac:(member) ltac:(gap_ids)
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) arg a fy fx fm (N.lt_le_incl _ _ order) len2 y x).
Qed.
End Disjoint.
