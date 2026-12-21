(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String Bool.Bool Numbers.DecimalString.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Require Import packet_authored_core packet_resources PacketAuthoredBinding PacketClight PacketClightMemory
  PacketClightRead PacketClightLink PacketClightCaller PacketClightLoop PacketClightDecision
  PacketClightGuards PacketClightHeader PacketClightDisjoint PacketClightFill.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The four [rejections](PacketReject.ml) differ only in the temporary and
   token ranges and the error discriminant. The invalidation helper copies
   the destination's three coordinates and clears tag and both permissions. *)
Inductive refusal := Short | Header | Length | Checksum.
Definition reason r := match r with Short => 1 | Header => 2 | Length => 3 | Checksum => 4 end.
Definition first_op r := match r with Short => 15 | Header => 48 | Length => 80 | Checksum => 102 end.
Definition first_tmp r := match r with Short => 383 | Header => 413 | Length => 442 | Checksum => 461 end.
Definition decimal n := NilZero.string_of_uint (Nat.to_uint n).
Definition arm_name r i := "__vos_typed_94_" ++ decimal (first_op r + i).
Definition arm_id r i := Pos.of_nat (first_tmp r + i).
Definition inv_name i := "__vos_typed_57_" ++ decimal i.
Definition inv_id i := Pos.of_nat (255 + i).
Definition i32ptr := Tpointer type_int32s noattr.
Definition resultptr := span_pointer 11%positive.
Definition recordptr := span_pointer 8%positive.
Definition offset_to dst name src t u n :=
  emit dst (op name [t; slong] u) [Etempvar src t; Econst_long (word n) slong].
Definition store_int name src n :=
  Sbuiltin None (op name [i32ptr; type_int32s] Tvoid) [i32ptr; type_int32s]
    [Etempvar src i32ptr; Econst_int (Int.repr (Z.of_nat n)) type_int32s].
Definition store_long name src e :=
  Sbuiltin None (op name [field_type; ulong] Tvoid) [field_type; ulong] [Etempvar src field_type; e].

Definition copy_coordinate i j n :=
  Ssequence (Ssequence (move_to (inv_id i) (inv_name j) 44%positive span_type)
    (offset_to (inv_id (i+1)) (inv_name (j+1)) (inv_id i) span_type field_type n))
    (Ssequence (Ssequence (Ssequence (move_to (inv_id (i+2)) (inv_name (j+2)) 48%positive span_type)
      (offset_to (inv_id (i+3)) (inv_name (j+3)) (inv_id (i+2)) span_type field_type n))
      (emit (inv_id (i+4)) (op (inv_name (j+4)) [field_type] ulong) [Etempvar (inv_id (i+3)) field_type]))
      (store_long (inv_name (j+5)) (inv_id (i+1)) (Etempvar (inv_id (i+4)) ulong))).
Definition clear_permission i j n :=
  Ssequence (Ssequence (move_to (inv_id i) (inv_name j) 44%positive span_type)
    (offset_to (inv_id (i+1)) (inv_name (j+1)) (inv_id i) span_type i32ptr n))
    (store_int (inv_name (j+2)) (inv_id (i+1)) 0).
Definition invalidate_body :=
  Ssequence (copy_coordinate 0 1 0)
  (Ssequence (copy_coordinate 5 7 8)
  (Ssequence (copy_coordinate 10 13 16)
  (Ssequence (clear_permission 15 19 24)
  (Ssequence (clear_permission 17 22 28) (clear_permission 19 25 32))))).
Definition inv_temps :=
  combine (List.map inv_id (rev (seq 0 21)))
    ([i32ptr; span_type; i32ptr; span_type; i32ptr; span_type] ++
      List.concat (repeat [ulong; field_type; span_type; field_type; span_type] 3))%list.
Definition invalidate cp := mkfunction cp Tvoid cc_default
  [(44%positive, span_type); (48%positive, span_type)] [] inv_temps invalidate_body.
Definition invalidate_definition (p : Clight.program) cp :=
  exists prefix suffix,
    Ctypes.prog_defs p = (prefix ++ (57%positive, Gfun (Internal (invalidate cp))) :: suffix)%list /\
    ~ In 57%positive (List.map fst suffix).

Definition status_code r i j field value :=
  Ssequence (Ssequence (move_to (arm_id r i) (arm_name r j) 44%positive resultptr)
    (offset_to (arm_id r (i+1)) (arm_name r (j+1)) (arm_id r i) resultptr i32ptr field))
    (store_int (arm_name r (j+2)) (arm_id r (i+1)) value).
Definition result_field r i j field t :=
  Ssequence (Ssequence (move_to (arm_id r i) (arm_name r j) 44%positive resultptr)
    (offset_to (arm_id r (i+1)) (arm_name r (j+1)) (arm_id r i) resultptr recordptr 8))
    (offset_to (arm_id r (i+2)) (arm_name r (j+2)) (arm_id r (i+1)) recordptr t field).
Definition count_code r :=
  Ssequence (result_field r 4 6 0 field_type)
    (store_long (arm_name r 9) (arm_id r 6) (Econst_long Int64.zero ulong)).
Definition prepare_invalidation r :=
  Ssequence (Ssequence (result_field r 7 10 8 span_type)
    (move_to (arm_id r 10) (arm_name r 13) (arm_id r 9) span_type))
    (move_to (arm_id r 11) (arm_name r 14) 61%positive span_type).
Definition invoke_invalidation r :=
  Scall None (Evar 57%positive (Tfunction [span_type; span_type] Tvoid cc_default))
    [Etempvar (arm_id r 10) span_type; Etempvar (arm_id r 11) span_type].
Definition reject_code r :=
  Ssequence (status_code r 0 0 0 0)
  (Ssequence (status_code r 2 3 4 (reason r))
  (Ssequence (count_code r)
  (Ssequence (Ssequence (prepare_invalidation r) (invoke_invalidation r)) (Sreturn None)))).

(* The source manifest distinguishes taking an address from moving a
   pointer. Both preserve the pointer here. Only stores can change memory. *)
Inductive reject_kind := CopyPtr | FieldAddr | Shift | ReadLong | WriteInt | WriteLong.
Definition reject_ef name kind :=
  match kind with
  | CopyPtr | FieldAddr => op name [span_type] span_type
  | Shift => op name [span_type; slong] field_type
  | ReadLong => op name [field_type] ulong
  | WriteInt => op name [i32ptr; type_int32s] Tvoid
  | WriteLong => op name [field_type; ulong] Tvoid
  end.
Definition inv_ops := combine (List.map inv_name (seq 1 27))
  (List.concat (repeat [CopyPtr; Shift; CopyPtr; Shift; ReadLong; WriteLong] 3)
    ++ List.concat (repeat [CopyPtr; Shift; WriteInt] 3))%list.
Definition arm_ops r := combine (List.map (arm_name r) (seq 0 15))
  [CopyPtr; Shift; WriteInt; CopyPtr; Shift; WriteInt; CopyPtr; Shift; Shift; WriteLong;
   CopyPtr; Shift; Shift; FieldAddr; CopyPtr].
Definition reject_ops := (inv_ops ++ flat_map arm_ops [Short; Header; Length; Checksum])%list.
Inductive reject_effect cp m : reject_kind -> list val -> val -> mem -> Prop :=
| copy_ptr b ofs : reject_effect cp m CopyPtr [Vptr b ofs] (Vptr b ofs) m
| field_addr b ofs : reject_effect cp m FieldAddr [Vptr b ofs] (Vptr b ofs) m
| shift_ptr b ofs delta : reject_effect cp m Shift [Vptr b ofs; Vlong delta] (advance b ofs delta) m
| read_long b ofs x : Mem.loadv Mint64 m (Vptr b ofs) cp = Some (Vlong x) ->
    reject_effect cp m ReadLong [Vptr b ofs] (Vlong x) m
| put_int b ofs x after : Mem.storev Mint32 m (Vptr b ofs) (Vint x) cp = Some after ->
    reject_effect cp m WriteInt [Vptr b ofs; Vint x] Vundef after
| put_long b ofs x after : Mem.storev Mint64 m (Vptr b ofs) (Vlong x) cp = Some after ->
    reject_effect cp m WriteLong [Vptr b ofs; Vlong x] Vundef after.

Definition implements_rejections (ge : genv) cp :=
  forall name kind m args result after, In (name, kind) reject_ops ->
    reject_effect cp m kind args result after ->
    external_functions_sem name (ef_sig (reject_ef name kind)) ge cp args m E0 result after.

Theorem reject_operation_types name kind cp m args result after :
  reject_effect cp m kind args result after ->
  let sig := ef_sig (reject_ef name kind) in
  Val.has_argtype_list args (sig_args sig) /\ Val.has_rettype result (sig_res sig).
Proof. intros ran. destruct ran; split; repeat constructor. Qed.

(* The result occupies its own block at offset zero. Each scalar field
   needs only writable access. The final four padding bytes are untouched. *)
Inductive slot := Success | Error | Count | Cursor | Base | Extent | Tag | Readable | WritableFlag.
Definition fields := [Success; Error; Count; Cursor; Base; Extent; Tag; Readable; WritableFlag].
Definition chunk x := match x with Count | Cursor | Base | Extent => Mint64 | _ => Mint32 end.
Definition layout_slot x :=
  match x with
  | Success => Layout.ResultOkFlag
  | Error => Layout.ResultErrorCode
  | Count => Layout.ResultCopiedBytes
  | Cursor => Layout.ResultViewField Layout.CursorField
  | Base => Layout.ResultViewField Layout.LogicalBaseField
  | Extent => Layout.ResultViewField Layout.LengthField
  | Tag => Layout.ResultViewField Layout.TagField
  | Readable => Layout.ResultViewField Layout.ReadPermissionField
  | WritableFlag => Layout.ResultViewField Layout.WritePermissionField
  end.
Definition position x := Z.of_N (Layout.result_field_offset (layout_slot x)).
Definition contents span r x :=
  match x with
  | Error => Vint (Int.repr (Z.of_nat (reason r)))
  | Count => Vlong Int64.zero
  | Cursor => packet_field span true Layout.CursorField
  | Base => packet_field span true Layout.LogicalBaseField
  | Extent => packet_field span true Layout.LengthField
  | _ => Vint Int.zero
  end.
Definition result_ready cp o m := forall x, Mem.valid_access m (chunk x) o (position x) Writable cp.
Definition result_reads cp o span r m x := Mem.load (chunk x) m o (position x) cp = Some (contents span r x).

Theorem fresh_result cp o span r h fresh :
  Mem.alloc h cp 0 56 = (fresh, o) ->
  (forall x, ~ result_reads cp o span r fresh x) /\ result_ready cp o fresh /\
  (forall x, size_chunk (chunk x) = Z.of_N (Layout.result_field_width (layout_slot x))).
Proof.
  intro allocated. split.
  - intros x loaded.
    pose proof (Mem.load_alloc_same _ _ _ _ _ _ allocated _ _ _ _ loaded) as undef.
    destruct x; discriminate.
  - split; [|intros []; reflexivity].
    intro x. apply Mem.valid_access_freeable_any.
    apply (Mem.valid_access_alloc_same _ _ _ _ _ _ allocated);
      destruct x; cbn; try lia; apply Z.mod_divide; solve [lia | reflexivity].
Qed.

Section Results.
Context (cp : compartment) (o : block) (span : Layout.Span) (r : refusal).
Fixpoint publish xs (m : mem) : option mem :=
  match xs with
  | [] => Some m
  | x :: rest =>
      match Mem.store (chunk x) m o (position x) (contents span r x) cp with
      | None => None
      | Some mid => publish rest mid
      end
  end.

Lemma write_ready xs m :
  result_ready cp o m -> exists after, publish xs m = Some after.
Proof.
  revert m. induction xs as [|x xs IH]; intros m valid; [now exists m |].
  destruct (Mem.valid_access_store _ _ _ _ _ (contents span r x) (valid x)) as [mid ok].
  cbn [publish]. rewrite ok. apply IH. intro y. apply (Mem.store_valid_access_1 _ _ _ _ _ _ _ ok). apply valid.
Qed.

Lemma result_observation xs m after x :
  publish xs m = Some after -> In x xs \/ result_reads cp o span r m x ->
  result_reads cp o span r after x.
Proof.
  revert m. induction xs as [|y rest IH]; intros m done known; cbn [publish] in done.
  - injection done as <-. now destruct known as [[]|].
  - destruct (Mem.store _ _ _ _ _ _) as [mid|] eqn:stored; [|discriminate].
    apply (IH _ done).
    assert (same : {y = x} + {y <> x}) by decide equality.
    destruct same as [->|different].
    + right. unfold result_reads. rewrite (Mem.load_store_same _ _ _ _ _ _ _ stored).
      destruct x; reflexivity.
    + destruct known as [[equal|later]|loaded]; [contradiction|now left|].
      right. unfold result_reads. rewrite (Mem.load_store_other _ _ _ _ _ _ _ stored); [exact loaded|].
      destruct x,y; try contradiction; cbn; lia.
Qed.

Theorem rejection_result m after :
  publish fields m = Some after ->
  (forall x, result_reads cp o span r after x) /\ framed o m after 0%N 52.
Proof.
  intro done. split.
  - intro x. eapply result_observation; [exact done|left]. destruct x; cbn; auto 10.
  - revert m done. generalize fields. intro xs. induction xs as [|x rest IH]; intros m done.
    + injection done as <-. intros ch obj pos reader _; reflexivity.
    + cbn [publish] in done. destruct (Mem.store _ _ _ _ _ _) as [mid|] eqn:stored; [|discriminate].
      intros ch obj pos reader outside. rewrite (IH mid done _ _ _ _ outside).
      apply (Mem.load_store_other _ _ _ _ _ _ _ stored). destruct outside as [ne|bounds]; [now left|].
      right. destruct x; cbn in *; lia.
Qed.
End Results.

(* In the observed helper the two span arguments are pointers to the
   result view and the destination. All three input loads must survive
   the result stores even when framing failed. *)
Definition coordinates cp d span m :=
  field_read cp d Ptrofs.zero span m Layout.CursorField /\
  field_read cp d Ptrofs.zero span m Layout.LogicalBaseField /\
  field_read cp d Ptrofs.zero span m Layout.LengthField.

Lemma coordinates_stable cp d span m ch o pos v after :
  d <> o -> coordinates cp d span m -> Mem.store ch m o pos v cp = Some after ->
  coordinates cp d span after.
Proof.
  intros apart [cursor [base length]] stored.
  unfold coordinates, field_read. repeat split;
    rewrite (Mem.load_store_other _ _ _ _ _ _ _ stored) by (now left); assumption.
Qed.

Lemma address_delta n k :
  (0 <= n)%Z -> (n + Z.of_nat k <= 52)%Z ->
  Ptrofs.add (Ptrofs.repr n) (Ptrofs.of_int64s (word k)) = Ptrofs.repr (n + Z.of_nat k).
Proof.
  intros lo hi. unfold Ptrofs.of_int64s, word.
  assert (bound : (52 <= Ptrofs.max_unsigned)%Z).
  { unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize.
    destruct Archi.ptr64; vm_compute; discriminate. }
  rewrite Int64.signed_repr by (change Int64.min_signed with (-9223372036854775808)%Z;
    change Int64.max_signed with 9223372036854775807%Z; lia).
  rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr by lia. reflexivity.
Qed.
Lemma small_offset n :
  (0 <= n <= 52)%Z -> Ptrofs.unsigned (Ptrofs.repr n) = n.
Proof.
  intro small. apply Ptrofs.unsigned_repr.
  unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize.
  destruct Archi.ptr64; [change (0 <= n <= 18446744073709551615)%Z |change (0 <= n <= 4294967295)%Z]; lia.
Qed.

Section Execution.
Context (p : Clight.program) (f : function).
Let cp := comp_of f.
Let ge := globalenv p.
Let main := comp_of_main p.
Let inv := invalidate cp.
Context (law : implements_rejections ge cp).

Lemma emit_step g m le dst name ts t kind args vs v after :
  comp_of g = cp -> In (name, kind) reject_ops ->
  external_call (op name ts t) = external_functions_sem name (ef_sig (reject_ef name kind)) ->
  eval_exprlist ge empty_env cp le m args ts vs -> reject_effect cp m kind vs v after ->
  PacketClightFill.steps p g (Sbuiltin dst (op name ts t) ts args) le m (set_opttemp dst v le) after.
Proof.
  intros same site dispatch arg effect k. apply star_one.
  eapply step_builtin with (optid := dst) (vres := v).
  - rewrite same. exact arg.
  - rewrite same, dispatch. exact (law _ _ _ _ _ _ site effect).
  - reflexivity.
Qed.

Definition at_ptr b n := Vptr b (Ptrofs.repr n).
Lemma shift_step g m le dst name src t u n b a z :
  comp_of g = cp -> In (name, Shift) reject_ops ->
  external_call (op name [t; slong] u) = external_functions_sem name (ef_sig (reject_ef name Shift)) ->
  PTree.get src le = Some (at_ptr b a) -> sem_cast (at_ptr b a) t t m = Some (at_ptr b a) ->
  (0 <= a)%Z -> (a + Z.of_nat n = z)%Z -> (z <= 52)%Z ->
  PacketClightFill.steps p g (offset_to dst name src t u n) le m (PTree.set dst (at_ptr b z) le) m.
Proof.
  intros same site dispatch ptr cast small <- limit.
  eapply emit_step with (dst := Some dst) (vs := [at_ptr b a; Vlong (word n)]) (v := at_ptr b (a + Z.of_nat n));
    [exact same|exact site|exact dispatch| |].
  - eapply eval_Econs; [apply eval_Etempvar; exact ptr|exact cast|].
    eapply eval_Econs; [apply eval_Econst_long |cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity|apply eval_Enil].
  - unfold at_ptr. rewrite <- address_delta by lia. constructor.
Qed.

Lemma move_step g m le dst name src t b a kind :
  comp_of g = cp -> In (name, kind) reject_ops ->
  external_call (op name [t] t) = external_functions_sem name (ef_sig (reject_ef name kind)) ->
  PTree.get src le = Some (at_ptr b a) -> sem_cast (at_ptr b a) t t m = Some (at_ptr b a) ->
  (kind = CopyPtr \/ kind = FieldAddr) ->
  PacketClightFill.steps p g (move_to dst name src t) le m (PTree.set dst (at_ptr b a) le) m.
Proof.
  intros same site dispatch ptr cast role.
  eapply emit_step with (dst := Some dst) (vs := [at_ptr b a]) (v := at_ptr b a);
    [exact same|exact site|exact dispatch| |].
  - eapply eval_Econs; [apply eval_Etempvar; exact ptr |exact cast |apply eval_Enil].
  - destruct role as [->| ->]; constructor.
Qed.

Lemma int_step g m le name src n b a after :
  comp_of g = cp -> In (name, WriteInt) reject_ops ->
  external_call (op name [i32ptr; type_int32s] Tvoid) =
    external_functions_sem name (ef_sig (reject_ef name WriteInt)) ->
  PTree.get src le = Some (at_ptr b a) -> (0 <= a <= 52)%Z ->
  Mem.store Mint32 m b a (Vint (Int.repr (Z.of_nat n))) cp = Some after ->
  PacketClightFill.steps p g (store_int name src n) le m le after.
Proof.
  intros same site dispatch ptr bound stored.
  eapply emit_step with (dst := None) (vs := [at_ptr b a; Vint (Int.repr (Z.of_nat n))]) (v := Vundef);
    [exact same|exact site|exact dispatch| |].
  - eapply eval_Econs; [apply eval_Etempvar; exact ptr|reflexivity|].
    eapply eval_Econs; [apply eval_Econst_int|cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity|apply eval_Enil].
  - constructor. unfold Mem.storev. now rewrite small_offset.
Qed.

Lemma long_step g m le name src e b a v after :
  comp_of g = cp -> In (name, WriteLong) reject_ops ->
  external_call (op name [field_type; ulong] Tvoid) =
    external_functions_sem name (ef_sig (reject_ef name WriteLong)) ->
  PTree.get src le = Some (at_ptr b a) -> (0 <= a <= 52)%Z ->
  eval_expr ge empty_env cp le m e (Vlong v) -> typeof e = ulong ->
  Mem.store Mint64 m b a (Vlong v) cp = Some after ->
  PacketClightFill.steps p g (store_long name src e) le m le after.
Proof.
  intros same site dispatch ptr bound value ty stored.
  eapply emit_step with (dst := None) (vs := [at_ptr b a; Vlong v]) (v := Vundef);
    [exact same|exact site|exact dispatch| |].
  - eapply eval_Econs; [apply eval_Etempvar; exact ptr|reflexivity|].
    eapply eval_Econs; [exact value|rewrite ty; cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity|apply eval_Enil].
  - constructor. unfold Mem.storev. now rewrite small_offset.
Qed.

Lemma read_step m le name src dst b a v :
  In (name, ReadLong) reject_ops ->
  external_call (op name [field_type] ulong) = external_functions_sem name (ef_sig (reject_ef name ReadLong)) ->
  PTree.get src le = Some (at_ptr b a) -> (0 <= a <= 52)%Z ->
  Mem.load Mint64 m b a cp = Some (Vlong v) ->
  PacketClightFill.steps p inv (emit dst (op name [field_type] ulong) [Etempvar src field_type])
    le m (PTree.set dst (Vlong v) le) m.
Proof.
  intros site dispatch ptr bound loaded.
  eapply emit_step with (dst := Some dst) (vs := [at_ptr b a]) (v := Vlong v);
    [reflexivity|exact site|exact dispatch| |].
  - eapply eval_Econs; [apply eval_Etempvar; exact ptr|reflexivity|apply eval_Enil].
  - constructor. unfold Mem.loadv. now rewrite small_offset.
Qed.

Ltac hit :=
  repeat rewrite PTree.gso by discriminate; first [apply PTree.gss|eassumption].
Ltac token :=
  apply in_or_app;
  lazymatch goal with
  | |- In (inv_name _, _) _ \/ _ => left; cbn [inv_ops seq combine List.map List.concat repeat app In]
  | |- In (arm_name ?r _, _) _ \/ _ =>
      right; apply in_flat_map; exists r; split;
      [destruct r; cbn [In]; tauto |cbn [arm_ops seq combine List.map In]]
  end;
  repeat (first [left; reflexivity|right]).
Ltac dispatch := first [reflexivity|match goal with r : refusal |- _ => destruct r; reflexivity end].
Ltac mv := eapply move_step with (kind := CopyPtr); [reflexivity|token|dispatch|hit|reflexivity|now left].
Ltac shift amount := eapply shift_step with (z := Z.of_nat amount); [reflexivity|token|dispatch|hit|reflexivity|lia|reflexivity|lia].
Ltac write32 put := eapply int_step; [reflexivity|token|dispatch|hit|lia|exact put].
Ltac write64 put := eapply long_step; [reflexivity|token|dispatch|hit|lia|apply eval_Etempvar; hit|reflexivity|exact put].
Ltac consume done put :=
  cbn [publish] in done;
  let mid := fresh "mid" in
  lazymatch type of done with
  | match ?store with Some _ => _ | None => _ end = _ => destruct store as [mid|] eqn:put; [|discriminate]
  end.

Let inv_args o d := [at_ptr o 16; at_ptr d 0].
Let inv_regs o d :=
  PTree.set 48%positive (at_ptr d 0)
    (PTree.set 44%positive (at_ptr o 16) (create_undef_temps inv_temps)).

Theorem invalidation_execution o d span r m after :
  d <> o -> coordinates cp d span m ->
  publish cp o span r [Cursor; Base; Extent; Tag; Readable; WritableFlag] m = Some after ->
  exists last, PacketClightFill.steps p inv invalidate_body (inv_regs o d) m last after.
Proof.
  intros apart valid done.
  consume done put1. consume done put2. consume done put3.
  consume done put4. consume done put5. consume done put6. injection done as <-.
  pose proof (coordinates_stable _ _ _ _ _ _ _ _ _ apart valid put1) as valid2.
  pose proof (coordinates_stable _ _ _ _ _ _ _ _ _ apart valid2 put2) as valid3.
  destruct valid as [cursor _]. destruct valid2 as [_ [base _]]. destruct valid3 as [_ [_ len]].
  unfold field_read, field_address in cursor, base, len. rewrite Ptrofs.unsigned_zero in cursor, base, len.
  eexists. unfold invalidate_body, copy_coordinate, clear_permission, inv_regs.
  repeat eapply compose.
  - mv.
  - shift 16.
  - mv.
  - shift 0.
  - eapply read_step; [token|dispatch|hit|lia|exact cursor].
  - write64 put1.
  - mv.
  - shift 24.
  - mv.
  - shift 8.
  - eapply read_step; [token|dispatch|hit|lia|exact base].
  - write64 put2.
  - mv.
  - shift 32.
  - mv.
  - shift 16.
  - eapply read_step; [token|dispatch|hit|lia|exact len].
  - write64 put3.
  - mv.
  - shift 40.
  - write32 put4.
  - mv.
  - shift 44.
  - write32 put5.
  - mv.
  - shift 48.
  - write32 put6.
Qed.

Lemma invoke_steps r o d span m after le :
  invalidate_definition p cp -> d <> o -> coordinates cp d span m ->
  publish cp o span r [Cursor; Base; Extent; Tag; Readable; WritableFlag] m = Some after ->
  PTree.get (arm_id r 10) le = Some (at_ptr o 16) -> PTree.get (arm_id r 11) le = Some (at_ptr d 0) ->
  PacketClightFill.steps p f (invoke_invalidation r) le m le after.
Proof.
  intros (prefix & suffix & defs & unique) apart valid done view dst k.
  assert (linked : exists target, Genv.find_symbol ge 57%positive = Some target /\
    Genv.find_def ge target = Some (Gfun (Internal inv))).
  { apply (proj1 (Genv.find_def_symbol p 57%positive (Gfun (Internal inv)))).
    eapply (prog_defmap_unique p prefix _ _ suffix); assumption. }
  destruct linked as [target [symbol definition]].
  assert (found : Genv.find_funct ge (Vptr target Ptrofs.zero) = Some (Internal inv)).
  { unfold Genv.find_funct, Genv.find_funct_ptr. rewrite definition.
    destruct Ptrofs.eq_dec; [reflexivity |contradiction]. }
  assert (intra : Genv.type_of_call cp cp <> Genv.CrossCompartmentCall).
  { rewrite Genv.type_of_call_same_cp. discriminate. }
  eapply star_left with (t1 := E0) (t2 := E0); [| |reflexivity].
  - eapply step_call with (vf := Vptr target Ptrofs.zero) (m' := m) (vargs := inv_args o d).
    + reflexivity.
    + eapply eval_Elvalue; [apply eval_Evar_global; [reflexivity |exact symbol |] |apply deref_loc_reference; reflexivity].
      unfold Genv.allowed_addrof, Genv.allowed_addrof_b. fold ge. now rewrite symbol, definition.
    + eapply eval_Econs; [apply eval_Etempvar; exact view |reflexivity |].
      eapply eval_Econs; [apply eval_Etempvar; exact dst |reflexivity |apply eval_Enil].
    + exact found.
    + reflexivity.
    + left. fold ge. rewrite (Genv.find_funct_find_comp_in_genv _ _ found). change (flowsto cp cp). auto with comps.
    + contradiction.
    + apply call_trace_intra. exact intra.
    + change (comp_of (Internal inv)) with cp. fold cp. destruct cp_eq_dec; congruence.
  - assert (entered : function_entry2 ge inv (inv_args o d) m empty_env (inv_regs o d) m).
    { constructor.
      - constructor.
      - cbn. repeat constructor; cbn; intuition discriminate.
      - unfold list_disjoint. cbn. intros x y px py. intuition congruence.
      - constructor.
      - reflexivity. }
    eapply star_left; [apply step_internal_function; exact entered | |reflexivity].
    destruct (invalidation_execution o d span r m after apart valid done) as [last run].
    eapply star_trans; [apply run | |reflexivity].
    eapply star_left; [apply step_skip_call with (m' := after); [exact I |reflexivity] | |reflexivity].
    apply star_one. eapply step_returnstate with (optid := None).
    + contradiction.
    + apply return_trace_intra. exact intra.
    + change (comp_of inv) with cp. fold cp. destruct cp_eq_dec; congruence.
Qed.

Lemma sequence_return a b le m mid next k after :
  PacketClightFill.steps p f a le m mid next ->
  star (step2 main) ge (State f b k empty_env mid next) E0
    (Returnstate Vundef (call_cont k) after (rettype_of_type (fn_return f)) cp) ->
  star (step2 main) ge (State f (Ssequence a b) k empty_env le m) E0
    (Returnstate Vundef (call_cont k) after (rettype_of_type (fn_return f)) cp).
Proof.
  intros first second. eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply first | |reflexivity].
  eapply star_left; [apply step_skip_seq |exact second |reflexivity].
Qed.

Ltac arm_hit := repeat rewrite PTree.gso by (match goal with r : refusal |- _ => destruct r; discriminate end);
  first [apply PTree.gss|eassumption].
Ltac arm_move := eapply move_step with (kind := CopyPtr); [reflexivity|token|dispatch|arm_hit|reflexivity|now left].
Ltac arm_shift amount := eapply shift_step with (z := Z.of_nat amount);
  [reflexivity|token|dispatch|arm_hit|reflexivity|lia|reflexivity|lia].

Theorem rejection_execution r o d span m le k :
  invalidate_definition p cp -> d <> o -> coordinates cp d span m ->
  result_ready cp o m ->
  PTree.get 44%positive le = Some (at_ptr o 0) -> PTree.get 61%positive le = Some (at_ptr d 0) ->
  exists after, star (step2 main) ge (State f (reject_code r) k empty_env le m) E0
    (Returnstate Vundef (call_cont k) after (rettype_of_type (fn_return f)) cp) /\
    publish cp o span r fields m = Some after /\
    (forall x, result_reads cp o span r after x) /\ framed o m after 0%N 52.
Proof.
  intros linked apart valid ready out dst.
  destruct (write_ready cp o span r fields m ready) as [after done].
  exists after. split; [|exact (conj done (rejection_result _ _ _ _ _ _ done))].
  unfold fields in done. consume done put1. consume done put2. consume done put3.
  pose proof (coordinates_stable _ _ _ _ _ _ _ _ _ apart valid put1) as valid2.
  pose proof (coordinates_stable _ _ _ _ _ _ _ _ _ apart valid2 put2) as valid3.
  pose proof (coordinates_stable _ _ _ _ _ _ _ _ _ apart valid3 put3) as valid4.
  unfold reject_code, status_code, count_code, prepare_invalidation, result_field.
  eapply sequence_return.
  - repeat eapply compose.
    + arm_move.
    + arm_shift 0.
    + eapply int_step; [reflexivity|token|dispatch|arm_hit|lia|exact put1].
  - eapply sequence_return.
    + repeat eapply compose.
      * arm_move.
      * arm_shift 4.
      * eapply int_step; [reflexivity|token|dispatch|arm_hit|lia|exact put2].
    + eapply sequence_return.
      * repeat eapply compose.
        -- arm_move.
        -- arm_shift 8.
        -- arm_shift 8.
        -- eapply long_step; [reflexivity|token|dispatch|arm_hit|lia|apply eval_Econst_long|reflexivity|exact put3].
      * eapply sequence_return with (next := after).
        -- repeat eapply compose.
           ++ arm_move.
           ++ arm_shift 8.
           ++ arm_shift 16.
           ++ eapply move_step with (kind := FieldAddr); [reflexivity|token|dispatch|arm_hit|reflexivity|now right].
           ++ arm_move.
           ++ eapply invoke_steps; [exact linked|exact apart|exact valid4|exact done|arm_hit|arm_hit].
        -- apply star_one. apply step_return_0. reflexivity.
Qed.
End Execution.

Definition refusal_exit r :=
  match r with
  | Short => ExitFramingShort
  | Header => ExitBadMagicOrFlags
  | Length => ExitLengthOutOfBounds
  | Checksum => ExitChecksumRejected
  end.

Lemma arming cp b d o span m start count after :
  d <> b -> coordinates cp d span m -> result_ready cp o m ->
  stores b cp m start (fun _ => 0) count = Some after ->
  coordinates cp d span after /\ result_ready cp o after.
Proof.
  intros apart valid ready. revert after.
  induction count as [|n IH]; intros after scrub; cbn [stores] in scrub.
  - injection scrub as <-. auto.
  - destruct (stores b cp m start (fun _ => 0) n) as [mid|] eqn:prev; [|discriminate].
    destruct (IH mid eq_refl) as [loaded grant]. unfold store_byte in scrub.
    split; [exact (coordinates_stable _ _ _ _ _ _ _ _ _ apart loaded scrub) |].
    intro x. apply (Mem.store_valid_access_1 _ _ _ _ _ _ _ scrub). apply grant.
Qed.

Lemma publication_access cp o span r xs m after b q :
  publish cp o span r xs m = Some after ->
  writable_byte b cp m q -> writable_byte b cp after q.
Proof.
  revert m. induction xs as [|x rest IH]; intros m published access.
  - now injection published as <-.
  - cbn [publish] in published. destruct (Mem.store _ _ _ _ _ _) as [mid|] eqn:stored; [|discriminate].
    apply (IH mid published). apply (Mem.store_valid_access_1 _ _ _ _ _ _ _ stored). exact access.
Qed.

Definition validator_code tail :=
  framing_code (reject_code Short) (Ssequence scrub_code
    (header_code (Ssequence widen_length
      (guard_code (reject_code Header) (reject_code Length) (decision (reject_code Checksum) tail))))).

(* Join all four Clight returns to the same [erased run](PacketClightMemory.v#packet_memory).
   The result writes change the overall memory even on framing failure.
   The caller observes the same arena bytes as before those writes. *)
Definition validator_params :=
  [(43%positive, byte_pointer); (44%positive, resultptr); (61%positive, span_type); (64%positive, span_type)].
Definition validator cp temps tail :=
  mkfunction cp Tvoid cc_default validator_params [] temps (validator_code tail).

Section Validator.
Context (p : Clight.program) (cp : compartment) (temps : list (ident * type)) (tail : statement)
  (b d s o : block) (off : ptrofs)
  (arena : N) (inp : PacketInput).
Let f := validator cp temps tail.
Let ge := globalenv p.
Let main := comp_of_main p.
Let base := R.start arena (pi_destination inp).
Let backing := Vptr b (Ptrofs.repr (Z.of_N arena)).
Let output := Vptr o Ptrofs.zero.
Let descriptor := Vptr d Ptrofs.zero.
Let source_ptr := Vptr s off.
Let args := [backing; output; descriptor; source_ptr].
Let le := PTree.set 64%positive source_ptr (PTree.set 61%positive descriptor
  (PTree.set 44%positive output (PTree.set 43%positive backing (create_undef_temps temps)))).

Theorem validator_entry m :
  list_disjoint (var_names validator_params) (var_names temps) ->
  function_entry2 ge f args m empty_env le m.
Proof.
  intro apart. constructor.
  - constructor.
  - cbn. repeat constructor; cbn; intuition discriminate.
  - exact apart.
  - constructor.
  - reflexivity.
Qed.

Theorem framing_to_rejection h m capacity before k r dst pkt :
  Archi.ptr64 = true -> fill_definition p f -> reader_definition p cp -> checksum_definition p cp ->
  implements_fill ge cp -> implements_guards ge cp -> implements_header ge cp -> implements_decision ge cp ->
  (arena + capacity <= 2 ^ 36)%N -> @R.initialized (bank b cp) h arena capacity inp before ->
  s <> b -> put_fields cp s off (pi_packet inp)
    (HoldFastPrelude.holdfast_Span_PermWrite R.E.byte pkt) descriptor_fields h = Some m ->
  d <> b -> coordinates cp d (pi_destination inp) m ->
  (Ptrofs.unsigned off + 16 <= Ptrofs.max_unsigned)%Z ->
  disjoint_definition p cp -> implements_disjoint ge cp ->
  (framing_ok inp = true -> pi_pkt_len inp <= List.length (pi_packet_bytes inp)) ->
  list_disjoint (var_names validator_params) (var_names temps) ->
  b <> o -> d <> o -> s <> o -> d <> s -> result_ready cp o m ->
  invalidate_definition p cp -> implements_rejections ge cp ->
  R.represents dst pkt inp before -> classifier_exit inp = refusal_exit r ->
  exists after result post,
    star (step2 main) ge (Callstate (Internal f) args k m) E0
      (Returnstate Vundef (call_cont k) after (rettype_of_type (fn_return f)) cp) /\
    (forall x, result_reads cp o (pi_destination inp) r after x) /\
    erased_run dst pkt = Some (result, post) /\
    R.observe (R.C.observe result) = refusal_exit r /\
    @R.backed (bank b cp) after arena capacity (pi_destination inp) post /\
    @R.backed (bank b cp) after arena capacity (pi_packet inp) pkt /\
    @R.reuse (bank b cp) after arena inp R.Caller.restored /\
    (forall ch obj pos reader,
      (obj <> b \/ (pos + size_chunk ch <= Z.of_N base)%Z \/
        (Z.of_N base + Z.of_nat (if framing_ok inp then 8 else 0) <= pos)%Z) ->
      (obj <> o \/ (pos + size_chunk ch <= 0)%Z \/ (52 <= pos)%Z) ->
      Mem.load ch after obj pos reader = Mem.load ch m obj pos reader) /\
    (forall i, i < pi_dst_len inp ->
       Mem.load Mint8unsigned after b (Z.of_N (R.at_offset base i)) cp =
         Some (octet (if i <? (if framing_ok inp then 8 else 0) then 0 else before i))) /\
    (forall i, i < pi_pkt_len inp ->
       Mem.load Mint8unsigned after b (Z.of_N (R.at_offset (R.start arena (pi_packet inp)) i)) cp =
         Some (octet (packet_byte inp i))).
Proof.
  intros wide fill_link read_link check_link fill_laws guard_laws header_laws decision_laws
    bound entry other initialized_fields separate coords pkt_bound disjoint_link disjoint_laws present
    distinct bo do' so ds ready inv_link inv_laws rep rejected.
  assert (written : descriptor_stores cp s off (pi_packet inp) h m) by (eexists; exact initialized_fields).
  assert (db : (Ptrofs.unsigned Ptrofs.zero + 16 <= Ptrofs.max_unsigned)%Z).
  { rewrite Ptrofs.unsigned_zero. pose proof (Ptrofs.unsigned_range off). lia. }
  assert (ptr : PTree.get 43%positive le = Some backing) by
    (unfold le; rewrite !PTree.gso by discriminate; apply PTree.gss).
  assert (packet : PTree.get 64%positive le = Some source_ptr) by apply PTree.gss.
  assert (destination : PTree.get 61%positive le = Some descriptor) by
    (unfold le; rewrite !PTree.gso by discriminate; apply PTree.gss).
  assert (out : PTree.get 44%positive le = Some output) by
    (unfold le; rewrite !PTree.gso by discriminate; apply PTree.gss).
  destruct (framing_to_decision p f b d s Ptrofs.zero off arena inp h m capacity before le k
    (reject_code Short) (reject_code Header) (reject_code Length) (reject_code Checksum) tail
    wide fill_link read_link check_link fill_laws guard_laws header_laws decision_laws bound entry
    other written separate (proj2 (proj2 coords)) pkt_bound db disjoint_link disjoint_laws
    (fun _ _ => proj1 (proj2 coords)) (fun _ => proj1 coords) present ptr packet destination)
    as (cleared & last & code & continuation & stored & start & same & outcome).
  rewrite binding_matches_five_exits, rejected in outcome.
  assert (arm : code = reject_code r /\ call_cont continuation = call_cont k).
  { destruct r; cbn [refusal_exit] in outcome.
    - destruct outcome as [-> [-> _]]. split; reflexivity.
    - destruct outcome as [-> ->]. split; reflexivity.
    - destruct outcome as [-> ->]. split; reflexivity.
    - destruct outcome as [-> [-> _]]. split; reflexivity. }
  destruct arm as [-> cont].
  destruct (arming _ _ _ _ _ _ _ _ _ separate coords ready stored) as [loaded grant].
  destruct (rejection_execution p f inv_laws r o d _ cleared last continuation inv_link do' loaded grant
    ltac:(rewrite same by (cbn [In]; tauto); exact out)
    ltac:(rewrite same by (cbn [In]; tauto); exact destination))
    as (after & run & publish_ok & observed & unchanged).
  pose proof (descriptor_frame _ _ _ _ _ _ _ _ _ _ written other entry) as initialized.
  destruct (packet_memory b cp m arena capacity inp before dst pkt bound initialized rep)
    as (scrubbed & final & result & post & scrub & copy & frame & erased & verdict & kept &
        dst_bytes & _ & pkt_bytes & _).
  destruct (R.write_extents extracted_model inp before binding_erasure_canonical)
    as [extent [limit [_ bytes]]].
  assert (no_copy : R.copy_count (eval_authored_core extracted_model inp) inp = 0).
  { destruct r.
    1: { pose proof (proj2 (binding_framing_preserves_dst inp rejected)) as clean.
      unfold R.scrub_count in limit. rewrite clean in limit. lia. }
    all: unfold R.copy_count; rewrite (proj2 (binding_protocol_error_scrubs_work_area inp
        ltac:(rewrite rejected; reflexivity))); reflexivity. }
  change (stores b cp m (R.start arena (pi_destination inp)) (fun _ => 0)
    (if framing_ok inp then 8 else 0) = Some cleared) in stored.
  rewrite extent, stored in scrub. injection scrub as <-.
  rewrite no_copy in copy. injection copy as <-. rewrite extent in frame.
  rewrite extent, no_copy in bytes. rewrite rejected in verdict.
  assert (same_load : forall q, read_byte b cp after q = read_byte b cp cleared q).
  { intro q. unfold read_byte. rewrite unchanged by (now left). reflexivity. }
  assert (lift : forall layout val, @R.backed (bank b cp) cleared arena capacity layout val ->
      @R.backed (bank b cp) after arena capacity layout val).
  { intros layout val [fits [length [perm contents]]].
    split; [exact fits|]. split; [exact length|]. split; [exact perm|].
    intros i inside. cbn [R.load bank]. rewrite same_load. now apply contents. }
  destruct kept as [destination_bytes [_ [input [apart _]]]].
  exists after, result, post. split.
  - eapply star_left; [apply step_internal_function; exact (validator_entry m distinct)| |reflexivity].
    rewrite <- cont. eapply star_trans; [exact start|exact run|reflexivity].
  - split; [exact observed |]. split; [exact erased |]. split; [exact verdict|].
    split; [now apply lift|]. split; [now apply lift|]. split.
    + apply (@R.owner_reuse (bank b cp) after after arena inp before
        (eval_authored_core extracted_model inp) R.Caller.restored); [|exact R.Caller.restored_reusable].
      split.
      * intros i inside. destruct (destination_bytes i inside) as [writable value]. split.
        -- exact (publication_access _ _ _ _ _ _ _ _ _ publish_ok writable).
        -- cbn [R.load bank]. rewrite same_load. exact value.
      * split; [intros; reflexivity|]. split; [|auto].
        intros i inside. cbn [R.load bank]. rewrite same_load. exact (input i inside).
    + split.
      { intros ch obj pos reader untouched preserved.
        rewrite (unchanged ch obj pos reader preserved). exact (frame ch obj pos reader untouched). }
      split.
      * intros i inside. apply read_exact. rewrite same_load.
        transitivity (Some (destination_byte_after_execution (eval_authored_core extracted_model inp) inp before i)).
        -- exact (proj2 (destination_bytes i inside)).
        -- rewrite bytes. reflexivity.
      * intros i inside. apply read_exact. rewrite same_load. exact (input i inside).
Qed.
End Validator.
