(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String Bool.Bool.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Require Import packet_authored_core packet_resources PacketAuthoredBinding PacketClight PacketClightMemory
  PacketClightRead PacketClightLink PacketClightCaller PacketClightLoop PacketClightDecision
  PacketClightGuards PacketClightHeader PacketClightDisjoint PacketClightFill PacketClightReject
  PacketClightWrite PacketClightCopy.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The [observer](PacketReject.ml) records both the callee and the exact
   continuation after the payload call. Keep all binary sequence nodes. *)
Definition sn i := "__vos_typed_56_" ++ decimal i.
Definition pn i := "__vos_typed_94_" ++ decimal i.
Definition reg := Pos.of_nat.
Definition addr r name name' id t u n :=
  Ssequence (move_to (reg r) name id t)
    (offset_to (reg (r+1)) name' (reg r) t u n).
Definition side r j src t n := addr r (sn j) (sn (j+1)) src span_type t n.
Definition read_value r j t u :=
  emit (reg r) (op (sn j) [t] u) [Etempvar (reg (r-1)) t].
Definition adjusted r j n :=
  Ssequence (side r j 44%positive field_type n)
    (Ssequence (Ssequence
      (Ssequence (side (r+2) (j+2) 48%positive field_type n)
        (read_value (r+4) (j+4) field_type ulong))
      (move_to (reg (r+5)) (sn (j+5)) 53%positive ulong))
      (store_long (sn (j+6)) (reg (r+1))
        (Ebinop Oadd (Etempvar (reg (r+4)) ulong) (Etempvar (reg (r+5)) ulong) ulong))).
Definition slice_length :=
  Ssequence (side 237 15 44%positive field_type 16)
    (Ssequence (move_to 239%positive (sn 17) 54%positive ulong)
      (store_long (sn 18) 238%positive (Etempvar 239%positive ulong))).
Definition flag_copy r j n :=
  Ssequence (side r j 44%positive i32ptr n)
    (Ssequence (Ssequence (side (r+2) (j+2) 48%positive i32ptr n)
      (read_value (r+4) (j+4) i32ptr type_int32s))
      (Sbuiltin None (op (sn (j+5)) [i32ptr; type_int32s] Tvoid) [i32ptr; type_int32s]
        [Etempvar (reg (r+1)) i32ptr; Etempvar (reg (r+4)) type_int32s])).
Definition slice_body :=
  Ssequence (adjusted 225 1 0) (Ssequence (adjusted 231 8 8)
    (Ssequence slice_length (Ssequence (flag_copy 240 19 24)
      (Ssequence (flag_copy 245 25 28) (flag_copy 250 31 32))))).
Definition slice_temps :=
  combine (List.map reg (rev (seq 225 30)))
    (List.concat (repeat [type_int32s; i32ptr; span_type; i32ptr; span_type] 3) ++
     [ulong; field_type; span_type] ++
     List.concat (repeat [ulong; ulong; field_type; span_type; field_type; span_type] 2))%list.
Definition slice_fn cp := mkfunction cp Tvoid cc_default
  [(44%positive, span_type); (48%positive, span_type); (53%positive, ulong); (54%positive, ulong)]
  [] slice_temps slice_body.

Definition status_store r j n value :=
  Ssequence (addr r (pn j) (pn (j+1)) 44%positive resultptr i32ptr n)
    (store_int (pn (j+2)) (reg (r+1)) value).
Definition output_field r j t n :=
  Ssequence (addr r (pn j) (pn (j+1)) 44%positive resultptr recordptr 8)
    (offset_to (reg (r+2)) (pn (j+2)) (reg (r+1)) recordptr t n).
Definition count_store :=
  Ssequence (output_field 493 139 field_type 0)
    (Ssequence (move_to 496%positive (pn 142) 74%positive ulong)
      (store_long (pn 143) 495%positive (Etempvar 496%positive ulong))).
Definition publish_view :=
  Ssequence (Ssequence
    (Ssequence (output_field 497 144 span_type 8)
      (move_to 500%positive (pn 147) 499%positive span_type))
    (Ssequence (move_to 501%positive (pn 148) 61%positive span_type)
      (move_to 502%positive (pn 149) 74%positive ulong)))
    (call_void 56%positive slice_types [Etempvar 500%positive span_type; Etempvar 501%positive span_type;
      Econst_long (word 4) ulong; Etempvar 502%positive ulong]).
Definition freeze_view :=
  Ssequence (Ssequence (output_field 503 150 span_type 8)
    (offset_to 506%positive (pn 153) 505%positive span_type i32ptr 32))
    (store_int (pn 154) 506%positive 0).
Definition publication :=
  Ssequence (status_store 489 133 0 1) (Ssequence (status_store 491 136 4 0)
    (Ssequence count_store (Ssequence publish_view (Ssequence freeze_view (Sreturn None))))).

Inductive operation := Ptr | Address | Offset | Long | LoadWord | LoadFlag | StoreWord | StoreFlag.
Definition pub_ops :=
  (combine (List.map sn (seq 1 36))
    (List.concat (repeat [Ptr; Offset; Ptr; Offset; LoadWord; Long; StoreWord] 2) ++
     [Ptr; Offset; Long; StoreWord] ++
     List.concat (repeat [Ptr; Offset; Ptr; Offset; LoadFlag; StoreFlag] 3)) ++
   combine (List.map pn (seq 133 22))
     [Ptr; Offset; StoreFlag; Ptr; Offset; StoreFlag; Ptr; Offset; Offset; Long; StoreWord;
      Ptr; Offset; Offset; Address; Ptr; Long; Ptr; Offset; Offset; Offset; StoreFlag])%list.
Definition pub_ef name kind :=
  match kind with
  | Ptr | Address => op name [span_type] span_type
  | Offset => op name [span_type; slong] field_type
  | Long => op name [ulong] ulong
  | LoadWord => op name [field_type] ulong
  | LoadFlag => op name [i32ptr] type_int32s
  | StoreWord => op name [field_type; ulong] Tvoid
  | StoreFlag => op name [i32ptr; type_int32s] Tvoid
  end.
Inductive action cp m : operation -> list val -> val -> mem -> Prop :=
| pass b a : action cp m Ptr [Vptr b a] (Vptr b a) m
| address b a : action cp m Address [Vptr b a] (Vptr b a) m
| offset b a delta : action cp m Offset [Vptr b a; Vlong delta] (advance b a delta) m
| long x : action cp m Long [Vlong x] (Vlong x) m
| read_word ptr x : Mem.loadv Mint64 m ptr cp = Some (Vlong x) ->
    action cp m LoadWord [ptr] (Vlong x) m
| read_flag ptr x : Mem.loadv Mint32 m ptr cp = Some (Vint x) ->
    action cp m LoadFlag [ptr] (Vint x) m
| write_word ptr x after : Mem.storev Mint64 m ptr (Vlong x) cp = Some after ->
    action cp m StoreWord [ptr; Vlong x] Vundef after
| write_flag ptr x after : Mem.storev Mint32 m ptr (Vint x) cp = Some after ->
    action cp m StoreFlag [ptr; Vint x] Vundef after.
Definition implements_publication (ge : genv) cp :=
  forall name kind m args result after, In (name, kind) pub_ops ->
    action cp m kind args result after ->
    external_functions_sem name (ef_sig (pub_ef name kind)) ge cp args m E0 result after.

Theorem publication_types name kind cp m args result after :
  action cp m kind args result after ->
  let sig := ef_sig (pub_ef name kind) in
  Val.has_argtype_list args (sig_args sig) /\ Val.has_rettype result (sig_res sig).
Proof.
  intro ran. destruct ran; try (destruct ptr; try discriminate); split; repeat constructor.
Qed.

Lemma field_offset off n :
  (Ptrofs.unsigned off + 32 <= Ptrofs.max_unsigned)%Z -> n <= 32 ->
  Ptrofs.unsigned (Ptrofs.add off (Ptrofs.of_int64s (word n))) =
    (Ptrofs.unsigned off + Z.of_nat n)%Z.
Proof.
  intros bound small. unfold Ptrofs.of_int64s, word.
  rewrite Int64.signed_repr by (change Int64.min_signed with (-9223372036854775808)%Z;
    change Int64.max_signed with 9223372036854775807%Z; lia).
  pose proof (Ptrofs.unsigned_range off).
  rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr (Z.of_nat n)) by lia.
  apply Ptrofs.unsigned_repr. lia.
Qed.

Lemma four_more x :
  (x <= 2 ^ 36)%N ->
  Int64.add (word (N.to_nat x)) (word 4) = word (N.to_nat (x + 4)).
Proof.
  intro small. unfold word. rewrite Int64.add_unsigned, !Int64.unsigned_repr
    by (change Int64.max_unsigned with 18446744073709551615%Z; lia).
  f_equal. lia.
Qed.

Local Ltac site :=
  apply in_or_app;
  lazymatch goal with
  | |- In (sn _, _) _ \/ _ => left
  | _ => right
  end;
  cbn [seq combine List.map List.concat repeat app In pub_ops];
  repeat (first [left; reflexivity|right]).
Local Ltac lookup_reg := cbn [set_opttemp]; repeat rewrite PTree.gso by discriminate; first [apply PTree.gss|eassumption].
Local Ltac cast_arg := first [reflexivity|cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity].
Local Ltac operand := first [apply eval_Etempvar; lookup_reg |apply eval_Econst_long|apply eval_Econst_int].
Local Ltac operands := repeat (eapply eval_Econs; [operand|cast_arg|]); apply eval_Enil.

Section Run.
Context (p : Clight.program) (cp : compartment).
Let ge := globalenv p.
Let main := comp_of_main p.
Context (law : implements_publication ge cp).

Lemma pub_step g le m dst name ts t args kind vs v after :
  comp_of g = cp -> In (name, kind) pub_ops ->
  external_call (op name ts t) = external_functions_sem name (ef_sig (pub_ef name kind)) ->
  eval_exprlist ge empty_env cp le m args ts vs -> action cp m kind vs v after ->
  PacketClightFill.steps p g (Sbuiltin dst (op name ts t) ts args) le m (set_opttemp dst v le) after.
Proof.
  intros same site dispatch operands effect k. apply star_one.
  eapply step_builtin with (optid := dst) (vres := v).
  - rewrite same. exact operands.
  - rewrite same, dispatch. exact (law _ _ _ _ _ _ site effect).
  - reflexivity.
Qed.

Ltac run_op which :=
  eapply pub_step with (kind := which);
  [reflexivity|site|reflexivity|operands|].
Ltac passing := run_op Ptr; constructor.
Ltac shifting := run_op Offset; constructor.
Ltac moving := run_op Long; constructor.
Ltac take_store done put :=
  cbn [put_fields] in done;
  let mid := fresh "mid" in
  lazymatch type of done with
  | match ?store with Some _ => _ | None => _ end = _ => destruct store as [mid|] eqn:put; [|discriminate]
  end.

Let helper := slice_fn cp.
Definition slice_regs out pos src off n :=
  PTree.set 54%positive (Vlong (word n)) (PTree.set 53%positive (Vlong (word 4))
    (PTree.set 48%positive (Vptr src off)
      (PTree.set 44%positive (Vptr out pos) (create_undef_temps slice_temps)))).

Lemma bump_store le m name id i j b pos k x after :
  In (name, StoreWord) pub_ops ->
  external_call (op name [field_type; ulong] Tvoid) = external_functions_sem name (ef_sig (pub_ef name StoreWord)) ->
  PTree.get id le = Some (advance b pos (word k)) ->
  PTree.get i le = Some (Vlong (word (N.to_nat x))) ->
  PTree.get j le = Some (Vlong (word 4)) ->
  (x <= 2 ^ 36)%N ->
  Mem.storev Mint64 m (advance b pos (word k)) (Vlong (word (N.to_nat (x+4)))) cp = Some after ->
  PacketClightFill.steps p helper (store_long name id
    (Ebinop Oadd (Etempvar i ulong) (Etempvar j ulong) ulong)) le m le after.
Proof.
  intros inside dispatch target first second small stored.
  eapply pub_step with (kind := StoreWord) (dst := None) (v := Vundef)
    (vs := [advance b pos (word k); Vlong (word (N.to_nat (x+4)))]);
    [reflexivity |exact inside|exact dispatch| |constructor; exact stored].
  eapply eval_Econs; [apply eval_Etempvar; exact target|reflexivity|].
  eapply eval_Econs; [| |apply eval_Enil].
  eapply eval_Ebinop with (v := Vlong (word (N.to_nat (x+4)))); [apply eval_Etempvar; exact first|apply eval_Etempvar; exact second|].
  cbn. unfold sem_binarith, sem_cast. cbn.
  destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) (four_more _ small)).
  cast_arg.
Qed.

Lemma stable_scalars src off span bit m ch out a v after :
  out <> src -> (forall x, scalar_read cp src off span bit m x) ->
  Mem.store ch m out a v cp = Some after -> forall x, scalar_read cp src off span bit after x.
Proof.
  intros other valid stored x. unfold scalar_read.
  rewrite (Mem.load_store_other _ _ _ _ _ _ _ stored) by (left; congruence). apply valid.
Qed.

Ltac input_at field value facts :=
  eapply pub_step with (kind := field) (v := value);
  [reflexivity|site|reflexivity|operands|constructor];
  unfold Mem.loadv, advance, Val.offset_ptr;
  rewrite field_offset by assumption || lia; exact facts.
Ltac put_at which put :=
  eapply pub_step with (kind := which) (v := Vundef);
  [reflexivity|site|reflexivity|operands|constructor];
  unfold Mem.storev, advance, Val.offset_ptr;
  rewrite field_offset by assumption || lia; exact put.
Ltac bump base put :=
  eapply bump_store with (x := base);
  [site|reflexivity|lookup_reg|lookup_reg|lookup_reg|lia|];
  unfold Mem.storev, advance, Val.offset_ptr;
  rewrite field_offset by assumption || lia; exact put.

Theorem slice_steps src out off pos span bit n m after :
  out <> src -> (Ptrofs.unsigned off + 32 <= Ptrofs.max_unsigned)%Z ->
  (Ptrofs.unsigned pos + 32 <= Ptrofs.max_unsigned)%Z ->
  (Layout.cursor span = Layout.logical_base span) ->
  (Layout.cursor span + Layout.length span <= 2 ^ 36)%N ->
  (forall x, scalar_read cp src off span bit m x) ->
  put_fields cp out pos (R.returned_layout span n) bit descriptor_fields m = Some after ->
  exists last, PacketClightFill.steps p helper slice_body (slice_regs out pos src off n) m last after.
Proof.
  intros apart bound room same small reads done.
  unfold descriptor_fields in done.
  take_store done p1. take_store done p2. take_store done p3.
  take_store done p4. take_store done p5. take_store done p6. injection done as <-.
  pose proof (stable_scalars _ _ _ _ _ _ _ _ _ _ apart reads p1) as r2.
  pose proof (stable_scalars _ _ _ _ _ _ _ _ _ _ apart r2 p2) as r3.
  pose proof (stable_scalars _ _ _ _ _ _ _ _ _ _ apart r3 p3) as r4.
  pose proof (stable_scalars _ _ _ _ _ _ _ _ _ _ apart r4 p4) as r5.
  pose proof (stable_scalars _ _ _ _ _ _ _ _ _ _ apart r5 p5) as r6.
  cbn [packet_field R.returned_layout Layout.length] in p3. rewrite Nat2N.id in p3.
  eexists. unfold slice_body, adjusted, slice_length, flag_copy, side, addr, slice_regs.
  repeat eapply compose.
  - passing.
  - shifting.
  - passing.
  - shifting.
  - input_at LoadWord (Vlong (word (N.to_nat (Layout.cursor span)))) (reads Layout.CursorField).
  - moving.
  - bump (Layout.cursor span) p1.
  - passing.
  - shifting.
  - passing.
  - shifting.
  - input_at LoadWord (Vlong (word (N.to_nat (Layout.logical_base span)))) (r2 Layout.LogicalBaseField).
  - moving.
  - bump (Layout.logical_base span) p2.
  - passing.
  - shifting.
  - moving.
  - put_at StoreWord p3.
  - passing.
  - shifting.
  - passing.
  - shifting.
  - input_at LoadFlag (Vint Int.one) (r4 Layout.TagField).
  - put_at StoreFlag p4.
  - passing.
  - shifting.
  - passing.
  - shifting.
  - input_at LoadFlag (Vint Int.one) (r5 Layout.ReadPermissionField).
  - put_at StoreFlag p5.
  - passing.
  - shifting.
  - passing.
  - shifting.
  - input_at LoadFlag (Vint (if bit then Int.one else Int.zero)) (r6 Layout.WritePermissionField).
  - put_at StoreFlag p6.
Qed.

Lemma slice_call_execution src out off pos span bit n m after :
  out <> src -> (Ptrofs.unsigned off + 32 <= Ptrofs.max_unsigned)%Z ->
  (Ptrofs.unsigned pos + 32 <= Ptrofs.max_unsigned)%Z ->
  Layout.cursor span = Layout.logical_base span ->
  (Layout.cursor span + Layout.length span <= 2 ^ 36)%N ->
  (forall x, scalar_read cp src off span bit m x) ->
  put_fields cp out pos (R.returned_layout span n) bit descriptor_fields m = Some after ->
  completes p cp helper [Vptr out pos; Vptr src off; Vlong (word 4); Vlong (word n)] m after.
Proof.
  intros apart bound room same small reads done k cont.
  destruct (slice_steps _ _ _ _ _ _ _ _ _ apart bound room same small reads done) as [last run].
  assert (entered : function_entry2 ge helper [Vptr out pos; Vptr src off; Vlong (word 4); Vlong (word n)]
      m empty_env (slice_regs out pos src off n) m).
  { constructor.
    - constructor.
    - cbn. repeat constructor; cbn; intuition discriminate.
    - unfold list_disjoint. cbn. intros x y px py. intuition congruence.
    - constructor.
    - reflexivity. }
  eapply star_left; [apply step_internal_function; exact entered| |reflexivity].
  eapply star_trans; [apply run| |reflexivity].
  apply star_one. apply step_skip_call; [exact cont |reflexivity].
Qed.

Lemma room_at pos : (0 <= pos <= 16)%Z ->
  (Ptrofs.unsigned (Ptrofs.repr pos) + 32 <= Ptrofs.max_unsigned)%Z.
Proof.
  intro valid. rewrite small_offset by lia.
  unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize.
  destruct Archi.ptr64; [change (pos + 32 <= 18446744073709551615)%Z |change (pos + 32 <= 4294967295)%Z]; lia.
Qed.

Theorem slice_contract : named p 56%positive helper -> slice_law p cp helper.
Proof.
  intros linked. split; [reflexivity|]. split; [exact linked|]. split; [reflexivity|].
  intros m out src off span bit n apart bound same small _ _ reads ready.
  destruct (put_fields_ready cp out Ptrofs.zero (R.returned_layout span n) bit descriptor_fields m ready)
    as [after done].
  exists after. split; [exact done|].
  exact (slice_call_execution _ _ _ _ _ _ _ _ _ apart bound (room_at 0 ltac:(lia)) same small reads done).
Qed.
End Run.

(* First publish a slice with the destination's scalar permissions. The
   final store clears only the write bit, including for an empty view. *)
Definition accepted_value span n bit x :=
  match x with
  | Success => Vint Int.one
  | Error => Vint Int.zero
  | Count => Vlong (word n)
  | Cursor => packet_field (R.returned_layout span n) bit Layout.CursorField
  | Base => packet_field (R.returned_layout span n) bit Layout.LogicalBaseField
  | Extent => packet_field (R.returned_layout span n) bit Layout.LengthField
  | Tag => packet_field (R.returned_layout span n) bit Layout.TagField
  | Readable => packet_field (R.returned_layout span n) bit Layout.ReadPermissionField
  | WritableFlag => packet_field (R.returned_layout span n) bit Layout.WritePermissionField
  end.

Section Result.
Context (cp : compartment) (o : block) (span : Layout.Span) (n : nat).

Fixpoint populate xs (m : mem) : option mem :=
  match xs with
  | [] => Some m
  | x :: rest =>
    match Mem.store (chunk x) m o (position x) (accepted_value span n true x) cp with
    | None => None
    | Some mid => populate rest mid
    end
  end.
Definition freeze m := Mem.store Mint32 m o 48 (Vint Int.zero) cp.
Definition observes bit m x :=
  Mem.load (chunk x) m o (position x) cp = Some (accepted_value span n bit x).

Lemma initialize xs m :
  result_ready cp o m ->
  exists full, populate xs m = Some full /\ grants m full /\ framed o m full 0%N 52.
Proof.
  revert m. induction xs as [|x xs IH]; intros m ready.
  - exists m. split; [reflexivity|]. split; [unfold grants; auto|intros; red; auto].
  - destruct (Mem.valid_access_store _ _ _ _ _ (accepted_value span n true x) (ready x)) as [mid stored].
    assert (grant : grants m mid) by (exact (Mem.store_valid_access_1 _ _ _ _ _ _ _ stored)).
    destruct (IH mid (fun y => grant _ _ _ _ _ (ready y))) as (full & done & valid & frame).
    exists full. cbn [populate]. rewrite stored. split; [exact done|].
    split; [intros ch obj pos mode reader old; now apply valid, grant|].
    intros ch obj pos reader outside. rewrite frame by exact outside.
    apply (Mem.load_store_other _ _ _ _ _ _ _ stored).
    destruct outside as [ne|disj]; [now left|right]. destruct x; cbn in *; lia.
Qed.

Lemma observe_fields xs m full x :
  populate xs m = Some full -> In x xs \/ observes true m x -> observes true full x.
Proof.
  revert m. induction xs as [|y rest IH]; intros m done known; cbn [populate] in done.
  - injection done as <-. now destruct known as [[]|].
  - destruct (Mem.store _ _ _ _ _ _) as [mid|] eqn:stored; [|discriminate].
    apply (IH _ done).
    assert (same : {y = x} + {y <> x}) by decide equality.
    destruct same as [->|different].
    + right. unfold observes. rewrite (Mem.load_store_same _ _ _ _ _ _ _ stored). destruct x; reflexivity.
    + destruct known as [[equal|later]|loaded]; [contradiction|now left|].
      right. unfold observes. rewrite (Mem.load_store_other _ _ _ _ _ _ _ stored); [exact loaded|].
      destruct x,y; try contradiction; cbn; lia.
Qed.

Theorem published_result m :
  result_ready cp o m ->
  exists full after, populate fields m = Some full /\ freeze full = Some after /\
    observes true full WritableFlag /\ ~ observes true after WritableFlag /\
    (forall x, observes false after x) /\ grants m after /\ framed o m after 0%N 52.
Proof.
  intro ready. destruct (initialize fields m ready) as (full & done & valid & frame).
  destruct (Mem.valid_access_store _ _ _ _ _ (Vint Int.zero) (valid _ _ _ _ _ (ready WritableFlag)))
    as [after cleared].
  assert (all : forall x, observes true full x).
  { intro x. eapply observe_fields; [exact done|left]. destruct x; cbn; auto 10. }
  exists full, after. split; [exact done|]. split; [exact cleared|]. split; [apply all|].
  split.
  { unfold observes. rewrite (Mem.load_store_same _ _ _ _ _ _ _ cleared). discriminate. }
  split.
  { intro x. specialize (all x). unfold observes in *.
    destruct x; try (rewrite (Mem.load_store_other _ _ _ _ _ _ _ cleared) by (cbn; lia); exact all).
    rewrite (Mem.load_store_same _ _ _ _ _ _ _ cleared). reflexivity. }
  split.
  - intros ch obj pos mode reader access. apply (Mem.store_valid_access_1 _ _ _ _ _ _ _ cleared).
    now apply valid.
  - intros ch obj pos reader outside.
    rewrite (Mem.load_store_other _ _ _ _ _ _ _ cleared); [now apply frame|].
    destruct outside as [ne|disj]; [now left|right]. cbn in *; lia.
Qed.
End Result.

Section Return.
Context (p : Clight.program) (f : function).
Let cp := comp_of f.
Let ge := globalenv p.
Let main := comp_of_main p.
Context (law : implements_publication ge cp).

Lemma return_slice o d span n m full le :
  named p 56%positive (slice_fn cp) -> o <> d ->
  Layout.cursor span = Layout.logical_base span ->
  (Layout.cursor span + Layout.length span <= 2 ^ 36)%N ->
  (forall x, scalar_read cp d Ptrofs.zero span true m x) ->
  populate cp o span n [Cursor; Base; Extent; Tag; Readable; WritableFlag] m = Some full ->
  PTree.get 500%positive le = Some (at_ptr o 16) ->
  PTree.get 501%positive le = Some (at_ptr d 0) ->
  PTree.get 502%positive le = Some (Vlong (word n)) ->
  PacketClightFill.steps p f
    (call_void 56%positive slice_types [Etempvar 500%positive span_type; Etempvar 501%positive span_type;
      Econst_long (word 4) ulong; Etempvar 502%positive ulong]) le m le full.
Proof.
  intros linked apart same small reads done view dst count.
  eapply invoke with (cp := cp) (callee := slice_fn cp)
    (vs := [at_ptr o 16; at_ptr d 0; Vlong (word 4); Vlong (word n)]);
    [reflexivity|reflexivity|exact linked|reflexivity|reflexivity| |].
  - operands.
  - eapply slice_call_execution with (span := span) (bit := true);
      [exact law|exact apart|apply room_at; lia|apply room_at; lia|exact same|exact small|exact reads|].
    cbn [descriptor_fields put_fields field_address]. unfold field_address.
    rewrite (small_offset 16 ltac:(lia)). exact done.
Qed.

Local Ltac take_output done put :=
  cbn [populate] in done;
  let mid := fresh "mid" in
  lazymatch type of done with
  | match ?store with Some _ => _ | None => _ end = _ => destruct store as [mid|] eqn:put; [|discriminate]
  end.

Local Ltac perform which :=
  eapply pub_step with (kind := which) (cp := cp);
  [exact law|reflexivity|site|reflexivity|operands|constructor].
Local Ltac store_result which put :=
  eapply pub_step with (kind := which) (cp := cp) (v := Vundef);
  [exact law|reflexivity|site|reflexivity|operands|constructor];
  unfold Mem.storev, advance, Val.offset_ptr;
  change Ptrofs.zero with (Ptrofs.repr 0);
  repeat rewrite address_delta by lia; rewrite small_offset by lia; exact put.

Theorem success_return o d span n m le k :
  named p 56%positive (slice_fn cp) -> o <> d ->
  Layout.cursor span = Layout.logical_base span ->
  (Layout.cursor span + Layout.length span <= 2 ^ 36)%N ->
  (forall x, scalar_read cp d Ptrofs.zero span true m x) ->
  result_ready cp o m ->
  PTree.get 44%positive le = Some (Vptr o Ptrofs.zero) ->
  PTree.get 61%positive le = Some (Vptr d Ptrofs.zero) ->
  PTree.get 74%positive le = Some (Vlong (word n)) ->
  exists after,
    star (step2 main) ge (State f publication k empty_env le m) E0
      (Returnstate Vundef (call_cont k) after (rettype_of_type (fn_return f)) cp) /\
    (forall x, observes cp o span n false after x) /\ ~ observes cp o span n true after WritableFlag /\
    grants m after /\ framed o m after 0%N 52.
Proof.
  intros linked apart same small reads ready out dst count.
  destruct (published_result cp o span n m ready) as (full & after & done & cleared & _ & frozen & all & valid & frame).
  exists after. split; [|exact (conj all (conj frozen (conj valid frame)))].
  unfold fields in done. take_output done p1. take_output done p2. take_output done p3.
  pose proof (stable_scalars _ _ _ _ _ _ _ _ _ _ _ apart reads p1) as r2.
  pose proof (stable_scalars _ _ _ _ _ _ _ _ _ _ _ apart r2 p2) as r3.
  pose proof (stable_scalars _ _ _ _ _ _ _ _ _ _ _ apart r3 p3) as r4.
  unfold publication, status_store, count_store, publish_view, freeze_view, output_field, addr.
  eapply sequence_return.
  - repeat eapply compose.
    + perform Ptr.
    + perform Offset.
    + store_result StoreFlag p1.
  - eapply sequence_return.
    + repeat eapply compose.
      * perform Ptr.
      * perform Offset.
      * store_result StoreFlag p2.
    + eapply sequence_return.
      * repeat eapply compose.
        -- perform Ptr.
        -- perform Offset.
        -- perform Offset.
        -- perform Long.
        -- store_result StoreWord p3.
      * eapply sequence_return with (next := full).
        -- repeat eapply compose.
           ++ perform Ptr.
           ++ perform Offset.
           ++ perform Offset.
           ++ perform Address.
           ++ perform Ptr.
           ++ perform Long.
           ++ eapply return_slice; [exact linked|exact apart|exact same|exact small|exact r4|exact done| |lookup_reg|lookup_reg].
              cbn [set_opttemp]. repeat rewrite PTree.gso by discriminate. rewrite PTree.gss.
              unfold advance, Val.offset_ptr, at_ptr. change Ptrofs.zero with (Ptrofs.repr 0).
              repeat rewrite address_delta by lia. reflexivity.
        -- eapply sequence_return.
           ++ repeat eapply compose.
              ** perform Ptr.
              ** perform Offset.
              ** perform Offset.
              ** perform Offset.
              ** store_result StoreFlag cleared.
           ++ apply star_one. apply step_return_0. reflexivity.
Qed.
End Return.

Section Validator.
Context (p : Clight.program) (cp : compartment) (temps : list (ident * type))
  (b d s o : block) (off : ptrofs) (arena : N) (inp : PacketInput).
Let f := validator cp temps (write_header (Ssequence call_payload publication)).
Let ge := globalenv p.
Let main := comp_of_main p.
Let start := R.start arena (pi_destination inp).
Let backing := Vptr b (Ptrofs.repr (Z.of_N arena)).
Let output := Vptr o Ptrofs.zero.
Let descriptor := Vptr d Ptrofs.zero.
Let source_ptr := Vptr s off.
Let args := [backing; output; descriptor; source_ptr].

Theorem framing_to_success h m capacity before k n dst pkt :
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
  named p 56%positive (slice_fn cp) -> implements_publication ge cp ->
  o <> d -> o <> b -> result_ready cp o m -> R.represents dst pkt inp before -> classifier_exit inp = ExitAccepted n ->
  exists after result post,
    star (step2 main) ge (Callstate (Internal f) args k m) E0
      (Returnstate Vundef (call_cont k) after (rettype_of_type Tvoid) cp) /\
    (forall x, observes cp o (pi_destination inp) n false after x) /\
    ~ observes cp o (pi_destination inp) n true after WritableFlag /\
    grants m after /\
    (forall obj, Mem.valid_block m obj -> forall ch pos reader,
      (obj <> b \/ (pos + size_chunk ch <= Z.of_N start)%Z \/ (Z.of_N start + 8 <= pos)%Z) ->
      (obj <> o \/ (pos + size_chunk ch <= 0)%Z \/ (52 <= pos)%Z) ->
      Mem.load ch after obj pos reader = Mem.load ch m obj pos reader) /\
    erased_run dst pkt = Some (result, post) /\ R.observe (R.C.observe result) = ExitAccepted n /\
    @R.preserves (bank b cp) m after arena inp before (eval_authored_core extracted_model inp) /\
    @R.backed (bank b cp) after arena capacity (pi_destination inp) post /\
    @R.backed (bank b cp) after arena capacity (pi_packet inp) pkt /\
    @R.access (bank b cp) after arena capacity inp result.
Proof.
  intros wide fill_link read_link check_link fill_laws guard_laws header_laws decision_laws
    bound entry other stored separate reads top disjoint_link disjoint_laws present distinct
    write_link write_laws size payload prefix copy_laws payload_laws slice_link publish_laws
    od ob ready rep accepted.
  destruct (framing_to_publication p cp temps publication b d s o off arena inp h m capacity before k n dst pkt
    (slice_fn cp) wide fill_link read_link check_link fill_laws guard_laws header_laws decision_laws
    bound entry other stored separate reads top disjoint_link disjoint_laws present distinct
    write_link write_laws size payload prefix copy_laws payload_laws
    (slice_contract p cp publish_laws slice_link) rep accepted)
    as (mid & le & result & post & run & _ & out & dest & _ & count & coords &
        granted & stable & erased & verdict & kept & db & pb & _).
  pose proof (proj1 db) as [same fits].
  destruct (success_return p f publish_laws o d (pi_destination inp) n mid le k slice_link od
    same ltac:(lia) coords (fun x => granted _ _ _ _ _ (ready x)) out dest count)
    as (after & finish & values & frozen & grant & frame).
  exists after, result, post. split.
  { eapply star_trans; [exact run|exact finish|reflexivity]. }
  split; [exact values|]. split; [exact frozen|].
  split; [intros ch obj pos mode reader valid; now apply grant, granted|].
  split.
  { intros obj old ch pos reader outside untouched. rewrite frame by exact untouched. now apply stable. }
  split; [exact erased|]. split; [exact verdict|].
  assert (unchanged : forall q, read_byte b cp after q = read_byte b cp mid q).
  { intro q. unfold read_byte. rewrite frame by (left; congruence). reflexivity. }
  assert (lift : forall layout val, @R.backed (bank b cp) mid arena capacity layout val ->
      @R.backed (bank b cp) after arena capacity layout val).
  { intros layout val [valid [length [perm contents]]].
    split; [exact valid|]. split; [exact length|]. split; [exact perm|].
    intros i inside. cbn [R.load bank]. rewrite unchanged. now apply contents. }
  assert (survives : @R.preserves (bank b cp) m after arena inp before (eval_authored_core extracted_model inp)).
  { destruct kept as [destination [outside [input [apart _]]]]. split.
    - intros i hi. split; [apply grant; exact (proj1 (destination i hi))|].
      cbn [R.load bank]. rewrite unchanged. exact (proj2 (destination i hi)).
    - split; [intros q hq; cbn [R.load bank]; rewrite unchanged; now apply outside|].
      split; [intros j hj; cbn [R.load bank]; rewrite unchanged; now apply input|].
      split; [exact apart|congruence]. }
  split; [exact survives|]. split; [now apply lift|]. split; [now apply lift|].
  exact (lift_resources _ _ _ _ _ _ _ _ _ _ _ _ bound rep ltac:(congruence) erased survives (lift _ _ db) (lift _ _ pb)).
Qed.
End Validator.
