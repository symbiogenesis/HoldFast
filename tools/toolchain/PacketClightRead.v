(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String Bool.Bool.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Require Import packet_authored_core packet_resources PacketAuthoredBinding PacketClight PacketClightMemory.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding FirstSlice.HoldFast_HoldFast_FirstSlice.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The [internal observer](PacketReader.ml) checks this function at Q39's
   Clight print point. Keep the parameter order, temporary identifiers,
   signatures and statement grouping identical to the observed tree. *)
Definition byte_type := Tint I8 Unsigned noattr.
Definition span_type := span_pointer 1%positive.
Definition field_type := Tpointer ulong noattr.
Definition read_params : list (ident * type) :=
  [(43%positive, byte_pointer); (48%positive, span_type); (49%positive, ulong)].
Definition read_temps : list (ident * type) :=
  [(206%positive, byte_type); (205%positive, byte_pointer); (204%positive, ulong);
   (203%positive, ulong); (202%positive, field_type); (201%positive, span_type);
   (200%positive, byte_pointer)].

Definition op name args result := EF_builtin name (signature_of_type args result cc_default).
Definition move_backing := op "__vos_typed_50_1" [byte_pointer] byte_pointer.
Definition move_span := op "__vos_typed_50_2" [span_type] span_type.
Definition cursor_address := op "__vos_typed_50_3" [span_type; slong] field_type.
Definition load_cursor := op "__vos_typed_50_4" [field_type] ulong.
Definition move_index := op "__vos_typed_50_5" [ulong] ulong.
Definition byte_address := op "__vos_typed_50_6" [byte_pointer; slong] byte_pointer.
Definition load_octet := op "__vos_typed_50_7" [byte_pointer] byte_type.

Definition displacement :=
  Ebinop Omul
    (Ecast (Ebinop Oadd (Etempvar 203%positive ulong) (Etempvar 204%positive ulong) ulong) slong)
    (Econst_long Int64.one slong) slong.
Definition emit id ef args := Sbuiltin (Some id) ef (List.map typeof args) args.
Definition backing_step := emit 200%positive move_backing [Etempvar 43%positive byte_pointer].
Definition span_step := emit 201%positive move_span [Etempvar 48%positive span_type].
Definition field_step := emit 202%positive cursor_address
  [Etempvar 201%positive span_type; Econst_long Int64.zero slong].
Definition cursor_step := emit 203%positive load_cursor [Etempvar 202%positive field_type].
Definition index_step := emit 204%positive move_index [Etempvar 49%positive ulong].
Definition address_step := emit 205%positive byte_address [Etempvar 200%positive byte_pointer; displacement].
Definition octet_step := emit 206%positive load_octet [Etempvar 205%positive byte_pointer].

(* Q39 dispatches these tokens through the abstract external function
   semantics. Specify only their typed operations, independently of any
   given packet, its checksum and the result expected by the caller. *)
Definition advance b pos delta := Val.offset_ptr (Vptr b pos) (Ptrofs.of_int64s delta).

Section Operations.
Context (ge : genv) (cp : compartment) (m : mem).

Inductive effect : external_function -> list val -> val -> Prop :=
| copy_backing b pos : effect move_backing [Vptr b pos] (Vptr b pos)
| copy_span s off : effect move_span [Vptr s off] (Vptr s off)
| field s off d : effect cursor_address [Vptr s off; Vlong d] (advance s off d)
| cursor_value s off x :
    Mem.loadv Mint64 m (Vptr s off) cp = Some (Vlong x) ->
    effect load_cursor [Vptr s off] (Vlong x)
| copy_index n : effect move_index [Vlong n] (Vlong n)
| address b pos d : effect byte_address [Vptr b pos; Vlong d] (advance b pos d)
| octet b pos x :
    Mem.loadv Mint8unsigned m (Vptr b pos) cp = Some (Vint x) ->
    effect load_octet [Vptr b pos] (Vint x).

Inductive run : statement -> temp_env -> temp_env -> Prop :=
| builtin id ef types args le vs v :
    eval_exprlist ge empty_env cp le m args types vs ->
    effect ef vs v ->
    run (Sbuiltin (Some id) ef types args) le (PTree.set id v le)
| sequence first second le mid last :
    run first le mid -> run second mid last -> run (Ssequence first second) le last.

Definition implements_reads :=
  forall ef vs v, effect ef vs v -> external_call ef ge cp vs m E0 v m.

Lemma run_steps main (f : function) code le last k :
  comp_of f = cp -> implements_reads -> run code le last ->
  star (step2 main) ge (State f code k empty_env le m) E0 (State f Sskip k empty_env last m).
Proof.
  intros same calls runs. revert k.
  induction runs as [id ef types args le vs v evaluated operation|first second le mid last left IH1 right IH2]; intro k.
  - apply star_one. unfold step2. eapply step_builtin with (optid := Some id) (vres := v).
    + rewrite same. exact evaluated.
    + rewrite same. now apply calls.
    + destruct operation; reflexivity.
  - eapply star_left; [apply step_seq | |reflexivity].
    eapply star_trans; [apply IH1 | |reflexivity].
    eapply star_left; [apply step_skip_seq | apply IH2 | reflexivity].
Qed.

End Operations.

Definition read_code :=
  Ssequence (Ssequence backing_step
    (Ssequence (Ssequence (Ssequence (Ssequence span_step field_step) cursor_step) index_step) address_step))
    octet_step.
Definition reader cp := mkfunction cp byte_type cc_default read_params [] read_temps
  (Ssequence read_code (Sreturn (Some (Etempvar 206%positive byte_type)))).
Definition initial backing span idx :=
  PTree.set 49%positive idx (PTree.set 48%positive span
    (PTree.set 43%positive backing (create_undef_temps read_temps))).

(* Execute the seven operations on an arbitrary initialized descriptor
   and byte. The Clight expression proof supplies the signed displacement. *)
Lemma read_operations ge cp m b pos s off base idx value :
  represented base -> represented idx ->
  Mem.loadv Mint64 m (Vptr s off) cp = Some (Vlong (word base)) ->
  Mem.loadv Mint8unsigned m (advance b pos (word (base + idx))) cp = Some (Vint value) ->
  exists last,
    run ge cp m read_code (initial (Vptr b pos) (Vptr s off) (Vlong (word idx))) last /\
    PTree.get 206%positive last = Some (Vint value).
Proof.
  intros rb ri cursor loaded.
  destruct (eval_offset "(long long) ($__vos_typed_50_4_result + $__vos_typed_50_5_result) * 1LL"
    ("$__vos_typed_50_4_result", 203%positive) ("$__vos_typed_50_5_result", 204%positive)
    base idx eq_refl eq_refl eq_refl rb ri) as [_ [_ [_ eval]]].
  eexists. split.
  - unfold read_code. repeat eapply sequence.
    + eapply builtin; [|apply copy_backing].
      eapply eval_Econs; [apply eval_Etempvar; reflexivity | reflexivity | apply eval_Enil].
    + eapply builtin; [|apply copy_span].
      eapply eval_Econs; [apply eval_Etempvar; reflexivity | reflexivity | apply eval_Enil].
    + eapply builtin; [|apply field].
      eapply eval_Econs; [apply eval_Etempvar; reflexivity | reflexivity |].
      eapply eval_Econs; [apply eval_Econst_long | |apply eval_Enil].
      cbn. unfold sem_cast. cbn. destruct Archi.ptr64; reflexivity.
    + eapply builtin; [|apply (cursor_value _ _ s off (word base) cursor)].
      eapply eval_Econs; [apply eval_Etempvar; cbn; now rewrite Ptrofs.add_zero | reflexivity |apply eval_Enil].
    + eapply builtin; [|apply copy_index].
      eapply eval_Econs; [apply eval_Etempvar; reflexivity | |apply eval_Enil].
      cbn. unfold sem_cast. cbn. destruct Archi.ptr64; reflexivity.
    + eapply builtin; [|apply address].
      eapply eval_Econs; [apply eval_Etempvar; reflexivity | reflexivity |].
      eapply eval_Econs; [eapply eval; reflexivity | |apply eval_Enil].
      cbn. unfold sem_cast. cbn. destruct Archi.ptr64; reflexivity.
    + eapply builtin; [|eapply octet; exact loaded].
      eapply eval_Econs; [apply eval_Etempvar; reflexivity | reflexivity |apply eval_Enil].
  - apply PTree.gss.
Qed.

(* The untruncated sum is below the arena limit. Relate the signed
   displacement to the unsigned offset that Mem.loadv actually consumes. *)
Lemma byte_pointer_offset arena base idx b :
  Archi.ptr64 = true ->
  (arena + N.of_nat (base + idx) < 2 ^ 36)%N ->
  advance b (Ptrofs.repr (Z.of_N arena)) (word (base + idx)) =
    Vptr b (Ptrofs.repr (Z.of_N arena + Z.of_nat (base + idx))) /\
  Ptrofs.unsigned (Ptrofs.repr (Z.of_N arena + Z.of_nat (base + idx))) =
    (Z.of_N arena + Z.of_nat (base + idx))%Z.
Proof.
  intros wide bound. unfold advance, word, Ptrofs.of_int64s.
  rewrite Int64.signed_repr.
  - split.
    + unfold Val.offset_ptr. rewrite Ptrofs.add_unsigned. f_equal.
      apply Ptrofs.eqm_samerepr, Ptrofs.eqm_sym, Ptrofs.eqm_add; apply Ptrofs.eqm_unsigned_repr.
    + apply Ptrofs.unsigned_repr. unfold Ptrofs.max_unsigned. rewrite (Ptrofs.modulus_eq64 wide).
      change Int64.modulus with 18446744073709551616%Z. lia.
  - change Int64.min_signed with (-9223372036854775808)%Z.
    change Int64.max_signed with 9223372036854775807%Z. lia.
Qed.

Section Checksum.
Context (ge : genv) (cp : compartment) (b s : block) (off : ptrofs).
Context (h : mem) (arena capacity : N) (inp : PacketInput) (before : nat -> nat) (i : nat).
Let start := R.start arena (pi_destination inp).
Let base := N.to_nat (Layout.cursor (pi_packet inp)).
Let backing := Vptr b (Ptrofs.repr (Z.of_N arena)).
Let descriptor := Vptr s off.
Let index := Vlong (word (4 + i)).
Let value := Vint (Int.repr (Z.of_nat (packet_byte inp (4 + i)))).

Context (wide : Archi.ptr64 = true) (bound : (arena + capacity <= 2 ^ 36)%N)
  (entry : @R.initialized (bank b cp) h arena capacity inp before)
  (other : s <> b) (cursor : Mem.loadv Mint64 h descriptor cp = Some (Vlong (word base)))
  (framed_input : framing_ok inp = true) (valid : evaluate_length extracted_length inp = true)
  (selected : (i <? pi_raw_len inp) = true) (present : pi_pkt_len inp <= List.length (pi_packet_bytes inp)).

Theorem checksum_operations :
  exists cleared last,
    stores b cp h start (fun _ => 0) 8 = Some cleared /\
    run ge cp cleared read_code (initial backing descriptor index) last /\
    PTree.get 206%positive last = Some value.
Proof.
  destruct (checksum_memory b cp _ _ _ _ _ _ bound entry framed_input valid selected present)
    as [cleared [d [text [cur [idx [stored [_ [address loaded]]]]]]]].
  destruct (scrub_extent b cp _ _ _ _ _ entry) as [_ ready].
  rewrite (proj1 (R.write_extents extracted_model inp before binding_erasure_canonical)),
    framed_input in ready.
  destruct (store_prefix b cp h start (fun _ => 0) 8 ready) as [scrub [frame _]].
  fold start in stored. rewrite stored in scrub.
  assert (preserved : framed b h cleared start 8) by (injection scrub as ->; exact frame).
  destruct (checksum_addition _ _ valid selected) as [_ inside].
  destruct entry as [_ [layout _]].
  destruct (Layout.represented_backing_byte arena capacity (pi_packet inp) (N.of_nat (4 + i))
    layout bound ltac:(unfold pi_pkt_len in inside; lia)) as [same [_ small]].
  assert (range : (arena + N.of_nat (base + (4 + i)) < 2 ^ 36)%N) by (unfold base; lia).
  destruct (byte_pointer_offset _ _ _ b wide range) as [pointer exact].
  exists cleared. destruct (read_operations ge cp cleared b (Ptrofs.repr (Z.of_N arena)) s off
    base (4 + i) (Int.repr (Z.of_nat (packet_byte inp (4 + i))))) as [last executed].
  - unfold represented. change Int64.max_unsigned with 18446744073709551615%Z. lia.
  - unfold represented. change Int64.max_unsigned with 18446744073709551615%Z. lia.
  - unfold Mem.loadv. rewrite preserved by (left; exact other). exact cursor.
  - rewrite pointer. unfold Mem.loadv. rewrite exact.
    replace (Z.of_N arena + Z.of_nat (base + (4 + i)))%Z with
      (Z.of_N arena + Int64.signed d)%Z by (unfold base; lia).
    exact loaded.
  - exists last. split; assumption.
Qed.

Lemma enter_reader m :
  function_entry2 ge (reader cp) [backing; descriptor; index] m empty_env
    (initial backing descriptor index) m.
Proof.
  constructor.
  - constructor.
  - cbn. repeat constructor; cbn; intuition discriminate.
  - unfold list_disjoint. cbn. intros x y px py. intuition congruence.
  - constructor.
  - reflexivity.
Qed.

(* Conditional transport to Q39's actual small-step relation. The proof
   starts at the internal call, consumes the three ordered arguments and
   returns to the given continuation with unchanged post-scrub memory. *)
Theorem checksum_call main k :
  (forall m, implements_reads ge cp m) ->
  exists cleared,
    stores b cp h start (fun _ => 0) 8 = Some cleared /\
    star (step2 main) ge
      (Callstate (Internal (reader cp)) [backing; descriptor; index] k cleared)
      E0 (Returnstate value (call_cont k) cleared (rettype_of_type byte_type) cp).
Proof.
  intro calls.
  destruct checksum_operations as [cleared [last [stored [ran result]]]].
  exists cleared. split; [exact stored |].
  eapply star_left; [apply step_internal_function; apply enter_reader | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [eapply run_steps; [reflexivity |apply calls |exact ran] | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  apply star_one. eapply step_return_1 with (v := value).
  - apply eval_Etempvar. exact result.
  - assert (inside := proj2 (checksum_addition _ _ valid selected)).
    pose proof (proj2 (proj2 (proj2 (proj2 entry)) _ inside)) as octet_bound.
    set (x := Int.repr (Z.of_nat (packet_byte inp (4 + i)))).
    change (Some (Vint (Int.zero_ext 8 x)) = Some (Vint x)).
    rewrite <- (Int.repr_unsigned (Int.zero_ext 8 x)), Int.zero_ext_mod
      by (change Int.zwordsize with 32%Z; lia).
    change (two_p 8) with 256%Z. unfold x.
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295%Z; lia).
    now rewrite Z.mod_small by lia.
  - reflexivity.
Qed.

Definition read_site :=
  Scall (Some 121%positive)
    (Evar 50%positive (Tfunction [byte_pointer; span_type; ulong] byte_type cc_default))
    [Etempvar 361%positive byte_pointer; Etempvar 362%positive span_type;
     Ebinop Oadd (Econst_long (word 4) ulong) (Etempvar 363%positive ulong) ulong].

Theorem checksum_site main (caller : function) e le k target :
  comp_of caller = cp ->
  PTree.get 50%positive e = None ->
  Genv.find_symbol ge 50%positive = Some target ->
  Genv.find_def ge target = Some (Gfun (Internal (reader cp))) ->
  PTree.get 361%positive le = Some backing ->
  PTree.get 362%positive le = Some descriptor ->
  PTree.get 363%positive le = Some (Vlong (word i)) ->
  (forall m, implements_reads ge cp m) ->
  exists cleared,
    stores b cp h start (fun _ => 0) 8 = Some cleared /\
    star (step2 main) ge (State caller read_site k e le cleared)
      E0 (State caller Sskip k e (PTree.set 121%positive value le) cleared).
Proof.
  intros same local symbol definition arg1 arg2 arg3 calls.
  destruct (checksum_call main (Kcall (Some 121%positive) caller e le k) calls)
    as [cleared [stored executed]].
  destruct entry as [_ [layout [_ bytes]]].
  destruct (checksum_read inp i arena capacity valid selected layout bound present
    (fun j hj => proj2 (bytes j hj))) as [[_ [_ [_ [_ args]]]] _].
  destruct (args ge e cp le cleared 1%positive b (Ptrofs.repr (Z.of_N arena)) s off arg1 arg2 arg3)
    as [a [printed evaluated]].
  inversion printed; subst a.
  assert (found : Genv.find_funct ge (Vptr target Ptrofs.zero) = Some (Internal (reader cp))).
  { unfold Genv.find_funct, Genv.find_funct_ptr. rewrite definition.
    destruct Ptrofs.eq_dec; [reflexivity |contradiction]. }
  assert (intra : Genv.type_of_call cp cp <> Genv.CrossCompartmentCall).
  { rewrite Genv.type_of_call_same_cp. discriminate. }
  exists cleared. split; [exact stored |].
  eapply star_left with (t1 := E0) (t2 := E0); [|eapply star_trans; [exact executed | |reflexivity] |reflexivity].
  - eapply step_call with (vf := Vptr target Ptrofs.zero).
    + reflexivity.
    + eapply eval_Elvalue; [apply eval_Evar_global; [exact local |exact symbol |] |apply deref_loc_reference; reflexivity].
      unfold Genv.allowed_addrof, Genv.allowed_addrof_b. now rewrite symbol, definition.
    + now rewrite same.
    + exact found.
    + reflexivity.
    + left. rewrite (Genv.find_funct_find_comp_in_genv _ _ found), same. change (flowsto cp cp). auto with comps.
    + rewrite same. contradiction.
    + apply call_trace_intra. now rewrite same.
    + rewrite same. change (comp_of (Internal (reader cp))) with cp.
      destruct cp_eq_dec; congruence.
  - apply star_one. eapply step_returnstate with (optid := Some 121%positive).
    + rewrite same. contradiction.
    + apply return_trace_intra. now rewrite same.
    + rewrite same. destruct cp_eq_dec; congruence.
Qed.

End Checksum.

Lemma other_block_cursor b cp s m n after :
  s <> b -> stores b cp m 0%N example_octet n = Some after ->
  Mem.load Mint64 after s 0 cp = Mem.load Mint64 m s 0 cp.
Proof.
  intro apart. revert after. induction n as [|n IH]; intros after ok; cbn [stores] in ok.
  - now injection ok as <-.
  - destruct (stores b cp m 0%N example_octet n) as [mid |] eqn:first; [|discriminate].
    unfold store_byte in ok. rewrite (Mem.load_store_other _ _ _ _ _ _ _ ok) by (left; congruence).
    apply IH. reflexivity.
Qed.

(* Exercise both payload positions on a freshly allocated descriptor and
   the [22-byte arena](PacketClightMemory.v#memory_controls). Only the cursor
   field is needed here. Before its store no long value can be loaded. *)
Theorem reader_controls ge cp h :
  Archi.ptr64 = true ->
  exists descriptor s written arena b ready,
    Mem.alloc h cp 0 40 = (descriptor, s) /\
    (forall x, Mem.load Mint64 descriptor s 0 cp <> Some (Vlong x)) /\
    Mem.store Mint64 descriptor s 0 (Vlong (word 16)) cp = Some written /\
    Mem.alloc written cp 0 22 = (arena, b) /\ s <> b /\
    stores b cp arena 0%N example_octet 22 = Some ready /\
    forall i, i < 2 -> exists cleared last,
      stores b cp ready 0%N (fun _ => 0) 8 = Some cleared /\
      run ge cp cleared read_code
        (initial (Vptr b Ptrofs.zero) (Vptr s Ptrofs.zero) (Vlong (word (4 + i)))) last /\
      PTree.get 206%positive last = Some (Vint (Int.repr (if i =? 0 then 120 else 75))).
Proof.
  intro wide. destruct (Mem.alloc h cp 0 40) as [desc s] eqn:allocated.
  assert (valid : Mem.valid_access desc Mint64 s 0 Writable cp).
  { apply Mem.valid_access_freeable_any.
    apply (Mem.valid_access_alloc_same _ _ _ _ _ _ allocated);
      [lia |change (0 + 8 <= 40)%Z; lia |apply Z.divide_0_r]. }
  destruct (Mem.valid_access_store _ _ _ _ _ (Vlong (word 16)) valid) as [written put].
  destruct (Mem.alloc written cp 0 22) as [fresh b] eqn:arena.
  assert (apart : s <> b).
  { intro same. apply (Mem.fresh_block_alloc _ _ _ _ _ _ arena). rewrite <- same.
    exact (Mem.store_valid_block_1 _ _ _ _ _ _ _ put s (Mem.valid_new_block _ _ _ _ _ _ allocated)). }
  destruct (memory_controls _ _ _ _ arena) as [partial [ready [_ [_ [filled [entry _]]]]]].
  exists desc, s, written, fresh, b, ready. split; [reflexivity |]. split.
  - intros x loaded. discriminate (Mem.load_alloc_same _ _ _ _ _ _ allocated _ _ _ _ loaded).
  - split; [exact put |]. split; [exact arena |]. split; [exact apart |]. split; [exact filled |].
    assert (cursor : Mem.load Mint64 ready s 0 cp = Some (Vlong (word 16))).
    { rewrite (other_block_cursor _ _ _ _ _ _ apart filled).
      eapply Mem.load_alloc_other; [exact arena |].
      exact (Mem.load_store_same _ _ _ _ _ _ _ put). }
    intros i inside.
    pose proof (checksum_operations ge cp b s Ptrofs.zero ready 0%N 22%N R.example_input (fun _ => 203)
      i wide ltac:(lia) entry apart cursor eq_refl eq_refl
      (proj2 (Nat.ltb_lt i 2) inside) (Nat.le_refl 6)) as execution.
    destruct i as [|[|i]]; [exact execution |exact execution |lia].
Qed.
