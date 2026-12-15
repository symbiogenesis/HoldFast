(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String Bool.Bool.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Require Import packet_authored_core PacketAuthoredBinding PacketClight PacketClightMemory
  PacketClightRead PacketClightLink.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The [observed branch](PacketCaller.ml) prepares the three operands of
   the [read call](PacketClightRead.v#read_site), then moves and converts
   the result for the XOR. Preserve the compiler's binary grouping. *)
Definition pass_backing := op "__vos_typed_81_5" [byte_pointer] byte_pointer.
Definition pass_packet := op "__vos_typed_81_6" [span_type] span_type.
Definition pass_index := op "__vos_typed_81_7" [ulong] ulong.
Definition pass_byte := op "__vos_typed_81_8" [byte_type] byte_type.

Definition prepare_arguments :=
  Ssequence (emit 361%positive pass_backing [Etempvar 43%positive byte_pointer])
    (Ssequence (emit 362%positive pass_packet [Etempvar 64%positive span_type])
               (emit 363%positive pass_index [Etempvar 45%positive ulong])).
Definition receive_byte :=
  Ssequence (emit 364%positive pass_byte [Etempvar 121%positive byte_type])
    (Sset 80%positive (Ecast (Etempvar 364%positive byte_type) byte_type)).
Definition checksum_fragment := Ssequence (Ssequence prepare_arguments read_site) receive_byte.
Definition checksum_branch tail :=
  Sifthenelse (Ebinop Olt (Etempvar 359%positive ulong) (Etempvar 360%positive ulong) type_int32s)
    (Ssequence checksum_fragment tail) Sskip.
Definition checksum_params : list (ident * type) :=
  [(43%positive, byte_pointer); (64%positive, span_type); (78%positive, byte_type); (74%positive, ulong)].
Definition checksum_temps : list (ident * type) :=
  [(368%positive, byte_type); (367%positive, ulong); (366%positive, byte_type); (365%positive, byte_type);
   (364%positive, byte_type); (363%positive, ulong); (362%positive, span_type); (361%positive, byte_pointer);
   (360%positive, ulong); (359%positive, ulong); (358%positive, ulong); (357%positive, byte_type);
   (79%positive, byte_type); (45%positive, ulong); (80%positive, byte_type); (121%positive, byte_type)].
Definition checksum_function cp body := mkfunction cp byte_type cc_default checksum_params [] checksum_temps body.

(* Interpret the [typed operations](packet_clight_sites.py) independently
   of the packet. The generated equality checks this dispatch table against
   the recorded tokens, kinds, widths and extensions. *)
Inductive primitive := MoveCap | Move64 | Move32 | Advance | Load64 | Load8.
Definition packet_operations :=
  [(move_backing, MoveCap); (move_span, MoveCap); (cursor_address, Advance);
   (load_cursor, Load64); (move_index, Move64); (byte_address, Advance);
   (load_octet, Load8); (pass_backing, MoveCap); (pass_packet, MoveCap);
   (pass_index, Move64); (pass_byte, Move32)].

Definition typed_builtin name kind :=
  match kind with
  | MoveCap => op name [byte_pointer] byte_pointer
  | Move64 => op name [ulong] ulong
  | Move32 => op name [byte_type] byte_type
  | Advance => op name [byte_pointer; slong] byte_pointer
  | Load64 => op name [field_type] ulong
  | Load8 => op name [byte_pointer] byte_type
  end.

Definition interpret cp m kind args :=
  match kind, args with
  | MoveCap, [Vptr b ofs] => Some (Vptr b ofs)
  | Move64, [Vlong x] => Some (Vlong x)
  | Move32, [Vint x] => if Int.eq_dec x (Int.zero_ext 8 x) then Some (Vint x) else None
  | Advance, [Vptr b ofs; Vlong delta] => Some (advance b ofs delta)
  | Load64, [Vptr b ofs] => Mem.loadv Mint64 m (Vptr b ofs) cp
  | Load8, [Vptr b ofs] => Mem.loadv Mint8unsigned m (Vptr b ofs) cp
  | _, _ => None
  end.

(* The result move uses an I32 register with an unsigned byte signature.
   Requiring it to copy arbitrary 32-bit values would contradict the
   external call's return type. Check both sides of every signature. *)
Theorem operation_types ef kind cp m args v :
  In (ef, kind) packet_operations -> interpret cp m kind args = Some v ->
  Val.has_argtype_list args (sig_args (ef_sig ef)) /\ Val.has_rettype v (sig_res (ef_sig ef)).
Proof.
  intros found ran.
  assert (sig : ef_sig ef = ef_sig (typed_builtin "" kind)).
  { cbn [packet_operations In] in found.
    repeat destruct found as [same|found]; try contradiction; injection same as <- <-; reflexivity. }
  rewrite sig. destruct args as [|x [|y [|z rest]]], kind; try discriminate;
    destruct x; try discriminate; try (destruct y; try discriminate).
  all: try (cbn [interpret] in ran; destruct Int.eq_dec; [|discriminate]).
  all: split; [repeat constructor; assumption |].
  all: try (injection ran as <-; cbn; auto).
  - exact (Mem.load_xtype _ Mint64 _ _ _ _ ran).
  - exact (Mem.load_xtype _ Mint8unsigned _ _ _ _ ran).
Qed.

(* Q39 leaves this relation abstract. Isolate the required silent
   executions and check how the compiler dispatches each token to it. *)
Definition implements_operations (ge : genv) cp :=
  forall name sg kind m args v,
    In (EF_builtin name sg, kind) packet_operations ->
    interpret cp m kind args = Some v ->
    external_functions_sem name sg ge cp args m E0 v m.

Lemma operation_call ge cp ef kind m args v :
  implements_operations ge cp ->
  In (ef, kind) packet_operations ->
  interpret cp m kind args = Some v ->
  external_call ef ge cp args m E0 v m.
Proof.
  intros laws found ran.
  assert (dispatch : exists name sg, ef = EF_builtin name sg /\
    external_call ef = external_functions_sem name sg).
  { cbn [packet_operations In] in found.
    repeat destruct found as [same|found]; try contradiction;
      injection same as <- _; eexists; eexists; split; reflexivity. }
  destruct dispatch as [name [sg [-> sem]]]. rewrite sem. eapply laws; eassumption.
Qed.

Theorem reader_operations ge cp :
  implements_operations ge cp -> forall m, implements_reads ge cp m.
Proof.
  intros laws m ef args v operation. destruct operation.
  all: eapply operation_call; [exact laws |cbn [packet_operations In]; eauto 12 |cbn [interpret]; auto].
Qed.

Definition prepared le backing descriptor i :=
  PTree.set 363%positive (Vlong (word i))
    (PTree.set 362%positive descriptor (PTree.set 361%positive backing le)).
Definition received le (value : val) :=
  PTree.set 80%positive value (PTree.set 364%positive value (PTree.set 121%positive value le)).

Section Branch.
Context (main : compartment) (ge : genv) (caller : function) (e : env).
Let cp := comp_of caller.
Context (laws : implements_operations ge cp).
Local Definition executes code le last :=
  forall m k, star (step2 main) ge (State caller code k e le m) E0 (State caller Sskip k e last m).

Lemma prepare_steps le b base s off i :
  PTree.get 43%positive le = Some (Vptr b base) ->
  PTree.get 64%positive le = Some (Vptr s off) ->
  PTree.get 45%positive le = Some (Vlong (word i)) ->
  executes prepare_arguments le (prepared le (Vptr b base) (Vptr s off) i).
Proof.
  intros backing descriptor index m k. unfold prepare_arguments.
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_left with (t1 := E0) (t2 := E0); [| |reflexivity].
  - eapply step_builtin with (vres := Vptr b base) (m' := m).
    + eapply eval_Econs; [apply eval_Etempvar; exact backing |reflexivity |apply eval_Enil].
    + eapply operation_call with (kind := MoveCap); [exact laws |cbn [packet_operations In]; tauto |reflexivity].
    + reflexivity.
  - eapply star_left; [apply step_skip_seq | |reflexivity].
    eapply star_left; [apply step_seq | |reflexivity].
    eapply star_left with (t1 := E0) (t2 := E0); [| |reflexivity].
    + eapply step_builtin with (vres := Vptr s off) (m' := m).
      * eapply eval_Econs; [apply eval_Etempvar | |apply eval_Enil].
        -- unfold set_opttemp. rewrite PTree.gso by discriminate. exact descriptor.
        -- reflexivity.
      * eapply operation_call with (kind := MoveCap); [exact laws |cbn [packet_operations In]; tauto |reflexivity].
      * reflexivity.
    + eapply star_left; [apply step_skip_seq | |reflexivity].
      apply star_one. eapply step_builtin with (optid := Some 363%positive) (vres := Vlong (word i)).
      * eapply eval_Econs; [apply eval_Etempvar | |apply eval_Enil].
        -- unfold set_opttemp. rewrite !PTree.gso by discriminate. exact index.
        -- cbn. unfold sem_cast. cbn. destruct Archi.ptr64; reflexivity.
      * eapply operation_call with (kind := Move64); [exact laws |cbn [packet_operations In]; tauto |reflexivity].
      * reflexivity.
Qed.

Lemma receive_steps le n :
  n < 256 ->
  let v := Vint (Int.repr (Z.of_nat n)) in
  executes receive_byte (PTree.set 121%positive v le) (received le v).
Proof.
  intros small v m k.
  assert (cast : sem_cast v byte_type byte_type m = Some v).
  { unfold v. set (x := Int.repr (Z.of_nat n)).
    change (Some (Vint (Int.zero_ext 8 x)) = Some (Vint x)).
    rewrite <- (Int.repr_unsigned (Int.zero_ext 8 x)), Int.zero_ext_mod
      by (change Int.zwordsize with 32%Z; lia).
    change (two_p 8) with 256%Z. unfold x.
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295%Z; lia).
    now rewrite Z.mod_small by lia. }
  unfold receive_byte.
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_left with (t1 := E0) (t2 := E0); [| |reflexivity].
  - eapply step_builtin with (vres := v) (m' := m).
    + eapply eval_Econs; [apply eval_Etempvar; apply PTree.gss |exact cast |apply eval_Enil].
    + eapply operation_call with (kind := Move32); [exact laws |cbn [packet_operations In]; tauto |].
      unfold v. cbn [interpret]. destruct Int.eq_dec as [|wrong]; [reflexivity |].
      exfalso. apply wrong. symmetry.
      change (Some (Vint (Int.zero_ext 8 (Int.repr (Z.of_nat n)))) = Some v) in cast.
      unfold v in cast. congruence.
    + reflexivity.
  - eapply star_left; [apply step_skip_seq | |reflexivity].
    apply star_one. apply step_set. eapply eval_Ecast; [apply eval_Etempvar; apply PTree.gss |exact cast].
Qed.
End Branch.

Definition checksum_initial backing descriptor raw len :=
  PTree.set 74%positive len (PTree.set 78%positive raw (PTree.set 64%positive descriptor
    (PTree.set 43%positive backing (create_undef_temps checksum_temps)))).

Theorem checksum_entry ge cp body m backing descriptor raw len :
  function_entry2 ge (checksum_function cp body) [backing; descriptor; raw; len] m empty_env
    (checksum_initial backing descriptor raw len) m.
Proof.
  constructor.
  - constructor.
  - cbn. repeat constructor; cbn; intuition discriminate.
  - unfold list_disjoint. cbn. intros x y px py. intuition congruence.
  - constructor.
  - reflexivity.
Qed.

(* The loop prefix must preserve the pointers and supply the counter and
   the two comparison operands. No values are required in the three call
   temporaries, the helper's result or the destination of the cast. *)
Definition loop_inputs (initial le : temp_env) i :=
  PTree.get 43%positive le = PTree.get 43%positive initial /\
  PTree.get 64%positive le = PTree.get 64%positive initial /\
  PTree.get 45%positive le = Some (Vlong (word i)) /\
  PTree.get 359%positive le = PTree.get 45%positive le /\
  PTree.get 360%positive le = PTree.get 74%positive initial.

Lemma select_step main ge caller e le k m tail i n :
  i < 4 -> n <= 4 ->
  PTree.get 359%positive le = Some (Vlong (word i)) ->
  PTree.get 360%positive le = Some (Vlong (word n)) ->
  step2 main ge (State caller (checksum_branch tail) k e le m) E0
    (State caller (if i <? n then Ssequence checksum_fragment tail else Sskip) k e le m).
Proof.
  intros inside len lhs rhs.
  destruct (eval_comparison "$__vos_typed_81_3_result < $__vos_typed_81_4_result"
    ("$__vos_typed_81_3_result", 359%positive) (Some ("$__vos_typed_81_4_result", 360%positive))
    true i n eq_refl (conj eq_refl eq_refl) ltac:(discriminate)
    (small_word i ltac:(lia)) (small_word n ltac:(lia))) as [_ [_ evaluates]].
  eapply step_ifthenelse with (v1 := Val.of_bool (i <? n)).
  - exact (evaluates ge e (comp_of caller) le m lhs rhs).
  - destruct (i <? n); reflexivity.
Qed.

Section Packet.
Context (p : Clight.program) (cp : compartment) (body tail : statement)
  (b s : block) (off : ptrofs) (h m : mem) (arena capacity : N)
  (inp : PacketInput) (before : nat -> nat) (i : nat) (le : temp_env) (k : cont).
Let main := comp_of_main p.
Let ge := globalenv p.
Let caller := checksum_function cp body.
Let backing := Vptr b (Ptrofs.repr (Z.of_N arena)).
Let descriptor := Vptr s off.
Let raw := Vint (Int.repr (Z.of_nat (pi_raw_len inp))).
Let len := Vlong (word (pi_raw_len inp)).
Let args := prepared le backing descriptor i.
Let value := Vint (Int.repr (Z.of_nat (packet_byte inp (4 + i)))).
Let start := R.start arena (pi_destination inp).

Theorem checksum_caller :
  Archi.ptr64 = true -> reader_definition p cp -> implements_operations ge cp ->
  (arena + capacity <= 2 ^ 36)%N -> @R.initialized (bank b cp) h arena capacity inp before ->
  s <> b -> descriptor_stores cp s off (pi_packet inp) h m ->
  framing_ok inp = true -> evaluate_length extracted_length inp = true ->
  pi_pkt_len inp <= List.length (pi_packet_bytes inp) -> i < 4 ->
  loop_inputs (checksum_initial backing descriptor raw len) le i ->
  exists cleared,
    stores b cp m start (fun _ => 0) 8 = Some cleared /\
    function_entry2 ge caller [backing; descriptor; raw; len] cleared empty_env
      (checksum_initial backing descriptor raw len) cleared /\
    star (step2 main) ge (State caller (checksum_branch tail) k empty_env le cleared) E0
      (if i <? pi_raw_len inp
       then State caller tail k empty_env (received args value) cleared
       else State caller Sskip k empty_env le cleared).
Proof.
  intros wide linked laws bound entry apart written framed_input valid present inside
    [arena_arg [packet_arg [counter [lhs rhs]]]].
  pose proof (descriptor_frame _ _ _ _ _ _ _ _ _ _ written apart entry) as ready.
  destruct (scrub_extent b cp _ _ _ _ _ ready) as [_ scrub].
  rewrite (proj1 (R.write_extents extracted_model inp before binding_erasure_canonical)),
    framed_input in scrub.
  destruct (store_prefix b cp m start (fun _ => 0) 8 scrub) as [stored _].
  set (cleared := @R.prefix (bank b cp) m start (fun _ => 0) 8) in *.
  pose proof (checksum_entry ge cp body cleared backing descriptor raw len) as entered.
  exists cleared. split; [exact stored |]. split; [exact entered |].
  rewrite counter in lhs.
  pose proof (select_step main ge caller empty_env le k cleared tail i (pi_raw_len inp)
    inside (proj1 (authored_length_guards_payload_extents inp valid)) lhs rhs) as branch.
  eapply star_left; [exact branch | |reflexivity].
  destruct (i <? pi_raw_len inp) eqn:selected; [|apply star_refl].
  pose proof (descriptor_cursor _ _ _ _ _ _ written) as cursor.
  destruct (reader_symbol _ _ linked) as [target [symbol definition]].
  pose proof (reader_unshadowed _ caller _ _ _ _ _ eq_refl entered) as local.
  assert (arg1 : PTree.get 361%positive args = Some backing).
  { unfold args, prepared. rewrite !PTree.gso by discriminate. apply PTree.gss. }
  assert (arg2 : PTree.get 362%positive args = Some descriptor).
  { unfold args, prepared. rewrite PTree.gso by discriminate. apply PTree.gss. }
  destruct (checksum_site ge cp b s off m arena capacity inp before i wide bound ready apart
    cursor framed_input valid selected present main caller empty_env args (Kseq receive_byte (Kseq tail k))
    target eq_refl local symbol definition arg1 arg2 (PTree.gss _ _ _) (reader_operations _ _ laws))
    as [same [stores_same call]].
  fold start in stores_same. rewrite stored in stores_same. injection stores_same as <-.
  assert (byte := proj2 (proj2 (proj2 (proj2 entry)) _ (proj2 (checksum_addition _ _ valid selected)))).
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply (prepare_steps main ge caller empty_env laws le b (Ptrofs.repr (Z.of_N arena)) s off i
    arena_arg packet_arg counter) | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  eapply star_trans; [exact call | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  eapply star_trans; [apply (receive_steps main ge caller empty_env laws args _ byte) | |reflexivity].
  apply star_one. apply step_skip_seq.
Qed.
End Packet.
