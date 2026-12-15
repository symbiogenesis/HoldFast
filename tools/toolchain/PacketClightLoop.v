(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String Bool.Bool.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Require Import packet_authored_core packet_resources PacketAuthoredBinding PacketClight PacketClightMemory
  PacketClightRead PacketClightLink PacketClightCaller.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition uint := Tint I32 Unsigned noattr.
Definition octet n := Vint (Int.repr (Z.of_nat n)).
Definition move_to dst name src t := emit dst (op name [t] t) [Etempvar src t].
Definition update_acc x id :=
  Sset 79%positive (Ecast (Ecast (Ebinop Oxor (Ecast x uint)
    (Ecast (Etempvar id byte_type) uint) uint) byte_type) byte_type).
Definition seed :=
  Ssequence (move_to 357%positive "__vos_typed_81_1" 78%positive byte_type)
    (update_acc (Econst_int (Int.repr 90) uint) 357%positive).
Definition limit_test :=
  Ssequence (move_to 358%positive "__vos_typed_81_2" 45%positive ulong)
    (Sifthenelse (Ebinop Olt (Etempvar 358%positive ulong) (Econst_long (word 4) ulong)
       type_int32s) Sskip Sbreak).
Definition select_args :=
  Ssequence (move_to 359%positive "__vos_typed_81_3" 45%positive ulong)
    (move_to 360%positive "__vos_typed_81_4" 74%positive ulong).
Definition accumulate :=
  Ssequence (Ssequence (move_to 365%positive "__vos_typed_81_9" 79%positive byte_type)
                       (move_to 366%positive "__vos_typed_81_10" 80%positive byte_type))
    (update_acc (Etempvar 365%positive byte_type) 366%positive).
Definition iteration := Ssequence limit_test (Ssequence select_args (checksum_branch accumulate)).
Definition increment :=
  Ssequence (move_to 367%positive "__vos_typed_81_11" 45%positive ulong)
    (Sset 45%positive (Ebinop Oadd (Etempvar 367%positive ulong)
      (Econst_int Int.one type_int32s) ulong)).
Definition finish_checksum :=
  Ssequence (move_to 368%positive "__vos_typed_81_12" 79%positive byte_type)
    (Sreturn (Some (Etempvar 368%positive byte_type))).
Definition checksum_body_code :=
  Ssequence seed (Ssequence (Ssequence (Sset 45%positive (Econst_long Int64.zero ulong))
    (Sloop iteration increment)) finish_checksum).

Lemma xor_small x y : x < 256 -> y < 256 -> Nat.lxor x y < 256.
Proof.
  intros a b. assert (small : forall n, n < 256 -> Nat.log2 n < 8).
  { intros [|n] h; [exact (Nat.lt_0_succ _) |]. apply Nat.log2_lt_pow2; [lia |exact h]. }
  pose proof (Nat.log2_lxor x y).
  destruct (Nat.eq_dec (Nat.lxor x y) 0); [lia |].
  apply (Nat.log2_lt_pow2 _ 8); [lia |]. specialize (small x a) as sx.
  specialize (small y b) as sy. lia.
Qed.

Lemma nat_bit n i : Z.testbit (Z.of_nat n) (Z.of_nat i) = Nat.testbit n i.
Proof.
  rewrite Z.testbit_eqb by lia. rewrite Nat.testbit_eqb.
  change 2%Z with (Z.of_nat 2). change 1%Z with (Z.of_nat 1).
  rewrite <- Nat2Z.inj_pow, <- Nat2Z.inj_div, <- Nat2Z.inj_mod.
  apply Bool.eq_true_iff_eq. rewrite Z.eqb_eq, Nat.eqb_eq. lia.
Qed.

Lemma xor_octet x y : x < 256 -> y < 256 ->
  Vint (Int.xor (Int.repr (Z.of_nat x)) (Int.repr (Z.of_nat y))) = octet (Nat.lxor x y).
Proof.
  intros a b. unfold Int.xor, octet.
  rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295%Z; lia).
  f_equal. f_equal. apply Z.bits_inj. intro i.
  destruct (Z_lt_ge_dec i 0); [now rewrite !Z.testbit_neg_r by lia |].
  rewrite <- (Z2Nat.id i) by lia. now rewrite Z.lxor_spec, !nat_bit, Nat.lxor_spec.
Qed.


(* These are the eight moves outside the [guarded read](PacketClightCaller.v).
   Use the same operation semantics for all nineteen observed tokens. *)
Definition loop_moves :=
  [(typed_builtin "__vos_typed_81_1" Move32, Move32);
   (typed_builtin "__vos_typed_81_2" Move64, Move64);
   (typed_builtin "__vos_typed_81_3" Move64, Move64);
   (typed_builtin "__vos_typed_81_4" Move64, Move64);
   (typed_builtin "__vos_typed_81_9" Move32, Move32);
   (typed_builtin "__vos_typed_81_10" Move32, Move32);
   (typed_builtin "__vos_typed_81_11" Move64, Move64);
   (typed_builtin "__vos_typed_81_12" Move32, Move32)].

Definition implements_loop (ge : genv) cp :=
  forall name sg kind m args v,
    In (EF_builtin name sg, kind) (packet_operations ++ loop_moves)%list ->
    interpret cp m kind args = Some v ->
    external_functions_sem name sg ge cp args m E0 v m.

Lemma branch_laws ge cp : implements_loop ge cp -> implements_operations ge cp.
Proof.
  intros laws name sg kind m args v found ran.
  eapply laws; [apply in_or_app; left; exact found |exact ran].
Qed.

Theorem loop_operation_types ef kind cp m args v :
  In (ef, kind) (packet_operations ++ loop_moves)%list -> interpret cp m kind args = Some v ->
  Val.has_argtype_list args (sig_args (ef_sig ef)) /\ Val.has_rettype v (sig_res (ef_sig ef)).
Proof.
  intros found ran. apply in_app_or in found as [old|new].
  - exact (operation_types _ _ _ _ _ _ old ran).
  - cbn [loop_moves In] in new.
    repeat destruct new as [same|new]; try contradiction; injection same as <- <-.
    all: first [exact (operation_types pass_byte Move32 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
               |exact (operation_types pass_index Move64 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)].
Qed.

Lemma byte_cast n : n < 256 ->
  Int.zero_ext 8 (Int.repr (Z.of_nat n)) = Int.repr (Z.of_nat n).
Proof.
  intro small. rewrite <- (Int.repr_unsigned (Int.zero_ext 8 _)), Int.zero_ext_mod
    by (change Int.zwordsize with 32%Z; lia).
  change (two_p 8) with 256%Z.
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295%Z; lia).
  now rewrite Z.mod_small by lia.
Qed.

Section Execution.
Context (main : compartment) (ge : genv) (cp : compartment) (m : mem).
Let f := checksum_function cp checksum_body_code.
Context (laws : implements_loop ge cp).

Local Definition run code le last :=
  forall k, star (step2 main) ge (State f code k empty_env le m) E0 (State f Sskip k empty_env last m).

Lemma seq_run a b le mid last :
  run a le mid -> run b mid last -> run (Ssequence a b) le last.
Proof.
  intros left right k.
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply left | |reflexivity].
  eapply star_left; [apply step_skip_seq |apply right |reflexivity].
Qed.

Lemma move_run le dst name src t kind v :
  In (op name [t] t, kind) loop_moves ->
  PTree.get src le = Some v ->
  sem_cast v t t m = Some v ->
  interpret cp m kind [v] = Some v ->
  run (move_to dst name src t) le (PTree.set dst v le).
Proof.
  intros found arg cast ran k.
  apply star_one. eapply step_builtin with (optid := Some dst) (vres := v).
  - eapply eval_Econs; [apply eval_Etempvar; exact arg |exact cast |apply eval_Enil].
  - assert (dispatch : external_call (op name [t] t) =
        external_functions_sem name (signature_of_type [t] t cc_default)).
    { cbn [loop_moves In] in found.
      repeat destruct found as [same|found]; try contradiction;
        unfold op, typed_builtin in same; injection same as <- _ _; reflexivity. }
    rewrite dispatch. eapply laws; [apply in_or_app; right; exact found |exact ran].
  - reflexivity.
Qed.

Lemma move_octet le dst name src n :
  In (op name [byte_type] byte_type, Move32) loop_moves ->
  PTree.get src le = Some (octet n) -> n < 256 ->
  run (move_to dst name src byte_type) le (PTree.set dst (octet n) le).
Proof.
  intros found arg small. eapply move_run; [exact found |exact arg | |].
  - change (Some (Vint (Int.zero_ext 8 (Int.repr (Z.of_nat n)))) = Some (octet n)).
    now rewrite byte_cast by assumption.
  - unfold octet. cbn [interpret]. destruct Int.eq_dec as [|wrong]; [reflexivity |].
    exfalso. apply wrong. symmetry. now apply byte_cast.
Qed.

Lemma move_word le dst name src n :
  In (op name [ulong] ulong, Move64) loop_moves ->
  PTree.get src le = Some (Vlong (word n)) ->
  run (move_to dst name src ulong) le (PTree.set dst (Vlong (word n)) le).
Proof.
  intros found arg. eapply move_run; [exact found |exact arg | |reflexivity].
  cbn. unfold sem_cast. cbn. destruct Archi.ptr64; reflexivity.
Qed.

Lemma update_run le x id a b :
  a < 256 -> b < 256 ->
  eval_expr ge empty_env cp le m (Ecast x uint) (octet a) ->
  PTree.get id le = Some (octet b) ->
  run (update_acc x id) le (PTree.set 79%positive (octet (Nat.lxor a b)) le).
Proof.
  intros sa sb left right k.
  assert (cast : forall t, t = uint \/ t = byte_type ->
    sem_cast (octet (Nat.lxor a b)) t byte_type m = Some (octet (Nat.lxor a b))).
  { intros t [->| ->]; change (Some (Vint (Int.zero_ext 8 (Int.repr (Z.of_nat (Nat.lxor a b))))) =
      Some (octet (Nat.lxor a b))); now rewrite byte_cast by (apply xor_small; assumption). }
  apply star_one. apply step_set.
  eapply eval_Ecast; [|apply cast; right; reflexivity].
  eapply eval_Ecast; [|apply cast; left; reflexivity].
  eapply eval_Ebinop with (v1 := octet a) (v2 := octet b).
  - exact left.
  - eapply eval_Ecast; [apply eval_Etempvar; exact right |].
    cbn. unfold sem_cast. cbn. destruct Archi.ptr64; reflexivity.
  - cbn. unfold sem_xor, sem_binarith, sem_cast. cbn. destruct Archi.ptr64;
      exact (f_equal (@Some val) (xor_octet _ _ sa sb)).
Qed.

Ltac token := cbn [loop_moves In]; tauto.
Ltac lookup :=
  repeat rewrite PTree.gso by discriminate; try apply PTree.gss; try assumption.

Definition seeded le n :=
  PTree.set 79%positive (octet (Nat.lxor 90 n)) (PTree.set 357%positive (octet n) le).
Lemma seed_run le n :
  n < 256 -> PTree.get 78%positive le = Some (octet n) -> run seed le (seeded le n).
Proof.
  intros small raw. eapply seq_run.
  - apply (move_octet _ _ _ _ n); [token |exact raw |exact small].
  - apply update_run; [lia |assumption | |lookup].
    eapply eval_Ecast; [apply eval_Econst_int |cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity].
Qed.

Definition accumulated le a b :=
  PTree.set 79%positive (octet (Nat.lxor a b))
    (PTree.set 366%positive (octet b) (PTree.set 365%positive (octet a) le)).
Lemma accumulate_run le a b :
  a < 256 -> b < 256 ->
  PTree.get 79%positive le = Some (octet a) ->
  PTree.get 80%positive le = Some (octet b) ->
  run accumulate le (accumulated le a b).
Proof.
  intros sa sb acc read. eapply seq_run.
  - eapply seq_run.
    + apply (move_octet _ _ _ _ a); [token |assumption |assumption].
    + apply (move_octet _ _ _ _ b); [token |lookup |assumption].
  - apply update_run; [assumption |assumption | |lookup].
    eapply eval_Ecast with (v := octet a); [apply eval_Etempvar; lookup |].
    cbn. unfold sem_cast. cbn. destruct Archi.ptr64; reflexivity.
Qed.

Definition advanced le i :=
  PTree.set 45%positive (Vlong (word (S i))) (PTree.set 367%positive (Vlong (word i)) le).
Lemma increment_run le i : i < 4 -> PTree.get 45%positive le = Some (Vlong (word i)) ->
  run increment le (advanced le i).
Proof.
  intros inside counter. eapply seq_run.
  - apply (move_word _ _ _ _ i); [token |assumption].
  - intro k. apply star_one. apply step_set.
    eapply eval_Ebinop with (v1 := Vlong (word i)) (v2 := Vint Int.one).
    + apply eval_Etempvar. apply PTree.gss.
    + apply eval_Econst_int.
    + cbn. unfold sem_binarith, sem_cast. cbn.
      destruct i as [|[|[|[|i]]]]; [| | | |lia]; destruct Archi.ptr64; reflexivity.
Qed.

Definition tested le i := PTree.set 358%positive (Vlong (word i)) le.
Lemma test_steps le k i :
  i <= 4 -> PTree.get 45%positive le = Some (Vlong (word i)) ->
  star (step2 main) ge (State f limit_test k empty_env le m) E0
    (State f (if i <? 4 then Sskip else Sbreak) k empty_env (tested le i) m).
Proof.
  intros bound counter. unfold limit_test.
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply (move_word _ _ "__vos_typed_81_2" _ i ltac:(token) counter) | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  destruct (eval_comparison "$__vos_typed_81_2_result < 4LLU"
    ("$__vos_typed_81_2_result", 358%positive) None true i 4
    eq_refl (conj eq_refl I) (fun _ => eq_refl)
    (small_word i ltac:(lia)) (small_word 4 ltac:(lia))) as [_ [_ evaluates]].
  apply star_one. eapply step_ifthenelse with (v1 := Val.of_bool (i <? 4)).
  - apply evaluates; [apply PTree.gss |exact I].
  - destruct (i <? 4); reflexivity.
Qed.

Definition selected_args le i n :=
  PTree.set 360%positive (Vlong (word n)) (PTree.set 359%positive (Vlong (word i)) le).
Lemma select_run le i n :
  PTree.get 45%positive le = Some (Vlong (word i)) ->
  PTree.get 74%positive le = Some (Vlong (word n)) ->
  run select_args le (selected_args le i n).
Proof.
  intros counter len. eapply seq_run.
  - apply (move_word _ _ _ _ i); [token |assumption].
  - apply (move_word _ _ _ _ n); [token |lookup].
Qed.

Lemma finish_steps le k n :
  n < 256 -> PTree.get 79%positive le = Some (octet n) ->
  star (step2 main) ge (State f finish_checksum k empty_env le m) E0
    (Returnstate (octet n) (call_cont k) m (rettype_of_type byte_type) cp).
Proof.
  intros small acc. unfold finish_checksum.
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply (move_octet _ _ "__vos_typed_81_12" _ n ltac:(token) acc small) | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  apply star_one. eapply step_return_1 with (v := octet n).
  - apply eval_Etempvar. apply PTree.gss.
  - change (Some (Vint (Int.zero_ext 8 (Int.repr (Z.of_nat n)))) = Some (octet n)).
    now rewrite byte_cast by assumption.
  - reflexivity.
Qed.

Context (inp : PacketInput) (backing descriptor : val).
Let n := pi_raw_len inp.
Let initial := checksum_initial backing descriptor (octet n) (Vlong (word n)).
Definition invariant le i :=
  PTree.get 43%positive le = Some backing /\
  PTree.get 64%positive le = Some descriptor /\
  PTree.get 74%positive le = Some (Vlong (word n)) /\
  PTree.get 45%positive le = Some (Vlong (word i)) /\
  PTree.get 79%positive le = Some (octet (R.checksum inp i)) /\
  R.checksum inp i < 256.

(* Discharged by [checksum_caller](PacketClightCaller.v#checksum_caller) in the
   same scrubbed memory at each iteration. *)
Local Definition reads_payload :=
  forall le i k, i < 4 -> loop_inputs initial le i ->
    star (step2 main) ge (State f (checksum_branch accumulate) k empty_env le m) E0
      (if i <? n then State f accumulate k empty_env
        (received (prepared le backing descriptor i) (octet (packet_byte inp (4 + i)))) m
       else State f Sskip k empty_env le m).
Context (reads : reads_payload)
        (bytes : forall i, i < 4 -> (i <? n) = true -> packet_byte inp (4 + i) < 256).

Lemma body_run le i : i < 4 -> invariant le i ->
  exists last, run (Ssequence select_args (checksum_branch accumulate)) (tested le i) last /\
    PTree.get 45%positive last = Some (Vlong (word i)) /\ invariant (advanced last i) (S i).
Proof.
  intros bound [arena [pkt [len [index [acc small]]]]].
  set (args := selected_args (tested le i) i n).
  assert (moves : run select_args (tested le i) args).
  { apply select_run; unfold tested; lookup. }
  assert (inputs : loop_inputs initial args i).
  { unfold loop_inputs, args, selected_args, tested.
    repeat split; lookup. rewrite PTree.gss. symmetry. lookup. }
  assert (branch := fun k => reads _ _ k bound inputs).
  destruct (i <? n) eqn:active.
  - set (after := received (prepared args backing descriptor i) (octet (packet_byte inp (4 + i)))).
    pose proof (bytes _ bound active) as good.
    exists (accumulated after (R.checksum inp i) (packet_byte inp (4 + i))). split.
    + eapply seq_run; [exact moves |]. intro k.
      eapply star_trans; [apply branch | |reflexivity].
      apply accumulate_run; [exact small |exact good | |apply PTree.gss].
      unfold after, received, prepared, args, selected_args, tested. lookup.
    + unfold invariant, advanced, accumulated, after, received, prepared, args, selected_args, tested.
      cbn [R.checksum]. change (pi_raw_len inp) with n. rewrite active.
      repeat split; lookup. now apply xor_small.
  - exists args. split.
    + eapply seq_run; [exact moves |exact branch].
    + unfold invariant, advanced, args, selected_args, tested.
      cbn [R.checksum]. change (pi_raw_len inp) with n. rewrite active.
      repeat split; lookup.
Qed.

Lemma four_iterations le : invariant le 0 ->
  exists last, invariant last 4 /\ run (Sloop iteration increment) le (tested last 4).
Proof.
  intro init.
  assert (reach : forall i, i <= 4 ->
    exists at_head, invariant at_head i /\
      forall continuation, star (step2 main) ge
        (State f (Sloop iteration increment) continuation empty_env le m) E0
        (State f (Sloop iteration increment) continuation empty_env at_head m)).
  { induction i as [|i IH]; intro bound.
    - exists le. split; [assumption |intro; apply star_refl].
    - destruct (IH ltac:(lia)) as [head [inv steps]].
      destruct (body_run head i bound inv) as [last [body [counter next]]].
      exists (advanced last i). split; [exact next |]. intro continuation.
      eapply star_trans; [apply steps | |reflexivity].
      eapply star_left; [apply step_loop | |reflexivity].
      eapply star_left; [apply step_seq | |reflexivity].
      pose proof (test_steps head (Kseq (Ssequence select_args (checksum_branch accumulate))
        (Kloop1 iteration increment continuation)) i ltac:(lia) (proj1 (proj2 (proj2 (proj2 inv))))) as test.
      rewrite (proj2 (Nat.ltb_lt i 4) bound) in test.
      eapply star_trans; [exact test | |reflexivity].
      eapply star_left; [apply step_skip_seq | |reflexivity].
      eapply star_trans; [apply body | |reflexivity].
      eapply star_left; [apply step_skip_or_continue_loop1; now left | |reflexivity].
      eapply star_trans; [apply (increment_run _ _ bound counter) | |reflexivity].
      apply star_one. apply step_skip_loop2. }
  destruct (reach 4 ltac:(lia)) as [last [inv steps]].
  exists last. split; [assumption |]. intro continuation.
  eapply star_trans; [apply steps | |reflexivity].
  eapply star_left; [apply step_loop | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply (test_steps last _ 4 ltac:(lia) (proj1 (proj2 (proj2 (proj2 inv))))) | |reflexivity].
  eapply star_left; [apply step_break_seq | |reflexivity].
  apply star_one. apply step_break_loop1.
Qed.

Lemma checksum_execution k : n <= 4 ->
  star (step2 main) ge (Callstate (Internal f) [backing; descriptor; octet n; Vlong (word n)] k m) E0
    (Returnstate (octet (reference_checksum inp)) (call_cont k) m (rettype_of_type byte_type) cp).
Proof.
  intro valid.
  set (le := PTree.set 45%positive (Vlong (word 0)) (seeded initial n)).
  assert (start : invariant le 0).
  { unfold invariant, le, seeded, initial, checksum_initial.
    repeat split; lookup. apply xor_small; lia. }
  destruct (four_iterations le start) as [last [[_ [_ [_ [_ [acc small]]]]] loop]].
  eapply star_left; [apply step_internal_function; apply checksum_entry | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply (seed_run initial n ltac:(lia) eq_refl) | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_left; [apply step_set; apply eval_Econst_long | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  eapply star_trans; [apply loop | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  apply (finish_steps _ _ _ small). unfold tested. lookup.
Qed.
End Execution.

Section Packet.
Context (p : Clight.program) (cp : compartment) (b s : block) (off : ptrofs)
  (h m : mem) (arena capacity : N) (inp : PacketInput) (before : nat -> nat) (k : cont).
Let ge := globalenv p.
Let backing := Vptr b (Ptrofs.repr (Z.of_N arena)).
Let descriptor := Vptr s off.
Let start := R.start arena (pi_destination inp).

Theorem checksum_loop :
  Archi.ptr64 = true -> reader_definition p cp -> implements_loop ge cp ->
  (arena + capacity <= 2 ^ 36)%N -> @R.initialized (bank b cp) h arena capacity inp before ->
  s <> b -> descriptor_stores cp s off (pi_packet inp) h m ->
  framing_ok inp = true -> evaluate_length extracted_length inp = true ->
  pi_pkt_len inp <= List.length (pi_packet_bytes inp) ->
  (forall pkt, R.contents pkt (pi_pkt_len inp) (packet_byte inp) ->
    R.decode (FirstSlice.HoldFast_HoldFast_FirstSlice.holdfast_d53_ComputePacketChecksum
      pkt (R.C.read_byte pkt 1) (R.C.payload_length pkt)) = evaluate_checksum extracted_checksum inp) /\
  exists cleared,
    stores b cp m start (fun _ => 0) 8 = Some cleared /\
    star (step2 (comp_of_main p)) ge
      (Callstate (Internal (checksum_function cp checksum_body_code))
        [backing; descriptor; octet (pi_raw_len inp); Vlong (word (pi_raw_len inp))] k cleared) E0
      (Returnstate (octet (evaluate_checksum extracted_checksum inp)) (call_cont k)
        cleared (rettype_of_type byte_type) cp).
Proof.
  intros wide linked laws bound entry apart written framed_input valid present.
  split.
  { intros pkt contents. rewrite R.C.checksum_helper_matches_prefix, binding_checksum_matches_reference.
    exact (R.checksum_value pkt inp contents (proj1 (proj2 (authored_length_guards_payload_extents inp valid)))
      4 ltac:(lia)). }
  pose proof (descriptor_frame _ _ _ _ _ _ _ _ _ _ written apart entry) as ready.
  destruct (scrub_extent b cp _ _ _ _ _ ready) as [_ scrub].
  rewrite (proj1 (R.write_extents extracted_model inp before binding_erasure_canonical)),
    framed_input in scrub.
  destruct (store_prefix b cp m start (fun _ => 0) 8 scrub) as [stored _].
  eexists. split; [exact stored |].
  rewrite binding_checksum_matches_reference.
  apply (checksum_execution _ _ _ _ laws).
  - intros le i cont inside inputs.
    destruct (checksum_caller p cp checksum_body_code accumulate b s off h m arena capacity inp before i le cont
      wide linked (branch_laws _ _ laws) bound entry apart written framed_input valid present inside inputs)
      as [same [writes [_ branch]]].
    fold start in writes. rewrite stored in writes. injection writes as <-. exact branch.
  - intros i _ selected.
    exact (proj2 (proj2 (proj2 (proj2 entry)) _ (proj2 (checksum_addition _ _ valid selected)))).
  - exact (proj1 (authored_length_guards_payload_extents inp valid)).
Qed.
End Packet.
