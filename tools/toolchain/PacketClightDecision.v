(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String Bool.Bool.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Require Import packet_authored_core packet_resources PacketAuthoredBinding PacketClight PacketClightMemory
  PacketClightRead PacketClightLink PacketClightCaller PacketClightLoop.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Reconstruct the [validator fragment](PacketDecision.ml). Start after
   the length guard. The two continuations remain arbitrary statements. *)
Definition widen_length :=
  Ssequence (move_to 409%positive "__vos_typed_94_44" 78%positive byte_type)
    (Sset 74%positive (Ecast (Etempvar 409%positive byte_type) ulong)).
Definition checksum_arguments :=
  Ssequence (move_to 454%positive "__vos_typed_94_95" 43%positive byte_pointer)
    (Ssequence (move_to 455%positive "__vos_typed_94_96" 64%positive span_type)
      (Ssequence (move_to 456%positive "__vos_typed_94_97" 78%positive byte_type)
                 (move_to 457%positive "__vos_typed_94_98" 74%positive ulong))).
Definition checksum_site_code :=
  Scall (Some 128%positive)
    (Evar 81%positive (Tfunction [byte_pointer; span_type; byte_type; ulong] byte_type cc_default))
    [Etempvar 454%positive byte_pointer; Etempvar 455%positive span_type;
     Etempvar 456%positive byte_type; Etempvar 457%positive ulong].
Definition receive_checksum :=
  Ssequence (move_to 458%positive "__vos_typed_94_99" 128%positive byte_type)
    (Sset 85%positive (Ecast (Etempvar 458%positive byte_type) byte_type)).
Definition invoke_checksum := Ssequence (Ssequence checksum_arguments checksum_site_code) receive_checksum.
Definition comparison_args :=
  Ssequence (move_to 459%positive "__vos_typed_94_100" 85%positive byte_type)
            (move_to 460%positive "__vos_typed_94_101" 83%positive byte_type).
Definition mismatch := Ebinop One (Etempvar 459%positive byte_type)
    (Etempvar 460%positive byte_type) type_int32s.
Definition decision reject tail :=
  Ssequence invoke_checksum (Ssequence
    (Ssequence comparison_args (Sifthenelse mismatch reject Sskip)) tail).

Definition decision_moves :=
  [(typed_builtin "__vos_typed_94_44" Move32, Move32);
   (typed_builtin "__vos_typed_94_95" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_94_96" MoveCap, MoveCap);
   (typed_builtin "__vos_typed_94_97" Move32, Move32);
   (typed_builtin "__vos_typed_94_98" Move64, Move64);
   (typed_builtin "__vos_typed_94_99" Move32, Move32);
   (typed_builtin "__vos_typed_94_100" Move32, Move32);
   (typed_builtin "__vos_typed_94_101" Move32, Move32)].

Definition implements_decision (ge : genv) cp :=
  forall name sg kind m args v,
    In (EF_builtin name sg, kind) ((packet_operations ++ loop_moves) ++ decision_moves)%list ->
    interpret cp m kind args = Some v ->
    external_functions_sem name sg ge cp args m E0 v m.

Theorem decision_operation_types ef kind cp m args v :
  In (ef, kind) ((packet_operations ++ loop_moves) ++ decision_moves)%list ->
  interpret cp m kind args = Some v ->
  Val.has_argtype_list args (sig_args (ef_sig ef)) /\ Val.has_rettype v (sig_res (ef_sig ef)).
Proof.
  intros found ran. apply in_app_or in found as [old|new].
  - exact (loop_operation_types _ _ _ _ _ _ old ran).
  - cbn [decision_moves In] in new.
    repeat destruct new as [same|new]; try contradiction; injection same as <- <-.
    all: first [exact (operation_types pass_backing MoveCap cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
               |exact (operation_types pass_byte Move32 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
               |exact (operation_types pass_index Move64 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)].
Qed.

Definition checksum_definition (p : Clight.program) cp :=
  exists prefix suffix,
    Ctypes.prog_defs p = (prefix ++ (81%positive, Gfun (Internal
      (checksum_function cp checksum_body_code))) :: suffix)%list /\
    ~ In 81%positive (List.map fst suffix).

Theorem checksum_symbol (p : Clight.program) cp :
  checksum_definition p cp ->
  exists target,
    Genv.find_symbol (globalenv p) 81%positive = Some target /\
    Genv.find_def (globalenv p) target = Some (Gfun (Internal (checksum_function cp checksum_body_code))).
Proof.
  intros [prefix [suffix [defs last]]].
  apply (proj1 (Genv.find_def_symbol p 81%positive (Gfun (Internal (checksum_function cp checksum_body_code))))).
  eapply (prog_defmap_unique p prefix _ _ suffix); assumption.
Qed.

Lemma checksum_octet inp :
  pi_raw_len inp <= 4 -> (forall i, i < pi_pkt_len inp -> packet_byte inp i < 256) ->
  4 + pi_raw_len inp <= pi_pkt_len inp -> reference_checksum inp < 256.
Proof.
  intros small bytes fits. change (R.checksum inp 4 < 256).
  assert (bounded : forall i, R.checksum inp i < 256).
  { induction i as [|i IH]; cbn [R.checksum].
    - apply xor_small; lia.
    - destruct (i <? pi_raw_len inp) eqn:active; [|assumption].
      apply Nat.ltb_lt in active. apply xor_small; [assumption |apply bytes; lia]. }
  apply bounded.
Qed.

Lemma equal_bytes a b : a < 256 -> b < 256 ->
  Int.eq (Int.repr (Z.of_nat a)) (Int.repr (Z.of_nat b)) = (a =? b).
Proof.
  intros sa sb. unfold Int.eq.
  rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295%Z; lia).
  destruct Coqlib.zeq; symmetry; [apply Nat.eqb_eq |apply Nat.eqb_neq]; lia.
Qed.

Lemma decision_step main ge f le k m reject a b :
  a < 256 -> b < 256 ->
  PTree.get 459%positive le = Some (octet a) ->
  PTree.get 460%positive le = Some (octet b) ->
  step2 main ge (State f (Sifthenelse mismatch reject Sskip) k empty_env le m) E0
    (State f (if negb (a =? b) then reject else Sskip) k empty_env le m).
Proof.
  intros sa sb actual expected.
  eapply step_ifthenelse with (v1 := Val.of_bool (negb (a =? b))).
  - eapply eval_Ebinop with (v1 := octet a) (v2 := octet b).
    + now apply eval_Etempvar.
    + now apply eval_Etempvar.
    + rewrite <- (equal_bytes _ _ sa sb). cbn. unfold sem_binarith, sem_cast. cbn.
      destruct Archi.ptr64; reflexivity.
  - destruct (a =? b); reflexivity.
Qed.

Definition passed le backing descriptor n :=
  PTree.set 457%positive (Vlong (word n)) (PTree.set 456%positive (octet n)
    (PTree.set 455%positive descriptor (PTree.set 454%positive backing le))).
Definition compared le a b :=
  PTree.set 460%positive (octet b) (PTree.set 459%positive (octet a)
    (PTree.set 85%positive (octet a) (PTree.set 458%positive (octet a)
      (PTree.set 128%positive (octet a) le)))).

Ltac reg := repeat rewrite PTree.gso by discriminate; first [apply PTree.gss |assumption].

Section Invoke.
Context (p : Clight.program) (f : function).
Let cp := comp_of f.
Let ge := globalenv p.
Let main := comp_of_main p.
Context (laws : implements_decision ge cp) (m : mem).

Local Definition exec code le last :=
  forall k, star (step2 main) ge (State f code k empty_env le m) E0 (State f Sskip k empty_env last m).

Lemma sequence_exec a b le mid last :
  exec a le mid -> exec b mid last -> exec (Ssequence a b) le last.
Proof.
  intros left right k.
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply left | |reflexivity].
  eapply star_left; [apply step_skip_seq |apply right |reflexivity].
Qed.

Lemma pass_value le dst name src t kind v :
  In (op name [t] t, kind) decision_moves ->
  PTree.get src le = Some v ->
  sem_cast v t t m = Some v ->
  interpret cp m kind [v] = Some v ->
  exec (move_to dst name src t) le (PTree.set dst v le).
Proof.
  intros found arg cast ran k.
  apply star_one. eapply step_builtin with (optid := Some dst) (vres := v).
  - eapply eval_Econs; [apply eval_Etempvar; exact arg |exact cast |apply eval_Enil].
  - assert (dispatch : external_call (op name [t] t) =
        external_functions_sem name (signature_of_type [t] t cc_default)).
    { cbn [decision_moves In] in found.
      repeat destruct found as [same|found]; try contradiction;
        unfold op, typed_builtin in same; injection same as <- _ _; reflexivity. }
    rewrite dispatch. eapply laws; [apply in_or_app; right; exact found |exact ran].
  - reflexivity.
Qed.

Lemma cast_byte n : n < 256 -> sem_cast (octet n) byte_type byte_type m = Some (octet n).
Proof.
  intro small. change (Some (Vint (Int.zero_ext 8 (Int.repr (Z.of_nat n)))) = Some (octet n)).
  now rewrite byte_cast by assumption.
Qed.

Lemma pass_octet le dst name src n :
  In (op name [byte_type] byte_type, Move32) decision_moves ->
  PTree.get src le = Some (octet n) -> n < 256 ->
  exec (move_to dst name src byte_type) le (PTree.set dst (octet n) le).
Proof.
  intros found arg small. eapply pass_value; [exact found |exact arg |now apply cast_byte |].
  unfold octet. cbn [interpret]. destruct Int.eq_dec as [|wrong]; [reflexivity |].
  exfalso. apply wrong. symmetry. now apply byte_cast.
Qed.

Ltac move_token := cbn [decision_moves In]; tauto.

Definition widened_inputs le n :=
  PTree.set 74%positive (Vlong (word n)) (PTree.set 409%positive (octet n) le).

Theorem guard_arguments le n :
  PTree.get 78%positive le = Some (octet n) -> n < 256 ->
  exec widen_length le (widened_inputs le n) /\
  PTree.get 74%positive (widened_inputs le n) = Some (Vlong (word n)) /\
  (forall id, In id [43%positive; 64%positive; 78%positive; 83%positive] ->
     PTree.get id (widened_inputs le n) = PTree.get id le).
Proof.
  intros raw small. unfold widened_inputs. split.
  - eapply sequence_exec.
    + eapply pass_octet with (n := n); [move_token |exact raw |assumption].
    + intro k. apply star_one. apply step_set.
      destruct (eval_widen "(unsigned long long) $__vos_typed_94_44_result"
        ("$__vos_typed_94_44_result", 409%positive) n eq_refl eq_refl ltac:(lia)) as [_ [_ evaluates]].
      apply evaluates. apply PTree.gss.
  - split; [apply PTree.gss |]. intros id [<-|[<-|[<-|[<-|[]]]]];
      now rewrite !PTree.gso by discriminate.
Qed.

Lemma pass_arguments le b base s off n :
  PTree.get 43%positive le = Some (Vptr b base) ->
  PTree.get 64%positive le = Some (Vptr s off) ->
  PTree.get 78%positive le = Some (octet n) ->
  PTree.get 74%positive le = Some (Vlong (word n)) -> n <= 4 ->
  exec checksum_arguments le (passed le (Vptr b base) (Vptr s off) n).
Proof.
  intros backing descriptor raw len small. unfold passed, checksum_arguments.
  eapply sequence_exec.
  - eapply pass_value with (kind := MoveCap); [move_token |exact backing |reflexivity |reflexivity].
  - eapply sequence_exec.
    + eapply pass_value with (kind := MoveCap); [move_token |rewrite PTree.gso by discriminate; exact descriptor
        |reflexivity |reflexivity].
    + eapply sequence_exec.
      * eapply pass_octet with (n := n); [move_token |reg |lia].
      * eapply pass_value with (kind := Move64); [move_token |reg | |reflexivity].
        cbn. unfold sem_cast. cbn. destruct Archi.ptr64; reflexivity.
Qed.

Definition moved le a := PTree.set 85%positive (octet a) (PTree.set 458%positive (octet a)
  (PTree.set 128%positive (octet a) le)).
Lemma compare_steps le a b :
  a < 256 -> b < 256 -> PTree.get 83%positive le = Some (octet b) ->
  exec receive_checksum (PTree.set 128%positive (octet a) le) (moved le a) /\
  exec comparison_args (moved le a) (compared le a b).
Proof.
  intros sa sb expected. unfold moved, compared, receive_checksum, comparison_args.
  split; eapply sequence_exec.
  - eapply pass_octet with (n := a); [move_token |reg |assumption].
  - intro k. apply star_one. apply step_set.
    eapply eval_Ecast; [apply eval_Etempvar; apply PTree.gss |now apply cast_byte].
  - eapply pass_octet with (n := a); [move_token |reg |assumption].
  - eapply pass_octet with (n := b); [move_token |reg |assumption].
Qed.

Lemma invoke_steps le b base s off n a :
  checksum_definition p cp -> n <= 4 ->
  (forall k, star (step2 main) ge
    (Callstate (Internal (checksum_function cp checksum_body_code))
      [Vptr b base; Vptr s off; octet n; Vlong (word n)] k m) E0
    (Returnstate (octet a) (call_cont k) m (rettype_of_type byte_type) cp)) ->
  exec checksum_site_code (passed le (Vptr b base) (Vptr s off) n)
    (PTree.set 128%positive (octet a) (passed le (Vptr b base) (Vptr s off) n)).
Proof.
  intros linked small loop k.
  destruct (checksum_symbol _ _ linked) as [target [symbol definition]].
  assert (found : Genv.find_funct ge (Vptr target Ptrofs.zero) =
       Some (Internal (checksum_function cp checksum_body_code))).
  { unfold Genv.find_funct, Genv.find_funct_ptr, ge. rewrite definition.
    destruct Ptrofs.eq_dec; [reflexivity |contradiction]. }
  assert (intra : Genv.type_of_call cp cp <> Genv.CrossCompartmentCall).
  { rewrite Genv.type_of_call_same_cp. discriminate. }
  specialize (loop (Kcall (Some 128%positive) f empty_env (passed le (Vptr b base) (Vptr s off) n) k)).
  eapply star_left with (t1 := E0) (t2 := E0); [|eapply star_trans; [exact loop | |reflexivity] |reflexivity].
  - eapply step_call with (vf := Vptr target Ptrofs.zero).
    + reflexivity.
    + eapply eval_Elvalue; [apply eval_Evar_global; [reflexivity |exact symbol |] |apply deref_loc_reference; reflexivity].
      unfold Genv.allowed_addrof, Genv.allowed_addrof_b, ge. now rewrite symbol, definition.
    + unfold passed. eapply eval_Econs; [apply eval_Etempvar; reg |reflexivity |].
      eapply eval_Econs; [apply eval_Etempvar; reg |reflexivity |].
      eapply eval_Econs; [apply eval_Etempvar; reg |apply cast_byte; lia |].
      eapply eval_Econs; [apply eval_Etempvar; reg | |apply eval_Enil].
      cbn. unfold sem_cast. cbn. destruct Archi.ptr64; reflexivity.
    + exact found.
    + reflexivity.
    + left. rewrite (Genv.find_funct_find_comp_in_genv _ _ found). change (flowsto cp cp). auto with comps.
    + contradiction.
    + apply call_trace_intra. exact intra.
    + change (comp_of (Internal (checksum_function cp checksum_body_code))) with cp.
      fold cp. destruct cp_eq_dec; congruence.
  - apply star_one. eapply step_returnstate with (optid := Some 128%positive).
    + contradiction.
    + apply return_trace_intra. exact intra.
    + fold cp. destruct cp_eq_dec; congruence.
Qed.
End Invoke.

Section Validator.
Context (p : Clight.program) (f : function) (b s : block) (off : ptrofs)
  (h m : mem) (arena capacity : N) (inp : PacketInput) (before : nat -> nat)
  (le : temp_env) (k : cont) (reject tail : statement).
Let cp := comp_of f.
Let ge := globalenv p.
Let backing := Vptr b (Ptrofs.repr (Z.of_N arena)).
Let descriptor := Vptr s off.
Let n := pi_raw_len inp.
Let expected := pi_expected_checksum inp.
Let actual := reference_checksum inp.
Let args := passed le backing descriptor n.
Let last := compared args actual expected.

(* The [loop theorem](PacketClightLoop.v#checksum_loop) starts in a Callstate.
   Here no input value is assumed in any of the seven fresh temporaries
   or the call result. The source exit and Clight branch use the same bit. *)
Theorem checksum_decision :
  Archi.ptr64 = true -> reader_definition p cp -> checksum_definition p cp ->
  implements_decision ge cp ->
  (arena + capacity <= 2 ^ 36)%N -> @R.initialized (bank b cp) h arena capacity inp before ->
  s <> b -> descriptor_stores cp s off (pi_packet inp) h m ->
  framing_ok inp = true -> header_ok inp = true -> evaluate_length extracted_length inp = true ->
  pi_pkt_len inp <= List.length (pi_packet_bytes inp) ->
  PTree.get 43%positive le = Some backing ->
  PTree.get 64%positive le = Some descriptor ->
  PTree.get 78%positive le = Some (octet n) ->
  PTree.get 74%positive le = Some (Vlong (word n)) ->
  PTree.get 83%positive le = Some (octet expected) ->
  exists cleared (rejected : bool),
    stores b cp m (R.start arena (pi_destination inp)) (fun _ => 0) 8 = Some cleared /\
    es_exited (eval_authored_core extracted_model inp) =
      Some (if rejected then ExitChecksumRejected else ExitAccepted n) /\
    PTree.get 85%positive last = Some (octet (evaluate_checksum extracted_checksum inp)) /\
    star (step2 (comp_of_main p)) ge (State f (decision reject tail) k empty_env le cleared) E0
      (State f (if rejected then reject else Sskip) (Kseq tail k) empty_env last cleared).
Proof.
  intros wide reader_link checksum_link laws bound entry apart written framed header valid present
    ptr pkt raw len want.
  assert (loop_laws : implements_loop ge cp).
  { intros name sg kind memory values v found ran.
    eapply laws; [apply in_or_app; left; exact found |exact ran]. }
  pose proof (fun continuation => proj2 (checksum_loop p cp b s off h m arena capacity inp before
    continuation wide reader_link loop_laws bound entry apart written framed valid present)) as loops.
  destruct (loops k) as [cleared [stored _]].
  exists cleared, (negb (checksum_ok inp)). split; [exact stored |]. split.
  { rewrite binding_matches_five_exits. unfold classifier_exit.
    rewrite framed, header, <- binding_length_matches_reference, valid. reflexivity. }
  split.
  { rewrite binding_checksum_matches_reference. unfold last, compared. reg. }
  destruct (authored_length_guards_payload_extents inp valid) as [small [fits _]].
  change (n <= 4) in small. change (4 + n <= pi_pkt_len inp) in fits.
  assert (bytes : forall i, i < pi_pkt_len inp -> packet_byte inp i < 256).
  { intros i inside. exact (proj2 (proj2 (proj2 (proj2 entry)) _ inside)). }
  assert (sa : actual < 256) by (apply checksum_octet; assumption).
  assert (sb : expected < 256) by (apply bytes; lia).
  assert (call : exec p f cleared checksum_site_code args (PTree.set 128%positive (octet actual) args)).
  { apply invoke_steps; [exact checksum_link |exact small |].
    intro continuation. destruct (loops continuation) as [other [same run]].
    rewrite stored in same. injection same as <-. now rewrite binding_checksum_matches_reference in run. }
  destruct (compare_steps p f laws cleared args actual expected sa sb ltac:(unfold args, passed; reg))
    as [receive compare].
  assert (invoke : exec p f cleared invoke_checksum le (moved args actual)).
  { eapply sequence_exec; [|exact receive]. eapply sequence_exec; [|exact call].
    apply pass_arguments; assumption. }
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply invoke | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply compare | |reflexivity].
  eapply star_left; [apply step_skip_seq | |reflexivity].
  apply star_one. apply (decision_step _ _ _ _ _ _ _ actual expected sa sb); unfold compared; reg.
Qed.

(* At entry to the rejection block the [erased validator](PacketClightMemory.v#packet_memory)
   has no further arena writes to model. Identify its final bank with the
   exact memory used by the checksum call. The result stores and return
   in the Clight rejection block still require their own execution proof. *)
Theorem checksum_rejection dst pkt :
  Archi.ptr64 = true -> reader_definition p cp -> checksum_definition p cp ->
  implements_decision ge cp ->
  (arena + capacity <= 2 ^ 36)%N -> @R.initialized (bank b cp) h arena capacity inp before ->
  s <> b -> descriptor_stores cp s off (pi_packet inp) h m ->
  framing_ok inp = true -> header_ok inp = true -> evaluate_length extracted_length inp = true ->
  pi_pkt_len inp <= List.length (pi_packet_bytes inp) ->
  PTree.get 43%positive le = Some backing ->
  PTree.get 64%positive le = Some descriptor ->
  PTree.get 78%positive le = Some (octet n) ->
  PTree.get 74%positive le = Some (Vlong (word n)) ->
  PTree.get 83%positive le = Some (octet expected) ->
  R.represents dst pkt inp before -> checksum_ok inp = false ->
  let base := R.start arena (pi_destination inp) in
  exists cleared post,
    stores b cp m base (fun _ => 0) 8 = Some cleared /\
    star (step2 (comp_of_main p)) ge (State f (decision reject tail) k empty_env le cleared) E0
      (State f reject (Kseq tail k) empty_env last cleared) /\
    erased_run dst pkt = Some (inl
      (FirstSlice.HoldFast_HoldFast_FirstSlice.holdfast_d4_ValidationError_ChecksumRejected tt), post) /\
    @R.backed (bank b cp) cleared arena capacity (pi_destination inp) post /\
    @R.backed (bank b cp) cleared arena capacity (pi_packet inp) pkt /\
    @R.reuse (bank b cp) cleared arena inp R.Caller.restored /\
    framed b m cleared base 8 /\
    (forall i, i < pi_dst_len inp ->
       Mem.load Mint8unsigned cleared b (Z.of_N (R.at_offset base i)) cp =
         Some (octet (if i <? 8 then 0 else before i))) /\
    (forall i, i < pi_pkt_len inp ->
       Mem.load Mint8unsigned cleared b (Z.of_N (R.at_offset (R.start arena (pi_packet inp)) i)) cp =
         Some (octet (packet_byte inp i))).
Proof.
  intros wide reader_link checksum_link laws bound entry apart written fits header valid present
    ptr packet raw len want rep mismatch base.
  destruct (checksum_decision wide reader_link checksum_link laws bound entry apart written
    fits header valid present ptr packet raw len want) as (cleared & rejected & stores_ok & exit & _ & steps).
  assert (outcome : classifier_exit inp = ExitChecksumRejected).
  { unfold classifier_exit. rewrite fits, header, <- binding_length_matches_reference, valid, mismatch. reflexivity. }
  rewrite binding_matches_five_exits, outcome in exit. destruct rejected; [|discriminate].
  pose proof (descriptor_frame _ _ _ _ _ _ _ _ _ _ written apart entry) as ready.
  destruct (packet_memory b cp m arena capacity inp before dst pkt bound ready rep)
    as (scrubbed & after & result & post & scrub & copy & frame & run & verdict & kept &
        dst_bytes & _ & pkt_bytes & reuse).
  destruct (R.write_extents extracted_model inp before binding_erasure_canonical)
    as [extent [_ [_ bytes]]].
  rewrite fits in extent. rewrite extent in scrub, frame, bytes.
  rewrite stores_ok in scrub. injection scrub as <-.
  pose proof (proj2 (binding_protocol_error_scrubs_work_area inp ltac:(rewrite outcome; reflexivity))) as no_copy.
  unfold R.copy_count in copy, bytes. rewrite no_copy in copy, bytes. injection copy as <-.
  rewrite outcome in verdict.
  destruct result as [[[] | [[] | [[] | []]]] | [count view]]; try discriminate.
  exists cleared, post. split; [exact stores_ok |]. split; [exact steps |]. split; [exact run |].
  split; [exact dst_bytes |]. split; [exact pkt_bytes |]. split; [exact reuse |]. split; [exact frame |].
  destruct kept as [destination [_ [input _]]]. split.
  - intros i inside. apply read_exact.
    transitivity (Some (destination_byte_after_execution (eval_authored_core extracted_model inp) inp before i)).
    + exact (proj2 (destination i inside)).
    + rewrite bytes. reflexivity.
  - intros i inside. apply read_exact. exact (input i inside).
Qed.
End Validator.
