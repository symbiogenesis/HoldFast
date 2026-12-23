(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String Bool.Bool.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Require Import packet_authored_core packet_resources PacketAuthoredBinding PacketClight PacketClightMemory
  PacketClightRead PacketClightLink PacketClightCaller PacketClightLoop PacketClightDecision PacketClightGuards.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Each [observed read](PacketHeader.ml) has its own three typed moves,
   call result and destination. The four calls use literal indices. *)
Record site := Site {
  src_move : string; pkt_move : string; byte_move : string;
  src_id : ident; pkt_id : ident; byte_id : ident; result_id : ident; dst_id : ident
}.
Definition magic_site := Site "__vos_typed_94_32" "__vos_typed_94_33" "__vos_typed_94_34"
  397%positive 398%positive 399%positive 123%positive 82%positive.
Definition length_site := Site "__vos_typed_94_35" "__vos_typed_94_36" "__vos_typed_94_37"
  400%positive 401%positive 402%positive 124%positive 78%positive.
Definition expected_site := Site "__vos_typed_94_38" "__vos_typed_94_39" "__vos_typed_94_40"
  403%positive 404%positive 405%positive 125%positive 83%positive.
Definition flags_site := Site "__vos_typed_94_41" "__vos_typed_94_42" "__vos_typed_94_43"
  406%positive 407%positive 408%positive 126%positive 84%positive.
Definition sites := [magic_site; length_site; expected_site; flags_site].
Definition moves r :=
  [(typed_builtin (src_move r) MoveCap, MoveCap);
   (typed_builtin (pkt_move r) MoveCap, MoveCap);
   (typed_builtin (byte_move r) Move32, Move32)].
Definition header_moves := flat_map moves sites.
Definition header_call r i :=
  Scall (Some (result_id r))
    (Evar 50%positive (Tfunction [byte_pointer; span_type; ulong] byte_type cc_default))
    [Etempvar (src_id r) byte_pointer; Etempvar (pkt_id r) span_type; Econst_long (word i) ulong].
Definition header_read r i :=
  Ssequence (Ssequence (Ssequence
    (move_to (src_id r) (src_move r) 43%positive byte_pointer)
    (move_to (pkt_id r) (pkt_move r) 64%positive span_type)) (header_call r i))
    (Ssequence (move_to (byte_id r) (byte_move r) (result_id r) byte_type)
      (Sset (dst_id r) (Ecast (Etempvar (byte_id r) byte_type) byte_type))).
Definition header_code tail :=
  Ssequence (header_read magic_site 0) (Ssequence (header_read length_site 1)
    (Ssequence (header_read expected_site 2) (Ssequence (header_read flags_site 3) tail))).

Definition implements_header (ge : genv) cp :=
  forall name sg kind m args v,
    In (EF_builtin name sg, kind) header_moves ->
    interpret cp m kind args = Some v ->
    external_functions_sem name sg ge cp args m E0 v m.

Theorem header_operation_types ef kind cp m args v :
  In (ef, kind) header_moves -> interpret cp m kind args = Some v ->
  Val.has_argtype_list args (sig_args (ef_sig ef)) /\ Val.has_rettype v (sig_res (ef_sig ef)).
Proof.
  intros found ran. apply in_flat_map in found as [r [_ found]].
  cbn [moves In] in found.
  repeat destruct found as [same|found]; try contradiction; injection same as <- <-.
  all: first [exact (operation_types pass_backing MoveCap cp m args v ltac:(cbn [packet_operations In]; tauto) ran)
             |exact (operation_types pass_byte Move32 cp m args v ltac:(cbn [packet_operations In]; tauto) ran)].
Qed.

(* Reuse the [reader semantics](PacketClightRead.v#read_operations) before
   testing the header or length. Only framing must have succeeded. *)
Definition reads_byte ge cp m backing descriptor i n :=
  exists last, run ge cp m read_code (initial backing descriptor (Vlong (word i))) last /\
    PTree.get 206%positive last = Some (octet n) /\ n < 256.

Section Header.
Context (p : Clight.program) (f : function) (b s : block) (off : ptrofs)
  (arena : N) (inp : PacketInput).
Let cp := comp_of f.
Let ge := globalenv p.
Let main := comp_of_main p.
Let backing := Vptr b (Ptrofs.repr (Z.of_N arena)).
Let descriptor := Vptr s off.
Let start := R.start arena (pi_destination inp).
Let base := N.to_nat (Layout.cursor (pi_packet inp)).

Theorem header_memory h m capacity before :
  Archi.ptr64 = true -> (arena + capacity <= 2 ^ 36)%N ->
  @R.initialized (bank b cp) h arena capacity inp before ->
  s <> b -> descriptor_stores cp s off (pi_packet inp) h m ->
  framing_ok inp = true ->
  exists cleared, stores b cp m start (fun _ => 0) 8 = Some cleared /\
    forall i, i < 4 -> reads_byte ge cp cleared backing descriptor i (packet_byte inp i).
Proof.
  intros wide bound entry other written ok.
  pose proof (descriptor_frame _ _ _ _ _ _ _ _ _ _ written other entry) as initialized.
  pose proof (descriptor_cursor _ _ _ _ _ _ written) as cursor.
  destruct (R.arena_preservation extracted_model _ _ _ _ _ binding_erasure_canonical initialized)
    as [_ [_ [_ [apart _]]]].
  destruct (scrub_extent b cp _ _ _ _ _ initialized) as [fits ready].
  rewrite (proj1 (R.write_extents extracted_model inp before binding_erasure_canonical)), ok in fits, ready.
  destruct (store_prefix b cp m start (fun _ => 0) 8 ready) as [stored [frame _]].
  destruct (@R.prefix_law (bank b cp) m start (fun _ => 0) 8 ready) as [_ [outside _]].
  set (cleared := @R.prefix (bank b cp) m start (fun _ => 0) 8) in *.
  exists cleared. split; [exact stored |]. intros i small.
  assert (inside : i < pi_pkt_len inp).
  { unfold framing_ok in ok. rewrite !andb_true_iff, !Nat.leb_le in ok. lia. }
  destruct initialized as [_ [layout [_ packet]]].
  destruct (Layout.represented_backing_byte arena capacity (pi_packet inp) (N.of_nat i)
    layout bound ltac:(unfold pi_pkt_len in inside; lia)) as [same [_ limit]].
  assert (range : (arena + N.of_nat (base + i) < 2 ^ 36)%N) by (unfold base; lia).
  destruct (byte_pointer_offset _ _ _ b wide range) as [pointer exact].
  destruct (read_operations ge cp cleared b (Ptrofs.repr (Z.of_N arena)) s off
    base i (Int.repr (Z.of_nat (packet_byte inp i)))) as [last [steps result]].
  - unfold represented. change Int64.max_unsigned with 18446744073709551615%Z. lia.
  - unfold represented. change Int64.max_unsigned with 18446744073709551615%Z. lia.
  - unfold Mem.loadv. rewrite frame by (left; exact other). exact cursor.
  - rewrite pointer. unfold Mem.loadv. rewrite exact.
    replace (Z.of_N arena + Z.of_nat (base + i))%Z with
      (Z.of_N (R.at_offset (R.start arena (pi_packet inp)) i)) by (unfold R.at_offset, R.start, base; lia).
    apply read_exact.
    change (@R.load (bank b cp) cleared (R.at_offset (R.start arena (pi_packet inp)) i) = Some (packet_byte inp i)).
    rewrite outside; [exact (proj1 (packet i inside)) |].
    intros j hj. apply apart; assumption || lia.
  - exists last. split; [exact steps |]. split; [exact result |exact (proj2 (packet i inside))].
Qed.

Context (linked : reader_definition p cp) (decision_laws : implements_decision ge cp)
  (laws : implements_header ge cp).

Section Reads.
Context (cleared : mem).

Local Definition executes_header code le last :=
  forall k, star (step2 main) ge (State f code k empty_env le cleared) E0 (State f Sskip k empty_env last cleared).

Lemma header_call_steps r i le n :
  PTree.get (src_id r) le = Some backing ->
  PTree.get (pkt_id r) le = Some descriptor ->
  reads_byte ge cp cleared backing descriptor i n ->
  executes_header (header_call r i) le (PTree.set (result_id r) (octet n) le).
Proof.
  intros ptr pkt [last [ran [result small]]] k.
  destruct (reader_symbol _ _ linked) as [target [symbol definition]].
  assert (found : Genv.find_funct ge (Vptr target Ptrofs.zero) = Some (Internal (reader cp))).
  { unfold Genv.find_funct, Genv.find_funct_ptr, ge. rewrite definition.
    destruct Ptrofs.eq_dec; [reflexivity |contradiction]. }
  assert (intra : Genv.type_of_call cp cp <> Genv.CrossCompartmentCall).
  { rewrite Genv.type_of_call_same_cp. discriminate. }
  eapply star_left with (t1 := E0) (t2 := E0); [| |reflexivity].
  - eapply step_call with (vf := Vptr target Ptrofs.zero) (m' := cleared).
    + reflexivity.
    + eapply eval_Elvalue; [apply eval_Evar_global; [reflexivity |exact symbol |] |apply deref_loc_reference; reflexivity].
      unfold Genv.allowed_addrof, Genv.allowed_addrof_b, ge. now rewrite symbol, definition.
    + eapply eval_Econs; [apply eval_Etempvar; exact ptr |reflexivity |].
      eapply eval_Econs; [apply eval_Etempvar; exact pkt |reflexivity |].
      eapply eval_Econs; [apply eval_Econst_long | |apply eval_Enil].
      cbn. unfold sem_cast. cbn. destruct Archi.ptr64; reflexivity.
    + exact found.
    + reflexivity.
    + left. rewrite (Genv.find_funct_find_comp_in_genv _ _ found). change (flowsto cp cp). auto with comps.
    + contradiction.
    + apply call_trace_intra. exact intra.
    + change (comp_of (Internal (reader cp))) with cp. fold cp. destruct cp_eq_dec; congruence.
  - assert (entered : function_entry2 ge (reader cp) [backing; descriptor; Vlong (word i)] cleared
      empty_env (initial backing descriptor (Vlong (word i))) cleared).
    { constructor.
      - constructor.
      - cbn. repeat constructor; cbn; intuition discriminate.
      - unfold list_disjoint. cbn. intros x y px py. intuition congruence.
      - constructor.
      - reflexivity. }
    eapply star_left; [apply step_internal_function; exact entered | |reflexivity].
    eapply star_left; [apply step_seq | |reflexivity].
    assert (ops : implements_operations ge cp).
    { intros name sg kind memory args v token done. eapply decision_laws; [|exact done].
      apply in_or_app; left. apply in_or_app; now left. }
    eapply star_trans; [eapply run_steps; [reflexivity |apply reader_operations; exact ops |exact ran] | |reflexivity].
    eapply star_left; [apply step_skip_seq | |reflexivity].
    eapply star_left with (t1 := E0) (t2 := E0); [| |reflexivity].
    + eapply step_return_1 with (v := octet n).
      * apply eval_Etempvar. exact result.
      * now apply cast_byte.
      * reflexivity.
    + apply star_one. eapply step_returnstate with (optid := Some (result_id r)).
      * contradiction.
      * apply return_trace_intra. exact intra.
      * change (comp_of (reader cp)) with cp. fold cp. destruct cp_eq_dec; congruence.
Qed.

Lemma header_move r le dst name src t kind v :
  In r sites -> In (op name [t] t, kind) (moves r) ->
  PTree.get src le = Some v -> sem_cast v t t cleared = Some v ->
  interpret cp cleared kind [v] = Some v ->
  executes_header (move_to dst name src t) le (PTree.set dst v le).
Proof.
  intros member found arg cast ran k.
  apply star_one. eapply step_builtin with (optid := Some dst) (vres := v).
  - eapply eval_Econs; [apply eval_Etempvar; exact arg |exact cast |apply eval_Enil].
  - assert (dispatch : external_call (op name [t] t) =
        external_functions_sem name (signature_of_type [t] t cc_default)).
    { cbn [sites In] in member. repeat destruct member as [<-|member]; try contradiction;
        cbn [moves In] in found;
        repeat destruct found as [same|found]; try contradiction;
        unfold op, typed_builtin in same; injection same as <- _ _; reflexivity. }
    rewrite dispatch. eapply laws with (kind := kind); [apply in_flat_map; exists r; auto |exact ran].
  - reflexivity.
Qed.

Definition read_regs r le i :=
  let v := octet (packet_byte inp i) in
  PTree.set (dst_id r) v (PTree.set (byte_id r) v (PTree.set (result_id r) v
    (PTree.set (pkt_id r) descriptor (PTree.set (src_id r) backing le)))).

Lemma header_read_steps r le i :
  In r sites ->
  PTree.get 43%positive le = Some backing ->
  PTree.get 64%positive le = Some descriptor ->
  reads_byte ge cp cleared backing descriptor i (packet_byte inp i) ->
  executes_header (header_read r i) le (read_regs r le i).
Proof.
  intros member ptr pkt read.
  assert (distinct : 64%positive <> src_id r /\ src_id r <> pkt_id r).
  { destruct member as [<-|[<-|[<-|[<-|[]]]]]; split; discriminate. }
  unfold header_read, read_regs. eapply (sequence_exec p f cleared).
  - eapply (sequence_exec p f cleared).
    + eapply (sequence_exec p f cleared).
      * eapply header_move with (kind := MoveCap); [exact member |now left |exact ptr |reflexivity |reflexivity].
      * eapply header_move with (kind := MoveCap) (v := descriptor);
          [exact member |right; now left | |reflexivity |reflexivity].
        rewrite PTree.gso by tauto. exact pkt.
    + apply header_call_steps; [rewrite PTree.gso by tauto; apply PTree.gss |apply PTree.gss |exact read].
  - destruct read as [last [_ [_ small]]]. eapply (sequence_exec p f cleared).
    + eapply header_move with (kind := Move32); [exact member |right; right; now left |apply PTree.gss
        |now apply cast_byte |].
      unfold octet. cbn [interpret]. destruct Int.eq_dec as [|wrong]; [reflexivity |].
      exfalso. apply wrong. symmetry. now apply byte_cast.
    + intro k. apply star_one. apply step_set.
      eapply eval_Ecast; [apply eval_Etempvar; apply PTree.gss |now apply cast_byte].
Qed.

End Reads.

Definition header_regs le :=
  read_regs flags_site (read_regs expected_site
    (read_regs length_site (read_regs magic_site le 0) 1) 2) 3.
Definition widened le := widened_inputs (header_regs le) (pi_raw_len inp).

Lemma continue_after cleared code le mid rest k :
  executes_header cleared code le mid ->
  star (step2 main) ge (State f (Ssequence code rest) k empty_env le cleared) E0
    (State f rest k empty_env mid cleared).
Proof.
  intro steps. eapply star_left; [apply step_seq | |reflexivity].
  eapply star_trans; [apply steps |apply star_one; apply step_skip_seq |reflexivity].
Qed.

(* This prefix also covers invalid magic, flags and lengths. Only the two
   pointers need to be supplied in the validator's temporary environment. *)
Theorem header_execution cleared le guards k :
  PTree.get 43%positive le = Some backing ->
  PTree.get 64%positive le = Some descriptor ->
  (forall i, i < 4 -> reads_byte ge cp cleared backing descriptor i (packet_byte inp i)) ->
  let after := widened le in
  star (step2 main) ge (State f (header_code (Ssequence widen_length guards)) k empty_env le cleared) E0
    (State f guards k empty_env after cleared) /\
  PTree.get 43%positive after = Some backing /\
  PTree.get 64%positive after = Some descriptor /\
  PTree.get 82%positive after = Some (octet (packet_byte inp 0)) /\
  PTree.get 78%positive after = Some (octet (pi_raw_len inp)) /\
  PTree.get 83%positive after = Some (octet (pi_expected_checksum inp)) /\
  PTree.get 84%positive after = Some (octet (packet_byte inp 3)) /\
  PTree.get 74%positive after = Some (Vlong (word (pi_raw_len inp))).
Proof.
  intros ptr pkt reads after.
  assert (raw : PTree.get 78%positive (header_regs le) = Some (octet (pi_raw_len inp))).
  { unfold header_regs, read_regs. reg. }
  destruct (reads 1 ltac:(lia)) as [_ [_ [_ small]]].
  destruct (guard_arguments p f decision_laws cleared (header_regs le) (pi_raw_len inp) raw small) as [convert _].
  split.
  - unfold header_code.
    do 4 (eapply star_trans with (t1 := E0) (t2 := E0); [apply continue_after; apply header_read_steps;
      [cbn [sites In]; tauto |try unfold read_regs; reg |try unfold read_regs; reg |apply reads; lia] | |reflexivity]).
    apply continue_after. exact convert.
  - unfold after, widened, widened_inputs, header_regs, read_regs. repeat split; reg.
Qed.

Definition copied_registers (le : temp_env) :=
  PTree.get 82%positive le = Some (octet (packet_byte inp 0)) /\
  PTree.get 78%positive le = Some (octet (packet_byte inp 1)) /\
  PTree.get 83%positive le = Some (octet (packet_byte inp 2)) /\
  PTree.get 84%positive le = Some (octet (packet_byte inp 3)) /\
  PTree.get 74%positive le = Some (Vlong (word (pi_raw_len inp))).

(* The [six intervening statements](PacketClightGuards.v#guard_execution)
   reach three distinct continuations. Only the successful one calls the
   checksum helper. Match the first rejection, or the accepted length, to
   the [authored classifier](../rocq/packet_authored_core.v#classifier_exit). *)
Theorem header_to_decision h m capacity before le d doff k bad_header bad_length reject tail :
  Archi.ptr64 = true -> checksum_definition p cp -> implements_guards ge cp ->
  (arena + capacity <= 2 ^ 36)%N -> @R.initialized (bank b cp) h arena capacity inp before ->
  s <> b -> descriptor_stores cp s off (pi_packet inp) h m ->
  d <> b -> field_read cp d doff (pi_destination inp) m Layout.LengthField ->
  (Ptrofs.unsigned off + 16 <= Ptrofs.max_unsigned)%Z ->
  (Ptrofs.unsigned doff + 16 <= Ptrofs.max_unsigned)%Z ->
  framing_ok inp = true -> pi_pkt_len inp <= List.length (pi_packet_bytes inp) ->
  PTree.get 43%positive le = Some backing ->
  PTree.get 64%positive le = Some descriptor ->
  PTree.get 61%positive le = Some (Vptr d doff) ->
  let call := decision reject tail in
  let guards := guard_code bad_header bad_length call in
  exists scrubbed last code continuation,
    stores b cp m start (fun _ => 0) 8 = Some scrubbed /\
    star (step2 main) ge
      (State f (header_code (Ssequence widen_length guards)) k empty_env le scrubbed) E0
      (State f code continuation empty_env last scrubbed) /\
    (forall id, In id [43%positive; 44%positive; 61%positive; 64%positive] ->
      PTree.get id last = PTree.get id le) /\
    match es_exited (eval_authored_core extracted_model inp) with
    | Some ExitBadMagicOrFlags =>
        code = bad_header /\ continuation = Kseq (length_code bad_length call) k
    | Some ExitLengthOutOfBounds => code = bad_length /\ continuation = Kseq call k
    | Some ExitChecksumRejected =>
        code = reject /\ continuation = Kseq tail k /\
        PTree.get 85%positive last = Some (octet (evaluate_checksum extracted_checksum inp))
    | Some (ExitAccepted count) =>
        code = Sskip /\ continuation = Kseq tail k /\ count = pi_raw_len inp /\
        copied_registers last /\
        PTree.get 85%positive last = Some (octet (evaluate_checksum extracted_checksum inp))
    | _ => False
    end.
Proof.
  intros wide checksum_link guard_laws bound entry other written separate dst_field
    pkt_bound dst_bound framed present ptr pkt dst call guards.
  destruct (header_memory h m capacity before wide bound entry other written framed)
    as [scrubbed [stored reads]].
  destruct (header_execution scrubbed le guards k ptr pkt reads)
    as (prefix & src & span & magic & raw & expected & flags & len).
  pose proof (coordinate _ _ _ _ _ _ Layout.LengthField written ltac:(discriminate)) as pkt_field.
  pose proof (length_after_scrub _ _ _ _ _ _ _ _ _ other pkt_bound pkt_field stored) as pl.
  pose proof (length_after_scrub _ _ _ _ _ _ _ _ _ separate dst_bound dst_field stored) as dl.
  assert (sizes : represented (pi_pkt_len inp) /\ represented (pi_dst_len inp)).
  { destruct entry as [[_ fits_dst] [[_ fits_pkt] _]].
    unfold represented, pi_pkt_len, pi_dst_len.
    change Int64.max_unsigned with 18446744073709551615%Z. lia. }
  assert (byte : forall i, i < 4 -> packet_byte inp i < 256).
  { intros i inside. destruct (reads i inside) as [_ [_ [_ small]]]. exact small. }
  assert (destination : PTree.get 61%positive (widened le) = Some (Vptr d doff)).
  { unfold widened, widened_inputs, header_regs, read_regs. reg. }
  destruct (guard_execution p f scrubbed guard_laws (widened le) inp s off d doff
    bad_header bad_length call k magic flags len span destination pl dl
    (proj1 sizes) (proj2 sizes) (byte 0 ltac:(lia)) (byte 3 ltac:(lia)) (byte 1 ltac:(lia)))
    as [next [keep steps]].
  assert (params : forall id, In id [43%positive; 44%positive; 61%positive; 64%positive] ->
      PTree.get id next = PTree.get id le).
  { intros id member. rewrite keep by (cbn [In] in *; tauto).
    unfold widened, widened_inputs, header_regs, read_regs.
    destruct member as [<-|[<-|[<-|[<-|[]]]]]; now rewrite !PTree.gso by discriminate. }
  exists scrubbed. destruct (header_ok inp) eqn:header.
  2: { exists next, bad_header, (Kseq (length_code bad_length call) k).
       split; [exact stored |]. split; [eapply star_trans; [exact prefix |exact steps |reflexivity] |].
       split; [exact params |]. rewrite binding_matches_five_exits. unfold classifier_exit. rewrite framed, header. split; reflexivity. }
  destruct (evaluate_length extracted_length inp) eqn:valid.
  2: { exists next, bad_length, (Kseq call k).
       split; [exact stored |]. split; [eapply star_trans; [exact prefix |exact steps |reflexivity] |].
       split; [exact params |]. rewrite binding_matches_five_exits. unfold classifier_exit.
       rewrite framed, header, <- binding_length_matches_reference, valid. split; reflexivity. }
  destruct (checksum_decision p f b s off h m arena capacity inp before next k reject tail
    wide linked checksum_link decision_laws bound entry other written framed header valid present)
    as (other_memory & rejected & same & verdict & value & run).
  1-5: rewrite keep by (cbn [In]; tauto); assumption.
  fold start cp in same. rewrite stored in same. injection same as <-.
  eexists. exists (if rejected then reject else Sskip), (Kseq tail k).
  split; [exact stored |]. split.
  - eapply star_trans; [exact prefix | |reflexivity]. eapply star_trans; [exact steps |exact run |reflexivity].
  - split.
    2: { rewrite verdict. destruct rejected; [repeat split; assumption|].
         split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [|exact value].
         unfold copied_registers, compared, passed. repeat split;
           rewrite !PTree.gso by discriminate; rewrite keep by (cbn [In]; tauto); assumption. }
    intros id member. unfold compared, passed. rewrite <- (params id member).
    destruct member as [<-|[<-|[<-|[<-|[]]]]]; now rewrite !PTree.gso by discriminate.
Qed.
End Header.
