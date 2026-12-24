(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Clight.
Require Import packet_authored_core packet_resources PacketAuthoredBinding PacketClightMemory
  PacketClightRead PacketClightLink PacketClightCaller PacketClightLoop PacketClightDecision
  PacketClightGuards PacketClightHeader PacketClightDisjoint PacketClightFill PacketClightReject PacketClightWrite
  PacketClightCopy PacketClightPublish.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding.
Local Open Scope string_scope.

(* The [generated equality](packet_clight_coverage.py) supplies a row for each
   observed statement. Keep the operation kind even when signatures agree. *)
Inductive requirement :=
| Preserve (ef : external_function) (kind : primitive)
| StoreByte (ef : external_function)
| RejectOp (ef : external_function) (kind : reject_kind)
| PublishOp (ef : external_function) (kind : operation).

Definition preserving rows := List.map (fun r => Preserve (fst r) (snd r)) rows.
Definition rejecting rows := List.map (fun r => RejectOp (reject_ef (fst r) (snd r)) (snd r)) rows.
Definition publishing rows := List.map (fun r => PublishOp (pub_ef (fst r) (snd r)) (snd r)) rows.
Definition requirements :=
  (preserving ((packet_operations ++ loop_moves) ++ decision_moves) ++
   preserving header_moves ++ preserving guard_operations ++
   preserving PacketClightDisjoint.operations ++ preserving fill_operations ++
   [StoreByte fill_store] ++ rejecting reject_ops ++
   preserving writer_ops ++ [StoreByte writer_store] ++ preserving copy_ops ++ [StoreByte copy_store] ++
   preserving payload_ops ++ rejecting locals_ops ++ publishing pub_ops)%list.

Definition token row :=
  match row with
  | Preserve (EF_builtin name _) _ | StoreByte (EF_builtin name _)
  | RejectOp (EF_builtin name _) _ | PublishOp (EF_builtin name _) _ => name
  | _ => ""
  end.

Theorem distinct_operations : NoDup (List.map token requirements).
Proof.
  set (names := List.map token requirements).
  assert (checked : nodup string_dec names = names) by (vm_compute; reflexivity).
  rewrite <- checked. apply NoDup_nodup.
Qed.

Definition row_law (effects : string -> signature -> extcall_sem) (ge : Senv.t) cp row :=
  match row with
  | Preserve ef kind => forall name sg m args v,
      ef = EF_builtin name sg -> interpret cp m kind args = Some v ->
      effects name sg ge cp args m E0 v m
  | StoreByte (EF_builtin name sg) => forall m ptr x after,
      Int.zero_ext 8 x = x -> Mem.storev Mint8unsigned m ptr (Vint x) cp = Some after ->
      effects name sg ge cp [ptr; Vint x] m E0 Vundef after
  | RejectOp (EF_builtin name sg) kind => forall m args v after,
      reject_effect cp m kind args v after ->
      effects name sg ge cp args m E0 v after
  | PublishOp (EF_builtin name sg) kind => forall m args v after,
      action cp m kind args v after ->
      effects name sg ge cp args m E0 v after
  | _ => False
  end.

Section Coverage.
Context (ge : genv) (cp : compartment).
Definition satisfies := row_law external_functions_sem ge cp.

Lemma preserving_laws rows :
  Forall satisfies (preserving rows) <->
  forall name sg kind m args v,
    In (EF_builtin name sg, kind) rows -> interpret cp m kind args = Some v ->
    external_functions_sem name sg ge cp args m E0 v m.
Proof.
  unfold preserving. rewrite Forall_map, Forall_forall. split.
  - intros laws name sg kind m args v found ran.
    exact (laws (EF_builtin name sg, kind) found name sg m args v eq_refl ran).
  - intros laws [ef kind] found name sg m args v same ran. cbn [fst] in same. subst ef.
    exact (laws name sg kind m args v found ran).
Qed.

Lemma rejecting_laws ops :
  Forall satisfies (rejecting ops) <->
  forall name kind m args v after, In (name, kind) ops -> reject_effect cp m kind args v after ->
    external_functions_sem name (ef_sig (reject_ef name kind)) ge cp args m E0 v after.
Proof.
  unfold rejecting. rewrite Forall_map, Forall_forall. split.
  - intros laws name kind m args v after found ran.
    specialize (laws (name, kind) found). destruct kind; exact (laws m args v after ran).
  - intros laws [name kind] found. specialize (laws name kind).
    destruct kind; intros m args v after ran; exact (laws m args v after found ran).
Qed.

Lemma publishing_laws :
  Forall satisfies (publishing pub_ops) <-> implements_publication ge cp.
Proof.
  unfold publishing. rewrite Forall_map, Forall_forall. split.
  - intros laws name kind m args v after found ran.
    specialize (laws (name, kind) found). destruct kind; exact (laws m args v after ran).
  - intros laws [name kind] found. specialize (laws name kind).
    destruct kind; intros m args v after ran; exact (laws m args v after found ran).
Qed.

Lemma store_law ef : Forall satisfies [StoreByte ef] <-> satisfies (StoreByte ef).
Proof. split; [intro h; now inversion h |intro h; constructor; auto]. Qed.

(* Check both directions so no stronger or weaker law can silently replace
   the premises of [rejection](PacketClightReject.v#framing_to_rejection)
   or [successful publication](PacketClightPublish.v#framing_to_success). *)
Theorem required_laws :
  Forall satisfies requirements <->
  implements_decision ge cp /\ implements_header ge cp /\ implements_guards ge cp /\
  implements_disjoint ge cp /\ implements_fill ge cp /\ implements_rejections ge cp /\
  implements_writer ge cp /\ implements_copy ge cp /\ implements_payload ge cp /\ implements_publication ge cp.
Proof.
  unfold requirements. rewrite !Forall_app, !preserving_laws, !store_law, !rejecting_laws, publishing_laws.
  split.
  - intros (d & h & g & a & f & s & r & w & t & c & u & m & l & p).
    do 4 (split; [assumption|]). split; [exact (conj f s)|]. split; [exact r|].
    split; [exact (conj w t)|]. split; [exact (conj c u)|]. split; [exact (conj m l)|exact p].
  - intros (d & h & g & a & [f s] & r & [w t] & [c u] & [m l] & p).
    do 6 (split; [assumption|]). split; [exact r|]. do 5 (split; [assumption|]). exact (conj l p).
Qed.
End Coverage.

Definition covered_rejection p cp temps tail b d s o off arena inp h m capacity before k r dst pkt
    (laws : Forall (satisfies (globalenv p) cp) requirements)
    wide fill read check bound entry apart written separate coords top disjoint present
    distinct bo do' so ds ready inv :=
  let '(conj decision (conj header (conj guards (conj intervals (conj clear (conj errors _)))))) :=
    proj1 (required_laws _ _) laws in
  framing_to_rejection p cp temps tail b d s o off arena inp h m capacity before k r dst pkt
    wide fill read check clear guards header decision bound entry apart written separate coords top
    disjoint intervals present distinct bo do' so ds ready inv errors.

Definition covered_payload p cp temps tail b d s o off arena inp h m capacity before k n dst pkt
    (laws : Forall (satisfies (globalenv p) cp) requirements)
    wide fill read check bound entry apart written separate coords top disjoint present distinct writer_link :=
  let '(conj decision (conj header (conj guards (conj intervals (conj clear (conj _ (conj writes _))))))) :=
    proj1 (required_laws _ _) laws in
  framing_to_payload p cp temps tail b d s o off arena inp h m capacity before k n dst pkt
    wide fill read check clear guards header decision bound entry apart written separate coords top
    disjoint intervals present distinct writer_link writes.

Definition covered_success p cp temps b d s o off arena inp h m capacity before k n dst pkt
    (laws : Forall (satisfies (globalenv p) cp) requirements)
    wide fill read check bound entry apart written separate fields top disjoint present distinct writer_link
    size linked helper slice od ob ready :=
  let '(conj decision (conj header (conj guards (conj intervals (conj clear (conj _ (conj writes
    (conj copy (conj moves publish))))))))) := proj1 (required_laws _ _) laws in
  framing_to_success p cp temps b d s o off arena inp h m capacity before k n dst pkt
    wide fill read check clear guards header decision bound entry apart written separate fields top
    disjoint intervals present distinct writer_link writes size linked helper copy moves slice publish od ob ready.

(* One validator and one set of premises, with the branch determined by
   the [source classifier](../rocq/packet_authored_core.v#classifier_exit). *)
Definition result_fields cp o span exit after :=
  match exit with
  | ExitFramingShort => forall x, result_reads cp o span Short after x
  | ExitBadMagicOrFlags => forall x, result_reads cp o span Header after x
  | ExitLengthOutOfBounds => forall x, result_reads cp o span Length after x
  | ExitChecksumRejected => forall x, result_reads cp o span Checksum after x
  | ExitAccepted n => (forall x, observes cp o span n false after x) /\
                      ~ observes cp o span n true after WritableFlag
  end.

Section Validator.
Context (p : Clight.program) (cp : compartment) (temps : list (ident * type))
  (b d s o : block) (off : ptrofs) (arena : N) (inp : PacketInput).
Let tail := write_header (Ssequence call_payload publication).
Let f := validator cp temps tail.
Let ge := globalenv p.
Let start := R.start arena (pi_destination inp).
Let args := [Vptr b (Ptrofs.repr (Z.of_N arena)); Vptr o Ptrofs.zero; Vptr d Ptrofs.zero; Vptr s off].

Definition validator_result m capacity k dst pkt exit :=
  exists after result post,
    star (step2 (comp_of_main p)) ge (Callstate (Internal f) args k m) E0
      (Returnstate Vundef (call_cont k) after (rettype_of_type Tvoid) cp) /\
    result_fields cp o (pi_destination inp) exit after /\
    erased_run dst pkt = Some (result, post) /\ R.observe (R.C.observe result) = exit /\
    @R.backed (bank b cp) after arena capacity (pi_destination inp) post /\
    @R.backed (bank b cp) after arena capacity (pi_packet inp) pkt /\
    @R.access (bank b cp) after arena capacity inp result /\
    forall obj, Mem.valid_block m obj -> forall ch pos reader,
      (obj <> b \/ (pos + size_chunk ch <= Z.of_N start)%Z \/
       (Z.of_N start + Z.of_nat (if framing_ok inp then 8 else 0) <= pos)%Z) ->
      (obj <> o \/ (pos + size_chunk ch <= 0)%Z \/ (52 <= pos)%Z) ->
      Mem.load ch after obj pos reader = Mem.load ch m obj pos reader.

Theorem covered_validator h m capacity before k dst pkt :
  Archi.ptr64 = true -> Forall (satisfies ge cp) requirements ->
  fill_definition p f -> reader_definition p cp -> checksum_definition p cp ->
  disjoint_definition p cp -> invalidate_definition p cp -> writer_definition p cp ->
  named p 77%positive (payload_function cp) -> named p 63%positive (prefix_function cp) ->
  named p 56%positive (slice_fn cp) -> sizeof ge span_record = 40%Z ->
  list_disjoint (var_names validator_params) (var_names temps) ->
  (arena + capacity <= 2 ^ 36)%N -> @R.initialized (bank b cp) h arena capacity inp before ->
  s <> b -> d <> b -> b <> o -> d <> o -> s <> o -> d <> s ->
  put_fields cp s off (pi_packet inp)
    (HoldFastPrelude.holdfast_Span_PermWrite R.E.byte pkt) descriptor_fields h = Some m ->
  (forall x, scalar_read cp d Ptrofs.zero (pi_destination inp) true m x) ->
  (Ptrofs.unsigned off + 32 <= Ptrofs.max_unsigned)%Z -> result_ready cp o m ->
  (framing_ok inp = true -> pi_pkt_len inp <= List.length (pi_packet_bytes inp)) ->
  R.represents dst pkt inp before -> validator_result m capacity k dst pkt (classifier_exit inp).
Proof.
  intros wide laws fill read check disjoint inv writer_link linked helper slice size distinct bound entry
    apart separate bo do' so ds written fields top ready present rep.
  assert (coords : coordinates cp d (pi_destination inp) m).
  { split; [exact (fields Layout.CursorField)|].
    split; [exact (fields Layout.LogicalBaseField)|exact (fields Layout.LengthField)]. }
  assert (reject : forall r, classifier_exit inp = refusal_exit r ->
    validator_result m capacity k dst pkt (refusal_exit r)).
  { intros r denied.
    destruct (covered_rejection p cp temps tail b d s o off arena inp h m capacity before k r dst pkt
      laws wide fill read check bound entry apart written separate coords ltac:(lia) disjoint present
      distinct bo do' so ds ready inv rep denied)
      as (after & result & post & run & output & erased & verdict & db & pb & reuse & frame & _).
    exists after, result, post. split; [exact run|].
    split; [destruct r; exact output|]. split; [exact erased|]. split; [exact verdict|].
    split; [exact db|]. split; [exact pb|]. split.
    - destruct result as [err|[n view]]; [exact reuse|]. destruct r; discriminate.
    - intros obj _ ch pos reader. exact (frame ch obj pos reader). }
  destruct (classifier_exit inp) as [| | | |n] eqn:exit.
  - exact (reject Short eq_refl).
  - exact (reject Header eq_refl).
  - exact (reject Length eq_refl).
  - exact (reject Checksum eq_refl).
  - assert (ok : framing_ok inp = true).
    { unfold classifier_exit in exit. destruct (framing_ok inp); [reflexivity|discriminate]. }
    destruct (covered_success p cp temps b d s o off arena inp h m capacity before k n dst pkt
      laws wide fill read check bound entry apart written separate fields top disjoint (present ok)
      distinct writer_link size linked helper slice ltac:(congruence) ltac:(congruence) ready rep exit)
      as (after & result & post & run & output & readonly & _ & frame & erased & verdict & _ & db & pb & access).
    exists after, result, post. split; [exact run|]. split; [exact (conj output readonly)|].
    split; [exact erased|]. split; [exact verdict|]. split; [exact db|]. split; [exact pb|].
    split; [exact access|]. rewrite ok. exact frame.
Qed.
End Validator.
