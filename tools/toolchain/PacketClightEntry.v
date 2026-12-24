(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep.
From compcert.cfrontend Require Import Ctypes Clight.
Require Import packet_authored_core packet_resources packet_guarded_resources PacketAuthoredBinding
  PacketClightMemory PacketClightRead PacketClightLink PacketClightCaller PacketClightLoop PacketClightDecision
  PacketClightGuards PacketClightHeader PacketClightDisjoint PacketClightFill PacketClightReject
  PacketClightWrite PacketClightCopy PacketClightPublish PacketClightCoverage.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding.
Local Open Scope nat_scope.
Module History := PacketGuardedResources.

(* Write only the two initialized spans. A byte in both must have the
   same value in each projection of the [source bank](../rocq/packet_resources.v#initialized).
   Overlap is an input to the framing check, so no separation premise
   is available here. *)
Section Arena.
Context (b : block) (cp : compartment) (arena capacity : N) (inp : PacketInput) (before : nat -> nat).
Let dest := R.start arena (pi_destination inp).
Let src := R.start arena (pi_packet inp).

Definition arena_stores fresh full :=
  exists mid, stores b cp fresh dest before (pi_dst_len inp) = Some mid /\
    stores b cp mid src (packet_byte inp) (pi_pkt_len inp) = Some full.

Lemma fresh_arena (B : R.Bank) (source : R.memory B) fresh :
  @R.initialized B source arena capacity inp before ->
  (forall a, (arena <= a < arena + capacity)%N -> writable_byte b cp fresh a) ->
  exists full, arena_stores fresh full /\ @R.initialized (bank b cp) full arena capacity inp before /\
    grants fresh full /\ (forall obj, Mem.valid_block fresh obj -> Mem.valid_block full obj) /\
    (forall obj, obj <> b -> unchanged obj fresh full).
Proof.
  intros [dst [pkt [dst_bytes pkt_bytes]]] writable.
  assert (dest_ready : prefix_ready b cp fresh dest before (pi_dst_len inp)).
  { intros i hi. split; [|exact (proj2 (proj2 (dst_bytes i hi)))].
    apply writable. unfold R.at_offset, dest, R.start. unfold pi_dst_len in hi. destruct dst. lia. }
  destruct (store_prefix _ _ _ _ _ _ dest_ready) as [first [frame_d keep_d]].
  set (mid := @R.prefix (bank b cp) fresh dest before (pi_dst_len inp)) in *.
  assert (src_ready : prefix_ready b cp mid src (packet_byte inp) (pi_pkt_len inp)).
  { intros i hi. split; [|exact (proj2 (pkt_bytes i hi))].
    apply keep_d, writable. unfold R.at_offset, src, R.start. unfold pi_pkt_len in hi. destruct pkt. lia. }
  destruct (store_prefix _ _ _ _ _ _ src_ready) as [second [frame_s keep_s]].
  set (full := @R.prefix (bank b cp) mid src (packet_byte inp) (pi_pkt_len inp)) in *.
  exists full. split; [now exists mid|]. split.
  - destruct (@R.prefix_law (bank b cp) fresh dest before (pi_dst_len inp) dest_ready) as [written_d _].
    destruct (@R.prefix_law (bank b cp) mid src (packet_byte inp) (pi_pkt_len inp) src_ready)
      as [written_s [other _]].
    fold mid in written_d. fold full in written_s, other.
    split; [exact dst|]. split; [exact pkt|]. split.
    + intros i hi. destruct (dest_ready i hi) as [grant small].
      split; [exact (keep_s _ (keep_d _ grant))|]. split; [|exact small].
      fold dest. set (q := R.at_offset dest i).
      destruct (N.leb_spec0 src q) as [above|below].
      * set (j := N.to_nat (q - src)).
        assert (same : q = R.at_offset src j) by (unfold R.at_offset, j; lia).
        rewrite same, written_s. destruct (Nat.ltb_spec0 j (pi_pkt_len inp)) as [hj|beyond].
        -- rewrite <- (proj1 (pkt_bytes j hj)). fold src. rewrite <- same. exact (proj1 (proj2 (dst_bytes i hi))).
        -- rewrite <- same. unfold q. rewrite written_d, (proj2 (Nat.ltb_lt _ _) hi). reflexivity.
      * rewrite other by (intros j _; unfold R.at_offset; lia).
        unfold q. rewrite written_d, (proj2 (Nat.ltb_lt _ _) hi). reflexivity.
    + intros j hj. split; [|exact (proj2 (pkt_bytes j hj))].
      fold src. rewrite written_s, (proj2 (Nat.ltb_lt _ _) hj). reflexivity.
  - split.
    + intros ch obj pos mode reader valid. apply (store_grants _ _ _ _ _ _ _ second).
      now apply (store_grants _ _ _ _ _ _ _ first).
    + split.
      * intros obj valid. apply (store_blocks _ _ _ _ _ _ _ second).
        now apply (store_blocks _ _ _ _ _ _ _ first).
      * intros obj apart ch pos reader. rewrite frame_s, frame_d by (now left). reflexivity.
Qed.
End Arena.

Lemma fields_keep_blocks cp obj span bit fs m after :
  put_fields cp obj Ptrofs.zero span bit fs m = Some after ->
  forall old, Mem.valid_block m old -> Mem.valid_block after old.
Proof.
  revert m. induction fs as [|f rest IH]; intros m done old valid.
  - now injection done as <-.
  - cbn [put_fields] in done. destruct (Mem.store _ _ _ _ _ _) as [mid|] eqn:put; [|discriminate].
    apply (IH _ done). now apply (Mem.store_valid_block_1 _ _ _ _ _ _ _ put).
Qed.

(* Each [argument object](../rocq/packet_entry_exclusion.v#EntryArgs)
   has a fresh block. Keep the arena's address as its offset. The other
   pointers start at offset zero in their respective blocks. This is a
   realization of the decoded inputs in CompCert memory. The installed
   caller must still justify its address map and actual store history. *)
Section Objects.
Context (cp : compartment) (arena capacity : N) (inp : PacketInput) (before : nat -> nat) (bit : bool).

Definition caller_state initial b d s o h m :=
  (exists a1 a2 a3 fresh full,
    Mem.alloc initial cp (Z.of_N arena) (Z.of_N (arena + capacity)) = (a1, b) /\
    Mem.alloc a1 cp 0 (Z.of_N History.G.RESULT_SIZE) = (a2, o) /\
    Mem.alloc a2 cp 0 (Z.of_N History.G.DST_DESC_SIZE) = (a3, d) /\
    Mem.alloc a3 cp 0 (Z.of_N History.G.PKT_DESC_SIZE) = (fresh, s) /\
    arena_stores b cp arena inp before fresh full /\
    put_fields cp d Ptrofs.zero (pi_destination inp) true descriptor_fields full = Some h) /\
  put_fields cp s Ptrofs.zero (pi_packet inp) bit descriptor_fields h = Some m /\
  s <> b /\ d <> b /\ b <> o /\ d <> o /\ s <> o /\ d <> s /\
  @R.initialized (bank b cp) h arena capacity inp before /\
  @R.initialized (bank b cp) m arena capacity inp before /\
  result_ready cp o m /\
  (forall f, scalar_read cp d Ptrofs.zero (pi_destination inp) true m f) /\
  (forall f, scalar_read cp s Ptrofs.zero (pi_packet inp) bit m f) /\
  (forall obj, Mem.valid_block initial obj ->
    Mem.valid_block m obj /\ obj <> b /\ obj <> o /\ unchanged obj initial m).

Theorem entry_memory (B : R.Bank) (source : R.memory B) initial :
  @R.initialized B source arena capacity inp before ->
  exists b d s o h m, caller_state initial b d s o h m.
Proof.
  intro input.
  destruct (Mem.alloc initial cp (Z.of_N arena) (Z.of_N (arena + capacity))) as [a1 b] eqn:backing.
  destruct (Mem.alloc a1 cp 0 56) as [a2 o] eqn:output.
  destruct (Mem.alloc a2 cp 0 40) as [a3 d] eqn:dest.
  destruct (Mem.alloc a3 cp 0 40) as [fresh s] eqn:src.
  pose proof (Mem.valid_block_alloc _ _ _ _ _ _ backing) as keep1.
  pose proof (Mem.valid_block_alloc _ _ _ _ _ _ output) as keep2.
  pose proof (Mem.valid_block_alloc _ _ _ _ _ _ dest) as keep3.
  pose proof (Mem.valid_block_alloc _ _ _ _ _ _ src) as keep4.
  pose proof (Mem.valid_new_block _ _ _ _ _ _ backing) as vb.
  pose proof (Mem.valid_new_block _ _ _ _ _ _ output) as vo.
  pose proof (Mem.valid_new_block _ _ _ _ _ _ dest) as vd.
  assert (new : forall h lo hi next obj,
    Mem.alloc h cp lo hi = (next, obj) -> forall old, Mem.valid_block h old -> old <> obj).
  { intros h lo hi next obj alloc old valid same. subst old. exact (Mem.fresh_block_alloc _ _ _ _ _ _ alloc valid). }
  assert (bo := new _ _ _ _ _ output b vb).
  assert (bd := new _ _ _ _ _ dest b (keep2 b vb)).
  assert (bs := new _ _ _ _ _ src b (keep3 b (keep2 b vb))).
  assert (od := new _ _ _ _ _ dest o vo).
  assert (os := new _ _ _ _ _ src o (keep3 o vo)).
  assert (ds := new _ _ _ _ _ src d vd).
  pose proof (Mem.valid_access_alloc_other _ _ _ _ _ _ output) as grant2.
  pose proof (Mem.valid_access_alloc_other _ _ _ _ _ _ dest) as grant3.
  pose proof (Mem.valid_access_alloc_other _ _ _ _ _ _ src) as grant4.
  destruct (fresh_arena b cp arena capacity inp before B source fresh input)
    as (full & bytes & initialized & grant & valid & stable).
  { intros q inside. apply grant4, grant3, grant2, Mem.valid_access_freeable_any.
    apply (Mem.valid_access_alloc_same _ _ _ _ _ _ backing).
    - lia.
    - change (size_chunk Mint8unsigned) with 1%Z. lia.
    - apply Z.divide_1_l. }
  destruct (put_fields_ready cp d Ptrofs.zero (pi_destination inp) true descriptor_fields full)
    as [h written_d].
  { intro f. apply grant, grant4. exact (proj1 (slot_ready _ _ _ _ dest) f). }
  destruct (descriptor_effects _ _ _ _ _ _ _ written_d) as [grant_d stable_d].
  destruct (put_fields_ready cp s Ptrofs.zero (pi_packet inp) bit descriptor_fields h)
    as [m written_s].
  { intro f. apply grant_d, grant. exact (proj1 (slot_ready _ _ _ _ src) f). }
  destruct (descriptor_effects _ _ _ _ _ _ _ written_s) as [grant_s stable_s].
  assert (entry : @R.initialized (bank b cp) h arena capacity inp before).
  { destruct initialized as [dst [pkt [dest_bytes src_bytes]]].
    assert (same : forall q, read_byte b cp h q = read_byte b cp full q).
    { intro q. unfold read_byte. now rewrite (stable_d _ bd). }
    split; [exact dst|]. split; [exact pkt|]. split.
    - intros i hi. split; [apply grant_d; exact (proj1 (dest_bytes i hi))|].
      cbn [R.load bank]. rewrite same. exact (proj2 (dest_bytes i hi)).
    - intros j hj. cbn [R.load bank]. rewrite same. exact (src_bytes j hj). }
  exists b, d, s, o, h, m. split.
  { exists a1, a2, a3, fresh, full. split; [exact backing|]. split; [exact output|].
    split; [exact dest|]. split; [exact src|]. exact (conj bytes written_d). }
  split; [exact written_s|]. do 6 (split; [congruence|]). split; [exact entry|]. split.
  - apply (descriptor_frame cp s Ptrofs.zero inp h); [now exists bit|congruence|exact entry].
  - split.
    + intro x. apply grant_s, grant_d, grant, grant4, grant3.
      exact (proj1 (proj2 (fresh_result _ _ (pi_destination inp) Short _ _ output)) x).
    + split.
      * intro x. unfold scalar_read. rewrite (stable_s _ ds). exact (descriptor_reads _ _ _ _ _ _ _ written_d x).
      * split; [exact (descriptor_reads _ _ _ _ _ _ _ written_s)|].
        intros obj old. pose proof (keep1 obj old) as v1. pose proof (keep2 obj v1) as v2.
        pose proof (keep3 obj v2) as v3. split.
        -- apply (fields_keep_blocks _ _ _ _ _ _ _ written_s), (fields_keep_blocks _ _ _ _ _ _ _ written_d).
           exact (valid _ (keep4 obj v3)).
        -- split; [exact (new _ _ _ _ _ backing obj old)|]. split; [exact (new _ _ _ _ _ output obj v1)|].
           intros ch pos reader. rewrite (stable_s _ (new _ _ _ _ _ src obj v3)),
             (stable_d _ (new _ _ _ _ _ dest obj v2)), (stable _ (new _ _ _ _ _ backing obj old)).
           rewrite (Mem.load_alloc_unchanged _ _ _ _ _ _ src) by assumption.
           rewrite (Mem.load_alloc_unchanged _ _ _ _ _ _ dest) by assumption.
           rewrite (Mem.load_alloc_unchanged _ _ _ _ _ _ output) by assumption.
           now apply (Mem.load_alloc_unchanged _ _ _ _ _ _ backing).
Qed.
End Objects.

(* Relate the unsigned values of the typed loads directly to the
   [little-endian fields](../rocq/packet_entry_bridge.v#field_value)
   of the last writes. A read-only argument may describe writable data. *)
Definition unsigned_field cp m obj f :=
  match Mem.load (field_chunk f) m obj (field_address Ptrofs.zero f) cp with
  | Some (Vlong x) => Some (Z.to_N (Int64.unsigned x))
  | Some (Vint x) => Some (Z.to_N (Int.unsigned x))
  | _ => None
  end.

Lemma descriptor_values cp m obj span history address mode (bit : bool) :
  Layout.represents History.G.ARENA_SIZE span ->
  History.B.descriptor_values history address mode span ->
  History.B.field_value history address Layout.WritePermissionField = Some (if bit then 1%N else 0%N) ->
  (forall f, scalar_read cp obj Ptrofs.zero span bit m f) ->
  forall f, unsigned_field cp m obj f = History.B.field_value history address f.
Proof.
  intros [base extent] [cursor [logical [len [tag [read _]]]]] write fields f.
  unfold unsigned_field. rewrite (fields f).
  assert (number : forall n, (n <= History.G.ARENA_SIZE)%N ->
    Z.to_N (Int64.unsigned (PacketClight.word (N.to_nat n))) = n).
  { intros n fits. unfold PacketClight.word. rewrite Int64.unsigned_repr.
    - lia.
    - unfold History.G.ARENA_SIZE in fits. change Int64.max_unsigned with 18446744073709551615%Z. lia. }
  destruct f; cbn [packet_field].
  - rewrite number by lia. symmetry. exact cursor.
  - rewrite number by lia. symmetry. exact logical.
  - rewrite number by lia. symmetry. exact len.
  - symmetry. exact tag.
  - symmetry. exact read.
  - destruct bit; symmetry; exact write.
Qed.

Definition descriptor_projection cp m d s args history :=
  forall f,
    unsigned_field cp m d f = History.B.field_value history (History.destination args) f /\
    unsigned_field cp m s f = History.B.field_value history (History.packet args) f.

Theorem entry_descriptors cp args history dst pkt initial b d s o h m :
  History.prepare args history = Some (dst, pkt) ->
  caller_state cp (History.origin args) History.G.ARENA_SIZE (History.snapshot args history dst pkt)
    (History.octet args history dst) (History.packet_writable args history) initial b d s o h m ->
  descriptor_projection cp m d s args history.
Proof.
  intros prepared (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & d_fields & s_fields & _).
  unfold History.prepare in prepared.
  destruct (History.describe args history) as [[d' s']|] eqn:described; [|discriminate].
  destruct (_ && _)%bool; [|discriminate]. injection prepared as -> ->.
  destruct (History.checked_descriptors _ _ _ _ described) as (protected & dst_values & pkt_values).
  intro f. split.
  - refine (descriptor_values cp m d dst _ _ true true
      (Layout.destination_representation _ _ _ _ protected) dst_values _ d_fields f).
    destruct dst_values as (_ & _ & _ & _ & _ & [write|[wrong _]]); [exact write|discriminate].
  - refine (descriptor_values cp m s pkt _ _ false (History.packet_writable args history)
      (Layout.packet_representation _ _ _ _ protected) pkt_values _ s_fields f).
    unfold History.packet_writable.
    destruct pkt_values as (_ & _ & _ & _ & _ & [write|[_ write]]); now rewrite write.
Qed.

(* Use one [checked history](../rocq/packet_guarded_resources.v#prepare)
   to construct the arguments and memory for the
   [five-exit execution](PacketClightCoverage.v#covered_validator). *)
Section Validator.
Context (p : Clight.program) (cp : compartment) (temps : list (ident * type)).
Let ge := globalenv p.
Let f := validator cp temps (write_header (Ssequence call_payload publication)).

Theorem guarded_validator args history dst pkt initial k :
  Archi.ptr64 = true -> Forall (satisfies ge cp) requirements ->
  fill_definition p f -> reader_definition p cp -> checksum_definition p cp ->
  disjoint_definition p cp -> invalidate_definition p cp -> writer_definition p cp ->
  named p 77%positive (payload_function cp) -> named p 63%positive (prefix_function cp) ->
  named p 56%positive (slice_fn cp) -> sizeof ge span_record = 40%Z ->
  list_disjoint (var_names validator_params) (var_names temps) ->
  History.prepare args history = Some (dst, pkt) ->
  let inp := History.snapshot args history dst pkt in
  let arena := History.origin args in
  let before := History.octet args history dst in
  let bit := History.packet_writable args history in
  History.protected args history dst pkt /\
  exists b d s o h m,
    caller_state cp arena History.G.ARENA_SIZE inp before bit initial b d s o h m /\
    descriptor_projection cp m d s args history /\
    validator_result p cp temps b d s o Ptrofs.zero arena inp m History.G.ARENA_SIZE k
      (History.span args history dst true) (History.span args history pkt bit) (classifier_exit inp).
Proof.
  intros wide laws fill read check disjoint inv writer_link linked helper slice size distinct
    prepared inp arena before bit.
  destruct (History.resource_inputs _ _ _ _ prepared) as (protected & bound & bytes & input & rep).
  fold inp in bytes.
  split; [exact protected|].
  destruct (entry_memory cp arena History.G.ARENA_SIZE inp before bit _ _ initial input)
    as (b & d & s & o & h & m & state).
  exists b, d, s, o, h, m. split; [exact state|].
  split; [exact (entry_descriptors _ _ _ _ _ _ _ _ _ _ _ _ prepared state)|].
  destruct state as (_ & written & sb & db & bo & do' & so & ds & entry & _ & ready & fields & _).
  exact (covered_validator p cp temps b d s o Ptrofs.zero arena inp h m History.G.ARENA_SIZE before k
    (History.span args history dst true) (History.span args history pkt bit) wide laws fill read check
    disjoint inv writer_link linked helper slice size distinct bound entry sb db bo do' so ds written
    fields (room_at 0 ltac:(lia)) ready (fun _ => ltac:(lia)) rep).
Qed.
End Validator.

(* The last destination byte is also the first packet byte. The packet
   write flag was cleared by the caller. An out-of-range flag must fail
   decoding before this memory can be used as a checked input. *)
Theorem entry_controls cp initial :
  let args := History.B.control_args in
  let history := (280%N, Some 0%N) :: History.fixture (repeat 203 9) [86; 2; 107; 1; 120; 75] 72 in
  let dst := History.d9 in
  let pkt := Layout.span 72 72 6 in
  let inp := History.snapshot args history dst pkt in
  History.prepare args history = Some (dst, pkt) /\
  History.prepare args ((280%N, Some 2%N) :: history) = None /\
  classifier_exit inp = ExitFramingShort /\
  exists b d s o h m,
    caller_state cp (History.origin args) History.G.ARENA_SIZE inp (History.octet args history dst)
      (History.packet_writable args history) initial b d s o h m /\
    read_byte b cp m 88%N = Some 86 /\
    unsigned_field cp m d Layout.WritePermissionField = Some 1%N /\
    unsigned_field cp m s Layout.WritePermissionField = Some 0%N.
Proof.
  intros args history dst pkt inp.
  assert (prepared : History.prepare args history = Some (dst, pkt)) by (vm_compute; reflexivity).
  split; [exact prepared|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  destruct (History.resource_inputs _ _ _ _ prepared) as (_ & _ & _ & source & _).
  destruct (entry_memory cp _ _ _ _ (History.packet_writable args history) _ _ initial source)
    as (b & d & s & o & h & m & state).
  exists b, d, s, o, h, m. split; [exact state|].
  destruct (entry_descriptors _ _ _ _ _ _ _ _ _ _ _ _ prepared state Layout.WritePermissionField)
    as [write_d write_s].
  split.
  - destruct state as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & dest & _) & _).
    pose proof (proj1 (proj2 (dest 8 ltac:(change (8 < 9); lia)))) as shared.
    change (read_byte b cp m 88%N = Some (History.octet args history dst 8)) in shared.
    rewrite shared. vm_compute. reflexivity.
  - rewrite write_d, write_s. split; vm_compute; reflexivity.
Qed.
