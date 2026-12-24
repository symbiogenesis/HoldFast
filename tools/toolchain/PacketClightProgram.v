(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List.
From compcert.lib Require Import Maps Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs Smallstep Errors.
From compcert.cfrontend Require Import Ctypes Clight.
Require Import packet_authored_core PacketClight PacketClightMemory PacketClightRead PacketClightLink
  PacketClightCaller PacketClightLoop PacketClightDecision PacketClightGuards PacketClightHeader
  PacketClightDisjoint PacketClightFill PacketClightReject PacketClightWrite PacketClightCopy
  PacketClightPublish PacketClightCoverage PacketClightEntry.
Import ListNotations PacketAuthoredCore.

Definition packet_validator cp temps :=
  validator cp temps (write_header (Ssequence call_payload publication)).
Definition validator_functions cp temps : list (ident * function) :=
  [(50%positive, reader cp); (52%positive, writer cp);
   (55%positive, fill_function cp); (56%positive, slice_fn cp);
   (57%positive, invalidate cp); (60%positive, PacketClightDisjoint.helper cp);
   (63%positive, prefix_function cp); (77%positive, payload_function cp);
   (81%positive, checksum_function cp checksum_body_code); (94%positive, packet_validator cp temps)].

(* Filter on the identifier before inspecting the definition. A variable
   or external declaration with a selected name must remain visible. *)
Definition packet_names : list ident := [50; 52; 55; 56; 57; 60; 63; 77; 81; 94]%positive.
Definition selected id := existsb (Pos.eqb id) packet_names.
Definition internal_def (row : ident * function) : ident * globdef Clight.fundef type :=
  (fst row, Gfun (Internal (snd row))).
Definition project (defs : list (ident * globdef Clight.fundef type)) :=
  filter (fun row => selected (fst row)) defs.
Definition projected_program (p : Clight.program) cp temps :=
  project (Ctypes.prog_defs p) = map internal_def (validator_functions cp temps).

Lemma projected_member defs id g :
  NoDup (map fst (project defs)) ->
  In (id, Gfun (Internal g)) (project defs) ->
  exists prefix suffix, defs = prefix ++ (id, Gfun (Internal g)) :: suffix /\ ~ In id (map fst suffix).
Proof.
  unfold project. intros unique found.
  apply filter_In in found as [found chosen]. cbn [fst] in chosen.
  destruct (in_split _ _ found) as (prefix & suffix & ->).
  exists prefix, suffix. split; [reflexivity|].
  rewrite filter_app, map_app in unique. cbn [filter fst] in unique. rewrite chosen in unique.
  cbn [map fst] in unique. apply NoDup_remove_2 in unique.
  intro later. apply unique, in_or_app. right.
  apply in_map_iff in later as (row & name & member).
  apply in_map_iff. exists row. split; [exact name|]. apply filter_In.
  split; [exact member|]. change (selected (fst row) = true). now rewrite name.
Qed.

Definition resolves (p : Clight.program) id g :=
  exists target,
    Genv.find_symbol (globalenv p) id = Some target /\
    Genv.find_def (globalenv p) target = Some (Gfun (Internal g)) /\
    Genv.find_funct (globalenv p) (Vptr target Ptrofs.zero) = Some (Internal g).

Theorem program_lookup p cp temps :
  projected_program p cp temps ->
  forall id g, In (id, g) (validator_functions cp temps) -> named p id g /\ resolves p id g.
Proof.
  intros observed id g member. assert (located : named p id g).
  { apply projected_member; rewrite observed.
    - change (NoDup (nodup Pos.eq_dec packet_names)). apply NoDup_nodup.
    - exact (in_map internal_def _ _ member). }
  split; [exact located|]. destruct located as (prefix & suffix & defs & last).
  assert (linked : exists target, Genv.find_symbol (globalenv p) id = Some target /\
    Genv.find_def (globalenv p) target = Some (Gfun (Internal g))).
  { apply (proj1 (Genv.find_def_symbol p id (Gfun (Internal g)))).
    eapply (prog_defmap_unique p prefix _ _ suffix); assumption. }
  destruct linked as (target & symbol & definition).
  exists target. split; [exact symbol|]. split; [exact definition|].
  unfold Genv.find_funct, Genv.find_funct_ptr. rewrite definition.
  destruct Ptrofs.eq_dec; [reflexivity|contradiction].
Qed.

(* Derive the size used by the [stack proof](PacketClightCopy.v#payload_execution)
   from the member list in this program's own composite definitions. *)
Definition span_composite cursor base len tag rd wr :=
  Composite 1%positive Struct
    [Member_plain cursor ulong; Member_plain base ulong; Member_plain len ulong;
     Member_plain tag type_int32s; Member_plain rd type_int32s; Member_plain wr type_int32s] noattr.
Definition has_span (p : Clight.program) :=
  exists cursor base len tag rd wr,
    In (span_composite cursor base len tag rd wr) (Ctypes.prog_types p).

Theorem span_size p : has_span p -> sizeof (globalenv p) span_record = 40%Z.
Proof.
  intros (cursor & base & len & tag & rd & wr & present).
  destruct (build_composite_env_charact _ _ _ _ _ _ (Ctypes.prog_comp_env_eq p) present)
    as (co & found & members & attrs & kind).
  destruct (build_composite_env_consistent _ _ (Ctypes.prog_comp_env_eq p) _ _ found)
    as [_ alignment size _].
  change (sizeof (Ctypes.prog_comp_env p) span_record = 40%Z).
  unfold span_record. cbn [sizeof]. rewrite found, size, alignment, members, attrs, kind.
  reflexivity.
Qed.

Definition packet_span := span_composite 2%positive 3%positive 4%positive 5%positive 6%positive 7%positive.

Definition member_id f :=
  match f with
  | Layout.CursorField => 2%positive
  | Layout.LogicalBaseField => 3%positive
  | Layout.LengthField => 4%positive
  | Layout.TagField => 5%positive
  | Layout.ReadPermissionField => 6%positive
  | Layout.WritePermissionField => 7%positive
  end.

(* Match each member lookup and typed access to the
   [descriptor read](PacketClightLink.v#scalar_read) at entry. *)
Definition member_access (ge : genv) (co : composite) f :=
  let offset := Z.of_N (Layout.descriptor_field_offset f) in
  let width := Z.of_N (Layout.descriptor_field_width f) in
  let ty := match field_chunk f with Mint64 => ulong | _ => type_int32s end in
  Ctypes.field_offset ge (member_id f) (co_members co) = OK (offset, Full) /\
  Ctypes.field_type (member_id f) (co_members co) = OK ty /\
  sizeof ge ty = width /\ alignof ge ty = width /\ access_mode ty = By_value (field_chunk f) /\
  forall m obj cp, Mem.loadv (field_chunk f) m (Vptr obj (Ptrofs.repr offset)) cp =
    Mem.load (field_chunk f) m obj (field_address Ptrofs.zero f) cp.

Theorem span_layout (p : Clight.program) :
  In packet_span (Ctypes.prog_types p) ->
  has_span p /\ sizeof (globalenv p) span_record = 40%Z /\ alignof (globalenv p) span_record = 8%Z /\
  exists co, PTree.get 1%positive (Ctypes.prog_comp_env p) = Some co /\
    co_su co = Struct /\ forall f, member_access (globalenv p) co f.
Proof.
  intros present. assert (has : has_span p) by (do 6 eexists; exact present).
  split; [exact has|]. split; [exact (span_size _ has)|].
  destruct (build_composite_env_charact _ _ _ _ _ _ (Ctypes.prog_comp_env_eq p) present)
    as (co & found & members & attrs & kind).
  destruct (build_composite_env_consistent _ _ (Ctypes.prog_comp_env_eq p) _ _ found)
    as [_ alignment _ _].
  split.
  - change (alignof (Ctypes.prog_comp_env p) span_record = 8%Z).
    unfold span_record. cbn [alignof]. rewrite found, alignment, attrs, members. reflexivity.
  - exists co. split; [exact found|]. split; [exact kind|].
    intro f. unfold member_access. rewrite members.
    do 5 (split; [destruct f; reflexivity|]).
    intros m obj cp. unfold Mem.loadv, field_address.
    rewrite Ptrofs.unsigned_zero, Z.add_0_l, small_offset; [reflexivity|destruct f; cbn; lia].
Qed.

Theorem projection_controls cp temps other :
  let rows := map internal_def (validator_functions cp temps) in
  project ((53%positive, other) :: rows) = rows /\
  map fst (project (rows ++ [(94%positive, other)])) <> packet_names /\
  map fst (project ((50%positive, other) :: rows)) <> packet_names /\
  map fst (project (tl rows)) <> packet_names.
Proof. intro rows. split; [reflexivity|]. split; [discriminate|]. split; discriminate. Qed.

(* The identifier of the raw validator resolves to the same internal
   function that executes in the [entry proof](PacketClightEntry.v#guarded_validator).
   This leaves the relation to the compiler's complete program explicit. *)
Theorem program_validator (p : Clight.program) cp temps args history dst pkt initial k :
  Archi.ptr64 = true -> Forall (satisfies (globalenv p) cp) requirements ->
  projected_program p cp temps -> has_span p ->
  list_disjoint (var_names validator_params) (var_names temps) ->
  History.prepare args history = Some (dst, pkt) ->
  let inp := History.snapshot args history dst pkt in
  let arena := History.origin args in
  let before := History.octet args history dst in
  let bit := History.packet_writable args history in
  resolves p 94%positive (packet_validator cp temps) /\
  History.protected args history dst pkt /\
  exists b d s o h m,
    caller_state cp arena History.G.ARENA_SIZE inp before bit initial b d s o h m /\
    descriptor_projection cp m d s args history /\
    validator_result p cp temps b d s o Ptrofs.zero arena inp m History.G.ARENA_SIZE k
      (History.span args history dst true) (History.span args history pkt bit) (classifier_exit inp).
Proof.
  intros wide laws projection span distinct prepared.
  assert (all : Forall (fun row => named p (fst row) (snd row) /\ resolves p (fst row) (snd row))
    (validator_functions cp temps)).
  { apply Forall_forall. intros [id g] member. exact (program_lookup _ _ _ projection id g member). }
  unfold validator_functions in all. repeat rewrite Forall_cons_iff in all.
  destruct all as ([read _] & [write _] & [fill _] & [slice _] & [invalidate _] & [disjoint _] &
    [prefix _] & [payload _] & [checksum _] & [_ entry] & _).
  split; [exact entry|].
  exact (guarded_validator p cp temps args history dst pkt initial k wide laws
    fill read checksum disjoint invalidate write payload prefix slice (span_size p span) distinct prepared).
Qed.
