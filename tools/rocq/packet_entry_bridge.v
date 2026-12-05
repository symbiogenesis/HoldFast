(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool NArith.NArith Lia.
Require Import packet_entry_exclusion packet_span_layout.

(* Join the abstract [entry checks](packet_entry_exclusion.v) to the
   [foreign-entry layout](packet_span_layout.v). Only the two exact permission
   masks admitted by the development guard are interpreted here. A live
   machine capability, its decoded metadata, initialization and represented
   spans still need the admitted caller and canonical Sail interpretation. *)
Module PacketEntryBridge.
Module E := PacketEntryExclusion.
Module L := PacketSpanLayout.
Open Scope N_scope.

Definition decoded_argument (c : E.CapArg) : L.CallArgument :=
  L.call_argument
    (L.descriptor_capability (E.arg_base c) (E.arg_addr c)
       (E.arg_base c + E.arg_len c)
       (E.arg_tag c <> 0 /\ E.arg_sealed c = 0)
       (E.arg_perm c = E.PERM_LOAD \/ E.arg_perm c = E.PERM_LOAD_STORE))
    (E.arg_perm c = E.PERM_LOAD_STORE).

Definition decoded_call (args : E.EntryArgs) : L.PacketCall :=
  L.packet_call (decoded_argument (E.ea_arena args)) (decoded_argument (E.ea_result args))
    (decoded_argument (E.ea_dst args)) (decoded_argument (E.ea_pkt args)) E.ARENA_SIZE.

Definition address_bounded (c : E.CapArg) : Prop :=
  E.arg_base c + E.arg_len c <= 2 ^ 36.

Definition call_address_bounded (args : E.EntryArgs) : Prop :=
  address_bounded (E.ea_arena args) /\ address_bounded (E.ea_result args) /\
  address_bounded (E.ea_dst args) /\ address_bounded (E.ea_pkt args).

Definition metadata_initialized (args : E.EntryArgs) (initialized : N -> Prop) : Prop :=
  (forall index, index < 36 -> initialized (E.arg_addr (E.ea_dst args) + index)) /\
  (forall index, index < 36 -> initialized (E.arg_addr (E.ea_pkt args) + index)).

Lemma guard_decodes_object : forall size perm c,
  E.guard_arg_ok size perm c = true -> address_bounded c ->
  (perm = E.PERM_LOAD \/ perm = E.PERM_LOAD_STORE) ->
  L.guarded_object (decoded_argument c) size.
Proof.
  intros size perm c Hguard Hbound Hperm.
  destruct (E.guard_arg_ok_true _ _ _ Hguard) as [Htag [Hseal [Haddr [Halign [Hlen Hmask]]]]].
  constructor;
    cbn [decoded_argument L.argument_capability L.descriptor_live L.descriptor_can_read
         L.argument_address L.descriptor_address L.descriptor_cap_base L.descriptor_cap_end].
  - exact (conj Htag Hseal).
  - now rewrite Hmask.
  - unfold L.aligned. exists (E.arg_base c / 8).
    rewrite Haddr. pose proof (N.div_mod (E.arg_base c) 8 ltac:(discriminate)) as Hdiv.
    lia.
  - symmetry. exact Haddr.
  - now rewrite Haddr, Hlen.
  - exact Hbound.
Qed.

Lemma decoded_guard_precedes : forall left right size perm1 perm2 size2,
  E.guard_arg_ok size perm1 left = true -> E.guard_arg_ok size2 perm2 right = true ->
  address_bounded left -> E.arg_base left + size <= E.arg_base right ->
  L.guard_precedes (decoded_argument left) size (decoded_argument right).
Proof.
  intros left right size perm1 perm2 size2 Hl Hr Hbound Horder.
  destruct (E.guard_arg_ok_true _ _ _ Hl) as [_ [_ [Hleft [_ [Hlen _]]]]].
  destruct (E.guard_arg_ok_true _ _ _ Hr) as [_ [_ [Hright _]]].
  unfold L.guard_precedes, L.argument_address, decoded_argument.
  cbn [L.argument_capability L.descriptor_address].
  rewrite Hleft, Hright, N.mod_small; [exact Horder |].
  unfold address_bounded in Hbound. rewrite Hlen in Hbound.
  assert (2 ^ 36 < 2 ^ 64) by (vm_compute; reflexivity). lia.
Qed.

Theorem guard_reach_raw_establishes_entry : forall args initialized dst pkt,
  E.run_entry_guard args = E.ReachRaw -> call_address_bounded args ->
  metadata_initialized args initialized ->
  L.represents E.ARENA_SIZE dst -> L.represents E.ARENA_SIZE pkt ->
  L.protected_entry_inputs (decoded_call args) initialized dst pkt.
Proof.
  intros args initialized dst pkt Hraw [Ha [Hr [Hd Hp]]] [Hdi Hpi] Hdst Hpkt.
  unfold E.run_entry_guard in Hraw.
  destruct (E.guard_arg_ok E.ARENA_SIZE E.PERM_LOAD_STORE (E.ea_arena args) &&
            E.guard_arg_ok E.RESULT_SIZE E.PERM_LOAD_STORE (E.ea_result args) &&
            E.guard_arg_ok E.DST_DESC_SIZE E.PERM_LOAD_STORE (E.ea_dst args) &&
            E.guard_arg_ok E.PKT_DESC_SIZE E.PERM_LOAD (E.ea_pkt args) &&
            E.guard_args_nonoverlapping args) eqn:Hguard; [|discriminate].
  repeat rewrite andb_true_iff in Hguard.
  destruct Hguard as [[[[Hga Hgr] Hgd] Hgp] Horder].
  destruct (E.guard_args_nonoverlapping_true _ Horder) as [Har [Hrd Hdp]].
  destruct (E.guard_arg_ok_true _ _ _ Hga) as [_ [_ [_ [_ [_ Hwa]]]]].
  destruct (E.guard_arg_ok_true _ _ _ Hgr) as [_ [_ [_ [_ [_ Hwr]]]]].
  destruct (E.guard_arg_ok_true _ _ _ Hgd) as [_ [_ [_ [_ [_ Hwd]]]]].
  destruct (E.guard_arg_ok_true _ _ _ Hgp) as [_ [_ [_ [_ [_ Hrp]]]]].
  apply L.development_guard_establishes_entry;
    cbn [decoded_call L.arena_argument L.result_argument L.destination_argument
         L.packet_argument L.arena_length].
  - eapply guard_decodes_object; [exact Hga | exact Ha | right; reflexivity].
  - eapply guard_decodes_object; [exact Hgr | exact Hr | right; reflexivity].
  - eapply guard_decodes_object; [exact Hgd | exact Hd | right; reflexivity].
  - eapply guard_decodes_object; [exact Hgp | exact Hp | left; reflexivity].
  - eapply decoded_guard_precedes; eassumption.
  - eapply decoded_guard_precedes; eassumption.
  - eapply decoded_guard_precedes; eassumption.
  - exact Hwa.
  - exact Hwr.
  - exact Hwd.
  - cbn [decoded_argument L.argument_can_write]. rewrite Hrp. discriminate.
  - exact Hdi.
  - exact Hpi.
  - exact Hdst.
  - exact Hpkt.
Qed.

Theorem guard_reach_raw_metadata_and_backing : forall args initialized dst pkt,
  E.run_entry_guard args = E.ReachRaw -> call_address_bounded args ->
  metadata_initialized args initialized ->
  L.represents E.ARENA_SIZE dst -> L.represents E.ARENA_SIZE pkt ->
  (forall field,
    L.descriptor_field_readable (L.argument_capability (decoded_argument (E.ea_dst args))) initialized field /\
    L.descriptor_field_readable (L.argument_capability (decoded_argument (E.ea_pkt args))) initialized field) /\
  L.backing_access_in_bounds (decoded_call args) dst /\ L.backing_access_in_bounds (decoded_call args) pkt.
Proof.
  intros args initialized dst pkt Hraw Hbound Hinit Hdst Hpkt.
  apply (L.protected_entry_metadata_and_backing (decoded_call args) initialized dst pkt).
  now apply guard_reach_raw_establishes_entry.
Qed.

Theorem missing_packet_initialization_not_established : forall args initialized dst pkt index,
  index < 36 -> ~ initialized (E.arg_addr (E.ea_pkt args) + index) ->
  ~ L.protected_entry_inputs (decoded_call args) initialized dst pkt.
Proof.
  intros args initialized dst pkt index Hindex Huninit Hentry.
  destruct (L.packet_descriptor_valid _ _ _ _ Hentry) as [_ [_ [_ [_ Hinit]]]].
  apply Huninit. exact (Hinit index Hindex).
Qed.

Theorem arena_address_bound_not_established : forall args initialized dst pkt,
  ~ address_bounded (E.ea_arena args) ->
  ~ L.protected_entry_inputs (decoded_call args) initialized dst pkt.
Proof.
  intros args initialized dst pkt Hunbounded Hentry.
  destruct (L.arena_object_bounds _ _ _ _ Hentry) as [_ [_ Hbound]].
  exact (Hunbounded Hbound).
Qed.

Definition control_args := E.valid_entry_args 16.
Definition control_initialized (address : N) : Prop :=
  208 <= address < 244 \/ 248 <= address < 284.
Definition control_dst := L.span 64 64 8.
Definition control_short_pkt := L.span 128 128 3.

Example valid_short_guard_enters_layout :
  E.run_entry_guard control_args = E.ReachRaw /\
  L.protected_entry_inputs (decoded_call control_args) control_initialized control_dst control_short_pkt /\
  L.framing_test control_dst control_short_pkt = false.
Proof.
  split; [vm_compute; reflexivity |]. split; [| vm_compute; reflexivity].
  apply guard_reach_raw_establishes_entry.
  - vm_compute. reflexivity.
  - vm_compute. repeat split; discriminate.
  - unfold metadata_initialized, control_initialized. split; intros index Hindex;
      cbn [control_args E.valid_entry_args E.ea_dst E.ea_pkt E.arg_addr]; [left | right]; lia.
  - vm_compute. split; discriminate || reflexivity.
  - vm_compute. split; discriminate || reflexivity.
Qed.

Example guard_without_metadata_does_not_establish_entry :
  E.run_entry_guard control_args = E.ReachRaw /\
  ~ L.protected_entry_inputs (decoded_call control_args) (fun _ => False) control_dst control_short_pkt.
Proof.
  split; [vm_compute; reflexivity |].
  apply (missing_packet_initialization_not_established control_args (fun _ => False) control_dst control_short_pkt 0);
    [lia | auto].
Qed.

End PacketEntryBridge.
