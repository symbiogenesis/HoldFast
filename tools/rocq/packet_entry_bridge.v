(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith Lia.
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

(* Replay the [caller's stores](../toolchain/packet_protected.py#observe) as
   byte writes in reverse retirement order. A tagged overwrite invalidates the
   old scalar byte. The machine interpretation must supply this exact history
   up to entry, including the absence of intervening writes. *)
Definition Stores := list (N * option N).

Fixpoint last_write (stores : Stores) (address : N) : option N :=
  match stores with
  | nil => None
  | (at_byte, value) :: rest =>
      if at_byte =? address then value else last_write rest address
  end.

Definition written (stores : Stores) (address : N) : Prop :=
  exists byte, last_write stores address = Some byte /\ byte < 256.

Fixpoint little_endian (stores : Stores) (address : N) (width : nat) : option N :=
  match width with
  | O => Some 0
  | S rest =>
      match last_write stores address, little_endian stores (address + 1) rest with
      | Some byte, Some high => if byte <? 256 then Some (byte + 256 * high) else None
      | _, _ => None
      end
  end.

Lemma little_endian_written stores width : forall address value,
  little_endian stores address width = Some value ->
  forall index, index < N.of_nat width -> written stores (address + index).
Proof.
  induction width as [|width IH]; intros address value H index Hindex; [lia |].
  cbn [little_endian] in H.
  destruct (last_write stores address) as [byte|] eqn:Hbyte; [|discriminate].
  destruct (little_endian stores (address + 1) width) as [high|] eqn:Hhigh; [|discriminate].
  destruct (byte <? 256) eqn:Hfit; [|discriminate].
  destruct (N.eq_dec index 0).
  - replace (address + index) with address by lia.
    exists byte. split; [exact Hbyte | now apply N.ltb_lt].
  - replace (address + index) with (address + 1 + (index - 1)) by lia.
    apply (IH _ _ Hhigh). lia.
Qed.

(* The scalar fields follow the [descriptor layout](../toolchain/packet_entry.py#SpanDescriptor).
   Permission flags describe backing bytes. The guard separately checks the
   capability used to access each descriptor object. *)
Definition decode_descriptor (stores : Stores) (address : N) (writable : bool) : option L.Span :=
  match little_endian stores address 8, little_endian stores (address + 8) 8,
        little_endian stores (address + 16) 8, little_endian stores (address + 24) 4,
        little_endian stores (address + 28) 4, little_endian stores (address + 32) 4 with
  | Some cursor, Some base, Some len, Some tag, Some rd, Some wr =>
      if (tag =? 1) && (rd =? 1) && (wr <=? 1) && (negb writable || (wr =? 1)) &&
         (cursor =? base) && (cursor + len <=? E.ARENA_SIZE)
      then Some (L.span cursor base len) else None
  | _, _, _, _, _, _ => None
  end.

Definition field_value stores address field :=
  little_endian stores (address + L.descriptor_field_offset field)
    (N.to_nat (L.descriptor_field_width field)).

Definition descriptor_values stores address writable span : Prop :=
  field_value stores address L.CursorField = Some (L.cursor span) /\
  field_value stores address L.LogicalBaseField = Some (L.logical_base span) /\
  field_value stores address L.LengthField = Some (L.length span) /\
  field_value stores address L.TagField = Some 1 /\
  field_value stores address L.ReadPermissionField = Some 1 /\
  (field_value stores address L.WritePermissionField = Some 1 \/
   (writable = false /\ field_value stores address L.WritePermissionField = Some 0)).

Theorem decoded_descriptor_valid stores address writable span :
  decode_descriptor stores address writable = Some span ->
  (forall index, index < 36 -> written stores (address + index)) /\
  L.represents E.ARENA_SIZE span /\ descriptor_values stores address writable span.
Proof.
  unfold decode_descriptor.
  destruct (little_endian stores address 8) as [cursor|] eqn:H0; [|discriminate].
  destruct (little_endian stores (address + 8) 8) as [base|] eqn:H8; [|discriminate].
  destruct (little_endian stores (address + 16) 8) as [len|] eqn:H16; [|discriminate].
  destruct (little_endian stores (address + 24) 4) as [tag|] eqn:H24; [|discriminate].
  destruct (little_endian stores (address + 28) 4) as [rd|] eqn:H28; [|discriminate].
  destruct (little_endian stores (address + 32) 4) as [wr|] eqn:H32; [|discriminate].
  destruct (_ && _) eqn:Hcheck; [|discriminate].
  intros Heq. inversion Heq; subst span. split.
  - intros i Hi.
    destruct (N.lt_ge_cases i 8); [apply (little_endian_written _ _ _ _ H0); lia |].
    destruct (N.lt_ge_cases i 16).
    { replace (address + i) with (address + 8 + (i - 8)) by lia.
      apply (little_endian_written _ _ _ _ H8). lia. }
    destruct (N.lt_ge_cases i 24).
    { replace (address + i) with (address + 16 + (i - 16)) by lia.
      apply (little_endian_written _ _ _ _ H16). lia. }
    destruct (N.lt_ge_cases i 28).
    { replace (address + i) with (address + 24 + (i - 24)) by lia.
      apply (little_endian_written _ _ _ _ H24). lia. }
    destruct (N.lt_ge_cases i 32).
    { replace (address + i) with (address + 28 + (i - 28)) by lia.
      apply (little_endian_written _ _ _ _ H28). lia. }
    replace (address + i) with (address + 32 + (i - 32)) by lia.
    apply (little_endian_written _ _ _ _ H32). lia.
  - repeat rewrite andb_true_iff in Hcheck.
    destruct Hcheck as [[[[[Htag Hrd] Hwr] Hperm] Hcursor] Hsize].
    split; [split; [now apply N.eqb_eq | now apply N.leb_le] |].
    apply N.eqb_eq in Htag, Hrd. subst tag rd.
    unfold descriptor_values, field_value.
    cbn [L.descriptor_field_offset]. rewrite N.add_0_r.
    split; [exact H0 |]. split; [exact H8 |]. split; [exact H16 |].
    split; [exact H24 |]. split; [exact H28 |].
    apply N.leb_le in Hwr. destruct (N.eq_dec wr 1) as [Hw | Hw].
    + subst wr. left. exact H32.
    + assert (wr = 0) by lia. subst wr.
      right. split; [destruct writable; [discriminate | reflexivity] | exact H32].
Qed.

Theorem caller_stores_establish_entry args stores dst pkt :
  E.run_entry_guard args = E.ReachRaw -> call_address_bounded args ->
  decode_descriptor stores (E.arg_addr (E.ea_dst args)) true = Some dst ->
  decode_descriptor stores (E.arg_addr (E.ea_pkt args)) false = Some pkt ->
  L.protected_entry_inputs (decoded_call args) (written stores) dst pkt /\
  descriptor_values stores (E.arg_addr (E.ea_dst args)) true dst /\
  descriptor_values stores (E.arg_addr (E.ea_pkt args)) false pkt.
Proof.
  intros Hguard Hbounds Hdst Hpkt.
  destruct (decoded_descriptor_valid _ _ _ _ Hdst) as [Hdinit [Hdrep Hdvalues]].
  destruct (decoded_descriptor_valid _ _ _ _ Hpkt) as [Hpinit [Hprep Hpvalues]].
  split; [|exact (conj Hdvalues Hpvalues)].
  exact (guard_reach_raw_establishes_entry args _ dst pkt Hguard Hbounds
           (conj Hdinit Hpinit) Hdrep Hprep).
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

Definition fixture_stores (address cursor len : N) : Stores :=
  map (fun n => let i := N.of_nat n in
    (address + i, Some (if (i =? 0) || (i =? 8) then cursor
      else if i =? 16 then len
      else if (i =? 24) || (i =? 28) || (i =? 32) then 1 else 0))) (seq 0 36).

Definition short_stores := fixture_stores 208 64 8 ++ fixture_stores 248 128 3.

Example short_caller_stores_enter_layout :
  L.protected_entry_inputs (decoded_call control_args) (written short_stores) control_dst control_short_pkt.
Proof.
  assert (Hbound : call_address_bounded control_args) by (vm_compute; repeat split; discriminate).
  exact (proj1 (caller_stores_establish_entry control_args short_stores control_dst control_short_pkt
    eq_refl Hbound eq_refl eq_refl)).
Qed.

Example invalid_caller_stores_refused :
  decode_descriptor ((283, None) :: short_stores) 248 false = None /\
  decode_descriptor ((256, Some 64) :: short_stores) 248 false = None /\
  decode_descriptor ((265, Some 1) :: short_stores) 248 false = None /\
  decode_descriptor ((240, Some 0) :: short_stores) 208 true = None.
Proof. vm_compute. repeat split. Qed.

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
