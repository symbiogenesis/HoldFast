(* SPDX-License-Identifier: Apache-2.0 *)

(* [Private replay](packet_clight_instance.py) inserts this module at
   the external semantics parameter in the compiler's Events unit.
   The table comes directly from the typed record and Clight signatures,
   before replay of the independent [execution laws](PacketClightCoverage.v). *)
Module PacketInstance.
Local Unset Implicit Arguments.
Import ListNotations PacketPrimitive.
Local Open Scope string_scope.

Definition sites : list (string * instruction) := [].

Definition lookup name :=
  option_map snd (List.find (fun row => String.eqb name (fst row)) sites).

Definition refused : extcall_sem := fun _ _ _ _ _ _ _ => False.

Lemma refused_properties policy cp sg : extcall_properties policy refused cp sg.
Proof. constructor; intros; contradiction. Qed.

Definition call name sg : extcall_sem :=
  match lookup name with
  | Some i => if signature_eq sg (contract i) then behavior i else refused
  | None => refused
  end.

Theorem call_properties policy name sg cp :
  extcall_properties policy (call name sg) cp sg.
Proof.
  unfold call. destruct (lookup name); [|apply refused_properties].
  destruct signature_eq as [->|]; [apply operation_properties|apply refused_properties].
Qed.

End PacketInstance.
