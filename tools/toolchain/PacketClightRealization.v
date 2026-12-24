(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Strings.String.
From compcert.common Require Import AST Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Clight.
Require Import PacketClightCoverage PacketClightOperations PacketClightProgram.
Import PacketPrimitive.
Local Open Scope string_scope.

Theorem recorded_store : PacketInstance.lookup "__vos_typed_55_11" = Some (Write Mint8unsigned).
Proof. reflexivity. Qed.

(* Compare the name lookup in [the staged compiler](PacketClightInstance.v)
   to the execution proof's own inventory. No common ordering is assumed. *)
Theorem realized_sites row :
  In row requirements -> PacketInstance.lookup (token row) = Some (decode row).
Proof.
  apply (pointwise (fun r => PacketInstance.lookup (token r))
                   (fun r => Some (decode r)) requirements).
  vm_compute. reflexivity.
Qed.

Local Transparent external_functions_sem inline_assembly_sem.

Theorem exact_lookup name :
  PacketInstance.lookup name = option_map decode (locate name requirements).
Proof.
  destruct (locate name requirements) as [row|] eqn:found.
  - apply List.find_some in found as [member same]. apply String.eqb_eq in same.
    rewrite same. exact (realized_sites _ member).
  - unfold PacketInstance.lookup. destruct (List.find _ _) as [site|] eqn:observed; [|reflexivity].
    apply List.find_some in observed as [member same]. apply String.eqb_eq in same.
    assert (back : forall s, In s PacketInstance.sites ->
        option_map decode (locate (fst s) requirements) = Some (snd s)).
    { apply (pointwise (fun s => option_map decode (locate (fst s) requirements))
                       (fun s => Some (snd s)) PacketInstance.sites).
      vm_compute. reflexivity. }
    specialize (back _ member). rewrite <- same, found in back. discriminate.
Qed.

Theorem exact_dispatch name sg : external_functions_sem name sg = dispatch name sg.
Proof.
  unfold external_functions_sem, PacketInstance.call, dispatch. rewrite exact_lookup.
  destruct (locate name requirements); reflexivity.
Qed.

Theorem exact_execution name sg ge cp args m t v after :
  external_functions_sem name sg ge cp args m t v after <->
  t = E0 /\ run name sg cp m args = Some (v, after).
Proof. rewrite exact_dispatch. apply dispatch_execution. Qed.

Theorem realized_dispatch name sg ge cp args m v after :
  dispatch name sg ge cp args m E0 v after ->
  external_functions_sem name sg ge cp args m E0 v after.
Proof. now rewrite exact_dispatch. Qed.

Theorem realized_operations ge cp : Forall (satisfies ge cp) requirements.
Proof. apply installed_operations. intros. now apply realized_dispatch. Qed.

(* A failed lookup or a type mismatch never supplies an external result.
   There is no general-purpose fallback for inline assembly. *)
Theorem instance_controls ge cp args m t v after :
  ~ external_functions_sem "__vos_typed_55_11" (contract (Write Mint32)) ge cp args m t v after /\
  ~ external_functions_sem "__vos_typed_55_0" (contract (Write Mint8unsigned)) ge cp args m t v after /\
  forall name sg, ~ inline_assembly_sem name sg ge cp args m t v after.
Proof. split; [exact (fun e => e)|]. split; [exact (fun e => e)|]. intros name sg e. exact e. Qed.

Definition instance_validator (p : Clight.program) args history dst pkt initial k wide defs span prepared :=
  observed_validator p args history dst pkt initial k wide
    (fun name sg vs m v after => realized_dispatch name sg (globalenv p) observed_cp vs m v after)
    defs span prepared.
