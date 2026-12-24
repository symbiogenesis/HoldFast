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

Theorem realized_dispatch name sg ge cp args m v after :
  dispatch name sg ge cp args m E0 v after ->
  external_functions_sem name sg ge cp args m E0 v after.
Proof.
  intro dispatched.
  apply dispatch_execution in dispatched as [_ ran].
  apply dispatch_domain in ran as (row & found & <- & <- & action).
  unfold external_functions_sem, PacketInstance.call.
  rewrite (realized_sites _ found). destruct signature_eq; [exact (conj eq_refl action)|contradiction].
Qed.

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
