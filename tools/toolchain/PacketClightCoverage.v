(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import ZArith Lists.List Strings.String.
From compcert.lib Require Import Maps Integers.
From compcert.common Require Import AST Memory Values Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Clight.
Require Import PacketClightRead PacketClightCaller PacketClightLoop PacketClightDecision
  PacketClightGuards PacketClightHeader PacketClightDisjoint PacketClightFill PacketClightReject PacketClightWrite.
Import ListNotations.
Local Open Scope string_scope.

(* The [generated equality](packet_clight_coverage.py) supplies a row for each
   observed statement. Keep the operation kind even when signatures agree. *)
Inductive requirement :=
| Preserve (ef : external_function) (kind : primitive)
| StoreByte (ef : external_function)
| RejectOp (ef : external_function) (kind : reject_kind).

Definition preserving rows := List.map (fun r => Preserve (fst r) (snd r)) rows.
Definition rejecting rows := List.map (fun r => RejectOp (reject_ef (fst r) (snd r)) (snd r)) rows.
Definition requirements :=
  (preserving ((packet_operations ++ loop_moves) ++ decision_moves) ++
   preserving header_moves ++ preserving guard_operations ++
   preserving PacketClightDisjoint.operations ++ preserving fill_operations ++
   [StoreByte fill_store] ++ rejecting reject_ops ++
   preserving writer_ops ++ [StoreByte writer_store])%list.

Definition token row :=
  match row with
  | Preserve (EF_builtin name _) _ | StoreByte (EF_builtin name _)
  | RejectOp (EF_builtin name _) _ => name
  | _ => ""
  end.

Theorem distinct_operations : NoDup (List.map token requirements).
Proof.
  set (names := List.map token requirements).
  assert (checked : nodup string_dec names = names) by (vm_compute; reflexivity).
  rewrite <- checked. apply NoDup_nodup.
Qed.

Section Coverage.
Context (ge : genv) (cp : compartment).

Definition satisfies row :=
  match row with
  | Preserve ef kind => forall name sg m args v,
      ef = EF_builtin name sg -> interpret cp m kind args = Some v ->
      external_functions_sem name sg ge cp args m E0 v m
  | StoreByte (EF_builtin name sg) => forall m ptr x after,
      Int.zero_ext 8 x = x -> Mem.storev Mint8unsigned m ptr (Vint x) cp = Some after ->
      external_functions_sem name sg ge cp [ptr; Vint x] m E0 Vundef after
  | RejectOp (EF_builtin name sg) kind => forall m args v after,
      reject_effect cp m kind args v after ->
      external_functions_sem name sg ge cp args m E0 v after
  | _ => False
  end.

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

Lemma rejecting_laws :
  Forall satisfies (rejecting reject_ops) <-> implements_rejections ge cp.
Proof.
  unfold rejecting. rewrite Forall_map, Forall_forall. split.
  - intros laws name kind m args v after found ran.
    specialize (laws (name, kind) found). destruct kind; exact (laws m args v after ran).
  - intros laws [name kind] found. specialize (laws name kind).
    destruct kind; intros m args v after ran; exact (laws m args v after found ran).
Qed.

Lemma store_law ef : Forall satisfies [StoreByte ef] <-> satisfies (StoreByte ef).
Proof. split; [intro h; now inversion h |intro h; constructor; auto]. Qed.

(* Check both directions so no stronger or weaker law can silently replace
   the premises of [rejection](PacketClightReject.v#framing_to_rejection)
   or [successful header copy](PacketClightWrite.v#framing_to_payload). *)
Theorem required_laws :
  Forall satisfies requirements <->
  implements_decision ge cp /\ implements_header ge cp /\ implements_guards ge cp /\
  implements_disjoint ge cp /\ implements_fill ge cp /\ implements_rejections ge cp /\
  implements_writer ge cp.
Proof.
  unfold requirements. rewrite !Forall_app, !preserving_laws, !store_law, rejecting_laws.
  split.
  - intros (d & h & g & a & f & s & r & w & t).
    exact (conj d (conj h (conj g (conj a (conj (conj f s) (conj r (conj w t))))))).
  - intros (d & h & g & a & [f s] & r & [w t]).
    exact (conj d (conj h (conj g (conj a (conj f (conj s (conj r (conj w t)))))))).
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
  let '(conj decision (conj header (conj guards (conj intervals (conj clear (conj _ writes)))))) :=
    proj1 (required_laws _ _) laws in
  framing_to_payload p cp temps tail b d s o off arena inp h m capacity before k n dst pkt
    wide fill read check clear guards header decision bound entry apart written separate coords top
    disjoint intervals present distinct writer_link writes.
