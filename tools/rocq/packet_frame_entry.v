(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith ZArith.ZArith Lia.
Require Import packet_image_flow packet_frame_bound packet_frame_integrity packet_frame_alias
  packet_frame_paths packet_caller_words packet_caller_projection.
Import ListNotations PacketImageFlow PacketFrameBound PacketFrameIntegrity
  PacketFrameAlias PacketFramePaths.

(* Bind the inferred stack precondition to the
   [computed arguments](packet_caller_projection.v#ready).
   The four input capabilities suffice. All other registers, including
   the harness's data root, are unconstrained at the component boundary. *)
Module PacketFrameEntry.
Module C := PacketCallerWords.
Local Open Scope N_scope.

Definition relative n := (Z.of_N n - Z.of_N C.top)%Z.

Definition data cap :=
  Data (relative (E.arg_base cap)) (relative (E.arg_addr cap))
       (relative (E.arg_base cap + E.arg_len cap)).

Definition incoming args (b : Bank) :=
  b 10 = data (E.ea_arena args) /\ b 11 = data (E.ea_result args) /\
  b 12 = data (E.ea_dst args) /\ b 13 = data (E.ea_pkt args).

Definition fits cap :=
  (C.frame <=? E.arg_base cap) && (E.arg_base cap + E.arg_len cap <=? C.frame + 304).

Definition bounded args :=
  fits (E.ea_arena args) && fits (E.ea_result args) &&
  fits (E.ea_dst args) && fits (E.ea_pkt args).

Lemma contained cap : fits cap = true -> holds Argument (data cap).
Proof.
  unfold fits, C.frame. rewrite andb_true_iff, !N.leb_le.
  intros [low high]. unfold data. cbn [holds]. do 3 eexists. split; [reflexivity|].
  unfold relative. assert (320 <= C.top) by (vm_compute; discriminate). lia.
Qed.

Lemma initial args b :
  bounded args = true -> incoming args b -> forall m, realizes b m inputs.
Proof.
  unfold bounded. rewrite !andb_true_iff.
  intros [[[a r] d] p] [ba [br [bd bp]]] m place k item.
  destruct item as [eq|[eq|[eq|[eq|[]]]]]; inversion eq; subst; cbn [value];
    rewrite ?ba, ?br, ?bd, ?bp; apply contained; assumption.
Qed.

Definition bound_call i rs bound args :=
  (exists stores, C.run i = Some (args, stores)) /\
  (exists b, incoming args b) /\
  (forall b, incoming args b ->
    exists x, run i rs [(raw i, Some args); (resume i, None); (landing i, None)] x b) /\
  protected_paths i rs bound.

Theorem from_caller i rs bound args stores :
  PacketCallerProjection.ready i args stores ->
  bounded args = true ->
  startup i rs (length (before i)) [base] = true ->
  protected_paths i rs bound ->
  bound_call i rs bound args.
Proof.
  intros [_ [actual [limits [pass _]]]] ranges setup safe.
  split; [now exists stores|]. split.
  - exists (fun r => match r with
      | 10 => data (E.ea_arena args)
      | 11 => data (E.ea_result args)
      | 12 => data (E.ea_dst args)
      | _ => data (E.ea_pkt args)
      end). repeat split.
  - split; [|exact safe]. intros b args_ok. apply entered; [exact setup|exact limits| |].
    + rewrite <- (G.guard_decision args (G.regs 0 0 0 0) limits), pass. reflexivity.
    + exact (initial args b ranges args_ok).
Qed.

End PacketFrameEntry.
