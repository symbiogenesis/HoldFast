(* SPDX-License-Identifier: Apache-2.0 *)
(* Pin the statements against the graph semantics and the certificate
   interfaces. Spell out the path property independently so a weakening
   of a witness or its recursive coverage fails conversion. *)
From Stdlib Require Import List.
Require Import loan_semantics loan_saturation loan_soundness.
Import ListNotations LoanSemantics LoanSoundness.

Module LoanSaturationAudit.

Definition flow g rows := forall p o l, In (p,o,l) rows <-> polonius_flow g p o l.

Definition exact : forall g fuel rows,
  LoanSaturation.saturate g fuel = Some rows -> flow g rows := LoanSaturation.exact.

Definition terminates : forall g, exists rows, flow g rows /\
  forall fuel, LoanSaturation.budget g <= fuel -> LoanSaturation.saturate g fuel = Some rows :=
  LoanSaturation.terminates.

Definition answers : forall g fuel p o l b,
  LoanSaturation.decide g fuel (p,o,l) = Some b -> (b = true <-> polonius_flow g p o l) :=
  LoanSaturation.answers.

Definition decision : forall g fuel p o l, LoanSaturation.budget g <= fuel ->
  (LoanSaturation.decide g fuel (p,o,l) = Some true <-> polonius_flow g p o l) /\
  (LoanSaturation.decide g fuel (p,o,l) = Some false <-> ~ polonius_flow g p o l) :=
  LoanSaturation.decision.

Definition validates_iff : forall g,
  LoanSaturation.validate g = true <-> flow g (cfg_contains g) := LoanSaturation.validates_iff.

Definition least : forall g fuel rows, LoanSaturation.saturate g fuel = Some rows ->
  check_polonius_closure g = true -> incl rows (cfg_contains g) := LoanSaturation.least.

Definition witness g p instr :=
  match instr with
  | IStep (OpRead _ (Some l))
  | IStep (OpStableWrite _ (Some l) _)
  | IStep (OpTagPreservingUnionWrite _ (Some l) _ _)
  | IStep (OpCapPreservingPush _ (Some l) _) =>
      exists o, origin_live_at g p o /\ polonius_flow g p o l
  | IStep (OpBorrow l o _ _ _) | IStep (OpReserve l o _ _) =>
      issued_at g p o l /\ polonius_flow g p o l
  | _ => True
  end.

Fixpoint execution g p path : Prop :=
  match path with
  | [] => In p (cfg_exits g)
  | q :: rest => exists n, find_cfg_node g p = Some n /\ In q (cn_succs n) /\
      witness g (cn_point n) (cn_instr n) /\ execution g q rest
  end.

Definition paths g := forall st p path exit final,
  exec_cfg_path st g p path = Some (exit,final) -> execution g p path.

Definition all_paths : forall g,
  LoanSaturation.validate g = true ->
  forallb (polonius_node_consistent g) (cfg_nodes g) = true -> paths g := LoanSoundness.all_paths.

Definition certificate_exact : forall cert, check_loan_certificate cert = true ->
  let g := lc_cfg cert in
  flow g (cfg_contains g) /\ execution g (cfg_entry g) (lc_successors cert) /\ paths g :=
  LoanSoundness.certificate_exact.

Definition scoped_exact : forall st g path restored exit final,
  check_scoped_loan_exit st g path restored = Some (exit,final) ->
  flow g (cfg_contains g) /\ execution g (cfg_entry g) path := LoanSoundness.scoped_exact.

End LoanSaturationAudit.
