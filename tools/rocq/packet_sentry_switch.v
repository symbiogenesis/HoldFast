(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith Lia.
Require Import packet_steps packet_execution packet_guard_execution packet_sentry
  packet_registers packet_interruption packet_guarded_resources.
Import ListNotations.

(* A permitted [callback](packet_interruption.v#protected) may occur in the
   sentry construction, the guard, or the refusal path. Keep an explicit
   postcondition even at the last resumption, including a cut at the exit. *)
Module PacketSentrySwitch.
Import PacketSteps.
Module I := PacketInterruption.
Module S := PacketSentry.
Module V := PacketRegisters.
Module H := PacketGuardedResources.
Module E := C.E.
Local Open Scope N_scope.

Fixpoint resumed n text s rows last (post : Machine -> Prop) :=
  match n with
  | O => post last
  | Datatypes.S k =>
    post last /\
    forall before after, rows = before ++ after ->
    exists cut, Steps text s before cut /\ Steps text cut after last /\
      I.protected text cut after last (fun restored final => resumed k text restored after final post)
  end.

Lemma unique text s rows t :
  Steps text s rows t -> forall u, Steps text s rows u -> u = t.
Proof.
  intro path. induction path as [s|s w es t rest final ready word step tail ih]; intros u other;
    inversion other; subst; [reflexivity|].
  match goal with
  | h : execute s w = Some (_, ?next) |- _ =>
    rewrite step in h; injection h as <-; auto
  end.
Qed.

(* A postcondition preserved by register restoration and stack isolation
   can be threaded through any finite number of permitted callbacks. *)
Theorem through_switches text (post : Machine -> Prop) :
  (forall s t, post s -> I.aligned s t -> post t) ->
  forall n s rows last, V.legal s -> Steps text s rows last ->
    Forall I.local_access (PacketExecution.transfers rows) ->
    post last -> resumed n text s rows last post.
Proof.
  intros stable n. induction n as [|k ih]; intros s rows last valid_bank run local holds; [exact holds|].
  split; [exact holds|]. intros before after cut_point.
  destruct (I.split_execution _ _ _ _ run _ _ cut_point) as [cut [pre remaining]].
  exists cut. split; [exact pre|]. split; [exact remaining|].
  rewrite cut_point in local. unfold PacketExecution.transfers in local.
  rewrite flat_map_app, Forall_app in local. destruct local as [_ safe].
  apply (I.suspend_prefix _ _ _ _ _ _ _ pre valid_bank remaining safe).
  intros restored final aligned finished.
  destruct (I.replay _ _ _ _ remaining safe restored aligned) as [target [steps [rel _]]].
  apply (ih restored after final); [|exact finished|exact safe|].
  - destruct (V.prefix_legal _ _ _ _ pre valid_bank) as [zero valid_regs].
    split; [rewrite (I.registers _ _ aligned) by reflexivity; exact zero|].
    intros r member. rewrite (I.registers _ _ aligned) by (apply V.fits in member; lia). now apply valid_regs.
  - rewrite (unique _ _ _ _ steps _ finished). exact (stable _ _ holds rel).
Qed.

Definition same_exit i s args t :=
  S.exit i args s t /\ I.stack_agreement s t.

Lemma stable i s args t u : same_exit i s args t -> I.aligned t u -> same_exit i s args u.
Proof.
  intros [out mem] [loc regs ret state stack]. split.
  - unfold S.exit in *. unfold PacketExecution.inputs in *.
    rewrite loc, ret, (regs 1), (regs 14), (regs 10), (regs 11), (regs 12), (regs 13)
      by reflexivity. exact out.
  - intros q private. destruct (stack q private) as [byte tag]. rewrite byte, tag. now apply mem.
Qed.

Definition in_stack base := (C.stack + 256 <=? base) && (base + 40 <=? C.top).

Lemma descriptor s t base mode : I.stack_agreement s t -> in_stack base = true ->
  B.decode_descriptor (memory t) base mode = B.decode_descriptor (memory s) base mode.
Proof.
  intros agreement. unfold in_stack. rewrite andb_true_iff, !N.leb_le.
  intros [low high]. apply H.unchanged_descriptor.
  intros k inside. exact (proj1 (agreement (base + k) ltac:(lia))).
Qed.

Theorem restored_metadata i s args t dst pkt :
  S.check i = true -> S.starts i s args -> same_exit i s args t -> pc t = F.raw i ->
  in_stack (H.destination args) = true -> in_stack (H.packet args) = true ->
  B.decode_descriptor (memory s) (H.destination args) true = Some dst ->
  B.decode_descriptor (memory s) (H.packet args) false = Some pkt ->
  PacketExecution.inputs t = Some args /\ H.protected args (memory t) dst pkt /\
  B.descriptor_values (memory t) (H.destination args) true dst /\
  B.descriptor_values (memory t) (H.packet args) false pkt.
Proof.
  intros ok [_ [_ grants]] [[_ [_ [_ outcome]]] agreement] raw dst_in pkt_in d p.
  destruct (E.run_entry_guard args) eqn:guard.
  - split; [exact (proj1 (proj2 outcome))|].
    apply B.caller_stores_establish_entry; [exact guard |exact (PacketGuardExecution.bounded _ _ grants)| |].
    + exact (eq_trans (descriptor _ _ _ true agreement dst_in) d).
    + exact (eq_trans (descriptor _ _ _ false agreement pkt_in) p).
  - destruct (S.layout _ ok) as [_ [beyond _]].
    destruct outcome as [returned _]. unfold F.body, F.guard in beyond. lia.
Qed.

Definition interruptible i :=
  forall s args, S.starts i s args -> V.legal s ->
  exists rows last,
    Steps (F.linked i) s rows last /\ S.inside i rows /\ (length rows <= 74)%nat /\
    PacketExecution.transfers rows = [] /\
    forall n, resumed n (F.linked i) s rows last (same_exit i s args).

Theorem all_cuts i : S.check i = true -> interruptible i.
Proof.
  intros ok s args starts valid_bank.
  destruct (S.dispatch _ _ _ ok starts) as [rows [last [path [limit out]]]].
  destruct (S.safe _ _ _ _ path) as [steps [within [quiet [mem tags_same]]]].
  exists rows, last. split; [exact steps|]. split; [exact within|]. split; [exact limit|].
  split; [exact quiet|]. intro n.
  apply (through_switches _ _ (stable i s args) n _ _ _ valid_bank steps).
  - rewrite quiet. constructor.
  - split; [exact out|]. intros q private. now rewrite mem, tags_same.
Qed.

End PacketSentrySwitch.
