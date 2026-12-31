(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import packet_steps packet_execution packet_residue packet_registers packet_scrub
  packet_interruption packet_callback_order packet_callback_privacy packet_schedule
  packet_progress packet_physical_stack.
Import ListNotations.

(* Protect the eight-byte host verdict even after the validator has
   returned, through caller teardown and the last possible switch. *)
Module PacketVerdict.
Import PacketSteps PacketExecution.
Module V := PacketRegisters.
Module Z := PacketScrub.
Module O := PacketCallbackOrder.
Module S := PacketSchedule.
Module P := PacketPhysicalStack.
Module G := PacketProgress.
Local Open Scope N_scope.

Definition private e := C.stack <= A.address e < C.stack + 256.
Definition confined es := Forall private (flat_map access es).

Lemma bytes make n q bits :
  (forall a v, A.address (make a v) = a) ->
  C.stack <= q -> q + N.of_nat n <= C.stack + 256 ->
  Forall private (expand make q n bits).
Proof.
  intros at_q. revert q bits. induction n as [|n ih]; intros q bits low high; [constructor|].
  cbn [expand]. constructor; [unfold private; rewrite at_q; lia|apply ih; lia].
Qed.

Definition transfer w :=
  forall s es t, bank s 31 = V.window -> execute s w = Some (es,t) ->
    confined es /\ bank t 31 = V.window.

Lemma store r s v cap es t :
  r < 32 -> bank s 31 = V.window -> V.storing s (V.S.slot r) v cap = Some (es,t) ->
  confined es /\ bank t 31 = V.window.
Proof.
  intros within base. unfold V.storing. destruct (_ && _); [|discriminate].
  unfold store_value. injection 1 as <- <-. split; [|exact base].
  exact (bytes H.Write 8 (V.S.slot r) (packed v mod 2^64)
    (fun _ _ => eq_refl) ltac:(unfold V.S.slot; lia) ltac:(unfold V.S.slot; lia)).
Qed.

Lemma spill r cap : In r V.indices -> transfer (V.spill r cap).
Proof.
  intros member s es t base. rewrite V.decode_store by assumption.
  apply store; [apply V.fits in member; lia|assumption].
Qed.

Lemma scrub r : In r Z.indices -> transfer (Z.zero r).
Proof.
  intros member s es t base. rewrite Z.decode_store by assumption.
  apply store; [now apply Z.fits|assumption].
Qed.

Lemma loaded r s width bits v es t :
  In r V.indices -> bank s 31 = V.window -> width = 8 ->
  PacketSteps.loaded s r (V.S.slot r) width bits v = Some (es,t) ->
  confined es /\ bank t 31 = V.window.
Proof.
  intros member base ->. apply V.fits in member. unfold PacketSteps.loaded, write.
  destruct (valid v); [|discriminate]. destruct (N.eqb_spec r 0); [lia|].
  injection 1 as <- <-. split.
  - exact (bytes H.Read 8 (V.S.slot r) bits
      (fun _ _ => eq_refl) ltac:(unfold V.S.slot; lia) ltac:(unfold V.S.slot; lia)).
  - cbn [bank]. unfold replace. destruct (N.eqb_spec 31 r); [lia|exact base].
Qed.

Lemma fill r cap : In r V.indices -> transfer (V.fill r cap).
Proof.
  intros member s es t base. rewrite V.decode_load by assumption. unfold read.
  destruct (B.little_endian _ _ _); [|discriminate]. destruct cap; [destruct (_ && _)|];
    try discriminate; apply loaded; auto.
Qed.

Definition quiet w := forall s es t, execute s w = Some (es,t) -> confined es.

Lemma clear r : In r (31 :: V.indices) -> quiet (V.clear r).
Proof.
  intros member s es t. rewrite V.decode_clear by assumption. injection 1 as <- <-. constructor.
Qed.

Lemma sweep text s rows t :
  Steps text s rows t ->
  forall first last, map word rows = first ++ last ->
  Forall transfer first -> Forall quiet last ->
  (first <> [] -> bank s 31 = V.window) -> Forall private (transfers rows).
Proof.
  induction 1 as [s|s w es t tail u _ _ step _ ih]; intros first last eq front end_ok base; [constructor|].
  cbn [transfers flat_map effects]. apply Forall_app.
  destruct first as [|x xs].
  - cbn [map word app] in eq. subst last. split.
    + exact (Forall_inv end_ok _ _ _ step).
    + apply (ih [] (map word tail)); [reflexivity|constructor|now apply Forall_inv_tail in end_ok|contradiction].
  - injection eq as <- same.
    destruct (Forall_inv front _ _ _ (base ltac:(discriminate)) step) as [local window].
    split; [exact local|]. eapply ih; [exact same|now apply Forall_inv_tail in front|assumption|auto].
Qed.

Lemma save_window s rows t : S.block (S.save s) s rows t -> Forall private (transfers rows).
Proof.
  intros [steps code]. unfold S.save, V.save_code, V.spilling in code.
  eapply sweep; [exact steps|exact code| | |intros; reflexivity].
  - apply Forall_map, Forall_forall. intros r member. now apply spill.
  - apply Forall_map, Forall_forall. intros r member. now apply clear.
Qed.

Lemma load_window s u rows t : S.block (S.load s) u rows t -> Forall private (transfers rows).
Proof.
  intros [steps code]. rewrite <- (app_nil_r (S.load s)) in code.
  eapply sweep; [exact steps|exact code| |constructor|intros; reflexivity].
  apply Forall_map, Forall_forall. intros r member. now apply fill.
Qed.

Lemma scrub_window s rows t : S.block Z.code s rows t -> Forall private (transfers rows).
Proof.
  intros [steps code]. rewrite <- (app_nil_r Z.code) in code.
  eapply sweep; [exact steps|exact code| |constructor|intros; reflexivity].
  apply Forall_map, Forall_forall. intros r member. now apply scrub.
Qed.

Definition outside e := A.address e < host \/ host + 8 <= A.address e.
Definition isolated rows := Forall outside (transfers rows).
Definition free c := forallb (fun e => (A.address e <? host) || (host + 8 <=? A.address e))
                        (transfers (O.observations c)).
Definition check_plan n x plan :=
  if forallb (fun pair => free (snd pair)) plan then S.check n x plan else None.

Lemma join first last : isolated (first ++ last) <-> isolated first /\ isolated last.
Proof. unfold isolated, transfers. now rewrite flat_map_app, Forall_app. Qed.

Lemma far rows : Forall private (transfers rows) -> isolated rows.
Proof.
  unfold isolated. rewrite !Forall_forall. intros all e member. specialize (all e member).
  unfold private, C.stack in all. unfold outside, host. lia.
Qed.

Theorem switch s c rows t : S.Switch s c rows t ->
  (free c = true <-> isolated rows).
Proof.
  intros [a b v w first second third saved _ loaded cleared].
  rewrite !join. pose proof (far _ (save_window _ _ _ saved)) as before.
  pose proof (far _ (load_window _ _ _ _ loaded)) as after.
  pose proof (far _ (scrub_window _ _ _ cleared)) as last.
  assert (eq : free c = true <-> isolated (O.observations c)).
  { unfold free, isolated. rewrite forallb_forall, Forall_forall.
    split; intros h e member; specialize (h e member); unfold outside in *;
      now rewrite orb_true_iff, N.ltb_lt, N.leb_le in *. }
  tauto.
Qed.

Theorem schedule text plan :
  forall s linked log v, S.visit text plan s linked log v ->
  (isolated log <-> isolated linked /\ forallb (fun pair => free (snd pair)) plan = true).
Proof.
  induction plan as [|[n c] tail ih]; intros s linked log v visit.
  - destruct visit as [_ ->]. cbn [forallb]. tauto.
  - destruct visit as [_ [a [b [turn [rest [first [trap [later ->]]]]]]]].
    rewrite !join, <- (switch _ _ _ _ trap), (ih _ _ _ _ later).
    assert (split_rows : isolated linked <-> isolated (firstn n linked) /\ isolated (skipn n linked)).
    { now rewrite <- join, firstn_skipn. }
    cbn [forallb snd]. rewrite andb_true_iff. tauto.
Qed.

Definition last := retired (halt - 4) P.verdict [Store host 8 0 1].

Definition published t := stopped t = true /\ pc t = halt /\ returns t = [] /\
  bank t 2 = P.pointer C.top /\ tags t (host/8) = C.Unknown /\
  B.little_endian (memory t) host 8 = Some 1.

Theorem retire text s :
  stopped s = false -> P.released text s ->
  exists t, Steps text s [last] t /\ published t.
Proof.
  intros active [pos [back [stack [dest [msg fetched]]]]].
  assert (done : execute s P.verdict = store_value s host 8 (C.Scalar 1)).
  { change (PacketSteps.transfer s P.verdict 0 (bank s 5) (bank s 31) = store_value s host 8 (C.Scalar 1)).
    now rewrite msg, dest. }
  unfold store_value in done.
  eexists. split.
  - unfold last. rewrite <- pos. econstructor; [exact active|exact fetched|exact done|constructor].
  - unfold published. cbn [stopped pc bank tags returns memory]. rewrite pos, back, stack.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [unfold replace; now rewrite N.eqb_refl|].
    apply V.round_bytes. reflexivity.
Qed.

Definition machine text plan n s :=
  G.phase text plan n s (fun u => G.issue execute text 1 u (@G.Return Machine)).

Definition complete i n :=
  forall prior old saved, (forall r, 2 <= r <= 30 -> valid (prior r) = true) ->
  let s := P.D.previous prior old saved in
  forall plan x, PacketCallbackPrivacy.external s x ->
  ((exists y, check_plan n x plan = Some y) <->
     exists linked log v, length linked = n /\ S.visit (F.linked i) plan s linked log v /\ isolated log) /\
  forall linked log v, length linked = n -> S.visit (F.linked i) plan s linked log v ->
    isolated log ->
    (exists y, check_plan n x plan = Some y /\ PacketCallbackPrivacy.external v y) /\
    S.clean plan s v /\ P.released (F.linked i) v /\
    length (log ++ [last]) = (n + S.work plan + 1)%nat /\
    exists t, G.guaranteed (machine (F.linked i) plan n s) (log ++ [last]) t /\ published t.

Theorem publication i rs bound n :
  P.safe i rs bound n -> complete i n.
Proof.
  intros [rows [u [path [<- [local prefixes]]]]] prior old saved ok s plan x outside_x.
  destruct (P.D.replay _ _ _ _ old path s (P.D.starting prior old saved)) as [v [actual _]].
  pose proof (S.scheduled _ _ _ _ (fun _ => True) (V.init _ _ _ ok) actual local
    (fun _ _ => Logic.I)) as contract.
  destruct (S.decision _ _ _ _ contract plan x outside_x) as [iff_plan all].
  assert (clear : isolated rows).
  { unfold isolated. rewrite Forall_forall in *. intros e member.
    specialize (local e member). unfold PacketInterruption.local_access, C.stack in local.
    unfold outside, host. lia. }
  assert (control : forall linked log t, length linked = length rows ->
    S.visit (F.linked i) plan s linked log t -> isolated log ->
      exists y, check_plan (length rows) x plan = Some y /\ PacketCallbackPrivacy.external t y).
  { intros linked log t count run quiet_log.
    unfold check_plan. rewrite (proj2 (proj1 (schedule _ _ _ _ _ _ run) quiet_log)).
    exact (proj2 (proj2 (proj2 (proj2 (all _ _ _ count run))))). }
  split.
  - split.
    + intros [y yes]. unfold check_plan in yes.
      destruct (forallb _ _) eqn:free_plan; [|discriminate].
      destruct (proj1 iff_plan (ex_intro _ y yes)) as [linked [log [t [count run]]]].
      exists linked,log,t. split; [exact count|]. split; [exact run|].
      apply (schedule _ _ _ _ _ _ run). now rewrite (proj1 (all _ _ _ count run)).
    + intros [linked [log [t [count [run clean]]]]].
      destruct (control _ _ _ count run clean) as [y [yes _]]. now exists y.
  - intros linked log t count run clean.
    split; [now apply (control linked log)|].
    destruct (all _ _ _ count run) as [_ [cost [scrub _]]].
    destruct (prefixes prior old saved ok plan linked log t ltac:(lia) run) as [_ good].
    rewrite count, Nat.sub_diag in good. destruct good as [running [_ returned]].
    split; [exact scrub|]. split; [exact returned|]. split; [now rewrite length_app, cost|].
    destruct (retire _ _ running returned) as [end_state [finish verdict]].
    exists end_state. split; [|exact verdict]. apply G.progress. unfold G.completes, machine.
    rewrite <- count. eapply G.append; [exact (G.replay _ _ _ _ _ _ run _)|].
    exact (G.linked _ _ _ _ finish (@G.Return Machine)).
Qed.

End PacketVerdict.
