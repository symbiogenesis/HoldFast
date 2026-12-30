(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith Lia.
Require Import packet_steps packet_execution packet_callback packet_callback_privacy
  packet_interruption packet_startup packet_roundtrip packet_scratch.
Import ListNotations.

(* Compare the two orders of an isolated callback and the remaining
   linked instructions. The switcher's own saves and erasure have a
   [separate proof](packet_interruption.v#suspend_prefix). *)
Module PacketCallbackOrder.
Import PacketSteps PacketExecution.
Module K := PacketCallback.
Module P := PacketCallbackPrivacy.
Module J := PacketRoundtrip.
Module I := PacketInterruption.
Module U := PacketStartup.
Module D := U.D.
Local Open Scope N_scope.

Definition install s u :=
  machine (pc s) (bank s) (memory u) (tags u) (returns s) (stopped s).

Definition same_memory x y :=
  forall q, B.last_write (memory x) q = B.last_write (memory y) q /\ tags x (q/8) = tags y (q/8).

Lemma external text s rows t :
  Steps text s rows t -> Forall I.local_access (transfers rows) ->
  I.unaffected s t /\ P.external s t.
Proof.
  intros path local.
  destruct (I.replay _ _ _ _ path local s (U.self s)) as [v [steps [_ preserved]]].
  rewrite (U.T.unique _ _ _ _ path _ steps) in preserved. split; [assumption|].
  intros q far. apply preserved. unfold K.outside in far. lia.
Qed.

Definition ordering text s rows t (post : B.Stores -> Prop) :=
  forall regs waiting code log u,
    K.admitted (P.startup s regs) waiting -> K.Trace code (P.startup s regs) log u ->
    exists x y,
      K.Trace code (P.startup t regs) log x /\ P.same u x /\
      Steps text (install s u) rows y /\ I.aligned t y /\
      same_memory x y /\ post (memory x) /\ post (memory y).

Theorem commute text s rows t (post : B.Stores -> Prop) :
  Steps text s rows t -> Forall I.local_access (transfers rows) ->
  (forall v, I.stack_agreement t v -> post (memory v)) ->
  ordering text s rows t post.
Proof.
  intros path local release regs waiting code log u checked observed.
  destruct (external _ _ _ _ path local) as [stable outside].
  destruct (K.isolation _ _ _ _ _ checked observed) as [_ [_ [early _]]].
  destruct (P.indistinguishable s t outside regs waiting) as [check_eq runs].
  destruct (proj2 (runs checked code log) u observed) as [x [other [same _]]].
  assert (permitted : K.admitted (P.startup t regs) waiting).
  { destruct checked as [fixed start]. split; [exact fixed|now rewrite <- check_eq]. }
  destruct (K.isolation _ _ _ _ _ permitted other) as [_ [_ [late _]]].
  assert (aligned : I.aligned s (install s u)).
  { constructor; try reflexivity. intros q inside. exact (early q ltac:(lia)). }
  destruct (I.replay _ _ _ _ path local _ aligned) as [y [replayed [match_t unaffected]]].
  exists x,y. split; [exact other|]. split; [exact same|]. split; [exact replayed|].
  split; [exact match_t|]. split.
  - intros q.
    destruct (N.le_gt_cases C.stack q) as [low|low].
    + destruct (N.lt_ge_cases q C.top) as [high|high].
      * destruct (late q ltac:(lia)) as [byte tag]. cbn [P.startup memory tags] in byte, tag.
        rewrite byte, tag.
        destruct (N.le_gt_cases (C.stack+256) q) as [active|reserved].
        -- destruct (I.bytes_and_tags _ _ match_t q ltac:(lia)) as [bytes caps]. now rewrite bytes, caps.
        -- destruct (stable q ltac:(lia)) as [before a].
           destruct (early q ltac:(lia)) as [during b].
           destruct (unaffected q ltac:(lia)) as [after c].
           cbn [P.startup install memory tags] in *. now rewrite before, a, after, c, during, b.
      * destruct (P.frame _ _ same q ltac:(now right)) as [byte tag].
        destruct (unaffected q ltac:(now right)) as [bytes caps]. now rewrite byte, tag, bytes, caps.
    + destruct (P.frame _ _ same q ltac:(now left)) as [byte tag].
      destruct (unaffected q ltac:(left; lia)) as [bytes caps]. now rewrite byte, tag, bytes, caps.
  - split; apply release; [intros q inside; exact (late q ltac:(lia))|exact (I.bytes_and_tags _ _ match_t)].
Qed.


(* Each interruption can run different code, pass different registers
   and stop after any finite prefix. The callback bank is private to
   that invocation. Every callback inherits the previous writes. *)
Record Call := call {
  registers : N -> C.Value;
  waiting : list K.A.Bank;
  program : list N;
  observations : list Sample
}.

Definition invokes s c u :=
  let a := P.startup s (registers c) in
  K.admitted a (waiting c) /\ K.Trace (program c) a (observations c) u.

Inductive Serial : Machine -> list Call -> Machine -> Prop :=
| NoCalls s : Serial s [] s
| OneCall s c u later v : invokes s c u -> Serial u later v -> Serial s (c::later) v.

Inductive Mixed text : Machine -> list Sample -> list Call -> Machine -> Prop :=
| Finish s rows t : Steps text s rows t -> Mixed text s rows [] t
| Insert s first cut c u rest later v :
    Steps text s first cut -> invokes cut c u -> Mixed text (install cut u) rest later v ->
    Mixed text s (first ++ rest) (c::later) v.

Lemma carry s c u t :
  invokes s c u -> same_memory t s -> exists v, invokes t c v /\ same_memory v u.
Proof.
  intros [entry run] equal.
  destruct (P.indistinguishable s t (fun q _ => equal q) (registers c) (waiting c))
    as [check_eq replay].
  destruct (proj2 (replay entry _ _) _ run) as [v [steps [same _]]].
  assert (other : K.admitted (P.startup t (registers c)) (waiting c)).
  { split; [exact (proj1 entry)|now rewrite <- check_eq; apply entry]. }
  exists v. split; [exact (conj other steps)|]. intros q.
  destruct (N.le_gt_cases C.stack q) as [low|low]; [|apply (P.frame _ _ same); now left].
  destruct (N.lt_ge_cases q C.top) as [high|high]; [|apply (P.frame _ _ same); now right].
  destruct (K.isolation _ _ _ _ _ entry run) as [_ [_ [early _]]].
  destruct (K.isolation _ _ _ _ _ other steps) as [_ [_ [late _]]].
  destruct (early q ltac:(lia)) as [a b]. destruct (late q ltac:(lia)) as [x y].
  rewrite a,b,x,y. apply equal.
Qed.

Lemma transport s calls u :
  Serial s calls u -> forall t, same_memory t s -> exists v, Serial t calls v /\ same_memory v u.
Proof.
  induction 1 as [s|s c u later v first rest ih]; intros t equal.
  - exists t. split; [constructor|exact equal].
  - destruct (carry _ _ _ _ first equal) as [x [invoke same]].
    destruct (ih _ same) as [y [tail last]]. exists y. split; [econstructor; eauto|exact last].
Qed.

Theorem serialize text s rows calls v :
  Mixed text s rows calls v -> Forall I.local_access (transfers rows) ->
  forall t, Steps text s rows t ->
    I.aligned t v /\ exists u, Serial t calls u /\ same_memory u v.
Proof.
  induction 1 as [s rows last run|s first cut c u rest later v prefix invoke more ih];
    intros local t path.
  - rewrite (U.T.unique _ _ _ _ run _ path). split; [apply U.self|].
    exists last. split; [constructor|intros; now split].
  - destruct (I.split_execution _ _ _ _ path first rest eq_refl) as [mid [pre suffix]].
    rewrite (U.T.unique _ _ _ _ prefix _ pre) in suffix.
    unfold transfers in local. rewrite flat_map_app, Forall_app in local. destruct local as [_ safe].
    destruct invoke as [accepted callback].
    destruct (commute _ _ _ _ (fun _ => True) suffix safe (fun _ _ => Logic.I)
      _ _ _ _ _ accepted callback) as [x [y [observed [_ [replayed [aligned [bytes _]]]]]]].
    destruct (ih safe y replayed) as [last [z [serial history]]].
    destruct (transport _ _ _ serial x bytes) as [finish [tail eq]].
    split; [exact (U.trans _ _ _ aligned last)|]. exists finish. split.
    + eapply OneCall; [|exact tail]. split; [|exact observed].
      split; [exact (proj1 accepted)|].
      rewrite <- (proj1 (P.indistinguishable _ _ (proj2 (external _ _ _ _ suffix safe))
        (registers c) (waiting c))). exact (proj2 accepted).
    + intro q. destruct (eq q) as [a b]. rewrite a,b. apply history.
Qed.

Definition schedules text s rows t (post : B.Stores -> Prop) :=
  ordering text s rows t post /\
  forall calls v, Mixed text s rows calls v ->
    I.aligned t v /\ post (memory v) /\
    exists u, Serial t calls u /\ same_memory u v /\ post (memory u).

Theorem sequences text s rows t (post : B.Stores -> Prop) :
  Steps text s rows t -> Forall I.local_access (transfers rows) ->
  (forall v, I.stack_agreement t v -> post (memory v)) ->
  schedules text s rows t post.
Proof.
  intros path local release. split; [now apply commute|].
  intros calls v runs. destruct (serialize _ _ _ _ _ runs local _ path) as [last [u [serial same]]].
  pose proof (I.bytes_and_tags _ _ last) as final.
  split; [assumption|]. split; [now apply release|].
  exists u. split; [exact serial|]. split; [exact same|].
  apply release. intros q active. destruct (same q) as [a b]. rewrite a,b. now apply final.
Qed.
Definition transaction p := prefix p ++ checks p ++ body p.

(* Compare order at each retirement from the first caller word through
   the validator's return PC. Callback memory may contain initialized
   bytes and dormant spills left by prior calls. *)
Definition serializable execute i log a m es :=
  exists p dst pkt,
    agrees i true log a m es p /\ J.M.prepare a m = Some (dst,pkt) /\
    forall prior old saved before after,
      transaction p = before ++ after ->
      exists cut t, Steps (F.linked i) (D.previous prior old saved) before cut /\
        Steps (F.linked i) cut after t /\ pc t = F.resume i /\
        schedules (F.linked i) cut after t (J.Q.postcondition execute a m dst pkt).

Theorem linked i a m log es model execute words :
  U.witness i = Some a -> J.W.policy i a m words ->
  delivered model execute i log a m es -> PacketScratch.funded i a m = true ->
  serializable execute i log a m es.
Proof.
  intros init policy [_ [p [dst [pkt [ev [matching [prepared result]]]]]]] funded.
  exists p,dst,pkt. split; [exact matching|]. split; [exact prepared|].
  intros prior old saved before after split_point.
  destruct matching as [[start_path [_ [guard_path [_ [body_path [returned_pc _]]]]]]
    [_ [_ [_ [_ [quiet _]]]]]].
  pose proof (compose _ _ _ _ _ _ start_path (compose _ _ _ _ _ _ guard_path body_path)) as complete.
  destruct (D.replay _ _ _ _ _ complete _ (D.starting prior old saved)) as [t [run more]].
  destruct (I.split_execution _ _ _ _ run _ _ split_point) as [cut [pre suffix]].
  exists cut,t. split; [exact pre|]. split; [exact suffix|].
  split; [now rewrite (D.at_pc _ _ _ more)|]. apply sequences; [exact suffix| |].
  - assert (local : Forall I.local_access (transfers (transaction p))).
    { pose proof (U.boot _ _ init) as before_entry. rewrite (proj1 (U.opened _ _ _ ev)) in before_entry.
      unfold transaction, transfers. rewrite !flat_map_app. fold (transfers (checks p)).
      rewrite quiet. cbn [app]. apply Forall_app. split.
      - exact (U.stack_writes _ _ (proj1 before_entry)).
      - exact (J.body_local _ _ _ _ _ policy ev funded). }
    rewrite split_point in local. unfold transfers in local.
    now rewrite flat_map_app, Forall_app in local.
  - intros v frame. eapply J.extend; [|exact result].
    intros q value member defined.
    rewrite (proj1 (frame q (J.W.disjoint_window _ _ _ _ policy q member))), (D.bytes _ _ _ more).
    now apply D.byte.
Qed.

Definition rejected i log a m :=
  exists p, agrees i false log a m [] p /\ body p = [] /\ transfers (checks p) = [] /\
    forall prior old saved,
      let s := D.previous prior old saved in
      let rows := prefix p ++ checks p in
      exists t, Steps (F.linked i) s rows t /\
        forall calls v, Mixed (F.linked i) s rows calls v ->
          pc v = F.resume i /\ bank v 10 = C.Scalar 1 /\ returns v = tl (returns (entry p)) /\
          exists u, Serial t calls u /\ same_memory u v.

Theorem refusal i log a m : U.refused i log a m -> rejected i log a m.
Proof.
  intros [p [agreement [cross [empty _]]]].
  destruct cross as [setup [_ [_ [quiet [_ [_ [_ [_ [status restored]]]]]]]]].
  exists p. split; [exact agreement|]. split; [exact empty|]. split; [exact quiet|].
  intros prior old saved s rows.
  destruct agreement as [[startup [_ [guard [here _]]]] _].
  destruct (D.replay _ _ _ _ _ (compose _ _ _ _ _ _ startup guard) _ (D.starting prior old saved))
    as [t [steps more]].
  exists t. split; [exact steps|]. intros calls v mixed.
  assert (local : Forall I.local_access (transfers rows)).
  { unfold rows, transfers. rewrite flat_map_app. fold (transfers (checks p)).
    rewrite quiet, app_nil_r. exact (U.stack_writes _ _ setup). }
  destruct (serialize _ _ _ _ _ mixed local _ steps) as [same order].
  rewrite (I.position _ _ same), (I.shadow _ _ same), (I.registers _ _ same) by reflexivity.
  rewrite (D.at_pc _ _ _ more), (D.links _ _ _ more).
  split; [exact here|]. split; [destruct (D.registers _ _ _ more 10); congruence|now split].
Qed.

End PacketCallbackOrder.
