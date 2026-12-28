(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith Lia.
Require Import packet_steps packet_execution packet_guard_execution.
Import ListNotations.

(* Start at the [four sentry words](packet_image_flow.v#sentry) with the
   caller's own bank and continuation stack. They must establish the link
   and guard PC even if the old link and sentry registers are arbitrary. *)
Module PacketSentry.
Import PacketSteps.
Module G := PacketGuardExecution.
Module E := C.E.
Module L := B.L.
Local Open Scope N_scope.

Definition local_pc i p :=
  ((F.site i <=? p) && (p <? F.resume i)) || G.local_pc i p.

Inductive Route i : Machine -> list Sample -> Machine -> Prop :=
| Arrived s : Route i s [] s
| Next s w es t rest last :
    local_pc i (pc s) = true ->
    stopped s = false ->
    fetch (F.linked i) (pc s) = Some w ->
    execute s w = Some (es, t) ->
    flat_map PacketExecution.access es = [] ->
    memory t = memory s -> tags t = tags s ->
    Route i t rest last ->
    Route i s (retired (pc s) w es :: rest) last.

Lemma guard_route i original s rows last :
  G.Path i original s rows last -> G.fixed i original last -> Route i s rows last.
Proof.
  intros path. induction path as [s|s w es t rest u loc safe word step quiet tail ih];
    intros finish; [constructor|].
  assert (mid : G.fixed i original t) by (inversion tail; subst; assumption).
  destruct safe as [bytes [caps [_ [ready _]]]]. destruct mid as [next_bytes [next_caps _]].
  econstructor; [apply orb_true_iff; now right|exact ready|exact word|exact step|exact quiet|congruence|congruence|auto].
Qed.

Lemma join i s rows t rest u :
  Route i s rows t -> Route i t rest u -> Route i s (rows ++ rest) u.
Proof. intros path later. induction path; [exact later|cbn [app]; econstructor; eauto]. Qed.

Definition shift w :=
  G.ordinary w && (F.bits w 0 7 =? 0x5b) &&
  negb (w =? 0x700e7) && negb (w =? 0x8067) && negb (w =? 0x03c4805b) &&
  (F.bits w 7 5 =? 14) && (F.bits w 15 5 =? 14) && (N.land w 0x707f =? 0x105b).

Definition check i :=
  let site := F.site i in
  let text := F.linked i in
  G.check i && (F.body i <=? F.raw i) && (site <? 2^36) &&
  (F.guard i <? 2^36) && (F.resume i <? 2^36) &&
  match fetch text site, fetch text (site+4), fetch text (site+8), fetch text (site+12) with
  | Some first, Some w, Some seal, Some call =>
    (first =? 0x717) && shift w &&
    (C.advance site (C.signed 12 (F.bits w 20 12)) =? F.guard i) &&
    (seal =? 0xff17075b) && (call =? 0x700e7)
  | _, _, _, _ => false
  end.

Definition put s loc rs rd v :=
  machine loc (replace (bank s) rd v) (memory s) (tags s) rs false.
Definition effect rd v := [Register rd (tag v) (packed v)].

Lemma increment s w addr to :
  shift w = true -> bank s 14 = C.Code addr ->
  C.advance addr (C.signed 12 (F.bits w 20 12)) = to ->
  to < 2^36 ->
  execute s w = Some (effect 14 (C.Code to), put s (pc s+4) (returns s) 14 (C.Code to)).
Proof.
  unfold shift, G.ordinary. rewrite !andb_true_iff, !negb_true_iff, !N.eqb_eq.
  intros [[[[[[[kind op] jalr] ret] special] rd] source] form] code move bound.
  unfold execute. cbv zeta. rewrite kind, op, jalr, ret, special, rd, source, code.
  unfold compute. cbv zeta. rewrite form, N.eqb_refl. cbn [cursor]. rewrite move.
  unfold write. cbn [valid cursor]. rewrite (proj2 (N.ltb_lt _ _) bound). reflexivity.
Qed.

Lemma site_pc i p : p < 16 -> local_pc i (F.site i + p) = true.
Proof.
  intros offset. unfold local_pc. apply orb_true_iff. left. unfold F.resume.
  rewrite andb_true_iff, N.leb_le, N.ltb_lt. lia.
Qed.

Theorem enter i s args :
  check i = true -> pc s = F.site i -> stopped s = false -> G.supplied s args ->
  exists rows entry,
    Route i s rows entry /\ length rows = 4%nat /\
    G.starts i entry args (returns s) /\ bank entry 14 = C.Sentry (F.guard i) /\
    forall q, q <> 1 -> q <> 14 -> bank entry q = bank s q.
Proof.
  unfold check. cbv zeta. rewrite !andb_true_iff, !N.ltb_lt.
  intros [[[[[_ _] small] fits] back] layout] here active [zero values].
  destruct (fetch (F.linked i) (F.site i)) as [first|] eqn:init; [|discriminate].
  destruct (fetch (F.linked i) (F.site i+4)) as [w|] eqn:move; [|discriminate].
  destruct (fetch (F.linked i) (F.site i+8)) as [seal|] eqn:close; [|discriminate].
  destruct (fetch (F.linked i) (F.site i+12)) as [call|] eqn:invoke; [|discriminate].
  rewrite !andb_true_iff, !N.eqb_eq in layout.
  destruct layout as [[[[-> decode] offset] ->] ->].
  set (site := F.site i) in *.
  set (a := put s (site + 4) (returns s) 14 (C.Code site)).
  set (b := put a (site + 8) (returns s) 14 (C.Code (F.guard i))).
  set (c := put b (site + 12) (returns s) 14 (C.Sentry (F.guard i))).
  set (entry := put c (F.guard i) (F.resume i :: returns s) 1 (C.Link (F.resume i))).
  assert (one : execute s 0x717 = Some (effect 14 (C.Code site), a)).
  { change (write s (pc s + 4) (returns s) 14 (C.Code (C.advance (pc s) 0)) =
        Some (effect 14 (C.Code site), a)).
    unfold C.advance. rewrite here, N.add_0_r, N.mod_small by lia.
    unfold write. cbn [valid cursor]. rewrite (proj2 (N.ltb_lt _ _) small). reflexivity. }
  assert (two : execute a w = Some (effect 14 (C.Code (F.guard i)), b)).
  { pose proof (increment a w site (F.guard i) decode eq_refl offset fits) as step.
    change (pc a) with (site+4) in step.
    replace (site + 4 + 4) with (site + 8) in step by lia. exact step. }
  assert (three : execute b 0xff17075b = Some (effect 14 (C.Sentry (F.guard i)), c)).
  { change (write b (site+8+4) (returns s) 14 (C.Sentry (F.guard i)) =
        Some (effect 14 (C.Sentry (F.guard i)), c)).
    replace (site+8+4) with (site+12) by lia.
    unfold write. cbn [valid cursor]. rewrite (proj2 (N.ltb_lt _ _) fits). reflexivity. }
  assert (four : execute c 0x700e7 = Some (effect 1 (C.Link (F.resume i)), entry)).
  { change (write c (F.guard i) ((site+12+4)::returns s) 1 (C.Link (site+12+4)) =
       Some (effect 1 (C.Link (F.resume i)), entry)).
    replace (site+12+4) with (F.resume i) by (unfold F.resume, site; lia).
    unfold write. cbn [valid cursor]. rewrite (proj2 (N.ltb_lt _ _) back). reflexivity. }
  exists [retired (pc s) 0x717 (effect 14 (C.Code site));
          retired (pc a) w (effect 14 (C.Code (F.guard i)));
          retired (pc b) 0xff17075b (effect 14 (C.Sentry (F.guard i)));
          retired (pc c) 0x700e7 (effect 1 (C.Link (F.resume i)))], entry.
  split.
  - econstructor; [rewrite here; rewrite <- (N.add_0_r site); apply site_pc; reflexivity|exact active|
                   now rewrite here|exact one|reflexivity|reflexivity|reflexivity|].
    econstructor; [apply (site_pc i 4); reflexivity|reflexivity|exact move|exact two|reflexivity|reflexivity|reflexivity|].
    econstructor; [apply (site_pc i 8); reflexivity|reflexivity|exact close|exact three|reflexivity|reflexivity|reflexivity|].
    econstructor; [apply (site_pc i 12); reflexivity|reflexivity|exact invoke|exact four|reflexivity|reflexivity|reflexivity|constructor].
  - split; [reflexivity|]. split.
    + split; [reflexivity|]. split; [reflexivity|]. split.
      * split; [exact zero|]. intros arg. specialize (values arg). destruct arg; exact values.
      * split; reflexivity.
    + split; [reflexivity|]. intros q not_link not_sentry.
      unfold entry, c, b, a, put. cbn [bank]. unfold replace.
      now rewrite (proj2 (N.eqb_neq _ _) not_link), (proj2 (N.eqb_neq _ _) not_sentry).
Qed.

Definition inside i rows := Forall (fun r => local_pc i (location r) = true) rows.

Theorem safe i s rows last :
  Route i s rows last ->
  Steps (F.linked i) s rows last /\ inside i rows /\ PacketExecution.transfers rows = [] /\
  memory last = memory s /\ tags last = tags s.
Proof.
  intro route. induction route as
    [s|s w es t rest last loc active word run quiet mem caps tail [steps [local [reads [bytes tags_same]]]]].
  - repeat split; constructor.
  - split; [econstructor; eauto|]. split; [constructor; assumption|].
    split; [|split; congruence].
    unfold PacketExecution.transfers in *. cbn [flat_map effects]. now rewrite quiet, reads.
Qed.

(* Every uninterrupted prefix up to the first outgoing PC is uniquely
   determined, even when the post-call code later revisits this site. *)
Theorem prefix i s rows last :
  Route i s rows last -> local_pc i (pc last) = false ->
  forall seen t,
    Steps (F.linked i) s seen t -> inside i seen ->
    Route i s seen t /\ exists rest, rows = seen ++ rest /\ Route i t rest last.
Proof.
  intros route. induction route as [s|s w es t rest u loc active word step quiet mem caps tail ih];
    intros away seen v path local.
  - inversion path; subst.
    + split; [constructor|exists []; split; [reflexivity|constructor]].
    + inversion local. subst. cbn [location] in *. congruence.
  - inversion path as [|s' w' es' t' rest' v' active' word' step' tail']; subst.
    + split; [constructor|]. eexists. split; [reflexivity|econstructor; eauto].
    + rewrite word in word'. injection word' as <-.
      rewrite step in step'. injection step' as <- <-.
      inversion local; subst.
      destruct (ih away _ _ tail' ltac:(assumption)) as [first [more [joined remaining]]].
      split; [econstructor; eauto|]. exists more. now rewrite joined.
Qed.

Definition exit i args s last :=
  local_pc i (pc last) = false /\
  bank last 1 = C.Link (F.resume i) /\ bank last 14 = C.Sentry (F.guard i) /\
  match E.run_entry_guard args with
  | E.ReachRaw =>
      pc last = F.raw i /\ PacketExecution.inputs last = Some args /\
      returns last = F.resume i :: returns s
  | E.ExitRefuse code =>
      pc last = F.resume i /\ code = 1 /\ bank last 10 = C.Scalar 1 /\ returns last = returns s
  end.

Definition starts i s args :=
  pc s = F.site i /\ stopped s = false /\ G.supplied s args.

Lemma layout i : check i = true ->
  G.check i = true /\ F.body i <= F.raw i /\
  local_pc i (F.resume i) = false /\ local_pc i (F.raw i) = false.
Proof.
  unfold check. cbv zeta. rewrite !andb_true_iff, N.leb_le.
  intros [[[[[accepted raw] _] _] _] _].
  destruct (G.checked_image _ accepted) as [_ [_ [_ [resume [after _]]]]].
  unfold local_pc. rewrite resume, after, N.ltb_irrefl, andb_false_r.
  assert (beyond : (F.raw i <? F.resume i) = false).
  { apply N.ltb_ge. unfold F.body, F.guard in raw. lia. }
  rewrite beyond, andb_false_r. auto.
Qed.

Theorem dispatch i s args :
  check i = true -> starts i s args ->
  exists rows last, Route i s rows last /\ (length rows <= 74)%nat /\ exit i args s last.
Proof.
  intros ok [site [ready grants]].
  destruct (layout i ok) as [checked [_ [resume_out raw_out]]].
  destruct (enter i s args ok site ready grants) as [call [entry [prefix [cost [init [sealed same]]]]]].
  destruct (G.guard i entry args (returns s) checked init)
    as [guard [last [path [budget [fixed arrived]]]]].
  exists (call ++ guard), last.
  split; [eapply join; [exact prefix |exact (guard_route _ _ _ _ _ path fixed)] |].
  split; [rewrite length_app; lia|].
  destruct fixed as [_ [_ [link [_ unchanged]]]].
  assert (saved : bank last 14 = C.Sentry (F.guard i)) by (rewrite unchanged by discriminate; exact sealed).
  unfold exit.
  destruct (E.run_entry_guard args) eqn:outcome.
  - destruct arrived as [at_raw [[_ [_ ret]] passed]].
    destruct init as [_ [_ [_ [_ stack]]]].
    rewrite at_raw, ret, stack, raw_out. pose proof (G.raw_inputs _ _ passed outcome). auto 10.
  - destruct arrived as [status [returned [back value]]]. rewrite returned, resume_out. auto 10.
Qed.

(* The [control-flow projection](packet_image_flow.v#dispatch) consumes
   exactly the return stack obtained by the four words and the guard. *)
Lemma stack i s args last :
  starts i s args -> exit i args s last ->
  forall scratch, pc last :: returns last =
    map fst (F.dispatch i args scratch) ++ returns s.
Proof.
  intros [_ [_ source]] [_ [_ [_ outcome]]] scratch.
  unfold F.dispatch. rewrite <- (C.G.guard_decision _ scratch (G.bounded _ _ source)) in outcome.
  destruct (C.G.run _ _ _).
  - destruct outcome as [target [_ ret]]. now rewrite target, ret.
  - destruct outcome as [target [_ [_ ret]]]. now rewrite target, ret.
Qed.

Definition guarantee i :=
  forall s args, starts i s args ->
  exists rows last,
    Steps (F.linked i) s rows last /\ (length rows <= 74)%nat /\
    inside i rows /\ exit i args s last /\
    (forall scratch, pc last :: returns last = map fst (F.dispatch i args scratch) ++ returns s) /\
    forall seen t, Steps (F.linked i) s seen t -> inside i seen ->
      PacketExecution.transfers seen = [] /\ memory t = memory s /\ tags t = tags s /\
      ((seen = rows /\ t = last) \/
       (local_pc i (pc t) = true /\ exists next u rest, rows = seen ++ next :: rest /\
         Steps (F.linked i) t [next] u /\ Steps (F.linked i) u rest last)).

Theorem progress i : check i = true -> guarantee i.
Proof.
  intros ok s args begins.
  destruct (dispatch i s args ok begins) as [rows [last [route [limit out]]]].
  destruct (safe _ _ _ _ route) as [steps [local _]].
  exists rows, last. split; [exact steps|]. split; [exact limit|]. split; [exact local|].
  split; [exact out|]. split; [exact (stack _ _ _ _ begins out)|].
  intros seen t executed private.
  destruct (prefix _ _ _ _ route (proj1 out) seen t executed private)
    as [first [[|next rest] [eq remaining]]].
  - destruct (safe _ _ _ _ first) as [_ [_ [no_access [mem caps]]]].
    rewrite app_nil_r in eq. inversion remaining; subst. auto 8.
  - destruct (safe _ _ _ _ first) as [_ [_ [no_access [mem caps]]]].
    split; [exact no_access|]. split; [exact mem|]. split; [exact caps|]. right.
    inversion remaining as [|x w es u more y site active word step quiet bytes tags' later]; subst.
    split; [exact site|]. do 3 eexists. split; [reflexivity|].
    split; [econstructor; [exact active|exact word|exact step|constructor]|exact (proj1 (safe _ _ _ _ later))].
Qed.

Theorem first_exit i s args rows last :
  check i = true -> starts i s args ->
  Steps (F.linked i) s rows last -> inside i rows -> local_pc i (pc last) = false ->
  exit i args s last /\ PacketExecution.transfers rows = [] /\
  memory last = memory s /\ tags last = tags s.
Proof.
  intros ok begins steps within outside.
  destruct (progress _ ok _ _ begins) as [trace [t [_ [_ [_ [out [_ prefixes]]]]]]].
  destruct (prefixes _ _ steps within) as [quiet [mem [caps [[-> ->]|[inside_last _]]]]];
    [auto|congruence].
Qed.

(* Descriptor bytes are an explicit input to the proof. The sentry does
   not read them and cannot provide evidence of their initialization. *)
Theorem before_metadata i s args rows last dst pkt :
  check i = true -> starts i s args ->
  Steps (F.linked i) s rows last -> inside i rows -> pc last = F.raw i ->
  B.decode_descriptor (memory s) (E.arg_addr (E.ea_dst args)) true = Some dst ->
  B.decode_descriptor (memory s) (E.arg_addr (E.ea_pkt args)) false = Some pkt ->
  PacketExecution.inputs last = Some args /\ PacketExecution.transfers rows = [] /\
  L.protected_entry_inputs (B.decoded_call args) (B.written (memory last)) dst pkt /\
  (forall field,
    L.descriptor_field_readable (L.argument_capability (B.decoded_argument (E.ea_dst args)))
      (B.written (memory last)) field /\
    L.descriptor_field_readable (L.argument_capability (B.decoded_argument (E.ea_pkt args)))
      (B.written (memory last)) field) /\
  L.backing_access_in_bounds (B.decoded_call args) dst /\
  L.backing_access_in_bounds (B.decoded_call args) pkt /\
  (forall field, L.result_field_writable (B.decoded_call args) field).
Proof.
  intros ok begins steps within reached d p.
  destruct (layout i ok) as [_ [beyond [_ outside]]].
  rewrite <- reached in outside.
  destruct (first_exit _ _ _ _ _ ok begins steps within outside)
    as [[_ [_ [_ outcome]]] [quiet [mem caps]]].
  destruct (E.run_entry_guard args) eqn:decision.
  - destruct outcome as [_ [supplied _]]. split; [exact supplied|]. split; [exact quiet|].
    rewrite mem.
    destruct (B.caller_stores_establish_entry args (memory s) dst pkt decision
      (G.bounded _ _ (proj2 (proj2 begins))) d p) as [protected _].
    destruct (L.protected_entry_metadata_and_backing _ _ _ _ protected) as [fields [dest packet]].
    split; [exact protected|]. split; [exact fields|]. split; [exact dest|].
    split; [exact packet|]. exact (proj1 (L.result_fields_writable_and_disjoint _ _ _ _ protected)).
  - destruct outcome as [returned _]. unfold F.body, F.guard in beyond. lia.
Qed.

End PacketSentry.
