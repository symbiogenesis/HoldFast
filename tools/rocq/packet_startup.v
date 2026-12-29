(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith Lia.
Require Import packet_steps packet_execution packet_guard_execution packet_sentry
  packet_sentry_switch packet_residue packet_registers packet_interruption packet_caller_switch
  packet_guarded_resources packet_history packet_history_claim.
Import ListNotations.

(* Check the [caller's words](../toolchain/packet_protected.py#assembly)
   up to the guard independently of the validator. The only accesses
   permitted before the four sentry instructions are writes to the active
   stack. The argument registers and link must be ready at the guard. *)
Module PacketStartup.
Import PacketSteps PacketExecution.
Module G := PacketGuardExecution.
Module S := PacketSentry.
Module T := PacketSentrySwitch.
Module I := PacketInterruption.
Module W := PacketCallerSwitch.
Module V := PacketRegisters.
Module D := PacketResidue.
Module R := PacketGuardedResources.
Module E := C.E.
Local Open Scope N_scope.

Definition initializes e :=
  match e with
  | H.Read _ _ => false
  | H.Write q _ => (C.stack + 256 <=? q) && (q <? C.top)
  end.

Definition approach i rows :=
  match rev rows with
  | d :: c :: b :: a :: earlier =>
      let site := F.site i in
      (location a =? site) && (location b =? site+4) &&
      (location c =? site+8) && (location d =? site+12) &&
      forallb (fun r => location r <? site) earlier &&
      forallb (fun r => match flat_map access (effects r) with
                         | [] => true | _ => false end) [a;b;c;d] &&
      forallb initializes (transfers rows)
  | _ => false
  end.

Definition witness i :=
  match run (F.linked i) (F.guard i) 2000 start with
  | Some (rows, s) =>
      match bank s 0, bank s 1, bank s 14, returns s with
      | C.Scalar 0, C.Link target, C.Sentry at_guard, ret :: _ =>
          if approach i rows && negb (stopped s) &&
             (target =? F.resume i) && (ret =? F.resume i) && (at_guard =? F.guard i) &&
             forallb (fun r => valid (bank s r)) [10;11;12;13]
          then inputs s else None
      | _, _, _, _ => None
      end
  | None => None
  end.

Lemma boot i a :
  witness i = Some a ->
  match run (F.linked i) (F.guard i) 2000 start with
  | Some (rows, s) =>
      approach i rows = true /\ G.starts i s a (tl (returns s)) /\
      bank s 14 = C.Sentry (F.guard i)
  | None => False
  end.
Proof.
  unfold witness. destruct (run _ _ _ start) as [[rows s]|] eqn:steps; [|discriminate].
  destruct (bank s 0) as [|[|]| | | |] eqn:zero; try discriminate.
  destruct (bank s 1) eqn:link; try discriminate.
  destruct (bank s 14) eqn:sealed; try discriminate.
  destruct (returns s) as [|target rest] eqn:stack; try discriminate.
  destruct (_ && _) eqn:ready; [|discriminate].
  cbn [forallb] in ready.
  rewrite !andb_true_iff, negb_true_iff, !N.eqb_eq in ready.
  destruct ready as [[[[[early live] ->] ->] ->] [ar [res [d [p _]]]]].
  unfold inputs.
  destruct (bank s 10) eqn:a10; try discriminate.
  destruct (bank s 11) eqn:a11; try discriminate.
  destruct (bank s 12) eqn:a12; try discriminate.
  destruct (bank s 13) eqn:a13; try discriminate.
  injection 1 as <-.
  split; [exact early|]. split; [|reflexivity].
  split; [exact (proj2 (sound _ _ _ _ _ _ steps))|]. split; [exact live|].
  split; [|split; [exact link|exact stack]].
  split; [exact zero|].
  intros arg. destruct arg; cbn [C.G.argno C.G.argument]; rewrite ?a10, ?a11, ?a12, ?a13;
    (split; [reflexivity|assumption]).
Qed.

Lemma stack_writes i rows :
  approach i rows = true -> Forall I.local_access (transfers rows).
Proof.
  unfold approach. destruct (rev rows) as [|d [|c [|b [|a earlier]]]]; try discriminate.
  rewrite andb_true_iff, forallb_forall, Forall_forall.
  intros [_ writes] [q v|q v] member; specialize (writes _ member); [discriminate|].
  unfold initializes in writes. now rewrite andb_true_iff, N.leb_le, N.ltb_lt in writes.
Qed.

(* Stop at the first visit to the boundary. A later visit after a
   metadata read cannot substitute for the state on leaving the guard. *)
Lemma first i s rows t :
  S.Route i s rows t -> S.local_pc i (pc t) = false ->
  forall n seen u, run (F.linked i) (pc t) n s = Some (seen,u) -> rows = seen /\ t = u.
Proof.
  induction 1 as [s|s w es next rest last here active fetched step quiet bytes tags_ok later ih];
    intros away n seen u.
  - destruct n; cbn [run]; rewrite N.eqb_refl; now injection 1.
  - assert (different : (pc s =? pc last) = false).
    { apply N.eqb_neq. intro same. now rewrite same, away in here. }
    destruct n; cbn [run]; rewrite different; [discriminate|].
    rewrite active, fetched, step.
    destruct (run _ _ n next) as [[tail end_state]|] eqn:more; [|discriminate].
    injection 1 as <- <-. destruct (ih away _ _ _ more) as [-> ->]. now split.
Qed.

Definition decision a entered :=
  E.run_entry_guard a = if entered : bool then E.ReachRaw else E.ExitRefuse 1.

Definition opening i entered p :=
  run (F.linked i) (F.guard i) 2000 start = Some (prefix p, entry p) /\
  run (F.linked i) (boundary i entered) 2000 (entry p) = Some (checks p, checked p).

Lemma opened i entered p : evaluate i entered = Some p -> opening i entered p.
Proof.
  unfold evaluate. cbv zeta.
  destruct (run _ (F.guard i) _ start) as [[pre s]|] eqn:startup; [|discriminate].
  destruct (run _ (boundary i entered) _ s) as [[seen u]|] eqn:observed; [|discriminate].
  destruct (run _ (F.resume i) _ u) as [[body_rows t]|]; [|discriminate].
  destruct (run _ halt _ t) as [[post last]|]; [|discriminate].
  injection 1 as <-. exact (conj startup observed).
Qed.

Definition crossed i a entered p :=
  approach i (prefix p) = true /\
  S.inside i (checks p) /\ (length (checks p) <= 70)%nat /\
  transfers (checks p) = [] /\
  memory (checked p) = memory (entry p) /\ tags (checked p) = tags (entry p) /\
  bank (checked p) 1 = C.Link (F.resume i) /\
  bank (checked p) 14 = C.Sentry (F.guard i) /\
  if entered : bool then inputs (checked p) = Some a /\ returns (checked p) = returns (entry p)
  else bank (checked p) 10 = C.Scalar 1 /\ returns (checked p) = tl (returns (entry p)).

Theorem cross i a entered p :
  S.check i = true -> witness i = Some a -> decision a entered ->
  opening i entered p -> crossed i a entered p.
Proof.
  intros layout supplied expected [startup observed]. pose proof (boot _ _ supplied) as initial.
  rewrite startup in initial. destruct initial as [ready [starts sentry]].
  destruct (S.layout _ layout) as [ok [_ [resume raw]]].
  destruct (G.guard _ _ _ _ ok starts) as [rows [v [path [limit [fixed out]]]]].
  pose proof (S.guard_route _ _ _ _ _ path fixed) as route.
  destruct (S.safe _ _ _ _ route) as [_ [inside [quiet [mem tags_ok]]]].
  unfold decision in expected. rewrite expected in out.
  assert (target : pc v = boundary i entered).
  { destruct entered; [exact (proj1 out)|exact (proj1 (proj2 out))]. }
  rewrite <- target in observed.
  destruct (first _ _ _ _ route ltac:(rewrite target; destruct entered; assumption) _ _ _ observed)
    as [-> ->].
  destruct fixed as [_ [_ [link [_ same]]]].
  unfold crossed. cbn [prefix entry checks checked].
  split; [exact ready|]. split; [exact inside|]. split; [exact limit|]. split; [exact quiet|].
  split; [exact mem|]. split; [exact tags_ok|]. split; [exact link|].
  split; [rewrite same by discriminate; exact sentry|].
  destruct entered.
  - destruct out as [_ [[_ [_ stack]] grants]]. split; [exact (G.raw_inputs _ _ grants expected)|exact stack].
  - destruct out as [_ [_ [stack status]]]. auto.
Qed.

(* A previous invocation can have arbitrary bytes at every address
   omitted by the caller. Transfer only defined observations, including
   each initialized byte of a descriptor or either represented span. *)
Definition includes a (x y : B.Stores) :=
  forall q value, A.private a q = true ->
    B.last_write x q = Some value -> B.last_write y q = Some value.

Lemma scalar a x y base width bits :
  includes a x y ->
  (forall q, base <= q < base + N.of_nat width -> A.private a q = true) ->
  B.little_endian x base width = Some bits -> B.little_endian y base width = Some bits.
Proof.
  intros more. revert base bits. induction width as [|n ih]; intros base bits within; [auto|].
  cbn [B.little_endian].
  destruct (B.last_write x base) as [v|] eqn:low; [|discriminate].
  destruct (B.little_endian x (base+1) n) as [high|] eqn:rest; [|discriminate].
  rewrite (more _ _ (within base ltac:(lia)) low),
    (ih (base+1) high ltac:(intros; apply within; lia) rest). auto.
Qed.

Lemma description a x y dst pkt :
  includes a x y -> R.describe a x = Some (dst,pkt) -> R.describe a y = Some (dst,pkt).
Proof.
  intros more desc. destruct (R.checked_descriptors _ _ _ _ desc) as [valid _].
  destruct (B.L.destination_descriptor_valid _ _ _ _ valid) as [_ [_ [_ [_ left]]]].
  destruct (B.L.packet_descriptor_valid _ _ _ _ valid) as [_ [_ [_ [_ right]]]].
  assert (same : forall base mode,
    (forall i, i < 36 -> B.written x (base+i)) ->
    (base = R.destination a \/ base = R.packet a) ->
    B.decode_descriptor y base mode = B.decode_descriptor x base mode).
  { intros base mode defined known.
    assert (read : forall off n, off + N.of_nat n <= 36 ->
      B.little_endian y (base+off) n = B.little_endian x (base+off) n).
    { intros off n bound. apply V.read_frame. intros q inside.
      replace q with (base+(q-base)) by lia.
      destruct (defined (q-base) ltac:(lia)) as [v [byte _]].
      rewrite byte. apply more; [apply A.region; lia|exact byte]. }
    pose proof (read 0 8%nat ltac:(lia)) as first_word. rewrite N.add_0_r in first_word.
    unfold B.decode_descriptor. rewrite first_word, !read by lia. reflexivity. }
  unfold R.describe. rewrite (same _ _ left (or_introl eq_refl)), (same _ _ right (or_intror eq_refl)).
  exact desc.
Qed.

Lemma complete a x y layout :
  includes a x y -> B.L.represents E.ARENA_SIZE layout ->
  R.complete a x layout = true -> R.complete a y layout = true.
Proof.
  unfold R.complete. rewrite !forallb_forall.
  intros more rep before i member. specialize (before i member). apply in_seq in member.
  destruct (B.last_write x (R.address a layout i)) as [v|] eqn:byte; [|discriminate].
  assert (local : A.private a (R.address a layout i) = true).
  { apply A.region. left. exact (H.in_arena _ _ _ _ rep (proj2 member)). }
  now rewrite (more _ _ local byte).
Qed.

Theorem initialized a x y dst pkt :
  includes a x y -> R.prepare a x = Some (dst,pkt) ->
  R.prepare a y = Some (dst,pkt) /\
  R.protected a y dst pkt /\
  B.descriptor_values y (R.destination a) true dst /\
  B.descriptor_values y (R.packet a) false pkt /\
  @R.R.initialized (R.bank a dst) y (R.origin a) E.ARENA_SIZE
    (R.snapshot a x dst pkt) (R.octet a x dst).
Proof.
  intros more prepared.
  destruct (R.resource_inputs _ _ _ _ prepared) as [valid [_ [_ [[df [pf [dest packet]]] _]]]].
  unfold R.prepare in prepared |- *.
  destruct (R.describe a x) as [[d p]|] eqn:desc; [|discriminate].
  destruct (_ && _) eqn:covered; [|discriminate]. injection prepared as -> ->.
  apply andb_true_iff in covered as [d_ok p_ok].
  pose proof (description _ _ _ _ _ more desc) as after.
  destruct (R.checked_descriptors _ _ _ _ after) as [safe [d_values p_values]].
  rewrite after, (complete _ _ _ dst more df d_ok), (complete _ _ _ pkt more pf p_ok).
  split; [reflexivity|]. split; [exact safe|]. split; [exact d_values|]. split; [exact p_values|].
  split; [exact df|]. split; [exact pf|].
  assert (load : forall q v, R.origin a <= q < R.origin a + E.ARENA_SIZE ->
      option_map N.to_nat (B.last_write x q) = Some v ->
      option_map N.to_nat (B.last_write y q) = Some v).
  { intros q v bound. destruct (B.last_write x q) as [b|] eqn:value; [|discriminate].
    rewrite (more _ _ (proj2 (A.region _ _) (or_introl bound)) value). auto. }
  split.
  - intros i inside q. destruct (dest i inside) as [w [b small]].
    split; [exact w|]. split; [|exact small].
    exact (load _ _ (H.in_arena _ _ _ _ df inside) b).
  - intros i inside. destruct (packet i inside) as [b small]. split; [|exact small].
    exact (load _ _ (H.in_arena _ _ _ _ pf inside) b).
Qed.

Lemma self s : I.aligned s s.
Proof. constructor; try reflexivity. intros; now split. Qed.

Lemma trans s u v : I.aligned s u -> I.aligned u v -> I.aligned s v.
Proof.
  intros [pc1 rs1 ret1 state1 bytes1] [pc2 rs2 ret2 state2 bytes2]. constructor; try congruence.
  - intros r valid_r. now rewrite rs2, rs1.
  - intros q active. destruct (bytes2 q active) as [b tag]. rewrite b, tag. now apply bytes1.
Qed.

(* A resumed prefix has the same instruction observations, even for
   switches during caller setup, before the arguments are initialized. *)
Theorem switches text s rows t (post : Machine -> Prop) :
  V.legal s -> Steps text s rows t -> Forall I.local_access (transfers rows) ->
  (forall u, I.aligned t u -> post u) ->
  forall n, T.resumed n text s rows t (fun u => I.aligned t u /\ post u).
Proof.
  intros legal path local after n. apply T.through_switches; [|exact legal|exact path|exact local|].
  - intros x y [same _] relates. pose proof (trans _ _ _ same relates) as kept.
    exact (conj kept (after _ kept)).
  - exact (conj (self t) (after _ (self t))).
Qed.

Lemma at_entry i a entered p :
  opening i entered p -> crossed i a entered p ->
  forall prior old saved, (forall r, 2 <= r <= 30 -> valid (prior r) = true) ->
    let initial := D.previous prior old saved in
    let rows := prefix p ++ checks p in
    exists t, Steps (F.linked i) initial rows t /\ D.MoreState old (checked p) t /\
      V.legal t /\ Forall I.local_access (transfers rows).
Proof.
  intros [before guard] [approach_ok [_ [_ [quiet _]]]] prior old saved ok initial rows.
  pose proof (compose _ _ _ _ _ _ (proj1 (sound _ _ _ _ _ _ before))
    (proj1 (sound _ _ _ _ _ _ guard))) as path.
  destruct (D.replay _ _ _ _ _ path _ (D.starting prior old saved)) as [t [run same]].
  exists t. split; [exact run|]. split; [exact same|].
  split; [exact (V.prefix_legal _ _ _ _ run (V.init _ _ _ ok))|].
  unfold rows, transfers. rewrite flat_map_app. unfold transfers in quiet. rewrite quiet, app_nil_r.
  exact (stack_writes _ _ approach_ok).
Qed.

Lemma projected old s t u a :
  D.MoreState old s t -> I.aligned t u -> inputs s = Some a -> inputs u = Some a.
Proof.
  intros prior same. unfold inputs. rewrite !(I.registers _ _ same) by reflexivity.
  pose proof (D.registers _ _ _ prior) as regs.
  do 4 match goal with
  | |- context [C.project (bank t ?r)] =>
      destruct (regs r) as [missing|known];
      [rewrite missing; repeat (destruct (C.project (bank s _)); try discriminate); discriminate
       |rewrite known; clear known]
  end. auto.
Qed.

Definition metadata i a m dst pkt u :=
  pc u = F.raw i /\ inputs u = Some a /\
  bank u 1 = C.Link (F.resume i) /\ bank u 14 = C.Sentry (F.guard i) /\
  R.prepare a (memory u) = Some (dst,pkt) /\
  R.protected a (memory u) dst pkt /\
  B.descriptor_values (memory u) (R.destination a) true dst /\
  B.descriptor_values (memory u) (R.packet a) false pkt /\
  @R.R.initialized (R.bank a dst) (memory u) (R.origin a) E.ARENA_SIZE
    (R.snapshot a m dst pkt) (R.octet a m dst).

Lemma at_raw i a m p words dst pkt old t u :
  opening i true p -> objects a (memory (entry p)) = m ->
  crossed i a true p -> W.policy i a m words ->
  R.prepare a m = Some (dst,pkt) ->
  D.MoreState old (checked p) t -> I.aligned t u -> metadata i a m dst pkt u.
Proof.
  intros [_ run_guard] stores
    [_ [_ [_ [_ [bytes [_ [link [sealed [grants stack]]]]]]]]] policy prepared prior same.
  split; [rewrite (I.position _ _ same), (D.at_pc _ _ _ prior); exact (proj2 (sound _ _ _ _ _ _ run_guard))|].
  split; [exact (projected _ _ _ _ _ prior same grants)|].
  rewrite !(I.registers _ _ same) by reflexivity.
  split; [destruct (D.registers _ _ _ prior 1); congruence|].
  split; [destruct (D.registers _ _ _ prior 14); congruence|].
  apply initialized; [|exact prepared]. intros q value local defined.
  rewrite (proj1 (I.bytes_and_tags _ _ same q (W.disjoint_window _ _ _ _ policy q local))).
  rewrite (D.bytes _ _ _ prior), bytes. apply D.byte.
  now rewrite (object_byte a _ _ local), stores.
Qed.

(* This check stops at the raw PC. Neither the validator's behavior nor a
   successful postcondition is needed to justify its first read. *)
Definition before i a :=
  match run (F.linked i) (F.guard i) 2000 start with
  | Some (_,s) =>
      match run (F.linked i) (F.raw i) 2000 s with
      | Some _ => Some (objects a (memory s))
      | None => None
      end
  | None => None
  end.

Definition ready i a m :=
  exists p dst pkt, opening i true p /\ objects a (memory (entry p)) = m /\ crossed i a true p /\
    R.prepare a m = Some (dst,pkt) /\
    forall prior old saved, (forall r, 2 <= r <= 30 -> valid (prior r) = true) ->
      let initial := D.previous prior old saved in
      let rows := prefix p ++ checks p in
      exists t, Steps (F.linked i) initial rows t /\
        forall n, T.resumed n (F.linked i) initial rows t
          (fun u => I.aligned t u /\ metadata i a m dst pkt u).

Theorem before_metadata i a m words :
  S.check i = true -> witness i = Some a -> W.policy i a m words ->
  P.ready i a m -> before i a = Some m -> ready i a m.
Proof.
  intros layout supplied policy [_ [_ [_ [_ [_ [dst [pkt [prep _]]]]]]]].
  unfold before. destruct (run _ _ _ start) as [[pre s]|] eqn:startup; [|discriminate].
  destruct (run _ _ _ s) as [[seen u]|] eqn:check; [|discriminate].
  injection 1 as stores.
  set (p := path pre s seen u [] u [] u).
  assert (init : opening i true p) by exact (conj startup check).
  assert (decision_ok : decision a true).
  { unfold R.prepare, R.describe in prep. unfold decision.
    destruct (E.run_entry_guard a); [reflexivity|discriminate]. }
  pose proof (cross _ _ _ _ layout supplied decision_ok init) as guard.
  exists p, dst, pkt. split; [exact init|]. split; [exact stores|]. split; [exact guard|]. split; [exact prep|].
  intros prior old saved valid_regs initial rows.
  destruct (at_entry _ _ _ _ init guard prior old saved valid_regs)
    as [t [path [same [legal local]]]].
  exists t. split; [exact path|].
  apply switches; [exact (V.init _ _ _ valid_regs)|exact path|exact local|].
  intro v. exact (at_raw _ _ _ _ _ _ _ _ _ v init stores guard policy prep same).
Qed.

Definition refused i log a m :=
  exists p, agrees i false log a m [] p /\ crossed i a false p /\ body p = [] /\
    forall prior old saved, (forall r, 2 <= r <= 30 -> valid (prior r) = true) ->
      let initial := D.previous prior old saved in
      let rows := prefix p ++ checks p in
      exists t, Steps (F.linked i) initial rows t /\
        forall n, T.resumed n (F.linked i) initial rows t
          (fun u => I.aligned t u /\ pc u = F.resume i /\ bank u 10 = C.Scalar 1 /\
            returns u = tl (returns (entry p))).

Theorem refusal i log a m :
  S.check i = true -> witness i = Some a -> decision a false ->
  project i false = Some (report log a m [] m) -> refused i log a m.
Proof.
  intros layout supplied decision_ok exact_run.
  destruct (evidence i false log a m [] exact_run) as [p [ev matching]].
  pose proof (opened _ _ _ ev) as init.
  pose proof (cross _ _ _ _ layout supplied decision_ok init) as guard.
  exists p. split; [exact matching|]. split; [exact guard|].
  pose proof matching as [[_ [_ [_ [here _]]]] [_ [_ [_ [_ [_ [_ [_ [_ reject]]]]]]]]].
  split; [exact (proj1 (reject eq_refl))|]. intros prior old saved valid_regs initial rows.
  destruct (at_entry _ _ _ _ init guard prior old saved valid_regs)
    as [t [path [same [legal local]]]].
  exists t. split; [exact path|].
  apply switches; [exact (V.init _ _ _ valid_regs)|exact path|exact local|].
  intros u kept. destruct guard as [_ [_ [_ [_ [_ [_ [_ [_ [status stack]]]]]]]]].
  rewrite (I.position _ _ kept), (I.shadow _ _ kept), (I.registers _ _ kept) by reflexivity.
  rewrite (D.at_pc _ _ _ same), (D.links _ _ _ same).
  split; [exact here|]. split; [destruct (D.registers _ _ _ same 10); congruence|exact stack].
Qed.

End PacketStartup.
