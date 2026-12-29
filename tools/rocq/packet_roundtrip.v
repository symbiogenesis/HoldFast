(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import packet_steps packet_execution packet_startup packet_interruption packet_sentry_switch
  packet_registers packet_residue packet_scratch packet_caller_switch packet_guarded_resources
  packet_authored_core packet_history packet_history_claim.
Import ListNotations PacketAuthoredCore.

(* The [caller](packet_startup.v#before_metadata) leaves padding, unused
   arena bytes and the old output unconstrained. Preserve the result on
   any extension of the defined bytes, including after a context switch. *)
Module PacketRoundtrip.
Import PacketSteps PacketExecution.
Module U := PacketStartup.
Module I := PacketInterruption.
Module T := PacketSentrySwitch.
Module W := PacketCallerSwitch.
Module V := PacketRegisters.
Module D := PacketResidue.
Module Q := PacketHistoryClaim.
Module M := PacketGuardedResources.
Module R := M.R.
Module E := C.E.
Local Open Scope N_scope.

Section Return.
Context (a : E.EntryArgs) (x y : B.Stores) (more : U.includes a x y)
        (dst : B.L.Span).
Local Abbreviation mem := (M.bank a dst).
Local Abbreviation arena := (M.origin a).

Lemma read q value :
  arena <= q < arena + E.ARENA_SIZE ->
  @R.load mem x q = Some value -> @R.load mem y q = Some value.
Proof.
  intros bound. cbn [M.bank R.load]. destruct (B.last_write x q) as [v|] eqn:defined; [|discriminate].
  rewrite (more _ _ (proj2 (A.region _ _) (or_introl bound)) defined). auto.
Qed.

Lemma backed layout s :
  @R.backed mem x arena E.ARENA_SIZE layout s -> @R.backed mem y arena E.ARENA_SIZE layout s.
Proof.
  intros [rep [extent [rd loads]]]. split; [exact rep|]. split; [exact extent|]. split; [exact rd|].
  intros i inside q. destruct (loads i inside) as [base [bounds [limit loaded]]].
  exact (conj base (conj bounds (conj limit (read _ _ bounds loaded)))).
Qed.

Context (inp : PacketInput)
        (df : B.L.represents E.ARENA_SIZE (pi_destination inp))
        (pf : B.L.represents E.ARENA_SIZE (pi_packet inp)).

Lemma reuse :
  @R.reuse mem x arena inp R.Caller.restored -> @R.reuse mem y arena inp R.Caller.restored.
Proof.
  intros reused sig i v hi hv q.
  destruct (reused sig i v hi hv) as [next [write [at_byte [_ [kept grant]]]]].
  exists (@R.put mem y q v).
  assert (step : next = @R.put mem x q v /\
    @R.owner_write mem y (R.start arena (pi_destination inp)) (pi_dst_len inp)
      sig R.Caller.restored i v = Some (@R.put mem y q v)).
  { unfold R.owner_write in write |- *. destruct (_ && _); [|discriminate].
    destruct (@R.load mem x _) as [old|] eqn:defined; [|discriminate].
    rewrite (read _ _ (H.in_arena _ _ _ _ df hi) defined).
    destruct R.Caller.restored_reusable as [_ [_ [_ [_ owner]]]].
    rewrite (proj1 (owner _ _ _)) in write |- *. injection write as <-. now split. }
  destruct step as [-> commit]. split; [exact commit|].
  split; [cbn [M.bank R.load R.put B.last_write]; rewrite N.eqb_refl; cbn [option_map]; now rewrite Nat2N.id|].
  split.
  - intros j apart. cbn [M.bank R.load R.put B.last_write].
    now rewrite (proj2 (N.eqb_neq q j) (not_eq_sym apart)).
  - split; [|exact grant]. intros j hj ptr apart. specialize (kept j hj apart).
    cbn [M.bank R.load R.put B.last_write] in kept |- *.
    destruct (q =? ptr) eqn:equal.
    + unfold ptr in equal. rewrite equal in kept. exact kept.
    + unfold ptr in equal. rewrite equal in kept. exact (read _ _ (H.in_arena _ _ _ _ pf hj) kept).
Qed.

Lemma access result :
  @R.access mem x arena E.ARENA_SIZE inp result ->
  @R.access mem y arena E.ARENA_SIZE inp result.
Proof.
  destruct result as [err|[n view]]; [apply reuse|].
  intros [bytes [readonly [reads [writes [close released]]]]].
  split; [exact (backed _ _ bytes)|]. split; [exact readonly|]. split.
  - intros sig i. specialize (reads sig i). unfold R.read_view in reads |- *.
    destruct (Nat.ltb _ _) eqn:hi; [|exact reads]. apply Nat.ltb_lt in hi.
    destruct bytes as [_ [_ [_ loads]]]. destruct (loads i hi) as [_ [inside [_ defined]]].
    replace (R.at_offset (R.start arena (pi_destination inp)) (4+i))
      with (R.at_offset (R.start arena (R.returned_layout (pi_destination inp) (R.decode n))) i)
      in reads |- * by (unfold R.at_offset, R.start, R.returned_layout;
        rewrite Nat2N.inj_add; cbn [Layout.cursor]; lia).
    rewrite defined in reads. rewrite (read _ _ inside defined). exact reads.
  - split.
    + intros sig i v. unfold R.owner_write.
      destruct (_ && _); [|reflexivity]. destruct (@R.load mem y _); reflexivity.
    + exact (conj close (reuse released)).
Qed.

Lemma result_fields exit :
  Q.fields a dst exit x ->
  Q.fields a dst exit y /\
  B.decode_descriptor y (H.P.output a + 16) false =
  B.decode_descriptor x (H.P.output a + 16) false.
Proof.
  intros [values written].
  assert (same : forall q, H.P.output a <= q < H.P.output a + 52 ->
    B.last_write y q = B.last_write x q).
  { intros q here. destruct (written q here) as [v [defined _]].
    rewrite defined. apply more; [apply A.region; lia|exact defined]. }
  split.
  - split.
    + intro field. apply (U.scalar _ _ _ _ _ _ more); [|exact (values field)].
      intros q inside. apply A.region. unfold H.P.output.
      destruct field as [| | | []];
        cbn [Layout.result_field_offset Layout.result_field_width
          Layout.descriptor_field_offset Layout.descriptor_field_width] in inside; lia.
    + intros q bound. unfold B.written. rewrite same by exact bound. exact (written q bound).
  - unfold B.decode_descriptor.
    assert (words : forall base n, H.P.output a <= base -> base + N.of_nat n <= H.P.output a + 52 ->
      B.little_endian y base n = B.little_endian x base n).
    { intros. apply V.read_frame. intros; apply same; lia. }
    rewrite !words by lia. reflexivity.
Qed.
End Return.

Theorem extend a x y execute m dst pkt :
  U.includes a x y ->
  Q.postcondition execute a m dst pkt x -> Q.postcondition execute a m dst pkt y.
Proof.
  intros more. unfold Q.postcondition. cbv zeta. intros [description result].
  destruct (M.checked_descriptors _ _ _ _ description) as [entry _].
  split; [exact (U.description _ _ _ _ _ more description)|].
  destruct (execute _ _) as [[out post]|]; [|contradiction].
  destruct result as [exit [fields [decoded [dest [packet [rights authority]]]]]].
  destruct (result_fields _ _ _ more _ _ fields) as [published view].
  unfold H.P.output in view.
  split; [exact exit|]. split; [exact published|]. split; [rewrite view; exact decoded|].
  split; [exact (backed _ _ _ more _ _ _ dest)|].
  split; [exact (backed _ _ _ more _ _ _ packet)|].
  pose proof (B.L.destination_representation _ _ _ _ entry) as df.
  pose proof (B.L.packet_representation _ _ _ _ entry) as pf.
  exact (conj (access _ _ _ more _ (M.snapshot a m dst pkt) df pf out rights) authority).
Qed.

Lemma body_local i a m p words :
  W.policy i a m words -> evaluate i true = Some p -> PacketScratch.funded i a m = true ->
  Forall I.local_access (transfers (body p)).
Proof.
  intros policy evaluated. unfold PacketScratch.funded. rewrite evaluated, andb_true_iff, forallb_forall.
  intros [_ extra]. apply Forall_forall. intros e event.
  destruct (A.private a (A.address e)) eqn:object.
  - exact (W.disjoint_window _ _ _ _ policy _ object).
  - specialize (extra e ltac:(apply filter_In; split;
        [exact event|unfold PacketScratch.outside; now rewrite object])).
    rewrite andb_true_iff, N.leb_le, N.ltb_lt in extra. unfold I.local_access, C.top in *. lia.
Qed.

Lemma legal s t : V.legal s -> I.aligned s t -> V.legal t.
Proof.
  intros [zero ok] same. split; [now rewrite (I.registers _ _ same) by reflexivity|].
  intros r member. rewrite (I.registers _ _ same) by (apply V.fits in member; lia). now apply ok.
Qed.

(* The same raw state that supplies the initial spans also starts the
   validator. Its return memory, after every permitted resumption, carries
   the [reviewed result and loan claims](packet_history_claim.v#postcondition). *)
Definition finishes execute i a m dst pkt p u (next : Machine -> Prop) :=
  exists v, Steps (F.linked i) u (body p) v /\
    forall n, T.resumed n (F.linked i) u (body p) v
      (fun w => I.aligned v w /\ pc w = F.resume i /\
        Q.postcondition execute a m dst pkt (memory w) /\ next w).

Theorem validator execute i a m dst pkt p words old t u (next : Machine -> Prop) :
  W.policy i a m words ->
  Steps (F.linked i) (checked p) (body p) (returned p) ->
  pc (returned p) = F.resume i ->
  Forall I.local_access (transfers (body p)) ->
  Q.postcondition execute a m dst pkt (memory (returned p)) ->
  V.legal t -> D.MoreState old (checked p) t -> I.aligned t u ->
  (forall w, U.includes a (memory (returned p)) (memory w) ->
    Q.postcondition execute a m dst pkt (memory w) -> next w) ->
  finishes execute i a m dst pkt p u next.
Proof.
  intros policy run done local post ok prior same resume.
  destruct (D.replay _ _ _ _ _ run _ prior) as [returned_t [body_t extension]].
  destruct (I.replay _ _ _ _ body_t local _ same) as [v [path [agreement _]]].
  exists v. split; [exact path|].
  apply U.switches; [exact (legal _ _ ok same)|exact path|exact local|].
  intros w restored. pose proof (U.trans _ _ _ agreement restored) as final.
  split; [now rewrite (I.position _ _ final), (D.at_pc _ _ _ extension)|].
  assert (kept : U.includes a (memory (returned p)) (memory w)).
  { intros q value inside defined.
    rewrite (proj1 (I.bytes_and_tags _ _ final q (W.disjoint_window _ _ _ _ policy q inside))).
    rewrite (D.bytes _ _ _ extension). now apply D.byte. }
  pose proof (extend _ _ _ _ _ _ _ kept post) as result. split; [exact result|now apply resume].
Qed.

(* These are the actual four argument registers that the trusted caller
   can retain when entering the raw validator. *)
Definition held p u := forall r, 10 <= r <= 13 -> bank u r = bank (entry p) r.

Lemma arguments i a p old t u :
  inputs (entry p) = Some a -> U.crossed i a true p ->
  D.MoreState old (checked p) t -> I.aligned t u -> held p u.
Proof.
  intros args [_ [_ [_ [_ [_ [_ [_ [_ [_ [[_ [_ [_ [_ keep]]]] [arena _]]]]]]]]]]] prior same r bound.
  rewrite (I.registers _ _ same) by lia.
  assert (eq : bank (checked p) r = bank (entry p) r).
  { destruct (N.eq_dec r 10) as [->|ne]; [exact arena|apply keep; lia]. }
  destruct (D.registers _ _ _ prior r) as [missing|known]; [|congruence].
  rewrite eq in missing. unfold inputs in args.
  assert (r = 10 \/ r = 11 \/ r = 12 \/ r = 13) as arg by lia.
  destruct arg as [->|[->|[->| ->]]]; rewrite missing in args;
    repeat (destruct (C.project (bank (entry p) _)) in args; try discriminate); discriminate.
Qed.

Definition journey execute i log a m es
    (next : Path -> B.L.Span -> B.L.Span -> Machine -> Prop) :=
  exists p dst pkt,
    agrees i true log a m es p /\ U.crossed i a true p /\
    M.prepare a m = Some (dst,pkt) /\
    forall prior old saved, (forall r, 2 <= r <= 30 -> valid (prior r) = true) ->
      let initial := D.previous prior old saved in
      let rows := prefix p ++ checks p in
      exists t, Steps (F.linked i) initial rows t /\
        forall n, T.resumed n (F.linked i) initial rows t
          (fun u => I.aligned t u /\ U.metadata i a m dst pkt u /\ held p u /\
                    finishes execute i a m dst pkt p u (next p dst pkt)).

Theorem through i a m log es model execute words
    (next : Path -> B.L.Span -> B.L.Span -> Machine -> Prop) :
  U.S.check i = true -> U.witness i = Some a -> W.policy i a m words ->
  delivered model execute i log a m es -> PacketScratch.funded i a m = true ->
  (forall p d pkt, evaluate i true = Some p -> M.prepare a m = Some (d,pkt) ->
    Q.postcondition execute a m d pkt (memory (returned p)) ->
    forall w, U.includes a (memory (returned p)) (memory w) ->
      Q.postcondition execute a m d pkt (memory w) -> next p d pkt w) ->
  journey execute i log a m es next.
Proof.
  intros layout supplied policy [_ [p [dst [pkt [ev [matching [prep post]]]]]]] funded resume.
  assert (decision_ok : U.decision a true).
  { unfold M.prepare, M.describe in prep. unfold U.decision.
    destruct (E.run_entry_guard a); [reflexivity|discriminate]. }
  pose proof (U.opened _ _ _ ev) as init.
  pose proof (U.cross _ _ _ _ layout supplied decision_ok init) as guard.
  exists p, dst, pkt. split; [exact matching|]. split; [exact guard|]. split; [exact prep|].
  intros prior old saved valid_regs initial rows.
  destruct (U.at_entry _ _ _ _ init guard prior old saved valid_regs)
    as [t [path [extension [ok local]]]].
  exists t. split; [exact path|].
  apply U.switches; [exact (V.init _ _ _ valid_regs)|exact path|exact local|].
  intros u same. destruct matching as [[_ [_ [_ [_ [run [done _]]]]]] [_ [_ [args [stores _]]]]].
  split; [exact (U.at_raw _ _ _ _ _ _ _ _ _ _ init stores guard policy prep extension same)|].
  split; [exact (arguments _ _ _ _ _ _ args guard extension same)|].
  exact (validator _ _ _ _ _ _ _ _ _ _ _ _ policy run done
    (body_local _ _ _ _ _ policy ev funded) post ok extension same (resume p dst pkt ev prep post)).
Qed.

Definition roundtrip execute i log a m es :=
  journey execute i log a m es (fun _ _ _ _ => True).

Theorem through_validator i a m log es model execute words :
  U.S.check i = true -> U.witness i = Some a -> W.policy i a m words ->
  delivered model execute i log a m es -> PacketScratch.funded i a m = true ->
  roundtrip execute i log a m es.
Proof.
  intros layout supplied policy call funded.
  exact (through _ _ _ _ _ _ _ _ _ layout supplied policy call funded (fun _ _ _ _ _ _ _ _ _ => I)).
Qed.

End PacketRoundtrip.
