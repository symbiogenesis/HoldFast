(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_registers packet_scrub packet_residue packet_switcher packet_steps packet_execution
  packet_scratch packet_authored_core packet_history_review packet_context_roots packet_context
  packet_reentry packet_caller_switch packet_callback packet_callback_privacy packet_callback_context.
Import ListNotations PacketAuthoredCore.

Module PacketInterruption.
Import PacketSteps PacketExecution.
Module S := PacketCallerSwitch.
Module R := PacketContextRoots.
Module V := PacketRegisters.
Module K := PacketCallback.
Module KP := PacketCallbackPrivacy.
Module KC := PacketCallbackContext.
Local Open Scope N_scope.

(* The external inventory includes the data capabilities actually present
   in the spill slots. A link or sentry has no data projection. *)
Definition capture t s :=
  let cells := flat_map (fun r =>
    match C.project (tags t (S.slot r / 8)) with
    | Some cap => [(S.slot r, cap)]
    | None => []
    end) V.indices in
  R.snapshot (R.running s) (R.waiting s) (cells ++ R.tags s).

Lemma private_saves t s : R.same_public S.stack s (capture t s).
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  intros q cap far. cbn [capture R.tags]. rewrite in_app_iff. split; [now right|].
  intros [saved|known]; [|exact known].
  apply in_flat_map in saved as [r [member cell]]. apply V.fits in member.
  destruct (C.project _) in cell; [|contradiction]. destruct cell as [eq|[]].
  injection eq as <- <-. assert (R.owns S.stack (S.slot r) = true).
  { apply A.interval. change (C.stack <= S.slot r < C.stack + 16384). unfold S.slot. lia. }
  congruence.
Qed.

(* Every byte write kills the tag in the corresponding eight-byte
   granule. This covers even a store of the previous byte value. *)
Fixpoint written_tags (initial : N -> C.Value) ctx :=
  match ctx with
  | [] => initial
  | H.Read _ _ :: rest => written_tags initial rest
  | H.Write q _ :: rest => written_tags (replace initial (q / 8) C.Unknown) rest
  end.

Definition callback t regs ctx :=
  machine F.base regs (H.effects (memory t) ctx) (written_tags (tags t) ctx) [] false.

Lemma outside ctx q :
  Forall (fun e => R.owns S.stack (A.address e) = false) ctx ->
  C.stack <= q < C.top -> forall m initial,
    B.last_write (H.effects m ctx) q = B.last_write m q /\
    written_tags initial ctx (q / 8) = initial (q / 8).
Proof.
  intros events inside. induction events as [|[a b|a b] rest far later ih];
    intros m initial; [now split|apply ih|].
  assert (different : a / 8 <> q / 8).
  { intro same. apply Bool.diff_false_true. rewrite <- far. apply A.interval.
    exact (K.stack_granule a q same inside). }
  cbn [H.effects written_tags].
  destruct (ih ((a, Some b) :: m) (replace initial (a / 8) C.Unknown)) as [bytes tags].
  rewrite bytes, tags. cbn [B.last_write]. unfold replace.
  destruct (N.eqb_spec a q); [congruence|].
  destruct (N.eqb_spec (q/8) (a/8)); [congruence|now split].
Qed.

Definition stack_agreement s t :=
  forall q, C.stack + 256 <= q < C.top ->
    B.last_write (memory t) q = B.last_write (memory s) q /\ tags t (q / 8) = tags s (q / 8).

Lemma register_number w pos : F.bits w pos 5 < 32.
Proof.
  unfold F.bits. change (2^5 - 1) with (N.ones 5). rewrite N.land_ones.
  apply N.mod_lt. discriminate.
Qed.

(* Only the private window and off-stack bytes may have changed at resume.
   Relate the remaining instruction effects using every byte of each load. *)
Definition local_access e := C.stack + 256 <= A.address e < C.top.
Record aligned s t : Prop := {
  position : pc t = pc s;
  registers : forall r, r < 32 -> bank t r = bank s r;
  shadow : returns t = returns s;
  status : stopped t = stopped s;
  bytes_and_tags : stack_agreement s t
}.

Lemma expanded make q n bits :
  (forall addr value, A.address (make addr value) = addr) ->
  Forall local_access (expand make q n bits) ->
  forall addr, q <= addr < q + N.of_nat n -> C.stack + 256 <= addr < C.top.
Proof.
  intros location. revert q bits. induction n as [|n ih]; intros q bits all addr range; [lia|].
  cbn [expand] in all. inversion all; subst.
  unfold local_access in *. rewrite location in *.
  destruct (N.eq_dec q addr) as [->|neq]; [assumption|]. eapply ih; [eassumption|lia].
Qed.

(* The validator leaves the save window and all external callback data,
   including every capability the callback stored, exactly as received. *)
Definition unaffected s t :=
  forall q, q < C.stack + 256 \/ C.top <= q ->
    B.last_write (memory t) q = B.last_write (memory s) q /\ tags t (q/8) = tags s (q/8).

Definition sim before (x y : Result) := forall es u, x = Some (es,u) ->
  Forall local_access (flat_map access es) ->
  exists v, y = Some (es,v) /\ aligned u v /\ unaffected before v.

Lemma refused before r : sim before None r.
Proof. intros es u. discriminate. Qed.

Lemma step before es s t : unaffected before t -> aligned s t ->
  sim before (Some (es,s)) (Some (es,t)).
Proof. intros kept agreement e u eq _. injection eq as <- <-. now exists t. Qed.

Section Frame.
Context (s t : Machine) (same : aligned s t).
Ltac unchanged :=
  destruct same as [loc regs links running frame];
  constructor; cbn [pc bank memory tags returns stopped jump]; auto.

Ltac framed_step := apply step; [intros; now split|unchanged].

Lemma goto changes next : sim t (Some (changes, jump s next)) (Some (changes, jump t next)).
Proof. framed_step. Qed.

Lemma written next stack r v : sim t (write s next stack r v) (write t next stack r v).
Proof.
  unfold write. destruct (valid v); [|apply refused].
  destruct (r =? 0); [apply goto|framed_step].
  intros k small. unfold replace. destruct (k =? r); auto.
Qed.

Lemma spilled addr width v : 0 < width ->
  sim t (store_value s addr width v) (store_value t addr width v).
Proof.
  intro positive. unfold store_value. rewrite (position _ _ same).
  intros es u eq local. injection eq as <- <-.
  eexists. split; [reflexivity|]. split.
  - unchanged. intros q inside. destruct (frame q inside) as [byte cap]. unfold replace.
    cbn [tags memory]. split; [|now rewrite cap]. now apply KP.same_byte.
  - cbn [flat_map access] in local. rewrite app_nil_r in local.
    pose proof (expanded H.Write _ _ _ (fun _ _ => eq_refl) local) as footprint.
    destruct (footprint addr ltac:(lia)) as [high upper].
    intros q outside. cbn [memory tags]. split.
    + apply V.frame. destruct (N.lt_ge_cases q addr); [now left|right].
      destruct (N.le_gt_cases (addr + N.of_nat (N.to_nat width)) q); [assumption|].
      specialize (footprint q ltac:(lia)). lia.
    + unfold replace. destruct (N.eqb_spec (q/8) (addr/8)) as [eq|]; [|reflexivity].
      destruct outside as [low|above].
      * assert (q/8 < 0x10001040) by (apply N.Div0.div_lt_upper_bound; exact low).
        assert (0x10001040 <= addr/8) by (apply N.div_le_lower_bound; [discriminate|exact high]).
        lia.
      * pose proof (K.stack_granule q addr eq ltac:(lia)). lia.
Qed.

Lemma loading r addr width bits v :
  sim t (loaded s r addr width bits v) (loaded t r addr width bits v).
Proof.
  unfold loaded. rewrite (position _ _ same), (shadow _ _ same).
  pose proof (written (pc s + 4) (returns s) r v) as updated.
  destruct (write s _ _ _ _) as [[changes u]|]; [|apply refused].
  intros es next eq local. injection eq as <- <-.
  cbn [flat_map] in local. apply Forall_app in local as [_ rest].
  destruct (updated changes u eq_refl rest) as [last [success post]].
  rewrite success. now exists last.
Qed.

Lemma addresses r addr width bits v es u :
  loaded s r addr width bits v = Some (es,u) ->
  Forall local_access (flat_map access es) ->
  forall q, addr <= q < addr + N.of_nat (N.to_nat width) -> C.stack + 256 <= q < C.top.
Proof.
  unfold loaded. destruct (write s _ _ _ _) as [[changes next]|]; [|discriminate].
  intros eq local. injection eq as <- <-. cbn [flat_map access] in local.
  apply Forall_app in local as [bytes _]. exact (expanded H.Read _ _ _ (fun _ _ => eq_refl) bytes).
Qed.

Lemma reading r addr width cap : 0 < width ->
  sim t (read s r addr width cap) (read t r addr width cap).
Proof.
  intro positive. unfold read.
  destruct (B.little_endian (memory s) addr (N.to_nat width)) as [bits|] eqn:ok; [|apply refused].
  destruct cap.
  - destruct (_ && _) eqn:permitted; [|apply refused].
    intros es next done local.
    pose proof (addresses _ _ _ _ _ _ _ done local) as covered.
    assert (equal : B.little_endian (memory t) addr (N.to_nat width) = Some bits).
    { rewrite <- ok. apply V.read_frame. intros q h. apply (bytes_and_tags _ _ same), covered. exact h. }
    rewrite equal, (proj2 (bytes_and_tags _ _ same addr (covered addr ltac:(lia)))), permitted.
    exact (loading _ _ _ _ _ _ _ done local).
  - intros es next done local.
    pose proof (addresses _ _ _ _ _ _ _ done local) as covered.
    assert (equal : B.little_endian (memory t) addr (N.to_nat width) = Some bits).
    { rewrite <- ok. apply V.read_frame. intros q h. apply (bytes_and_tags _ _ same), covered. exact h. }
    rewrite equal. exact (loading _ _ _ _ _ _ _ done local).
Qed.

Lemma memory_op w r x y : sim t (transfer s w r y x) (transfer t w r y x).
Proof.
  unfold transfer. destruct x; try apply refused.
  cbv zeta. destruct (_ && _); [|apply refused].
  destruct (F.bits w 0 7 =? 0x23).
  - destruct (_ && _); [apply spilled|apply refused].
    repeat match goal with |- 0 < (if ?b then _ else _) => destruct b end; reflexivity.
  - destruct (_ && _); [|apply refused]. apply reading.
    repeat match goal with |- 0 < (if ?b then _ else _) => destruct b end; reflexivity.
Qed.

Lemma branch_op w x y : sim t (branch s w x y) (branch t w x y).
Proof.
  unfold branch. destruct x, y; try apply refused.
  match goal with |- sim _ (match ?b with Some _ => _ | _ => _ end) _ => destruct b end;
    [rewrite (position _ _ same); apply goto|apply refused].
Qed.

Lemma instruction w : sim t (execute s w) (execute t w).
Proof.
  unfold execute. cbv zeta.
  rewrite !(registers _ _ same) by apply register_number.
  rewrite (position _ _ same), (shadow _ _ same).
  destruct (existsb _ _); [apply memory_op|].
  destruct (F.bits w 0 7 =? 0x63); [apply branch_op|].
  destruct (F.bits w 0 7 =? 0x6f).
  - destruct (F.bits w 7 5 =? 1); [apply written|].
    destruct (F.bits w 7 5 =? 0); [apply goto|apply refused].
  - destruct (w =? 0x700e7).
    + destruct (bank s _); first [apply refused|apply written].
    + destruct (w =? 0x8067).
      * destruct (bank s _); try apply refused. destruct (returns s); [apply refused|].
        destruct (_ =? _); [framed_step|apply refused].
      * destruct (F.bits w 0 7 =? 0x37); [apply written|].
        destruct (F.bits w 0 7 =? 0x17); [apply written|].
        destruct (w =? 0x03c4805b); [|apply written].
        destruct (bank s _); try apply refused. destruct (_ =? _); [apply goto|apply refused].
Qed.
End Frame.

Theorem replay text s rows final :
  Steps text s rows final -> Forall local_access (transfers rows) ->
  forall t, aligned s t -> exists last, Steps text t rows last /\ aligned final last /\ unaffected t last.
Proof.
  induction 1 as [s|s w es u tail final active fetch exec rest ih]; intros all t same.
  - exists t. split; [constructor|]. split; [exact same|intros; now split].
  - cbn [transfers flat_map] in all. apply Forall_app in all as [first more].
    destruct (instruction _ _ same w _ _ exec first) as [v [done [result kept]]].
    destruct (ih more _ result) as [last [path [matching framed]]].
    exists last. split.
    2: { split; [exact matching|]. intros q inside.
         destruct (framed q inside) as [byte tag]. rewrite byte, tag. now apply kept. }
    rewrite <- (position _ _ same). econstructor; [now rewrite (status _ _ same)| |exact done|exact path].
    now rewrite (position _ _ same).
Qed.

Definition restore text s tail final (more : Machine -> Machine -> Prop) u :=
    exists v, V.ran (V.load_code (V.modes (bank s))) (V.armed u) v /\
      memory v = memory u /\ tags v = tags u /\ aligned s (V.resume s v) /\
      exists w, V.ran PacketScrub.code (V.armed v) w /\ V.preserves v w /\
        PacketScrub.blank w /\ aligned s (V.resume s w) /\
        exists last, Steps text (V.resume s w) tail last /\ aligned final last /\
          PacketScrub.blank last /\ KP.external u last /\ more (V.resume s w) last.

(* Resume after either an abstract context path or an actual callback
   instruction prefix on the saved memory, including its tag updates. *)
Definition protected text s tail final (more : Machine -> Machine -> Prop) :=
  exists t, V.ran (V.save_code (V.modes (bank s))) (V.armed s) t /\
    (forall r, r < 32 -> bank t r = C.Scalar 0) /\ V.preserves s t /\ V.record s t /\
    (forall inventory, R.permit S.stack inventory = true ->
      let exposed := R.expose (capture t inventory) in
      R.permit S.stack (capture t inventory) = true /\ R.same_grants (R.expose inventory) exposed /\
      forall ctx w regs, PacketContext.Path exposed ctx w -> regs 0 = C.Scalar 0 ->
        restore text s tail final more (callback t regs ctx)) /\
    KP.private_run s t /\
    (forall regs waiting code rows u,
      K.admitted (KP.startup s regs) waiting -> K.Trace code (KP.startup t regs) rows u ->
      K.admitted u waiting /\
      PacketContext.bounded_by (K.grants (K.inventory u waiting))
        (K.grants (K.inventory (KP.startup t regs) waiting)) /\
      restore text s tail final more u).

Theorem suspend_prefix text initial seen s tail final (more : Machine -> Machine -> Prop) :
  Steps text initial seen s -> V.legal initial ->
  Steps text s tail final -> Forall local_access (transfers tail) ->
  (forall resumed last, aligned s resumed -> Steps text resumed tail last -> more resumed last) ->
  protected text s tail final more.
Proof.
  intros execution valid_initial post accesses continue.
  destruct (V.round_trip _ (V.prefix_legal _ _ _ _ execution valid_initial))
    as [t [ran [cleared [framed [saved resume]]]]].
  exists t. split; [exact ran|]. split; [exact cleared|]. split; [exact framed|]. split; [exact saved|].
  enough (forall u, bank u 0 = C.Scalar 0 -> K.preserved t u -> restore text s tail final more u)
    as returns_clean.
  { split.
    - intros inventory approved exposed.
      destruct (R.private_tags _ _ _ approved (private_saves t inventory)) as [permitted same].
      split; [exact permitted|]. split; [exact same|]. intros ctx result regs path fixed.
      destruct (PacketSwitcher.suspended _ _ _ _ (R.check _ _ permitted) path) as [_ external].
      apply returns_clean; [exact fixed|].
      intros q here. exact (outside _ q external here (memory t) (tags t)).
    - pose proof (KP.save_private _ _ framed) as same. split; [exact same|].
      intros regs waiting code rows u [fixed approved] steps.
      rewrite (proj1 (same regs waiting)) in approved.
      assert (entry : K.admitted (KP.startup t regs) waiting) by now split.
      destruct (KC.retained _ _ _ _ _ entry steps) as [next subset].
      split; [exact next|]. split; [exact subset|].
      destruct (K.isolation _ _ _ _ _ entry steps) as [safe [_ [kept _]]].
      exact (returns_clean u (K.zero _ _ safe) kept). }
  intros u fixed preserved.
  destruct (resume u fixed) as [v [loaded [restored [unchanged tag_map]]]].
  - intros q here. apply preserved. unfold C.top. lia.
  - exists v. split; [exact loaded|]. split; [exact unchanged|]. split; [exact tag_map|].
    assert (related : aligned s (V.resume s v)).
    { constructor; try reflexivity; [exact restored|].
      intros q inside. destruct (preserved q ltac:(lia)) as [bytes tags_eq].
      cbn [V.resume memory tags]. rewrite unchanged, tag_map, bytes, tags_eq. apply framed. lia. }
    split; [exact related|].
    assert (zero : bank v 0 = C.Scalar 0).
    { change (bank (V.resume s v) 0 = C.Scalar 0). rewrite restored by reflexivity.
      exact (proj1 (V.prefix_legal _ _ _ _ execution valid_initial)). }
    destruct (PacketScrub.scrub v zero) as [w [scrub [unmodified [kept blank]]]].
    exists w. split; [exact scrub|]. split; [exact kept|]. split; [exact blank|].
    assert (clean : aligned s (V.resume s w)).
    { constructor; try reflexivity.
      - intros r inside. rewrite <- (restored r inside). cbn [V.resume bank].
        rewrite unmodified. cbn [V.armed bank]. unfold replace. now destruct (r =? 31).
      - intros q inside. destruct (kept q ltac:(lia)) as [b c].
        cbn [V.resume memory tags]. rewrite b, c. exact (bytes_and_tags _ _ related q inside). }
    split; [exact clean|].
    destruct (replay _ _ _ _ post accesses _ clean) as [last [steps [stable untouched]]].
    exists last. split; [exact steps|]. split; [exact stable|]. split.
    + intros q inside. destruct (untouched q ltac:(lia)) as [byte tag].
      rewrite byte, tag. exact (blank q inside).
    + split; [|now apply continue]. intros q far. unfold K.outside, C.top in far.
      destruct (untouched q ltac:(unfold C.top; lia)) as [byte tag].
      destruct (kept q ltac:(lia)) as [stored cap].
      cbn [V.resume memory tags] in byte, tag. now rewrite byte, tag, stored, cap, unchanged, tag_map.
Qed.

(* Byte contents outside the argument objects are arbitrary. In particular
   the context can read initialized data of its own before it writes. *)
Lemma preserved m initial es :
  (forall q v, B.last_write m q = Some v -> B.last_write initial q = Some v) ->
  A.consistent m es -> A.consistent initial es.
Proof.
  revert m initial. induction es as [|[q v|q v] es ih]; intros m initial includes; [auto| |].
  - intros [read later]. split; [now apply includes |exact (ih m initial includes later)].
  - apply ih. intros a b. cbn [B.last_write]. destruct (q =? a)%N; [auto |apply includes].
Qed.

Lemma selected a m q v :
  B.last_write (objects a m) q = Some v -> A.private a q = true.
Proof.
  unfold objects. induction m as [|[at_byte value] rest ih]; [discriminate|].
  cbn [filter fst]. destruct (A.private a at_byte) eqn:here; [|exact ih].
  cbn [B.last_write]. destruct (N.eqb_spec at_byte q); [now subst|exact ih].
Qed.

Lemma split_execution text s rows t :
  Steps text s rows t ->
  forall before after, rows = before ++ after ->
  exists cut, Steps text s before cut /\ Steps text cut after t.
Proof.
  intros execution. induction execution as [s|s w es u tail t running fetched done rest ih];
    intros [|row earlier] later eq; cbn [app] in eq.
  - subst. exists s. split; constructor.
  - discriminate.
  - subst. exists s. split; [constructor|econstructor; eauto].
  - injection eq as <- same. destruct (ih _ _ same) as [cut [pre post]].
    exists cut. split; [econstructor; eauto|exact post].
Qed.

(* Allow any finite number of successive interruptions, including another
   switch at the same PC. The trap boundary itself remains atomic. *)
Fixpoint interruptible n text initial rows final :=
  match n with
  | O => True
  | Datatypes.S k =>
    forall before after, rows = before ++ after ->
    exists cut, Steps text initial before cut /\ Steps text cut after final /\
      protected text cut after final (fun resumed last => interruptible k text resumed after last)
  end.

Lemma repeat_switch n text initial rows final :
  Steps text initial rows final -> V.legal initial -> Forall local_access (transfers rows) ->
  interruptible n text initial rows final.
Proof.
  revert initial rows final. induction n as [|n ih]; [intros; exact I|].
  intros initial rows final run valid_initial accesses before after eq.
  destruct (split_execution _ _ _ _ run _ _ eq) as [cut [pre post]].
  exists cut. split; [exact pre|]. split; [exact post|].
  rewrite eq in accesses. unfold transfers in accesses.
  rewrite flat_map_app, Forall_app in accesses.
  apply (suspend_prefix _ _ _ _ _ _ _ pre valid_initial post (proj2 accesses)).
  intros resumed last same steps. apply (ih _ _ _ steps); [|exact (proj2 accesses)].
  destruct (V.prefix_legal _ _ _ _ pre valid_initial) as [zero defined].
  split.
  - rewrite (registers _ _ same) by reflexivity. assumption.
  - intros r member. rewrite (registers _ _ same) by (apply V.fits in member; lia). now apply defined.
Qed.

(* Instruction boundaries have stronger guarantees than arbitrary byte
   cuts. Start the linked image with any representable scratch registers.
   After the callback, fetch the remaining words from the original text.
   The entire suffix, including all register and spill effects, must agree. *)
Definition resumable i p :=
  let text := F.linked i in
  forall prior old saved, (forall r, 2 <= r <= 30 -> valid (prior r) = true) ->
    let initial := PacketResidue.previous prior old saved in
    exists start finish,
      Steps text initial (prefix p ++ checks p) start /\
      Steps text start (body p) finish /\
      PacketResidue.MoreState old (returned p) finish /\
      forall n, interruptible n text start (body p) finish.

Lemma body_accesses i a m words p :
  S.policy i a m words ->
  Forall (fun e => H.inside C.stack 16384 (A.address e) = true /\ A.foreign_event a e)
    (PacketScratch.extra a p) ->
  Forall (fun e => C.stack + 256 <= A.address e) (PacketScratch.extra a p) ->
  Forall local_access (transfers (body p)).
Proof.
  intros policy scratch above. rewrite Forall_forall in scratch, above |- *.
  intros e member. destruct (A.private a (A.address e)) eqn:object.
  - exact (S.disjoint_window _ _ _ _ policy _ object).
  - assert (extra : In e (PacketScratch.extra a p)).
    { apply filter_In. split; [exact member|]. unfold PacketScratch.outside. now rewrite object. }
    destruct (scratch e extra) as [inside _]. apply A.interval in inside.
    split; [now apply above|exact (proj2 inside)].
Qed.

Theorem every_cut i p : execution i true p ->
  Forall local_access (transfers (body p)) -> resumable i p.
Proof.
  intros [entry_steps [_ [guard_steps [_ [body_steps _]]]]] accesses.
  unfold resumable. cbv zeta. intros prior old saved valid_regs.
  pose proof (compose _ _ _ _ _ _ entry_steps guard_steps) as prefix_steps.
  destruct (PacketResidue.replay _ _ _ _ _ prefix_steps _ (PacketResidue.starting prior old saved))
    as [start [arrive related]].
  destruct (PacketResidue.replay _ _ _ _ _ body_steps _ related) as [finish [run same]].
  exists start, finish. split; [exact arrive|]. split; [exact run|]. split; [exact same|].
  intro n. exact (repeat_switch n _ _ _ _ run (V.prefix_legal _ _ _ _ arrive (V.init _ _ _ valid_regs))
    accesses).
Qed.

(* At every byte cut the switcher's modeled saves remain available. The
   validator stream includes every load and store of every executed helper,
   including all capability spills. Context observations here are bytes. *)
Definition joined execute i log a m es :=
  exists p registers,
    agrees i true log a m es p /\
    C.evaluate i = Some ((a, m), registers) /\
    resumable i p /\
    forall initial s ctx w mixed,
      (forall q, A.private a q = true -> B.last_write initial q = B.last_write m q) ->
      R.permit S.stack s = true ->
      PacketContext.Path (R.expose (S.switched registers s)) ctx w ->
      A.Shuffle (transfers (body p)) ctx mixed ->
      (A.consistent initial mixed <-> A.consistent initial ctx) /\
      (forall pre post, mixed = pre ++ post ->
         S.recover (S.remaining registers pre) = map Some registers) /\
      PacketReentry.returns execute a m (H.effects initial mixed).

Theorem interrupt model execute i log a m es words :
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  P.ready i a m ->
  PacketHistoryReview.conclusion model execute a m es ->
  S.policy i a m words ->
  PacketScratch.covers i log a m es ->
  joined execute i log a m es.
Proof.
  intros canonical ready result policy [p [matching [shuffle [memory_ok [scratch above]]]]].
  pose proof (proj1 (proj2 ready)) as computed. unfold C.run in computed.
  destruct (C.evaluate i) as [[[actual stores] registers]|] eqn:entry_state; [|discriminate].
  injection computed as -> ->.
  exists p, registers. split; [exact matching|]. split; [exact entry_state|].
  split; [exact (every_cut _ _ (proj1 matching) (body_accesses _ _ _ _ _ policy scratch above))|].
  intros initial s ctx w mixed same permitted path weave.
  pose proof (S.resume_external _ _ _ _ _ _ _ _ _ canonical ready result policy entry_state same) as switched.
  apply (switched s _ _ _ _ mixed permitted path scratch above shuffle); [|exact weave].
  apply (preserved m); [|exact memory_ok]. intros q v defined.
  destruct matching as [_ [_ [_ [_ [objects_only _]]]]]. rewrite <- objects_only in defined.
  rewrite same by (eapply selected; exact defined). now rewrite <- objects_only.
Qed.
End PacketInterruption.
