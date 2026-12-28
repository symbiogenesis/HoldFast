(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith Bool.Bool Lia.
Require Import packet_authored_core packet_history packet_history_review packet_publication
  packet_context packet_context_roots packet_reentry packet_switcher packet_switcher_review packet_caller_projection.
Import ListNotations PacketAuthoredCore PacketHistory PacketPublication PacketContext
  PacketContextRoots PacketCallerProjection.

Module PacketCallerSwitch.
Local Open Scope N_scope.

(* Model a switch at the [caller census](packet_caller_projection.v#census).
   A proposed private save area assigns each register its own eight-byte
   slot at the bottom of the harness stack. No deployed allocation, tag
   transfer or execution of the switcher is assumed to have been proved. *)
Definition stack := G.mkCapArg 1 0 C.stack C.frame 16384 254.
Definition slot index := C.stack + 8 * index.
Definition save (bank : Cells) : Cells := map (fun p => (slot (fst p), snd p)) bank.
Definition switched bank s := snapshot (running s) (waiting s) (save bank ++ tags s).

Definition touches base e :=
  match e with Write q _ => inside base 8 q | Read _ _ => false end.

(* A single overwritten byte invalidates the saved capability. Search
   by physical slot, so aliasing two saves can also spoil restoration. *)
Definition remaining bank events :=
  filter (fun p => negb (existsb (touches (fst p)) events)) (save bank).

Definition recover (cells : Cells) :=
  map (fun r => option_map (fun p => (r, snd p))
    (find (fun p => fst p =? slot r) cells)) [2; 4; 10; 11; 12; 13].

Definition above_window args :=
  (C.stack + 256 <=? H.origin args) &&
  (C.stack + 256 <=? PacketHistory.P.output args) &&
  (C.stack + 256 <=? H.destination args) && (C.stack + 256 <=? H.packet args).

Definition reserved_slots args bank :=
  above_window args &&
  forallb (fun p => (fst p mod 8 =? 0) &&
    forallb (fun i =>
      let q := fst p + N.of_nat i in owns stack q && negb (private args q) && (q <? C.stack + 256))
      (seq 0 8)) (save bank).

Lemma clear args bank base cap :
  reserved_slots args bank = true -> In (base, cap) (save bank) ->
  forall q, inside base 8 q = true ->
    owns stack q = true /\ private args q = false /\ q < C.stack + 256.
Proof.
  unfold reserved_slots. rewrite andb_true_iff, forallb_forall.
  intros [_ well] placed q hit. specialize (well _ placed).
  apply andb_true_iff in well as [_ all]. apply interval in hit.
  rewrite forallb_forall in all. specialize (all (N.to_nat (q - base)) (proj2 (in_seq 8 0 (N.to_nat (q - base))) ltac:(lia))).
  cbn [fst] in all. replace (base + N.of_nat (N.to_nat (q - base))) with q in all by lia.
  rewrite !andb_true_iff, negb_true_iff, N.ltb_lt in all. tauto.
Qed.

Lemma inaccessible args bank s :
  reserved_slots args bank = true -> same_public stack s (switched bank s).
Proof.
  intros well. split; [reflexivity |]. split; [reflexivity |].
  intros q c far. cbn [tags switched]. rewrite in_app_iff. split; [now right |].
  intros [alias|member]; [|assumption].
  pose proof (proj1 (clear _ _ _ _ well alias q (proj2 (interval q 8 q) ltac:(lia)))).
  congruence.
Qed.

Definition body args e :=
  private args (address e) = true \/ C.stack + 256 <= address e.

Lemma saved_slots args bank internal ctx mixed :
  reserved_slots args bank = true ->
  Forall (body args) internal ->
  Forall (fun e => owns stack (address e) = false) ctx ->
  Shuffle internal ctx mixed ->
  forall pre post, mixed = pre ++ post -> remaining bank pre = save bank.
Proof.
  intros well validator external shuffled.
  assert (away : Forall (fun e => body args e \/ owns stack (address e) = false) mixed).
  { induction shuffled; [constructor | |].
    - inversion validator; subst. constructor; [now left |auto].
    - inversion external; subst. constructor; [now right |auto]. }
  intros pre post cut. rewrite cut in away. apply Forall_app in away as [earlier _].
  unfold remaining. assert (keep : forall p, In p (save bank) ->
      negb (existsb (touches (fst p)) pre) = true).
  { intros [base cap] member. apply negb_true_iff, Bool.not_true_is_false.
    intro collision. apply existsb_exists in collision as [[a v|a v] [at_event hit]]; [discriminate |].
    destruct (clear _ _ _ _ well member a hit) as [on_stack [outside below]].
    rewrite Forall_forall in earlier. specialize (earlier _ at_event).
    unfold body in earlier. cbn [address] in earlier.
    destruct earlier as [[inside_object|above]|off_stack]; [congruence |lia |congruence]. }
  remember (save bank) as cells in keep |- *. clear Heqcells. rename keep into retained.
  induction cells as [|p rest ih]; [reflexivity |].
  cbn [filter]. rewrite retained by now left. f_equal. apply ih. intros. apply retained. now right.
Qed.

(* Preserve the image and input identities as indices, even for callers
   with the same projected register bank. *)
Record policy (i : F.Layout) (args : G.EntryArgs) (stores : B.Stores) (words : list N) : Prop := {
  checked_policy :
  match C.evaluate i with
  | None => False
  | Some ((actual, writes), bank) =>
    actual = args /\ writes = stores /\ map (fun pair => encoded (snd pair)) bank = words /\
    PacketSwitcher.fits stack actual /\
    forall s, permit stack s = true ->
    let saved_image := switched bank s in
    permit stack saved_image = true /\
    same_grants (expose s) (expose saved_image) /\
    forall ctx w, Path (expose saved_image) ctx w ->
      isolated stack w /\ clean actual w /\
      (forall r cap, In (r, cap) bank -> ~ In cap (roots w)) /\
      forall internal mixed, Forall (body actual) internal -> Shuffle internal ctx mixed ->
        forall pre post, mixed = pre ++ post -> recover (remaining bank pre) = map Some bank
  end;
  disjoint_window : forall q, private args q = true -> C.stack + 256 <= q < C.top
}.

Theorem suspend i args words stores :
  census i args words -> C.run i = Some (args, stores) ->
  PacketSwitcher.enclosed stack args = true ->
  reserved_slots args (registers args) = true ->
  policy i args stores words.
Proof.
  intros [computed [bits aliases]] execution frame well.
  constructor.
  2: { intros q hit. pose proof (PacketSwitcher.encloses _ _ frame q hit) as inside.
       apply interval in inside. apply region in hit.
       apply andb_true_iff in well as [ok _]. unfold above_window in ok.
       rewrite !andb_true_iff, !N.leb_le in ok.
       change (C.stack <= q < C.top) in inside. lia. }
  unfold C.run in execution. destruct (C.evaluate i) as [[[a x] bank]|]; [|discriminate].
  cbn in computed, execution. injection execution as -> ->. injection computed as ->.
  pose proof (PacketSwitcher.encloses _ _ frame) as fits.
  split; [reflexivity |]. split; [reflexivity |]. split; [exact bits |]. split; [exact fits |].
  intros s entry.
  destruct (private_tags _ _ _ entry (inaccessible _ _ s well)) as [approved hidden].
  split; [exact approved |]. split; [exact hidden |].
  intros ctx w transition.
  destruct (PacketSwitcher.suspended _ _ _ _ (check _ _ approved) transition) as [outside traffic].
  pose proof (PacketSwitcher.objects _ _ _ fits outside) as separated.
  split; [exact outside |]. split; [exact separated |]. split.
  - intros r cap member kept. exact (proj2 (aliases _ _ member) w kept separated).
  - intros internal mixed local shuffle pre post cut.
    rewrite (saved_slots _ _ _ _ _ well local traffic shuffle _ _ cut). reflexivity.
Qed.

(* A caller can be resumed after the protected byte history and its
   scratch accesses. Restrict scratch to the rest of the stack. *)
Definition resumed_from run args stores bank events initial :=
  forall s extra raw ctx w mixed,
    permit stack s = true -> Path (expose (switched bank s)) ctx w ->
    Forall (PacketSwitcher.scratch stack args) extra ->
    Forall (fun e => C.stack + 256 <= address e) extra ->
    Shuffle events extra raw -> consistent initial raw -> Shuffle raw ctx mixed ->
    (consistent initial mixed <-> consistent initial ctx) /\
    (forall pre post, mixed = pre ++ post -> recover (remaining bank pre) = map Some bank) /\
    PacketReentry.returns run args stores (effects initial mixed).

Definition resumed run args stores bank events := resumed_from run args stores bank events stores.

Definition caller_delivery run i events :=
  match C.evaluate i with
  | None => False
  | Some ((args, stores), bank) =>
    PacketSwitcherReview.expected stack run args stores events /\
    resumed run args stores bank events
  end.

Lemma protects_slots args events extra raw :
  Forall (local_event args) events ->
  Forall (fun e => C.stack + 256 <= address e) extra ->
  Shuffle events extra raw -> Forall (body args) raw.
Proof.
  intros objects scratch interleaving.
  induction interleaving; [constructor | |].
  - inversion objects; subst. constructor; [now left |auto].
  - inversion scratch; subst. constructor; [now right |auto].
Qed.

Theorem resume_external model run i args stores events words bank initial :
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  ready i args stores ->
  PacketHistoryReview.conclusion model run args stores events ->
  policy i args stores words ->
  C.evaluate i = Some ((args, stores), bank) ->
  (forall q, private args q = true -> B.last_write initial q = B.last_write stores q) ->
  resumed_from run args stores bank events initial.
Proof.
  intros canonical _ observed_call [policy_ok _] execution same.
  rewrite execution in policy_ok.
  destruct policy_ok as [_ [_ [_ [frame allowed]]]].
  pose proof (PacketSwitcherReview.reviewed_external _ _ _ _ _ _ _ frame canonical observed_call same) as deliver.
  intros s extra raw ctx w mixed permit_s path scratch above decorated reads shuffle.
  destruct (allowed _ permit_s) as [approved [_ reach]].
  destruct (reach _ _ path) as [_ [_ [_ recoverable]]].
  destruct (deliver _ _ _ _ _ _ approved path scratch decorated reads shuffle)
    as [_ [consistent [_ result]]].
  split; [exact consistent |]. split; [|exact result].
  apply (recoverable raw mixed); [|exact shuffle].
  exact (protects_slots _ _ _ _ (confined _ _ _ _ _ canonical observed_call) above decorated).
Qed.

Theorem return_from_switch model run i args stores events words :
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  ready i args stores ->
  PacketHistoryReview.conclusion model run args stores events ->
  policy i args stores words ->
  caller_delivery run i events.
Proof.
  intros canonical supply observed_call ok.
  pose proof (proj1 (proj2 supply)) as execution.
  pose proof (checked_policy _ _ _ _ ok) as checked.
  unfold caller_delivery. unfold C.run in execution.
  destruct (C.evaluate i) as [[[actual memory] bank]|] eqn:start; [|discriminate].
  cbn [option_map] in execution. injection execution as -> ->.
  split.
  - destruct checked as [_ [_ [_ [frame _]]]].
    exact (PacketSwitcherReview.reviewed_switch _ _ _ _ _ _ frame canonical observed_call).
  - exact (resume_external _ _ _ _ _ _ _ _ _ canonical supply observed_call ok start (fun _ _ => eq_refl)).
Qed.

(* A callback reads a byte just beyond the stack before either party
   writes it. Scratch also begins initialized, immediately after the save
   area. Both reads would fail with just the four caller objects. *)
Definition example_memory args stores := PacketReentry.overlay args stores
  [(C.top, Some 37); (C.stack + 256, Some 71)].

Theorem external_read model run i args stores events words bank :
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  ready i args stores ->
  PacketHistoryReview.conclusion model run args stores events ->
  policy i args stores words ->
  C.evaluate i = Some ((args, stores), bank) ->
  private args C.top = false -> private args (C.stack + 256) = false ->
  let initial := example_memory args stores in
  let raw := Read (C.stack + 256) 71 :: events in
  let mixed := Read C.top 37 :: raw in
  consistent initial mixed /\ ~ consistent initial (Read C.top 38 :: raw) /\
  ~ consistent initial (Read (C.stack + 256) 72 :: events) /\
  recover (remaining bank mixed) = map Some bank /\
  PacketReentry.returns run args stores (effects initial mixed).
Proof.
  intros canonical supply observed_call ok execution public scratch initial raw mixed.
  pose proof (PacketReentry.overlay_partition args stores
    [(C.top, Some 37); (C.stack + 256, Some 71)]) as bytes.
  fold initial in bytes.
  assert (agree : forall q, private args q = true -> B.last_write initial q = B.last_write stores q).
  { intros q hit. now rewrite bytes, hit. }
  assert (public_value : B.last_write initial C.top = Some 37) by (now rewrite bytes, public).
  assert (scratch_value : B.last_write initial (C.stack + 256) = Some 71) by (now rewrite bytes, scratch).
  assert (alone : forall es, Shuffle es [] es) by (intro es; induction es; now constructor).
  assert (valid : consistent initial raw).
  { split; [exact scratch_value |].
    destruct (interleaving _ _ _ _ (alone events) (confined _ _ _ _ _ canonical observed_call)
      (Forall_nil _) _ _ _ bytes) as [reads _].
    apply reads. split; [exact (proj1 (PacketReentry.single _ _ _ _ _ observed_call)) |exact I]. }
  pose (s := snapshot [alias_at C.top] [] []).
  pose (w := expose (switched bank s)).
  assert (callback : Path w [Read C.top 37] w).
  { eapply (Next _ [Read C.top 37] _ []); [|constructor].
    apply Access. exists (alias_at C.top). split; [now left |vm_compute; split; [discriminate |reflexivity]]. }
  destruct (resume_external _ _ _ _ _ _ _ _ _ canonical supply observed_call ok execution agree
    s [Read (C.stack + 256) 71] raw [Read C.top 37] w mixed eq_refl callback)
    as [possible [restored reply]].
  - constructor; [split; [reflexivity |exact scratch] |constructor].
  - constructor; [apply N.le_refl |constructor].
  - apply ContextStep, alone.
  - exact valid.
  - apply ContextStep, alone.
  - split; [apply possible; now split |].
    split; [intros [bad _]; congruence |]. split; [intros [bad _]; congruence |].
    split; [apply (restored mixed []); now rewrite app_nil_r |exact reply].
Qed.

Theorem controls :
  let bank := registers (G.valid_entry_args C.frame) in
  let vault := save bank in
  let saved := snapshot [] [] vault in
  let copy := G.mkCapArg 1 0 (slot 13 + 7) (slot 13 + 7) 1 G.PERM_LOAD in
  permit stack saved = true /\
  permit stack (snapshot [] [[copy]] vault) = false /\
  recover (remaining bank [Read (slot 13 + 7) 0; Write (slot 13 + 8) 7]) = map Some bank /\
  recover (remaining bank [Write (slot 13 + 7) 7]) <> map Some bank /\
  recover (tl vault) <> map Some bank.
Proof. vm_compute. repeat split; discriminate. Qed.

End PacketCallerSwitch.
