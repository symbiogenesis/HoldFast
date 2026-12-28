(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith Bool.Bool Lia.
Require Import packet_authored_core packet_history packet_history_claim packet_publication
  packet_context packet_context_roots packet_reentry.
Import ListNotations PacketAuthoredCore PacketHistory PacketPublication PacketContext PacketContextRoots.

Module PacketSwitcher.

(* The proposed policy switches to the external register banks and
   withholds the whole protected stack. The [census](packet_context_roots.v#Reach)
   includes tagged memory outside the registers. A context may resume any
   of its own suspended banks and recover any reachable capability. *)
Definition fits stack args :=
  forall q, private args q = true -> owns stack q = true.

Definition contained stack base n :=
  ((G.arg_base stack <=? base) && (base + n <=? G.arg_base stack + G.arg_len stack))%N.

Definition enclosed stack args :=
  contained stack (H.origin args) G.ARENA_SIZE &&
  contained stack (P.output args) G.RESULT_SIZE &&
  contained stack (H.destination args) G.DST_DESC_SIZE &&
  contained stack (H.packet args) G.PKT_DESC_SIZE.

Lemma encloses stack args : enclosed stack args = true -> fits stack args.
Proof.
  unfold enclosed, contained, G.RESULT_SIZE, G.DST_DESC_SIZE, G.PKT_DESC_SIZE.
  rewrite !andb_true_iff, !N.leb_le. intros bounds q hit.
  apply region in hit. apply interval. lia.
Qed.

Theorem suspended stack w ctx resumed :
  isolated stack w -> Path w ctx resumed ->
  isolated stack resumed /\ Forall (fun e => owns stack (address e) = false) ctx.
Proof.
  intros safe path. induction path as [w|start es middle rest final step path ih].
  - split; [exact safe |constructor].
  - destruct (no_amplification _ _ _ step) as [subset accesses].
    destruct (ih (fun q hit => safe q (subset q hit))) as [last tail].
    split; [exact last |]. apply Forall_app. split; [|exact tail].
    eapply Forall_impl; [|exact accesses]. intros e hit.
    apply safe. unfold roots. apply covers_app. now left.
Qed.

Lemma objects stack args w : fits stack args -> isolated stack w -> clean args w.
Proof.
  intros bounded approved q hit. apply Bool.not_true_is_false. intro here.
  specialize (bounded _ here). specialize (approved _ hit). congruence.
Qed.

(* The graph search may traverse cells in a different order. Match the
   exact live and suspended banks, even through spills and reloads. *)
Lemma match_step w other es w' :
  Step w es w' -> same_grants w other ->
  exists next, Step other es next /\ same_grants w' next.
Proof.
  intros step. destruct other as [other_regs other_saved t']. destruct step;
    intros [live [frames latent_eq]]; cbn [active saved latent] in *; subst other_regs other_saved.
  - eexists. split; [now apply Access |exact (conj eq_refl (conj eq_refl latent_eq))].
  - eexists. split; [apply Select; exact H |exact (conj eq_refl (conj eq_refl latent_eq))].
  - eexists. split; [apply Spill; exact H |].
    unfold same_grants. cbn [active saved latent In]. firstorder.
  - eexists. split; [apply (Reload _ _ _ c); now apply latent_eq |exact (conj eq_refl (conj eq_refl latent_eq))].
  - eexists. split; [apply Callback; exact H |exact (conj eq_refl (conj eq_refl latent_eq))].
  - eexists. split; [apply Resume; exact H |exact (conj eq_refl (conj eq_refl latent_eq))].
  - eexists. split; [eapply Invoke; eassumption |exact (conj eq_refl (conj eq_refl latent_eq))].
Qed.

Theorem match_path w other ctx resumed :
  Path w ctx resumed -> same_grants w other ->
  exists final, Path other ctx final /\ same_grants resumed final.
Proof.
  intro path. revert other. induction path as [w|w es middle rest last step path ih]; intros other equal.
  - exists other. split; [constructor |exact equal].
  - destruct (match_step _ _ _ _ step equal) as [next [move still]].
    destruct (ih _ still) as [final [tail ending]].
    exists final. split; [eapply Next; eassumption |exact ending].
Qed.

Definition local stack e := owns stack (address e) = true.

Lemma combined stack raw ctx mixed stores :
  Shuffle raw ctx mixed -> Forall (local stack) raw ->
  Forall (fun e => owns stack (address e) = false) ctx ->
  consistent stores raw ->
  (consistent stores mixed <-> consistent stores ctx) /\
  partition_by (owns stack) (effects stores mixed) (effects stores raw) (effects stores ctx).
Proof.
  intros shuffle internal external reads.
  destruct (interleaving_by (owns stack) _ _ _ shuffle internal external stores stores stores)
    as [possible after].
  { intro q. now destruct (owns stack q). }
  tauto.
Qed.

(* Compare two arbitrary prefixes of private execution, including scratch
   traffic and writes to saved-register slots. Only the context's own
   actions, grant contents and outside bytes are observations here. *)
Theorem indistinguishable stack s t x y left right ctx w' first second :
  permit stack s = true -> same_public stack s t -> agree_beyond (owns stack) x y ->
  Forall (local stack) left -> Forall (local stack) right ->
  consistent x left -> consistent y right ->
  Path (expose s) ctx w' -> Shuffle left ctx first -> Shuffle right ctx second ->
  permit stack t = true /\
  (exists other, Path (expose t) ctx other /\ same_grants w' other) /\
  (consistent x first <-> consistent y second) /\
  agree_beyond (owns stack) (effects x first) (effects y second).
Proof.
  intros safe visible bytes l r reads1 reads2 path sh1 sh2.
  destruct (private_tags _ _ _ safe visible) as [also same].
  split; [exact also |]. split; [exact (match_path _ _ _ _ path same) |].
  pose proof (proj2 (suspended _ _ _ _ (check _ _ safe) path)) as outside.
  destruct (combined _ _ _ _ _ sh1 l outside reads1) as [admit1 end1].
  destruct (combined _ _ _ _ _ sh2 r outside reads2) as [admit2 end2].
  destruct (context_frame_by (owns stack) ctx outside x y bytes) as [reads final].
  split; [tauto |]. intros q far. now rewrite end1, end2, far, final.
Qed.

(* Separate the private stack accesses from the caller-visible object
   history before relating the mixed state to the erased validator. *)
Definition scratch stack args e := local stack e /\ foreign_event args e.

Definition delivery_from stack run args stores events initial s :=
  forall extra raw ctx w' mixed,
    permit stack s = true -> Path (expose s) ctx w' ->
    Forall (scratch stack args) extra -> Shuffle events extra raw ->
    consistent initial raw -> Shuffle raw ctx mixed ->
    isolated stack w' /\
    (consistent initial mixed <-> consistent initial ctx) /\
    partition_by (owns stack) (effects initial mixed) (effects initial raw) (effects initial ctx) /\
    PacketReentry.returns run args stores (effects initial mixed).

Definition delivery stack run args stores events := delivery_from stack run args stores events stores.

Lemma merge_local stack es extra raw :
  Shuffle es extra raw -> Forall (local stack) es -> Forall (local stack) extra ->
  Forall (local stack) raw.
Proof.
  intro sh. induction sh; intros one two; [constructor | |].
  - inversion one; subst. now constructor; auto.
  - inversion two; subst. now constructor; auto.
Qed.

(* Only the four argument objects have to agree with the checked caller
   history. Context and scratch reads use the complete initial memory. *)
Theorem deliver_from stack model run args stores events initial :
  fits stack args ->
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  observed model run args stores events ->
  (forall q, private args q = true -> B.last_write initial q = B.last_write stores q) ->
  forall s, delivery_from stack run args stores events initial s.
Proof.
  intros contains canonical checked agree s extra raw ctx w' mixed safe path stack_only sh reads schedule.
  destruct (suspended _ _ _ _ (check _ _ safe) path) as [still external].
  pose proof (confined _ _ _ _ _ canonical checked) as accesses.
  assert (internal : Forall (local stack) raw).
  { apply (merge_local _ _ _ _ sh).
    - eapply Forall_impl; [|exact accesses]. intros e hit. exact (contains _ hit).
    - eapply Forall_impl; [|exact stack_only]. intros e hit. exact (proj1 hit). }
  destruct (combined _ _ _ _ _ schedule internal external reads) as [allowed final].
  split; [exact still |]. split; [exact allowed |]. split; [exact final |].
  assert (away : Forall (foreign_event args) extra).
  { eapply Forall_impl; [|exact stack_only]. intros e hit. exact (proj2 hit). }
  destruct (interleaving _ _ _ _ sh accesses away initial stores initial) as [_ atomic].
  { intro q. destruct (private args q) eqn:here; [now apply agree |reflexivity]. }
  destruct (PacketReentry.single _ _ _ _ _ checked) as [_ reply].
  apply (PacketReentry.transfer _ _ _ _ _ checked reply _ (effects initial mixed)).
  intro q. destruct (private args q) eqn:hit; [|reflexivity].
  now rewrite final, (contains _ hit), atomic, hit.
Qed.

Theorem deliver stack model run args stores events :
  fits stack args ->
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  observed model run args stores events ->
  forall s, delivery stack run args stores events s.
Proof.
  intros frame canonical seen.
  exact (deliver_from _ _ _ _ _ _ stores frame canonical seen (fun _ _ => eq_refl)).
Qed.

(* Authorize re-entry from a reachable callback bank. Requiring a grant
   for the nested call excludes any overlap with the suspended stack. *)
Theorem nested stack model run a b x y outer inner s ctx w mixed :
  fits stack a -> permit stack s = true -> Path (expose s) ctx w ->
  bounded_by (arguments b) (active w) ->
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  observed model run a x outer -> observed model run b y inner ->
  Shuffle outer inner mixed ->
  let start := PacketReentry.overlay a x y in
  let final := effects start mixed in
  (forall q, private b q = true -> owns stack q = false) /\
  consistent start mixed /\
  partition a final (effects x outer) (effects y inner) /\
  PacketReentry.returns run a x final /\ PacketReentry.returns run b y final.
Proof.
  intros contains approved path grants canonical first second sh start final.
  pose proof (proj1 (suspended _ _ _ _ (check _ _ approved) path)) as safe.
  pose proof (guard _ _ _ _ _ second) as passed.
  split.
  - intros q hit. apply safe. unfold roots. apply covers_app. left.
    apply grants. now apply (guarded_cover _ _ passed).
  - exact (PacketReentry.both_calls _ _ _ _ _ _ _ _ _ canonical first second
      (PacketReentry.disjoint_call _ _ _ (objects _ _ _ contains safe) grants passed) sh).
Qed.

End PacketSwitcher.
