(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith Bool.Bool Lia.
Require Import packet_authored_core packet_history_claim packet_history packet_publication packet_context.
Import ListNotations PacketAuthoredCore PacketHistory PacketPublication PacketContext.

Module PacketReentry.

(* Form a single initial memory from two caller histories. Keep even
   invalidating writes to private addresses. The histories can disagree
   everywhere, including the starting contents of the other call's arena. *)
Definition overlay args (x y : B.Stores) :=
  filter (fun pair => private args (fst pair)) x ++
  filter (fun pair => negb (private args (fst pair))) y.

Lemma discard (keep : N -> bool) (xs ys : B.Stores) q :
  keep q = false ->
  B.last_write (filter (fun pair => keep (fst pair)) xs ++ ys) q = B.last_write ys q.
Proof.
  intro outside. induction xs as [|[a b] rest ih]; [reflexivity |].
  cbn [filter fst]. destruct (keep a) eqn:retained; [|exact ih].
  cbn [app B.last_write]. destruct (N.eqb_spec a q); [congruence |exact ih].
Qed.

Lemma retain (keep : N -> bool) (xs ys : B.Stores) q :
  keep q = true -> B.last_write ys q = None ->
  B.last_write (filter (fun pair => keep (fst pair)) xs ++ ys) q = B.last_write xs q.
Proof.
  intros inside_call absent. induction xs as [|[a b] rest ih]; [exact absent |].
  cbn [filter fst B.last_write]. destruct (keep a) eqn:retained.
  - cbn [app B.last_write]. now rewrite ih.
  - destruct (N.eqb_spec a q); [congruence |exact ih].
Qed.

Theorem overlay_partition args x y : partition args (overlay args x y) x y.
Proof.
  intro q. unfold overlay. destruct (private args q) eqn:part.
  - apply retain; [exact part |].
    rewrite <- (app_nil_r (filter _ y)). apply (discard (fun a => negb (private args a))).
    now rewrite part.
  - rewrite (discard (private args) _ _ _ part), <- (app_nil_r (filter _ y)).
    apply (retain (fun a => negb (private args a))); [now rewrite part |reflexivity].
Qed.

Definition apart a b := forall q, private b q = true -> private a q = false.

Lemma symmetry a b : apart a b -> apart b a.
Proof.
  intros separate q local. destruct (private b q) eqn:hit; [|reflexivity].
  specialize (separate _ hit). congruence.
Qed.

Lemma disjoint_call outer w inner :
  clean outer w -> bounded_by (arguments inner) (active w) ->
  G.run_entry_guard inner = G.ReachRaw -> apart outer inner.
Proof.
  intros safe available accepted q inside_call.
  apply safe. unfold roots. apply covers_app. left. apply available.
  exact (guarded_cover _ _ accepted inside_call).
Qed.

Lemma commute v c mixed : Shuffle v c mixed -> Shuffle c v mixed.
Proof. intro sh. induction sh; constructor; assumption. Qed.

Definition returns run args stores after :=
  exists dst pkt, H.prepare args stores = Some (dst, pkt) /\
    PacketHistoryClaim.postcondition run args stores dst pkt after.

Lemma single model run args stores es :
  observed model run args stores es -> consistent stores es /\ returns run args stores (effects stores es).
Proof.
  intros [[d [p [prepared [_ [_ [_ post]]]]]] [d' [p' [_ valid]]]].
  split; [exact (read_values _ _ _ _ _ valid) |].
  exists d, p. rewrite effects_initial. now split.
Qed.

Lemma transfer model run a x es :
  observed model run a x es ->
  returns run a x (effects x es) ->
  forall final other, partition a final (effects x es) other -> returns run a x final.
Proof.
  intros [[d [p [ready [entry _]]]] _] [d' [p' [prepared result]]] final other split_after.
  rewrite ready in prepared. injection prepared as <- <-.
  exists d, p. split; [exact ready |].
  apply (release a _ (effects x es)); [|exact entry |exact result].
  intros q inside_call. now rewrite split_after, inside_call.
Qed.

(* Suspending one call and returning through a second is one possible
   shuffle. Both sets of loan, result and backing obligations must hold
   simultaneously in the actual mixed memory after both calls finish. *)
Theorem both_calls model run a b x y left right mixed :
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  observed model run a x left -> observed model run b y right ->
  apart a b -> Shuffle left right mixed ->
  let start := overlay a x y in
  let final := effects start mixed in
  consistent start mixed /\
  partition a final (effects x left) (effects y right) /\
  returns run a x final /\ returns run b y final.
Proof.
  intros canonical first second separate sh start final.
  pose proof (confined _ _ _ _ _ canonical first) as local1.
  pose proof (confined _ _ _ _ _ canonical second) as local2.
  assert (outside1 : Forall (foreign_event b) left).
  { eapply Forall_impl; [|exact local1]. intros e hit. exact (symmetry _ _ separate _ hit). }
  assert (outside2 : Forall (foreign_event a) right).
  { eapply Forall_impl; [|exact local2]. intros e hit. exact (separate _ hit). }
  pose proof (overlay_partition a x y) as combined.
  destruct (interleaving a _ _ _ sh local1 outside2 start x y combined) as [reads bytes].
  destruct (single _ _ _ _ _ first) as [reads1 exit1].
  destruct (single _ _ _ _ _ second) as [reads2 exit2].
  split; [apply reads; now split |]. split; [exact bytes |]. split.
  - exact (transfer _ _ _ _ _ first exit1 _ _ bytes).
  - assert (other : partition b start y start).
    { intro q. destruct (private b q) eqn:hit; [|reflexivity].
      unfold start. now rewrite combined, (separate q hit). }
    destruct (interleaving b _ _ _ (commute _ _ _ sh) local2 outside1 start y start other)
      as [_ opposite].
    exact (transfer _ _ _ _ _ second exit2 _ _ opposite).
Qed.

Theorem same_frame_excluded model run a x es w :
  observed model run a x es -> clean a w -> ~ bounded_by (arguments a) (active w).
Proof.
  intros checked safe available.
  pose proof (disjoint_call _ _ _ safe available (guard _ _ _ _ _ checked)) as no_overlap.
  assert (hit : private a (P.output a + 48) = true) by (apply region; lia).
  specialize (no_overlap _ hit). congruence.
Qed.

(* Place an independently checked second history at a different base.
   The offsets in the scalar descriptors are relative to their own arena.
   Replay the relocated history, without assuming translation invariance. *)
Definition relocate (s : B.Stores) : B.Stores :=
  map (fun p => ((fst p + 4096)%N, snd p)) s.
Definition shift es := map (fun e => match e with
  | Read a v => Read (a + 4096) v
  | Write a v => Write (a + 4096) v
  end) es.

Definition nested cut (outer inner : list Event) := firstn cut outer ++ inner ++ skipn cut outer.

Lemma nest cut outer inner : Shuffle outer inner (nested cut outer inner).
Proof.
  assert (insert : forall pre post, Shuffle (pre ++ post) inner (pre ++ inner ++ post)).
  { intros pre post. induction pre as [|e pre ih]; cbn [app]; [|now constructor].
    induction inner as [|e rest ih]; cbn [app]; [|now apply ContextStep].
    induction post; now constructor. }
  pose proof (insert (firstn cut outer) (skipn cut outer)) as sh.
  rewrite firstn_skipn in sh. exact sh.
Qed.

Definition interposed run a b x y outer inner :=
  let cut := until_clear (P.output a + 48)%N outer in
  let mixed := nested cut outer inner in
  let start := overlay a x y in
  let final := effects start mixed in
  consistent start mixed /\ returns run a x final /\ returns run b y final.

Theorem interpose model run a b x y outer inner :
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  observed model run a x outer -> observed model run b y inner ->
  apart a b -> interposed run a b x y outer inner.
Proof.
  intros canonical first second separated.
  destruct (both_calls _ _ _ _ _ _ _ _ _ canonical first second separated
    (nest (until_clear (P.output a + 48) outer) outer inner)) as [reads [_ replies]].
  exact (conj reads replies).
Qed.

End PacketReentry.
