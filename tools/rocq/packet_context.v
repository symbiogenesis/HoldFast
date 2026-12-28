(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_authored_core packet_history_claim packet_history packet_publication.
Import ListNotations PacketAuthoredCore PacketHistory PacketPublication.

Module PacketContext.

(* Overapproximate what an adversary can do with data capabilities.
   Ignore permissions, alignment, tags and cursor restrictions. Even a
   discarded spill can be recovered. The installed boundary must supply
   all initial roots, including suspended frames and reachable storage.
   [Context contract](../../docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim) *)
Definition Bank := list G.CapArg.
Definition covers (bank : Bank) q := exists c, In c bank /\
  (G.arg_base c <= q < G.arg_base c + G.arg_len c)%N.
Definition bounded_by (child parent : Bank) := forall q, covers child q -> covers parent q.

Record World := world {
  active : Bank;
  saved : list Bank;
  latent : Bank
}.

Definition roots w := active w ++ concat (saved w) ++ latent w.
Definition clean args w := forall q, covers (roots w) q -> private args q = false.
Definition arguments a := [G.ea_arena a; G.ea_result a; G.ea_dst a; G.ea_pkt a].

Lemma covers_app x y q : covers (x ++ y) q <-> covers x q \/ covers y q.
Proof.
  unfold covers. split.
  - intros [c [member bounds]]. apply in_app_or in member. firstorder.
  - intros [[c [member bounds]]|[c [member bounds]]];
      exists c; split; [apply in_or_app |exact bounds |apply in_or_app |exact bounds]; auto.
Qed.

Lemma initial args w : separated args (roots w) -> clean args w.
Proof.
  intros disjoint q [c [member bounds]].
  assert (hit : reachable (roots w) (Read q 0)).
  { eexists _, _. split; [exact (Root _ c member) |exact bounds]. }
  pose proof (root_separation args _ [Read q 0] disjoint (Forall_cons _ hit (Forall_nil _))) as safe.
  exact (Forall_inv safe).
Qed.

(* A capability overlapping a protected object cannot be hidden by
   moving it out of the active register bank. An empty interval has
   no accessible point, so this converse needs a positive length. *)
Theorem clean_root args w c :
  clean args w -> In c (roots w) -> (0 < G.arg_len c)%N -> separated args [c].
Proof.
  intros safe member nonempty cap [<-|bad]; [|contradiction].
  assert (gap : forall base size,
    (0 < size)%N ->
    (forall q, (base <= q < base + size)%N -> private args q = true) ->
    away (G.arg_base c) (G.arg_base c + G.arg_len c) base size).
  { intros b n positive protected. unfold away.
    destruct (N.le_gt_cases (G.arg_base c + G.arg_len c) b); [now left |].
    destruct (N.le_gt_cases (b + n) (G.arg_base c)); [now right |].
    pose (q := N.max b (G.arg_base c)).
    assert (hit : covers (roots w) q) by (exists c; split; [exact member |unfold q; lia]).
    pose proof (safe q hit). specialize (protected q ltac:(unfold q; lia)). congruence. }
  cbv zeta. repeat split; (apply gap; [reflexivity |intros q bounds; apply region;
    unfold G.RESULT_SIZE, G.DST_DESC_SIZE, G.PKT_DESC_SIZE in *; tauto]).
Qed.

Lemma guarded_cover args q :
  G.run_entry_guard args = G.ReachRaw -> private args q = true -> covers (arguments args) q.
Proof.
  unfold G.run_entry_guard. destruct (_ && _) eqn:guard; [|discriminate].
  rewrite !andb_true_iff in guard. destruct guard as [[[[a r] d] p] _].
  apply G.guard_arg_ok_true in a, r, d, p.
  intros _ inside_objects. apply region in inside_objects.
  unfold H.origin, H.destination, P.output, H.packet in inside_objects.
  unfold G.RESULT_SIZE, G.DST_DESC_SIZE, G.PKT_DESC_SIZE in r, d, p.
  destruct inside_objects as [hit|[hit|[hit|hit]]].
  - exists (G.ea_arena args). split; [now left |lia].
  - exists (G.ea_result args). split; [right; now left |lia].
  - exists (G.ea_dst args). split; [right; right; now left |lia].
  - exists (G.ea_pkt args). split; [right; right; right; now left |lia].
Qed.

Lemma guard model run args stores es :
  observed model run args stores es -> G.run_entry_guard args = G.ReachRaw.
Proof.
  intros [_ [d [p [ready _]]]]. unfold H.prepare, H.describe in ready.
  now destruct (G.run_entry_guard args).
Qed.

(* Each frame may select any subset of its effective authority, split it
   or duplicate it. A callback shares the tag store with its caller.
   On return, it can give capabilities back to the suspended frame.
   Re-entry requires authority for the four entire guarded objects. *)
Inductive Step : World -> list Event -> World -> Prop :=
| Access r s t e : covers r (address e) ->
    Step (world r s t) [e] (world r s t)
| Select r s t r' : bounded_by r' r ->
    Step (world r s t) [] (world r' s t)
| Spill r s t c : In c r ->
    Step (world r s t) [] (world r s (c :: t))
| Reload r s t c : In c t ->
    Step (world r s t) [] (world (c :: r) s t)
| Callback r s t child : bounded_by child r ->
    Step (world r s t) [] (world child (r :: s) t)
| Resume r parent s t result : bounded_by result r ->
    Step (world r (parent :: s) t) [] (world (result ++ parent) s t)
| Invoke r s t model run args stores events :
    bounded_by (arguments args) r ->
    erase_proof_steps (core_steps model) = canonical_runtime_steps ->
    observed model run args stores events ->
    Step (world r s t) events (world r s t).

Inductive Path : World -> list Event -> World -> Prop :=
| Stop w : Path w [] w
| Next w es middle rest final :
    Step w es middle -> Path middle rest final -> Path w (es ++ rest) final.

Lemma saved_cap c bank q : In c bank -> covers [c] q -> covers bank q.
Proof.
  intros member [x [[<-|bad] hit]]; [now exists c |contradiction].
Qed.

Theorem no_amplification w es w' :
  Step w es w' ->
  bounded_by (roots w') (roots w) /\
  Forall (fun e => covers (active w) (address e)) es.
Proof.
  intros step. destruct step.
  all: split; [intros q prev; unfold roots in *;
        cbn [active saved latent concat] in *; try assumption |try constructor; auto].
  - now rewrite !covers_app in *; firstorder.
  - change (covers (r ++ concat s ++ ([c] ++ t)) q) in prev.
    rewrite !covers_app in *. pose proof (saved_cap c r q H). tauto.
  - change (covers (([c] ++ r) ++ concat s ++ t) q) in prev.
    rewrite !covers_app in *. pose proof (saved_cap c t q H). tauto.
  - rewrite !covers_app in *. firstorder.
  - rewrite !covers_app in *. firstorder.
  - eapply Forall_impl; [|exact (confined _ _ _ _ _ H0 H1)].
    intros e local. apply H. apply guarded_cover; [eapply guard; eassumption |exact local].
Qed.

Theorem confinement args w es w' :
  Path w es w' -> clean args w ->
  clean args w' /\ Forall (foreign_event args) es.
Proof.
  intro path. induction path as [w|w es middle rest final step path ih]; intro safe.
  - split; [assumption |constructor].
  - destruct (no_amplification _ _ _ step) as [subset accesses].
    destruct (ih (fun q hit => safe q (subset q hit))) as [last tail].
    split; [exact last |]. apply Forall_app. split; [|exact tail].
    eapply Forall_impl; [|exact accesses]. intros e hit.
    apply safe. unfold roots. apply covers_app. now left.
Qed.

Definition protected_call model run args stores es :=
  forall w ctx w' mixed, clean args w -> Path w ctx w' -> Shuffle es ctx mixed ->
    clean args w' /\ (consistent stores mixed <-> consistent stores ctx) /\
    exists dst pkt,
      H.prepare args stores = Some (dst, pkt) /\
      partition args (effects stores mixed)
        (P.publish args (destination_writes model args stores dst pkt) dst
          (classifier_exit (H.snapshot args stores dst pkt))) (effects stores ctx) /\
      PacketHistoryClaim.postcondition run args stores dst pkt (effects stores mixed).

Theorem callbacks model run args stores es :
  isolated model run args stores es -> protected_call model run args stores es.
Proof.
  intros [_ isolated_run] w ctx w' mixed safe path shuffle.
  destruct (confinement _ _ _ _ path safe) as [endpoints outside].
  exact (conj endpoints (isolated_run _ _ shuffle outside)).
Qed.

(* A validator may be interrupted after any prefix. The context may
   choose its next access as an arbitrary function of its earlier reads.
   Prove trace equality even if the private prefixes have different lengths. *)
Lemma consistent_prefix stores pre post :
  consistent stores (pre ++ post) -> consistent stores pre.
Proof.
  revert stores. induction pre as [|[a v|a v] pre ih]; intro stores; cbn [app consistent].
  - auto.
  - intros [read rest]. split; [exact read |now apply ih].
  - apply ih.
Qed.

Lemma prefix_partition model run args stores pre post ctx mixed :
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  observed model run args stores (pre ++ post) ->
  Forall (foreign_event args) ctx -> Shuffle pre ctx mixed ->
  (consistent stores mixed <-> consistent stores ctx) /\
  agree_outside args (effects stores mixed) (effects stores ctx).
Proof.
  intros canonical checked outside sh.
  pose proof (confined _ _ _ _ _ canonical checked) as local.
  apply Forall_app in local as [prefix _].
  destruct checked as [_ [d [p [_ valid]]]].
  pose proof (consistent_prefix stores pre post (read_values _ _ _ _ _ valid)) as reads.
  destruct (interleaving _ _ _ _ sh prefix outside stores stores stores)
    as [possible final].
  { intro q. now destruct (private args q). }
  split; [tauto |]. intros q far. now rewrite final, far.
Qed.

Theorem prefixes model run args x y l l' r r' w ctx w' first second :
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  observed model run args x (l ++ l') -> observed model run args y (r ++ r') ->
  agree_outside args x y -> clean args w -> Path w ctx w' ->
  Shuffle l ctx first -> Shuffle r ctx second ->
  (consistent x first <-> consistent y second) /\
  agree_outside args (effects x first) (effects y second).
Proof.
  intros canonical left right same safe path sh1 sh2.
  pose proof (proj2 (confinement _ _ _ _ path safe)) as outside.
  destruct (prefix_partition _ _ _ _ _ _ _ _ canonical left outside sh1) as [a end1].
  destruct (prefix_partition _ _ _ _ _ _ _ _ canonical right outside sh2) as [b end2].
  destruct (context_frame _ _ outside x y same) as [reads final].
  split; [tauto |]. intros q far. now rewrite (end1 q far), (end2 q far), (final q far).
Qed.

(* An empty callback register set does not imply isolation. It may
   resume a suspended caller or reload a previously spilled alias. *)
Definition alias_at q := G.mkCapArg 1 0 q q 1 G.PERM_LOAD.

Theorem dormant_alias q v :
  let c := alias_at q in
  let read := Read q v in
  Path (world [] [] [c]) [read] (world [c] [] [c]) /\
  Path (world [] [[c]] []) [read] (world [c] [] []).
Proof.
  intros c read.
  assert (hit : covers [c] (address read)).
  { exists c. split; [now left |]. unfold read, c, alias_at.
    cbn [address G.arg_base G.arg_len]. lia. }
  split.
  - eapply (Next _ [] _ [read]); [apply Reload; now left |].
    eapply (Next _ [read] _ []); [now apply Access |constructor].
  - eapply (Next _ [] _ [read]); [apply (Resume [] [c] [] [] []); firstorder |].
    eapply (Next _ [read] _ []); [now apply Access |constructor].
Qed.

Theorem callback_roundtrip q v :
  let cap := G.mkCapArg 1 0 q q 1 G.PERM_LOAD_STORE in
  let w := world [cap] [] [] in
  Path w [Write q v; Read q v] (world [cap] [] [cap]).
Proof.
  intros c w.
  assert (hit : covers [c] q).
  { exists c. split; [now left |]. unfold c. cbn [G.arg_base G.arg_len]. lia. }
  assert (empty : bounded_by [] [c]).
  { intros a [k [bad _]]. contradiction. }
  unfold w.
  eapply (Next _ [] _ [Write q v; Read q v]); [apply Spill; now left |].
  eapply (Next _ [] _ [Write q v; Read q v]); [apply (Callback _ _ _ [] empty) |].
  eapply (Next _ [] _ [Write q v; Read q v]); [apply Reload; now left |].
  eapply (Next _ [Write q v] _ [Read q v]); [apply Access; exact hit |].
  eapply (Next _ [] _ [Read q v]); [apply (Resume _ _ _ _ [] empty) |].
  eapply (Next _ [Read q v] _ []); [apply Access; exact hit |constructor].
Qed.

End PacketContext.
