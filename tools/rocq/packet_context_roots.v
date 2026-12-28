(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Lia.
Require Import packet_history packet_publication packet_context.
Import ListNotations PacketHistory PacketContext.

Module PacketContextRoots.

(* A tagged cell contributes a possible grant as soon as its first byte
   is accessible. Ignore alignment, permission and full-width load checks,
   just as [the callback model](packet_context.v#covers) ignores permissions.
   Include every possible copy of a slot, even if overwritten later. *)
Definition Cells := list (N * G.CapArg).
Definition spans c q := (G.arg_base c <= q < G.arg_base c + G.arg_len c)%N.

Inductive Reach (seeds : Bank) (cells : Cells) : G.CapArg -> Prop :=
| Register c : In c seeds -> Reach seeds cells c
| Follow src q c :
    Reach seeds cells src -> spans src q -> In (q, c) cells -> Reach seeds cells c.

Definition enabled (grants : Bank) (cell : N * G.CapArg) :=
  existsb (fun c => inside (G.arg_base c) (G.arg_len c) (fst cell)) grants.

Lemma enabled_spec grants q c :
  enabled grants (q, c) = true <-> covers grants q.
Proof.
  unfold enabled. rewrite existsb_exists. cbn [fst].
  unfold covers. setoid_rewrite PacketPublication.interval. reflexivity.
Qed.

(* Remove each activated cell before the next round. Even with cycles,
   a chain can add at most one round per cell. *)
Fixpoint visit (rounds : nat) (seeds : Bank) (cells : Cells) : Bank :=
  match rounds with
  | O => seeds
  | S k =>
      match filter (enabled seeds) cells with
      | [] => seeds
      | loaded => visit k (map snd loaded ++ seeds)
          (filter (fun cell => negb (enabled seeds cell)) cells)
      end
  end.

Definition closure seeds cells := visit (length cells) seeds cells.

Lemma progress {A} (p : A -> bool) xs :
  length (filter p xs) + length (filter (fun x => negb (p x)) xs) = length xs.
Proof.
  induction xs as [|x xs ih]; [reflexivity |].
  cbn [filter]. destruct (p x); cbn [negb length]; lia.
Qed.

Lemma included n seeds cells : incl seeds (visit n seeds cells).
Proof.
  revert seeds cells. induction n as [|n ih]; intros seeds cells c member; [assumption |].
  cbn [visit]. destruct (filter (enabled seeds) cells); [assumption |].
  apply ih, in_or_app. now right.
Qed.

Lemma closed n seeds cells :
  length cells <= n ->
  forall q c, In (q, c) cells -> covers (visit n seeds cells) q -> In c (visit n seeds cells).
Proof.
  revert seeds cells. induction n as [|n ih].
  - intros seeds [|x xs] enough q c member; [contradiction |cbn in enough; lia].
  - intros seeds cells enough q c member hit.
    pose proof (progress (enabled seeds) cells) as smaller.
    cbn [visit] in *. destruct (filter (enabled seeds) cells) as [|x xs] eqn:loaded.
    + assert (In (q, c) (filter (enabled seeds) cells)).
      { apply filter_In. split; [exact member |now apply enabled_spec]. }
      now rewrite loaded in H.
    + destruct (enabled seeds (q, c)) eqn:access.
      * apply included, in_or_app. left. rewrite <- loaded.
        apply in_map_iff. exists (q, c). split; [reflexivity |now apply filter_In].
      * eapply ih; [cbn [length] in smaller; lia | |exact hit].
        apply filter_In. split; [exact member |now rewrite access].
Qed.

Lemma justified seeds cells n grants todo :
  (forall c, In c grants -> Reach seeds cells c) ->
  incl todo cells ->
  forall c, In c (visit n grants todo) -> Reach seeds cells c.
Proof.
  revert grants todo. induction n as [|n ih]; intros grants todo prior remaining.
  - exact prior.
  - cbn [visit]. destruct (filter (enabled grants) todo) as [|x xs] eqn:batch; [exact prior |].
    apply ih.
    + intros c member. apply in_app_or in member as [new|old]; [|now apply prior].
      rewrite <- batch in new. apply in_map_iff in new as [[q cap] [eq hit]].
      cbn [snd] in eq. subst cap. apply filter_In in hit as [in_todo access].
      apply enabled_spec in access as [src [known bounds]].
      exact (Follow _ _ src q c (prior _ known) bounds (remaining _ in_todo)).
    + intros key present. apply remaining. now apply filter_In in present as [present _].
Qed.

Theorem exact_closure seeds cells c :
  In c (closure seeds cells) <-> Reach seeds cells c.
Proof.
  split.
  - apply justified; [intros; now constructor |apply incl_refl].
  - intro reached. induction reached as [c known|src q cap path from_seed bounds member].
    + now apply included.
    + exact (closed _ _ _ (Nat.le_refl (length cells)) q cap member
        (ex_intro _ src (conj from_seed bounds))).
Qed.

(* The external bank, all suspended banks and a census of tagged memory
   are inputs to the switcher. No per-slot reachability witnesses or
   transitive list of dormant roots are supplied by its caller. *)
Record Snapshot := snapshot {
  running : Bank;
  waiting : list Bank;
  tags : Cells
}.

Definition seed s := running s ++ concat (waiting s).
Definition expose s := world (running s) (waiting s) (closure (seed s) (tags s)).
Definition owns stack := inside (G.arg_base stack) (G.arg_len stack).
Definition away stack c :=
  (G.arg_len c =? 0)%N || (G.arg_len stack =? 0)%N ||
  (G.arg_base c + G.arg_len c <=? G.arg_base stack)%N ||
  (G.arg_base stack + G.arg_len stack <=? G.arg_base c)%N.

Definition permit stack s := forallb (away stack) (latent (expose s)).
Definition isolated stack w := forall q, covers (roots w) q -> owns stack q = false.

Lemma outside stack c :
  away stack c = true <-> forall q, spans c q -> owns stack q = false.
Proof.
  unfold away, spans, owns. rewrite !orb_true_iff, !N.eqb_eq, !N.leb_le.
  split.
  - intros ok q hit. apply Bool.not_true_is_false. rewrite PacketPublication.interval. lia.
  - intro disjoint. destruct (N.eq_dec (G.arg_len c) 0); [tauto |].
    destruct (N.eq_dec (G.arg_len stack) 0); [tauto |].
    destruct (N.le_gt_cases (G.arg_base c + G.arg_len c) (G.arg_base stack)); [tauto |].
    destruct (N.le_gt_cases (G.arg_base stack + G.arg_len stack) (G.arg_base c)); [tauto |].
    pose (q := N.max (G.arg_base c) (G.arg_base stack)).
    specialize (disjoint q ltac:(unfold q; lia)).
    assert (owns_point : inside (G.arg_base stack) (G.arg_len stack) q = true).
    { apply PacketPublication.interval. unfold q. lia. }
    congruence.
Qed.

Theorem decision stack s :
  permit stack s = true <->
  forall c, Reach (seed s) (tags s) c -> forall q, spans c q -> owns stack q = false.
Proof.
  unfold permit. cbn [expose latent]. rewrite forallb_forall.
  setoid_rewrite exact_closure. setoid_rewrite outside. reflexivity.
Qed.

Theorem check stack s : permit stack s = true -> isolated stack (expose s).
Proof.
  intros ok q [c [member hit]]. rewrite decision in ok.
  apply (ok c); [|exact hit]. unfold roots in member. cbn [expose active saved latent] in member.
  rewrite app_assoc in member. apply in_app_or in member as [reg|cell].
  - now constructor.
  - now apply exact_closure.
Qed.

(* Two external snapshots can see the same tag store while the private
   frames contain entirely different register saves. Compare membership,
   allowing repeated and differently ordered entries in either census. *)
Definition same_public stack s t :=
  running s = running t /\ waiting s = waiting t /\
  forall q c, owns stack q = false -> (In (q, c) (tags s) <-> In (q, c) (tags t)).

Definition same_grants w other :=
  active w = active other /\ saved w = saved other /\
  forall c, In c (latent w) <-> In c (latent other).

Theorem private_tags stack s t :
  permit stack s = true -> same_public stack s t ->
  permit stack t = true /\ same_grants (expose s) (expose t).
Proof.
  intros approved [current [suspended external]].
  assert (base : seed s = seed t) by (unfold seed; now rewrite current, suspended).
  rewrite decision in approved.
  assert (equal : forall c, Reach (seed s) (tags s) c <-> Reach (seed t) (tags t) c).
  { intro c. split.
    - intro history. induction history as [c reg|src q child prev ih bounds cell].
      + constructor. now rewrite <- base.
      + eapply Follow; [exact ih |exact bounds |].
        exact (proj1 (external q child (approved _ prev _ bounds)) cell).
    - intro history. induction history as [c reg|src q child prev ih bounds cell].
      + constructor. now rewrite base.
      + eapply Follow; [exact ih |exact bounds |].
        exact (proj2 (external q child (approved _ ih _ bounds)) cell). }
  split.
  - apply decision. intros c visible. apply approved. now apply equal.
  - split; [exact current |]. split; [exact suspended |].
    intro c. cbn [expose latent]. now rewrite !exact_closure.
Qed.

(* A disconnected cycle contains a stack alias. Making one of its
   locations accessible activates that alias through two other cells. *)
Local Open Scope N_scope.
Theorem controls :
  let stack := G.mkCapArg 1 0 1024 1024 256 G.PERM_LOAD_STORE in
  let read := fun q => G.mkCapArg 1 0 q q 8 G.PERM_LOAD in
  let chain := [(48%N, read 1024); (48%N, read 32); (40%N, read 48); (32%N, read 40)] in
  permit stack (snapshot [read 1016] [[read 1280]] chain) = true /\
  permit stack (snapshot [read 32] [] chain) = false /\
  permit stack (snapshot [] [[]; [read 32]] chain) = false /\
  permit stack (snapshot [] [[read 1017]] []) = false /\
  permit stack (snapshot [G.mkCapArg 1 0 1279 1280 8 G.PERM_LOAD] [] []) = false /\
  permit stack (snapshot [read 32] [] (tl chain)) = true.
Proof. vm_compute. repeat split. Qed.

End PacketContextRoots.
