(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.NArith Lia.
Require Import packet_authored_core packet_history packet_history_claim.
Import ListNotations PacketAuthoredCore PacketHistory.

Module PacketPublication.

(* The [entry contract](../../docs/language/first-release.md#foreign-entry)
   reserves complete objects, including their tail padding. *)
Definition private args q :=
  inside (H.origin args) G.ARENA_SIZE q || inside (P.output args) G.RESULT_SIZE q ||
  inside (H.destination args) G.DST_DESC_SIZE q || inside (H.packet args) G.PKT_DESC_SIZE q.

Lemma interval base width q :
  inside base width q = true <-> (base <= q < base + width)%N.
Proof. unfold inside. now rewrite andb_true_iff, N.leb_le, N.ltb_lt. Qed.

Lemma region args q :
  private args q = true <->
    (H.origin args <= q < H.origin args + G.ARENA_SIZE \/
     P.output args <= q < P.output args + 56 \/
     H.destination args <= q < H.destination args + 40 \/
     H.packet args <= q < H.packet args + 40)%N.
Proof.
  unfold private, G.RESULT_SIZE, G.DST_DESC_SIZE, G.PKT_DESC_SIZE.
  rewrite !orb_true_iff, !interval. tauto.
Qed.

Definition address e := match e with Read q _ | Write q _ => q end.
Definition local_event args e := private args (address e) = true.

Lemma packet_extent inp : (reads_allowed inp <= Layout.length (pi_packet inp))%N.
Proof.
  unfold reads_allowed, classifier_exit.
  destruct (framing_ok inp) eqn:frame; cbn [negb]; [|lia].
  unfold framing_ok, pi_pkt_len in frame. rewrite !andb_true_iff, !Nat.leb_le in frame.
  destruct (header_ok inp); cbn [negb]; [|lia].
  destruct (length_ok inp) eqn:len; cbn [negb]; [|lia].
  unfold length_ok, pi_pkt_len in len. rewrite !andb_true_iff, !Nat.leb_le in len.
  destruct (checksum_ok inp); cbn [negb]; lia.
Qed.

Lemma read_confined args inp q :
  Layout.represents G.ARENA_SIZE (pi_packet inp) ->
  readable args inp q = true -> private args q = true.
Proof.
  intros [_ fits]. unfold readable, R.start. rewrite !orb_true_iff, !interval, region.
  pose proof (packet_extent inp). lia.
Qed.

(* Show confinement of every store, even when a later store overwrites
   the same address. A final-state frame alone cannot establish this. *)
Definition extends args (before after : B.Stores) :=
  exists writes, after = writes ++ before /\ Forall (fun w => private args (fst w) = true) writes.

Lemma trans args x y z : extends args x y -> extends args y z -> extends args x z.
Proof.
  intros [a [-> ha]] [b [-> hb]]. exists (b ++ a).
  split; [apply app_assoc |now apply Forall_app].
Qed.

Lemma push_confined args base data stores n :
  (P.output args <= base /\ base + N.of_nat n <= P.output args + 52)%N ->
  extends args stores (P.push base data stores n).
Proof.
  induction n as [|n ih]; intro bounds.
  - exists []. now split; constructor.
  - destruct (ih ltac:(lia)) as [writes [e all]].
    cbn [P.push]. rewrite e.
    eexists (_ :: writes). split; [reflexivity |].
    constructor; [apply region; cbn [fst]; lia |exact all].
Qed.

Lemma prefix_confined args stores dst base data n :
  (H.origin args <= base /\ base + N.of_nat n <= H.origin args + G.ARENA_SIZE)%N ->
  extends args stores (@R.prefix (H.bank args dst) stores base data n).
Proof.
  induction n as [|n ih]; intro bounds.
  - exists []. now split; constructor.
  - destruct (ih ltac:(lia)) as [writes [e all]].
    cbn [R.prefix R.put H.bank]. rewrite e.
    eexists (_ :: writes). split; [reflexivity |].
    constructor; [apply region; cbn [fst]; unfold R.at_offset; lia |exact all].
Qed.

Lemma writes_confined model args stores dst pkt :
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  Layout.represents G.ARENA_SIZE dst ->
  extends args stores (ordered model args stores dst pkt).
Proof.
  intros canonical [_ fits]. unfold ordered.
  set (inp := H.snapshot args stores dst pkt).
  destruct (R.write_extents model inp (H.octet args stores dst) canonical)
    as [scrub [copy _]].
  assert (limit : R.scrub_count (eval_authored_core model inp) <= N.to_nat (Layout.length dst)).
  { rewrite scrub. destruct (framing_ok inp) eqn:frame; [|lia].
    unfold framing_ok in frame. rewrite !andb_true_iff, !Nat.leb_le in frame.
    change (8 <= pi_dst_len inp). tauto. }
  apply (trans args _ (destination_writes model args stores dst pkt)).
  - unfold destination_writes, R.apply_writes. fold inp. unfold R.start.
    eapply trans; [|apply prefix_confined; lia]. apply prefix_confined. lia.
  - unfold publication, P.publish. destruct (classifier_exit inp);
      try (apply push_confined; lia).
    eapply trans; [|apply push_confined; lia]. apply push_confined. lia.
Qed.

Lemma local_writes args events :
  Forall (fun w => private args (fst w) = true) (effects [] events) ->
  forall a v, In (Write a v) events -> private args a = true.
Proof.
  induction events as [|[b x|b x] rest ih]; cbn [effects]; intros all a v member.
  - contradiction.
  - destruct member as [bad|member]; [discriminate |now apply (ih all a v)].
  - rewrite effects_initial in all. apply Forall_app in all as [tail one].
    destruct member as [eq|member]; [|now apply (ih tail a v)].
    injection eq as -> ->. inversion one. assumption.
Qed.

Theorem confined model run args stores events :
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  observed model run args stores events -> Forall (local_event args) events.
Proof.
  intros canonical [[dst [pkt [ready [protected [order _]]]]] [d [p [prepared valid]]]].
  rewrite ready in prepared. injection prepared as <- <-.
  pose proof (Layout.destination_representation _ _ _ _ protected) as df.
  pose proof (Layout.packet_representation _ _ _ _ protected) as pf.
  destruct (writes_confined model args stores dst pkt canonical df) as [writes [same all]].
  rewrite same in order. apply app_inv_tail in order. subst writes.
  pose proof (local_writes args events all) as writes_ok.
  apply Forall_forall. intros e member. destruct e as [a v|a v]; [|now apply (writes_ok a v)].
  assert (allowed : forall pending history es,
    Valid args (H.snapshot args stores dst pkt) pending history es ->
    In (Read a v) es -> readable args (H.snapshot args stores dst pkt) a = true).
  { intros pending history es good. induction good; [contradiction | |].
    - intros [eq|later]; [now inversion eq; subst |now apply IHgood].
    - intros [eq|later]; [discriminate |now apply IHgood]. }
  exact (read_confined args (H.snapshot args stores dst pkt) a pf (allowed _ _ _ valid member)).
Qed.

(* Context steps can intervene at any byte boundary, including between
   writing and clearing the result permission word. Only the order within
   each stream is fixed. A read records both its address and value. *)
Inductive Shuffle : list Event -> list Event -> list Event -> Prop :=
| Idle : Shuffle [] [] []
| Validator e v c both : Shuffle v c both -> Shuffle (e :: v) c (e :: both)
| ContextStep e v c both : Shuffle v c both -> Shuffle v (e :: c) (e :: both).

Fixpoint consistent stores events :=
  match events with
  | [] => True
  | Read a v :: rest => B.last_write stores a = Some v /\ consistent stores rest
  | Write a v :: rest => consistent ((a, Some v) :: stores) rest
  end.

Lemma read_values args inp pending stores events :
  Valid args inp pending stores events -> consistent stores events.
Proof. intro valid. induction valid; cbn [consistent]; auto. Qed.

Definition partition_by (owns : N -> bool) mixed validator context := forall q,
  B.last_write mixed q =
    if owns q then B.last_write validator q else B.last_write context q.

Definition partition args := partition_by (private args).

Definition foreign_event args e := private args (address e) = false.

Theorem interleaving_by owns v c both :
  Shuffle v c both ->
  Forall (fun e => owns (address e) = true) v -> Forall (fun e => owns (address e) = false) c ->
  forall m x y, partition_by owns m x y ->
    (consistent m both <-> consistent x v /\ consistent y c) /\
    partition_by owns (effects m both) (effects x v) (effects y c).
Proof.
  intros shuffle. induction shuffle as [|e v c both sh ih|e v c both sh ih];
    intros local outside m x y split_mem.
  - cbn [consistent effects]. tauto.
  - inversion local as [|? ? here tail]; subst. specialize (ih tail outside).
    destruct e as [a b|a b]; change (owns a = true) in here; cbn [consistent effects].
    + destruct (ih m x y split_mem) as [values end_state].
      rewrite split_mem, here, values. tauto.
    + apply ih. intros q. cbn [B.last_write]. rewrite split_mem.
      destruct (N.eqb_spec a q); [subst; now rewrite here |reflexivity].
  - inversion outside as [|? ? here tail]; subst. specialize (ih local tail).
    destruct e as [a b|a b]; change (owns a = false) in here; cbn [consistent effects].
    + destruct (ih m x y split_mem) as [values end_state].
      rewrite split_mem, here, values. tauto.
    + apply ih. intros q. cbn [B.last_write]. rewrite split_mem.
      destruct (N.eqb_spec a q); [subst; now rewrite here |reflexivity].
Qed.

Theorem interleaving args v c both :
  Shuffle v c both ->
  Forall (local_event args) v -> Forall (foreign_event args) c ->
  forall m x y, partition args m x y ->
    (consistent m both <-> consistent x v /\ consistent y c) /\
    partition args (effects m both) (effects x v) (effects y c).
Proof. exact (interleaving_by (private args) v c both). Qed.

Section Observations.
Context (args : G.EntryArgs) (x y : B.Stores)
        (same : forall q, private args q = true -> B.last_write x q = B.last_write y q).

Lemma word a width :
  (P.output args <= a /\ a + N.of_nat width <= P.output args + 52)%N ->
  B.little_endian x a width = B.little_endian y a width.
Proof.
  revert a. induction width as [|n ih]; intros a fits; [reflexivity |].
  cbn [B.little_endian]. rewrite same by (apply region; lia).
  now rewrite ih by lia.
Qed.

Lemma unchanged_fields dst exit :
  P.result_bytes args dst exit y -> P.result_bytes args dst exit x.
Proof.
  intros [values written]. split.
  - intro f. unfold P.read_field. rewrite word; [exact (values f) |].
    destruct f as [| | | []];
      cbn [Layout.result_field_offset Layout.result_field_width
           Layout.descriptor_field_offset Layout.descriptor_field_width]; lia.
  - intros q member. unfold B.written. rewrite same; [exact (written q member) |].
    change (P.output args <= q < P.output args + 52)%N in member. apply region. lia.
Qed.

Theorem release run stores dst pkt :
  H.protected args stores dst pkt ->
  PacketHistoryClaim.postcondition run args stores dst pkt y ->
  PacketHistoryClaim.postcondition run args stores dst pkt x.
Proof.
  intros entry. unfold PacketHistoryClaim.postcondition. cbv zeta.
  intros [description checked]. split.
  - unfold H.describe.
    rewrite (H.unchanged_descriptor y x (H.destination args) true)
      by (intros; apply same, region; lia).
    rewrite (H.unchanged_descriptor y x (H.packet args) false)
      by (intros; apply same, region; lia).
    exact description.
  - destruct (run _ _) as [[result post]|]; [|contradiction].
    destruct checked as [exit [values [view [dest [input [rights authority]]]]]].
    split; [exact exit |]. split; [exact (unchanged_fields _ _ values) |]. split.
    + rewrite (H.unchanged_descriptor y x _ false)
        by (intros; apply same, region; unfold P.output; lia).
      exact view.
    + assert (bytes : forall q, (H.origin args <= q < H.origin args + G.ARENA_SIZE)%N ->
        B.last_write x q = B.last_write y q).
      { intros q in_bounds. apply same, region. now left. }
      split; [exact (backing x y args dst _ _ bytes _ _ dest) |].
      split; [exact (backing x y args dst _ _ bytes _ _ input) |].
      pose proof (Layout.destination_representation _ _ _ _ entry) as df.
      pose proof (Layout.packet_representation _ _ _ _ entry) as pf.
      exact (conj (access x y args dst _ _ bytes (H.snapshot args stores dst pkt) df pf result rights)
        authority).
Qed.
End Observations.

(* The environment supplies separation over all its accesses while the
   call is active. Derive both directions of trace consistency. An actual
   mixed execution yields only stand-alone context observations, and every
   supported schedule reproduces the stand-alone reads. *)
Definition isolated model run args stores events :=
  Forall (local_event args) events /\
  forall context both, Shuffle events context both -> Forall (foreign_event args) context ->
    (consistent stores both <-> consistent stores context) /\
    exists dst pkt,
      H.prepare args stores = Some (dst, pkt) /\
      let final := effects stores both in
      let atomic := P.publish args (destination_writes model args stores dst pkt) dst
        (classifier_exit (H.snapshot args stores dst pkt)) in
      partition args final atomic (effects stores context) /\
      PacketHistoryClaim.postcondition run args stores dst pkt final.

Theorem isolation model run args stores events :
  erase_proof_steps (core_steps model) = canonical_runtime_steps ->
  observed model run args stores events -> isolated model run args stores events.
Proof.
  intros canonical observed_run.
  pose proof (confined _ _ _ _ _ canonical observed_run) as local.
  split; [exact local |]. intros context both sh outside.
  destruct (interleaving args _ _ _ sh local outside stores stores stores)
    as [values end_state].
  { intro q. now destruct (private args q). }
  destruct observed_run as [[dst [pkt [ready [entry [_ [atomic after]]]]]] [d [p [_ valid]]]].
  pose proof (read_values _ _ _ _ _ valid) as private_reads.
  split; [tauto |]. exists dst, pkt. split; [exact ready |].
  rewrite (effects_initial stores events) in end_state.
  split.
  - intro q. rewrite end_state. destruct (private args q); [apply atomic |reflexivity].
  - apply (release args _ (effects [] events ++ stores)); [|exact entry |exact after].
    intros q inside_call. now rewrite end_state, inside_call.
Qed.

(* Model the effective bounds of every context root. A derived capability
   may narrow its extent and move its cursor. Closure of all reachable
   authority under these steps is a premise for the installed machine. *)
Inductive Derived (roots : list G.CapArg) : N -> N -> Prop :=
| Root cap : In cap roots -> Derived roots (G.arg_base cap) (G.arg_base cap + G.arg_len cap)%N
| Narrow lo hi lo' hi' : Derived roots lo hi ->
    (lo <= lo' <= hi' /\ hi' <= hi)%N -> Derived roots lo' hi'.

Definition reachable roots e :=
  exists lo hi, Derived roots lo hi /\ (lo <= address e < hi)%N.

Definition away lo hi base size := (hi <= base \/ base + size <= lo)%N.

Definition separated args roots := forall cap, In cap roots ->
  let lo := G.arg_base cap in
  let hi := (lo + G.arg_len cap)%N in
  away lo hi (H.origin args) G.ARENA_SIZE /\
  away lo hi (P.output args) G.RESULT_SIZE /\
  away lo hi (H.destination args) G.DST_DESC_SIZE /\
  away lo hi (H.packet args) G.PKT_DESC_SIZE.

Theorem root_separation args roots context :
  separated args roots -> Forall (reachable roots) context -> Forall (foreign_event args) context.
Proof.
  intros apart. rewrite !Forall_forall. intros covered e member.
  destruct (covered e member) as [lo [hi [derived hit]]].
  unfold foreign_event. induction derived.
  - specialize (apart cap H). cbv zeta in apart.
    unfold away, G.RESULT_SIZE, G.DST_DESC_SIZE, G.PKT_DESC_SIZE in apart.
    apply not_true_is_false. rewrite region. lia.
  - apply IHderived. lia.
Qed.

(* The context's backing starts just after the packet descriptor. Moving
   a cursor there does not make an overlapping root safe. *)
Theorem root_controls :
  let cap := G.mkCapArg 1 0 288 288 8 G.PERM_LOAD_STORE in
  let context := [Write 290 37; Read 290 37] in
  separated B.control_args [cap] /\
  Forall (reachable [cap]) context /\
  consistent [] context /\
  ~ consistent [] (rev context) /\
  ~ separated B.control_args [G.mkCapArg 1 0 287 288 2 G.PERM_LOAD] /\
  ~ separated B.control_args [G.mkCapArg 1 0 204 204 4 G.PERM_LOAD] /\
  ~ separated B.control_args [G.mkCapArg 1 0 200 200 1 G.PERM_LOAD].
Proof.
  intros cap context. split.
  - intros c [<-|bad]; [|contradiction].
    vm_compute. repeat split; right; discriminate || reflexivity.
  - assert (derived : Derived [cap] 290 291).
    { apply (Narrow [cap] _ _ _ _ (Root [cap] cap (or_introl eq_refl))).
      vm_compute. repeat split; discriminate || reflexivity. }
    split.
    + apply Forall_forall. intros e member. exists 290%N, 291%N.
      split; [exact derived |]. destruct member as [<-|[<-|bad]];
        [cbn [address]; lia |cbn [address]; lia |contradiction].
    + split; [now split |]. split; [intros [bad _]; discriminate |].
      split; [|split]; intro separated_root;
        specialize (separated_root _ (or_introl eq_refl));
        vm_compute in separated_root; intuition discriminate.
Qed.

Definition agree_beyond (owns : N -> bool) x y := forall q, owns q = false ->
  B.last_write x q = B.last_write y q.

Definition agree_outside args := agree_beyond (private args).

Lemma context_frame_by (owns : N -> bool) context :
  Forall (fun e => owns (address e) = false) context ->
  forall x y, agree_beyond owns x y ->
    (consistent x context <-> consistent y context) /\
    agree_beyond owns (effects x context) (effects y context).
Proof.
  intros outside. induction outside as [|[a v|a v] rest here tail ih];
    intros x y same; cbn [consistent effects].
  - tauto.
  - destruct (ih x y same) as [reads final]. rewrite (same a here), reads. tauto.
  - apply ih. intros q apart. cbn [B.last_write]. now rewrite same by exact apart.
Qed.

Lemma context_frame args context :
  Forall (foreign_event args) context ->
  forall x y, agree_outside args x y ->
    (consistent x context <-> consistent y context) /\
    agree_outside args (effects x context) (effects y context).
Proof. exact (context_frame_by (private args) context). Qed.

(* The two calls can have different inputs, paths and numbers of internal
   events. The observation here is the context's own byte accesses before
   return. Timing and the final reply are intentionally outside this claim. *)
Theorem noninterference model run args x y left right context first second :
  isolated model run args x left -> isolated model run args y right ->
  agree_outside args x y -> Forall (foreign_event args) context ->
  Shuffle left context first -> Shuffle right context second ->
  (consistent x first <-> consistent y second) /\
  agree_outside args (effects x first) (effects y second).
Proof.
  intros [_ l] [_ r] same outside a b.
  destruct (l _ _ a outside) as [lreads [d [p [_ [lbytes _]]]]].
  destruct (r _ _ b outside) as [rreads [d' [p' [_ [rbytes _]]]]].
  destruct (context_frame args context outside x y same) as [reads final].
  split; [tauto |]. intros q apart. rewrite lbytes, rbytes, apart. now apply final.
Qed.

(* A context that still has a readable result alias can see a transient
   writable descriptor. Locate the clear in the actual event stream,
   allowing unrelated reads before and after it. *)
Fixpoint until_clear q events :=
  match events with
  | [] => 0
  | Write a 0%N :: rest => if N.eqb a q then 0 else S (until_clear q rest)
  | _ :: rest => S (until_clear q rest)
  end.

Definition insert_read q events :=
  let cut := until_clear q events in
  firstn cut events ++ Read q 1 :: skipn cut events.

Lemma insert_shuffle q events : Shuffle events [Read q 1] (insert_read q events).
Proof.
  assert (middle : forall before after,
    Shuffle (before ++ after) [Read q 1] (before ++ Read q 1 :: after)).
  { induction before as [|e prefix ih]; intro suffix; cbn [app]; [|now constructor].
    apply ContextStep. induction suffix; now constructor. }
  unfold insert_read. pose proof (middle (firstn (until_clear q events) events)
    (skipn (until_clear q events) events)) as sh.
  now rewrite firstn_skipn in sh.
Qed.

Definition exposed args stores events :=
  let q := (P.output args + 48)%N in
  let before := effects stores (firstn (until_clear q events) events) in
  let mixed := insert_read q events in
  Shuffle events [Read q 1] mixed /\
  consistent stores mixed /\
  ~ consistent stores [Read q 1] /\
  ~ foreign_event args (Read q 1) /\
  B.decode_descriptor before (P.view_address args) true =
    Some (Layout.span 68 68 4) /\
  B.decode_descriptor (effects stores mixed) (P.view_address args) true = None /\
  effects stores mixed = effects stores events.

End PacketPublication.
