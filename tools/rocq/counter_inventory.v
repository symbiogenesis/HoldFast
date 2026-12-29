(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import mutation_cell_laws counter_word counter_history counter_footprint
  counter_receipt counter_pending counter_instructions counter_interference.
Import ListNotations.

(* Project all mappings reachable from supplied CPU, device and atomic
   roots. A virtual address can have several possible translations. The
   [physical check](counter_footprint.v#check) must cover every one. *)
Module CounterInventory.
Import MutationCellLaws CounterWord CounterHistory CounterFootprint.
Local Open Scope N_scope.

Record Root := root { domain : nat; rights : Grant }.
Record Window := window {
  space : nat; start : N; stop : N; origin : N
}.

Definition translate w x := origin w + (x - start w).
Definition first r w := N.max (lo (rights r)) (start w).
Definition last r w := N.min (hi (rights r)) (stop w).

Definition project r w :=
  if Nat.eqb (domain r) (space w) && (first r w <? last r w)
  then [grant (kind (rights r)) (translate w (first r w)) (translate w (last r w))]
  else [].

Definition build d private roots windows :=
  layout d private (flat_map (fun r => flat_map (project r) windows) roots).

Definition admits r w x :=
  domain r = space w /\ lo (rights r) <= x < hi (rights r) /\ start w <= x < stop w.

Lemma projection r w x :
  admits r w x -> exists g,
    In g (project r w) /\ kind g = kind (rights r) /\
    lo g <= translate w x < hi g.
Proof.
  intros [id [cap mapped]]. unfold project, first, last. rewrite id, Nat.eqb_refl.
  assert (active : (N.max (lo (rights r)) (start w) <? N.min (hi (rights r)) (stop w)) = true)
    by (apply N.ltb_lt; lia).
  rewrite active. eexists. split; [now left|].
  split; [reflexivity|]. cbn [lo hi]. unfold translate. lia.
Qed.

Lemma fragment d private roots windows r w g :
  In r roots -> In w windows -> In g (project r w) ->
  In g (peers (build d private roots windows)).
Proof.
  intros known mapped member. apply in_flat_map. exists r. split; [assumption|].
  apply in_flat_map. now exists w.
Qed.

(* Equality of the unions for each kind prevents both omitted aliases
   and spurious authority caused by rounding up a clipped mapping. *)
Theorem exact_coverage d private roots windows role p :
  (exists g, In g (peers (build d private roots windows)) /\ kind g = role /\ lo g <= p < hi g)
  <-> exists r w x, In r roots /\ In w windows /\ kind (rights r) = role /\
                      admits r w x /\ translate w x = p.
Proof.
  split.
  - intros [g [member [type span]]]. cbn [build peers] in member.
    apply in_flat_map in member as [r [known sub]].
    apply in_flat_map in sub as [w [mapped hit]].
    unfold project in hit. destruct (_ && _) eqn:valid; [|contradiction].
    destruct hit as [<-|[]]. apply andb_true_iff in valid as [id _]. apply Nat.eqb_eq in id.
    cbn [lo hi] in span. unfold first, last, translate in span.
    exists r, w, (start w + (p - origin w)).
    split; [assumption|]. split; [assumption|]. split; [exact type|].
    unfold admits, translate. repeat split; try assumption; lia.
  - intros [r [w [x [known [mapped [type [access <-]]]]]]].
    destruct (projection _ _ _ access) as [g [member [id bounds]]].
    exists g. split; [eapply fragment; eassumption|]. now rewrite id.
Qed.

(* Derivation preserves the address space and the operation class.
   Bounds can shrink repeatedly, including through an empty subrange. *)
Inductive Derived (roots : list Root) : Root -> Prop :=
| given r : In r roots -> Derived roots r
| restrict r low high :
    Derived roots r -> lo (rights r) <= low -> high <= hi (rights r) ->
    Derived roots (root (domain r) (grant (kind (rights r)) low high)).

Lemma enclosing roots r w x :
  Derived roots r -> admits r w x ->
  exists parent, In parent roots /\ kind (rights parent) = kind (rights r) /\ admits parent w x.
Proof.
  intro chain. induction chain as [r known|r low high _ ih left right].
  - intros access. now exists r.
  - intros [id [bounds mapped]]. apply ih. cbn [rights lo hi] in bounds.
    unfold admits. repeat split; try assumption; lia.
Qed.

Theorem physical_access d private roots windows cc r w x :
  let l := build d private roots windows in
  check l cc = true ->
  Derived roots r -> In w windows -> admits r w x ->
  let p := translate w x in
  p < limit d /\ (p < address l \/ address l + 64 <= p) /\
  match kind (rights r) with
  | Cpu | Device => p < cursor d \/ cursor d + 8 <= p
  | Atomic id gen => id = cc_id cc /\ gen = cc_gen cc /\ cursor d <= p < cursor d + 8
  end.
Proof.
  intros l ok chain mapped access p.
  destruct (enclosing _ _ _ _ chain access) as [parent [known [role covers]]].
  assert (hit : exists g, In g (peers l) /\ kind g = kind (rights r) /\ lo g <= p < hi g).
  { apply exact_coverage. now exists parent, w, x. }
  destruct hit as [g [member [id bytes]]].
  destruct (alias_exclusion _ _ _ ok member) as [within [safe law]].
  rewrite id in law. change (count l) with d in *.
  split; [lia|]. split; [lia|]. destruct (kind (rights r)); intuition lia.
Qed.

Definition contains r w x n :=
  admits r w x /\ 0 < n /\ x + n <= hi (rights r) /\ x + n <= stop w.

Lemma clipped d private roots windows r w x n :
  Derived roots r -> In w windows -> contains r w x n ->
  exists g, In g (peers (build d private roots windows)) /\
    kind g = kind (rights r) /\ lo g <= translate w x /\ translate w x + n <= hi g.
Proof.
  intros chain known. induction chain as [r inside|r low high _ ih left right].
  - intros [access [pos [cap fit]]].
    destruct (projection _ _ _ access) as [g [hit [role span]]].
    exists g. split; [eapply fragment; eassumption|]. split; [assumption|]. split; [tauto|].
    unfold project in hit. destruct (_ && _); [|contradiction].
    destruct hit as [<-|[]]. cbn [hi]. unfold translate, last.
    destruct access as [_ [_ bounds]]. lia.
  - intros [[id [bounds region]] [pos [fits end']]]. apply ih.
    cbn [rights lo hi] in bounds, fits. unfold contains, admits. intuition lia.
Qed.

(* A write authorized through one contiguous window is an actual event
   of the [interference model](counter_footprint.v#interfere). *)
Theorem mapped_write d private roots windows cc r w x width m v :
  let l := build d private roots windows in
  check l cc = true -> Derived roots r -> In w windows ->
  contains r w x (N.of_nat width) -> (kind (rights r) = Cpu \/ kind (rights r) = Device) ->
  let p := translate w x in
  let m' := store_scalar m p width v in
  (exists index, interfere l m index p width v = Some m') /\
  Agrees (cursor d) 8 m m' /\ Agrees (address l) 64 m m' /\ observe d m' = observe d m.
Proof.
  intros l ok chain known held regular p m'.
  destruct (clipped d private _ _ _ _ _ _ chain known held) as [g [member [role [low high]]]].
  apply In_nth_error in member as [i found].
  change (nth_error (peers l) i = Some g) in found.
  assert (step : interfere l m i p width v = Some m').
  { unfold interfere. rewrite found, role. destruct held as [_ [pos _]].
    assert (in_bounds : (lo g <=? p) && (0 <? N.of_nat width) && (p + N.of_nat width <=? hi g) = true)
      by (rewrite !andb_true_iff, N.leb_le, N.ltb_lt, N.leb_le; auto).
    destruct regular as [-> | ->]; now rewrite in_bounds. }
  split; [now exists i|exact (isolated_store _ _ _ _ _ _ _ _ ok step)].
Qed.

Theorem mapped_atomic d private roots windows cc r w x id gen m word n :
  let l := build d private roots windows in
  check l cc = true -> Derived roots r -> In w windows -> contains r w x 8 ->
  kind (rights r) = Atomic id gen ->
  translate w x = cursor d /\ id = cc_id cc /\ gen = cc_gen cc /\
  exists g, In g (peers l) /\ kind g = Atomic id gen /\
    execute (narrow d g) m word n = execute d m word n.
Proof.
  intros l ok chain known held atomic.
  destruct (clipped d private _ _ _ _ _ _ chain known held) as [g [member [role [low high]]]].
  rewrite atomic in role.
  destruct (alias_exclusion _ _ _ ok member) as [_ [_ precise]]. rewrite role in precise.
  change (count l) with d in precise. destruct precise as [name [epoch [base top]]].
  split; [lia|]. split; [assumption|]. split; [assumption|]. exists g.
  split; [assumption|]. split; [assumption|].
  exact (proj2 (proj2 (peer_execution _ _ _ _ _ _ _ _ ok member role))).
Qed.

Definition sources := [root 1 (grant Cpu 12 20); root 2 (grant Device 0 128);
                       root 1 (grant (Atomic 9 7) 32 40)].
Definition mappings := [window 1 8 24 20; window 1 32 40 32; window 2 0 24 104].
Definition permitted ws := check (build demo_counter demo_record sources ws) demo_cell.

Example projected :
  build demo_counter demo_record sources mappings = demo_layout /\
  permitted (window 3 0 128 0 :: mappings) = true /\
  permitted (window 1 20 32 40 :: mappings) = true /\
  permitted (window 2 7 15 24 :: mappings) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example translated_refusals :
  permitted (window 1 19 20 32 :: mappings) = false /\
  permitted (window 2 63 65 103 :: mappings) = false /\
  permitted (window 1 12 20 40 :: mappings) = false /\
  permitted (window 1 32 39 32 :: mappings) = false /\
  permitted (window 1 32 40 31 :: mappings) = false /\
  permitted (window 2 0 25 104 :: mappings) = false /\
  check (build demo_counter demo_record
    (root 1 (grant (Atomic 9 6) 32 40) :: sources) mappings) demo_cell = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* A transfer spanning several windows is a list of individually
   authorized chunks in issue order. There is no atomicity assumption
   between chunks. This includes repeated or aliased destinations. *)
Import CounterReceipt CounterPending CounterInstructions CounterInterference.

Record Chunk := chunk { source : Root; segment : Window; location : N; size : nat; value : N }.
Definition allowed roots windows a :=
  Derived roots (source a) /\ In (segment a) windows /\
  contains (source a) (segment a) (location a) (N.of_nat (size a)) /\
  (kind (rights (source a)) = CounterFootprint.Cpu \/ kind (rights (source a)) = Device).
Definition write m a := store_scalar m (translate (segment a) (location a)) (size a) (value a).

(* The next counter instruction may start from the resulting bank even
   when the worker has written only part of its receipt. *)
Theorem scatter d private roots windows cc c t cpu0 signal chunks :
  let l := build d private roots windows in
  check l cc = true -> Forall (allowed roots windows) chunks ->
  let bank' := fold_left write chunks (mem cpu0) in
  Agrees (address l) 64 (mem cpu0) bank' /\ observe d bank' = observe d (mem cpu0) /\
  exists events, length events = length chunks /\ flat_map command events = [] /\
    weave l c (install t (mem cpu0)) cpu0 signal (map Remote events) =
      Some (install t bank', replace cpu0 bank', signal).
Proof.
  intros l ok legal. revert cpu0. induction legal as [|a more access _ ih]; intro cpu0.
  - cbn [fold_left]. split; [apply same|]. split; [reflexivity|].
    exists []. destruct cpu0. repeat split; reflexivity.
  - destruct access as [chain [known [held regular]]].
    destruct (mapped_write d private roots windows cc (source a) (segment a) (location a) (size a)
      (mem cpu0) (value a) ok chain known held regular) as [[index issued] [_ [framed observed]]].
    fold l in issued. pose (m := write (mem cpu0) a).
    destruct (ih (replace cpu0 m)) as [rest [seen [steps [counted [empty run]]]]].
    cbn [fold_left]. split; [exact (combine _ _ _ _ _ framed rest)|].
    split; [exact (eq_trans seen observed)|].
    exists (ExternalWrite index (translate (segment a) (location a)) (size a) (value a) :: steps).
    split; [cbn [length]; now rewrite counted|]. split; [exact empty|].
    cbn [weave map peer install counter packet_slot bank on_bank]. rewrite issued.
    exact run.
Qed.

Definition split_write :=
  [chunk (root 2 (grant Device 6 8)) (window 2 0 8 104) 6 2 0x3412;
   chunk (root 2 (grant Device 8 10)) (window 2 8 16 120) 8 2 0x7856].

Example scattered_bytes :
  let ws := [window 2 0 8 104; window 2 8 16 120] in
  let after := fold_left write split_write (bank seeded_record) in
  permitted ws = true /\ Forall (allowed sources ws) split_write /\
  load 2 110 (bytes after) = Some 0x3412 /\ load 2 120 (bytes after) = Some 0x7856 /\
  bytes after 112 = None /\ bytes after 119 = None /\ read_words 40 8 after = Some demo.
Proof.
  cbv zeta. split; [reflexivity|]. split.
  - apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]].
    all: unfold allowed; split.
    1,3: apply (restrict _ (root 2 (grant Device 0 128))); [apply given; now right; left|easy|easy].
    all: split; [cbn; auto|].
    all: unfold contains, admits; cbn [segment source location size domain rights space start stop lo hi kind];
      split; [repeat split; try reflexivity; lia|right; reflexivity].
  - vm_compute. repeat split; reflexivity.
Qed.

End CounterInventory.
