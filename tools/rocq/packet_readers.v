(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool NArith.NArith Lia.
Require Import sync_core packet_caller packet_steps packet_execution packet_consumer
  packet_view packet_revocation packet_owner packet_authored_core packet_history_claim.
Import ListNotations PacketAuthoredCore.

Module PacketReaders.
Import PacketSteps PacketExecution SyncCore.
Module U := PacketConsumer.
Module V := PacketRevocation.
Module O := PacketOwner.

(* Key zero denotes the returned loan. Later keys denote new shared
   siblings of that loan on the same owner. The trusted dispatcher
   keeps one isolated bank for each key and never recycles a key. *)
Definition loan k := mkLoan (2+k) 1 true (negb (Nat.eqb k 0)) true (20+k).
Definition state keys :=
  mkDelta (d_init PacketCaller.restored)
    (match keys with [] => d_owners PacketCaller.restored | _ => d_owners PacketCaller.returned end)
    (map loan keys) (map (fun k => 20+k) keys).

Lemma endpoints : state [0] = PacketCaller.returned /\ state [] = PacketCaller.restored.
Proof. now split. Qed.

Lemma fresh k keys : ~ In k keys ->
  existsb (fun old => Nat.eqb (2+k) (ln_id old)) (map loan keys) = false /\
  existsb (Nat.eqb (20+k)) (map (fun i => 20+i) keys) = false.
Proof.
  intro absent. split; apply not_true_is_false; rewrite existsb_exists;
    intros [v [member eq]]; apply in_map_iff in member as [n [<- inside]];
    apply Nat.eqb_eq in eq; cbn [loan ln_id] in eq;
    assert (n = k) by lia; subst; contradiction.
Qed.

Lemma acquire k keys sig st :
  keys <> [] -> k <> 0 -> ~ In k keys ->
  eval_cmd sig st (state keys) (CAcquireLoan (loan k)) =
    Some (VUnit, ExitNormal, st, state (k :: keys), eff_empty).
Proof.
  intros nonempty local unused. destruct (fresh _ _ unused) as [id duty].
  cbn [eval_cmd]. unfold can_acquire.
  cbn [loan ln_active ln_local ln_parent ln_id ln_duty state d_loans d_duties].
  rewrite id, duty, (proj2 (Nat.eqb_neq _ _) local).
  assert (shared : has_only_shared_loans_for 1 (map loan keys) = true).
  { unfold has_only_shared_loans_for. apply andb_true_iff. split.
    - destruct keys; [contradiction|reflexivity].
    - rewrite forallb_forall. intros v member.
      apply in_map_iff in member as [n [<- _]]. reflexivity. }
  destruct keys as [|j tail]; [contradiction|].
  rewrite shared. reflexivity.
Qed.

Lemma remove k pre post : ~ In k pre ->
  close_single_loan (2+k) (map loan (pre ++ k :: post)) =
    Some (loan k, map loan (pre ++ post)) /\
  remove_one_nat (20+k) (map (fun n => 20+n) (pre ++ k :: post)) =
    Some (map (fun n => 20+n) (pre ++ post)).
Proof.
  induction pre as [|j tail ih]; intros absent.
  - cbn [app map close_single_loan ln_active loan ln_id remove_one_nat].
    now rewrite !Nat.eqb_refl.
  - destruct (ih (fun member => absent (or_intror member))) as [found duty].
    assert (ne : j <> k) by (intro eq; apply absent; now left).
    cbn [app map close_single_loan ln_active loan ln_id remove_one_nat].
    rewrite (proj2 (Nat.eqb_neq (2+j) (2+k)) ltac:(lia)),
      (proj2 (Nat.eqb_neq (20+k) (20+j)) ltac:(lia)), found, duty. now split.
Qed.

Lemma close k pre post sig st : ~ In k pre ->
  eval_cmd sig st (state (pre ++ k :: post)) (CCloseLoan (2+k)) =
    Some (VUnit, ExitNormal, st, state (pre ++ post), eff_empty).
Proof.
  intro absent. destruct (remove _ _ post absent) as [found duty].
  cbn [eval_cmd]. unfold close_loan_in_delta.
  cbn [state d_loans d_duties]. rewrite found. cbn [loan ln_duty]. rewrite duty.
  destruct pre, post; reflexivity.
Qed.

Lemma stale k keys sig st : ~ In k keys ->
  eval_cmd sig st (state keys) (CCloseLoan (2+k)) = None.
Proof.
  intro absent. cbn [eval_cmd]. unfold close_loan_in_delta. cbn [state d_loans].
  assert (missing : close_single_loan (2+k) (map loan keys) = None).
  { clear sig st. induction keys as [|j tail ih]; [reflexivity|].
    assert (ne : j <> k) by (intro eq; apply absent; now left).
    cbn [map close_single_loan loan ln_id ln_active].
    rewrite (proj2 (Nat.eqb_neq (2+j) (2+k)) ltac:(lia)), ih; [reflexivity|].
    intro member. apply absent. now right. }
  now rewrite missing.
Qed.

Definition Readers := list (nat * Machine).
Definition keys (xs : Readers) := map fst xs.

(* One bank runs at a time. The dispatcher preserves all other banks.
   Closing an arbitrary bank runs the same clear program on that bank. *)
Inductive Reach (s : Machine) : Readers -> Readers -> Prop :=
| Begin i : Reach s [(0, U.isolated s i)] []
| Add xs ys k i :
    Reach s xs ys -> xs <> [] -> k <> 0 ->
    ~ In k (keys xs ++ keys ys) ->
    Reach s ((k,U.isolated s i) :: xs) ys
| Run pre k t post ys code log u :
    Reach s (pre ++ (k,t) :: post) ys ->
    Steps code t log u ->
    Reach s (pre ++ (k,u) :: post) ys
| EndLoan pre k t post ys log u :
    Reach s (pre ++ (k,t) :: post) ys ->
    V.clear V.wipe t = Some (log,u) ->
    Reach s (pre ++ post) ((k,u) :: ys).

Lemma split_keys pre k t post :
  keys (pre ++ (k,t) :: post) = keys pre ++ k :: keys post.
Proof. unfold keys. now rewrite map_app. Qed.

Lemma retired_step t log u :
  V.clear V.wipe t = Some (log,u) ->
  Steps V.wipe (V.gate t) log u /\ V.revoked t u.
Proof. exact (V.clear_result _ _ _ _ (V.erased t)). Qed.

Definition tracked lo hi s t :=
  U.confined lo hi t /\ memory t = memory s /\ tags t = tags s.

Definition retired_bank s u :=
  exists t, V.revoked t u /\ memory t = memory s /\ tags t = tags s.

Definition safe lo hi s xs ys :=
  NoDup (keys xs ++ keys ys) /\
  Forall (fun pair => tracked lo hi s (snd pair)) xs /\
  Forall (fun pair => retired_bank s (snd pair)) ys /\
  (xs = [] -> ys <> []).

Theorem invariant lo hi s xs ys :
  (forall index, U.confined lo hi (U.isolated s index)) ->
  Reach s xs ys -> safe lo hi s xs ys.
Proof.
  intros start path. induction path as [i|xs ys k i old ih ne local new|
      pre k t post ys code log u old ih steps|pre k t post ys log u old ih wipe].
  - split; [repeat constructor; simpl; tauto|].
    split; [constructor; [split; [apply start|now split]|constructor]|].
    split; [constructor|discriminate].
  - destruct ih as [unique [running [retired _]]].
    split; [now constructor|]. split.
    + constructor; [split; [apply start|now split]|exact running].
    + split; [exact retired|discriminate].
  - destruct ih as [unique [running [retired _]]].
    rewrite Forall_app in running. destruct running as [left right].
    inversion right as [|? ? [limited [bytes saved]] tail]; subst.
    destruct (U.confinement _ _ _ _ _ _ steps limited) as [next [mem [tags_equal _]]].
    split; [rewrite split_keys in unique |- *; exact unique|].
    split; [rewrite Forall_app; split; [exact left|]|].
    + constructor; [|exact tail]. split; [exact next|].
      cbn [snd]. now rewrite mem, tags_equal.
    + split; [exact retired|]. destruct pre; discriminate.
  - destruct ih as [unique [running [retired _]]].
    rewrite Forall_app in running. destruct running as [left right].
    inversion right as [|? ? [limited [bytes saved]] tail]; subst.
    split.
    + rewrite split_keys, <- app_assoc in unique.
      unfold keys in *. rewrite map_app, <- app_assoc. cbn [map fst].
      eapply Permutation_NoDup; [|exact unique].
      apply Permutation_app_head. apply Permutation_middle.
    + split; [rewrite Forall_app; now split|]. split; [|discriminate].
      constructor; [|exact retired]. exists t.
      split; [exact (proj2 (retired_step _ _ _ wipe))|now split].
Qed.

(* Any active bank can close next. The disappearing entry and its duty
   are removed together by the core, even when older siblings remain. *)
Theorem close_any lo hi s pre k t post ys sig st :
  (forall i, U.confined lo hi (U.isolated s i)) ->
  Reach s (pre ++ (k,t) :: post) ys ->
  eval_cmd sig st (state (keys (pre ++ (k,t) :: post))) (CCloseLoan (2+k)) =
    Some (VUnit, ExitNormal, st, state (keys (pre ++ post)), eff_empty) /\
  exists log u, Steps V.wipe (V.gate t) log u /\ V.revoked t u /\
    Reach s (pre ++ post) ((k,u) :: ys).
Proof.
  intros start path.
  destruct (invariant _ _ _ _ _ start path) as [unique _].
  rewrite split_keys, <- app_assoc in unique.
  destruct (NoDup_remove _ _ _ unique) as [_ absent].
  split.
  - rewrite split_keys. unfold keys. rewrite map_app. apply close.
    intro member. apply absent, in_or_app. now left.
  - destruct (V.verify _ _ (V.erased t)) as [log [u [ran [steps [_ [_ [_ revoked]]]]]]].
    exists log, u. split; [exact steps|]. split; [exact revoked|].
    eapply EndLoan; eassumption.
Qed.

Lemma already_closed xs ys k : NoDup (keys xs ++ keys ys) ->
  In k (keys ys) -> ~ In k (keys xs).
Proof.
  intros unique member. apply in_split in member as [pre [post parts]].
  rewrite parts, app_assoc in unique.
  destruct (NoDup_remove _ _ _ unique) as [_ absent].
  intro here. apply absent. apply in_or_app. left. apply in_or_app. now left.
Qed.

Definition policy code p a d s xs ys :=
  (forall k, In k (keys ys) -> forall sig st,
    eval_cmd sig st (state (keys xs)) (CCloseLoan (2+k)) = None) /\
  match xs with
  | [] => exists k u, In (k,u) ys /\ O.available (O.lock :: code) p a d u
  | _ => O.blocked code p s /\
    (forall sig st value, eval_cmd sig st (state (keys xs)) (CWrite 1 (VNat value)) = None) /\
    (forall k t, In (k,t) xs -> forall w r v base,
      F.bits w 0 7 = 0x23%N -> transfer t w r v (bank t base) = None)
  end.

Definition shared reader code execute i log a m es :=
  exists p d pkt rows s,
    agrees i true log a m es p /\ O.G.prepare a m = Some (d,pkt) /\
    PacketHistoryClaim.postcondition execute a m d pkt (memory (returned p)) /\
    Steps reader (PacketView.caller p) rows s /\
    let inp := O.G.snapshot a m d pkt in
    PacketView.reads s a d inp /\
    if O.live inp then
      let '(lo,hi) := U.extent a d inp in
      forall xs ys, Reach s xs ys -> safe lo hi s xs ys /\ policy code p a d s xs ys
    else O.available (O.lock :: code) p a d s.

Theorem last_close reader code execute i log a m es :
  O.qualified reader code execute i log a m es -> shared reader code execute i log a m es.
Proof.
  intros [p [d [pkt [rows [s [agree [prepared [post [steps [mem [saved [ready claims]]]]]]]]]]]].
  exists p, d, pkt, rows, s. split; [exact agree|]. split; [exact prepared|].
  split; [exact post|]. split; [exact steps|]. cbv zeta in claims |- *.
  destruct claims as [_ [reads [[_ [_ reuse]] lifecycle]]]. split; [exact reads|].
  unfold O.lifecycle in lifecycle. destruct (O.live _); [|exact lifecycle].
  destruct lifecycle as [blocked _]. pose proof (U.starts _ _ _ _ reads) as start.
  destruct (U.extent _ _ _) as [lo hi].
  intros xs ys path. pose proof (invariant _ _ _ _ _ start path) as checked.
  split; [exact checked|]. destruct checked as [unique [active [closed nonempty]]].
  split.
  - intros k old sig st. apply stale. exact (already_closed _ _ _ unique old).
  - destruct xs as [|x rest].
    + destruct ys as [|[k u] tail]; [exfalso; exact (nonempty eq_refl eq_refl)|].
      rewrite Forall_forall in closed. specialize (closed (k,u) (or_introl eq_refl)).
      destruct closed as [t [[empty [same [tags_same _]]] [bytes kept]]].
      exists k, u. split; [now left|]. rewrite mem in reuse.
      apply (O.restored _ _ _ _ _ _ _ ready reuse).
      * apply empty. reflexivity.
      * cbn [snd] in same. now rewrite same, bytes.
      * cbn [snd] in tags_same. now rewrite tags_same, kept.
    + split; [exact blocked|]. split; [reflexivity|].
      intros k t member. rewrite Forall_forall in active.
      exact (V.cannot_store lo hi t (proj1 (active _ member))).
Qed.

Theorem share s xs ys k i sig st :
  Reach s xs ys -> xs <> [] -> k <> 0 -> ~ In k (keys xs ++ keys ys) ->
  eval_cmd sig st (state (keys xs)) (CAcquireLoan (loan k)) =
    Some (VUnit, ExitNormal, st, state (k :: keys xs), eff_empty) /\
  Reach s ((k,U.isolated s i) :: xs) ys.
Proof.
  intros path live local fresh_id. split; [|now apply Add].
  apply acquire; [destruct xs; [contradiction|discriminate]|exact local|].
  intro member. apply fresh_id, in_or_app. now left.
Qed.

Fixpoint cleanup order d :=
  match order with
  | [] => Some d
  | k :: rest =>
    match close_loan_in_delta (2+k) d with
    | Some next => cleanup rest next
    | None => None end
  end.

(* Closing order is independent of issue order and scheduling. Every
   permutation can reach the empty set and the restored core state. *)
Theorem finish lo hi s order xs ys :
  (forall i, U.confined lo hi (U.isolated s i)) ->
  Reach s xs ys -> Permutation order (keys xs) ->
  cleanup order (state (keys xs)) = Some PacketCaller.restored /\
  exists final, Reach s [] final /\ keys final = rev order ++ keys ys.
Proof.
  intro start. revert xs ys. induction order as [|k rest ih]; intros xs ys path perm.
  - apply Permutation_nil in perm. destruct xs; [|discriminate].
    split; [reflexivity|]. exists ys. now split.
  - pose proof (Permutation_in _ perm (or_introl eq_refl)) as inside.
    apply in_map_iff in inside as [[j t] [same member]]. cbn [fst] in same. subst j.
    apply in_split in member as [pre [post parts]]. subst xs.
    pose proof (invariant _ _ _ _ _ start path) as [unique _].
    rewrite split_keys in perm, unique |- *. rewrite <- app_assoc in unique.
    destruct (NoDup_remove _ _ _ unique) as [_ apart].
    assert (fresh_pre : ~ In k (keys pre)).
    { intro here. apply apart, in_or_app. now left. }
    destruct (remove _ _ (keys post) fresh_pre) as [found duty].
    assert (next : close_loan_in_delta (2+k) (state (keys pre ++ k :: keys post)) =
                         Some (state (keys pre ++ keys post))).
    { unfold close_loan_in_delta. cbn [state d_loans d_duties]. rewrite found.
      cbn [loan ln_duty]. rewrite duty. destruct (keys pre), (keys post); reflexivity. }
    assert (remaining : Permutation rest (keys (pre ++ post))).
    { unfold keys in *. rewrite map_app. apply Permutation_cons_app_inv in perm. exact perm. }
    destruct (V.verify _ _ (V.erased t)) as [log [u [ran _]]].
    destruct (ih _ _ (EndLoan _ _ _ _ _ _ _ _ path ran) remaining) as [done [final [empty closed]]].
    split.
    + cbn [cleanup]. rewrite next. unfold keys in *. now rewrite map_app in done.
    + exists final. split; [exact empty|]. rewrite closed. cbn [rev]. now rewrite <- app_assoc.
Qed.
End PacketReaders.
