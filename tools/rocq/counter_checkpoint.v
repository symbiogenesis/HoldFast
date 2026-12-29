(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import mutation_cell_laws counter_word counter_history publication_order
  counter_publication counter_footprint counter_receipt counter_pending
  counter_collection counter_instructions.
Import ListNotations.

(* The [commit region](../../docs/extensions/interior-mutability.md#cancellation-completion-and-reset)
   begins just after the final checkpoint. An arrival can latch before
   any instruction. Only the next checkpoint can decide it. *)
Module CounterCheckpoint.
Import MutationCellLaws CounterWord CounterHistory CounterPublication
  CounterFootprint CounterReceipt CounterPending CounterInstructions.

Fixpoint masked l machine words signals latched :=
  match words, signals with
  | [], [] => Some (machine, latched)
  | w :: rest, signal :: later =>
      match decode w with
      | None => None
      | Some op =>
          match issue l machine op with
          | None => None
          | Some next => masked l next rest later (latched || signal)
          end
      end
  | _, _ => None
  end.

Definition any (signals : list bool) := existsb (fun x => x) signals.

Theorem sticky signals : any signals = true <-> In true signals.
Proof.
  unfold any. rewrite existsb_exists. split.
  - intros [x [inside ->]]. assumption.
  - intros inside. now exists true.
Qed.

Theorem masked_run l m words signals latched final :
  length signals = length words -> run_body l m words = Some final ->
  masked l m words signals latched = Some (final, latched || any signals).
Proof.
  revert signals latched m. induction words as [|w rest ih];
    intros [|signal later] latched m sizes run; try discriminate.
  - inversion run; subst. unfold any. now rewrite orb_false_r.
  - cbn [run_body map drive] in run. cbn [masked]. destruct (decode w) as [op|]; [|discriminate].
    destruct (issue _ _ _) as [next|]; [|discriminate].
    unfold any. cbn [existsb]. rewrite orb_assoc. apply ih; [now injection sizes|exact run].
Qed.

Lemma split_run l m prefix suffix final :
  run_body l m (prefix ++ suffix) = Some final ->
  exists mid, run_body l m prefix = Some mid /\ run_body l mid suffix = Some final.
Proof.
  revert m. induction prefix as [|w prefix ih]; intros m run.
  - exists m. auto.
  - cbn [run_body app map drive] in *.
    destruct (decode w) as [op|]; [|discriminate].
    destruct (issue _ _ _) as [next|]; [|discriminate]. now apply ih.
Qed.

(* Any split of the schedule gives a reachable intermediate state.
   Resuming the saved suffix neither repeats the AMO nor skips a store. *)
Theorem every_boundary l h s b xs retired k timing old t rest prefix suffix first later :
  approved (prefix ++ suffix) = true ->
  storage_valid b -> Valid (count l) s ->
  begin_charge l h s b xs retired k timing old = Some t ->
  length first = length prefix -> length later = length suffix ->
  let c := expected h k b xs old in
  length prefix + length suffix = 11 /\
  exists mid,
    masked l (entry l c s rest) prefix first false = Some (mid, any first) /\
    masked l mid suffix later (any first) = Some (outcome l c t rest, any first || any later) /\
    commits (outcome l c t rest) = 1 /\ stores (outcome l c t rest) = 8 /\
    returned (outcome l c t rest) = true /\ Waiting l c t.
Proof.
  intros ok good safe accepted n1 n2 c.
  destruct (bound_to_charge _ _ _ _ _ _ _ _ _ _ _ rest ok good safe accepted)
    as [run [waiting _]].
  destruct (split_run _ _ _ _ _ run) as [mid [left right]].
  split; [rewrite <- length_app; exact (proj2 (decoded _ ok))|]. exists mid.
  split; [exact (masked_run _ _ _ _ false _ n1 left)|].
  split; [exact (masked_run _ _ _ _ _ _ n2 right)|]. auto.
Qed.

Inductive Result :=
| Cancelled (s : State)
| Charged (m : Cpu) (too_late : bool).

Definition checkpoint l c s rest words (cancel : bool) signals :=
  if cancel then
    option_map Cancelled (step (count l) (worker c) s (Cancel (ticket c) (N.of_nat (amount c))))
  else
    match masked l (entry l c s rest) words signals false with
    | Some (final, late) => Some (Charged final late)
    | None => None
    end.

Lemma cancel_instead d h s k n old next :
  step d h s (Commit k n old) = Some next ->
  exists cancelled, step d h s (Cancel k n) = Some cancelled /\
    bank cancelled = bank s /\ cc_committed (cell cancelled) = cc_committed (cell s) /\
    closed cancelled = k :: closed s /\ joined cancelled = joined s /\
    (outstanding_sum (cc_tokens (cell s)) = n + outstanding_sum (cc_tokens (cell cancelled)))%N.
Proof.
  unfold step. destruct (handle_valid _ _); [|discriminate].
  destruct (take_req _ _) as [[tok rest]|] eqn:found; [|discriminate].
  destruct (cc_commit_add _ _ _); [|discriminate].
  destruct (execute _ _ _ _) as [[seen after]|]; [|discriminate].
  destruct (_ && _) eqn:matched; [|discriminate].
  rewrite andb_true_iff in matched. destruct matched as [eq _].
  unfold cc_cancel_precommit. rewrite found, eq. intro accepted.
  eexists. split; [reflexivity|].
  apply N.eqb_eq in eq. rewrite <- eq.
  destruct (take_req_sound _ _ _ _ found) as [_ [_ [sum _]]].
  repeat split; assumption.
Qed.

Theorem cancellation_race words l h s b xs retired k timing old t rest signals :
  approved words = true -> storage_valid b -> Valid (count l) s ->
  begin_charge l h s b xs retired k timing old = Some t ->
  length signals = 11 ->
  let c := expected h k b xs old in
  checkpoint l c s rest words false signals = Some (Charged (outcome l c t rest) (any signals)) /\
  Waiting l c t /\
  exists cancelled,
    checkpoint l c s rest words true signals = Some (Cancelled cancelled) /\
    Valid (count l) cancelled /\ bank cancelled = bank s /\
    inspect l cancelled = Some vacant /\ cc_committed (cell cancelled) = old /\
    closed cancelled = k :: closed s /\ joined cancelled = joined s /\
    (outstanding_sum (cc_tokens (cell s)) =
      N.of_nat (length xs) + outstanding_sum (cc_tokens (cell cancelled)))%N /\
    retire (count l) cancelled = None.
Proof.
  intros ok good safe started n c.
  destruct (bound_to_charge _ _ _ _ _ _ _ _ _ _ _ rest ok good safe started)
    as [run [waiting _]].
  destruct (reserved _ _ _ _ _ _ _ _ _ _ good safe started)
    as [_ [seen [_ free]]].
  split.
  - unfold checkpoint, c. rewrite (masked_run _ _ _ signals false _ (eq_trans n (eq_sym (proj2 (decoded _ ok)))) run).
    reflexivity.
  - split; [assumption|].
    unfold begin_charge, consume in started. destruct (_ && _) in started; [|discriminate].
    destruct (deliver _ _ _ _ _) as [[held data]|] eqn:delivered'; [|discriminate].
    destruct (delivered _ _ _ _ _ _ _ good delivered') as [-> _].
    destruct (step _ _ _ _) as [next|] eqn:moved; [|discriminate].
    destruct (cancel_instead _ _ _ _ _ _ _ moved) as [other [cancel [same [value [done [joins sum]]]]]].
    pose proof (stable _ _ _ _ (one_step _ _ _ _ _ safe cancel)) as valid.
    exists other. split.
    + unfold checkpoint, c, expected. cbn [worker ticket amount]. now rewrite cancel.
    + split; [assumption|]. split; [assumption|]. split; [unfold inspect; now rewrite same|].
      split; [congruence|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
      destruct (retire _ _) as [final|] eqn:reset; [|reflexivity].
      destruct (joined_reset _ _ _ valid reset) as [_ [all _]].
      rewrite done, joins in all. specialize (all k ltac:(now left)).
      pose proof (terminal _ _ safe k all) as earlier.
      pose proof (unique _ _ valid) as once. rewrite done in once. inversion once. contradiction.
Qed.

Definition skips_marker op :=
  match op with Some (StoreWord _ off) => N.leb 8 off | _ => true end.

Lemma unchanged_marker l cc m commands out :
  check l cc = true ->
  forallb skips_marker commands = true -> drive l m commands = Some out ->
  Agrees (address l) 8 (mem m) (mem out).
Proof.
  intros ok. revert m. induction commands as [|[op|] rest ih]; intros m skip run;
    [inversion run; apply same| |discriminate].
  cbn [forallb] in skip. apply andb_true_iff in skip as [first later].
  cbn [drive] in run. destruct (issue _ _ _) as [next|] eqn:moved; [|discriminate].
  eapply combine; [|exact (ih _ later run)].
  unfold issue in moved. destruct (returned m) in moved; [discriminate|].
  destruct op as [| |r off|]; try (inversion moved; apply same).
  - destruct (N.eqb _ _) in moved; [|discriminate].
    unfold execute in moved. destruct (_ && _) in moved; [|discriminate].
    destruct (observe _ _) as [old|] eqn:read; [|discriminate]. inversion moved; subst next.
    assert (fits : ((old + regs m 11) mod (U64_MAX + 1) <= U64_MAX)%N).
    { pose proof (N.mod_lt (old + regs m 11) (U64_MAX + 1) ltac:(lia)). lia. }
    destruct (put_exact _ (mem m) _ (observed_access _ _ _ read) fits) as [_ frame].
    eapply CounterFootprint.subset; [exact (still_private _ _ _ _ ok frame)|lia|lia].
  - destruct (_ && _) eqn:within in moved; [|discriminate]. inversion moved; subst next.
    rewrite !andb_true_iff, N.eqb_eq in within.
    cbn [skips_marker] in first. apply N.leb_le in first.
    apply store_preserves. lia.
Qed.

Lemma tail_returns l m commands out :
  Forall (fun op => op = Some Return) commands ->
  drive l m commands = Some out -> mem out = mem m.
Proof.
  intro only. revert m. induction only as [|op rest -> _ ih]; intros m run.
  - now inversion run.
  - cbn [drive] in run. unfold issue in run. destruct (returned m) in run; [discriminate|]. now apply ih in run.
Qed.

Lemma vacant_marker p m n xs : read_words p (S n) m = Some (0%N :: xs) -> word p m = Some 0%N.
Proof.
  cbn [read_words]. destruct (word _ _); [|discriminate].
  destruct (read_words _ _ _); [intros eq; now inversion eq|discriminate].
Qed.

(* The old value exists in x10 before the record is ready. The live
   marker changes only at the final store, after the other seven fields. *)
Theorem live_last words l h s b xs retired k timing old t rest n mid :
  approved words = true -> storage_valid b -> Valid (count l) s ->
  begin_charge l h s b xs retired k timing old = Some t ->
  let c := expected h k b xs old in
  run_body l (entry l c s rest) (firstn n words) = Some mid ->
  if n <? 10 then word (address l) (mem mid) = Some 0%N
  else read_words (address l) 8 (mem mid) = Some (fields c).
Proof.
  intros ok good safe started c prefix.
  destruct (bound_to_charge _ _ _ _ _ _ _ _ _ _ _ rest ok good safe started) as [run [live _]].
  pose proof (proj1 (decoded _ ok)) as code.
  destruct (Nat.ltb_spec n 10) as [early|late].
  - assert (guard : check l (cell s) = true /\ inspect l s = Some vacant).
    { unfold begin_charge in started. destruct (_ && _) eqn:checked; [|discriminate].
      rewrite !andb_true_iff, has_iff in checked. tauto. }
    destruct guard as [check_layout free].
    assert (skip : forallb skips_marker (map decode (firstn n words)) = true).
    { rewrite <- firstn_map, code. do 10 (destruct n as [|n]; [reflexivity|]). lia. }
    destruct (unchanged_marker _ _ _ _ _ check_layout skip prefix) as [data tags].
    assert (vacancy : word (address l) (bank s) = Some 0%N).
    { exact (vacant_marker _ _ 7 (repeat 0%N 7) free). }
    rewrite <- vacancy. unfold word. rewrite tags by lia.
    rewrite (load_ext 8 (address l) (bytes (mem mid)) (bytes (bank s))) by exact data. reflexivity.
  - rewrite <- (firstn_skipn n words) in run.
    destruct (split_run _ _ _ _ _ run) as [other [equal suffix]].
    assert (other = mid) by (unfold c in prefix; congruence). subst other.
    assert (tail : Forall (fun op => op = Some Return) (map decode (skipn n words))).
    { rewrite <- skipn_map, code. do 10 (destruct n as [|n]; [lia|]).
      change (Forall (fun op => op = Some Return) (skipn n [Some Return])).
      destruct n as [|[|n]]; repeat constructor; reflexivity. }
    rewrite <- (tail_returns _ _ _ _ tail suffix). exact (saved _ _ _ live).
Qed.

Definition scenario signals early :=
  match run demo_counter CounterCollection.blank work with
  | Some s => checkpoint demo_layout CounterCollection.right s (fun _ => 0%N)
      (map encoding body) early signals
  | None => None
  end.

Definition late_at i :=
  let signals := map (Nat.eqb i) (seq 0 11) in
  match scenario signals false with
  | Some (Charged final true) =>
      (commits final =? 1) && (stores final =? 8) && returned final &&
      match observe demo_counter (mem final), read_words 40 8 (mem final) with
      | Some 2%N, Some [1; 9; 7; 0; 2; 8; 2; 0]%N => true
      | _, _ => false
      end
  | _ => false
  end.

Example all_arrivals :
  forallb late_at (seq 0 11) = true /\
  (match scenario (repeat false 11) false with
   | Some (Charged _ false) => True
   | _ => False
   end) /\
  (match scenario (repeat true 11) true with
   | Some (Cancelled s) =>
       observe demo_counter (bank s) = Some 0%N /\
       inspect demo_layout s = Some vacant /\
       step demo_counter a s (Commit 2 2 0) = None /\
       retire demo_counter s = None
   | _ => False
   end).
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition probe words :=
  match run_body demo_layout
      (entry demo_layout CounterCollection.right CounterCollection.blank (fun _ => 0%N))
      words with
  | None => None
  | Some m => read_words 40 8 (mem m)
  end.

Definition partial ops := probe (map encoding ops).

Example marker_controls :
  partial (firstn 9 body) = Some [0; 9; 7; 0; 2; 8; 2; 0]%N /\
  partial (firstn 10 body) = Some [1; 9; 7; 0; 2; 8; 2; 0]%N /\
  partial (firstn 8 body ++ [StoreWord 11 0]) = Some [1; 0; 7; 0; 2; 8; 2; 0]%N /\
  scenario (repeat false 10) false = None /\
  scenario (repeat true 12) false = None.
Proof. vm_compute. repeat split; reflexivity. Qed.

End CounterCheckpoint.
