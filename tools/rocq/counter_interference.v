(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import mutation_cell_laws counter_word counter_history publication_order
  counter_publication counter_footprint counter_receipt counter_pending
  counter_collection counter_instructions counter_checkpoint.
Import ListNotations.

(* The worker has executed the atomic add but may still be writing the
   [receipt](counter_receipt.v#encode). Compare its physical bank with
   the one in which all eight writes have already happened. *)
Module CounterInterference.
Import MutationCellLaws CounterWord CounterHistory PublicationOrder
  CounterPublication CounterFootprint CounterReceipt CounterPending CounterInstructions.

Definition Outside l m n := forall p size,
  (p + size <= address l \/ address l + 64 <= p)%N -> Agrees p size m n.

Lemma point width p v (a b : Bytes) q :
  a q = b q -> store width p v a q = store width p v b q.
Proof.
  revert p v. induction width as [|k ih]; intros p v eq; [exact eq|].
  cbn [store]. destruct (N.eqb _ _); [reflexivity|now apply ih].
Qed.

Lemma parallel_store l m n start width value :
  Outside l m n ->
  Outside l (store_scalar m start width value) (store_scalar n start width value).
Proof.
  intros agree p size disjoint. destruct (agree _ _ disjoint) as [data tag].
  split; cbn [store_scalar bytes tags].
  - intros. apply point. now apply data.
  - intros. destruct (apart _ _ _ _); [now apply tag|reflexivity].
Qed.

Lemma parallel_add l m n v :
  Outside l m n -> Outside l (put (count l) m v) (put (count l) n v).
Proof.
  intros agree p size disjoint. destruct (agree _ _ disjoint) as [data tag].
  split; cbn [put bytes tags].
  - intros. apply point. now apply data.
  - intros. destruct (N.eqb _ _); [reflexivity|now apply tag].
Qed.

Lemma outside_count l cc m n :
  check l cc = true -> Outside l m n -> observe (count l) n = observe (count l) m.
Proof.
  intros ok agree. apply still_observed, agree.
  destruct (regions _ _ ok) as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ away]]]]]]]]]]]. tauto.
Qed.

Definition install t m := service_state (packet_slot t) (on_bank (counter t) m).

(* The logical run checks a complete receipt. The physical run checks
   exactly the same peer grants, handles and actions with the protected
   reservation, without consulting any partly written field. *)
Theorem peer_agreement l c t m e :
  Waiting l c t -> Outside l (bank (counter t)) m ->
  match advance l c t e with
  | None => peer l c (install t m) e = None
  | Some next => exists m',
      peer l c (install t m) e = Some (install next m') /\
      Outside l (bank (counter next)) m' /\ Agrees (address l) 64 m m'
  end.
Proof.
  intros live agree. pose proof (mapped _ _ _ live) as ok.
  assert (present : has l (counter t) (fields c) = true)
    by (apply has_iff; exact (saved _ _ _ live)).
  unfold advance. rewrite present. unfold peer. cbn [install packet_slot counter on_bank bank].
  destruct e as [op|i h op|i p w v].
  - destruct (other_packet _ _); [|reflexivity].
    destruct (publication_step _ _); [|reflexivity].
    exists m. split; [reflexivity|]. split; [exact agree|apply same].
  - destruct (_ && _); [|reflexivity].
    unfold step. cbn [on_bank bank cell closed joined].
    rewrite ?(outside_count _ _ _ _ ok agree).
    destruct (handle_valid _ _); [|reflexivity].
    destruct op; unfold execute; rewrite ?(outside_count _ _ _ _ ok agree);
      repeat match goal with
      | |- context [take_req ?k ?xs] => destruct (take_req k xs) as [[? ?]|]; try reflexivity
      | |- context [if ?b then _ else _] => destruct b; try reflexivity
      | |- context [cc_issue_allowance ?x ?k ?n] => destruct (cc_issue_allowance x k n); try reflexivity
      | |- context [cc_commit_add ?x ?h ?k] => destruct (cc_commit_add x h k); try reflexivity
      | |- context [cc_cancel_precommit ?x ?k] => destruct (cc_cancel_precommit x k); try reflexivity
      | |- context [observe ?d ?z] => destruct (observe d z); try reflexivity
      end;
      try (exists m; split; [reflexivity|]; split; [exact agree|apply same]).
    eexists. split; [reflexivity|]. split; [now apply parallel_add|].
    apply (still_private _ _ _ _ ok). intros q away. split; cbn [put bytes tags].
    + now apply store_frame.
    + destruct (N.eqb_spec q (cursor (count l))); [lia|reflexivity].
  - unfold interfere. destruct (nth_error _ _) as [g|] eqn:found; [|reflexivity].
    destruct (alias_exclusion _ _ _ ok (nth_error_In _ _ found)) as [_ [away _]].
    destruct (kind g); try reflexivity;
      destruct (_ && _) eqn:within; try reflexivity;
      rewrite !andb_true_iff, !N.leb_le in within;
      exists (store_scalar m p w v); split; try reflexivity.
    all: split; [now apply parallel_store|apply store_preserves; lia].
Qed.

Definition replace m b := cpu (regs m) b (commits m) (stores m) (returned m).

Lemma local_step l m ref b op next :
  op <> FetchAdd -> issue l m op = Some next ->
  Outside l ref b -> Agrees (address l) 64 (mem m) b ->
  exists b', issue l (replace m b) op = Some (replace next b') /\
    Outside l ref b' /\ Agrees (address l) 64 (mem next) b'.
Proof.
  intros only. unfold issue. cbn [replace regs mem returned commits stores].
  destruct (returned m); [discriminate|]. destruct op; [contradiction| | |];
    try solve [intros eq outer inner; inversion eq; subst next; exists b; split; [reflexivity|split; assumption]].
  destruct (_ && _) eqn:bounds; [|discriminate].
  rewrite !andb_true_iff, N.eqb_eq, N.leb_le in bounds.
  intros eq outer inner. inversion eq; subst next.
  eexists. split; [reflexivity|]. split.
  - intros p n away. eapply combine; [apply outer; assumption|]. apply store_preserves. lia.
  - destruct inner as [data tag]. split; cbn [mem store_scalar bytes tags].
    + intros. apply point. now apply data.
    + intros. destruct (apart _ _ _ _); [now apply tag|reflexivity].
Qed.

Inductive Action :=
| Local (w : N)
| Remote (e : Event)
| Signal.

Definition code path := flat_map (fun a => match a with Local w => [w] | _ => [] end) path.
Definition traffic path := flat_map (fun a => match a with Remote e => [e] | _ => [] end) path.
Definition signaled path := existsb (fun a => match a with Signal => true | _ => false end) path.

(* Interleaving starts immediately after the AMO. The ledger records the
   consumed allowance. The only bank passed to a peer is the physical one. *)
Fixpoint weave l c t m latched path :=
  match path with
  | [] => Some (t, m, latched)
  | Local w :: rest =>
      match decode w with
      | Some op =>
          match issue l m op with
          | Some next => weave l c (install t (mem next)) next latched rest
          | None => None
          end
      | None => None
      end
  | Remote e :: rest =>
      match peer l c t e with
      | Some next => weave l c next (replace m (bank (counter next))) latched rest
      | None => None
      end
  | Signal :: rest => weave l c t m true rest
  end.

Definition tail path := Forall (fun w => decode w <> Some FetchAdd) (code path).

Theorem simulate l c path t m b latched final :
  tail path -> run_body l m (code path) = Some final ->
  Waiting l c t ->
  Outside l (bank (counter t)) b -> Agrees (address l) 64 (mem m) b ->
  let actual := weave l c (install t b) (replace m b) latched path in
  match replay l c t (traffic path) with
  | None => actual = None
  | Some last => exists bank',
      actual = Some (install last bank', replace final bank', latched || signaled path) /\
      Outside l (bank (counter last)) bank' /\ Agrees (address l) 64 (mem final) bank'
  end.
Proof.
  unfold tail, code, traffic, signaled.
  revert t m b latched. induction path as [|a path ih]; intros t m b latched once local live outer inner.
  - inversion local; subst final. cbn [flat_map replay weave existsb]. rewrite orb_false_r. exists b. auto.
  - destruct a as [w|e|]; cbn [flat_map app replay existsb weave orb] in *.
    + inversion once as [|? ? one rest]; subst.
      cbn [run_body map drive] in local.
      destruct (decode w) as [op|] eqn:decoded; [|discriminate].
      destruct (issue l m op) as [next|] eqn:moved; [|discriminate].
      destruct (local_step l m _ _ op next ltac:(congruence) moved outer inner) as [b' [ok [out' in']]].
      rewrite ok. exact (ih t next b' latched rest local live out' in').
    + pose proof (peer_agreement _ _ _ _ e live outer) as peers.
      destruct (advance _ _ _ _) as [next|] eqn:moved; [|now rewrite peers].
      destruct peers as [b' [ok [out' kept]]]. rewrite ok.
      destruct (survives _ _ _ _ _ live moved) as [inv _].
      exact (ih next m b' latched once local inv out' (combine _ _ _ _ _ inner kept)).
    + rewrite orb_true_r. exact (ih t m b true once local live outer inner).
Qed.

Definition compete l c s t rest signal path :=
  match run_body l (entry l c s rest) [opcode] with
  | Some post => weave l c (install t (mem post)) post signal path
  | None => None
  end.

(* The first word is the linearization point. It returns the old count,
   leaves the receipt vacant, and supplies the bank for every peer. *)
Theorem dispatched l h s b xs retired k timing old t rest :
  storage_valid b -> Valid (count l) s ->
  begin_charge l h s b xs retired k timing old = Some t ->
  let c := expected h k b xs old in
  exists post,
    run_body l (entry l c s rest) [opcode] = Some post /\
    regs post 10%N = old /\ commits post = 1 /\ stores post = 0 /\
    read_words (address l) 8 (mem post) = Some vacant /\
    Outside l (bank (counter t)) (mem post).
Proof.
  intros good safe started c.
  destruct (reserved _ _ _ _ _ _ _ _ _ _ good safe started) as [_ [_ [_ free]]].
  unfold begin_charge, consume in started.
  destruct (_ && _) eqn:checked; [|discriminate]. rewrite !andb_true_iff in checked.
  destruct checked as [[ok _] _].
  destruct (deliver _ _ _ _ _) as [[held data]|] eqn:seen; [|discriminate].
  destruct (delivered _ _ _ _ _ _ _ good seen) as [-> _].
  destruct (step _ _ _ _) as [next|] eqn:moved; [|discriminate].
  inversion started; subst t. pose proof (accepted_update _ _ _ _ _ _ _ moved) as add.
  exists (cpu (set (inputs l c rest) 10 old) (bank next) 1 0 false).
  split.
  - cbn [run_body map drive]. change (decode opcode) with (Some FetchAdd).
    cbn [drive issue entry regs mem returned commits stores inputs].
    rewrite N.eqb_refl. unfold c. cbn [expected amount]. now rewrite add.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
    + cbn [mem]. rewrite (same_words _ _ (bank s)) by
        exact (still_private _ _ _ _ ok (framed _ _ _ _ (one_step _ _ _ _ _ safe moved))).
      assumption.
    + intros p size away.
      pose proof (record_frame (address l) (fields c) (bank next) p size ltac:(cbn [fields encode length]; tauto))
        as [data tag].
      split; intros; symmetry; [now apply data|now apply tag].
Qed.

Lemma only_tail path suffix :
  approved (opcode :: code path ++ suffix) = true -> tail path.
Proof.
  intro ok. pose proof (proj1 (decoded _ ok)) as words.
  cbn [map] in words. injection words as rest. rewrite map_app in rest.
  assert (none : ~ In (Some FetchAdd) (map decode (code path) ++ map decode suffix)).
  { rewrite rest. cbn [In]. intuition discriminate. }
  apply Forall_forall. intros w inside same. apply none, in_or_app. left.
  rewrite <- same. now apply in_map.
Qed.

Lemma join_run l m prefix suffix mid final :
  run_body l m prefix = Some mid ->
  run_body l mid suffix = Some final ->
  run_body l m (prefix ++ suffix) = Some final.
Proof.
  revert m. induction prefix as [|w more ih]; intros m first last.
  - inversion first. assumption.
  - cbn [run_body app map drive] in *.
    destruct (decode w); [|discriminate]. destruct (issue _ _ _); [|discriminate].
    now apply ih.
Qed.

(* Each reachable cut has the same private bytes and tags as the
   uninterrupted run. Rejected actions are rejected at the same cut. *)
Theorem prefix l h s b xs retired k timing old t rest signal path suffix :
  approved (opcode :: code path ++ suffix) = true ->
  storage_valid b -> Valid (count l) s ->
  begin_charge l h s b xs retired k timing old = Some t ->
  let c := expected h k b xs old in
  let actual := compete l c s t rest signal path in
  match replay l c t (traffic path) with
  | None => actual = None
  | Some last => exists mid bank',
      run_body l (entry l c s rest) (opcode :: code path) = Some mid /\
      actual = Some (install last bank', replace mid bank', signal || signaled path) /\
      Outside l (bank (counter last)) bank' /\ Agrees (address l) 64 (mem mid) bank'
  end.
Proof.
  intros ok good safe started c actual.
  destruct (dispatched _ _ _ _ _ _ _ _ _ _ rest good safe started)
    as [post [amo [_ [_ [_ [_ outer]]]]]].
  destruct (bound_to_charge _ _ _ _ _ _ _ _ _ _ _ rest ok good safe started)
    as [run [inv _]].
  destruct (CounterCheckpoint.split_run _ _ [opcode] (code path ++ suffix) _ run)
    as [post' [first more]].
  assert (post' = post) by congruence. subst post'.
  destruct (CounterCheckpoint.split_run _ _ _ _ _ more) as [mid [local _]].
  pose proof (simulate _ _ path _ post _ signal _ (only_tail _ _ ok) local inv outer
    (same _ _ _)) as result.
  unfold actual, compete, c. rewrite amo.
  destruct post. cbn [replace regs mem commits stores returned] in result.
  destruct (replay _ _ _ _); [|exact result].
  destruct result as [bank' facts]. exists mid, bank'. split; [|exact facts].
  exact (join_run _ _ [opcode] (code path) _ _ amo local).
Qed.

Lemma marker_agrees p a b :
  Agrees p 64 a b -> word p b = word p a.
Proof.
  intros [data tag]. unfold word. rewrite tag by lia.
  rewrite (load_ext 8 p (bytes b) (bytes a)) by (intros; apply data; lia). reflexivity.
Qed.

Theorem visible l h s b xs retired k timing old t rest signal path suffix physical m late :
  approved (opcode :: code path ++ suffix) = true ->
  storage_valid b -> Valid (count l) s ->
  begin_charge l h s b xs retired k timing old = Some t ->
  let c := expected h k b xs old in
  compete l c s t rest signal path = Some (physical, m, late) ->
  late = signal || signaled path /\
  mem m = bank (counter physical) /\
  if length (code path) <? 9 then word (address l) (mem m) = Some 0%N
  else read_words (address l) 8 (mem m) = Some (fields c).
Proof.
  intros ok good safe started c run.
  pose proof (prefix _ _ _ _ _ _ _ _ _ _ rest signal path _ ok good safe started) as cut.
  unfold c in run. cbv zeta in cut. destruct (replay _ _ _ _); [|rewrite run in cut; discriminate].
  destruct cut as [mid [bank' [local [mixed [_ inner]]]]].
  rewrite run in mixed. inversion mixed; subst physical m late.
  split; [reflexivity|]. split; [reflexivity|]. cbn [mem replace].
  assert (before :
    firstn (S (length (code path))) (opcode :: code path ++ suffix) = opcode :: code path).
  { cbn [firstn]. now rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. }
  pose proof (CounterCheckpoint.live_last _ _ _ _ _ _ _ _ _ _ _ rest (S (length (code path)))
    mid ok good safe started) as marker.
  cbv zeta in marker. rewrite before in marker. specialize (marker local).
  change (S (length (code path)) <? 10) with (length (code path) <? 9) in marker.
  destruct (length (code path) <? 9).
  - now rewrite (marker_agrees _ _ _ inner).
  - now rewrite (same_words _ _ (mem mid)) by assumption.
Qed.

(* Transfer the pending invariant to a different bank. The protected
   state uses the exact memory the worker returns to its caller. *)
Lemma completed_record l c t m :
  Waiting l c t -> Outside l (bank (counter t)) m ->
  read_words (address l) 8 m = Some (fields c) ->
  Waiting l c (install t m).
Proof.
  intros live outer read. destruct live.
  constructor; cbn [install packet_slot counter on_bank bank cell closed joined]; try assumption.
  apply changed_bank; [assumption|]. eapply outside_count; eassumption.
Qed.

Theorem concurrent_return l h s b xs retired k timing old t rest signal path :
  approved (opcode :: code path) = true ->
  storage_valid b -> Valid (count l) s ->
  begin_charge l h s b xs retired k timing old = Some t ->
  let c := expected h k b xs old in
  let actual := compete l c s t rest signal path in
  let history := flat_map command (traffic path) in
  match replay l c t (traffic path) with
  | None => actual = None
  | Some last => exists physical m,
      actual = Some (physical, m, signal || signaled path) /\
      Waiting l c physical /\ packet_slot physical = packet_slot last /\
      mem m = bank (counter physical) /\ Outside l (bank (counter last)) (mem m) /\
      commits m = 1 /\ stores m = 8 /\ returned m = true /\ regs m 10%N = old /\
      old = cc_committed (cell s) /\
      linearized (old + N.of_nat (length xs)) history /\
      observe (count l) (mem m) = Some (old + N.of_nat (length xs) + credits history)%N
  end.
Proof.
  intros ok good safe started c actual events.
  pose proof (prefix _ _ _ _ _ _ _ _ _ _ rest signal path []
    ltac:(rewrite app_nil_r; exact ok) good safe started) as result.
  cbv zeta in result. destruct (replay _ _ _ _) as [last|] eqn:trace; [|exact result].
  destruct result as [mid [m [local [mixed [outer inner]]]]].
  destruct (bound_to_charge _ _ _ _ _ _ _ _ _ _ _ rest ok good safe started)
    as [whole [live [_ read]]].
  assert (mid = outcome l c t rest) by (unfold c; congruence). subst mid.
  destruct (pending_history _ _ _ _ _ live trace) as [final [_ [_ [order sum]]]].
  pose proof (CounterHistory.represented _ _ (valid _ _ _ live)) as prior.
  cbn [mem outcome] in read. unfold represents in prior. rewrite prior in read. injection read as total.
  rewrite total in order, sum.
  exists (install last m), (replace (outcome l c t rest) m). split; [exact mixed|].
  split.
  - apply completed_record; [exact final|exact outer|].
    rewrite (same_words _ _ (bank (counter t))) by exact inner. exact (saved _ _ _ live).
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact outer|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (proj1 (proj2 (reserved _ _ _ _ _ _ _ _ _ _ good safe started)))|].
    split; [exact order|]. cbn [mem replace].
    unfold events. rewrite (outside_count _ _ _ _ (mapped _ _ _ final) outer), <- sum.
    exact (CounterHistory.represented _ _ (valid _ _ _ final)).
Qed.

(* These checks move all eight peer operations, including the second
   commit and a device loan, across every boundary after the AMO. *)
Definition demo_worker path :=
  match run demo_counter CounterCollection.blank work,
        CounterCollection.request CounterCollection.blank with
  | Some s, Some t => compete demo_layout CounterCollection.right s t (fun _ => 0%N) false path
  | _, _ => None
  end.

Definition local_code := map (fun op => Local (encoding op)) (tl body).
Definition burst := map Remote CounterCollection.mixed ++ [Signal].
Definition at_cut i := firstn i local_code ++ burst.

Definition checked_cut i :=
  match demo_worker (at_cut i), demo_worker (at_cut i ++ skipn i local_code) with
  | Some (partial, cpu', true), Some (full, final, true) =>
      match word 40 (mem cpu'), CounterCollection.take demo_layout full CounterCollection.right old_packet 3 with
      | Some flag, Some out =>
          N.eqb flag (if i <? 9 then 0 else 1) &&
          (commits cpu' =? 1) && (stores final =? 8) && returned final &&
          match observe demo_counter (bank (counter partial)), observe demo_counter (mem final),
                bytes (mem final) 31%N, bytes (mem final) 104%N, retire demo_counter (counter out) with
          | Some 5%N, Some 5%N, Some 85%N, Some 255%N, Some fresh =>
              has demo_layout fresh vacant &&
              match observe demo_counter (bank fresh) with Some 0%N => true | _ => false end
          | _, _, _, _, _ => false
          end
      | _, _ => false
      end
  | _, _ => false
  end.

Example all_cuts : forallb checked_cut (seq 0 11) = true.
Proof. vm_compute. reflexivity. Qed.

Definition rejected i :=
  forallb (fun e => match demo_worker (firstn i local_code ++ [Remote e] ++ skipn i local_code) with
                    | None => true | _ => false end)
    [AccessCount 2 b (Sample 0); AccessCount 2 b (Commit 4 3 0); AccessCount 2 b (Join 2);
     AccessCount 2 b (Cancel 2 2); AccessCount 2 b (Commit 2 2 2);
     AccessPacket (ReleasePayload 2); AccessPacket ReclaimPayload;
     ExternalWrite 0 31 2 85; ExternalWrite 1 103 2 1; ExternalWrite 2 32 8 3].

Example all_refusals : forallb rejected (seq 0 11) = true.
Proof. vm_compute. reflexivity. Qed.

Example held_device :
  match demo_worker (firstn 3 local_code ++ [Remote (AccessPacket (AcquirePayload 3))]
                     ++ skipn 3 local_code) with
  | Some (out, _, false) =>
      CounterCollection.take demo_layout out CounterCollection.right old_packet 3 = None /\
      retire demo_counter (counter out) = None
  | _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

End CounterInterference.
