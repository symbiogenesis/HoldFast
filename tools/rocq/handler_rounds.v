(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_async_laws handler_scope.
Import ListNotations HandlerAsyncLaws HandlerScope.

(* [Frame and completion ownership](../../docs/extensions/handlers-async.md#frames-child-ownership-and-reaction-execution).
   The scope keeps a protected row per reservation. Collection consumes
   only the full ordered vector with the matching slot incarnations. *)
Module HandlerRounds.

Definition receipt_eq : forall x y : Receipt, {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.

Definition distinct (xs : list nat) :=
  if list_eq_dec Nat.eq_dec xs (nodup Nat.eq_dec xs) then true else false.

Lemma unique xs : distinct xs = true -> NoDup xs.
Proof.
  unfold distinct. destruct (list_eq_dec _ _ _) as [E|]; [|discriminate].
  intros _. rewrite E. apply NoDup_nodup.
Qed.

Definition separated cs :=
  distinct (map (fun c => h_slot (ticket c)) cs) &&
  distinct (exclusive_ids (inventory cs)).

Definition retire marked cleanup_ok cs (slots : list FrameSlotState) records :=
  if list_eq_dec receipt_eq records (collect marked cs) then
    if ((length slots =? length cs) && separated cs) &&
       forallb (fun pair => handle_live_for_slot (ticket (fst pair)) (snd pair)) (combine cs slots)
    then match finish cleanup_ok cs with
         | None => None
         | Some returned => Some (map release_slot slots, returned)
         end
    else None
  else None.

Theorem exact_completion marked ok cs slots records free out :
  retire marked ok cs slots records = Some (free, out) ->
  records = collect marked cs /\
  length slots = length cs /\
  Forall2 (fun c s => handle_live_for_slot (ticket c) s = true) cs slots /\
  finish ok cs = Some out /\ free = map release_slot slots.
Proof.
  unfold retire. destruct (list_eq_dec _ _ _) as [E|]; [|discriminate].
  destruct (_ && _) eqn:Gate; [|discriminate].
  destruct (finish ok cs) eqn:F; [|discriminate].
  intro H. inversion H; subst. apply andb_true_iff in Gate as [N All].
  apply andb_true_iff in N as [N _]. apply Nat.eqb_eq in N. repeat split; try assumption.
  clear H F. revert slots N All.
  induction cs as [|c rest IH]; intros [|s ss] N All; try discriminate; [constructor|].
  cbn in All. apply andb_true_iff in All as [A B].
  constructor; [exact A|]. apply IH; [now inversion N|exact B].
Qed.

Theorem protected_exit marked ok cs slots records free out :
  retire marked ok cs slots records = Some (free, out) ->
  NoDup (map h_slot (map owner records)) /\ wf_delta out /\
  has_active_loans out = false /\ has_pending_verdicts out = false /\
  has_pending_erasure out = false.
Proof.
  intro H. destruct (exact_completion _ _ _ _ _ _ _ H) as [Records [_ [_ [Done _]]]].
  unfold retire in H. destruct (list_eq_dec _ _ _); [|discriminate].
  destruct (_ && _) eqn:Gate; [|discriminate].
  apply andb_true_iff in Gate as [Part _].
  apply andb_true_iff in Part as [_ Sep].
  apply andb_true_iff in Sep as [Ids Res].
  pose proof (release cs marked ok out (unique _ Ids) (unique _ Res) Done).
  rewrite Records. tauto.
Qed.

Lemma no_open marked ok cs slots records :
  cs <> [] ->
  retire marked ok cs (map release_slot slots) records = None.
Proof.
  intros Nonempty. destruct (retire _ _ _ _ _) as [[free out]|] eqn:E; [|reflexivity].
  apply exact_completion in E as [_ [_ [Pairs _]]].
  destruct cs as [|c cs]; [contradiction|].
  destruct slots as [|s slots]; inversion Pairs; discriminate.
Qed.

Theorem once marked ok cs slots records free out :
  cs <> [] ->
  retire marked ok cs slots records = Some (free, out) ->
  forall marked' ok' rs, retire marked' ok' cs free rs = None.
Proof.
  intros N H. apply exact_completion in H as [_ [_ [_ [_ E]]]].
  subst. intros. now apply no_open.
Qed.

(* Each successful cycle reserves a live frame and a completion record for
   the same dormant captures. Exhaustion and failed retirement yield no step. *)
Inductive Cycle : FrameSlotState -> Handle -> FrameSlotState -> Prop :=
| Complete s d live h marked ok c rs free out :
    try_spawn_slot s d = (live, Some h, d, SpawnOk) ->
    dc_caps d = [] ->
    ticket c = h -> resources c = dc_delta d ->
    wf_delta (dc_delta d) ->
    retire marked ok [c] [live] rs = Some ([free], out) ->
    Cycle s h free.

Inductive History : FrameSlotState -> list Handle -> FrameSlotState -> Prop :=
| Empty s : History s [] s
| Next s h m hs t : Cycle s h m -> History m hs t -> History s (h :: hs) t.

Lemma allocation s d live h :
  try_spawn_slot s d = (live, Some h, d, SpawnOk) ->
  h = mkHandle (fs_slot_id s) (fs_next_inc s) /\
  fs_next_inc s <= fs_max_inc s /\
  fs_next_inc live = S (fs_next_inc s) /\
  fs_slot_id live = fs_slot_id s /\ fs_max_inc live = fs_max_inc s /\
  handle_live_for_slot h live = true.
Proof.
  unfold try_spawn_slot. destruct (fs_active s); [discriminate|].
  destruct (fs_max_inc s <? fs_next_inc s) eqn:E; [discriminate|].
  intro H. inversion H; subst. apply Nat.ltb_ge in E.
  cbn. rewrite !Nat.eqb_refl. repeat split; assumption.
Qed.

Lemma counters s hs t : History s hs t ->
  fs_next_inc t = fs_next_inc s + length hs /\
  fs_max_inc t = fs_max_inc s /\ fs_slot_id t = fs_slot_id s /\
  map h_inc hs = seq (fs_next_inc s) (length hs).
Proof.
  intro H. induction H as [s|s h m hs t C H [N [Max [Id Chain]]]].
  - cbn. rewrite Nat.add_0_r. auto.
  - destruct C as [s d live h mark ok c rs m out A _ _ _ _ R].
    apply exact_completion in R as [_ [_ [_ [_ Slots]]]].
    inversion Slots; subst m.
    destruct (allocation _ _ _ _ A) as [T [_ [Next [Slot [Limit _]]]]].
    subst h. cbn in *. rewrite Chain, Next. repeat split; congruence || lia.
Qed.

Theorem stale s old m hs t d live h :
  Cycle s old m -> History m hs t ->
  try_spawn_slot t d = (live, Some h, d, SpawnOk) ->
  h_inc old + S (length hs) = h_inc h /\
  observe_slot old live = None /\
  cancel_slot_via_handle old live = (CtrlNotLive, live) /\
  (forall c marked ok rs, ticket c = old ->
    retire marked ok [c] [live] rs = None).
Proof.
  intros C H Spawn.
  pose proof (counters _ _ _ (Next _ _ _ _ _ C H)) as [N [_ [_ E]]].
  cbn in E. injection E as Old Rest.
  pose proof (allocation _ _ _ _ Spawn) as [New _].
  assert (D : h_inc old + S (length hs) = h_inc h) by (rewrite New, Old; symmetry; exact N).
  unfold try_spawn_slot in Spawn.
  destruct (fs_active t); [discriminate|]. destruct (_ <? _); [discriminate|].
  inversion Spawn; subst live.
  assert (B : handle_live_for_slot old
     (mkSlot (fs_slot_id t) (S (fs_next_inc t)) (Some (fs_next_inc t))
        (Some (fs_next_inc t)) (fs_max_inc t) true) = false).
  { assert (L : h_inc old <> fs_next_inc t) by (rewrite New in D; cbn in D; lia).
    apply Nat.eqb_neq in L. cbn. now rewrite L, andb_false_r. }
  unfold observe_slot, cancel_slot_via_handle. rewrite B.
  split; [now rewrite New in D|]. repeat split. intros c marked ok rs T. unfold retire.
  destruct (list_eq_dec _ _ _); [|reflexivity].
  cbn [combine forallb fst snd]. rewrite T, B, andb_false_r. reflexivity.
Qed.

Theorem exhausted slot limit hs t d :
  History (init_slot slot limit) hs t ->
  length hs = S limit ->
  try_spawn_slot t d = (t, None, d, SpawnIncarnationExhausted slot).
Proof.
  intros H Full. destruct (counters _ _ _ H) as [N [M [I _]]].
  assert (Idle : fs_active t = false).
  { clear N M I Full. remember (init_slot slot limit) as s.
    assert (Start : fs_active s = false) by (subst; reflexivity).
    clear Heqs. induction H as [s|s h m hs t C H IH]; [exact Start|].
    apply IH. destruct C as [s d' live h mark ok c rs m out A _ _ _ _ R].
    apply exact_completion in R as [_ [_ [_ [_ Slots]]]].
    inversion Slots. reflexivity. }
  cbn in N, M, I. rewrite <- I. apply (proj1 ha_incarnation_exhaustion_preserves_inputs).
  - assumption.
  - lia.
Qed.

(* A sequence can actually reach the limit. Use a real owned packet and
   a consumed verdict in every cycle, including the final generation. *)
Lemma inhabited s :
  fs_active s = false -> fs_next_inc s <= fs_max_inc s ->
  exists h t, Cycle s h t /\ fs_active t = false.
Proof.
  intros Idle Room.
  pose (h := mkHandle (fs_slot_id s) (fs_next_inc s)).
  pose (live := mkSlot (fs_slot_id s) (S (fs_next_inc s)) (Some (fs_next_inc s))
    (Some (fs_next_inc s)) (fs_max_inc s) true).
  pose (d := mkDormant 1 [RKOwnedPacket 1 true; RKMandatoryVerdict 2] []).
  pose (c := child h (dc_delta d) (Recorded (OutOk 3)) 0 true true).
  exists h, (release_slot live). split; [|reflexivity].
  apply (Complete s d live h false true c (collect false [c]) (release_slot live)
    [RKOwnedPacket 1 false]); try reflexivity.
  - unfold try_spawn_slot. rewrite Idle, (proj2 (Nat.ltb_ge _ _) Room). reflexivity.
  - unfold wf_delta. cbn. repeat constructor; cbn; intuition discriminate.
  - unfold retire. destruct (list_eq_dec _ _ _) as [|N]; [|contradiction].
    assert (Sep : separated [c] = true).
    { unfold separated, distinct. destruct (list_eq_dec _ _ _) as [|X]; [reflexivity|].
      exfalso. apply X. reflexivity. }
    rewrite Sep. cbn. rewrite !Nat.eqb_refl. reflexivity.
Qed.

Theorem reachable n : forall s,
  fs_active s = false -> fs_next_inc s + n <= S (fs_max_inc s) ->
  exists hs t, History s hs t /\ length hs = n.
Proof.
  induction n as [|n IH]; intros s Idle Enough.
  - exists [], s. split; [constructor|reflexivity].
  - destruct (inhabited s Idle ltac:(lia)) as [h [m [C Free]]].
    pose proof (counters _ _ _ (Next _ _ _ _ _ C (Empty _))) as [N [M _]].
    cbn [length] in N. destruct (IH m Free ltac:(lia)) as [hs [t [H L]]].
    exists (h :: hs), t. split; [econstructor; eassumption|now cbn; rewrite L].
Qed.

Example controls :
  let c := worker 0 (Recorded (OutErr 7)) in
  let s := mkSlot 0 3 (Some 2) (Some 2) 3 true in
  let current := collect false [c] in
  let earlier := receipt (mkHandle 0 1) (OutErr 7) None 0 in
  let wrong := receipt (ticket c) OutCancelled None 0 in
  retire false true [c] [s] current = Some ([release_slot s], [RKOwnedPacket 0 false]) /\
  retire false true [c;c] [s;s] (current ++ current) = None /\
  retire false true [c] [s] [] = None /\
  retire false true [c] [s] (current ++ current) = None /\
  retire false true [c] [s] [earlier] = None /\
  retire false true [c] [s] [wrong] = None /\
  retire false true [c] [release_slot s] current = None /\
  retire false false [c] [s] current = None.
Proof. repeat split; reflexivity. Qed.

End HandlerRounds.
