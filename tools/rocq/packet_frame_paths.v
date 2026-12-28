(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List FSets.FMapPositive NArith.NArith ZArith.ZArith Lia.
Require Import packet_image_flow packet_frame_bound packet_frame_integrity packet_frame_alias.
Import ListNotations PacketImageFlow PacketFrameBound PacketFrameIntegrity PacketFrameAlias.

(* Infer a finite table of register and spill facts for the
   [linked component](../README.md#linked-packet-control-flow).
   A key includes every suspended return PC. Verification checks the
   entry and closure under every successor of every listed state.
   Fuel limits discovery only. Executions have no step or loop limit. *)
Module PacketFramePaths.
Local Open Scope N_scope.

Definition Key := list N.
Definition Row := (Key * Facts)%type.
Definition Table := list Row.
Definition bare (pcs : Key) : list frame := map (fun pc => (pc, None)) pcs.

Fixpoint equal (a b : Key) :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => (x =? y) && equal xs ys
  | _, _ => false
  end.

(* Index candidate entries by the low bits of the current PC. The full
   return stack must still compare equal, including on collisions. *)
Definition Index := PositiveMap.t Table.
Definition bucket key := N.succ_pos (bits (hd 0 key) 2 10).
Definition rows (idx : Index) key :=
  match PositiveMap.find (bucket key) idx with Some xs => xs | None => [] end.
Definition add (row : Row) idx :=
  PositiveMap.add (bucket (fst row)) (row :: rows idx (fst row)) idx.
Definition index (t : Table) := fold_right add (PositiveMap.empty Table) t.
Definition search idx key := find (fun row => equal key (fst row)) (rows idx key).
Definition agrees fs (f : Place * Fact) := same_fact (read fs (fst f)) (snd f).
Definition covers (t : Index) (key : Key) fs :=
  match search t key with
  | Some (_, old) => forallb (agrees fs) old
  | _ => false
  end.

Definition at_pc start (ws : list N) pc :=
  let n := (pc - start) / 4 in
  if (start + 4*n =? pc) && (n <? N.of_nat (length ws)) then nth_error ws (N.to_nat n) else None.

Definition word i pc :=
  if pc <? site i then at_pc base (before i) pc
  else if pc <? body i then at_pc (resume i) (after i) pc
  else at_pc (body i) (component i) pc.

Definition landing i :=
  match find (fun cell => N.land (snd cell) 0xfff =? 0xef) (cells base (before i)) with
  | Some (pc, _) => pc + 4
  | _ => 0
  end.

Definition entry i := [raw i; resume i; landing i].
Definition inputs : Facts :=
  [(Reg 10, Argument (-320) (-184)); (Reg 11, Argument (-184) (-128));
   (Reg 12, Argument (-128) (-88)); (Reg 13, Argument (-88) (-48))].

Definition predict rs pc rest w fs (choice : Key) :=
  match choice with
  | [_] => step_facts rs (bare (pc :: rest)) (phase (owner rs pc) pc) fs w
  | [] | [_; _] => Some (prune fs)
  | _ => None
  end.

Definition visit rs pc rest w fs choice : Row :=
  (choice ++ rest, match predict rs pc rest w fs choice with Some post => post | None => [] end).

Definition outgoing i rs key fs :=
  match key with
  | [] => []
  | pc :: rest =>
    if pc =? resume i then [] else
    match word i pc with
    | None => []
    | Some w => map (visit rs pc rest w fs) (successors pc w)
    end
  end.

Fixpoint discover i rs fuel (todo t : Table) (idx : Index) :=
  match fuel, todo with
  | O, _ | _, [] => t
  | S n, (key, fs) :: pending =>
    match search idx key with
    | Some (_, old) =>
      if forallb (agrees fs) old then discover i rs n pending t idx
      else
        let merged := filter (agrees fs) old in
        discover i rs n (outgoing i rs key merged ++ pending) ((key, merged) :: t) (add (key, merged) idx)
    | _ => discover i rs n (outgoing i rs key fs ++ pending) ((key, fs) :: t) (add (key, fs) idx)
    end
  end.

Definition collect i rs fuel todo t := discover i rs fuel todo t (index t).
Definition infer i rs := collect i rs 4096 [(entry i, inputs)] [].

Definition edge rs t pc rest w fs choice :=
  match predict rs pc rest w fs choice with
  | Some post => covers t (choice ++ rest) post
  | None => false
  end.

Definition row_ok i rs t (row : Row) :=
  match row with
  | ([], _) => false
  | (pc :: rest, fs) =>
    if pc =? resume i then true
    else match role (owner rs pc), word i pc with
    | Compiled, Some w =>
      match successors pc w with
      | [] => false
      | choices => forallb (edge rs t pc rest w fs) choices
      end
    | _, _ => false
    end
  end.

Definition closed_table i rs t :=
  let idx := index t in
  covers idx (entry i) inputs && forallb (row_ok i rs idx) t.

Definition check i rs := closed_table i rs (infer i rs).

Lemma equal_key a b : equal a b = true -> a = b.
Proof.
  revert b. induction a; intros [|y ys]; try discriminate; [easy|].
  cbn [equal]. rewrite andb_true_iff, N.eqb_eq. intros [-> tail]. now rewrite (IHa _ tail).
Qed.

Lemma indexed start ws n w :
  nth_error ws n = Some w -> In (start + 4 * N.of_nat n, w) (cells start ws).
Proof.
  revert start n. induction ws as [|a ws ih]; intros start [|n]; try discriminate.
  - cbn. intros eq. inversion eq; subst. rewrite N.add_0_r. now left.
  - intro eq. right. replace (start + 4 * N.of_nat (S n)) with (start + 4 + 4 * N.of_nat n) by lia.
    now apply ih.
Qed.

Lemma at_pc_ok start ws pc w :
  at_pc start ws pc = Some w -> In (pc, w) (cells start ws).
Proof.
  unfold at_pc. destruct (N.eqb_spec (start + 4 * ((pc - start) / 4)) pc) as [same|_]; [|discriminate].
  destruct (_ <? _); [|discriminate]. intro hit. pose proof (indexed start _ _ _ hit) as member.
  now rewrite N2Nat.id, same in member.
Qed.

Lemma fetched i pc w : word i pc = Some w -> In (pc, w) (code i).
Proof.
  unfold word, code. rewrite !in_app_iff.
  destruct (pc <? site i); [intros hit; left; now apply at_pc_ok|].
  destruct (pc <? body i); intros hit; right; [left|right]; now apply at_pc_ok.
Qed.

Lemma indexed_rows t key row :
  In row (rows (index t) key) -> In row t.
Proof.
  induction t as [|a t ih].
  - unfold rows, index. cbn [fold_right]. rewrite PositiveMap.gempty. easy.
  - change (In row (rows (add a (index t)) key) -> a = row \/ In row t).
    unfold rows at 1. unfold add.
    destruct (Pos.eq_dec (bucket key) (bucket (fst a))) as [eq|ne].
    + rewrite eq, PositiveMap.gss. intros [here|there]; [now left|].
      right. apply ih. unfold rows. now rewrite eq.
    + rewrite PositiveMap.gso by assumption. intros member. right. now apply ih.
Qed.

Definition known (t : Table) key b m :=
  exists fs, search (index t) key = Some (key, fs) /\ realizes b m fs.

Lemma covers_ok t key b m fs :
  covers (index t) key fs = true -> realizes b m fs -> known t key b m.
Proof.
  unfold covers. destruct (search _ _) as [[key' old]|] eqn:found; [|discriminate].
  pose proof found as member. unfold search in member.
  apply find_some in member as [_ match_key]. apply equal_key in match_key.
  cbn [fst] in match_key. subst key'. intros entails ok. exists old. split; [exact found|].
  intros p k member. apply forallb_forall with (x := (p, k)) in entails; [|exact member].
  unfold agrees in entails. cbn [fst snd] in entails. apply equal_fact in entails.
  now rewrite <- entails; apply lookup.
Qed.

(* Entry plus one closed table suffices. No completeness or correctness
   property of the discovery algorithm is needed. *)
Lemma next_known i rs t b m pc rest w choice :
  closed_table i rs t = true ->
  known t (pc :: rest) b m ->
  pc <> resume i -> word i pc = Some w -> In choice (successors pc w) ->
  role (owner rs pc) = Compiled /\
  exists fs post,
    realizes b m fs /\ predict rs pc rest w fs choice = Some post /\
    forall b' m', realizes b' m' post -> known t (choice ++ rest) b' m'.
Proof.
  intros checks [fs [present ok]] inside_word hit edge_taken.
  unfold closed_table in checks. apply andb_true_iff in checks as [_ all].
  unfold search in present. apply find_some in present as [listed _].
  apply forallb_forall with (x := (pc :: rest, fs)) in all; [|eapply indexed_rows; exact listed].
  cbn [row_ok] in all. rewrite (proj2 (N.eqb_neq _ _) inside_word), hit in all.
  destruct (role (owner rs pc)); try discriminate. split; [reflexivity|].
  destruct (successors pc w); [contradiction|].
  apply forallb_forall with (x := choice) in all; [|exact edge_taken].
  unfold edge in all. destruct (predict _ _ _ _ _ _) as [post|] eqn:found; [|discriminate].
  exists fs, post. split; [exact ok|]. split; [exact found|].
  intros b' m'. now apply covers_ok.
Qed.

Lemma permitted_bare rs s low n :
  permitted rs (bare (map fst s)) low n = permitted rs s low n.
Proof.
  induction s as [|[pc c] rest ih]; [reflexivity|].
  cbn [bare map fst permitted]. unfold bare in ih. rewrite ih.
  now rewrite (proj1 (erase_contexts rs rest low n)).
Qed.

Lemma same_step rs s p fs w :
  step_facts rs (bare (map fst s)) p fs w = step_facts rs s p fs w.
Proof.
  pose proof (proj1 (erase_contexts rs s 0%Z 0)) as cursor.
  fold (bare (map fst s)) in cursor.
  assert (tail : floor rs (tl (bare (map fst s))) = floor rs (tl s)).
  { destruct s; [reflexivity|]. exact (proj1 (erase_contexts rs s 0%Z 0)). }
  unfold step_facts, body_step, indirect, below. rewrite cursor, tail.
  destruct (access w) as [|off n|n]; try reflexivity.
  destruct (window (read fs (Reg (PacketFrameAlias.left w))) n) as [[l h]|]; try reflexivity.
  now rewrite permitted_bare.
Qed.

(* The prefix up through the sentry is supplied by the caller.
   The following steps use actual cursors, tags and memory effects.
   A return uses the reloaded value. Neither indirect grants nor
   any certificate annotations are premises of these steps. *)
Inductive run i rs : list frame -> State -> Bank -> Prop :=
| Begin args x b :
    let s := [(raw i, Some args); (resume i, None); (landing i, None)] in
    execution i rs s x ->
    realizes b (mem x) inputs ->
    run i rs s x b
| Next pc c rest w dst x y b b' :
    run i rs ((pc, c) :: rest) x b ->
    pc <> resume i -> word i pc = Some w -> In [dst] (successors pc w) ->
    step_effect rs ((pc, c) :: rest) (owner rs pc) (phase (owner rs pc) pc) w b b' x y ->
    run i rs ((dst, c) :: rest) y b'
| Call pc c rest w dst back x y b b' :
    run i rs ((pc, c) :: rest) x b ->
    pc <> resume i -> word i pc = Some w -> In [dst; back] (successors pc w) ->
    unchanged b b' -> sp y = sp x -> ra y = back -> mem y = mem x ->
    run i rs ((dst, c) :: (back, c) :: rest) y b'
| Leave pc c rest w x b :
    run i rs ((pc, c) :: rest) x b ->
    pc <> resume i -> word i pc = Some w -> In [] (successors pc w) ->
    run i rs (jumped x rest) x b.

Theorem transfer_induction i rs bound t s x b :
  checked i rs bound = true ->
  closed_table i rs t = true ->
  run i rs s x b ->
  execution i rs s x /\ known t (map fst s) b (mem x).
Proof.
  intros checks valid_table path. induction path as
    [args x b start prefix initial
    |pc c rest w dst x y b b' _ [prefix ok] here hit choice effect
    |pc c rest w dst back x y b b' _ [prefix ok] here hit choice regs cursor address memory
    |pc c rest w x b _ [prefix ok] here hit choice].
  - split; [exact prefix|]. unfold closed_table in valid_table.
    apply andb_true_iff in valid_table as [known_inputs _].
    exact (covers_ok _ _ _ _ _ known_inputs initial).
  - destruct (next_known _ _ _ _ _ pc (map fst rest) _ _ valid_table ok here hit choice)
      as [compiled [fs [post [pre [step covered]]]]].
    destruct (simulation _ _ _ _ _ checks prefix) as [_ inv].
    specialize (inv _ _ _ eq_refl).
    change (step_facts rs (bare (map fst ((pc, c) :: rest))) (phase (owner rs pc) pc) fs w = Some post) in step.
    rewrite same_step in step.
    destruct (step_ok rs pc c rest w b b' x y fs post compiled inv pre step effect)
      as [final transition].
    split; [|exact (covered _ _ final)].
    exact (Walk i rs pc c rest w dst x y prefix (fetched _ _ _ hit) choice transition).
  - destruct (next_known _ _ _ _ _ pc (map fst rest) _ _ valid_table ok here hit choice)
      as [_ [fs [post [pre [step covered]]]]].
    split.
    + exact (Invoke i rs pc c rest w dst back x y prefix (fetched _ _ _ hit) choice cursor address memory).
    + cbn [predict] in step. inversion step; subst post. rewrite memory.
      exact (covered _ _ (prune_ok _ _ _ _ pre regs)).
  - destruct (next_known _ _ _ _ _ pc (map fst rest) _ _ valid_table ok here hit choice)
      as [_ [fs [post [pre [step covered]]]]].
    split; [exact (Return i rs pc c rest w x prefix (fetched _ _ _ hit) choice)|].
    destruct (restored _ _ _ _ _ _ _ _ checks prefix (fetched _ _ _ hit) choice)
      as [back [caller [tail [_ [_ [_ actual]]]]]].
    rewrite actual. cbn [predict] in step. inversion step; subst post.
    exact (covered _ _ (prune_ok b b _ _ pre (fun _ _ => eq_refl))).
Qed.

(* Access and reload conclusions hold before the transfer. A missing
   tag cannot make the result true by stopping a path at the reload. *)
Definition protected_operands rs s w x b :=
  match access w with
  | NoneHere => True
  | Indirect n =>
    displacement12 w = 0 /\
    (exists l p h, b (PacketFrameAlias.left w) = Data l p h) /\
    forall a, nontrapping (b (PacketFrameAlias.left w)) a n -> grant rs s a n
  | Direct off _ =>
    let pos := (sp x + Z.of_N off)%Z in
    (storing w = false -> loading w = true -> exists l a h, mem x pos = Data l a h) /\
    (storing w = true -> saving w = true -> exists l a h, b (PacketFrameAlias.right w) = Data l a h)
  end.

Theorem operands rs s fs w x b post :
  sp x = floor rs s ->
  realizes b (mem x) fs ->
  body_step rs s fs w = Some post ->
  protected_operands rs s w x b.
Proof.
  intros cursor ok. unfold body_step, protected_operands.
  destruct (_ && _); [discriminate|]. rewrite cursor.
  destruct (access w) as [|off n|n]; [easy|apply tag_available; exact ok|].
  unfold indirect. destruct (_ && _) eqn:kind; [|discriminate].
  apply andb_true_iff in kind as [_ zero]. apply N.eqb_eq in zero.
  destruct (window _ _) as [[low high]|] eqn:win; [|discriminate].
  destruct (below rs s low high) eqn:allowed; [|discriminate].
  intros _. split; [exact zero|]. split.
  - eapply tagged; [|exact (lookup _ _ _ (Reg (PacketFrameAlias.left w)) ok)].
    destruct (read _ _); try reflexivity; discriminate.
  - intros a fits.
    eapply shrink; [exact allowed|]. eapply window_ok; [exact win|apply lookup; exact ok|exact fits].
Qed.

Definition protected_paths i rs bound :=
  forall pc c rest x b, run i rs ((pc,c) :: rest) x b ->
    let s := (pc,c) :: rest in
    execution i rs s x /\
    pending rs rest (mem x) /\
    (- Z.of_N bound <= sp x <= 0)%Z /\
    (forall w, word i pc = Some w -> In [] (successors pc w) ->
      exists back caller tail, rest = (back, caller) :: tail /\ ra x = back /\
        sp x = floor rs rest /\ jumped x rest = rest) /\
    (forall w dst, pc <> resume i -> word i pc = Some w -> In [dst] (successors pc w) ->
      phase (owner rs pc) pc = Work -> protected_operands rs s w x b).

Lemma checked_paths i rs bound t :
  checked i rs bound = true ->
  closed_table i rs t = true ->
  protected_paths i rs bound.
Proof.
  intros checks validated pc c rest x b path s.
  destruct (transfer_induction _ _ _ _ _ _ _ checks validated path) as [ex ok].
  destruct (integrity _ _ _ checks _ _ _ _ ex) as [saved [height [_ returns]]].
  split; [exact ex|]. split; [exact saved|]. split; [exact height|]. split.
  - intros w hit. exact (returns w (fetched _ _ _ hit)).
  - intros w dst here hit choice work.
    destruct (next_known _ _ _ _ _ pc (map fst rest) _ _ validated ok here hit choice)
      as [_ [fs [post [pre [step _]]]]].
    destruct (simulation _ _ _ _ _ checks ex) as [_ inv].
    destruct (inv _ _ _ eq_refl) as [_ [_ [_ current]]]. rewrite work in current.
    change (step_facts rs (bare (map fst s)) (phase (owner rs pc) pc) fs w = Some post) in step.
    rewrite same_step, work in step.
    eapply operands; [unfold s; rewrite floor_cons; exact (proj1 current)|exact pre|exact step].
Qed.

Theorem all_paths i rs bound :
  checked i rs bound = true ->
  check i rs = true ->
  protected_paths i rs bound.
Proof. exact (checked_paths i rs bound (infer i rs)). Qed.

(* Construct a stack execution to the guard from the linked startup
   words. The separate caller evaluator supplies the register contents
   and store history. No branch in the harness can be guessed here. *)
Definition setup_ok rs pc w :=
  match phase (owner rs pc) pc with
  | Reserve | Push => true
  | Work =>
    match role (owner rs pc), access w with
    | Harness, _ => true
    | _, Indirect _ => false
    | _, _ => true
    end
  | _ => false
  end.

Fixpoint startup i rs fuel key :=
  if equal key [site i; landing i] then true
  else match fuel, key with
  | S n, pc :: rest =>
    match word i pc with
    | Some w =>
      match successors pc w with
      | [[dst]] => setup_ok rs pc w && startup i rs n (dst :: rest)
      | [[dst; back]] => startup i rs n (dst :: back :: rest)
      | _ => false
      end
    | _ => false
    end
  | _, _ => false
  end.

Lemma setup_step rs pc w rest x :
  setup_ok rs pc w = true ->
  exists y, update rs ((pc, None) :: rest) (owner rs pc) w (phase (owner rs pc) pc) x y.
Proof.
  unfold setup_ok. destruct (phase _ _); try discriminate; cbn [update];
    try (intros _; eexists; reflexivity).
  intro accepted. exists x. split; [reflexivity|]. unfold transfer.
  destruct (role (owner rs pc)), (access w); try discriminate; try reflexivity;
    intros ? ?; reflexivity.
Qed.

Lemma startup_sound i rs fuel key x :
  startup i rs fuel key = true ->
  execution i rs (bare key) x ->
  exists y, execution i rs [(site i, None); (landing i, None)] y.
Proof.
  revert key x. induction fuel as [|fuel ih]; intros key x ok ex;
    cbn [startup] in ok; destruct (equal key [site i; landing i]) eqn:done;
    try (apply equal_key in done; subst key; now exists x); try discriminate.
  destruct key as [|pc rest]; [discriminate|].
  destruct (word i pc) as [w|] eqn:hit; [|discriminate].
  destruct (successors pc w) as [|[|dst [|back [|other tail]]] [|more choices]] eqn:flow;
    try discriminate.
  - apply andb_true_iff in ok as [safe next].
    destruct (setup_step _ _ _ (bare rest) x safe) as [y change].
    apply (ih _ y next). eapply Walk; [exact ex|exact (fetched _ _ _ hit)|now rewrite flow; left|exact change].
  - apply (ih _ (state (sp x) (tmp x) back (mem x)) ok).
    eapply Invoke; [exact ex|exact (fetched _ _ _ hit)|now rewrite flow; left|reflexivity..].
Qed.

Theorem entered i rs args b :
  startup i rs (length (before i)) [base] = true ->
  B.call_address_bounded args ->
  E.run_entry_guard args = E.ReachRaw ->
  (forall m, realizes b m inputs) ->
  exists x, run i rs [(raw i, Some args); (resume i, None); (landing i, None)] x b.
Proof.
  intros initial limits accepted ok.
  pose (seed := state 0%Z 0%Z 0 (fun _ => Untagged)).
  destruct (startup_sound _ _ _ _ seed initial (StartRun i rs seed eq_refl)) as [x at_site].
  pose (y := state (sp x) (tmp x) (resume i) (mem x)).
  pose (scratch := G.regs 0 0 0 0).
  pose proof (Guard i rs args scratch None [(landing i, None)] x y at_site limits
    eq_refl eq_refl eq_refl) as guard_step.
  exists y. apply Begin; [|apply ok]. unfold dispatch in guard_step.
  rewrite <- (G.guard_decision args scratch limits) in accepted.
  destruct (G.run G.program args scratch); [exact guard_step|discriminate].
Qed.

(* A recorded address may lie in a live frame and still be impossible
   for the base register at this call site. Compare with the common
   object bounds or exact scratch cursor across all incoming paths. *)
Definition event_key e := location e :: callers e.
Definition operand e := PacketFrameAlias.left (instruction e).

Definition matches idx e :=
  match search idx (event_key e) with
  | Some (_, fs) =>
    match read fs (Reg (operand e)) with
    | Argument l h =>
      let a := displacement (access_depth e) in
      Z.leb l a && Z.leb (a + Z.of_N (width e)) h
    | Pointer a => Z.eqb a (displacement (access_depth e))
    | _ => false
    end
  | _ => false
  end.

Definition table_origin i rs t e :=
  exists fs,
    search (index t) (event_key e) = Some (event_key e, fs) /\
    let k := read fs (Reg (operand e)) in
    (match k with
     | Argument l h =>
       let a := displacement (access_depth e) in (l <= a /\ a + Z.of_N (width e) <= h)%Z
     | Pointer a => a = displacement (access_depth e)
     | _ => False
     end) /\
    forall s x b, run i rs s x b -> map fst s = event_key e -> holds k (b (operand e)).

Definition origin i rs e := table_origin i rs (infer i rs) e.

Lemma common_origin i rs bound t e :
  checked i rs bound = true ->
  closed_table i rs t = true ->
  matches (index t) e = true -> table_origin i rs t e.
Proof.
  intros checked_image closed. unfold matches.
  destruct (search _ _) as [[key fs]|] eqn:found; [|discriminate].
  pose proof found as present. unfold search in present.
  apply find_some in present as [_ eq]. apply equal_key in eq. cbn [fst] in eq. subst key.
  intro match_result. exists fs. split; [exact found|]. cbv zeta. split.
  - destruct (read _ _); try discriminate;
      [now rewrite andb_true_iff, !Z.leb_le in match_result |now rewrite Z.eqb_eq in match_result].
  - intros s x b path same.
    destruct (transfer_induction _ _ _ _ _ _ _ checked_image closed path) as [_ [actual [hit ok]]].
    rewrite same, found in hit. inversion hit; subst. exact (lookup _ _ _ (Reg (operand e)) ok).
Qed.

Definition joined i rs events :=
  let t := infer i rs in
  let idx := index t in
  closed_table i rs t &&
  forallb (recorded i rs) events &&
  forallb (matches idx) events.

Lemma origins i rs bound t events :
  checked i rs bound = true ->
  closed_table i rs t = true ->
  forallb (matches (index t)) events = true ->
  Forall (table_origin i rs t) events.
Proof.
  intros c valid. rewrite forallb_forall, Forall_forall.
  intros all e listed. exact (common_origin _ _ _ _ _ c valid (all e listed)).
Qed.

Theorem linked_transfers i rs bound events :
  checked i rs bound = true ->
  joined i rs events = true ->
  protected_paths i rs bound /\
  Forall (granted i rs) events /\ Forall (origin i rs) events.
Proof.
  intros verified ok. unfold joined in ok. rewrite !andb_true_iff in ok.
  destruct ok as [[table transfer_checks] bindings].
  split; [exact (all_paths _ _ _ verified table)|].
  split; [exact (indirect_grants _ _ _ transfer_checks)|exact (origins _ _ _ _ _ verified table bindings)].
Qed.

End PacketFramePaths.
