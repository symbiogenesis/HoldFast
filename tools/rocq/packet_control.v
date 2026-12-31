(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith Lia.
Require Import packet_steps packet_sentry packet_guard_execution packet_frame_bound packet_residue.
Import ListNotations.

(* Connect the word evaluator to the [static projection](packet_image_flow.v#step).
   Check the complete executable text, including instructions never retired
   by the sample calls. Fetch and return are those of the word evaluator. *)
Module PacketControl.
Import PacketSteps.
Module S := PacketSentry.
Module G := PacketGuardExecution.
Module R := PacketFrameBound.
Module D := PacketResidue.
Local Open Scope N_scope.

Definition stack s := pc s :: returns s.

Lemma writing s p tail rd value changes t :
  write s p tail rd value = Some (changes,t) ->
  stack t = p :: (if rd =? 0 then returns s else tail).
Proof.
  unfold write. destruct (valid value); [|discriminate].
  destruct (rd =? 0); injection 1 as <- <-; reflexivity.
Qed.

Lemma storing s a n v changes t :
  store_value s a n v = Some (changes,t) -> stack t = (pc s + 4) :: returns s.
Proof. injection 1 as <- <-. reflexivity. Qed.

Lemma loading s rd a n bits v changes t :
  loaded s rd a n bits v = Some (changes,t) -> stack t = (pc s + 4) :: returns s.
Proof.
  unfold loaded. destruct (write _ _ _ _ _) as [[es u]|] eqn:stored; [|discriminate].
  injection 1 as <- <-. apply writing in stored. now destruct (rd =? 0).
Qed.

Lemma reading s rd a n tag changes t :
  read s rd a n tag = Some (changes,t) -> stack t = (pc s + 4) :: returns s.
Proof.
  unfold read. destruct (B.little_endian _ _ _) as [bits|]; [|discriminate].
  destruct tag; [|apply loading].
  match goal with |- (if ?ok then _ else None) = _ -> _ => destruct ok; [apply loading|discriminate] end.
Qed.

Lemma memory_step s w rd y x changes t :
  transfer s w rd y x = Some (changes,t) -> stack t = (pc s + 4) :: returns s.
Proof.
  unfold transfer. cbv zeta. destruct x; try discriminate.
  match goal with |- (if ?ok then _ else None) = _ -> _ => destruct ok; [|discriminate] end.
  match goal with |- (if ?store then _ else _) = _ -> _ => destruct store end.
  - match goal with |- (if ?ok then _ else None) = _ -> _ => destruct ok; [|discriminate] end.
    apply storing.
  - match goal with |- (if ?ok then _ else None) = _ -> _ => destruct ok; [|discriminate] end.
    apply reading.
Qed.

(* The scalar family is closed only where a non-control instruction
   really has fallthrough as its successor. The indirect call belongs
   exclusively to the four-word sentry. *)
Definition fallthrough p w :=
  match F.successors p w with
  | [[q]] => q =? p + 4
  | _ => false
  end.

Definition compatible p w :=
  if G.ordinary w then
    if F.bits w 0 7 =? 0x63 then true else
    if F.bits w 0 7 =? 0x6f then true else
    if w =? 0x700e7 then false else
    if w =? 0x8067 then true else fallthrough p w
  else fallthrough p w.

Definition covered s w t :=
  exists choice, In choice (F.successors (pc s) w) /\ stack t = choice ++ returns s.

Lemma sequential s w t :
  fallthrough (pc s) w = true -> stack t = (pc s + 4) :: returns s -> covered s w t.
Proof.
  unfold fallthrough, covered.
  destruct (F.successors _ _) as [|[|q [|r more]] [|alt tail]]; try discriminate.
  rewrite N.eqb_eq. intros -> dest. exists [pc s + 4]. now split; [left|].
Qed.

Lemma assigned s rd v changes t :
  write s (pc s+4) (returns s) rd v = Some (changes,t) ->
  stack t = (pc s+4) :: returns s.
Proof. intro ok. apply writing in ok. now destruct (rd =? 0). Qed.

Theorem instruction s w changes t :
  compatible (pc s) w = true -> execute s w = Some (changes,t) -> covered s w t.
Proof.
  unfold compatible, G.ordinary, execute. cbv zeta.
  match goal with |- (if negb ?mem then _ else _) = _ -> _ => destruct mem end.
  - intros fits ran. apply sequential; [exact fits|]. eapply memory_step; eassumption.
  - cbn [negb].
    destruct (F.bits w 0 7 =? 0x63) eqn:br.
    + intros _ ran. unfold covered, F.successors. rewrite br.
      unfold branch in ran. destruct (bank s (F.bits w 15 5)); try discriminate.
      destruct (bank s (F.bits w 20 5)); try discriminate.
      match type of ran with
      | (match ?taken with Some _ => _ | None => None end) = _ =>
        destruct taken as [[|]|]; try discriminate
      end; injection ran as <- <-.
      * exists [F.branch_pc (pc s) w]. split; [now right; left|reflexivity].
      * exists [pc s + 4]. split; [now left|reflexivity].
    + destruct (F.bits w 0 7 =? 0x6f) eqn:direct.
      * intros _ ran. unfold covered, F.successors. rewrite br, direct.
        destruct (F.bits w 7 5 =? 1) eqn:link.
        -- apply N.eqb_eq in link. rewrite link in *. apply writing in ran.
           exists [F.jump_pc (pc s) w; pc s+4]. split; [now left|exact ran].
        -- destruct (F.bits w 7 5 =? 0); [|discriminate].
           injection ran as <- <-. exists [F.jump_pc (pc s) w]. split; [now left|reflexivity].
      * destruct (w =? 0x700e7); [discriminate|].
        destruct (w =? 0x8067) eqn:ret.
        -- intros _ ran. unfold covered, F.successors. rewrite br, direct, ret.
           destruct (bank s (F.bits w 15 5)); try discriminate.
           destruct (returns s) as [|p tail]; [discriminate|].
           match type of ran with
           | (if ?target =? p then _ else _) = _ =>
               destruct (N.eqb_spec target p) as [->|]; [|discriminate]
           end.
           injection ran as <- <-. exists []. split; [now left|reflexivity].
        -- intros fits ran. apply sequential; [exact fits|].
           destruct (F.bits w 0 7 =? 0x37); [eapply assigned; eassumption|].
           destruct (F.bits w 0 7 =? 0x17); [eapply assigned; eassumption|].
           destruct (w =? 0x03c4805b); [|eapply assigned; eassumption].
           destruct (bank s (F.bits w 15 5)); try discriminate.
           match type of ran with
           | (if ?ok then _ else None) = _ => destruct ok; [|discriminate]
           end.
           apply (f_equal (option_map (fun result => stack (snd result)))) in ran.
           injection ran as pos tail. unfold stack. now rewrite pos, tail.
Qed.

Fixpoint compare (xs ys : list (N*N)) :=
  match xs,ys with
  | [],[] => true
  | (p,w)::tail,(q,x)::rest => (p =? q) && (w =? x) && compare tail rest
  | _,_ => false
  end.

Lemma identical xs ys : compare xs ys = true -> xs = ys.
Proof.
  revert ys. induction xs as [|[p w] tail ih]; intros [|[q x] rest]; try discriminate; [reflexivity|].
  cbn [compare]. rewrite !andb_true_iff, !N.eqb_eq. intros [[-> ->] same]. now rewrite (ih _ same).
Qed.

Definition regular i :=
  filter (fun pair => negb (S.local_pc i (fst pair))) (F.cells F.base (F.linked i)).

Definition check i :=
  compare (regular i) (F.code i) &&
  forallb (fun pair => compatible (fst pair) (snd pair)) (F.code i).

Lemma indexed text n w :
  nth_error text n = Some w ->
  forall base, In (base + 4 * N.of_nat n, w) (F.cells base text).
Proof.
  revert n. induction text as [|x xs ih]; intros [|n]; try discriminate.
  - injection 1 as ->. intro base. rewrite N.add_0_r. now left.
  - intro found. intro base. right. rewrite Nat2N.inj_succ.
    replace (base + 4 * N.succ (N.of_nat n)) with (base + 4 + 4 * N.of_nat n) by lia.
    now apply ih.
Qed.

Lemma fetched i p w :
  check i = true -> S.local_pc i p = false -> fetch (F.linked i) p = Some w ->
  In (p,w) (F.code i) /\ compatible p w = true.
Proof.
  unfold check, fetch, F.aligned. rewrite andb_true_iff.
  intros [eq all] away. destruct ((F.base <=? p) && (p mod 4 =? 0)) eqn:aligned; [|discriminate].
  rewrite andb_true_iff, N.leb_le, N.eqb_eq in aligned.
  intro found. pose proof (indexed _ _ _ found F.base) as present.
  rewrite N2Nat.id in present.
  assert (addr : F.base + 4 * ((p - F.base) / 4) = p).
  { destruct aligned as [above zero].
    pose proof (N.div_mod p 4 ltac:(discriminate)) as div. rewrite zero in div.
    assert (exact_index : p - F.base = (p / 4 - 536870912) * 4) by (unfold F.base in *; lia).
    rewrite exact_index, N.div_mul by discriminate. unfold F.base in *. lia. }
  rewrite addr in present.
  assert (member : In (p,w) (F.code i)).
  { rewrite <- (identical _ _ eq). apply filter_In. split; [exact present|]. apply negb_true_iff. exact away. }
  split; [exact member|]. exact (proj1 (forallb_forall _ _) all _ member).
Qed.

(* Relate the complete machine return stack to the tagged frames of the
   control-flow proof. Inside the guard retain an executable, memory-free
   suffix to the checked dispatch, even between sentry instructions. *)
Section FixedCall.
Context (args : C.E.EntryArgs).

Definition current (f : F.frame) := snd f = None \/ snd f = Some args.

Definition aligned i s :=
  exists frames, F.reachable i frames /\ map fst frames = stack s /\ Forall current frames.

Definition safe i s :=
  aligned i s \/
  exists rows t, S.Route i s rows t /\ S.local_pc i (pc t) = false /\ aligned i t.

Lemma ordinary i p tag :
  F.valid i (p,tag) -> p <> F.site i -> S.local_pc i p = false.
Proof.
  destruct tag; cbn [F.valid fst snd]; unfold F.inside, F.outside, S.local_pc, G.local_pc.
  all: unfold F.body, F.guard, F.resume; rewrite ?andb_true_iff, ?orb_true_iff,
    ?orb_false_iff, ?andb_false_iff, ?N.leb_le, ?N.ltb_lt, ?N.ltb_ge, ?N.leb_gt; intros; lia.
Qed.

Lemma local i s w changes t :
  F.accepts i = true -> check i = true -> aligned i s -> pc s <> F.site i ->
  fetch (F.linked i) (pc s) = Some w -> execute s w = Some (changes,t) -> aligned i t.
Proof.
  intros accepts ok [[|[p tag] rest] [reachable [eq tags]]] away word ran; [discriminate|].
  injection eq as -> back.
  pose proof (F.stack_safety _ _ accepts reachable) as valid. apply Forall_inv in valid.
  destruct (fetched _ _ _ ok (ordinary _ _ _ valid away) word) as [member match_word].
  destruct (instruction _ _ _ _ match_word ran) as [choice [possible chosen]].
  eexists. split.
  - exact (F.Advance _ _ _ reachable (F.LocalStep _ _ _ _ _ _ member possible)).
  - split.
    + rewrite map_app, map_map, back, chosen. cbn [fst]. now rewrite map_id.
    + apply Forall_app. split; [|now apply Forall_inv_tail in tags].
      apply Forall_map, Forall_forall. intros dst _. exact (Forall_inv tags).
Qed.

Lemma sentry i s :
  S.check i = true -> aligned i s -> S.starts i s args ->
  exists rows t, S.Route i s rows t /\ S.local_pc i (pc t) = false /\ aligned i t.
Proof.
  intros checked [[|[p tag] rest] [reachable [eq tags]]] starts; [discriminate|].
  injection eq as -> back.
  destruct (S.dispatch _ _ _ checked starts) as [rows [t [run [_ exit]]]].
  exists rows,t. split; [exact run|]. split; [exact (proj1 exit)|].
  pose proof (G.bounded _ _ (proj2 (proj2 starts))) as bounded.
  pose proof (proj1 starts) as at_site. rewrite at_site in reachable.
  pose (scratch := F.G.regs 0 0 0 0).
  eexists. split.
  - exact (F.Advance _ _ _ reachable (F.EntryStep _ _ scratch _ _ bounded)).
  - split.
    + unfold stack. rewrite map_app. symmetry. etransitivity; [exact (S.stack _ _ _ _ starts exit scratch)|].
      apply f_equal. now symmetry.
    + apply Forall_app. split; [|now apply Forall_inv_tail in tags].
      unfold F.dispatch, current. destruct (F.G.run _ _ _).
      * constructor; [now right|]. constructor; [now left|constructor].
      * constructor; [now left|constructor].
Qed.

Lemma route_step i s w changes t rows last :
  S.Route i s rows last -> S.local_pc i (pc last) = false -> aligned i last ->
  fetch (F.linked i) (pc s) = Some w -> execute s w = Some (changes,t) ->
  S.local_pc i (pc s) = true -> safe i t.
Proof.
  intros path outside reached word ran inside. inversion path as
    [|s' w' changes' u rest v _ _ fetched' ran' _ _ _ suffix]; subst; [congruence|].
  rewrite word in fetched'. injection fetched' as <-. rewrite ran in ran'. injection ran' as <- <-.
  right. exists rest,last. now split.
Qed.

Definition supplied i initial :=
  forall rows s, Steps (F.linked i) initial rows s ->
    pc s = F.site i -> stopped s = false -> G.supplied s args.

(* The caller premise applies only at an executed sentry. No premise
   specifies the decisions of branches, return destinations or the PC
   after an instruction. *)
Theorem preservation i initial s seen w changes t :
  F.accepts i = true -> check i = true -> S.check i = true -> supplied i initial ->
  Steps (F.linked i) initial seen s -> safe i s -> stopped s = false ->
  fetch (F.linked i) (pc s) = Some w -> execute s w = Some (changes,t) -> safe i t.
Proof.
  intros accepts ok checked provide prefix invariant active word ran.
  assert (at_site : pc s = F.site i -> S.local_pc i (pc s) = true).
  { intros ->. unfold S.local_pc, F.resume. rewrite N.leb_refl.
    apply orb_true_iff. left. rewrite andb_true_l. apply N.ltb_lt. lia. }
  assert (one : aligned i s -> safe i t).
  { intro current. destruct (N.eq_dec (pc s) (F.site i)) as [site|away].
    - pose proof (provide _ _ prefix site active) as values.
      destruct (sentry _ _ checked current (conj site (conj active values)))
        as [rows [last [path [out reach]]]].
      exact (route_step _ _ _ _ _ _ _ path out reach word ran (at_site site)).
    - left. exact (local _ _ _ _ _ accepts ok current away word ran). }
  destruct invariant as [current|[rows [last [path [out reach]]]]]; [now apply one|].
  destruct (S.local_pc i (pc s)) eqn:here.
  - exact (route_step _ _ _ _ _ _ _ path out reach word ran here).
  - inversion path; subst; [now apply one|congruence].
Qed.

Theorem prefixes i initial :
  F.accepts i = true -> check i = true -> S.check i = true ->
  stack initial = [F.base] -> supplied i initial ->
  forall rows t, Steps (F.linked i) initial rows t -> safe i t.
Proof.
  intros accepts ok checked entry provide rows t path.
  assert (begin : safe i initial).
  { left. exists [(F.base,None)]. split; [constructor|]. split; [now rewrite entry|].
    constructor; [now left|constructor]. }
  assert (more : forall s log v, Steps (F.linked i) s log v ->
      forall seen, Steps (F.linked i) initial seen s -> safe i s -> safe i v).
  { intros s log v run. induction run as [s|s w es u rest t' active word ran tail ih];
      intros seen prefix current; [exact current|].
    eapply ih.
    - eapply compose; [exact prefix|]. econstructor; [exact active|exact word|exact ran|constructor].
    - exact (preservation _ _ _ _ _ _ _ accepts ok checked provide prefix current active word ran). }
  exact (more _ _ _ path _ (Done _ _) begin).
Qed.

Definition same_args (x y : C.E.EntryArgs) : {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.

Definition projects s :=
  match bank s 0, packet_execution.PacketExecution.inputs s with
  | C.Scalar 0, Some a =>
      if same_args a args then forallb (fun r => valid (bank s r)) [10;11;12;13] else false
  | _,_ => false
  end.

Lemma values s t old :
  projects s = true -> D.MoreState old s t -> G.supplied t args.
Proof.
  unfold projects, packet_execution.PacketExecution.inputs.
  destruct (bank s 0) as [|[|]| | | |] eqn:zero; try discriminate.
  destruct (C.project (bank s 10)) eqn:a; [|discriminate].
  destruct (C.project (bank s 11)) eqn:b; [|discriminate].
  destruct (C.project (bank s 12)) eqn:dst; [|discriminate].
  destruct (C.project (bank s 13)) eqn:d; [|discriminate].
  destruct (same_args _ _) as [eq|]; [|discriminate].
  intros good ext.
  assert (keep : forall r, valid (bank s r) = true -> bank t r = bank s r).
  { intros r ok. destruct (D.registers _ _ _ ext r) as [unknown|kept]; [|assumption].
    now rewrite unknown in ok. }
  assert (defined : forall r x, C.project (bank s r) = Some x ->
       valid (bank s r) = true -> G.project_input (bank t r) = Some x /\ valid (bank t r) = true).
  { intros r x orig ok. rewrite keep by assumption. split; [|exact ok].
    destruct (bank s r); try discriminate. exact orig. }
  cbn [forallb] in good. rewrite !andb_true_iff in good.
  destruct good as [va [vb [vc [vd _]]]].
  split; [rewrite keep, zero; [reflexivity|now rewrite zero]|].
  rewrite <- eq. intros arg. destruct arg; cbn [C.G.argno C.G.argument]; eapply defined; eassumption.
Qed.

(* Stop only at a halted state. Checking a prefix that omits a later
   use of the sentry would leave that invocation unaccounted for. *)
Fixpoint audit i fuel s :=
  if stopped s then true else
  match fuel with
  | O => false
  | Datatypes.S n =>
      (negb (pc s =? F.site i) || projects s) &&
      match fetch (F.linked i) (pc s) with
      | None => false
      | Some w => match execute s w with
                  | None => false
                  | Some (_,next) => audit i n next
                  end
      end
  end.

Lemma arguments i fuel s :
  audit i fuel s = true -> forall old t, D.MoreState old s t -> supplied i t.
Proof.
  revert s. induction fuel as [|n ih]; intros s proof old t ext rows u path at_site active;
    cbn [audit] in proof; destruct (stopped s) eqn:ended.
  - inversion path; subst; rewrite (D.status _ _ _ ext), ended in *; discriminate.
  - discriminate.
  - inversion path; subst; rewrite (D.status _ _ _ ext), ended in *; discriminate.
  - apply andb_true_iff in proof as [entry next].
    inversion path as [|t' w effects v tail last running word ran later]; subst.
    + rewrite (D.at_pc _ _ _ ext) in at_site. rewrite at_site, N.eqb_refl in entry.
      exact (values _ _ _ entry ext).
    + rewrite (D.at_pc _ _ _ ext) in word. rewrite word in next.
      destruct (execute s w) as [[changes after]|] eqn:step; [|discriminate].
      destruct (D.instruction _ _ _ ext _ _ _ step) as [other [same more]].
      rewrite ran in same. injection same as <- <-.
      exact (ih _ next _ _ more _ _ later at_site active).
Qed.

Definition protection i regions bound t :=
  S.local_pc i (pc t) = false ->
  exists context rest,
    F.reachable i ((pc t,context)::rest) /\ map fst rest = returns t /\
    R.reserved regions ((pc t,context)::rest) <= bound /\
    (F.inside i (pc t) = true ->
       context = Some args /\ F.B.call_address_bounded args /\ C.E.run_entry_guard args = C.E.ReachRaw).

Definition confined i regions bound :=
  forall scratch old saved rows t,
  Steps (F.linked i) (D.previous scratch old saved) rows t -> protection i regions bound t.

Theorem certify i regions bound fuel :
  F.accepts i = true -> check i = true -> S.check i = true ->
  R.planned i regions bound = true -> audit i fuel start = true -> confined i regions bound.
Proof.
  intros accepts ok checked plan ready scratch old saved rows t run outside.
  pose proof (arguments _ _ _ ready _ _ (D.starting scratch old saved)) as provide.
  pose proof (prefixes i (D.previous scratch old saved) accepts ok checked eq_refl provide _ _ run) as valid.
  assert (projected : aligned i t).
  { destruct valid as [here|[tail [last [path [_ reach]]]]]; [exact here|].
    inversion path; subst; [assumption|congruence]. }
  destruct projected as [[|[p tag] rest] [reachable [eq all]]]; [discriminate|].
  injection eq as -> back. exists tag, rest.
  split; [exact reachable|]. split; [exact back|]. split; [now apply (R.frame_bound i)|].
  intro inside. destruct (F.no_bypass _ _ _ _ accepts reachable inside) as [a [-> facts]].
  destruct (Forall_inv all) as [none|same]; [discriminate|].
  cbn [snd] in same. injection same as ->. now split.
Qed.

End FixedCall.
End PacketControl.
