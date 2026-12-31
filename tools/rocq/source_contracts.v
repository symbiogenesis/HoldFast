(* SPDX-License-Identifier: Apache-2.0 *)

(* [Resource-indexed exits](../../docs/language/core-design.md#loans-and-control-flow)
   for bounded programs. An opaque primitive exposes all allowed outcomes.
   Guards are partial and an unavailable call or exhausted loop bound faults.
   This is a semantic bound on the program, separate from proof search. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.

Module Contracts.
Inductive exit := Next | Return | Error | Break | Continue.

Section Programs.
Context {state : Type}.
Definition guard := state -> option bool.
Definition reply := option (exit * state).
Definition outcomes := list reply.
Definition summary := state -> list (exit * state).
Definition assertion := state -> Prop.
Definition post := exit -> assertion.
Definition test := state -> bool.
Definition check := exit -> test.
Definition history := list nat.
Definition annotation := history -> nat -> test.

Inductive code (A : Type) :=
| Call (f : summary)
| Sequence (a b : code A)
| Branch (g : guard) (a b : code A)
| Loop (bound : nat) (g : guard) (inv : A) (body : code A).
Arguments Call {A}.
Arguments Sequence {A}.
Arguments Branch {A}.
Arguments Loop {A}.

Definition stop (k : exit) (s : state) : outcomes := [Some (k,s)].
Definition invoke (f : summary) s : outcomes :=
  match f s with [] => [None] | xs => map (@Some _) xs end.
Definition select (g : guard) s (a b : outcomes) :=
  match g s with None => [None] | Some true => a | Some false => b end.
Definition chain (xs : outcomes) (f : exit -> state -> outcomes) :=
  flat_map (fun o => match o with None => [None] | Some (k,s) => f k s end) xs.

Definition follow {T : Type} (next : state -> T) (last : exit -> state -> T) k :=
  match k with Next => next | _ => last k end.
Definition back {T : Type} (next : state -> T) (last : exit -> state -> T) k :=
  match k with Next | Continue => next | Break => last Next | _ => last k end.

Fixpoint iterate n (g : guard) (body : state -> outcomes) s : outcomes :=
  select g s
    (match n with
     | 0 => [None]
     | S m => chain (body s) (back (iterate m g body) stop)
     end)
    (stop Next s).

Fixpoint run (c : code unit) s : outcomes :=
  match c with
  | Call f => invoke f s
  | Sequence a b => chain (run a s) (follow (run b) stop)
  | Branch g a b => select g s (run a s) (run b s)
  | Loop n g _ body => iterate n g (run body) s
  end.

Definition allowed (Q : post) (o : reply) :=
  match o with None => False | Some (k,s) => Q k s end.
Definition safe (xs : outcomes) Q := forall o, In o xs -> allowed Q o.
Definition valid (P : assertion) c Q := forall s, P s -> safe (run c s) Q.

Lemma chain_total xs f : xs <> [] -> (forall k s, f k s <> []) -> chain xs f <> [].
Proof.
  destruct xs as [|[[k s]|] xs]; cbn [chain flat_map]; intros H F; try discriminate; try congruence.
  intro B. apply app_eq_nil in B. now apply (F k s), B.
Qed.

Theorem total c : forall s, run c s <> [].
Proof.
  induction c as [f|a I b J|g a I b J|n g u body I]; intro s; cbn [run].
  - unfold invoke. destruct (f s); discriminate.
  - apply chain_total; [apply I|]. intros [] t; try discriminate. apply J.
  - unfold select. destruct (g s) as [[]|]; auto; discriminate.
  - revert s. induction n as [|m IH]; intro s; cbn [iterate]; unfold select at 1;
      destruct (g s) as [[]|]; try discriminate.
    apply chain_total; [apply I|]. intros [] t; try discriminate; apply IH.
Qed.

Definition split_guard (g : guard) s (yes no : Prop) :=
  match g s with Some true => yes | Some false => no | None => False end.

Lemma safe_return Q k s : safe (stop k s) Q <-> Q k s.
Proof.
  split; [intro H; apply (H (Some (k,s))); now left|].
  intros H o [<-|[]]. exact H.
Qed.

Lemma fault Q : safe [None] Q <-> False.
Proof. split; [intro H; apply (H None); now left|tauto]. Qed.

Lemma safe_select g s a b Q :
  safe (select g s a b) Q <-> split_guard g s (safe a Q) (safe b Q).
Proof. unfold select, split_guard. destruct (g s) as [[]|]; try reflexivity. apply fault. Qed.

Lemma safe_chain xs f Q :
  safe (chain xs f) Q <-> safe xs (fun k s => safe (f k s) Q).
Proof.
  unfold chain, safe. split.
  - intros H [[k s]|] I.
    + intros o O. apply H, in_flat_map. exists (Some (k,s)). auto.
    + apply (H None), in_flat_map. exists None. split; [assumption|now left].
  - intros H o O. apply in_flat_map in O. destruct O as ([[k s]|] & I & E).
    + exact (H _ I o E).
    + now destruct (H _ I).
Qed.

Lemma safe_ext xs Q R : (forall k s, Q k s <-> R k s) -> (safe xs Q <-> safe xs R).
Proof. intros H. split; intros S [[k s]|] I; specialize (S _ I); cbn [allowed] in *; firstorder. Qed.

Lemma safe_seq a b s Q :
  safe (run (Sequence a b) s) Q <-> safe (run a s) (follow (fun t => safe (run b t) Q) Q).
Proof. cbn [run]. rewrite safe_chain. apply safe_ext. intros [] t; cbn [follow]; try reflexivity; apply safe_return. Qed.

Lemma safe_loop m g body s Q :
  safe (iterate (S m) g body s) Q <->
  split_guard g s (safe (body s) (back (fun t => safe (iterate m g body t) Q) Q)) (Q Next s).
Proof.
  cbn [iterate]. rewrite safe_select.
  unfold split_guard. destruct (g s) as [[]|]; [rewrite safe_chain|apply safe_return|reflexivity].
  apply safe_ext. intros [] t; cbn [back]; try reflexivity; apply safe_return.
Qed.

Lemma safe_zero g body s Q :
  safe (iterate 0 g body s) Q <-> split_guard g s False (Q Next s).
Proof. cbn [iterate]. rewrite safe_select. unfold split_guard. destruct (g s) as [[]|]; [apply fault|apply safe_return|reflexivity]. Qed.

(* The intermediate assertion for sequencing and the family of loop
   assertions are supplied by a derivation. No postcondition is assumed. *)
Definition entails (P R : assertion) := forall s, P s -> R s.
Definition when_true (g : guard) (P : assertion) s := P s /\ g s = Some true.
Definition when_false (g : guard) (P : assertion) s := P s /\ g s = Some false.
Definition defined (g : guard) (P : assertion) := forall s, P s -> g s <> None.
Definition ready (f : summary) (Q : post) s :=
  f s <> [] /\ forall k t, In (k,t) (f s) -> Q k t.

Lemma safe_call f s Q : safe (invoke f s) Q <-> ready f Q s.
Proof.
  unfold invoke, ready. destruct (f s) as [|x xs].
  - rewrite fault. intuition.
  - split.
    + intro H. split; [discriminate|]. intros k t I. apply (H (Some (k,t))). now apply in_map.
    + intros [_ H] o I. apply in_map_iff in I. destruct I as ([k t] & <- & E). now apply H.
Qed.

Inductive derives : assertion -> code unit -> post -> Prop :=
| Dcall P f Q : entails P (ready f Q) -> derives P (Call f) Q
| Dseq P R Q a b : derives P a (follow R Q) -> derives R b Q -> derives P (Sequence a b) Q
| Dbranch P g a b Q : defined g P ->
    derives (when_true g P) a Q -> derives (when_false g P) b Q -> derives P (Branch g a b) Q
| Dloop P n g (I : nat -> assertion) body Q :
    entails P (I n) ->
    (forall j, j <= n -> defined g (I j)) ->
    (forall j, j <= n -> entails (when_false g (I j)) (Q Next)) ->
    (forall s, I 0 s -> g s <> Some true) ->
    (forall j, j < n -> derives (when_true g (I (S j))) body (back (I j) Q)) ->
    derives P (Loop n g tt body) Q.

Lemma safe_mono xs Q R : (forall k, entails (Q k) (R k)) -> safe xs Q -> safe xs R.
Proof. intros H F [[k s]|] I; specialize (F _ I); [apply H|]; exact F. Qed.

Theorem sound P c Q : derives P c Q -> valid P c Q.
Proof.
  induction 1 as [P f Q H|P R Q a b A I B J|P g a b Q G A I B J|P n g L body Q E G F Z D IH];
    intros s Hs; cbn [run].
  - apply safe_call, H, Hs.
  - apply safe_seq. eapply safe_mono; [|apply I, Hs]. intros [] t T; try exact T. now apply J.
  - apply safe_select. unfold split_guard. destruct (g s) as [[]|] eqn:T.
    + apply I. split; assumption.
    + apply J. split; assumption.
    + now apply (G s Hs).
  - assert (C : forall j, j <= n -> forall t, L j t -> safe (iterate j g (run body) t) Q).
    { induction j as [|j K]; intros B t T.
      - apply safe_zero. unfold split_guard. destruct (g t) as [[]|] eqn:X.
        + now apply (Z t T).
        + apply (F 0 B). split; assumption.
        + now apply (G 0 B t T).
      - apply safe_loop. unfold split_guard. destruct (g t) as [[]|] eqn:X.
        + eapply safe_mono; [|apply (IH j B); split; eassumption].
          intros [] u U; try exact U; apply K; auto; lia.
        + apply (F (S j) B). split; assumption.
        + now apply (G (S j) B t T). }
    apply C; [lia|apply E, Hs].
Qed.

Record goals := Goals { entry : assertion; obligations : Prop }.

Fixpoint erase (c : code annotation) : code unit :=
  match c with
  | Call f => Call f
  | Sequence a b => Sequence (erase a) (erase b)
  | Branch g a b => Branch g (erase a) (erase b)
  | Loop n g _ body => Loop n g tt (erase body)
  end.

(* Every continuing edge spends one unit of the declared bound. The
   remaining outer allowances stay in scope through nested loops. *)
Fixpoint generate (c : code annotation) (h : history) (Q : post) : goals :=
  match c with
  | Call f => Goals (ready f Q) True
  | Sequence a b =>
      let B := generate b h Q in
      let A := generate a h (follow (entry B) Q) in
      Goals (entry A) (obligations A /\ obligations B)
  | Branch g a b =>
      let A := generate a h Q in
      let B := generate b h Q in
      Goals (fun s => split_guard g s (entry A s) (entry B s))
        (obligations A /\ obligations B)
  | Loop n g inv body =>
      let I := fun j s => inv h j s = true in
      Goals (I n) (
        (forall s, I 0 s -> split_guard g s False (Q Next s)) /\
        forall j, j < n ->
          let B := generate body (j::h) (back (I j) Q) in
          obligations B /\ forall s, I (S j) s -> split_guard g s (entry B s) (Q Next s))
  end.

Definition verifies P c h Q :=
  entails P (entry (generate c h Q)) /\ obligations (generate c h Q).

Theorem generate_derivation c : forall h P Q,
  verifies P c h Q -> derives P (erase c) Q.
Proof.
  induction c as [f|a A b B|g a A b B|n g inv body D]; intros h P Q [E O];
    cbn [erase generate entry obligations] in *.
  - now constructor.
  - destruct O as [L R]. eapply Dseq with (R:=entry (generate b h Q)).
    + apply (A h). split; assumption.
    + apply (B h). split; [intros s X; exact X|assumption].
  - destruct O as [L R]. unfold entails, split_guard in E. apply Dbranch.
    + intros s H F. specialize (E s H). now rewrite F in E.
    + apply (A h). split; [|assumption]. intros s [H F]. specialize (E s H). now rewrite F in E.
    + apply (B h). split; [|assumption]. intros s [H F]. specialize (E s H). now rewrite F in E.
  - destruct O as [Z M]. unfold split_guard in Z,M.
    apply Dloop with (I:=fun j s => inv h j s = true); [assumption| | | |].
    + intros [|j] L s H F.
      * specialize (Z s H). now rewrite F in Z.
      * specialize (M j L). destruct M as [_ M]. specialize (M s H). now rewrite F in M.
    + intros [|j] L s [H F].
      * specialize (Z s H). now rewrite F in Z.
      * specialize (M j L). destruct M as [_ M]. specialize (M s H). now rewrite F in M.
    + intros s H F. specialize (Z s H). now rewrite F in Z.
    + intros j L. destruct (M j L) as [O Mj]. apply (D (j::h)). split; [|assumption].
      intros s [H F]. specialize (Mj s H). now rewrite F in Mj.
Qed.

Theorem obligations_sound P c h Q :
  verifies P c h Q -> forall s, P s ->
    run (erase c) s <> [] /\ ~ In None (run (erase c) s) /\
    forall k t, In (Some (k,t)) (run (erase c) s) -> Q k t.
Proof.
  intros V s H. pose proof (sound _ _ _ (generate_derivation c h P Q V) s H) as C.
  split; [apply total|]. split; [exact (C None)|]. intros k t. exact (C (Some (k,t))).
Qed.

Definition accepts (q : check) (o : reply) :=
  match o with Some (k,t) => q k t | None => false end.
Definition wp (outs : state -> outcomes) (q : check) s :=
  forallb (accepts q) (outs s).
Definition represents (q : check) (Q : post) := forall k s, q k s = true <-> Q k s.

Theorem wp_exact outs q Q : represents q Q ->
  forall s, wp outs q s = true <-> safe (outs s) Q.
Proof.
  intros E s. unfold wp, safe. rewrite forallb_forall. split; intros H [[k t]|] I;
    specialize (H _ I); cbn [accepts allowed] in *; try contradiction; try discriminate; now apply E.
Qed.

(* The identity representation suffices for arbitrary states. Finite
   instances can instead store an explicit list of satisfying cases. *)
Definition faithful (compile : test -> test) := forall p s, compile p s = p s.

Fixpoint annotate (compile : test -> test) (c : code unit) (q : history -> check) : code annotation :=
  match c with
  | Call f => Call f
  | Sequence a b =>
      Sequence (annotate compile a (fun h => follow (wp (run b) (q h)) (q h)))
               (annotate compile b q)
  | Branch g a b => Branch g (annotate compile a q) (annotate compile b q)
  | Loop n g _ body =>
      let inv := fun h j => compile (wp (iterate j g (run body)) (q h)) in
      Loop n g inv (annotate compile body (fun h =>
        match h with [] => q [] | j::tail => back (inv tail j) (q tail) end))
  end.

Theorem unchanged compile c : forall q, erase (annotate compile c q) = c.
Proof.
  induction c as [f|a A b B|g a A b B|n g [] body D]; intro q;
    cbn [annotate erase]; now rewrite ?A, ?B, ?D.
Qed.


Theorem synthesized compile (F : faithful compile) c : forall q h Q, represents (q h) Q ->
  let G := generate (annotate compile c q) h Q in
  obligations G /\ forall s, entry G s <-> safe (run c s) Q.
Proof.
  induction c as [f|a A b B|g a A b B|n g [] body D]; intros q h Q R;
    cbn [generate entry obligations run annotate].
  - split; [exact I|]. intro s. symmetry. apply safe_call.
  - destruct (B q h Q R) as [OB EB].
    assert (H : represents (follow (wp (run b) (q h)) (q h))
      (follow (entry (generate (annotate compile b q) h Q)) Q)).
    { intros [] t; cbn [follow]; try apply R. rewrite (wp_exact _ _ _ R), EB. reflexivity. }
    destruct (A (fun k => follow (wp (run b) (q k)) (q k)) h _ H) as [OA EA].
    split; [auto|]. intro s. rewrite EA. symmetry.
    etransitivity; [exact (safe_seq a b s Q)|].
    apply safe_ext. intros [] u; cbn [follow]; try reflexivity. symmetry. apply EB.
  - destruct (A q h Q R) as [OA EA]. destruct (B q h Q R) as [OB EB].
    split; [auto|]. intro s. rewrite safe_select. unfold split_guard.
    destruct (g s) as [[]|]; auto; reflexivity.
  - set (inv := fun z j => compile (wp (iterate j g (run body)) (q z))).
    assert (E : forall j s, inv h j s = true <-> safe (iterate j g (run body) s) Q).
    { intros. unfold inv. rewrite F. apply wp_exact, R. }
    split; [split|apply E].
    + intros s H. exact (proj1 (safe_zero g (run body) s Q) (proj1 (E 0 s) H)).
    + intros j L. set (r := fun z => match z with
        | [] => q [] | k::tail => back (inv tail k) (q tail) end).
      assert (T : represents (r (j::h)) (back (fun t => inv h j t = true) Q)).
      { intros [] t; cbn [r back]; try reflexivity; apply R. }
      destruct (D r (j::h) _ T) as [O W]. split; [exact O|].
      intros s H. pose proof (proj1 (E (S j) s) H) as U. apply safe_loop in U. unfold split_guard in *.
      destruct (g s) as [[]|]; try assumption.
      apply W. eapply safe_mono; [|exact U]. intros [] u K; try exact K. all: now apply E.
Qed.

Theorem complete compile (F : faithful compile) P c Q q (R : represents q Q) :
  valid P c Q <-> verifies P (annotate compile c (fun _ => q)) [] Q.
Proof.
  destruct (synthesized compile F c (fun _ => q) [] Q R) as [O E].
  split.
  - intro V. split; [|exact O]. intros s Hs. apply E, V, Hs.
  - intro V. apply generate_derivation in V. rewrite unchanged in V. now apply sound.
Qed.

Theorem relative P c Q q (R : represents q Q) : valid P c Q <-> derives P c Q.
Proof.
  split; [|apply sound].
  rewrite (complete (fun p => p) (fun p s => eq_refl) P c Q q R).
  intro V. apply generate_derivation in V. now rewrite unchanged in V.
Qed.

Theorem annotations compile (F : faithful compile) P c Q q (R : represents q Q) :
  derives P c Q -> exists a, erase a = c /\ verifies P a [] Q.
Proof.
  intro D. exists (annotate compile c (fun _ => q)). split; [apply unchanged|].
  apply (complete compile F P c Q q R), sound, D.
Qed.

Definition table (eqb : state -> state -> bool) (domain : list state) (p : test) : test :=
  let cases := filter p domain in fun s => existsb (eqb s) cases.

Theorem finite_cases eqb domain :
  (forall s t, eqb s t = true <-> s = t) ->
  (forall s, In s domain) -> faithful (table eqb domain).
Proof.
  intros Eqb All p s. unfold table.
  apply Bool.eq_true_iff_eq. rewrite existsb_exists.
  split.
  - intros (t & H & T). apply Eqb in T. subst. now apply filter_In in H.
  - intro H. exists s. rewrite filter_In, Eqb. auto.
Qed.

Definition decide domain p c q :=
  forallb (fun s => negb (p s) || wp (run c) q s) domain.

Theorem decision_exact domain p c q Q :
  (forall s, In s domain) -> represents q Q ->
  (decide domain p c q = true <-> derives (fun s => p s = true) c Q).
Proof.
  intros All R. rewrite <- (relative _ _ _ q R). unfold decide, valid.
  rewrite forallb_forall. split.
  - intros H s P. specialize (H s (All s)). rewrite P in H. now apply (wp_exact _ _ _ R).
  - intros V s _. destruct (p s) eqn:E; [|reflexivity]. cbn.
    apply (wp_exact _ _ _ R). now apply V.
Qed.

(* An explicit search budget caps the number of initial states inspected.
   Each completed decision has the ordinary mathematical verdict. *)
Definition bounded domain p c q (budget : nat) :=
  if length domain <=? budget then Some (decide domain p c q) else None.

Theorem enough domain p c q Q :
  (forall s, In s domain) -> represents q Q ->
  forall budget, length domain <= budget ->
    exists b, bounded domain p c q budget = Some b /\
      (b = true <-> derives (fun s => p s = true) c Q) /\
      (b = false <-> ~ valid (fun s => p s = true) c Q) /\
      forall more, budget <= more -> bounded domain p c q more = Some b.
Proof.
  intros All R budget L. exists (decide domain p c q).
  unfold bounded. rewrite (proj2 (Nat.leb_le _ _) L).
  split; [reflexivity|]. split; [apply decision_exact; assumption|]. split.
  - rewrite <- Bool.not_true_iff_false, (decision_exact _ _ _ _ Q All R), <- (relative _ _ _ q R).
    reflexivity.
  - intros more M. now rewrite (proj2 (Nat.leb_le _ _) (Nat.le_trans _ _ _ L M)).
Qed.

Theorem counterexample domain p c q : decide domain p c q = false <->
  exists s o, In s domain /\ p s = true /\ In o (run c s) /\ accepts q o = false.
Proof.
  assert (F : forall (A : Type) (f : A -> bool) xs,
    forallb f xs = false <-> exists x, In x xs /\ f x = false).
  { intros A f xs. induction xs as [|a xs IH].
    - cbn. split; [discriminate|]. intros (x & [] & _).
    - cbn. rewrite andb_false_iff, IH. split.
      + intros [H|(x & I & H)]; [exists a|exists x]; auto.
      + intros (x & [<-|I] & H); eauto. }
  unfold decide, wp. rewrite F. split.
  - intros (s & I & H). rewrite orb_false_iff, negb_false_iff, F in H.
    destruct H as (P & o & E). exists s,o. auto.
  - intros (s & o & I & P & O & N). exists s. rewrite orb_false_iff, negb_false_iff, F. eauto 6.
Qed.

(* Clause lists short-circuit in source order. Undefinedness is distinct
   from a guard that makes the remaining clauses inapplicable. *)
Fixpoint clauses (gs : list guard) s : option bool :=
  match gs with
  | [] => Some true
  | g::rest => match g s with Some true => clauses rest s | v => v end
  end.

Theorem ordered gs s : clauses gs s = Some true <-> Forall (fun g => g s = Some true) gs.
Proof.
  induction gs as [|g gs IH]; cbn [clauses]; [split; constructor|].
  rewrite Forall_cons_iff, <- IH. destruct (g s) as [[]|]; intuition discriminate.
Qed.

Definition contract (pre : list guard) (after : state -> exit -> list guard) (c : code unit) :=
  (forall s, clauses pre s <> None) /\
  forall s, clauses pre s = Some true ->
    safe (run c s) (fun k t => clauses (after s k) t = Some true).

Theorem source_contract pre after (c : code annotation) :
  (forall s, clauses pre s <> None) ->
  (forall old, clauses pre old = Some true ->
    verifies (fun s => s = old) c [] (fun k t => clauses (after old k) t = Some true)) ->
  contract pre after (erase c).
Proof.
  intros H V. split; [exact H|]. intros s P.
  exact (sound _ _ _ (generate_derivation _ _ _ _ (V s P)) s eq_refl).
Qed.

End Programs.
Arguments Call {state A}.
Arguments Sequence {state A}.
Arguments Branch {state A}.
Arguments Loop {state A}.

(* Products of fixed-width words, including the empty tuple. *)
Module Finite.
Fixpoint bits (n : nat) : Type :=
  match n with 0 => unit | S m => (bool * bits m)%type end.
Fixpoint domain n : list (bits n) :=
  match n with
  | 0 => [tt]
  | S m => map (pair false) (domain m) ++ map (pair true) (domain m)
  end.
Fixpoint same n : bits n -> bits n -> bool :=
  match n with
  | 0 => fun _ _ => true
  | S m => fun s t => Bool.eqb (fst s) (fst t) && same m (snd s) (snd t)
  end.

Lemma covered n : forall s, In s (domain n).
Proof.
  induction n as [|m IH]; [intros []; now left|].
  intros [[] s]; apply in_or_app; [right|left]; now apply in_map.
Qed.

Lemma equal n : forall s t, same n s t = true <-> s = t.
Proof.
  induction n as [|m IH]; [intros [] []; easy|].
  intros [a s] [b t]. cbn [same fst snd].
  rewrite andb_true_iff, Bool.eqb_true_iff, IH. intuition congruence.
Qed.

Theorem expressible n :
  faithful (table (same n) (domain n)).
Proof. apply finite_cases; [apply equal|apply covered]. Qed.

Theorem fixed_width n p c q Q :
  represents q Q -> (decide (domain n) p c q = true <->
    verifies (fun s => p s = true) (annotate (table (same n) (domain n)) c (fun _ => q)) [] Q).
Proof.
  intro R. rewrite (decision_exact _ _ _ _ _ (covered n) R), <- (relative _ _ _ q R).
  apply complete; [apply expressible|exact R].
Qed.
End Finite.

Module Nested.
(* Two two-bit counters. An inner iteration can continue or finish, and
   the outer decrement must use the saved outer allowance in either case. *)
Definition cell := (bool * bool)%type.
Definition value (p : cell) := (if fst p then 2 else 0) + (if snd p then 1 else 0).
Definition dec (p : cell) : cell :=
  match p with (true,false) => (false,true) | (a,true) => (a,false) | _ => p end.
Definition grid := (cell * cell)%type.
Definition positive (x : cell) := negb (value x =? 0).
Definition outer (s : grid) := Some (positive (fst s)).
Definition inner (s : grid) := Some (positive (snd s)).
Definition reset (s : grid) := [(Next,(fst s,(true,false)))].
Definition count (s : grid) := [(Continue,(fst s,dec (snd s))); (Break,(fst s,(false,false)))].
Definition advance (s : grid) := [(Next,(dec (fst s),snd s))].
Definition block : @code grid unit :=
  Sequence (Call reset) (Sequence (Loop 2 inner tt (Call count)) (Call advance)).
Definition program : @code grid unit := Loop 3 outer tt block.
Definition done (k : exit) (s : grid) :=
  match k with Next => negb (positive (fst s)) && negb (positive (snd s)) | _ => false end.
Definition initial : grid := ((true,true),(false,false)).
Definition start (s : grid) := s = initial.
Definition final k s := done k s = true.
Definition generated := annotate (fun p => p) program (fun _ => done).

Lemma goal : represents done final.
Proof. intros k s. reflexivity. Qed.

Example checked : verifies start generated [] final.
Proof.
  apply (proj1 (complete _ (fun p s => eq_refl) start program final done goal)).
  intros s ->. apply (wp_exact _ _ _ goal). reflexivity.
Qed.

Definition inner_inv : @annotation grid :=
  match generated with
  | Loop _ _ _ (Sequence _ (Sequence (Loop _ _ inv _) _)) => inv
  | _ => fun _ _ _ => false
  end.

Example saved_outer :
  inner_inv [2] 2 ((true,true),(true,false)) = true /\
  inner_inv [1] 2 ((true,true),(true,false)) = false.
Proof. split; reflexivity. Qed.

Example not_enough : ~ derives start (Loop 2 outer tt block) final.
Proof.
  intro D. pose proof (sound _ _ _ D initial eq_refl) as V.
  apply (wp_exact _ _ _ goal) in V. discriminate.
Qed.

Example no_decrease :
  ~ derives start (Loop 3 outer tt (Call (fun s => [(Continue,s)]))) final.
Proof.
  intro D. pose proof (sound _ _ _ D initial eq_refl) as V.
  apply (wp_exact _ _ _ goal) in V. discriminate.
Qed.

Definition weak : @code grid (@annotation grid) :=
  match generated with
  | Loop n g _ body => Loop n g (fun _ _ _ => true) body
  | c => c
  end.

Example insufficient : erase weak = program /\ ~ verifies start weak [] final.
Proof.
  split; [reflexivity|]. intros [_ [Z _]]. exact (Z initial eq_refl).
Qed.
End Nested.

Module Guarded.
Record bank := Bank { index : nat; size : nat; byte_value : nat; busy : bool; frame : nat }.

Definition free s := Some (negb (busy s)).
Definition inside s := Some (index s <? size s).
Definition read s :=
  if index s <? size s then Some (byte_value s <? 255) else None.
Definition set s x loan := Bank (index s) (size s) x loan (frame s).
Definition acquire s := if busy s then [] else [(Next,set s (byte_value s) true)].

(* Both continuations of the public operation are possible. A failure
   propagates immediately, so its cleanup cannot be left to the suffix. *)
Definition write (cleanup : bool) s :=
  if busy s then [(Next,set s (S (byte_value s)) true);
                  (Error,set s (byte_value s) (negb cleanup))] else [].
Definition release s := if busy s then [(Return,set s (byte_value s) false)] else [].
Definition decline (s : bank) := [(Error,s)].
Definition action {A} cleanup : @code bank A :=
  Sequence (Call acquire) (Sequence (Call (write cleanup)) (Call release)).
Definition guarded {A} cleanup : @code bank A :=
  Branch inside (Branch read (action cleanup) (Call decline)) (Call decline).

Definition guarantee old k :=
  [free; fun t => Some (frame t =? frame old);
   fun t => match k with
   | Return => Some (byte_value t =? S (byte_value old))
   | Error => Some (byte_value t =? byte_value old)
   | _ => Some false
   end].

Example verified : contract [free] guarantee (@guarded unit true).
Proof.
  change (contract [free] guarantee (erase (@guarded (@annotation bank) true))).
  apply source_contract.
  - intros [i n x [] f]; discriminate.
  - intros [i n x [] f] H; [discriminate|].
    split; [|repeat split]. intros s ->.
    cbv beta iota zeta delta [generate guarded action entry split_guard inside read index size byte_value].
    destruct (i <? n), (x <? 255);
      repeat (cbv beta iota zeta delta [follow ready acquire busy write set release decline In negb] in *;
        match goal with
        | |- _ /\ _ => split
        | |- _ <> [] => discriminate
        | |- forall _ _, _ -> _ => intros k t E
        | H : _ \/ _ |- _ => destruct H
        | H : False |- _ => contradiction
        | H : (_,_) = (_,_) |- _ => inversion H; subst; clear H
        end);
      cbv beta iota zeta delta [clauses guarantee free frame byte_value set busy negb]; now rewrite !Nat.eqb_refl.
Qed.

Definition old := Bank 0 1 7 false 42.
Definition q k t :=
  match clauses (guarantee old k) t with Some true => true | _ => false end.

Example both :
  run (guarded true) old =
    [Some (Return,Bank 0 1 8 false 42); Some (Error,old)].
Proof. reflexivity. Qed.

Example missing_cleanup :
  wp (run (guarded false)) q old = false /\
  In (Some (Error,Bank 0 1 7 true 42)) (run (guarded false) old).
Proof. split; [reflexivity|right; now left]. Qed.

Example swapped :
  let empty := Bank 0 0 7 false 42 in
  clauses [inside;read] empty = Some false /\ clauses [read;inside] empty = None /\
  run (guarded true) empty = [Some (Error,empty)] /\
  run (Branch read (Branch inside (action true) (Call decline)) (Call decline)) empty = [None].
Proof. repeat split; reflexivity. Qed.

Example stale :
  wp (run (guarded true)) q old = true /\
  wp (run (guarded true)) q (Bank 0 1 8 false 42) = false.
Proof. split; reflexivity. Qed.

Example unavailable :
  run (Call release) old = [None] /\ wp (run (Call release)) q old = false.
Proof. split; reflexivity. Qed.
End Guarded.

End Contracts.
