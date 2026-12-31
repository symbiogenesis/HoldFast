(* SPDX-License-Identifier: Apache-2.0 *)
(* [Bounded contract rules](../../docs/assurance/source-theory.md#contract-rules).
   A finite case expression gives one invariant and one natural measure.
   Neither the current fuel nor a choice of future public replies is an input. *)
From Stdlib Require Import List Bool Arith Lia.
Require Import source_contracts source_contracts_manifest source_contracts_locals
  source_contracts_tables.
Import ListNotations Contracts.

Module Rank.
Section Cases.
Context {state : Type}.

(* Try smaller literals first. None denotes a false invariant. *)
Fixpoint measure (p : nat -> @test state) n s : option nat :=
  match n with
  | 0 => if p 0 s then Some 0 else None
  | S j =>
      match measure p j s with
      | Some i => Some i
      | None => if p (S j) s then Some (S j) else None
      end
  end.

Definition within (r : state -> option nat) j s :=
  exists i, r s = Some i /\ i <= j.

Theorem least p n s i :
  measure p n s = Some i <->
  i <= n /\ p i s = true /\ (forall j, j < i -> p j s = false).
Proof.
  induction n as [|n IH] in i |- *.
  - cbn. destruct (p 0 s) eqn:E.
    + split; [intros H; inversion H; subst; repeat split; auto; lia|].
      intros [L _]. f_equal. lia.
    + split; [discriminate|]. intros [L [T _]]. replace i with 0 in T by lia. congruence.
  - cbn [measure]. destruct (measure p n s) as [k|] eqn:E.
    + destruct (proj1 (IH k) eq_refl) as [B [T M]].
      split; [intro H; inversion H; subst; repeat split; auto; lia|].
      intros [L [U V]]. f_equal.
      destruct (Nat.lt_trichotomy k i) as [A|[A|A]]; [rewrite (V k A) in T| |rewrite (M i A) in U]; congruence.
    + assert (F : forall j, j <= n -> p j s = false).
      { intros j J. induction j as [j I] using lt_wf_ind.
        destruct (p j s) eqn:P; [|reflexivity].
        assert (None = Some j) by (apply IH; repeat split; auto; intros; apply I; lia).
        discriminate. }
      split.
      * destruct (p (S n) s) eqn:P; [|discriminate].
        intro H; inversion H; subst. repeat split; auto; intros; apply F; lia.
      * intros [L [T _]]. destruct (le_lt_dec i n) as [B|B].
        -- rewrite (F i B) in T; discriminate.
        -- replace i with (S n) in * by lia. now rewrite T.
Qed.

Lemma accepted p n j s :
  j <= n -> p j s = true -> within (measure p n) j s.
Proof.
  intros J T. induction j as [j IH] using lt_wf_ind.
  destruct (existsb (fun i => p i s) (seq 0 j)) eqn:E.
  - apply existsb_exists in E. destruct E as [i [I P]]. rewrite in_seq in I.
    destruct (IH i ltac:(lia) ltac:(lia) P) as [k [K L]]. exists k; split; [assumption|lia].
  - exists j; split; [apply least|lia]. repeat split; auto.
    intros i L. destruct (p i s) eqn:P; [|reflexivity].
    assert (existsb (fun i => p i s) (seq 0 j) = true).
    { apply existsb_exists. exists i. rewrite in_seq. split; [lia|assumption]. }
    congruence.
Qed.

(* When a head has positive rank S j, the body sees j in the stack
   of saved bounds. Fallthrough and continue must restore rank at most j.
   Break checks the ordinary continuation and other exits propagate. *)
Fixpoint conditions (c : @code state (@annotation state)) h (Q : @post state) : @goals state :=
  match c with
  | Call f => Goals (ready f Q) True
  | Sequence a b =>
      let B := conditions b h Q in
      let A := conditions a h (follow (entry B) Q) in
      Goals (entry A) (obligations A /\ obligations B)
  | Branch g a b =>
      let A := conditions a h Q in
      let B := conditions b h Q in
      Goals (fun s => split_guard g s (entry A s) (entry B s))
        (obligations A /\ obligations B)
  | Loop n g inv body =>
      let r := measure (inv h) n in
      Goals (within r n) (
        (forall s, r s = Some 0 -> g s = Some false /\ Q Next s) /\
        forall j, j < n ->
          let B := conditions body (j::h) (back (within r j) Q) in
          obligations B /\ forall s, r s = Some (S j) -> split_guard g s (entry B s) (Q Next s))
  end.

Definition certified P c h Q :=
  entails P (entry (conditions c h Q)) /\ obligations (conditions c h Q).

Theorem safety c : forall h Q, obligations (conditions c h Q) ->
  forall s, entry (conditions c h Q) s -> safe (run (erase c) s) Q.
Proof.
  induction c as [f|a A b B|g a A b B|n g inv b B]; intros h Q O s H;
    cbn [conditions entry obligations run erase] in *.
  - now apply safe_call.
  - destruct O as [L R]. apply safe_seq.
    eapply safe_mono; [|exact (A h _ L s H)].
    intros [] t T; try exact T. now apply (B h Q R).
  - destruct O as [L R]. apply safe_select. unfold split_guard in *.
    destruct (g s) as [[]|]; [apply (A h Q L)|apply (B h Q R)|]; assumption.
  - destruct O as [Z M]. set (r := measure (inv h) n) in *.
    assert (W : forall m, m <= n -> forall t, within r m t -> safe (iterate m g (run (erase b)) t) Q).
    { induction m as [|m IH]; intros L t [i [E K]].
      - replace i with 0 in E by lia. destruct (Z _ E) as [F T].
        apply safe_zero. unfold split_guard. now rewrite F.
      - apply safe_loop. destruct i as [|j].
        + destruct (Z _ E) as [F T]. unfold split_guard. now rewrite F.
        + destruct (M j ltac:(lia)) as [O V]. specialize (V t E). unfold split_guard in *.
          destruct (g t) as [[]|]; try assumption.
          eapply safe_mono; [|exact (B (j::h) _ O t V)].
          intros [] u U; cbn [back] in *; try exact U.
          all: apply IH; [lia|destruct U as [k [E' K']]; exists k; split; [assumption|lia]].
    }
    apply W; [lia|assumption].
Qed.

(* The original table obligations suffice even though the new rule
   remembers only the selected rank and accepts strictly smaller ranks. *)
Lemma refine c : forall h Q R, (forall k, entails (Q k) (R k)) ->
  obligations (generate c h Q) ->
  obligations (conditions c h R) /\ entails (entry (generate c h Q)) (entry (conditions c h R)).
Proof.
  induction c as [f|a A b B|g a A b B|n g inv b B]; intros h Q R E O;
    cbn [generate conditions entry obligations] in *.
  - split; [exact I|]. intros s [N H]. split; [exact N|]. intros k t K. apply E, H, K.
  - destruct O as [L U]. destruct (B h Q R E U) as [BO BE].
    destruct (A h (follow (entry (generate b h Q)) Q) (follow (entry (conditions b h R)) R)
      ltac:(intros []; cbn [follow]; try apply E; exact BE) L) as [AO AE]. tauto.
  - destruct O as [L U]. destruct (A h Q R E L) as [AO AE]. destruct (B h Q R E U) as [BO BE].
    split; [tauto|]. intros s H. unfold split_guard in *. destruct (g s) as [[]|]; [apply AE|apply BE|]; assumption.
  - destruct O as [Z M]. split; [split|intros s H; now apply accepted].
    + intros s T. apply least in T. specialize (Z s (proj1 (proj2 T))).
      unfold split_guard in Z. destruct (g s) as [[]|]; try contradiction. split; [reflexivity|apply E, Z].
    + intros j L. destruct (M j L) as [O V].
      assert (D : forall k, entails (back (fun s => inv h j s = true) Q k)
                                     (back (within (measure (inv h) n) j) R k)).
      { intros []; cbn [back]; try apply E; intros t H; apply accepted; auto; lia. }
      destruct (B (j::h) _ _ D O) as [BO BE]. split; [exact BO|].
      intros t H. apply least in H. specialize (V t (proj1 (proj2 H))).
      unfold split_guard in *. destruct (g t) as [[]|]; [apply BE|apply E|]; assumption.
Qed.

Theorem annotations P c h Q : verifies P c h Q -> certified P c h Q.
Proof.
  intros [H O]. destruct (refine c h Q Q (fun _ _ x => x) O) as [V E].
  split; [intros t T; apply E, H, T|exact V].
Qed.
End Cases.

Section Finite.
Context (fields : list nat).
Local Abbreviation state := (Locals.store fields).

Definition emit (c : @code state unit) q := Tables.load fields (Tables.output fields c q).

Theorem exact P c Q q (R : represents q Q) :
  valid P c Q <-> certified P (emit c q) [] Q.
Proof.
  split.
  - intro V. apply annotations, (Tables.exact fields P c Q q R), (relative P c Q q R), V.
  - intros [H O] s T. pose proof (safety _ _ _ O s (H s T)) as F.
    unfold emit in F. now rewrite Tables.executable in F.
Qed.

Theorem derived P c Q q (R : represents q Q) :
  derives P c Q <->
  erase (emit c q) = c /\ certified P (emit c q) [] Q.
Proof. rewrite <- (relative P c Q q R), (exact P c Q q R). split; [|tauto]. split; [apply Tables.executable|assumption]. Qed.

Definition package pre after c :=
  (forall s : state, clauses pre s <> None) /\
  forall s, clauses pre s = Some true ->
    certified (fun t => t = s) (emit c (Manifest.target after s)) [] (Manifest.promised after s).

Theorem correspondence pre after c :
  contract pre after c <-> package pre after c.
Proof.
  split; intros [D A]; split; [assumption| |assumption|]; intros s H.
  - apply (exact _ _ _ _ (Manifest.reflects after s)). intros t ->. now apply A.
  - exact (proj2 (exact _ _ _ _ (Manifest.reflects after s)) (A s H) s eq_refl).
Qed.

Theorem checked pre after c supplied :
  Locals.review fields pre after c supplied = true <->
  supplied = Manifest.manifest pre after (Locals.stores fields) c /\ package pre after c.
Proof.
  unfold Locals.review. rewrite (Manifest.exact _ _ _ _ (Locals.exhaustive fields)), correspondence.
  reflexivity.
Qed.
End Finite.
End Rank.
