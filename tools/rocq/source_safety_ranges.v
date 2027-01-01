(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool Lia.
Require Import sync_core source_safety_resources source_safety source_safety_chain.
Import ListNotations SyncCore SourceResources SourceSafety.

(* [Loans and control flow](../../docs/language/core-design.md#loans-and-control-flow).
   A footprint names one core location per cell. The newest request is at
   the head. Only the public entry and pairs of requests enter the policy. *)
Module RangeLoans.

Definition origin d p :=
  lookup_owner (d_owners d) p = Some OwnerOwned \/
  (lookup_owner (d_owners d) p = Some OwnerSuspended /\
   exists y, In y (d_loans d) /\ ln_parent y = p).

Definition separate x y :=
  ln_id x <> ln_id y /\ ln_duty x <> ln_duty y /\
  (ln_parent x = ln_parent y -> ln_shared x = true /\ ln_shared y = true).

Definition eligible d x :=
  ln_active x = true /\ ln_local x = true /\ origin d (ln_parent x) /\
  forall y, In y (d_loans d) -> separate x y.

Fixpoint independent (xs : list LoanEntry) : Prop :=
  match xs with
  | [] => True
  | x :: rest => (forall y, In y rest -> separate x y) /\ independent rest
  end.

Definition admitted d xs := Forall (eligible d) xs /\ independent xs.

Fixpoint held d xs :=
  match xs with [] => d | x :: rest => add_loan_entry x (held d rest) end.

Fixpoint acquire_all xs :=
  match xs with [] => CNoop | x :: rest => CSeq (acquire_all rest) (CAcquireLoan x) end.

Fixpoint release_all xs :=
  match xs with [] => CNoop | x :: rest => CSeq (CCloseLoan (ln_id x)) (release_all rest) end.

Lemma shared d p : resources d ->
  has_only_shared_loans_for p (d_loans d) = true <->
  (exists y, In y (d_loans d) /\ ln_parent y = p) /\
  (forall y, In y (d_loans d) -> ln_parent y = p -> ln_shared y = true).
Proof.
  intro ok. unfold has_only_shared_loans_for, has_active_loan_for.
  rewrite andb_true_iff, existsb_exists, forallb_forall.
  split.
  - intros [[y [member same]] all].
    rewrite andb_true_iff, Nat.eqb_eq in same. split; [exists y; now split; [|apply same]|].
    intros x part eq. specialize (all x part).
    destruct (proj1 (Forall_forall _ _) (live _ ok) _ part) as [active _].
    now rewrite active, eq, Nat.eqb_refl in all.
  - intros [[y [member eq]] all]. split.
    + exists y. split; [assumption|]. rewrite andb_true_iff, Nat.eqb_eq.
      exact (conj (proj1 (proj1 (Forall_forall _ _) (live _ ok) _ member)) eq).
    + intros x part. destruct (Nat.eqb_spec (ln_parent x) p) as [same|].
      * now rewrite (all _ part same), orb_true_r.
      * now rewrite andb_false_r.
Qed.

Lemma none_owned d p : resources d -> lookup_owner (d_owners d) p = Some OwnerOwned ->
  forall y, In y (d_loans d) -> ln_parent y <> p.
Proof.
  intros ok owned y member eq. pose proof (suspended _ ok _ member). congruence.
Qed.

Lemma fresh_duty d token : resources d ->
  existsb (Nat.eqb token) (d_duties d) = false <->
  forall y, In y (d_loans d) -> token <> ln_duty y.
Proof.
  intro ok. rewrite <- not_true_iff_false, existsb_exists.
  split.
  - intros unused y member eq. apply unused. exists (ln_duty y).
    split; [eapply Permutation_in; [exact (exact_duties _ ok)|now apply in_map]|now apply Nat.eqb_eq].
  - intros unused [k [member eq]]. apply Nat.eqb_eq in eq.
    pose proof (Permutation_in k (Permutation_sym (exact_duties _ ok)) member) as present.
    apply in_map_iff in present as [y [same part]]. apply (unused y part). congruence.
Qed.

Lemma single d x : resources d -> can_acquire x d = true <-> eligible d x.
Proof.
  intro ok. unfold can_acquire, eligible, separate, origin.
  rewrite !andb_true_iff, !negb_true_iff, (fresh_duty _ _ ok).
  assert (fresh : existsb (fun y => ln_id x =? ln_id y) (d_loans d) = false <->
    forall y, In y (d_loans d) -> ln_id x <> ln_id y).
  { rewrite <- not_true_iff_false, existsb_exists.
    split; [intros unused y part eq; apply unused; exists y; now split; [|apply Nat.eqb_eq]|].
    intros unused [y [part eq]]. now apply (unused _ part), Nat.eqb_eq. }
  rewrite fresh.
  destruct (lookup_owner (d_owners d) (ln_parent x)) as [[| |]|] eqn:owner.
  - split.
    + intros [[[[active local] ids] keys] _].
      do 2 (split; [assumption|]). split; [now left|].
      intros y part. split; [now apply ids|]. split; [now apply keys|].
      intro eq. now destruct (none_owned _ _ ok owner y part (eq_sym eq)).
    + intros [active [local [_ all]]]. repeat split; try assumption; intros y part; apply (all y part).
  - rewrite andb_true_iff, (shared _ _ ok). split.
    + intros [[[[active local] ids] keys] [mode [some all]]].
      do 2 (split; [assumption|]). split; [right; now split|].
      intros y part. split; [now apply ids|]. split; [now apply keys|].
      intro eq. split; [assumption|now apply all].
    + intros [active [local [[bad|[_ [y [part same]]]] all]]]; [discriminate|].
      repeat split; try assumption.
      * intros z member. apply (all z member).
      * intros z member. apply (all z member).
      * exact (proj1 (proj2 (proj2 (all y part)) (eq_sym same))).
      * now exists y.
      * intros z member eq. exact (proj2 (proj2 (proj2 (all z member)) (eq_sym eq))).
  - intuition discriminate.
  - intuition discriminate.
Qed.

Lemma inventory d xs :
  d_loans (held d xs) = xs ++ d_loans d /\
  d_duties (held d xs) = map ln_duty xs ++ d_duties d /\
  d_init (held d xs) = d_init d.
Proof.
  induction xs as [|x rest [loans [keys init]]]; [now repeat split|].
  cbn [held add_loan_entry d_loans d_duties d_init app map]. now rewrite loans, keys, init.
Qed.

Lemma outside d xs p : (forall x, In x xs -> ln_parent x <> p) ->
  lookup_owner (d_owners (held d xs)) p = lookup_owner (d_owners d) p.
Proof.
  induction xs as [|x rest ih]; [reflexivity|]. intro away.
  cbn [held add_loan_entry d_owners]. rewrite other_owner.
  - apply ih. intros y part. apply away. now right.
  - intro eq. apply (away x (or_introl eq_refl)). now symmetry.
Qed.

Lemma origins d xs p : admitted d xs -> resources (held d xs) ->
  (origin (held d xs) p <-> origin d p).
Proof.
  intros [good _] ok. destruct (in_dec Nat.eq_dec p (map ln_parent xs)) as [hit|miss].
  - apply in_map_iff in hit as [x [<- part]].
    destruct (proj1 (Forall_forall _ _) good x part) as [_ [_ [o _]]].
    assert (there : In x (d_loans (held d xs))).
    { rewrite (proj1 (inventory _ _)). apply in_or_app. now left. }
    split; [now intros|]. intros _. right. split; [now apply suspended|now exists x].
  - assert (away : forall x, In x xs -> ln_parent x <> p).
    { intros x part eq. apply miss. rewrite <- eq. now apply in_map. }
    unfold origin. rewrite (outside _ _ _ away), (proj1 (inventory _ _)).
    split; intros [own|[own [x [member eq]]]]; try now left.
    + right. split; [assumption|]. apply in_app_or in member as [bad|part].
      * now destruct (away _ bad eq).
      * now exists x.
    + right. split; [assumption|]. exists x. split; [apply in_or_app; now right|assumption].
Qed.

Lemma tail d x xs : admitted d (x::xs) -> admitted d xs.
Proof.
  unfold admitted. rewrite Forall_cons_iff. cbn [independent]. tauto.
Qed.

Lemma extend d x xs : admitted d xs -> resources (held d xs) ->
  (admitted d (x::xs) <-> can_acquire x (held d xs) = true).
Proof.
  intros older ok. rewrite (single _ _ ok). unfold eligible at 1.
  rewrite (origins _ _ _ older ok), (proj1 (inventory _ _)).
  split.
  - intros [all [pairs _]]. inversion all as [|? ? [active [local [parent apart]]] _]; subst.
    do 3 (split; [assumption|]). intros y part. apply in_app_or in part as [a|b]; auto.
  - intros [active [local [parent apart]]]. destruct older as [good pairs]. split.
    + constructor; [|assumption]. unfold eligible. do 3 (split; [assumption|]).
      intros y part. apply apart, in_or_app. now right.
    + split; [|assumption]. intros y part. apply apart, in_or_app. now left.
Qed.

Lemma valid d xs : resources d -> admitted d xs -> resources (held d xs).
Proof.
  intro ok. induction xs as [|x rest ih]; [now intros|].
  intro all. pose proof (tail _ _ _ all) as older. specialize (ih older).
  apply acquire; [assumption|now apply (extend d x rest older ih)].
Qed.

(* An invalid batch has no successful execution. This is a static
   admission decision. No untyped prefix is executed to test it. *)
Theorem exact_batch sig st d xs : resources d ->
  (admitted d xs /\
    eval_cmd sig st d (acquire_all xs) = Some (VUnit,ExitNormal,st,held d xs,eff_empty)) \/
  (~ admitted d xs /\ eval_cmd sig st d (acquire_all xs) = None).
Proof.
  intro ok. induction xs as [|x rest [[older done]|[bad failed]]].
  - left. split; [now split; constructor|reflexivity].
  - cbn [acquire_all eval_cmd]. rewrite done.
    pose proof (extend d x rest older (valid _ _ ok older)) as accept.
    destruct (can_acquire x (held d rest)); [left|right]; split; try reflexivity;
      intuition discriminate.
  - right. split; [intro all; exact (bad (tail _ _ _ all))|].
    cbn [acquire_all eval_cmd]. now rewrite failed.
Qed.

Lemma close_head d x : resources d -> can_acquire x d = true ->
  close_loan_in_delta (ln_id x) (add_loan_entry x d) = Some d.
Proof.
  intros ok allowed. apply (single _ _ ok) in allowed.
  destruct allowed as [active [_ [parent _]]].
  unfold close_loan_in_delta, add_loan_entry.
  cbn [close_single_loan d_loans d_duties d_init d_owners remove_one_nat].
  rewrite !Nat.eqb_refl, active. cbn [andb remove_one_nat]. rewrite Nat.eqb_refl.
  destruct parent as [owned|[lent [y [member eq]]]].
  - assert (free : has_active_loan_for (ln_parent x) (d_loans d) = false).
    { rewrite <- not_true_iff_false. unfold has_active_loan_for. rewrite existsb_exists.
      intros [y [member eq]]. rewrite andb_true_iff, Nat.eqb_eq in eq.
      exact (none_owned _ _ ok owned _ member (proj2 eq)). }
    rewrite free, SharedChain.replace_owner, (SharedChain.current_owner _ _ _ owned).
    now destruct d.
  - assert (busy : has_active_loan_for (ln_parent x) (d_loans d) = true).
    { apply existsb_exists. exists y. split; [assumption|]. rewrite andb_true_iff, Nat.eqb_eq.
      exact (conj (proj1 (proj1 (Forall_forall _ _) (live _ ok) _ member)) eq). }
    rewrite busy, (SharedChain.current_owner _ _ _ lent). now destruct d.
Qed.

Definition restored d : ExitPred := fun ex after => ex = ExitNormal /\ after = d.

Theorem typing sig gam d xs : resources d -> admitted d xs ->
  CmdJudg sig gam d (acquire_all xs) TyUnit (restored (held d xs)) eff_empty /\
  CmdJudg sig gam (held d xs) (release_all xs) TyUnit (restored d) eff_empty.
Proof.
  intro ok. induction xs as [|x rest ih]; intro all.
  - split; apply CJ_Noop; now split.
  - pose proof (tail _ _ _ all) as older. destruct (ih older) as [start finish].
    pose proof (valid _ _ ok older) as rep.
    apply (extend _ _ _ older rep) in all.
    split; eapply CJ_Seq with (A1 := TyUnit) (Q1 := restored (held d rest))
      (E1 := eff_empty) (E2 := eff_empty).
    + assumption.
    + intros D [_ ->]. apply CJ_AcquireLoan; [assumption|now split].
    + intros ex D ne [eq _]. contradiction.
    + eapply CJ_CloseLoan; [exact (close_head _ _ rep all)|now split].
    + now intros D [_ ->].
    + intros ex D ne [eq _]. contradiction.
Qed.

Theorem release sig st d xs : resources d -> admitted d xs ->
  eval_cmd sig st (held d xs) (release_all xs) = Some (VUnit,ExitNormal,st,d,eff_empty).
Proof.
  intro ok. induction xs as [|x rest ih]; [reflexivity|].
  intro all. pose proof (tail _ _ _ all) as older. pose proof (valid _ _ ok older) as rep.
  apply (extend _ _ _ older rep) in all.
  cbn [release_all eval_cmd held]. now rewrite (close_head _ _ rep all), (ih older).
Qed.

(* Each interval gets consecutive identities and duties. Empty intervals
   have no cells and reserve no tokens. *)
Definition cell p id token mode i := mkLoan (id+i) (p+i) mode true true (token+i).
Definition span p n id token mode := map (cell p id token mode) (seq 0 n).

Lemma member p n id token mode x :
  In x (span p n id token mode) <-> exists i, i < n /\ x = cell p id token mode i.
Proof.
  unfold span. rewrite in_map_iff. split.
  - intros [i [<- part]]. rewrite in_seq in part. exists i. split; [lia|reflexivity].
  - intros [i [bound ->]]. exists i. split; [reflexivity|apply in_seq; lia].
Qed.

Lemma apart p n id token mode : independent (span p n id token mode).
Proof.
  unfold span. generalize 0 as start. induction n as [|n ih]; intro start; [exact I|].
  cbn [seq map independent]. split; [|apply ih].
  intros y part. apply in_map_iff in part as [i [<- part]]. apply in_seq in part.
  unfold separate. cbn [cell ln_id ln_parent ln_duty]. repeat split; lia.
Qed.

Lemma combine xs ys :
  independent (xs ++ ys) <-> independent xs /\ independent ys /\
    (forall x y, In x xs -> In y ys -> separate x y).
Proof.
  induction xs as [|x rest ih]; cbn [app independent].
  - intuition easy.
  - rewrite ih. split.
    + intros [one [older [right cross]]].
      split; [split; [intros y part; apply one, in_or_app; now left|assumption]|].
      split; [assumption|]. intros a b [<-|part] there.
      * apply one, in_or_app. now right.
      * now apply cross.
    + intros [[one older] [right cross]]. split.
      * intros y part. apply in_app_or in part as [here|there].
        -- now apply one.
        -- apply cross; [now left|assumption].
      * split; [assumption|]. split; [assumption|]. intros a b part there.
        apply cross; [now right|assumption].
Qed.

Theorem overlap d p n q m id token a b :
  let x := span p n id token a in
  let y := span q m (id+n) (token+n) b in
  admitted d (y ++ x) <->
  Forall (eligible d) x /\ Forall (eligible d) y /\
    (n = 0 \/ m = 0 \/ p+n <= q \/ q+m <= p \/ (a = true /\ b = true)).
Proof.
  intros x y. unfold admitted. rewrite Forall_app, combine. split.
  - intros [[second first] [_ [_ cross]]]. split; [assumption|]. split; [assumption|].
    destruct (Nat.eq_dec n 0), (Nat.eq_dec m 0), (Nat.le_decidable (p+n) q), (Nat.le_decidable (q+m) p);
      try solve [lia].
    assert (i : In (cell p id token a (Nat.max p q - p)) x).
    { apply member. eexists. split; [|reflexivity]. lia. }
    assert (j : In (cell q (id+n) (token+n) b (Nat.max p q - q)) y).
    { apply member. eexists. split; [|reflexivity]. lia. }
    destruct (proj2 (proj2 (cross _ _ j i)) ltac:(cbn [cell ln_parent]; lia)) as [right left].
    right. right. right. right. now split.
  - intros [first [second allowed]]. split; [now split|].
    split; [apply apart|]. split; [apply apart|].
    intros u v here there. apply member in here as [i [bound ->]].
    apply member in there as [j [limit ->]]. unfold separate.
    cbn [cell ln_id ln_parent ln_duty ln_shared]. split; [lia|]. split; [lia|].
    intros same. destruct allowed as [|[|[|[|modes]]]]; [lia|lia|lia|lia|now destruct modes].
Qed.

End RangeLoans.
