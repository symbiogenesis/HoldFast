(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool Lia.
Require Import sync_core source_safety_resources source_safety source_safety_steps
  source_safety_calls source_safety_execution source_safety_ranges.
Import ListNotations SyncCore SourceResources SourceSafety SourceSteps SourceCalls SourceExecution.

(* A public postcondition alone cannot prevent temporary release and
   reacquisition inside a provider. Check closes and transfers on every
   branch, including in private callees. Primitive signature effects must
   also respect the protected location. *)
Module LoanFrame.

Definition untouched x e :=
  ~ In (ln_parent x) (eff_writes e) /\
  (ln_shared x = false -> ~ In (ln_parent x) (eff_reads e)).

Fixpoint protects sig x c : Prop :=
  match c with
  | CCloseLoan id | CReturnLoan id => ln_id x <> id
  | CCall op _ => forall k e, lookup_sig_op (sig_ops sig) op = Some (k,e) -> untouched x e
  | CSeq a b | CIf _ a b => protects sig x a /\ protects sig x b
  | _ => True
  end.

Definition paid x d :=
  ~ In (ln_id x) (map ln_id (d_loans d)) /\ ~ In (ln_duty x) (d_duties d).

Definition settles x ex d :=
  match ex with
  | ExitNormal => In x (d_loans d)
  | _ => if ln_local x then paid x d else In x (d_loans d)
  end.

Lemma same_key {A : Type} (f : A -> nat) xs :
  NoDup (map f xs) -> forall x y, In x xs -> In y xs -> f x = f y -> x = y.
Proof.
  induction xs as [|z rest ih]; [easy|].
  intro distinct. inversion distinct as [|? ? fresh more]; subst.
  intros x y [<-|a] [<-|b] eq; [reflexivity| | |now apply ih].
  - exfalso. apply fresh. rewrite eq. now apply in_map.
  - exfalso. apply fresh. rewrite <- eq. now apply in_map.
Qed.

(* An abrupt exit retains the identity and token of each old nonlocal
   loan. The only local token that can survive is explicitly returned. *)
Definition retained d out (escape : loan_id -> Prop) :=
  (forall x, In x (d_loans d) -> ln_local x = false -> In x (d_loans out)) /\
  (forall y, In y (d_loans out) -> exists x, In x (d_loans d) /\
    ln_id x = ln_id y /\ ln_duty x = ln_duty y /\
    (ln_local x = false \/ escape (ln_id x))).

Lemma settle d out escape x :
  resources d -> resources out -> retained d out escape ->
  In x (d_loans d) -> ~ escape (ln_id x) ->
  if ln_local x then paid x out else In x (d_loans out).
Proof.
  intros ok valid [kept before] member never.
  destruct (ln_local x) eqn:local; [|now apply kept].
  assert (different : forall y, In y (d_loans out) ->
    ln_id y <> ln_id x /\ ln_duty y <> ln_duty x).
  { intros y part. destruct (before _ part) as [z [old [id [key mode]]]].
    assert (ne : z <> x) by (intros ->; intuition congruence).
    split; intro eq; apply ne.
    - eapply same_key; [exact (unique_loans _ ok)|exact old|exact member|congruence].
    - eapply same_key; [|exact old|exact member|].
      + exact (Permutation_NoDup (Permutation_sym (exact_duties _ ok)) (unique_duties _ ok)).
      + congruence. }
  split.
  - rewrite in_map_iff. intros [y [eq part]]. exact (proj1 (different _ part) eq).
  - intro issue. pose proof (Permutation_in _ (Permutation_sym (exact_duties _ valid)) issue) as found.
    apply in_map_iff in found as [y [eq part]]. exact (proj2 (different _ part) eq).
Qed.

Lemma cleanup ex d out : resources d -> close_non_escaping_loans ex d = Some out ->
  forall x, In x (d_loans out) <-> In x (d_loans d) /\ ln_local x = false.
Proof.
  intro ok. unfold close_non_escaping_loans. destruct (consume_duties_once _ _); [|discriminate].
  injection 1 as <-. intro x. cbn [d_loans].
  destruct ex; rewrite filter_In; split.
  all: first
    [intros [member test]; rewrite !andb_true_iff, negb_true_iff in test; tauto
    |intros [member local]; destruct (proj1 (Forall_forall _ _) (live _ ok) _ member) as [active mode];
     rewrite !andb_true_iff, negb_true_iff; intuition congruence].
Qed.

Lemma abort ex d out x : resources d -> close_non_escaping_loans ex d = Some out ->
  In x (d_loans d) ->
  if ln_local x then paid x out else In x (d_loans out).
Proof.
  intros ok done member. pose proof (cleanup _ _ _ ok done) as exacts.
  apply (settle d out (fun _ => False) x ok (proj1 (finish _ _ _ ok done))); [|assumption|easy].
  split.
  - intros y part local. apply exacts. now split.
  - intros y part. apply exacts in part. exists y. tauto.
Qed.

Lemma transfer id p d out x : resources d -> transfer_shared_loan id d = Some (p,out) ->
  In x (d_loans d) -> ln_id x <> id ->
  if ln_local x then paid x out else In x (d_loans out).
Proof.
  intros ok done member other.
  refine (settle d out (fun k => k = id) x ok (proj1 (handoff _ _ _ _ ok done)) _ member other).
  unfold transfer_shared_loan in done.
  destruct (close_single_loan id (d_loans d)) as [[ln rest]|] eqn:found; [|discriminate].
  destruct (ln_local ln && ln_shared ln) eqn:mode; [|discriminate].
  destruct (remove_one_nat _ _) as [duties|] eqn:key; [|discriminate].
  destruct (pick _ _ _ _ found) as [same perm].
  assert (valid : resources (mkDelta (d_init d) (d_owners d) rest duties)).
  { apply (drop d [ln] _ _ _ ok perm (pop_token _ _ _ key)).
    intros y part. exact (proj1 (parent _ [ln] _ _ ok perm part)). }
  destruct (close_non_escaping_loans _ _) as [clean|] eqn:clear; [|discriminate].
  destruct (close_single_loan id (d_loans clean)); [discriminate|].
  destruct (existsb _ _); [discriminate|]. injection done as <- <-.
  pose proof (cleanup _ _ _ valid clear) as kept. cbn [d_loans] in kept.
  split.
  - intros y part local. right. apply kept. split; [|assumption].
    destruct (Permutation_in _ perm part) as [<-|here]; [|assumption].
    now rewrite local in mode.
  - intros y [<-|part].
    + exists ln. split; [eapply Permutation_in; [symmetry; exact perm|now left]|].
      cbn. tauto.
    + apply kept in part as [there local]. exists y. split.
      * eapply Permutation_in; [symmetry; exact perm|now right].
      * tauto.
Qed.

Lemma close_other x id d out : ln_id x <> id -> In x (d_loans d) ->
  close_loan_in_delta id d = Some out -> In x (d_loans out).
Proof.
  intros ne part. unfold close_loan_in_delta.
  destruct (close_single_loan _ _) as [[ln rest]|] eqn:found; [|discriminate].
  destruct (remove_one_nat _ _); [|discriminate]. injection 1 as <-.
  destruct (pick _ _ _ _ found) as [same perm].
  destruct (Permutation_in _ perm part) as [<-|]; [contradiction|assumption].
Qed.

Lemma read_view x v d p : resources d -> In x (d_loans d) ->
  returned_view_parent v d = Some p -> ln_shared x = false -> ln_parent x <> p.
Proof.
  intros ok part. destruct v; try discriminate. unfold returned_view_parent.
  destruct (close_single_loan _ _) as [[ln rest]|] eqn:found; [|discriminate].
  destruct (_ && _) eqn:readable; [|discriminate]. injection 1 as <-.
  rewrite !andb_true_iff, Nat.eqb_eq in readable.
  assert (here : In ln (d_loans d)).
  { eapply Permutation_in; [symmetry; exact (proj2 (pick _ _ _ _ found))|now left]. }
  intros exclusive same.
  destruct (Nat.eq_dec (ln_id x) (ln_id ln)) as [eq|ne].
  - pose proof (same_key _ _ (unique_loans _ ok) _ _ part here eq). intuition congruence.
  - pose proof (compatible _ ok _ _ part here ne ltac:(intuition congruence)). congruence.
Qed.

Lemma silent x : untouched x eff_empty.
Proof. now split. Qed.

Lemma combine x a b : untouched x a -> untouched x b -> untouched x (eff_union a b).
Proof.
  intros [left reads] [right more]. split.
  - intro bad. now apply in_app_or in bad as [|].
  - intros mode bad. apply in_app_or in bad as [|]; [now apply reads|now apply more].
Qed.

Definition outcome x st ex out after actual :=
  represented out after /\ settles x ex after /\ untouched x actual /\
  store_get (ln_parent x) out = store_get (ln_parent x) st.

Lemma end_scope x st ex d after :
  ex <> ExitNormal -> represented st d -> In x (d_loans d) ->
  close_non_escaping_loans ex d = Some after -> outcome x st ex st after eff_empty.
Proof.
  intros abrupt rep member done.
  destruct (finish _ _ _ (proj2 rep) done) as [ok [init _]].
  split; [eapply reindex; eassumption|]. split; [|now split; [apply silent|]].
  pose proof (abort _ _ _ _ (proj2 rep) done member) as clean.
  destruct ex; [contradiction|exact clean..].
Qed.

Lemma last sig x st d c v ex out after actual :
  primitive c -> eval_cmd sig st d c = Some (v,ex,out,after,actual) ->
  protects sig x c -> represented st d -> In x (d_loans d) -> outcome x st ex out after actual.
Proof.
  intros atom run guard rep member. pose proof (proj2 rep) as ok.
  destruct c; try contradiction; cbn [eval_cmd] in run; cbn [protects] in guard;
    try solve [injection run as <- <- <- <- <-; split; [assumption|];
      split; [exact member|now split; [apply silent|]]];
    try solve [destruct (close_non_escaping_loans _ _) eqn:done; [|discriminate];
      injection run as <- <- <- <- <-; eapply end_scope; [discriminate|exact rep|exact member|exact done]].
  - destruct (transfer_shared_loan _ _) as [[p D]|] eqn:moved; [|discriminate].
    injection run as <- <- <- <- <-.
    destruct (handoff _ _ _ _ ok moved) as [valid [init _]].
    split; [eapply reindex; eassumption|]. split; [exact (transfer _ _ _ _ _ ok moved member guard)|].
    now split; [apply silent|].
  - destruct (lookup_owner _ _) as [[| |]|] eqn:owns; try discriminate.
    destruct v0; try discriminate. injection run as <- <- <- <- <-.
    pose proof (RangeLoans.none_owned _ _ ok owns _ member) as ne.
    split; [now apply write|]. split; [exact member|].
    split; [unfold untouched; cbn; intuition congruence|now apply store_get_set_neq].
  - assert (away : ln_shared x = false -> ln_parent x <> l).
    { intros mode eq. subst l. pose proof (proj2 (blocked sig st d x 0 rep member) mode).
      cbn [eval_cmd] in H. congruence. }
    destruct (owner_can_read _ _); [|discriminate].
    destruct (lookup_init _ _) as [[|]|]; try discriminate.
    destruct (store_get _ _); [|discriminate]. injection run as <- <- <- <- <-.
    split; [assumption|]. split; [exact member|]. split; [|reflexivity].
    unfold untouched. cbn. intuition congruence.
  - destruct (returned_view_parent _ _) as [p|] eqn:read; [|discriminate].
    destruct (lookup_init _ _) as [[|]|]; try discriminate.
    destruct (store_get _ _); [|discriminate]. injection run as <- <- <- <- <-.
    pose proof (read_view _ _ _ _ ok member read).
    split; [assumption|]. split; [exact member|]. split; [|reflexivity].
    unfold untouched. cbn. intuition congruence.
  - destruct (can_acquire _ _) eqn:allowed; [|discriminate]. injection run as <- <- <- <- <-.
    split; [split; [exact (proj1 rep)|now apply acquire]|]. split; [now right|now split; [apply silent|]].
  - destruct (close_loan_in_delta _ _) eqn:done; [|discriminate]. injection run as <- <- <- <- <-.
    destruct (close _ _ _ ok done) as [valid init].
    split; [eapply reindex; eassumption|]. split; [exact (close_other _ _ _ _ guard member done)|].
    now split; [apply silent|].
  - destruct (lookup_sig_op _ _) as [[k e]|] eqn:action; [|discriminate].
    injection run as <- <- <- <- <-. split; [assumption|]. split; [exact member|].
    split; [exact (guard _ _ eq_refl)|reflexivity].
Qed.

Lemma finish_safe sig x st d c v ex out after actual :
  finished sig st d c v ex out after actual -> protects sig x c ->
  represented st d -> In x (d_loans d) -> outcome x st ex out after actual.
Proof.
  induction 1; [eapply last; eassumption|].
  intros [first_ok _]. now apply IHfinished.
Qed.

Lemma one_step sig x st d c mid D next cost :
  step sig st d c mid D next cost -> protects sig x c ->
  represented st d -> In x (d_loans d) ->
  protects sig x next /\ outcome x st ExitNormal mid D cost.
Proof.
  induction 1; intros [left right] rep part.
  - split; [now destruct b|]. split; [assumption|]. split; [exact part|now split; [apply silent|]].
  - destruct (IHstep left rep part) as [safe result]. now split; [split|].
  - split; [assumption|]. exact (finish_safe _ _ _ _ _ _ _ _ _ _ H left rep part).
Qed.

Theorem every_prefix sig x st d c mid D next trace :
  prefix sig st d c mid D next trace -> protects sig x c ->
  represented st d -> In x (d_loans d) ->
  protects sig x next /\ outcome x st ExitNormal mid D trace.
Proof.
  induction 1; intros safe rep part.
  - split; [assumption|]. split; [assumption|]. split; [exact part|now split; [apply silent|]].
  - destruct (one_step _ _ _ _ _ _ _ _ _ H safe rep part) as [guard [valid [more [events same]]]].
    destruct (IHprefix guard valid more) as [still [ok [live [tail final]]]].
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [now apply combine|congruence].
Qed.

Theorem exit sig x st d c v ex out after actual :
  protects sig x c -> represented st d -> In x (d_loans d) ->
  eval_cmd sig st d c = Some (v,ex,out,after,actual) -> outcome x st ex out after actual.
Proof.
  revert st d v ex out after actual.
  induction c; intros st d w kind s delta cost guard rep part run;
    try solve [refine (last _ _ _ _ _ _ _ _ _ _ _ run guard rep part); exact I].
  - destruct guard as [left right]. cbn [eval_cmd] in run.
    destruct (eval_cmd sig st d c1) as [[[[[a ex] mid] D] e]|] eqn:begin; [|discriminate].
    pose proof (IHc1 _ _ _ _ _ _ _ left rep part begin) as prior.
    destruct ex; try (injection run as <- <- <- <- <-; exact prior).
    destruct prior as [valid [more [events same]]].
    destruct (eval_cmd sig mid D c2) as [[[[[b ex] out] after] f]|] eqn:rest; [|discriminate].
    injection run as <- <- <- <- <-.
    destruct (IHc2 _ _ _ _ _ _ _ right valid more rest) as [ok [live [tail final]]].
    split; [assumption|]. split; [assumption|]. split; [now apply combine|congruence].
  - destruct guard as [left right]. destruct cond; [eapply IHc1|eapply IHc2]; eassumption.
Qed.

Lemma erased sig x c : protects sig x c -> protects sig x (erase c).
Proof.
  assert (drop : forall cmd, protects sig x cmd -> protects sig x (discard cmd)).
  { induction cmd; cbn; intuition. }
  assert (trimmed : forall cmd, protects sig x cmd -> protects sig x (trim cmd)).
  { induction cmd; cbn; intuition. }
  assert (ghost : forall cmd, protects sig x cmd -> protects sig x (erase_proofs cmd)).
  { induction cmd; cbn; try tauto.
    - intros [left right]. specialize (IHcmd1 left). specialize (IHcmd2 right).
      destruct (erase_proofs cmd1); cbn in *; tauto. }
  intro guard. now apply ghost, trimmed.
Qed.

Fixpoint guards sig x p : Prop :=
  match p with
  | Block c => protects sig x c
  | Invoke op _ => protects sig x (CCall op AuthEffect)
  | Then a b | Choose _ a b => guards sig x a /\ guards sig x b
  end.

Lemma unfolded sig x resolve :
  (forall op n c, guards sig x (Invoke op n) ->
    resolve op n = Some c -> protects sig x c) ->
  forall p c, guards sig x p -> inline resolve p = Some c -> protects sig x c.
Proof.
  intros invoke p. induction p; intros c safe built; cbn [inline] in built.
  - now injection built as <-.
  - eapply invoke; eassumption.
  - destruct (inline _ p1) as [left|]; [|discriminate].
    destruct (inline _ p2) as [right|]; [|discriminate].
    injection built as <-. destruct safe. split; [now apply IHp1|now apply IHp2].
  - destruct (inline _ p1) as [left|]; [|discriminate].
    destruct (inline _ p2) as [right|]; [|discriminate].
    injection built as <-. destruct safe. split; [now apply IHp1|now apply IHp2].
Qed.

Definition protected sig x (impl : providers) :=
  forall op n, guards sig x (impl op n).

Lemma expanded sig x impl fuel :
  protected sig x impl ->
  forall p c, guards sig x p -> expand impl fuel p = Some c -> protects sig x c.
Proof.
  intro safe. induction fuel as [|fuel ih]; apply unfolded; intros op n c action built;
    [discriminate|].
  cbn [unfold_call] in built.
  destruct (inline _ (impl op n)) as [body|] eqn:done; [|discriminate].
  injection built as <-. split; [assumption|]. exact (ih _ _ (safe op n) done).
Qed.

(* Erasing an unused result can change the set of residual commands.
   Recover the exact suffix of a trace directly from execution. *)
Lemma failure sig st d c mid D next cost :
  step sig st d c mid D next cost ->
  eval_cmd sig mid D next = None -> eval_cmd sig st d c = None.
Proof.
  induction 1; cbn [eval_cmd].
  - now destruct b.
  - destruct (eval_cmd sig st' d' next) as [[[[[v ex] s] delta] events]|] eqn:run.
    + rewrite (replay_step _ _ _ _ _ _ _ _ H _ _ _ _ _ run). destruct ex; try discriminate.
      destruct (eval_cmd sig s delta rest) as [[[[[w k] a] b] f]|]; congruence.
    + now rewrite (IHstep eq_refl).
  - intros failed. now rewrite (final _ _ _ _ _ _ _ _ _ H), failed.
Qed.

Lemma suffix sig st d c mid D next cost v ex out after actual :
  prefix sig st d c mid D next cost ->
  eval_cmd sig st d c = Some (v,ex,out,after,actual) ->
  exists remaining, eval_cmd sig mid D next = Some (v,ex,out,after,remaining) /\
    actual = eff_union cost remaining.
Proof.
  intros path run.
  destruct (eval_cmd sig mid D next) as [[[[[w kind] s] delta] e]|] eqn:tail.
  - rewrite (replay _ _ _ _ _ _ _ _ path _ _ _ _ _ tail) in run.
    injection run as -> -> -> -> <-. now exists e.
  - assert (bad : eval_cmd sig st d c = None).
    { clear run. induction path; [assumption|].
      apply (failure _ _ _ _ _ _ _ _ H). now apply IHpath. }
    congruence.
Qed.

Definition reserved sig impl p d x :=
  In x (d_loans d) /\ guards sig x p /\ protected sig x impl.

(* The client derivation uses only the public summaries. The provider
   establishes a body typing, a decreasing rank and noninterference with
   the caller's restoration tokens when it is linked. *)
Theorem safety weight sig auth api impl level d p A Q E g st :
  linked weight sig auth api impl -> scoped api level p ->
  typed weight sig auth api d p A Q E g -> represented st d ->
  exists c v ex out after actual,
    (forall fuel, level <= fuel -> expand impl fuel p = Some c) /\
    runs sig impl st d p v ex out after actual /\
    represented out after /\ result [] A v ex after /\ Q ex after /\ EffSub actual E /\
    (forall x, reserved sig impl p d x -> outcome x st ex out after actual) /\
    forall body, body = c \/ body = erase c ->
    forall mid D next trace, prefix sig st d body mid D next trace ->
      (forall x, reserved sig impl p d x -> outcome x st ExitNormal mid D trace) /\
      exists rest, eval_cmd sig mid D next = Some (v,ex,out,after,rest) /\
        actual = eff_union trace rest /\
        uses weight trace <= ceiling g /\
        floor g ex <= uses weight trace + uses weight rest <= ceiling g.
Proof.
  intros link scope client rep.
  destruct (execution _ _ _ _ _ _ _ _ _ _ _ _ _ link scope client rep)
    as (v & ex & out & after & actual & ran & valid & value & post & limited & outside & grade & _).
  pose proof (sufficient _ _ _ _ _ link level level) as enough.
  destruct (enough level p scope (le_n _) (le_n _)) as [c [built _]].
  pose proof (preserve _ _ _ _ _ _ _ _ _ _ ran _ _ built) as run.
  exists c,v,ex,out,after,actual. split.
  - intros fuel bound. destruct (enough fuel p scope (le_n _) bound) as [other [same more]].
    congruence.
  - do 5 (split; [assumption|]). split.
    + intros x [part [safe private]].
      exact (exit _ _ _ _ _ _ _ _ _ _ (expanded _ _ _ _ private _ _ safe built) rep part run).
    + intros body which mid D next trace path. split.
      * intros x [part [safe private]].
        pose proof (expanded _ _ _ _ private _ _ safe built) as guard.
        assert (actual_guard : protects sig x body).
        { destruct which as [-> | ->]; [assumption|now apply erased]. }
        exact (proj2 (every_prefix _ _ _ _ _ _ _ _ _ path actual_guard rep part)).
      * assert (body_runs : eval_cmd sig st d body = Some (v,ex,out,after,actual)).
        { destruct which as [-> | ->]; [assumption|now rewrite erasure]. }
        destruct (suffix _ _ _ _ _ _ _ _ _ _ _ _ _ path body_runs) as [rest [tail same]].
        exists rest. split; [assumption|]. split; [assumption|]. rewrite same in grade.
        unfold uses in *. cbn [eff_union eff_calls] in grade. rewrite units_app in grade. lia.
Qed.

(* A finite invocation can instead check token use on its exact expansion.
   Separate typing still has to establish lookup and access permissions. *)
Definition permits x e :=
  negb (existsb (Nat.eqb (ln_parent x)) (eff_writes e)) &&
  (ln_shared x || negb (existsb (Nat.eqb (ln_parent x)) (eff_reads e))).

Fixpoint check sig x c :=
  match c with
  | CCloseLoan id | CReturnLoan id => negb (Nat.eqb (ln_id x) id)
  | CCall op _ =>
      match lookup_sig_op (sig_ops sig) op with
      | Some (_,e) => permits x e
      | None => true
      end
  | CSeq a b | CIf _ a b => check sig x a && check sig x b
  | _ => true
  end.

Lemma absentb p xs : negb (existsb (Nat.eqb p) xs) = true <-> ~ In p xs.
Proof.
  rewrite negb_true_iff, <- not_true_iff_false, existsb_exists.
  split.
  - intros no part. apply no. exists p. now split; [|apply Nat.eqb_refl].
  - intros no [q [part eq]]. apply Nat.eqb_eq in eq. congruence.
Qed.

Lemma decides sig x c : check sig x c = true <-> protects sig x c.
Proof.
  induction c; cbn [check protects]; try tauto;
    try now rewrite andb_true_iff, IHc1, IHc2.
  1,2: rewrite negb_true_iff; apply Nat.eqb_neq.
  destruct (lookup_sig_op _ _) as [[kind events]|]; [|split; [intros; discriminate|reflexivity]].
  assert (iff : permits x events = true <-> untouched x events).
  { unfold permits, untouched. rewrite andb_true_iff, orb_true_iff, !absentb.
    destruct (ln_shared x); intuition discriminate. }
  rewrite iff. split; [intros safe k e eq; now injection eq as <- <-|].
  intro all. exact (all _ _ eq_refl).
Qed.

Definition check_frame sig d c := forallb (fun x => check sig x c) (d_loans d).

Theorem checked sig d c :
  check_frame sig d c = true <-> forall x, In x (d_loans d) -> protects sig x c.
Proof.
  unfold check_frame. rewrite forallb_forall. split; intros all x part; apply decides, all, part.
Qed.

End LoanFrame.
