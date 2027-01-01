(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import sync_core source_safety_resources source_safety source_safety_steps
  source_safety_calls source_safety_execution source_safety_chain source_safety_ranges
  source_safety_protected.
Import ListNotations SyncCore SourceResources SourceSafety SourceCalls SourceExecution
  RangeLoans.

Module RangeCall.

(* Cleanup maps every owner entry. Require one mode per coordinate so
   that equality of the restored maps follows from their lookups. *)
Lemma owners_equal a b :
  NoDup (map fst a) -> map fst a = map fst b ->
  (forall p mode, lookup_owner a p = Some mode -> lookup_owner b p = Some mode) ->
  a = b.
Proof.
  revert b. induction a as [|[p m] rest ih]; intros [|[q k] tail] names order lookup;
    try discriminate; [reflexivity|].
  cbn in order. injection order as <- order. inversion names as [|? ? fresh more]; subst.
  assert (m = k).
  { specialize (lookup p m). cbn in lookup. rewrite Nat.eqb_refl in lookup. intuition congruence. }
  subst k. f_equal. apply ih; [assumption|assumption|].
  intros q mode found. specialize (lookup q mode). cbn in lookup.
  destruct (Nat.eqb_spec q p) as [->|]; [|now apply lookup].
  exfalso. apply fresh. clear -found.
  induction rest as [|[q k] rest ih]; cbn in *; [discriminate|].
  destruct (Nat.eqb_spec p q); [now left|right; now apply ih].
Qed.

Lemma owner_keys p owners old :
  lookup_owner owners p = Some old ->
  map fst (set_owner p OwnerSuspended owners) = map fst owners.
Proof.
  induction owners as [|[q k] rest ih]; cbn; [discriminate|].
  destruct (p =? q); [reflexivity|intro found; cbn; now rewrite (ih found)].
Qed.

Lemma keys d xs : resources d -> admitted d xs ->
  map fst (d_owners (held d xs)) = map fst (d_owners d).
Proof.
  intro ok. induction xs as [|x rest ih]; [reflexivity|]. intro all.
  pose proof (tail _ _ _ all) as older. pose proof (valid _ _ ok older) as rep.
  apply (extend _ _ _ older rep) in all. apply (single _ _ rep) in all.
  cbn [held add_loan_entry d_owners]. rewrite <- (ih older).
  destruct all as [_ [_ [[own|[own _]] _]]]; eapply owner_keys; eassumption.
Qed.

Lemma restore d xs : resources d -> admitted d xs -> NoDup (map fst (d_owners d)) ->
  restore_owners_for_loans (d_owners (held d xs)) xs (d_loans d) = d_owners d.
Proof.
  intros ok all unique. symmetry. apply owners_equal; [assumption| |].
  - unfold restore_owners_for_loans. rewrite map_map, <- (keys _ _ ok all).
    apply map_ext. intros [p m]. cbn. destruct (_ && _); reflexivity.
  - intros p mode before. destruct (in_dec Nat.eq_dec p (map ln_parent xs)) as [hit|miss].
    + apply in_map_iff in hit as [x [<- part]].
      assert (here : In x (d_loans (held d xs))).
      { rewrite (proj1 (inventory _ _)). apply in_or_app. now left. }
      rewrite (lookup_restore_owner _ _ _ _ _ (suspended _ (valid _ _ ok all) _ here)).
      destruct (proj1 (Forall_forall _ _) (proj1 all) x part) as [active [_ [origin _]]].
      assert (live : has_active_loan_for (ln_parent x) xs = true).
      { apply existsb_exists. exists x. split; [assumption|now rewrite active, Nat.eqb_refl]. }
      rewrite live. destruct origin as [own|[suspended [y [member same]]]].
      * assert (free : has_active_loan_for (ln_parent x) (d_loans d) = false).
        { rewrite <- not_true_iff_false. unfold has_active_loan_for. rewrite existsb_exists.
          intros [y [member test]]. rewrite andb_true_iff, Nat.eqb_eq in test.
          exact (none_owned _ _ ok own _ member (proj2 test)). }
        rewrite free. cbn. congruence.
      * assert (busy : has_active_loan_for (ln_parent x) (d_loans d) = true).
        { apply existsb_exists. exists y. split; [assumption|]. rewrite andb_true_iff, Nat.eqb_eq.
          exact (conj (proj1 (proj1 (Forall_forall _ _) (SourceResources.live _ ok) _ member)) same). }
        rewrite busy. cbn. congruence.
    + assert (away : forall x, In x xs -> ln_parent x <> p).
      { intros x part eq. apply miss. rewrite <- eq. now apply in_map. }
      assert (idle : has_active_loan_for p xs = false).
      { rewrite <- not_true_iff_false. unfold has_active_loan_for. rewrite existsb_exists.
        intros [x [part test]]. rewrite andb_true_iff, Nat.eqb_eq in test.
        exact (away _ part (proj2 test)). }
      rewrite (lookup_restore_owner _ _ _ _ _ (eq_trans (outside _ _ _ away) before)).
      now rewrite idle, andb_false_r.
Qed.

Lemma clear_batch ex d xs :
  resources d -> NoActiveLocalLoans d -> NoDup (map fst (d_owners d)) -> admitted d xs ->
  close_non_escaping_loans ex (held d xs) = Some d.
Proof.
  intros ok clean unique all.
  assert (locals : SourceResources.locals (d_loans (held d xs)) = xs /\
    kept ex (d_loans (held d xs)) = d_loans d).
  { rewrite (proj1 (inventory _ _)). unfold SourceResources.locals, kept.
    clear -ok clean all.
    induction xs as [|x rest ih].
    - cbn [app]. generalize (live _ ok). unfold NoActiveLocalLoans in clean.
      clear ok. revert clean. generalize (d_loans d). intros loans no valid.
      induction valid as [|x rest [active mode] valid ih]; [now split|].
      destruct (ih (fun y part => no _ (or_intror part))) as [l r].
      specialize (no x (or_introl eq_refl)). cbn [filter]. rewrite active, no, l, r.
      assert (ln_shared x = true) by intuition congruence. rewrite H. now destruct ex.
    - destruct (ih (tail _ _ _ all)) as [l r].
      destruct (proj1 (Forall_forall _ _) (proj1 all) x (or_introl eq_refl)) as [active [local _]].
      cbn [app filter]. now rewrite active, local, l, r. }
  destruct locals as [closed surviving]. unfold SourceResources.locals in closed.
  assert (remain :
    (match ex with
     | ExitReturnedLoan => filter (fun x => ln_active x && negb (ln_local x) && ln_shared x) (d_loans (held d xs))
     | _ => filter (fun x => ln_active x && negb (ln_local x)) (d_loans (held d xs))
     end) = d_loans d).
  { unfold kept in surviving. destruct ex; try exact surviving.
    all: erewrite <- surviving; apply filter_ext; intro y; now rewrite andb_true_r. }
  assert (consume : forall keys rest, consume_duties_once keys (keys ++ rest) = Some rest).
  { intro ks. induction ks as [|x rest ih]; intro remaining; [reflexivity|].
    cbn. now rewrite Nat.eqb_refl. }
  destruct (inventory d xs) as [_ [duties init]].
  unfold close_non_escaping_loans. rewrite closed, remain, duties, consume, init, (restore _ _ ok all unique).
  now destruct d.
Qed.

(* A recursive operation reads one shared cell while a disjoint scratch
   cell is writable. Other reservations may be shared or exclusive.
   Every call works on the same loan set until the terminal action. *)
Record layout := Layout {
  base : Delta;
  batch : list LoanEntry;
  input : loc_id;
  scratch : loc_id;
  id : loan_id;
  token : duty_id
}.

Section Service.
Context (l : layout).
Let d := base l.
Let xs := batch l.
Let p := input l.
Let q := scratch l.
Let request := SharedChain.request p (id l) (token l).
Let active := held d xs.

Record ready : Prop := Ready {
  valid_base : resources d;
  nonlocal : NoActiveLocalLoans d;
  unique : NoDup (map fst (d_owners d));
  admitted_child : admitted d (request :: xs);
  reading : In p (map ln_parent xs);
  source_owner : lookup_owner (d_owners d) p = Some OwnerOwned;
  source_init : lookup_init (d_init d) p = Some Init;
  spare : ~ In q (map ln_parent xs);
  writable : lookup_owner (d_owners d) q = Some OwnerOwned;
  initialized : lookup_init (d_init d) q = Some Init
}.

Lemma older : ready -> admitted d xs.
Proof. intro good. exact (tail _ _ _ (admitted_child good)). Qed.

Lemma allowed : ready -> can_acquire request active = true.
Proof.
  intro good. pose proof (older good) as batch_ok.
  apply (extend d request xs batch_ok (valid _ _ (valid_base good) batch_ok)).
  exact (admitted_child good).
Qed.

Lemma lent : ready -> lookup_owner (d_owners active) p = Some OwnerSuspended.
Proof.
  intro good. pose proof (reading good) as part. apply in_map_iff in part as [x [same member]].
  rewrite <- same. eapply suspended; [exact (valid _ _ (valid_base good) (older good))|].
  unfold active. rewrite (proj1 (inventory _ _)). apply in_or_app. now left.
Qed.

Lemma publication : ready ->
  transfer_shared_loan (id l) (add_loan_entry request active) =
    Some (p,SharedChain.extend p (id l) (token l) d).
Proof.
  intro good. pose proof (allowed good) as can.
  unfold can_acquire in can. rewrite !andb_true_iff, !negb_true_iff in can.
  destruct can as [[[[_ _] fresh] free] _]. cbn [request SharedChain.request ln_id ln_duty] in fresh, free.
  destruct (inventory d xs) as [loans [duties _]].
  unfold active in fresh, free. rewrite loans, existsb_app, orb_false_iff in fresh.
  rewrite duties, existsb_app, orb_false_iff in free. destruct fresh as [_ fresh], free as [_ free].
  unfold transfer_shared_loan, request, SharedChain.request, add_loan_entry.
  cbn [close_single_loan ln_id d_loans ln_active]. rewrite Nat.eqb_refl.
  cbn [andb ln_local ln_shared d_owners ln_duty d_duties remove_one_nat ln_parent d_init].
  rewrite Nat.eqb_refl, (SharedChain.current_owner _ _ _ (lent good)).
  replace (mkDelta (d_init active) (d_owners active) (d_loans active) (d_duties active))
    with active by (now destruct active).
  rewrite (clear_batch _ _ _ (valid_base good) (nonlocal good) (unique good) (older good)).
  rewrite (SharedChain.absent_id _ _ fresh). cbn [ln_duty].
  match goal with |- (if ?b then _ else _) = _ =>
    assert (unused : b = false) by exact free; now rewrite unused end.
Qed.

Definition published := SharedChain.extend p (id l) (token l) d.
Definition delivery k := match k with ExitReturnedLoan => published | _ => d end.
Definition after_call k := match k with ExitNormal => active | _ => delivery k end.
Definition guarantee k : ExitPred := fun ex after => ex = k /\ after = after_call k.
Definition terminal k :=
  match k with
  | ExitNormal => CNoop
  | ExitResultErr => CErr 13
  | ExitBreak => CBreak
  | ExitContinue => CContinue
  | ExitReturnedLoan => CSeq (CAcquireLoan request) (CReturnLoan (id l))
  end.

Definition result_type k :=
  match k with ExitReturnedLoan => TyView p | ExitResultErr => TyNat | _ => TyUnit end.

Definition touch n := CSeq (CRead p) (CWrite q (VNat n)).
Definition observed := mkEffects [p] [q] [].
Definition actions n := mkEffects (repeat p n) (repeat q n) (repeat 0 n).

Definition service k n := Contract n (fun D => ready /\ D = active)
  (fun _ => guarantee k) (result_type k) (actions n) (fixed n).
Definition api k : interface := fun op n =>
  match op with 0 => Some (service k n) | _ => None end.
Definition body k : providers := fun _ n =>
  match n with
  | 0 => Block (terminal k)
  | S m => Then (Block (touch m)) (Invoke 0 m)
  end.
Definition client n := Then (Block (acquire_all xs))
  (Then (Invoke 0 n) (Block (release_all xs))).

Lemma terminal_typed k : ready ->
  CmdJudg Reborrow.sig (mkGamma [] Reborrow.auth) active (terminal k)
    (result_type k) (guarantee k) eff_empty.
Proof.
  intro good. pose proof (fun ex => clear_batch ex _ _ (valid_base good)
    (nonlocal good) (unique good) (older good)) as clean.
  destruct k.
  - apply CJ_Noop. now split.
  - eapply CJ_Err; [apply clean|now split].
  - eapply CJ_Seq with (A1 := TyUnit) (E1 := eff_empty) (E2 := eff_empty)
      (Q1 := restored (add_loan_entry request active)).
    + apply CJ_AcquireLoan; [now apply allowed|now split].
    + intros D [_ ->]. eapply CJ_ReturnLoan; [now apply publication|now split].
    + intros ex D ne [eq _]. contradiction.
  - eapply CJ_Break; [apply clean|now split].
  - eapply CJ_Continue; [apply clean|now split].
Qed.

Lemma init_id m : lookup_init m q = Some Init -> set_init q Init m = m.
Proof.
  induction m as [|[r v] rest ih]; cbn; [discriminate|].
  destruct (q =? r); [now injection 1 as ->|intro found; now rewrite (ih found)].
Qed.

Lemma touch_typed n : ready ->
  CmdJudg Reborrow.sig (mkGamma [] Reborrow.auth) active (touch n)
    TyUnit (restored active) observed.
Proof.
  intro good. pose proof (proj2 (proj2 (inventory d xs))) as same.
  eapply CJ_Seq with (A1 := TyNat) (E1 := eff_read p) (E2 := eff_write q) (Q1 := restored active).
  - apply CJ_Read; [apply can_discharge_reflect; reflexivity| | |now split].
    + pose proof (allowed good) as can.
      unfold can_acquire in can. cbn [request SharedChain.request ln_parent] in can.
      unfold owner_can_read. rewrite (lent good) in can |- *.
      rewrite andb_true_iff in can. exact (proj2 can).
    + unfold active. rewrite same. exact (source_init good).
  - intros D [_ ->]. apply CJ_Write; try (apply can_discharge_reflect; reflexivity).
    + unfold active. rewrite outside; [exact (writable good)|].
      intros y part eq. apply (spare good). rewrite <- eq. now apply in_map.
    + split; [reflexivity|].
      assert (known : lookup_init (d_init active) q = Some Init).
      { unfold active. rewrite same. exact (initialized good). }
      rewrite (init_id _ known). now destruct active.
  - intros ex D ne [eq _]. contradiction.
Qed.

Theorem implementation k :
  linked Reborrow.weight Reborrow.sig Reborrow.auth (api k) (body k).
Proof.
  intros op n spec decl. destruct op; [injection decl as <-|discriminate].
  destruct n as [|n]; split.
  - exact I.
  - intros D [good ->]. eapply Local; [|constructor|reflexivity]. now apply terminal_typed.
  - split; [exact I|]. exists (service k n). split; [reflexivity|apply Nat.lt_succ_diag_r].
  - intros D [good ->].
    eapply Sequence with (A := TyUnit) (Q := restored active) (E := observed)
      (F := eff_union (eff_call 0) (actions n))
      (g := fixed 0) (h := fixed (S n)) (minimum := fun _ => S n).
    + eapply Local; [|constructor|reflexivity]. now apply touch_typed.
    + intros D [_ ->]. apply Dispatch with (spec := service k n);
        [reflexivity|now split|reflexivity|apply can_discharge_reflect; reflexivity].
    + intros ex D ne [eq _]. contradiction.
    + intros ex. apply le_n.
Qed.

Theorem private k x : ready -> In x (d_loans active) ->
  LoanFrame.protected Reborrow.sig x (body k).
Proof.
  intros good part op [|n].
  - destruct k; cbn [body terminal LoanFrame.guards LoanFrame.protects]; try exact I.
    split; [exact I|].
    pose proof (allowed good) as child.
    apply (single _ _ (valid _ _ (valid_base good) (older good))) in child.
    destruct child as [_ [_ [_ apart]]].
    intro eq. apply (proj1 (apart x part)). now symmetry.
  - split; [now split|]. intros kind e action. injection action as <- <-. apply LoanFrame.silent.
Qed.

Definition charged n := eff_union (eff_call 0) (actions n).
Definition post k : ExitPred := fun ex after => ex = k /\ after = delivery k.

Theorem client_typed k n : ready ->
  typed Reborrow.weight Reborrow.sig Reborrow.auth (api k) d (client n) TyUnit
    (post k) (eff_union (charged n) eff_empty) (fixed (S n)).
Proof.
  intro good. destruct (typing Reborrow.sig (mkGamma [] Reborrow.auth) _ _
    (valid_base good) (older good)) as [acquire release].
  eapply Sequence with (A := TyUnit) (Q := restored active) (E := eff_empty)
    (F := eff_union (charged n) eff_empty) (g := fixed 0) (h := fixed (S n))
    (minimum := fun _ => S n).
  - eapply Local; [exact acquire|constructor|reflexivity].
  - intros D [_ ->].
    replace (fixed (S n)) with (Grade (S n + 0) (fun _ => S n)) by now rewrite Nat.add_0_r.
    eapply Sequence with (A := result_type k) (Q := guarantee k) (E := charged n)
      (F := eff_empty) (g := fixed (S n)) (h := fixed 0).
    + apply Dispatch with (spec := service k n);
        [reflexivity|now split|reflexivity|apply can_discharge_reflect; reflexivity].
    + intros D [<- ->]. eapply Local; [exact release|constructor|reflexivity].
    + intros ex D ne [<- ->]. destruct ex; [contradiction|now repeat split..].
    + intro ex. cbn. lia.
  - intros ex D ne [eq _]. contradiction.
  - intros ex. apply le_n.
Qed.

Lemma scope k n : scoped (api k) (S n) (client n).
Proof.
  split; [exact I|]. split; [|exact I]. exists (service k n). split; [reflexivity|apply Nat.lt_succ_diag_r].
Qed.

Theorem dispatch k n impl st :
  ready -> represented st d ->
  linked Reborrow.weight Reborrow.sig Reborrow.auth (api k) impl ->
  exists c v out actual,
    expand impl (S n) (client n) = Some c /\
    runs Reborrow.sig impl st d (client n) v k out (delivery k) actual /\
    eval_cmd Reborrow.sig st d (erase c) = Some (v,k,out,delivery k,actual) /\
    represented out (delivery k) /\
    uses Reborrow.weight actual = S n /\
    (forall r, r <> q -> store_get r out = store_get r st) /\
    (k = ExitReturnedLoan -> v = VReturnedView (id l) p).
Proof.
  intros good rep link.
  destruct (execution _ _ _ _ _ _ _ _ _ _ _ _ _ link (scope k n) (client_typed k n good) rep)
    as (v & ex & out & after & actual & ran & valid & payload & [-> ->] & [_ [writes _]] & outside & grade & _).
  destruct (sufficient _ _ _ _ _ link (S n) (S n) (S n) _ (scope k n) (le_n _) (le_n _))
    as [c [built _]].
  pose proof (preserve _ _ _ _ _ _ _ _ _ _ ran _ _ built) as run.
  exists c,v,out,actual. rewrite erasure. do 4 (split; [assumption|]).
  split; [cbn [fixed floor ceiling] in grade; lia|]. split.
  - intros r ne. apply outside. intro part. specialize (writes _ part).
    cbn [eff_union eff_call actions charged eff_empty eff_writes] in writes.
    rewrite app_nil_r in writes. now apply ne, repeat_spec with n.
  - intros ->. destruct (Reborrow.returned _ _ _ _ _ _ _ run)
      as [r [i [key [rest [-> head]]]]].
    cbn [delivery published SharedChain.extend add_loan_entry d_loans SharedChain.view] in head.
    now injection head as <- <- <- <-.
Qed.

Theorem resume st n old : ready -> store_get p st = Some old ->
  eval_cmd Reborrow.sig st published (CReadView (VReturnedView (id l) p)) =
    Some (VNat old,ExitNormal,st,published,eff_read p) /\
  eval_cmd Reborrow.sig st published (CWrite p (VNat n)) = None /\
  close_loan_in_delta (id l) published = Some d /\
  close_loan_in_delta (id l) d = None /\
  eval_cmd Reborrow.sig st d (CReadView (VReturnedView (id l) p)) = None /\
  eval_cmd Reborrow.sig st published (CSeq (CCloseLoan (id l)) (CWrite p (VNat n))) =
    Some (VUnit,ExitNormal,store_set p n st,
      mkDelta (set_init p Init (d_init d)) (d_owners d) (d_loans d) (d_duties d),eff_write p).
Proof.
  intros good value.
  assert (root : SharedChain.chain p d [] d).
  { constructor; [exact (valid_base good)|exact (nonlocal good)|exact (source_owner good)|exact (source_init good)]. }
  assert (child : can_acquire request d = true).
  { apply (single _ _ (valid_base good)). pose proof (proj1 (admitted_child good)) as all.
    now inversion all. }
  destruct (SharedChain.protection _ _ _ _ _ _ Reborrow.sig st n root child)
    as [blocked [paid [twice [stale _]]]].
  split.
  - pose proof (SharedChain.transfer _ _ _ _ (valid_base good) (nonlocal good) child) as returned.
    exact (proj1 (proj2 (transferred_view_caller_read _ _ _ _ Reborrow.sig _ _ returned
      (source_init good) value))).
  - do 4 (split; [assumption|]). unfold published. cbn [eval_cmd]. now rewrite paid, (source_owner good).
Qed.

Theorem scoped_call k n fuel c : ready ->
  expand (body k) fuel (Invoke 0 n) = Some c ->
  LoanFrame.check_frame Reborrow.sig active c = true.
Proof.
  intros good built. apply LoanFrame.checked. intros x part.
  eapply LoanFrame.expanded; [exact (private k x good part)| |exact built].
  intros kind e action. injection action as <- <-. apply LoanFrame.silent.
Qed.

(* Check the actual expansion supplied at link time. No universal
   restriction on unreachable private provider entries is needed. *)
Theorem checked_call k n impl fuel c st :
  ready -> represented st d ->
  linked Reborrow.weight Reborrow.sig Reborrow.auth (api k) impl ->
  expand impl fuel (Invoke 0 n) = Some c ->
  LoanFrame.check_frame Reborrow.sig active c = true ->
  exists v out actual,
    runs Reborrow.sig impl st active (Invoke 0 n) v k out (after_call k) actual /\
    (forall x, In x (d_loans active) ->
      LoanFrame.outcome x st k out (after_call k) actual) /\
    forall cmd, cmd = c \/ cmd = erase c ->
      forall mid D next trace, SourceSteps.prefix Reborrow.sig st active cmd mid D next trace ->
      (forall x, In x (d_loans active) ->
        LoanFrame.outcome x st ExitNormal mid D trace) /\
      exists rest, eval_cmd Reborrow.sig mid D next = Some (v,k,out,after_call k,rest) /\
        actual = eff_union trace rest /\ uses Reborrow.weight trace + uses Reborrow.weight rest = S n.
Proof.
  intros good rep link built safe. rewrite LoanFrame.checked in safe.
  assert (pre : represented st active).
  { eapply reindex; [exact rep|exact (valid _ _ (valid_base good) (older good))|].
    exact (proj2 (proj2 (inventory d xs))). }
  assert (call : typed Reborrow.weight Reborrow.sig Reborrow.auth (api k) active
    (Invoke 0 n) (result_type k) (guarantee k) (charged n) (fixed (S n))).
  { apply Dispatch with (spec := service k n);
      [reflexivity|now split|reflexivity|apply can_discharge_reflect; reflexivity]. }
  assert (scoped_call : scoped (api k) (S n) (Invoke 0 n)).
  { exists (service k n). split; [reflexivity|apply Nat.lt_succ_diag_r]. }
  destruct (execution _ _ _ _ _ _ _ _ _ _ _ _ _ link scoped_call call pre)
    as (v & ex & out & after & actual & ran & _ & _ & [-> ->] & _ & _ & grade & _).
  pose proof (preserve _ _ _ _ _ _ _ _ _ _ ran _ _ built) as run.
  exists v,out,actual. split; [assumption|]. split.
  - intros x part. exact (LoanFrame.exit _ _ _ _ _ _ _ _ _ _ (safe _ part) pre part run).
  - intros cmd which mid D next trace path. split.
    + intros x part. assert (guard : LoanFrame.protects Reborrow.sig x cmd).
      { destruct which as [-> | ->]; [now apply safe|now apply LoanFrame.erased, safe]. }
      exact (proj2 (LoanFrame.every_prefix _ _ _ _ _ _ _ _ _ path guard pre part)).
    + assert (eval : eval_cmd Reborrow.sig st active cmd = Some (v,k,out,after_call k,actual)).
      { destruct which as [-> | ->]; [assumption|now rewrite erasure]. }
      destruct (LoanFrame.suffix _ _ _ _ _ _ _ _ _ _ _ _ _ path eval) as [rest [tail same]].
      exists rest. split; [assumption|]. split; [assumption|]. rewrite same in grade.
      unfold uses in *. cbn [fixed floor ceiling eff_union eff_calls] in grade.
      rewrite units_app in grade. lia.
Qed.

End Service.
End RangeCall.
