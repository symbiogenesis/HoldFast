(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import sync_core source_safety_resources source_safety source_safety_calls source_safety_execution.
Import ListNotations SyncCore SourceResources SourceSafety SourceCalls SourceExecution.

(* [Shared descendants](../../docs/language/core-design.md#loans-and-control-flow)
   all cover the same location. Each child has a new identifier and duty.
   Its immediate source is the newest caller view, or the original owner.
   The ordered chain is ghost history. The core stores each root coordinate. *)
Module SharedChain.

Definition request p id token := mkLoan id p true true true token.
Definition view p id token := mkLoan id p true false true token.
Definition extend p id token := add_loan_entry (view p id token).

Inductive chain p base : list (loan_id * duty_id) -> Delta -> Prop :=
| Root :
    resources base -> NoActiveLocalLoans base ->
    lookup_owner (d_owners base) p = Some OwnerOwned ->
    lookup_init (d_init base) p = Some Init ->
    chain p base [] base
| Child xs d id token :
    chain p base xs d -> can_acquire (request p id token) d = true ->
    chain p base ((id,token)::xs) (extend p id token d).

Definition read_from p (xs : list (loan_id * duty_id)) :=
  match xs with [] => CRead p | (id,_)::_ => CReadView (VReturnedView id p) end.

Definition ready p (xs : list (loan_id * duty_id)) d :=
  match xs with
  | [] => lookup_owner (d_owners d) p = Some OwnerOwned
  | (id,_)::_ => returned_view_parent (VReturnedView id p) d = Some p
  end.

Lemma replace_owner p mode other owners :
  set_owner p mode (set_owner p other owners) = set_owner p mode owners.
Proof.
  induction owners as [|[k m] rest ih]; cbn.
  - now rewrite Nat.eqb_refl.
  - destruct (p =? k) eqn:which; cbn; rewrite which; [reflexivity|now rewrite ih].
Qed.

Lemma current_owner p mode owners :
  lookup_owner owners p = Some mode -> set_owner p mode owners = owners.
Proof.
  induction owners as [|[k m] rest ih]; cbn; [discriminate|].
  destruct (p =? k); [now injection 1 as ->|intro found; now rewrite (ih found)].
Qed.

Lemma absent_id id loans :
  existsb (fun x => id =? ln_id x) loans = false -> close_single_loan id loans = None.
Proof.
  induction loans as [|x rest ih]; cbn; [reflexivity|].
  rewrite orb_false_iff. intros [miss no].
  rewrite Nat.eqb_sym, miss, (ih no). reflexivity.
Qed.

Lemma identity_cleanup owners loans duties init :
  Forall admissible loans ->
  (forall x, In x loans -> ln_local x = false) ->
  close_non_escaping_loans ExitReturnedLoan (mkDelta init owners loans duties) =
    Some (mkDelta init owners loans duties).
Proof.
  intros valid no.
  assert (filters :
      filter (fun x => ln_active x && ln_local x) loans = [] /\
      filter (fun x => ln_active x && negb (ln_local x) && ln_shared x) loans = loans).
  { induction valid as [|x rest [active share] _ ih]; [now split|].
    destruct (ih (fun y member => no y (or_intror member))) as [first second].
    specialize (no x (or_introl eq_refl)).
    assert (ln_shared x = true) by intuition congruence.
    cbn [filter]. now rewrite no, active, H, first, second. }
  destruct filters as [locals kept].
  unfold close_non_escaping_loans. cbn [d_loans d_owners d_init d_duties].
  rewrite locals, kept. cbn [map consume_duties_once].
  assert (restore_owners_for_loans owners [] loans = owners).
  { unfold restore_owners_for_loans. induction owners as [|[k m] rest ih]; [reflexivity|].
    cbn [map]. unfold has_active_loan_for at 2. cbn [existsb].
    now rewrite andb_false_r, ih. }
  now rewrite H.
Qed.

Theorem transfer p id token d :
  resources d -> NoActiveLocalLoans d -> can_acquire (request p id token) d = true ->
  transfer_shared_loan id (add_loan_entry (request p id token) d) =
    Some (p,extend p id token d).
Proof.
  intros valid no allowed.
  unfold can_acquire in allowed. rewrite !andb_true_iff, !negb_true_iff in allowed.
  destruct allowed as [[[[_ _] fresh] free] _]. cbn [request ln_id ln_duty] in fresh, free.
  unfold transfer_shared_loan, extend, request, view, add_loan_entry.
  cbn [close_single_loan ln_id d_loans ln_active]. rewrite Nat.eqb_refl.
  cbn [andb ln_local ln_shared d_owners ln_duty d_duties remove_one_nat ln_parent d_init].
  rewrite Nat.eqb_refl.
  rewrite (identity_cleanup _ _ _ _ (live _ valid) no).
  cbn [d_loans d_duties d_owners d_init]. rewrite (absent_id _ _ fresh), free.
  cbn [d_owners d_loans d_duties d_init]. now rewrite replace_owner.
Qed.

Lemma invariant p base xs d :
  chain p base xs d ->
  resources d /\ NoActiveLocalLoans d /\ lookup_init (d_init d) p = Some Init /\
  ready p xs d /\ d_init d = d_init base.
Proof.
  induction 1 as [valid clear owner init|xs d id token parent ih allowed].
  - repeat (split; [assumption|]). now split.
  - destruct ih as [valid [no [init [_ same]]]].
    destruct (handoff _ _ _ _ (acquire _ _ valid allowed) (transfer _ _ _ _ valid no allowed))
      as [ok [_ [clear live_view]]].
    split; [assumption|]. split; [assumption|]. split; [exact init|]. split; [exact live_view|exact same].
Qed.

Lemma active p base xs d :
  chain p base xs d -> has_active_loan_for p (d_loans d) =
    match xs with [] => false | _ => true end.
Proof.
  intros history. inversion history; subst.
  - destruct (has_active_loan_for p (d_loans d)) eqn:any; [|reflexivity].
    unfold has_active_loan_for in any. rewrite existsb_exists in any.
    destruct any as [ln [member ok]]. rewrite andb_true_iff, Nat.eqb_eq in ok.
    pose proof (suspended _ H _ member). rewrite (proj2 ok) in H3. congruence.
  - cbn [extend add_loan_entry d_loans has_active_loan_for existsb view ln_active ln_parent].
    now rewrite Nat.eqb_refl.
Qed.

Theorem release p base xs d id token :
  chain p base xs d -> close_loan_in_delta id (extend p id token d) = Some d.
Proof.
  intro history. unfold close_loan_in_delta, extend, add_loan_entry, view.
  cbn [close_single_loan ln_id d_loans ln_active]. rewrite Nat.eqb_refl.
  cbn [andb d_owners ln_duty d_duties remove_one_nat ln_parent d_init]. rewrite Nat.eqb_refl.
  rewrite (active _ _ _ _ history).
  destruct history.
  - rewrite replace_owner, (current_owner _ _ _ H1). now destruct base.
  - cbn [extend add_loan_entry d_owners d_init d_loans d_duties view ln_parent].
    now rewrite replace_owner.
Qed.

Fixpoint drain (xs : list (loan_id * duty_id)) :=
  match xs with [] => CNoop | (id,_)::rest => CSeq (CCloseLoan id) (drain rest) end.

Theorem restoration p base xs d sig st :
  chain p base xs d ->
  eval_cmd sig st d (drain xs) = Some (VUnit,ExitNormal,st,base,eff_empty).
Proof.
  induction 1; [reflexivity|]. cbn [drain eval_cmd]. now rewrite (release _ _ _ _ _ _ H), IHchain.
Qed.

Theorem protection p base xs d id token sig st n :
  chain p base xs d -> can_acquire (request p id token) d = true ->
  eval_cmd sig st (extend p id token d) (CWrite p (VNat n)) = None /\
  close_loan_in_delta id (extend p id token d) = Some d /\
  close_loan_in_delta id d = None /\
  eval_cmd sig st d (CReadView (VReturnedView id p)) = None /\
  (xs <> [] -> eval_cmd sig st d (CWrite p (VNat n)) = None) /\
  eval_cmd sig st (extend p id token d)
    (CSeq (drain ((id,token)::xs)) (CWrite p (VNat n))) =
    Some (VUnit,ExitNormal,store_set p n st,
      mkDelta (set_init p Init (d_init base)) (d_owners base) (d_loans base) (d_duties base),
      eff_write p).
Proof.
  intros history allowed. destruct (invariant _ _ _ _ history) as [ok [no _]].
  pose proof (transfer _ _ _ _ ok no allowed) as moved.
  destruct (transferred_loan_caller_close _ _ _ _ moved)
    as [key [caller [_ [_ [_ [_ [frozen [closed [again [gone _]]]]]]]]]].
  rewrite (release _ _ _ _ _ _ history) in closed. injection closed as <-.
  split; [cbn [eval_cmd]; now rewrite frozen|]. split; [now apply release with base xs|].
  split; [assumption|]. split; [cbn [eval_cmd returned_view_parent]; now rewrite gone|]. split.
  - intros nonempty. inversion history; subst; [contradiction|].
    cbn [eval_cmd extend add_loan_entry d_owners view ln_parent]. now rewrite lookup_set_owner_eq.
  - assert (root : lookup_owner (d_owners base) p = Some OwnerOwned).
    { clear -history. induction history; assumption. }
    pose proof (restoration _ _ _ _ sig st (Child _ _ _ _ _ _ history allowed)) as restored.
    cbn [eval_cmd]. rewrite restored, root. reflexivity.
Qed.

(* Each prefix of closes consumes precisely the duties it names. The
   remaining suffix is a valid chain and retains every unpaid duty once. *)
Lemma inventory p base xs d :
  chain p base xs d ->
  d_loans d = map (fun '(id,token) => view p id token) xs ++ d_loans base /\
  d_duties d = map snd xs ++ d_duties base.
Proof.
  induction 1; [now split|].
  destruct IHchain as [loans duties].
  cbn [extend add_loan_entry d_loans d_duties view ln_duty map app snd]. now rewrite loans, duties.
Qed.

Theorem accounting p base paid remaining d sig st :
  chain p base (paid ++ remaining) d ->
  exists mid,
    chain p base remaining mid /\
    eval_cmd sig st d (drain paid) = Some (VUnit,ExitNormal,st,mid,eff_empty) /\
    d_duties d = map snd paid ++ d_duties mid /\
    NoDup (map snd paid ++ map snd remaining ++ d_duties base) /\
    length paid + length (d_duties mid) = length (d_duties d).
Proof.
  intros history.
  assert (partial : exists mid, chain p base remaining mid /\
      eval_cmd sig st d (drain paid) = Some (VUnit,ExitNormal,st,mid,eff_empty)).
  { revert d history. induction paid as [|[id token] paid ih]; intros d all.
    - now exists d.
    - inversion all as [|xs D i k before allowed]; subst.
      destruct (ih _ before) as [mid [rest done]]. exists mid. split; [assumption|].
      cbn [drain eval_cmd]. now rewrite (release _ _ _ _ _ _ before), done. }
  destruct partial as [mid [rest done]].
  pose proof (unique_duties _ (proj1 (invariant _ _ _ _ history))) as unique.
  pose proof (proj2 (inventory _ _ _ _ history)) as entries.
  pose proof (proj2 (inventory _ _ _ _ rest)) as suffix.
  rewrite map_app, <- app_assoc in entries.
  exists mid. split; [assumption|]. split; [assumption|].
  rewrite entries in unique |- *. rewrite suffix, !length_app, !length_map. now repeat split.
Qed.

End SharedChain.

(* One implementation rereads the immediate parent at every recursive call
   and transfers the new loan at zero. Clients require the public contract
   only. The returned descriptor must name the new loan at the head. *)
Module Reborrow.
Import SharedChain.

Definition sig := mkSigma [(0,(AuthEffect,eff_empty))].
Definition auth := [AuthMemoryLoan;AuthEffect].
Definition weight (_ : op_id) := 1.
Definition start p xs id token d :=
  resources d /\ NoActiveLocalLoans d /\
  lookup_init (d_init d) p = Some Init /\ ready p xs d /\
  can_acquire (request p id token) d = true.

Definition published p id token d : ExitPred :=
  fun ex after => ex = ExitReturnedLoan /\ after = extend p id token d.

Definition service p xs id token n :=
  Contract n (start p xs id token) (published p id token) (TyView p)
    (mkEffects (repeat p (S n)) [] (repeat 0 n)) (fixed n).

Definition api p xs id token : interface := fun op n =>
  match op with 0 => Some (service p xs id token n) | _ => None end.

Definition body p xs id token : providers := fun _ n =>
  match n with
  | 0 => Block (CSeq (read_from p xs)
      (CSeq (CAcquireLoan (request p id token)) (CReturnLoan id)))
  | S k => Then (Block (read_from p xs)) (Invoke 0 k)
  end.

Definition unchanged d : ExitPred := fun ex after => ex = ExitNormal /\ after = d.

Lemma read p xs d :
  lookup_init (d_init d) p = Some Init -> ready p xs d ->
  CmdJudg sig (mkGamma [] auth) d (read_from p xs) TyNat (unchanged d) (eff_read p).
Proof.
  intros init parent. destruct xs as [|[id token] xs]; cbn [read_from ready] in *.
  - apply CJ_Read; [apply can_discharge_reflect; reflexivity| |assumption|now split].
    unfold owner_can_read. now rewrite parent.
  - apply CJ_ReadView; [apply can_discharge_reflect; reflexivity|assumption|assumption|now split].
Qed.

Theorem implementation p xs id token :
  linked weight sig auth (api p xs id token) (body p xs id token).
Proof.
  intros op n spec decl. destruct op; [injection decl as <-|discriminate].
  destruct n as [|n]; split.
  - exact I.
  - intros d [ok [no [init [parent allowed]]]].
    eapply Local; [|constructor|reflexivity].
    eapply CJ_Seq with (Q1 := unchanged d) (A1 := TyNat) (E1 := eff_read p) (E2 := eff_empty).
    + now apply read.
    + intros D [_ ->]. eapply CJ_Seq with (A1 := TyUnit)
        (Q1 := unchanged (add_loan_entry (request p id token) d)) (E1 := eff_empty) (E2 := eff_empty).
      * apply CJ_AcquireLoan; [assumption|now split].
      * intros D [_ ->]. eapply CJ_ReturnLoan; [exact (transfer _ _ _ _ ok no allowed)|now split].
      * intros ex D ne [eq _]. contradiction.
    + intros ex D ne [eq _]. contradiction.
  - split; [exact I|]. exists (service p xs id token n). split; [reflexivity|apply Nat.lt_succ_diag_r].
  - intros d pre.
    eapply Sequence with (A := TyNat) (Q := unchanged d) (E := eff_read p)
      (F := eff_union (eff_call 0) (effects (service p xs id token n)))
      (g := fixed 0) (h := fixed (S n)) (minimum := fun _ => S n).
    + destruct pre as [_ [_ [init [parent _]]]]. eapply Local; [|constructor|reflexivity].
      now apply read.
    + intros D [_ ->]. apply Dispatch with (spec := service p xs id token n);
        [reflexivity|exact pre|reflexivity|apply can_discharge_reflect; reflexivity].
    + intros ex D ne [eq _]. contradiction.
    + intros ex. apply le_n.
Qed.

Lemma head_of_transfer i d p after :
  transfer_shared_loan i d = Some (p,after) ->
  exists token rest, d_loans after = view p i token :: rest.
Proof.
  intro moved. destruct (transferred_loan_caller_close _ _ _ _ moved)
    as [key [caller [_ [loans _]]]]. now exists key,(d_loans caller).
Qed.

Lemma returned command :
  forall st d v out after actual,
  eval_cmd sig st d command = Some (v,ExitReturnedLoan,out,after,actual) ->
  exists p i token rest, v = VReturnedView i p /\ d_loans after = view p i token :: rest.
Proof.
  induction command; intros st d v0 out after actual; cbn [eval_cmd];
    try solve [repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; discriminate].
  - destruct (transfer_shared_loan lid d) as [[p D]|] eqn:moved; [|discriminate].
    injection 1 as <- <- <- <-. exists p,lid. destruct (head_of_transfer _ _ _ _ moved) as [key [rest loans]].
    now exists key,rest.
  - destruct (eval_cmd sig st d command1) as [[[[[w ex] mid] D] cost]|] eqn:first; [|discriminate].
    destruct ex; try discriminate.
    + destruct (eval_cmd sig mid D command2) as [[[[[z kind] s] delta] more]|] eqn:second; [|discriminate].
      injection 1 as <- -> <- <- <-. exact (IHcommand2 _ _ _ _ _ _ second).
    + injection 1 as <- <- <- <-. exact (IHcommand1 _ _ _ _ _ _ first).
  - destruct cond; [apply IHcommand1|apply IHcommand2].
Qed.

Definition entry p xs id token d n :=
  typed weight sig auth (api p xs id token) d (Invoke 0 n) (TyView p) (published p id token d)
    (mkEffects (repeat p (S n)) [] (repeat 0 (S n))) (fixed (S n)).

Lemma call p base xs d id token n :
  chain p base xs d -> can_acquire (request p id token) d = true -> entry p xs id token d n.
Proof.
  intros history allowed. destruct (invariant _ _ _ _ history) as [ok [no [init [parent _]]]].
  unfold entry. apply Dispatch with (spec := service p xs id token n);
    [reflexivity| |reflexivity|apply can_discharge_reflect; reflexivity].
  unfold start. repeat (split; [assumption|]). exact allowed.
Qed.

Theorem opaque p base xs d id token n impl st old :
  linked weight sig auth (api p xs id token) impl ->
  chain p base xs d -> can_acquire (request p id token) d = true ->
  backed st base -> store_get p st = Some old ->
  exists out actual,
    runs sig impl st d (Invoke 0 n) (VReturnedView id p) ExitReturnedLoan out
      (extend p id token d) actual /\
    uses weight actual = S n /\
    (forall q, store_get q out = store_get q st) /\
    chain p base ((id,token)::xs) (extend p id token d) /\
    eval_cmd sig out (extend p id token d) (CReadView (VReturnedView id p)) =
      Some (VNat old,ExitNormal,out,extend p id token d,eff_read p).
Proof.
  intros link history allowed backing source.
  pose proof (call _ _ _ _ _ _ n history allowed) as client. unfold entry in client.
  destruct (invariant _ _ _ _ history) as [ok [no [init [parent same]]]].
  assert (rep : represented st d).
  { split; [unfold backed; now rewrite same|assumption]. }
  assert (scope : scoped (api p xs id token) (S n) (Invoke 0 n)).
  { exists (service p xs id token n). split; [reflexivity|apply Nat.lt_succ_diag_r]. }
  destruct (execution _ _ _ _ _ _ _ _ _ _ _ _ _ link scope client rep)
    as (v & ex & out & after & actual & ran & _ & _ & [-> ->] & [_ [writes _]] & outside & limit & _).
  destruct (sufficient _ _ _ _ _ link (S n) (S n) (S n) _ scope (le_n _) (le_n _)) as [c [built _]].
  destruct (returned _ _ _ _ _ _ _ (preserve _ _ _ _ _ _ _ _ _ _ ran _ _ built))
    as [q [i [key [rest [-> head]]]]].
  cbn [extend add_loan_entry d_loans view] in head. injection head as <- <- <- <-.
  assert (same_store : forall q, store_get q out = store_get q st).
  { intros q. apply outside. intro member. exact (writes _ member). }
  pose proof (Child _ _ _ _ _ _ history allowed) as next.
  destruct (invariant _ _ _ _ next) as [_ [_ [initialized [can_read _]]]].
  exists out,actual. split; [exact ran|]. split; [cbn [floor ceiling fixed] in limit; lia|].
  split; [exact same_store|]. split; [exact next|].
  cbn [eval_cmd]. cbn [ready] in can_read. now rewrite can_read, initialized, same_store, source.
Qed.

End Reborrow.
