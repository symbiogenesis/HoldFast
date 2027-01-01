(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Lia.
Require Import sync_core source_safety_resources source_safety source_safety_chain
  source_safety_range_call lending_loop_lowering.
Import ListNotations SyncCore SourceResources SourceSafety LendingLoopLowering.

(* [Lending filter](../../docs/language/loan-analysis.md#lending-filtering-loops-with-borrowed-returns).
   A cursor is an offset in the caller's backing store. The logical base
   used to construct a returned descriptor need not equal this offset. *)
Module LendingResources.
Local Open Scope nat_scope.

Definition initialized d p :=
  mkDelta (set_init p Init (d_init d)) (d_owners d) (d_loans d) (d_duties d).

Section Filter.
Variable sig : Sigma.
Variables out id token : nat.

Definition finish_cmd index selected :=
  CSeq (CWrite out (VNat index))
    (match selected with
     | None => CErr 0
     | Some p => CSeq (CAcquireLoan (SharedChain.request p id token)) (CReturnLoan id)
     end).

Definition charge e (result : option (Val * ExitKind * Store * Delta * EffectFootprint)) :=
  match result with
  | Some (v, ex, st, d, rest) => Some (v, ex, st, d, eff_union e rest)
  | None => None
  end.

(* Only the core evaluator can obtain bytes, write them or transfer a loan.
   The driver selects the next command from its result. An extra unit of
   fuel is needed for the final guard even when the range is empty. *)
Fixpoint run fuel cursor i len (accept : bool) st d :=
  match fuel with
  | 0 => None
  | S remaining =>
    if i <? len then
      let p := cursor + i in
      match eval_cmd sig st d (CRead p) with
      | Some (VNat 0, ExitNormal, st1, d1, read) =>
          match eval_cmd sig st1 d1 (CSeq (CWrite p (VNat 9)) CContinue) with
          | Some (_, ExitContinue, st2, d2, write) =>
              charge (eff_union read write) (run remaining cursor (S i) len accept st2 d2)
          | _ => None
          end
      | Some (VNat (S _), ExitNormal, st1, d1, read) =>
          charge read (eval_cmd sig st1 d1 (finish_cmd i (if accept then Some p else None)))
      | _ => None
      end
    else charge eff_empty (eval_cmd sig st d (finish_cmd len None))
  end.

Definition bytes s st := forall j, j < sp_len s ->
  store_get (sp_cursor s + j) st = Some (N.to_nat (span_read s j)).

Record entry s st d : Prop := {
  valid : represented st d;
  clean : NoActiveLocalLoans d;
  unique : NoDup (map fst (d_owners d));
  output : lookup_owner (d_owners d) out = Some OwnerOwned;
  backing : bytes s st;
  cells : forall j, j < sp_len s ->
    let p := sp_cursor s + j in
    p <> out /\ lookup_init (d_init d) p = Some Init /\
    lookup_owner (d_owners d) p = Some OwnerOwned /\
    can_acquire (SharedChain.request p id token) d = true
}.

Definition caller st d p n :=
  let held := SharedChain.extend p id token d in
  let read := CReadView (VReturnedView id p) in
  eval_cmd sig st held read = Some (VNat n,ExitNormal,st,held,eff_read p) /\
  close_loan_in_delta id held = Some d /\
  close_loan_in_delta id d = None /\
  eval_cmd sig st d read = None /\
  forall next,
    eval_cmd sig st held (CWrite p (VNat next)) = None /\
    eval_cmd sig st held (CSeq (CCloseLoan id) (CWrite p (VNat next))) =
      Some (VUnit,ExitNormal,store_set p next st,d,eff_write p).

Definition published s st d k outcome v ex after :=
  match outcome with
  | FErr => v = VNat 0 /\ ex = ExitResultErr /\ after = d
  | FHit view =>
      let p := sp_cursor s + k in
      k < sp_len s /\ view = span_slice_ro s k 1 /\
      v = VReturnedView id p /\ ex = ExitReturnedLoan /\
      after = SharedChain.extend p id token d /\
      caller st d p (N.to_nat (span_read s k))
  end.

Definition final_read s k :=
  if k <? sp_len s then eff_read (sp_cursor s + k) else eff_empty.

Definition footprint s i k :=
  let skipped := seq (sp_cursor s + i) (k - i) in
  mkEffects (skipped ++ eff_reads (final_read s k)) (skipped ++ [out]) [].

Definition realizes before d i res answer :=
  let s := fr_post res in
  exists st k v ex after,
    answer = Some (v,ex,st,after,footprint s i k) /\
    represented st after /\ fr_out_idx res = OutInit k /\
    i <= k <= sp_len s /\ lookup_init (d_init after) out = Some Init /\
    store_get out st = Some k /\ bytes s st /\
    (forall q, q <> out -> (q < sp_cursor s + i \/ sp_cursor s + k <= q) ->
      store_get q st = store_get q before) /\
    published s st (initialized d out) k (fr_outcome res) v ex after.

Lemma fixed d p : lookup_init (d_init d) p = Some Init -> initialized d p = d.
Proof.
  destruct d as [m owners loans duties]. cbn [d_init]. intro known.
  unfold initialized. cbn. f_equal.
  induction m as [|[q s] rest ih]; cbn in *; [discriminate|].
  destruct (p =? q); [now injection known as ->|now rewrite (ih known)].
Qed.

Lemma cleanup ex d : resources d -> NoActiveLocalLoans d ->
  NoDup (map fst (d_owners d)) -> close_non_escaping_loans ex d = Some d.
Proof.
  intros ok no keys. apply (RangeCall.clear_batch ex d [] ok no keys).
  split; constructor.
Qed.

Lemma update s st d i : entry s st d -> i < sp_len s ->
  entry (span_write s i 9) (store_set (sp_cursor s + i) 9 st) d.
Proof.
  intros e lt. destruct (cells _ _ _ e i lt) as [_ [init _]].
  constructor.
  - rewrite <- (fixed _ _ init) at 1. apply SourceSafety.write, (valid _ _ _ e).
  - exact (clean _ _ _ e).
  - exact (unique _ _ _ e).
  - exact (output _ _ _ e).
  - intros j bound. cbn [span_write sp_cursor sp_len] in *.
    destruct (Nat.eq_dec i j) as [->|ne].
    + rewrite store_get_set_eq, span_read_write_same. reflexivity.
    + rewrite store_get_set_neq by lia. rewrite span_read_write_other by assumption.
      exact (backing _ _ _ e j bound).
  - exact (cells _ _ _ e).
Qed.

Lemma resume p st d n :
  represented st d -> NoActiveLocalLoans d ->
  lookup_owner (d_owners d) p = Some OwnerOwned ->
  lookup_init (d_init d) p = Some Init ->
  can_acquire (SharedChain.request p id token) d = true ->
  store_get p st = Some n -> caller st d p n.
Proof.
  intros [_ ok] no own init fresh got.
  pose proof (SharedChain.Root _ _ ok no own init) as root.
  pose proof (SharedChain.transfer _ _ _ _ ok no fresh) as moves.
  destruct (transferred_view_caller_read _ _ _ _ sig st n moves init got)
    as [_ [read _]].
  pose proof (fun n => SharedChain.protection _ _ _ _ _ _ sig st n root fresh) as law.
  destruct (law 0) as [_ [closed [twice [stale _]]]].
  split; [exact read|]. split; [exact closed|]. split; [exact twice|].
  split; [exact stale|]. intro next. split; [exact (proj1 (law next))|].
  cbn [eval_cmd]. rewrite closed, own.
  fold (initialized d p).
  now rewrite (fixed _ _ init).
Qed.

Lemma finish s st d i (hit : bool) :
  entry s st d -> i <= sp_len s -> (hit = true -> i < sp_len s) ->
  realizes st d i
    (mkFilterResult (if hit then FHit (span_slice_ro s i 1) else FErr) s (OutInit i) true)
    (charge (final_read s i)
      (eval_cmd sig st d (finish_cmd i (if hit then Some (sp_cursor s + i) else None)))).
Proof.
  intros e bound present.
  set (st' := store_set out i st). set (d' := initialized d out).
  assert (rep : represented st' d') by (apply SourceSafety.write, (valid _ _ _ e)).
  assert (all : bytes s st').
  { intros j lt. unfold st'. rewrite store_get_set_neq.
    - exact (backing _ _ _ e j lt).
    - exact (proj1 (cells _ _ _ e j lt)). }
  assert (framed : forall q, q <> out -> store_get q st' = store_get q st).
  { intros. now apply store_get_set_neq. }
  assert (idx : store_get out st' = Some i) by apply store_get_set_eq.
  assert (ready : lookup_init (d_init d') out = Some Init) by apply lookup_set_init_eq.
  pose proof (clean _ _ _ e) as clear.
  unfold realizes. cbn [fr_post fr_outcome fr_out_idx finish_cmd eval_cmd].
  rewrite (output _ _ _ e). fold (initialized d out). fold st' d'. destruct hit.
  - specialize (present eq_refl). set (p := sp_cursor s + i).
    destruct (cells _ _ _ e i present) as [ne [init [own fresh]]].
    assert (init' : lookup_init (d_init d') p = Some Init).
    { unfold d', initialized. cbn [d_init]. now rewrite other_init. }
    assert (can : can_acquire (SharedChain.request p id token) d' = true) by exact fresh.
    pose proof (SharedChain.transfer _ _ _ _ (proj2 rep) clear can) as moves.
    cbn [eval_cmd]. rewrite can, moves.
    exists st', i, (VReturnedView id p), ExitReturnedLoan, (SharedChain.extend p id token d').
    split; [unfold footprint, final_read; rewrite Nat.sub_diag; destruct (i <? sp_len s); reflexivity|].
    split.
    + eapply reindex; [exact rep| |reflexivity].
      exact (proj1 (handoff _ _ _ _ (acquire _ _ (proj2 rep) can) moves)).
    + split; [reflexivity|]. split; [lia|]. split; [exact ready|]. split; [exact idx|].
      split; [exact all|]. split; [intros; now apply framed|].
      unfold published. split; [exact present|]. do 4 (split; [reflexivity|]).
      exact (resume _ _ _ _ rep clear own init' can (all i present)).
  - cbn [eval_cmd]. fold d'. rewrite (cleanup _ d' (proj2 rep) clear (unique _ _ _ e)).
    exists st', i, (VNat 0), ExitResultErr, d'.
    split; [unfold footprint, final_read; rewrite Nat.sub_diag; destruct (i <? sp_len s); reflexivity|].
    split; [exact rep|]. split; [reflexivity|]. split; [lia|].
    split; [exact ready|]. split; [exact idx|]. split; [exact all|].
    split; [intros; now apply framed|now repeat split].
Qed.

Lemma carry s st d i res answer :
  sp_cursor (fr_post res) = sp_cursor s ->
  realizes (store_set (sp_cursor s + i) 9 st) d (S i) res answer ->
  let p := sp_cursor s + i in
  realizes st d i res (charge (eff_union (eff_read p) (eff_write p)) answer).
Proof.
  intros cursor (after & k & v & ex & post & done & rep & idx & bound &
    init & got & contents & frame & exit).
  exists after, k, v, ex, post. split.
  { rewrite done. unfold footprint. rewrite cursor.
    replace (k - i) with (S (k - S i)) by lia. rewrite Nat.add_succ_r. reflexivity. }
  split; [exact rep|].
  split; [exact idx|]. split; [lia|]. split; [exact init|]. split; [exact got|].
  split; [exact contents|]. split; [|exact exit].
  intros q ne away. rewrite frame by (assumption || lia). apply store_get_set_neq. lia.
Qed.

Lemma body s st d i : entry s st d -> i < sp_len s ->
  let p := sp_cursor s + i in
  eval_cmd sig st d (CRead p) =
    Some (VNat (N.to_nat (span_read s i)), ExitNormal, st, d, eff_read p) /\
  eval_cmd sig st d (CSeq (CWrite p (VNat 9)) CContinue) =
    Some (VUnit, ExitContinue, store_set p 9 st, d, eff_write p).
Proof.
  intros e lt p. destruct (cells _ _ _ e i lt) as [_ [init [own _]]].
  unfold p. split.
  - cbn [eval_cmd]. unfold owner_can_read. now rewrite own, init, (backing _ _ _ e i lt).
  - cbn [eval_cmd]. rewrite own. cbn [eval_cmd]. fold (initialized d (sp_cursor s + i)).
    rewrite (fixed _ _ init), (cleanup _ _ (proj2 (valid _ _ _ e)) (clean _ _ _ e) (unique _ _ _ e)).
    reflexivity.
Qed.

Lemma simulate fuel s i st d accept :
  entry s st d -> i + fuel = sp_len s ->
  realizes st d i (lending_filter_loop fuel i (sp_len s) accept s (sp_len s))
    (run (S fuel) (sp_cursor s) i (sp_len s) accept st d).
Proof.
  revert s i st. induction fuel as [|fuel ih]; intros s i st e size.
  - replace i with (sp_len s) by lia. cbn [lending_filter_loop run]. rewrite Nat.ltb_irrefl.
    pose proof (finish _ _ _ _ false e (Nat.le_refl _) ltac:(discriminate)) as done.
    unfold final_read in done. rewrite Nat.ltb_irrefl in done.
    exact done.
  - assert (lt : i < sp_len s) by lia.
    destruct (body _ _ _ _ e lt) as [read step].
    cbn [lending_filter_loop]. unfold run at 1. fold run.
    rewrite (proj2 (Nat.ltb_lt _ _) lt), read.
    destruct (span_read s i) as [|n] eqn:value.
    + cbn [N.eqb N.to_nat]. rewrite step.
      apply (carry s).
      * pose proof (lending_filter_loop_preserves_descriptor fuel (S i) (sp_len s)
          accept (span_write s i 9) (sp_len s)) as desc.
        unfold span_descriptor in desc. cbn [span_write sp_cursor] in desc. congruence.
      * apply (ih _ _ _ (update _ _ _ _ e lt)). cbn [span_write sp_len]. lia.
    + destruct (N.to_nat (N.pos n)) as [|v] eqn:nonzero; [lia|].
      pose proof (finish _ _ _ i accept e (Nat.lt_le_incl _ _ lt) (fun _ => lt)) as done.
      unfold final_read in done. rewrite (proj2 (Nat.ltb_lt _ _) lt) in done.
      destruct accept; exact done.
Qed.

Theorem correspondence s start accept st d :
  entry s st d -> start <= sp_len s ->
  let res := src_lending_filter s start accept in
  c_lending_filter s start accept = Some (encode_filter_result res) /\
  realizes st d start res
    (run (S (sp_len s - start)) (sp_cursor s) start (sp_len s) accept st d).
Proof.
  intros e bound res. split; [apply c_filter_for_correct; lia|].
  apply simulate; [exact e|lia].
Qed.

(* The final guard or selected element costs one visit. A shorter
   replay cannot be confused with a returned error. *)
Theorem budget fuel s i st d accept k n :
  entry s st d -> i + fuel = sp_len s ->
  fr_out_idx (lending_filter_loop fuel i (sp_len s) accept s (sp_len s)) = OutInit k ->
  run n (sp_cursor s) i (sp_len s) accept st d =
    if k - i <? n then run (S fuel) (sp_cursor s) i (sp_len s) accept st d else None.
Proof.
  revert s i st n. induction fuel as [|f ih]; intros s i st [|n] e size idx;
    try reflexivity.
  - injection idx as <-. rewrite (proj2 (Nat.ltb_lt (sp_len s - i) (S n)) ltac:(lia)).
    cbn [run]. rewrite (proj2 (Nat.ltb_ge i (sp_len s)) ltac:(lia)). reflexivity.
  - assert (lt : i < sp_len s) by lia.
    destruct (body _ _ _ _ e lt) as [read step].
    cbn [lending_filter_loop] in idx. unfold run at 1 2. fold run.
    rewrite (proj2 (Nat.ltb_lt _ _) lt) in idx |- *. rewrite read.
    destruct (span_read s i) as [|v] eqn:value.
    + cbn [N.eqb N.to_nat] in idx |- *. rewrite step.
      pose proof (update _ _ _ _ e lt) as more.
      assert (len : S i + f = sp_len (span_write s i 9)) by (cbn [span_write sp_len]; lia).
      pose proof (ih _ _ _ n more len idx) as next.
      cbn [span_write sp_len sp_cursor] in next.
      destruct (simulate f _ _ _ _ accept more len)
        as (post & j & _ & _ & _ & _ & _ & selected & bound & _).
      cbn [span_write sp_len] in selected. rewrite idx in selected. injection selected as <-.
      rewrite next. destruct (Nat.ltb_spec (k - S i) n), (Nat.ltb_spec (k - i) (S n));
        try reflexivity; lia.
    + destruct (N.to_nat (N.pos v)) eqn:nz; [lia|].
      destruct accept; injection idx as <-; rewrite Nat.sub_diag; reflexivity.
Qed.

End Filter.

Module Trial.
Definition initial := mkDelta [(2,Init);(3,Init)]
  [(1,OwnerOwned);(2,OwnerOwned);(3,OwnerOwned)] [] [].
Definition input := [(2,0);(3,7)].
Definition span := mkSpan (fun p => if p =? 3 then 7%N else 0%N) 2 40 2 true true true.

Theorem inhabited : entry 1 4 5 span input initial.
Proof.
  constructor.
  - split.
    + intros [|[|[|[|p]]]] init; cbn in init; try discriminate; eexists; reflexivity.
    + constructor; [constructor|constructor|constructor|constructor| |].
      * intros x no. inversion no.
      * intros x y no. inversion no.
  - intros x no. inversion no.
  - cbn. repeat constructor; cbn; intuition discriminate.
  - reflexivity.
  - intros [|[|j]] lt; try reflexivity. cbn in lt. lia.
  - intros [|[|j]] lt; cbn in *; try lia; repeat split; discriminate.
Qed.

Definition inspect fuel st d := run (mkSigma []) 1 4 5 fuel 2 0 2 true st d.

Example handoff_and_controls :
  inspect 2 input initial =
    Some (VReturnedView 4 3, ExitReturnedLoan, [(2,9);(3,7);(1,1)],
      SharedChain.extend 3 4 5 (initialized initial 1), mkEffects [2;3] [2;1] []) /\
  inspect 1 input initial = None /\
  inspect 2 [(2,0)] initial = None /\
  inspect 2 input (SharedChain.extend 2 6 7 initial) = None /\
  inspect 2 input (SharedChain.extend 1 6 7 initial) = None /\
  inspect 2 input (SharedChain.extend 3 4 7 initial) = None /\
  inspect 2 input (SharedChain.extend 3 6 5 initial) = None.
Proof. repeat split; reflexivity. Qed.
End Trial.
End LendingResources.
