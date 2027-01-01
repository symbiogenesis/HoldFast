(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Lia.
Require Import sync_core source_safety_resources source_safety source_safety_ranges
  source_safety_exclusive lending_loop_lowering lending_loop_resources.
Import ListNotations SyncCore SourceResources SourceSafety ExclusiveChild LendingLoopLowering.

Module LendingCursor.
Local Open Scope nat_scope.
Section Cursor.
Context (sig : Sigma) (p id token : nat).

Definition field := loan p id token.

(* The child remains live for every read and write, including its last
   observation on early return. The caller closes it exactly once. *)
Fixpoint walk steps (stop : bool) st d :=
  match get st d p id token with
  | None => None
  | Some x =>
    match steps with
    | 0 => Some (x,st)
    | S n =>
      let next := N.to_nat (c_increment (N.of_nat x)) in
      match put st d p id token next with
      | None => None
      | Some after => if stop then Some (next,after) else walk n false after d
      end
    end
  end.

Definition invoke steps stop st d :=
  match eval_cmd sig st d (CAcquireLoan field) with
  | Some (_, ExitNormal, start, active, _) =>
    match walk steps stop start active with
    | Some (v, written) =>
      match eval_cmd sig written active (CCloseLoan id) with
      | Some (_, ExitNormal, after, restored, _) => Some (v,after,restored)
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.

Definition stored st bx :=
  store_get p st = Some (N.to_nat (inner_leaf (outer_inner bx))) /\
  store_get (S p) st = Some (N.to_nat (inner_tag (outer_inner bx))) /\
  store_get (S (S p)) st = Some (N.to_nat (outer_flag bx)).

Lemma held steps stop st d bx :
  represented st d -> lookup_init (d_init d) p = Some Init ->
  In field (d_loans d) -> stored st bx ->
  let '(obs,final,_) := walk_cursor_steps steps stop bx in
  exists after,
    walk steps stop st d = Some (N.to_nat obs,after) /\
    represented after d /\ stored after final /\
    (forall q, q <> p -> store_get q after = store_get q st).
Proof.
  revert st bx. induction steps as [|n ih]; intros st bx rep init live data;
    destruct data as [leaf [tag flag]];
    assert (can : permits d p id token = true)
      by (apply (policy _ _ _ _ (proj2 rep)); auto);
    assert (read : get st d p id token =
      Some (N.to_nat (inner_leaf (outer_inner bx)))) by (unfold get; now rewrite can);
    cbn [walk walk_cursor_steps]; rewrite read.
  - exists st. split; [reflexivity|]. split; [exact rep|]. now repeat split.
  - rewrite N2Nat.id, c_increment_wraps.
    set (next := wrap8 (inner_leaf (outer_inner bx) + 1)).
    set (nextbox := mkOuter (mkInner next (inner_tag (outer_inner bx))) (outer_flag bx)).
    destruct (access sig st d p id token (N.to_nat next) rep init live)
      as (old & mid & _ & _ & write & valid & updated & frame & _).
    rewrite write.
    assert (saved : stored mid nextbox).
    { unfold get in updated. rewrite can in updated.
      split; [exact updated|]. split; rewrite frame by lia; assumption. }
    destruct stop.
    + exists mid. split; [reflexivity|]. now split; [|split].
    + specialize (ih mid nextbox valid init live saved).
      destruct (walk_cursor_steps n false nextbox) as [[obs final] cl].
      destruct ih as [after [done [ok [matchbox rest]]]].
      exists after. split; [exact done|]. split; [exact ok|]. split; [exact matchbox|].
      intros q ne. now rewrite rest, frame.
Qed.

Theorem carried steps stop st d bx :
  represented st d -> lookup_init (d_init d) p = Some Init ->
  can_acquire field d = true -> stored st bx ->
  let '(obs,final,cl) := src_walk_cursor steps stop bx in
  cl = CLRestored /\
  c_walk_cursor steps stop bx = Some (obs,outer_bytes final) /\
  exists after,
    invoke steps stop st d = Some (N.to_nat obs,after,d) /\
    represented after d /\ stored after final /\
    (forall q, q <> p -> store_get q after = store_get q st) /\
    get after d p id token = None /\
    (forall n, put after d p id token n = None /\
      eval_cmd sig after d (CWrite p (VNat n)) =
        Some (VUnit,ExitNormal,store_set p n after,d,eff_write p)).
Proof.
  intros rep init allowed data. pose proof (proj2 rep) as ok.
  assert (owned : lookup_owner (d_owners d) p = Some OwnerOwned).
  { unfold can_acquire, field, loan in allowed. cbn [ln_parent ln_shared] in allowed.
    destruct (lookup_owner (d_owners d) p) as [[| |]|]; try reflexivity;
      rewrite Bool.andb_false_r in allowed; discriminate. }
  pose proof (acquire _ _ ok allowed) as active.
  pose proof (held steps stop st (add_loan_entry field d) bx
    (reindex _ _ _ rep active eq_refl) init (or_introl eq_refl) data) as exec.
  pose proof (walk_cursor_steps_invariants steps stop bx) as inv.
  pose proof (c_walk_correct steps 0 steps stop bx eq_refl) as compiled.
  unfold src_walk_cursor. destruct (walk_cursor_steps steps stop bx) as [[obs final] cl].
  destruct exec as [after [done [valid [stored' frame]]]].
  split; [exact (proj1 inv)|]. split; [exact compiled|].
  exists after. split.
  - unfold invoke. cbn [eval_cmd]. rewrite allowed, done.
    pose proof (RangeLoans.close_head _ _ ok allowed) as closed.
    cbn [field loan ln_id] in closed. now rewrite closed.
  - split; [exact (reindex _ _ _ valid ok eq_refl)|].
    split; [exact stored'|]. split; [exact frame|].
    unfold get, put, permits. rewrite init, owned. split; [reflexivity|].
    intro n. split; [reflexivity|]. cbn [eval_cmd]. rewrite owned.
    fold (LendingResources.initialized d p). now rewrite (LendingResources.fixed _ _ init).
Qed.
End Cursor.
End LendingCursor.
