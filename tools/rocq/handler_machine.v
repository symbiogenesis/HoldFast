(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_async_laws handler_choice.
Import ListNotations HandlerAsyncLaws HandlerChoice.

(* [Handler lowering](../../docs/extensions/handlers-async.md#proof-and-admission-obligations)
   for [nested snapshot choices](../../docs/extensions/graded-foundation.md#snapshot-choice-replay).
   The instruction stream carries neither source grades nor invocation IDs.
   A PC is represented by the suffix beginning at that instruction. *)
Module HandlerMachine.

Definition push_code (reply : option bool) : nat :=
  match reply with None => 0 | Some false => 1 | Some true => 2 end.

Fixpoint compile (t : Tree) reply :=
  push_code reply ::
  match t with
  | Call => [4; 6]
  | Dispose => [5; 6]
  | Choose a b => 3 :: compile a (Some false) ++ compile b (Some true) ++ [6]
  end.

Definition Stack := list (Handle * option bool).
Definition prefix (reply : option bool) (history : list bool) :=
  match reply with None => history | Some b => b :: history end.

Fixpoint replies (stack : Stack) : list bool :=
  match stack with [] => [] | (_, r) :: rest => prefix r (replies rest) end.

Record Registers := regs { slots : Stack; next : nat }.
Definition Result := option (Registers * list Event).

Definition enter capacity last (reply : option bool) state :=
  let stack := slots state in
  let serial := next state in
  let h := mkHandle (length stack) serial in
  if (length stack <? capacity) && (serial <=? last)
  then Some (regs ((h, reply) :: stack) (S serial), Enter h) else None.

Definition step capacity last snapshot (op : nat) state :=
  match op with
  | 0 => enter capacity last None state
  | 1 => enter capacity last (Some false) state
  | 2 => enter capacity last (Some true) state
  | _ =>
    match slots state with
    | [] => None
    | (h, _) :: rest =>
      match op with
      | 3 => Some (state, Branch)
      | 4 => Some (state, Evaluate (rev (replies (slots state))) (sum_nat snapshot))
      | 5 => Some (state, Drop)
      | 6 => Some (regs rest (next state), Leave h)
      | _ => None
      end
    end
  end.

Definition prepend (trace : list Event) (result : Result) : Result :=
  match result with
  | Some (s, events) => Some (s, trace ++ events)
  | None => None
  end.

Fixpoint execute capacity last snapshot state code : Result :=
  match code with
  | [] => Some (state, [])
  | op :: rest =>
    match step capacity last snapshot op state with
    | None => None
    | Some (s, e) => prepend [e] (execute capacity last snapshot s rest)
    end
  end.

Lemma compose a b r : prepend a (prepend b r) = prepend (a ++ b) r.
Proof. destruct r as [[s es]|]; cbn [prepend]; [now rewrite app_assoc|reflexivity]. Qed.

Lemma push capacity last reply snapshot stack serial :
  length stack < capacity ->
  serial <= last ->
  let h := mkHandle (length stack) serial in
  step capacity last snapshot (push_code reply) (regs stack serial) =
  Some (regs ((h, reply) :: stack) (S serial), Enter h).
Proof.
  intros Space Fresh. apply Nat.ltb_lt in Space. apply Nat.leb_le in Fresh.
  destruct reply as [[]|]; unfold push_code, step, enter; cbn [slots next];
    now rewrite Space, Fresh.
Qed.

Theorem instruction_count tree reply :
  length (compile tree reply) = 3 * frames tree.
Proof.
  revert reply. induction tree as [| |a A b B]; intro reply;
    cbn [compile length frames]; try reflexivity.
  rewrite !length_app, A, B. cbn [length]. lia.
Qed.

(* All earlier slots and their histories survive, even when a nested
   invocation uses the very same slot as an earlier sibling. *)
Theorem simulate tree capacity last snapshot :
  forall stack serial reply tail,
  length stack + height tree <= capacity ->
  serial + frames tree <= S last ->
  execute capacity last snapshot (regs stack serial) (compile tree reply ++ tail) =
  prepend (run tree snapshot (length stack) serial (prefix reply (replies stack)))
    (execute capacity last snapshot (regs stack (serial + frames tree)) tail).
Proof.
  induction tree as [| |a A b B]; intros stack serial reply tail Space Fresh;
    cbn [height frames] in Space, Fresh;
    cbn [compile app execute run];
    rewrite push by lia;
    cbn [execute step slots next replies frames];
    try solve [rewrite !compose, Nat.add_1_r; reflexivity].
  rewrite <- !app_assoc.
  rewrite A by (cbn [length]; lia).
  rewrite B by (cbn [length]; lia).
  cbn [app execute step slots next replies length prefix].
  replace (S serial + frames a + frames b) with (serial + S (frames a + frames b)) by lia.
  rewrite !compose. now rewrite <- !app_assoc.
Qed.

Theorem lowered tree capacity last snapshot first :
  height tree <= capacity ->
  first + frames tree <= S last ->
  execute capacity last snapshot (regs [] first) (compile tree None) =
    Some (regs [] (first + frames tree), run tree snapshot 0 first []).
Proof.
  intros Space Fresh.
  pose proof (simulate tree capacity last snapshot [] first None [] Space Fresh) as H.
  rewrite app_nil_r in H. cbn [execute prefix replies length prepend] in H.
  now rewrite app_nil_r in H.
Qed.

(* Restart from any instruction boundary with the saved registers and the
   unexecuted suffix. No prefix effect is repeated. *)
Theorem resume capacity last snapshot before after state middle trace :
  execute capacity last snapshot state before = Some (middle, trace) ->
  execute capacity last snapshot state (before ++ after) =
    prepend trace (execute capacity last snapshot middle after).
Proof.
  revert state trace. induction before as [|op rest IH]; intros state trace E.
  - cbn [execute] in E. inversion E; subst. cbn [app].
    destruct (execute capacity last snapshot middle after) as [[s es]|]; reflexivity.
  - cbn [app execute] in *.
    destruct (step capacity last snapshot op state) as [[s event]|]; [|discriminate].
    destruct (execute capacity last snapshot s rest) as [[s' events]|] eqn:M; [|discriminate].
    inversion E; subst. rewrite (IH _ _ M), compose. reflexivity.
Qed.

Lemma split_execution capacity last snapshot before after state final trace :
  execute capacity last snapshot state (before ++ after) = Some (final, trace) ->
  exists saved first second,
    execute capacity last snapshot state before = Some (saved, first) /\
    execute capacity last snapshot saved after = Some (final, second) /\
    trace = first ++ second /\ length first = length before.
Proof.
  revert state trace. induction before as [|op rest IH]; intros state trace E.
  - exists state, [], trace. repeat split; assumption.
  - cbn [app execute] in E.
    destruct (step capacity last snapshot op state) as [[s event]|] eqn:Step; [|discriminate].
    destruct (execute capacity last snapshot s (rest ++ after)) as [[s' es]|] eqn:M; [|discriminate].
    inversion E; subst.
    destruct (IH _ _ M) as [saved [first [second [L [R [T N]]]]]].
    exists saved, (event :: first), second. cbn [execute]. rewrite Step, L, T.
    repeat split; try assumption. cbn [length]. now rewrite N.
Qed.

Theorem every_cut tree capacity last snapshot first cut :
  height tree <= capacity ->
  first + frames tree <= S last ->
  cut <= 3 * frames tree ->
  let code := compile tree None in
  let trace := run tree snapshot 0 first [] in
  exists saved,
    execute capacity last snapshot (regs [] first) (firstn cut code) =
      Some (saved, firstn cut trace) /\
    execute capacity last snapshot saved (skipn cut code) =
      Some (regs [] (first + frames tree), skipn cut trace).
Proof.
  intros Space Fresh Bound code trace.
  assert (E : execute capacity last snapshot (regs [] first)
      (firstn cut code ++ skipn cut code) = Some (regs [] (first + frames tree), trace)).
  { rewrite firstn_skipn. now apply lowered. }
  destruct (split_execution _ _ _ _ _ _ _ _ E) as [saved [p [q [L [R [T N]]]]]].
  rewrite length_firstn in N. unfold code in N.
  rewrite instruction_count, Nat.min_l in N by exact Bound.
  exists saved. rewrite T, firstn_app, skipn_app, <- N.
  rewrite firstn_all, skipn_all, Nat.sub_diag, app_nil_r, N. exact (conj L R).
Qed.

(* A deep choice in each callback argument re-enters the remaining
   arguments twice. The operation clause adds both return values. *)
Fixpoint expand arity :=
  match arity with 0 => Call | S n => Choose (expand n) (expand n) end.

Fixpoint source_result arity snapshot :=
  match arity with
  | 0 => sum_nat snapshot
  | S n => source_result n snapshot + source_result n snapshot
  end.

Definition contribution e := match e with Evaluate _ n => n | _ => 0 end.

Theorem combining_replies arity snapshot depth serial history :
  total contribution (run (expand arity) snapshot depth serial history) =
    source_result arity snapshot /\
  demand (expand arity) = 2 ^ arity.
Proof.
  revert depth serial history.
  induction arity as [|n IH]; intros depth serial history.
  - cbn [expand run source_result]. rewrite !total_cons.
    cbn [contribution total sum_nat map fold_right]. split; [lia|reflexivity].
  - cbn [expand run demand source_result]. rewrite !total_cons, !total_app.
    destruct (IH (S depth) (S serial) (false :: history)) as [L D].
    destruct (IH (S depth) (S serial + frames (expand n)) (true :: history)) as [R _].
    rewrite L, R, D, Nat.pow_succ_r'. split; [|lia].
    cbn [contribution total sum_nat map fold_right]. lia.
Qed.

Theorem source_execution arity capacity last snapshot first :
  height (expand arity) <= capacity ->
  first + frames (expand arity) <= S last ->
  exists events,
    execute capacity last snapshot (regs [] first) (compile (expand arity) None) =
      Some (regs [] (first + frames (expand arity)), events) /\
    total contribution events = source_result arity snapshot /\
    total calls events = 2 ^ arity.
Proof.
  intros Space Fresh. eexists. split; [apply lowered; eassumption|].
  rewrite (proj1 (execution_cost _ _ _ _ _)). apply combining_replies.
Qed.

End HandlerMachine.
