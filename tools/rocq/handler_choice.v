(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_async_laws graded_domains.
Import ListNotations HandlerAsyncLaws.

(* [Graded callbacks](../../docs/extensions/graded-foundation.md#graded-callback-and-shared-service-join)
   over a frozen environment. A copy retains no mutable cell reference. *)
Module HandlerChoice.

Inductive Tree := Call | Dispose | Choose (on_false on_true : Tree).

Fixpoint demand tree :=
  match tree with
  | Call => 1
  | Dispose => 0
  | Choose a b => demand a + demand b
  end.

Fixpoint frames tree :=
  match tree with
  | Choose a b => S (frames a + frames b)
  | _ => 1
  end.

Fixpoint height tree :=
  match tree with
  | Choose a b => S (Nat.max (height a) (height b))
  | _ => 1
  end.

Inductive Event :=
| Enter (inv : Handle)
| Branch
| Evaluate (replies : list bool) (answer : nat)
| Drop
| Leave (inv : Handle).

(* Slots are assigned by depth. Finish the false arm before reusing its slot.
   The monotonically increasing invocation identity never reuses a token. *)
Fixpoint run tree snapshot depth serial history :=
  let h := mkHandle depth serial in
  Enter h ::
  match tree with
  | Call => [Evaluate (rev history) (sum_nat snapshot); Leave h]
  | Dispose => [Drop; Leave h]
  | Choose a b =>
      Branch :: run a snapshot (S depth) (S serial) (false :: history) ++
      run b snapshot (S depth) (S serial + frames a) (true :: history) ++ [Leave h]
  end.

Definition calls (e : Event) := match e with Evaluate _ _ => 1 | _ => 0 end.
Definition charge (bytes : nat) (e : Event) :=
  match e with Evaluate _ _ => S bytes | _ => 1 end.
Definition total f (trace : list Event) := sum_nat (map f trace).

Lemma total_app f a b : total f (a ++ b) = total f a + total f b.
Proof.
  unfold total, sum_nat. rewrite map_app.
  induction (map f a) as [|x xs IH]; cbn; [reflexivity|]. rewrite IH. lia.
Qed.

Lemma total_cons f e es : total f (e :: es) = f e + total f es.
Proof. reflexivity. Qed.

Theorem execution_cost tree snapshot depth serial history :
  let events := run tree snapshot depth serial history in
  total calls events = demand tree /\
  total (charge (length snapshot)) events = 3 * frames tree + demand tree * length snapshot.
Proof.
  revert depth serial history.
  induction tree as [| |a A b B]; intros depth serial history.
  - cbn [run total charge calls sum_nat map fold_right demand frames]. lia.
  - split; reflexivity.
  - destruct (A (S depth) (S serial) (false :: history)) as [Ac Aw].
    destruct (B (S depth) (S serial + frames a) (true :: history)) as [Bc Bw].
    cbn [run]. repeat rewrite total_cons. repeat rewrite total_app. rewrite Ac, Aw, Bc, Bw.
    cbn [total calls charge sum_nat map fold_right demand frames].
    rewrite Nat.mul_add_distr_r. lia.
Qed.

Definition peak (events : list Event) :=
  fold_right (fun e n => match e with Enter h => Nat.max (S (h_slot h)) n | _ => n end) 0 events.

Lemma peak_app a b : peak (a ++ b) = Nat.max (peak a) (peak b).
Proof.
  induction a as [|e a IH]; [reflexivity|].
  destruct e; cbn [app peak fold_right]; try exact IH.
  unfold peak in IH. now rewrite IH, Nat.max_assoc.
Qed.

Theorem peak_is_height tree snapshot depth serial history :
  peak (run tree snapshot depth serial history) = depth + height tree.
Proof.
  revert depth serial history.
  induction tree as [| |a A b B]; intros depth serial history;
    cbn [run height peak fold_right h_slot]; try lia.
  fold peak. rewrite !peak_app, A, B. cbn [peak fold_right]. lia.
Qed.

Definition same (a b : Handle) :=
  (h_slot a =? h_slot b) && (h_inc a =? h_inc b).

Fixpoint walk capacity (stack : list Handle) (trace : list Event) : option (list Handle) :=
  match trace with
  | [] => Some stack
  | Enter h :: rest =>
      if (h_slot h =? length stack) && (h_slot h <? capacity)
      then walk capacity (h :: stack) rest else None
  | Leave h :: rest =>
      match stack with
      | top :: below => if same h top then walk capacity below rest else None
      | [] => None
      end
  | _ :: rest => walk capacity stack rest
  end.

Theorem stable_slots tree snapshot capacity :
  forall stack depth serial history tail,
    length stack = depth ->
    depth + height tree <= capacity ->
    walk capacity stack (run tree snapshot depth serial history ++ tail) =
      walk capacity stack tail.
Proof.
  induction tree as [| |a A b B]; intros stack depth serial history tail L Space;
    cbn [height] in Space;
    assert (Fits : (depth <? capacity) = true) by (apply Nat.ltb_lt; lia);
    cbn [run app walk same h_slot h_inc];
    rewrite L, !Nat.eqb_refl, Fits; cbn [andb walk same h_slot h_inc];
    try (unfold same; rewrite !Nat.eqb_refl; reflexivity).
  rewrite <- !app_assoc.
  rewrite (A _ (S depth)), (B _ (S depth)); cbn [length]; try lia.
  cbn [app walk]. unfold same. now rewrite !Nat.eqb_refl.
Qed.

Fixpoint captured (g : CaptureGraph) :=
  match g with
  | CGLeaf env => env
  | CGClosure env body | CGHandler env body => env ++ captured body
  | CGCont k body => k_delta k ++ captured body
  end.

Definition scoped_capture scope g :=
  forallb (fun r => match r with RKSharedCap c => cap_in_list c scope | _ => false end)
    (captured g).

Lemma shared_only d :
  delta_dup_admissible d = true -> exclusive_ids d = [].
Proof.
  induction d as [|r d IH]; [reflexivity|].
  destruct r; cbn; try discriminate. apply IH.
Qed.

Theorem no_exclusive_capture g :
  dup_admissible g = true -> exclusive_ids (captured g) = [].
Proof.
  induction g; cbn; [apply shared_only|..]; intro H;
    apply andb_true_iff in H as [A B].
  - rewrite exclusive_ids_app, (shared_only _ A). cbn. auto.
  - rewrite exclusive_ids_app, (shared_only _ A). cbn. auto.
  - apply andb_true_iff in A as [Outer Inner].
    rewrite exclusive_ids_app, (shared_only _ Outer). cbn. auto.
Qed.

Definition opened (events : list Event) :=
  flat_map (fun e => match e with Enter h => [h] | _ => [] end) events.

Theorem ordered_invocations tree snapshot depth serial history :
  map h_inc (opened (run tree snapshot depth serial history)) = seq serial (frames tree).
Proof.
  revert depth serial history.
  induction tree as [| |a A b B]; intros depth serial history; try reflexivity.
  cbn [run opened flat_map app map h_inc frames seq].
  rewrite !flat_map_app, !map_app. fold opened.
  rewrite A, B, seq_app. cbn [opened flat_map map app]. now rewrite app_nil_r.
Qed.

Definition invocation_delta (g : CaptureGraph) (h : Handle) :=
  RKUniqueToken (h_inc h) :: captured g.

Lemma local_tokens g handles :
  dup_admissible g = true ->
  exclusive_ids (flat_map (invocation_delta g) handles) = map h_inc handles.
Proof.
  intros H. induction handles as [|h handles IH]; [reflexivity|].
  cbn [flat_map invocation_delta map app exclusive_ids res_exclusive_id].
  rewrite exclusive_ids_app, (no_exclusive_capture _ H). now rewrite IH.
Qed.

(* Even the union over the entire history is separated from the untouched
   outer owners, loans, allowance and verdicts. *)
Theorem fresh_deltas g outside tree snapshot depth serial history :
  dup_admissible g = true ->
  wf_delta outside ->
  forallb (fun id => id <? serial) (exclusive_ids outside) = true ->
  wf_delta (outside ++ flat_map (invocation_delta g)
    (opened (run tree snapshot depth serial history))).
Proof.
  intros Dup Outer Older. unfold wf_delta.
  rewrite exclusive_ids_app, (local_tokens _ _ Dup), ordered_invocations.
  apply nodup_app_join; [exact Outer|apply seq_NoDup|].
  intros id I J. apply in_seq in J.
  apply forallb_forall with (x := id) in Older; [|exact I].
  apply Nat.ltb_lt in Older. lia.
Qed.

Definition granted (exact : bool) (used allowance : nat) :=
  if exact then @GradedDomains.allowsb GradedDomains.NatExact used allowance
  else @GradedDomains.allowsb GradedDomains.NatBound used allowance.

Theorem summary_sound tree snapshot serial exact allowance work capacity last :
  granted exact (demand tree) allowance = true ->
  3 * frames tree + demand tree * length snapshot <= work ->
  height tree <= capacity ->
  serial + frames tree <= S last ->
  let events := run tree snapshot 0 serial [] in
  (if exact then total calls events = allowance else total calls events <= allowance) /\
  total (charge (length snapshot)) events <= work /\
  peak events <= capacity /\
  walk capacity [] events = Some [] /\
  Forall (fun h => h_inc h <= last) (opened events).
Proof.
  intros Grade Work Space Fresh. cbn zeta.
  destruct (execution_cost tree snapshot 0 serial []) as [C W].
  rewrite C, W, peak_is_height. repeat split; try assumption.
  - destruct exact; cbn [granted] in *.
    + apply Nat.eqb_eq. exact Grade.
    + apply Nat.leb_le. exact Grade.
  - pose proof (stable_slots tree snapshot capacity [] 0 serial [] [] eq_refl Space) as H.
    now rewrite app_nil_r in H.
  - apply Forall_forall. intros h I.
    apply (in_map h_inc) in I. rewrite ordered_invocations in I. apply in_seq in I. lia.
Qed.

End HandlerChoice.
