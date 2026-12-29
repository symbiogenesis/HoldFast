(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_request handler_reactions handler_storage.
Import ListNotations HandlerRequest HandlerReactions.

(* [Control delivery](../../docs/extensions/handlers-async.md#cancellation-commit-and-all-exits)
   can depend on every prior event and the current PC. Abstracting it by one
   answer per site requires that no path ask the same question twice. *)
Module HandlerDelivery.

Fixpoint absent i t :=
  match t with
  | Stop _ => true
  | Emit _ k => absent i k
  | Ask j l r => negb (i =? j) && absent i l && absent i r
  end.

Fixpoint single t :=
  match t with
  | Stop _ => true
  | Emit _ k => single k
  | Ask i l r => absent i l && absent i r && single l && single r
  end.

Definition Oracle := State -> Answers.

Fixpoint drive (o : Oracle) n s : State :=
  match n with 0 => s | S k => drive o k (step (o s) s) end.

Definition agrees o a s n :=
  forall k, k <= n -> drive o k s = run a k s.

Definition patch i b (a : Answers) : Answers :=
  fun j => if i =? j then b else a j.

Lemma unused i b a t :
  absent i t = true ->
  forall n tail log ticks,
  let s := Running (lower t ++ tail) log ticks in
  run (patch i b a) n s = run a n s.
Proof.
  induction t as [r|e k IH|j l L r R]; intros H [|n] tail log ticks;
    cbn [run step lower app]; try reflexivity.
  - induction n; cbn; auto.
  - apply IH, H.
  - cbn in H. repeat rewrite andb_true_iff in H.
    destruct H as [[N HL] HR]. apply negb_true_iff in N.
    unfold patch at 2. rewrite N, <- app_assoc. destruct (a j).
    + apply L, HL.
    + rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. apply R, HR.
Qed.

(* A single assignment explains ALL prefixes, including the PC and cost at
   each poll. The oracle remains free to choose an answer only at the visit. *)
Theorem freeze o t :
  single t = true ->
  forall n tail log ticks, exists a,
    agrees o a (Running (lower t ++ tail) log ticks) n.
Proof.
  induction t as [r|e k IH|i l L r R]; intros H [|n] tail log ticks.
  all: try solve [exists (fun _ => false); intros [|depth] K; [reflexivity|lia]].
  - exists (fun _ => false). intros [|k] K; [reflexivity|].
    cbn [drive lower step app run]. clear K. induction k; cbn; auto.
  - destruct (IH H n tail (log ++ [e]) (ticks + charge e)) as [a A].
    exists a. intros [|m] M; [reflexivity|]. apply A. lia.
  - cbn [single] in H. repeat rewrite andb_true_iff in H.
    destruct H as [[[NL NR] SL] SR].
    pose (s := Running (lower (Ask i l r) ++ tail) log ticks).
    destruct (o s i) eqn:E; unfold s in E; cbn [lower app] in E.
    + destruct (L SL n (lower r ++ tail) log (S ticks)) as [a A].
      exists (patch i true a). intros [|m] M; [reflexivity|].
      cbn [drive step lower app run]. unfold patch at 2.
      rewrite E, Nat.eqb_refl, <- app_assoc. rewrite unused by exact NL. apply A. lia.
    + destruct (R SR n tail log (S ticks)) as [a A].
      exists (patch i false a). intros [|m] M; [reflexivity|].
      cbn [drive step lower app run]. unfold patch at 2.
      rewrite E, Nat.eqb_refl, <- app_assoc, skipn_app, skipn_all, Nat.sub_diag.
      cbn [app skipn]. rewrite unused by exact NR. apply A. lia.
Qed.

Definition start := Running (lower request) [] 0.
Definition fuel := length (lower request).

Theorem all_prefixes o : exists a, agrees o a start fuel.
Proof.
  destruct (freeze o request eq_refl fuel [] [] 0) as [a A].
  rewrite app_nil_r in A. now exists a.
Qed.

Theorem adaptive_exits x y o :
  match drive o fuel start with
  | Running _ _ _ => False
  | Halted r es ticks =>
      follows Dormant es r /\ HandlerStorage.returns x y r
        (fold_left (HandlerStorage.update x y) es HandlerStorage.empty) /\
      ticks <= bound request
  end.
Proof.
  destruct (all_prefixes o) as [a A]. rewrite A by lia.
  pose proof (resource_exits a) as H. fold fuel start in H.
  destruct (run a fuel start) as [|r es t]; [contradiction|].
  destruct H as [P T]. split; [exact P|]. split; [now apply HandlerStorage.returned|exact T].
Qed.

Example duplicate_site :
  single (Ask 0 (Emit ParkHelper (Ask 0 (Stop Success) (Stop Cancelled))) (Stop Held)) = false.
Proof. reflexivity. Qed.

End HandlerDelivery.
