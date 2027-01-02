(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith.
Require Import streaming_checksum HoldFastDigestSubject.

(* [The replay](../test_holdfast_structural_induction.py) supplies aliases
   for the checked library and importing client, with no hand-written bodies. *)
Module ChunkHistory.
Import StreamingChecksumModel.

Fixpoint chain (l : list N) : hfChain nat :=
  match l with
  | nil => hfEmpty nat tt
  | x :: xs => hfLink nat (N.to_nat x) (chain xs)
  end.

Fixpoint batches (ls : list (list N)) : hfChain (hfChain nat) :=
  match ls with
  | nil => hfEmpty (hfChain nat) tt
  | x :: xs => hfLink (hfChain nat) (chain x) (batches xs)
  end.

Lemma append_spec l r :
  hfAppend nat (chain l) (chain r) = chain (l ++ r).
Proof.
  induction l as [|x xs IH]. reflexivity.
  change (hfLink nat (N.to_nat x) (hfAppend nat (chain xs) (chain r)) =
          hfLink nat (N.to_nat x) (chain (xs ++ r))).
  now rewrite IH.
Qed.

Lemma flatten_spec chunks :
  hfFlatten nat (batches chunks) = chain (concat chunks).
Proof.
  induction chunks as [|x xs IH]. reflexivity.
  change (hfAppend nat (chain x) (hfFlatten nat (batches xs)) = chain (x ++ concat xs)).
  now rewrite IH, append_spec.
Qed.

Lemma step_spec s b : hfStep (N.to_nat s) (N.to_nat b) = N.to_nat (step s b).
Proof.
  unfold step. rewrite N2Nat.inj_mod, N2Nat.inj_add, N2Nat.inj_mod, N2Nat.inj_mul.
  reflexivity.
Qed.

Lemma update_spec state l :
  hfUpdate (N.to_nat state) (chain l) = N.to_nat (update state l).
Proof.
  revert state. induction l as [|x xs IH]; intro s. reflexivity.
  change (hfUpdate (hfStep (N.to_nat s) (N.to_nat x)) (chain xs) =
          N.to_nat (update (step s x) xs)).
  now rewrite step_spec, IH.
Qed.

Lemma chunks_spec state ls :
  hfFold nat (hfChain nat) hfUpdate (N.to_nat state) (batches ls) =
  N.to_nat (fold_left update ls state).
Proof.
  revert state. induction ls as [|x xs IH]; intro s. reflexivity.
  change (hfFold nat (hfChain nat) hfUpdate (hfUpdate (N.to_nat s) (chain x)) (batches xs) =
          N.to_nat (fold_left update xs (update s x))).
  now rewrite update_spec, IH.
Qed.

(* Each goal is the type of the [inventory proof](../../rocq/streaming_checksum.v).
   Only its statement is used. *)
Definition from_empty : ltac:(let t := type of update_empty in exact t).
Proof.
  intro s. apply N2Nat.inj. rewrite <- update_spec. exact (hfEmptyUpdate (N.to_nat s)).
Qed.

Definition from_resume : ltac:(let t := type of update_app in exact t).
Proof.
  intros s l r. apply N2Nat.inj. rewrite <- !update_spec, <- append_spec.
  exact (hfFoldAppend nat nat hfStep (N.to_nat s) (chain l) (chain r)).
Qed.

Definition from_partition : ltac:(let t := type of update_partition in exact t).
Proof.
  intros ls s. apply N2Nat.inj. rewrite <- chunks_spec, <- update_spec, <- flatten_spec.
  exact (hfFoldFlatten nat nat hfStep (N.to_nat s) (batches ls)).
Qed.

Definition from_history : ltac:(let t := type of update_preserves_history in exact t).
Proof.
  unfold represents. intros seed state history chunks H. apply N2Nat.inj.
  rewrite <- chunks_spec, <- update_spec, <- append_spec, <- flatten_spec.
  apply hfPreserveHistory. now rewrite update_spec, H.
Qed.

End ChunkHistory.
