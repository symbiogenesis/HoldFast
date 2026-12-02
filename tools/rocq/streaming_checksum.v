(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith.

(* Rolling byte state from [the example](../../examples/streaming_checksum.hf). *)
Module StreamingChecksumModel.

Definition step (state octet : N) : N := ((state * 31) mod 256 + octet) mod 256.

Definition update (state : N) (chunk : list N) : N := fold_left step chunk state.

Definition represents (seed state : N) (accepted : list N) : Prop :=
  state = update seed accepted.

Theorem update_empty : forall state, update state nil = state.
Proof. reflexivity. Qed.

Theorem update_app : forall state left right,
    update state (left ++ right) = update (update state left) right.
Proof.
  intros state left right.
  unfold update.
  apply fold_left_app.
Qed.

Theorem update_partition : forall chunks state,
    fold_left update chunks state = update state (concat chunks).
Proof.
  induction chunks as [| chunk rest IH]; intros state; simpl.
  - reflexivity.
  - rewrite IH. symmetry. apply update_app.
Qed.

Theorem update_preserves_history : forall seed state history chunks,
    represents seed state history ->
    represents seed (fold_left update chunks state) (history ++ concat chunks).
Proof.
  unfold represents. intros seed state history chunks ->.
  rewrite update_partition, update_app. reflexivity.
Qed.

End StreamingChecksumModel.
