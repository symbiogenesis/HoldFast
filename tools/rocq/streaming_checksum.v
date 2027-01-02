(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.

(* Rolling byte state from [the checksum library](../../stdlib/sequences/checksum/StreamingChecksum.hf). *)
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

(* A pair acts on the byte arriving from the left. Each component of a
   [chunk summary](../../stdlib/sequences/checksum/StreamingChecksum.hf) fits in one byte. *)
Local Open Scope N_scope.

Definition summary := (N * N)%type.
Definition canonical (p : summary) := fst p < 256 /\ snd p < 256.
Definition identity : summary := (1, 0).
Definition advance (p : summary) s := (s * fst p + snd p) mod 256.

Definition compose (p q : summary) : summary :=
  ((fst p * fst q) mod 256, advance q (snd p)).

Lemma advance_byte p s : advance p s < 256.
Proof. apply N.mod_lt. discriminate. Qed.

Lemma compose_bytes p q : canonical (compose p q).
Proof. split; apply N.mod_lt; discriminate. Qed.

Theorem compose_identity p : canonical p ->
    compose identity p = p /\ compose p identity = p.
Proof.
  destruct p as [a b]. unfold canonical, compose, advance, identity.
  cbn [fst snd]. intros [A B].
  rewrite N.mul_1_l, N.mul_0_l, N.add_0_l, !N.mul_1_r, N.add_0_r.
  now rewrite !N.mod_small by assumption.
Qed.

Lemma advance_identity s : s < 256 -> advance identity s = s.
Proof.
  unfold advance, identity. cbn [fst snd].
  rewrite N.mul_1_r, N.add_0_r. apply N.mod_small.
Qed.

Theorem advance_compose p q s :
    advance (compose p q) s = advance q (advance p s).
Proof.
  unfold compose, advance. cbn [fst snd].
  rewrite N.Div0.add_mod_idemp_r.
  rewrite <- (N.Div0.add_mod_idemp_l (s * _)), <- (N.Div0.add_mod_idemp_l ((_ mod _) * _)).
  rewrite N.Div0.mul_mod_idemp_r, N.Div0.mul_mod_idemp_l.
  rewrite !N.Div0.add_mod_idemp_l.
  now rewrite N.mul_add_distr_r, N.mul_assoc, N.add_assoc.
Qed.

Theorem compose_assoc p q r : compose (compose p q) r = compose p (compose q r).
Proof.
  unfold compose at 1 3. cbn [fst snd].
  rewrite advance_compose. unfold compose. cbn [fst snd].
  now rewrite N.Div0.mul_mod_idemp_l, N.Div0.mul_mod_idemp_r, N.mul_assoc.
Qed.

Definition extend (p : summary) x := compose p (31, x).
Definition summarize := fold_left extend.

Lemma summarize_bytes xs p : canonical p -> canonical (summarize xs p).
Proof.
  revert p. induction xs as [|x xs IH]; intros p bound; [exact bound|].
  apply IH. apply compose_bytes.
Qed.

Lemma summarize_spec xs p s :
    advance (summarize xs p) s = update (advance p s) xs.
Proof.
  revert p. induction xs as [|x xs IH]; intro p; [reflexivity|].
  change (advance (summarize xs (compose p (31,x))) s = update (step (advance p s) x) xs).
  rewrite IH, advance_compose. unfold step, advance. cbn [fst snd].
  now rewrite N.Div0.add_mod_idemp_l.
Qed.

Theorem chunk_correct xs s : s < 256 -> advance (summarize xs identity) s = update s xs.
Proof. intro bound. now rewrite summarize_spec, advance_identity. Qed.

(* Empty contributes no output. A leaf containing an empty chunk emits one
   prefix, equal to its starting byte. *)
Inductive tree :=
| Empty
| Leaf (chunk : list N)
| Fork (left right : tree).

Fixpoint chunks t :=
  match t with
  | Empty => nil
  | Leaf xs => xs :: nil
  | Fork l r => chunks l ++ chunks r
  end.

(* Build the summary on the way up. The delayed scan can start both
   children once it knows the seed, using the cached left summary. *)
Fixpoint sweep t : summary * (N -> list N) :=
  match t with
  | Empty => (identity, fun _ => nil)
  | Leaf xs =>
      let p := summarize xs identity in
      (p, fun s => advance p s :: nil)
  | Fork l r =>
      let a := sweep l in
      let b := sweep r in
      (compose (fst a) (fst b),
       fun s => snd a s ++ snd b (advance (fst a) s))
  end.

Theorem sweep_bytes t : canonical (fst (sweep t)).
Proof.
  destruct t; cbn [sweep fst].
  - split; reflexivity.
  - apply summarize_bytes. split; reflexivity.
  - apply compose_bytes.
Qed.

Theorem reduction_correct t s : s < 256 ->
    advance (fst (sweep t)) s = update s (concat (chunks t)).
Proof.
  revert s. induction t as [|xs|l L r R]; intros s bound; cbn [sweep fst chunks concat].
  - now apply advance_identity.
  - rewrite app_nil_r. now apply chunk_correct.
  - rewrite advance_compose, R by apply advance_byte.
    now rewrite L, concat_app, update_app.
Qed.

Fixpoint sequential s (parts : list (list N)) :=
  match parts with
  | nil => nil
  | xs :: rest => update s xs :: sequential (update s xs) rest
  end.

Lemma sequential_app l r s :
    sequential s (l ++ r) = sequential s l ++ sequential (update s (concat l)) r.
Proof.
  revert s. induction l as [|xs l IH]; intro s; [reflexivity|].
  cbn [app concat sequential]. now rewrite IH, update_app.
Qed.

Theorem scan_correct t s : s < 256 -> snd (sweep t) s = sequential s (chunks t).
Proof.
  revert s. induction t as [|xs|l L r R]; intros s bound; cbn [sweep snd chunks sequential].
  - reflexivity.
  - now rewrite chunk_correct.
  - rewrite R by apply advance_byte.
    now rewrite L, reduction_correct, sequential_app.
Qed.

Theorem scan_prefix t s i : s < 256 -> (i < length (chunks t))%nat ->
    nth_error (snd (sweep t) s) i = Some (update s (concat (firstn (S i) (chunks t)))).
Proof.
  intro bound. rewrite scan_correct by exact bound.
  generalize (chunks t) as parts. clear bound t.
  revert s. induction i as [|i IH]; intros s [|xs rest] pos;
    cbn [length] in pos; try lia.
  - cbn [firstn concat]. now rewrite app_nil_r.
  - cbn [firstn concat sequential nth_error]. rewrite update_app. apply IH. lia.
Qed.

(* Split between whole chunks, retaining the extra leaf on the right. *)
Fixpoint split_tree (fuel : nat) (parts : list (list N)) : tree :=
  match fuel, parts with
  | O, _ | _, nil => Empty
  | _, xs :: nil => Leaf xs
  | S n, _ =>
      let mid := Nat.div2 (length parts) in
      Fork (split_tree n (firstn mid parts)) (split_tree n (skipn mid parts))
  end.

Lemma split_tree_chunks n parts :
    (length parts <= n)%nat -> chunks (split_tree n parts) = parts.
Proof.
  revert parts. induction n as [|n IH]; intros parts bound.
  - destruct parts; [reflexivity|cbn in bound; lia].
  - destruct parts as [|x [|y tail]]; try reflexivity.
    set (parts := x :: y :: tail) in *.
    assert (size : (2 <= length parts)%nat) by (unfold parts; cbn; lia).
    assert (mid : (0 < Nat.div2 (length parts) < length parts)%nat).
    { pose proof (Nat.div2_odd (length parts)) as half.
      destruct (Nat.odd (length parts)); cbn [Nat.b2n] in half; lia. }
    change (chunks (split_tree n (firstn (Nat.div2 (length parts)) parts)) ++
            chunks (split_tree n (skipn (Nat.div2 (length parts)) parts)) = parts).
    rewrite !IH by (rewrite ?length_firstn, ?length_skipn; lia). apply firstn_skipn.
Qed.

Definition balanced parts := sweep (split_tree (length parts) parts).

Theorem balanced_correct parts s : s < 256 ->
    advance (fst (balanced parts)) s = update s (concat parts) /\
    snd (balanced parts) s = sequential s parts.
Proof.
  intro bound. unfold balanced.
  now rewrite reduction_correct, scan_correct, split_tree_chunks by lia.
Qed.

End StreamingChecksumModel.
