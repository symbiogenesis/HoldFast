(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import streaming_checksum streaming_schedule.

(* Compress full 16-byte rows before applying the original
   [chunk summary](../../stdlib/sequences/checksum/StreamingChecksum.hf). *)
Module StreamingColumns.
Import StreamingChecksumModel StreamingSchedule ListNotations.

Fixpoint add (xs ys : list N) :=
  match xs, ys with
  | x :: xt, y :: yt => ((x + y) mod 256)%N :: add xt yt
  | _, _ => []
  end.

Lemma width xs ys : length xs = length ys -> length (add xs ys) = length xs.
Proof.
  revert ys. induction xs; intros [|y ys] H; cbn in *; try discriminate; auto.
Qed.

Lemma linear a b x y :
  step ((a + b) mod 256) ((x + y) mod 256) = ((step a x + step b y) mod 256)%N.
Proof.
  unfold step.
  rewrite N.Div0.mul_mod_idemp_l.
  rewrite (N.Div0.add_mod_idemp_l (a * 31) x).
  rewrite (N.Div0.add_mod_idemp_l (b * 31) y).
  repeat first [rewrite N.Div0.add_mod_idemp_l | rewrite N.Div0.add_mod_idemp_r |
         rewrite N.Div0.mul_mod_idemp_l].
  f_equal. ring.
Qed.

Theorem columns xs ys a b :
    length xs = length ys ->
    update ((a + b) mod 256) (add xs ys) =
    ((update a xs + update b ys) mod 256)%N.
Proof.
  revert ys a b. induction xs as [|x xs IH]; intros [|y ys] a b E; try discriminate.
  - reflexivity.
  - unfold update. cbn [add fold_left]. rewrite linear.
    apply IH. now injection E.
Qed.

Lemma associative xs p q :
  summarize xs (compose p q) = compose p (summarize xs q).
Proof.
  revert q. induction xs; intro q; [reflexivity|].
  unfold summarize, extend. cbn [fold_left]. rewrite compose_assoc. apply IHxs.
Qed.

Lemma adjacent xs ys :
  summarize (xs ++ ys) identity = compose (summarize xs identity) (summarize ys identity).
Proof.
  unfold summarize at 1. rewrite fold_left_app. rewrite <- associative.
  now rewrite (proj2 (compose_identity _ (summarize_bytes xs identity (conj eq_refl eq_refl)))).
Qed.

Lemma weights xs ys p q : length xs = length ys -> fst p = fst q ->
    fst (summarize xs p) = fst (summarize ys q).
Proof.
  revert ys p q. induction xs; intros [|y ys] p q E F; try discriminate.
  - exact F.
  - unfold summarize. cbn [fold_left]. apply IHxs; [now injection E|].
    unfold extend, compose. cbn [fst]. now rewrite F.
Qed.

Lemma period xs : length xs = 16 -> fst (summarize xs identity) = 1%N.
Proof.
  intro E. rewrite (weights xs (repeat 0%N 16) identity identity E eq_refl). reflexivity.
Qed.

Lemma offset xs : snd (summarize xs identity) = update 0 xs.
Proof.
  rewrite <- chunk_correct by reflexivity. unfold advance.
  rewrite N.mul_0_l, N.add_0_l. symmetry. apply N.mod_small.
  apply (proj2 (summarize_bytes xs identity (conj eq_refl eq_refl))).
Qed.

Theorem collapse xs ys : length xs = 16 -> length ys = 16 ->
    summarize (add xs ys) identity = summarize (xs ++ ys) identity.
Proof.
  intros X Y. rewrite adjacent. apply injective_projections.
  - rewrite period by (rewrite width; lia). unfold compose. cbn [fst].
    now rewrite !period by assumption.
  - rewrite offset. change (update ((0+0) mod 256) (add xs ys) =
      snd (compose (summarize xs identity) (summarize ys identity))).
    rewrite (columns xs ys 0 0) by lia.
    unfold compose, advance. cbn [snd]. rewrite period by assumption.
    now rewrite N.mul_1_r, !offset.
Qed.

Fixpoint compress fuel acc xs :=
  match fuel with
  | O => acc ++ xs
  | S n => if Nat.ltb (length xs) 16 then acc ++ xs
           else compress n (add acc (firstn 16 xs)) (skipn 16 xs)
  end.

Theorem loop fuel acc xs :
  length xs <= fuel -> length acc = 16 ->
  let out := compress fuel acc xs in
  16 <= length out < 32 /\
  summarize out identity = summarize (acc ++ xs) identity.
Proof.
  revert acc xs. induction fuel as [|n IH]; intros acc xs F A.
  - cbn [compress]. rewrite length_app. split; [lia|reflexivity].
  - cbn [compress]. destruct (Nat.ltb (length xs) 16) eqn:E.
    + apply Nat.ltb_lt in E. rewrite length_app. split; [lia|reflexivity].
    + apply Nat.ltb_ge in E.
      assert (T : length (firstn 16 xs) = 16) by (rewrite length_firstn; lia).
      destruct (IH (add acc (firstn 16 xs)) (skipn 16 xs)) as [L R].
      * rewrite length_skipn. lia.
      * rewrite width; lia.
      * split; [exact L|]. rewrite R, adjacent, collapse by assumption.
        now rewrite <- adjacent, <- app_assoc, firstn_skipn.
Qed.

Definition pack xs := compress (length xs) (repeat 0%N 16) xs.

Theorem equivalent xs :
  16 <= length (pack xs) < 32 /\ summarize (pack xs) identity = summarize xs identity.
Proof.
  unfold pack. destruct (loop (length xs) (repeat 0%N 16) xs (le_n _) eq_refl) as [L R].
  split; [exact L|]. rewrite R, adjacent.
  change (compose identity (summarize xs identity) = summarize xs identity).
  apply (proj1 (compose_identity _ (summarize_bytes xs identity (conj eq_refl eq_refl)))).
Qed.

Theorem retained parts : summaries (map pack parts) = summaries parts.
Proof.
  unfold summaries. rewrite map_map. apply map_ext. intro x. apply equivalent.
Qed.

Theorem all_workers groups s :
  distribute s (map (map pack) groups) = distribute s groups.
Proof.
  revert s. induction groups; intro s; [reflexivity|].
  cbn [distribute map]. unfold total. rewrite retained. now rewrite IHgroups.
Qed.

Example short_tail : summarize (pack [1%N]) identity <> summarize (pack []) identity.
Proof. discriminate. Qed.

End StreamingColumns.
