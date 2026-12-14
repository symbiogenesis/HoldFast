(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Sorting.Sorted Lia.
Import ListNotations.

(* Model of the compare/exchange sequence in [PairedSort](../../examples/math-packages/sequences/v1/PairedSort.hf). *)
Module PairedSortModel.

Definition row := (nat * nat)%type.
Definition key_le (left right : row) := fst left <= fst right.

Definition compare_exchange (left right : row) : row * row :=
  if fst right <? fst left then (right, left) else (left, right).

Definition sort_three (first second third : row) : list row :=
  let '(first, second) := compare_exchange first second in
  let '(second, third) := compare_exchange second third in
  let '(first, second) := compare_exchange first second in
  [first; second; third].

Definition sort_rows (rows : list row) : option (list row) :=
  match rows with
  | [] | [_] => Some rows
  | [first; second] =>
      let '(first, second) := compare_exchange first second in
      Some [first; second]
  | [first; second; third] => Some (sort_three first second third)
  | _ => None
  end.

Theorem sort_three_ordered :
  forall first second third, StronglySorted key_le (sort_three first second third).
Proof.
  intros [first_key first_payload] [second_key second_payload] [third_key third_payload].
  unfold sort_three, compare_exchange.
  cbn [fst].
  repeat match goal with
  | |- context [Nat.ltb ?x ?y] =>
      destruct (x <? y) eqn:?; cbn [fst]
  end;
  repeat match goal with
  | H : (_ <? _) = true |- _ => apply Nat.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Nat.ltb_ge in H
  end;
  repeat constructor; unfold key_le; cbn; lia.
Qed.

Theorem sort_three_permutation :
  forall first second third,
    Permutation [first; second; third] (sort_three first second third).
Proof.
  intros first second third.
  unfold sort_three.
  destruct (compare_exchange first second) as [first' second'] eqn:Hfirst.
  destruct (compare_exchange second' third) as [second'' third'] eqn:Hsecond.
  destruct (compare_exchange first' second'') as [first'' second'''] eqn:Hthird.
  transitivity [first'; second'; third].
  - unfold compare_exchange in Hfirst.
    destruct (fst second <? fst first); inversion Hfirst; subst;
      [apply perm_swap | reflexivity].
  - transitivity [first'; second''; third'].
    + apply perm_skip. unfold compare_exchange in Hsecond.
      destruct (fst third <? fst second'); inversion Hsecond; subst;
        [apply perm_swap | reflexivity].
    + unfold compare_exchange in Hthird.
      destruct (fst second'' <? fst first'); inversion Hthird; subst;
        [apply perm_swap | reflexivity].
Qed.

Theorem sort_rows_contract :
  forall before after, sort_rows before = Some after ->
    StronglySorted key_le after /\ Permutation before after.
Proof.
  intros [| first [| second [| third [| fourth rest]]]] after Hsort.
  - inversion Hsort. split; [constructor | reflexivity].
  - inversion Hsort. split; [repeat constructor | reflexivity].
  - cbn [sort_rows] in Hsort. unfold compare_exchange in Hsort.
    destruct (fst second <? fst first) eqn:Horder; inversion Hsort; subst.
    + split; [repeat constructor | apply perm_swap].
      unfold key_le. apply Nat.ltb_lt in Horder. lia.
    + split; [repeat constructor | reflexivity].
      unfold key_le. now apply Nat.ltb_ge in Horder.
  - inversion Hsort. split; [apply sort_three_ordered | apply sort_three_permutation].
  - discriminate.
Qed.

Definition matches (key : nat) (r : row) := fst r =? key.

Lemma stable_exchange key a b c d tail :
  compare_exchange a b = (c, d) ->
  filter (matches key) (a :: b :: tail) = filter (matches key) (c :: d :: tail).
Proof.
  unfold compare_exchange. destruct (fst b <? fst a) eqn:E; intro H;
    inversion H; subst c d; [|reflexivity].
  apply Nat.ltb_lt in E. cbn [filter]. unfold matches.
  destruct (fst a =? key) eqn:A, (fst b =? key) eqn:B; try reflexivity.
  apply Nat.eqb_eq in A, B. lia.
Qed.

Theorem sort_rows_stable before after key :
  sort_rows before = Some after ->
  filter (matches key) before = filter (matches key) after.
Proof.
  destruct before as [|a [|b [|c [|d rest]]]]; cbn [sort_rows]; try discriminate.
  - intros [= <-]. reflexivity.
  - intros [= <-]. reflexivity.
  - destruct (compare_exchange a b) as [x y] eqn:E.
    intros [= <-]. now apply stable_exchange.
  - unfold sort_three. destruct (compare_exchange a b) as [x y] eqn:E.
    destruct (compare_exchange y c) as [v w] eqn:F.
    destruct (compare_exchange x v) as [p q] eqn:G.
    intros [= <-]. rewrite (stable_exchange key _ _ _ _ [c] E).
    rewrite <- (stable_exchange key _ _ _ _ [w] G).
    change (filter (matches key) ([x] ++ [y; c]) = filter (matches key) ([x] ++ [v; w])).
    now rewrite !filter_app, (stable_exchange key _ _ _ _ [] F).
Qed.

(* A second network begins on the other end. Ties keep the earlier row. *)
Definition from_right (a b c : row) :=
  let '(b, c) := compare_exchange b c in
  let '(a, b) := compare_exchange a b in
  let '(b, c) := compare_exchange b c in
  [a; b; c].

Theorem same_order a b c : from_right a b c = sort_three a b c.
Proof.
  unfold from_right, sort_three, compare_exchange.
  repeat match goal with
  | |- context [Nat.ltb ?x ?y] => destruct (x <? y) eqn:?
  end; try reflexivity;
  repeat match goal with
  | H : (_ <? _) = true |- _ => apply Nat.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Nat.ltb_ge in H
  end; lia.
Qed.

Definition duplicate_rows : list row := [(2, 17); (1, 42); (2, 17)].

Definition sort_keys_only (rows : list row) : option (list row) :=
  option_map (fun ordered => combine (map fst ordered) (map snd rows)) (sort_rows rows).

Theorem sorted_keys_do_not_imply_pair_permutation :
  exists after, sort_keys_only duplicate_rows = Some after /\
    StronglySorted key_le after /\ ~ Permutation duplicate_rows after.
Proof.
  exists [(1, 17); (2, 42); (2, 17)].
  split; [reflexivity | split].
  - repeat constructor; unfold key_le; cbn; lia.
  - intro Hperm.
    assert (Hin : In (1, 42) duplicate_rows) by (unfold duplicate_rows; simpl; auto).
    apply (Permutation_in (1, 42) Hperm) in Hin.
    simpl in Hin. intuition discriminate.
Qed.

End PairedSortModel.
