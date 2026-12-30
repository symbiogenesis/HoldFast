(* SPDX-License-Identifier: Apache-2.0 *)
(* [Bounded search](../../docs/language/systems-profile.md#bounded-byte-search).
   Observe the index, the number of vector probes and each input read.
   The caller grants ordinary, immutable memory. A reported block is
   one pair of 16-byte loads, even on a hit in the first lane. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.
Module FindByte.

Fixpoint first k xs :=
  match xs with
  | [] => 0
  | x :: tail => if x =? k then 0 else S (first k tail)
  end.

Theorem earliest k xs :
  first k xs <= length xs /\
  (first k xs < length xs -> nth_error xs (first k xs) = Some k) /\
  (forall i, i < first k xs -> nth_error xs i <> Some k).
Proof.
  induction xs as [|x xs [L [H E]]]; cbn [length first].
  - repeat split; lia.
  - destruct (x =? k) eqn:X.
    + apply Nat.eqb_eq in X. subst. repeat split; intros; lia.
    + apply Nat.eqb_neq in X. split; [lia|]. split.
      * intros. apply H. lia.
      * intros [|i] I; cbn [nth_error]. congruence. apply E. lia.
Qed.

Lemma advance k pre xs :
  existsb (fun x => x =? k) pre = false ->
  first k (pre ++ xs) = length pre + first k xs.
Proof.
  induction pre as [|x pre IH]; [reflexivity|].
  cbn [existsb length app first]. destruct (x =? k); [discriminate|].
  intros H. rewrite (IH H). reflexivity.
Qed.

(* Each lane is either all ones or all zero. On these masks bitwise OR
   is disjunction, and nonzero unsigned maximum is existential choice. *)
Fixpoint merged k a b :=
  match a, b with
  | x :: xs, y :: ys => ((x =? k) || (y =? k)) :: merged k xs ys
  | _, _ => []
  end.
Definition probe k block :=
  existsb (fun b => b) (merged k (firstn 16 block) (skipn 16 block)).

Lemma lanes k a b :
  length a = length b ->
  existsb (fun b => b) (merged k a b) =
    existsb (fun x => x =? k) a || existsb (fun x => x =? k) b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] E; try discriminate; [reflexivity|].
  cbn [length] in E. cbn [existsb merged]. rewrite IH by lia.
  destruct (x =? k), (y =? k), (existsb (fun x => x =? k) a); reflexivity.
Qed.

Theorem block_test k block :
  length block = 32 -> probe k block = existsb (fun x => x =? k) block.
Proof.
  intro L. unfold probe. rewrite lanes.
  - now rewrite <- existsb_app, firstn_skipn.
  - rewrite length_firstn, length_skipn, L. reflexivity.
Qed.

Record Result := result { index : nat; blocks : nat; reads : list (nat * nat) }.
Definition record_read pos width n r :=
  result (index r) (n + blocks r) ((pos,width) :: reads r).

Fixpoint scalar k pos xs :=
  match xs with
  | [] => result pos 0 []
  | x :: tail => record_read pos 1 0
      (if x =? k then result pos 0 [] else scalar k (S pos) tail)
  end.

Fixpoint vector fuel k pos xs :=
  match fuel with
  | 0 => None
  | S n =>
    if length xs <? 32 then Some (scalar k pos xs)
    else option_map (record_read pos 32 1)
      (if probe k (firstn 32 xs) then Some (scalar k pos xs)
       else vector n k (pos+32) (skipn 32 xs))
  end.

Definition in_bounds lo hi log :=
  Forall (fun '(p,w) => lo <= p /\ p+w <= hi /\ (w = 1 \/ w = 32)) log.
Fixpoint traffic (log : list (nat * nat)) :=
  match log with [] => 0 | (_,w)::tail => w + traffic tail end.

Lemma scalar_run k xs pos :
  let r := scalar k pos xs in
  index r = pos + first k xs /\ blocks r = 0 /\
  in_bounds pos (pos + length xs) (reads r) /\ traffic (reads r) <= length xs.
Proof.
  revert pos. induction xs as [|x xs IH]; intro pos; cbn [scalar first length].
  - repeat split; try constructor; cbn; lia.
  - specialize (IH (S pos)). cbv zeta in IH. destruct IH as [I [B [A T]]].
    destruct (x =? k); cbn [record_read index blocks reads traffic].
    + repeat split; try lia. constructor; [intuition lia|constructor].
    + repeat split; try lia. constructor; [intuition lia|].
      unfold in_bounds in *. eapply Forall_impl; [|exact A].
      intros [p w] H. cbn in *. intuition lia.
Qed.

Theorem vector_run fuel k xs pos :
  length xs < fuel ->
  exists r, vector fuel k pos xs = Some r /\ index r = pos + first k xs /\
    in_bounds pos (pos + length xs) (reads r) /\
    32 * blocks r <= length xs /\ traffic (reads r) <= length xs + 32.
Proof.
  revert xs pos. induction fuel as [|n IH]; intros xs pos F; [lia|].
  cbn [vector]. pose proof (scalar_run k xs pos) as S. cbv zeta in S.
  destruct S as [I [B [A T]]]. destruct (length xs <? 32) eqn:C.
  - exists (scalar k pos xs). rewrite I, B. intuition lia.
  - apply Nat.ltb_ge in C.
    assert (L : length (firstn 32 xs) = 32) by (rewrite length_firstn; lia).
    rewrite block_test by exact L. destruct (existsb _ _) eqn:P.
    + eexists. split; [reflexivity|]. cbn [record_read index reads traffic blocks].
      split; [exact I|]. split; [constructor; [intuition lia|exact A]|]. rewrite B. lia.
    + pose proof (length_skipn 32 xs) as Len.
      destruct (IH (skipn 32 xs) (pos+32) ltac:(lia)) as [r [R [J [D [N U]]]]].
      rewrite R. eexists. split; [reflexivity|]. cbn [record_read index reads traffic blocks].
      pose proof (advance k _ (skipn 32 xs) P) as M. rewrite firstn_skipn in M.
      split; [lia|]. split; [|lia]. constructor; [intuition lia|].
      unfold in_bounds in *. eapply Forall_impl; [|exact D].
      intros [p w] H. cbn in *. intuition lia.
Qed.

(* Route 0 refuses without access. Bit zero of the supplied feature
   evidence is represented here by a Boolean. *)
Definition route request (supported : bool) :=
  if request =? 1 then 1 else if 2 <? request then 0 else
  if supported then 2 else if request =? 0 then 1 else 0.
Definition run request feature k xs :=
  match route request feature with
  | 1 => Some (scalar k 0 xs)
  | 2 => vector (S (length xs)) k 0 xs
  | _ => None
  end.

Theorem selection request feature k xs :
  (request <= 1 \/ (request = 2 /\ feature = true)) ->
  exists r, run request feature k xs = Some r /\ index r = first k xs /\
   in_bounds 0 (length xs) (reads r) /\
   32 * blocks r <= length xs /\ traffic (reads r) <= length xs + 32.
Proof.
  intros H. unfold run.
  assert (P : route request feature = 1 \/ route request feature = 2).
  { destruct request as [|[|[|r]]], feature; cbn [route]; intuition (congruence || lia). }
  destruct P as [-> | ->].
  - pose proof (scalar_run k xs 0) as [I [B [A T]]].
    exists (scalar k 0 xs). split; [reflexivity|]. split; [exact I|].
    split; [exact A|]. rewrite B. lia.
  - apply (vector_run _ _ _ 0). lia.
Qed.

Theorem unavailable k xs : run 2 false k xs = None /\
  run 0 false k xs = run 1 true k xs /\ run 3 true k xs = None.
Proof. repeat split; reflexivity. Qed.

Theorem address limit base pos size p w log :
  base + size <= limit -> in_bounds pos size log -> In (p,w) log ->
  pos <= p /\ p <= size /\ w <= size - p /\ base + p + w <= limit.
Proof.
  unfold in_bounds. rewrite Forall_forall. intros L H R. specialize (H _ R).
  cbn in H. lia.
Qed.

Theorem masked_tail :
  let xs := repeat 7 31 in
  first 9 (firstn 31 (xs ++ [9])) = first 9 xs /\
  ~ in_bounds 0 (length xs) [(0,32)].
Proof.
  split; [reflexivity|]. intro H. inversion H as [|p t E]. cbn in E. lia.
Qed.

End FindByte.
