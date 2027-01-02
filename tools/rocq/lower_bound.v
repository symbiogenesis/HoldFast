(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import ZArith Bool.Bool Lia.
Open Scope Z_scope.

(* Half-open [search contract](../../docs/language/first-release.md#public-standard-library).
   Lengths and indices are interpreted as mathematical values of usize.
   The reader is the abstract contents of a readable span. *)
Module LowerBound.

Definition All lo hi (P : Z -> Prop) := forall i, lo <= i < hi -> P i.

Theorem split_range lo at_index hi P :
  lo <= at_index <= hi ->
  (All lo hi P <-> All lo at_index P /\ All at_index hi P).
Proof.
  unfold All. intros B. split.
  - intro H. split; intros; apply H; lia.
  - intros [L R] i I. destruct (Z_lt_ge_dec i at_index); [apply L | apply R]; lia.
Qed.

Theorem extend_point lo hi P :
  lo <= hi -> All lo hi P -> P hi -> All lo (hi + 1) P.
Proof.
  intros B H E i I. destruct (Z.eq_dec i hi); [now subst | apply H; lia].
Qed.

Theorem frame lo hi (a b : Z -> Z) (P : Z -> Prop) :
  All lo hi (fun i => a i = b i) ->
  All lo hi (fun i => P (a i)) -> All lo hi (fun i => P (b i)).
Proof. intros H F i I. rewrite <- (H i I). apply F. exact I. Qed.

Definition sorted (a : Z -> Z) n :=
  forall i j, 0 <= i -> i < j -> j < n -> a i <= a j.

Theorem monotone a n i j :
  sorted a n -> 0 <= i <= j -> j < n -> a i <= a j.
Proof.
  intros H I J. destruct (Z.eq_dec i j); [subst; lia | apply H; lia].
Qed.

Definition limit := 2 ^ 64.
Definition invariant a n key lo hi :=
  0 <= lo /\ lo <= hi /\ hi <= n /\
  All 0 lo (fun i => a i < key) /\
  All hi n (fun i => key <= a i).

Definition cut a n key r := invariant a n key r r.

Record algorithm := {
  midpoint : Z -> Z -> Z;
  advance : Z -> Z;
  retreat : Z -> Z
}.

Definition half lo hi := lo + (hi - lo) / 2.
Definition binary := Build_algorithm half (fun m => m + 1) (fun m => m).

Theorem midpoint_safe lo hi :
  0 <= lo -> lo < hi -> hi < limit ->
  0 <= hi - lo < limit /\ lo <= half lo hi < hi /\
  half lo hi + 1 < limit /\
  2 * (half lo hi - lo) <= hi - lo /\
  2 * (hi - (half lo hi + 1)) <= hi - lo.
Proof.
  unfold half. pose proof (Z.div_mod (hi - lo) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (hi - lo) 2 ltac:(lia)). lia.
Qed.

Theorem advance_preserves a n key lo hi m :
  sorted a n -> invariant a n key lo hi ->
  lo <= m < hi -> a m < key -> invariant a n key (m + 1) hi.
Proof.
  intros S [L [B [H [P Q]]]] M A.
  unfold invariant. repeat split; try lia; [|exact Q].
  apply extend_point; [lia | | exact A].
  intros i I. pose proof (monotone a n i m S ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem retreat_preserves a n key lo hi m :
  sorted a n -> invariant a n key lo hi ->
  lo <= m < hi -> key <= a m -> invariant a n key lo m.
Proof.
  intros S [L [B [H [P Q]]]] M A.
  unfold invariant. repeat split; try lia; [exact P |].
  intros i I. pose proof (monotone a n m i S ltac:(lia) ltac:(lia)). lia.
Qed.

(* A failed bound check or exhausted comparison budget produces no cut. *)
Fixpoint search (alg : algorithm) (fuel : nat) (a : Z -> Z) (n key lo hi : Z) : option Z :=
  if lo <? hi then
    match fuel with
    | O => None
    | S rest =>
      let m := midpoint alg lo hi in
      if (0 <=? m) && (m <? n) then
        if a m <? key
        then search alg rest a n key (advance alg m) hi
        else search alg rest a n key lo (retreat alg m)
      else None
    end
  else Some lo.

Theorem search_correct fuel a n key lo hi :
  sorted a n -> n < limit -> invariant a n key lo hi ->
  hi - lo < 2 ^ (Z.of_nat fuel) ->
  exists r, search binary fuel a n key lo hi = Some r /\ cut a n key r.
Proof.
  intros Sorted Size. revert lo hi.
  induction fuel as [|fuel IH]; intros lo hi Inv Fuel;
    destruct Inv as [L [B [H [P Q]]]];
    cbn [search]; destruct (lo <? hi) eqn:E.
  - apply Z.ltb_lt in E. cbn in Fuel. lia.
  - apply Z.ltb_ge in E. assert (lo = hi) by lia. subst.
    exists hi. split; [reflexivity | unfold cut, invariant; auto].
  - apply Z.ltb_lt in E. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Fuel by lia.
    cbn [midpoint advance retreat binary].
    pose proof (midpoint_safe lo hi L E ltac:(lia)) as M.
    rewrite (proj2 (Z.leb_le 0 (half lo hi)) ltac:(lia)),
      (proj2 (Z.ltb_lt (half lo hi) n) ltac:(lia)).
    cbn [andb]. destruct (a (half lo hi) <? key) eqn:C.
    + apply Z.ltb_lt in C. apply IH; [|lia].
      apply (advance_preserves a n key lo hi); [exact Sorted | unfold invariant; auto | lia | exact C].
    + apply Z.ltb_ge in C. apply IH; [|lia].
      apply (retreat_preserves a n key lo hi); [exact Sorted | unfold invariant; auto | lia | exact C].
  - apply Z.ltb_ge in E. assert (lo = hi) by lia. subst.
    exists hi. split; [reflexivity | unfold cut, invariant; auto].
Qed.

Theorem lower_bound a n key :
  sorted a n -> 0 <= n < limit ->
  exists r, search binary 64 a n key 0 n = Some r /\ cut a n key r.
Proof.
  intros S [L H]. apply search_correct; [exact S | exact H | |].
  - unfold invariant, All. repeat split; intros; lia.
  - rewrite Z.sub_0_r. exact H.
Qed.

(* The sortedness clause on the [two searches](../../stdlib/sequences/word-search/WordSearch.hf)
   includes the reflexive case. The signed and unsigned comparisons operate
   on values already interpreted in their respective integer intervals. *)
Theorem authored_cut a n key :
  0 <= n < limit ->
  (forall i j, 0 <= i -> i <= j < n -> a i <= a j) ->
  exists r, search binary 64 a n key 0 n = Some r /\ 0 <= r <= n /\
    All 0 r (fun i => a i < key) /\ All r n (fun i => key <= a i).
Proof.
  intros N H. assert (sorted a n) as S by (intros i j I J K; apply H; lia).
  destruct (lower_bound a n key S N) as [r [Run [L [_ [R Both]]]]].
  exists r. split; [exact Run |]. split; [lia | exact Both].
Qed.

Theorem first_equal a n key r :
  cut a n key r -> r < n -> a r = key ->
  forall i, 0 <= i < n -> a i = key -> r <= i.
Proof.
  intros [_ [_ [_ [P _]]]] H E i I V.
  destruct (Z_lt_ge_dec i r); [|lia].
  specialize (P i ltac:(lia)). cbn beta in P. lia.
Qed.

Theorem miss a n key r :
  sorted a n -> cut a n key r -> (r = n \/ a r <> key) ->
  All 0 n (fun i => a i <> key).
Proof.
  intros S [L [_ [B [P Q]]]] H i I.
  destruct (Z_lt_ge_dec i r); [specialize (P i ltac:(lia)); cbn beta in P; lia |].
  specialize (Q r ltac:(lia)). cbn beta in Q.
  pose proof (monotone a n r i S ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem overflow_control :
  let lo := limit - 2 in let hi := limit - 1 in
  0 <= lo < hi /\ hi < limit /\ limit <= lo + hi /\ half lo hi = lo.
Proof. vm_compute. repeat split; congruence. Qed.

Theorem off_by_one_control :
  let a := fun i : Z => i in
  let m := half 0 2 in
  sorted a 2 /\ invariant a 2 1 0 2 /\ 1 <= a m /\
  0 <= m - 1 /\ ~ invariant a 2 1 0 (m - 1).
Proof.
  unfold sorted, invariant, All, half. cbn.
  repeat split; try (intros; lia).
  intros [_ [_ [_ [_ Bad]]]]. specialize (Bad 0 ltac:(lia)). lia.
Qed.

Theorem stalled_control :
  let bad := Build_algorithm half (fun m => m) (fun m => m) in
  let a := fun _ : Z => 0 in
  sorted a 1 /\ invariant a 1 1 0 1 /\
  (forall fuel, search bad fuel a 1 1 0 1 = None).
Proof.
  unfold sorted, invariant, All. cbn. repeat split; try (intros; lia).
  induction fuel; [reflexivity | exact IHfuel].
Qed.

End LowerBound.
