(* SPDX-License-Identifier: Apache-2.0 *)
(* Import the actual translation of [the checker](../../stdlib/core/arena-placement/ArenaPlacement.hf). *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lists.List Lia.
Require Import ArenaSource.
Import HoldFast_Core_ArenaPlacement.

Module ArenaProof.

Theorem extent_spec : forall cap off size align start stop,
  f_Extent cap off size align start stop = true <->
  0 < size /\ start < stop /\ off + size <= cap /\ align <> 0 /\ off mod align = 0.
Proof.
  intros. change (f_Extent cap off size align start stop) with ((0 <? size) && (start <? stop) && (off + size <=? cap)
      && negb (align =? 0) && (off mod align =? 0)).
  rewrite !andb_true_iff, negb_true_iff, Nat.eqb_neq, Nat.eqb_eq,
    Nat.leb_le, !Nat.ltb_lt. tauto.
Qed.

Theorem reservation_spec : forall cap first stop,
  f_Reservation cap first stop = true <-> first < stop <= cap.
Proof.
  intros. change (f_Reservation cap first stop) with ((first <? stop) && (stop <=? cap)).
  rewrite andb_true_iff, Nat.ltb_lt, Nat.leb_le. reflexivity.
Qed.

Theorem available_spec : forall off size first stop,
  0 < size -> first < stop ->
  (f_Available off size first stop = true <->
   forall byte, off <= byte < off + size -> ~ first <= byte < stop).
Proof.
  intros off size first stop Hsize Hspan.
  change (f_Available off size first stop) with ((off + size <=? first) || (stop <=? off)).
  rewrite orb_true_iff, !Nat.leb_le. split.
  - intros H byte. lia.
  - intros H. specialize (H (Nat.max off first)). lia.
Qed.

Theorem alias_spec : forall root len delta off size,
  f_Alias root len delta off size = true <->
  off = root + delta /\ root <= off /\ off + size <= root + len.
Proof.
  intros. change (f_Alias root len delta off size) with ((delta + size <=? len) && (off =? root + delta)).
  rewrite andb_true_iff, Nat.eqb_eq, Nat.leb_le. lia.
Qed.

Theorem family_spec : forall edge a n s t b m u v,
  f_Pair true edge a n s t b m u v = true <-> edge = false.
Proof. destruct edge; cbn; intuition discriminate. Qed.

Theorem pair_spec : forall edge a n s t b m u v,
  f_Pair false edge a n s t b m u v = true <->
  (edge = false /\ (t <= u \/ v <= s)) \/ a + n <= b \/ b + m <= a.
Proof.
  intros. change (f_Pair false edge a n s t b m u v) with ((negb edge && ((t <=? u) || (v <=? s)))
    || (a + n <=? b) || (b + m <=? a)).
  rewrite !orb_true_iff, andb_true_iff, negb_true_iff, orb_true_iff, !Nat.leb_le.
  tauto.
Qed.

Theorem no_shared_byte : forall edge a n s t b m u v tick byte,
  f_Pair false edge a n s t b m u v = true ->
  (edge = true \/ (s <= tick < t /\ u <= tick < v)) ->
  a <= byte < a + n -> ~ (b <= byte < b + m).
Proof.
  intros * H. apply pair_spec in H. destruct edge; intuition (try discriminate; lia).
Qed.

Theorem pool_pair_spec : forall common family edge a n s t b m u v,
  f_PoolPair common family edge a n s t b m u v = true <->
  (common = false /\ family = false) \/
  (common = true /\ f_Pair family edge a n s t b m u v = true).
Proof.
  destruct common; intros; unfold f_PoolPair; cbv iota.
  - intuition discriminate.
  - destruct family; intuition discriminate.
Qed.

(* Each lifetime of one slot must be checked against every lifetime of
   the other, including when the two lists have different lengths. *)
Theorem intervals_spec : forall common edge a n b m (xs ys : list (nat * nat)),
  forallb (fun x => forallb (fun y =>
    f_PoolPair common false edge a n (fst x) (snd x) b m (fst y) (snd y)) ys) xs = true <->
  forall s t u v, In (s, t) xs -> In (u, v) ys ->
    common = false \/ (edge = false /\ (t <= u \/ v <= s)) \/ a + n <= b \/ b + m <= a.
Proof.
  intros common edge a n b m xs ys. rewrite forallb_forall. split.
  - intros H s t u v Hx Hy. specialize (H (s, t) Hx). rewrite forallb_forall in H.
    specialize (H (u, v) Hy). cbn [fst snd] in H.
    rewrite pool_pair_spec, pair_spec in H. destruct common; intuition discriminate.
  - intros H [s t] Hx. rewrite forallb_forall. intros [u v] Hy.
    specialize (H s t u v Hx Hy). cbn [fst snd].
    rewrite pool_pair_spec, pair_spec. destruct common; intuition discriminate.
Qed.

Theorem claim_spec : forall holder epoch maximum previous tick start stop,
  let grant := f_Claim holder epoch maximum previous tick start stop in
  (grant <> 0 <-> holder = 0 /\ epoch < maximum /\ previous <= tick /\ start <= tick < stop) /\
  (grant <> 0 -> grant = epoch + 1 /\ epoch < grant <= maximum).
Proof.
  intros. unfold grant, f_Claim.
  change (let ok := (holder =? 0) && (epoch <? maximum) && (previous <=? tick)
                      && (start <=? tick) && (tick <? stop) in
          let g := if ok then epoch + 1 else 0 in
          (g <> 0 <-> holder = 0 /\ epoch < maximum /\ previous <= tick /\ start <= tick < stop) /\
          (g <> 0 -> g = epoch + 1 /\ epoch < g <= maximum)).
  cbv zeta.
  destruct ((holder =? 0) && (epoch <? maximum) && (previous <=? tick)
                      && (start <=? tick) && (tick <? stop)) eqn:H.
  - rewrite !andb_true_iff, Nat.eqb_eq, !Nat.ltb_lt, !Nat.leb_le in H. lia.
  - rewrite !andb_false_iff, Nat.eqb_neq, !Nat.ltb_ge, !Nat.leb_gt in H. lia.
Qed.

Theorem current_spec : forall holder epoch ticket,
  f_Current holder epoch ticket = true <->
  holder <> 0 /\ ticket <> 0 /\ epoch = ticket.
Proof.
  intros. change (f_Current holder epoch ticket) with (negb (holder =? 0) && negb (ticket =? 0) && (epoch =? ticket)).
  rewrite !andb_true_iff, !negb_true_iff, !Nat.eqb_neq, Nat.eqb_eq. tauto.
Qed.

Theorem address_spec : forall holder epoch ticket cap off size i,
  let pos := f_Address holder epoch ticket cap off size i in
  (pos < cap <-> holder <> 0 /\ ticket <> 0 /\ epoch = ticket /\ i < size /\ off + size <= cap) /\
  (pos = cap \/ (pos = off + i /\ off <= pos < off + size /\ pos < cap)).
Proof.
  intros. unfold pos, f_Address.
  change (let ok := f_Current holder epoch ticket && (i <? size) && (off + size <=? cap) in
          let p := if ok then off + i else cap in
          (p < cap <-> holder <> 0 /\ ticket <> 0 /\ epoch = ticket /\ i < size /\ off + size <= cap) /\
          (p = cap \/ (p = off + i /\ off <= p < off + size /\ p < cap))).
  cbv zeta.
  destruct (f_Current holder epoch ticket && (i <? size) && (off + size <=? cap)) eqn:H.
  - rewrite !andb_true_iff, Nat.ltb_lt, Nat.leb_le, current_spec in H. lia.
  - apply not_true_iff_false in H.
    rewrite !andb_true_iff, Nat.ltb_lt, Nat.leb_le, current_spec in H. lia.
Qed.

(* Composition of the three consumer decisions. No byte can be reached
   after release or by the previous ticket following a successful reissue. *)
Theorem release_and_reuse : forall epoch maximum previous tick start stop slot cap off size i,
  let fresh := f_Claim 0 epoch maximum previous tick start stop in
  fresh <> 0 ->
  f_Address 0 epoch epoch cap off size i = cap /\
  f_Current (S slot) fresh epoch = false /\
  f_Address (S slot) fresh epoch cap off size i = cap /\
  (f_Address (S slot) fresh fresh cap off size i < cap <-> i < size /\ off + size <= cap) /\
  (forall later, f_Claim (S slot) fresh maximum tick later start stop = 0).
Proof.
  intros epoch maximum previous tick start stop slot cap off size i fresh H.
  pose proof (proj2 (claim_spec 0 epoch maximum previous tick start stop) H) as bound.
  fold fresh in bound.
  pose proof (address_spec (S slot) fresh epoch cap off size i) as old.
  pose proof (address_spec (S slot) fresh fresh cap off size i) as live.
  cbv zeta in old, live.
  split; [reflexivity|].
  split; [apply not_true_iff_false; rewrite current_spec; lia|].
  split; [lia|]. split; [lia|]. intros. reflexivity.
Qed.

End ArenaProof.
