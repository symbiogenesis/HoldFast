(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia Eqdep_dec.
Import ListNotations.
Require Import quotient_transfer.

(* Bounded CoqEAL/Trocq representation-transfer trial over a copy-service FIFO
   ring for [representation comparison](../../docs/assurance/workflow-contract.md#representation-transfer-comparison). *)
Module ProofTransferTrial.

Definition RING_CAP : nat := 4.

(* ================================================================= *)
(* Part 1: Abstract ListRing Model and Concrete CircularRing Model   *)
(* ================================================================= *)

Record ListRing : Type := mkListRing {
  lr_items : list nat;
}.

Definition lr_wf (r : ListRing) : bool :=
  length (lr_items r) <=? RING_CAP.

Definition lr_empty : ListRing := mkListRing [].

Definition lr_count (r : ListRing) : nat :=
  length (lr_items r).

Definition lr_push (r : ListRing) (x : nat) : bool * ListRing :=
  if lr_count r <? RING_CAP
  then (true, mkListRing (lr_items r ++ [x]))
  else (false, r).

Definition lr_pop (r : ListRing) : option nat * ListRing :=
  match lr_items r with
  | [] => (None, r)
  | x :: xs => (Some x, mkListRing xs)
  end.

Lemma lr_push_wf : forall r x,
  lr_wf r = true -> lr_wf (snd (lr_push r x)) = true.
Proof.
  intros r x Hwf.
  unfold lr_push, lr_wf, lr_count in *.
  destruct (length (lr_items r) <? RING_CAP) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt. simpl.
    apply Nat.leb_le. rewrite length_app. simpl. lia.
  - exact Hwf.
Qed.

Lemma lr_pop_wf : forall r,
  lr_wf r = true -> lr_wf (snd (lr_pop r)) = true.
Proof.
  intros [xs] Hwf.
  unfold lr_pop, lr_wf in *. simpl in *.
  destruct xs as [| x xs']; simpl in *; [exact Hwf |].
  unfold RING_CAP in *. apply Nat.leb_le in Hwf. apply Nat.leb_le. lia.
Qed.

Record FixedArray : Type := mkArray {
  fa_0 : nat;
  fa_1 : nat;
  fa_2 : nat;
  fa_3 : nat;
}.

Definition fa_get (a : FixedArray) (idx : nat) : nat :=
  match idx mod RING_CAP with
  | 0 => fa_0 a
  | 1 => fa_1 a
  | 2 => fa_2 a
  | _ => fa_3 a
  end.

Definition fa_set (a : FixedArray) (idx v : nat) : FixedArray :=
  match idx mod RING_CAP with
  | 0 => mkArray v (fa_1 a) (fa_2 a) (fa_3 a)
  | 1 => mkArray (fa_0 a) v (fa_2 a) (fa_3 a)
  | 2 => mkArray (fa_0 a) (fa_1 a) v (fa_3 a)
  | _ => mkArray (fa_0 a) (fa_1 a) (fa_2 a) v
  end.

Lemma fa_get_mod : forall a idx,
  fa_get a idx = fa_get a (idx mod RING_CAP).
Proof.
  intros a idx. unfold fa_get. rewrite Nat.Div0.mod_mod. reflexivity.
Qed.

Lemma fa_get_set_same : forall a idx v,
  fa_get (fa_set a idx v) idx = v.
Proof.
  intros a idx v.
  assert (Hbd : idx mod RING_CAP < 4) by (apply Nat.mod_upper_bound; discriminate).
  unfold fa_get, fa_set.
  destruct (idx mod RING_CAP) as [|[|[|[|k]]]]; try lia; reflexivity.
Qed.

Lemma fa_get_set_other : forall a idx j v,
  idx mod RING_CAP <> j mod RING_CAP ->
  fa_get (fa_set a idx v) j = fa_get a j.
Proof.
  intros a idx j v Hneq.
  assert (Hi : idx mod RING_CAP < 4) by (apply Nat.mod_upper_bound; discriminate).
  assert (Hj : j mod RING_CAP < 4) by (apply Nat.mod_upper_bound; discriminate).
  unfold fa_get, fa_set.
  destruct (idx mod RING_CAP) as [|[|[|[|ki]]]]; try lia;
  destruct (j mod RING_CAP) as [|[|[|[|kj]]]]; try lia;
  try contradiction; reflexivity.
Qed.

Record CircularRing : Type := mkCircRing {
  cr_head : nat;
  cr_count : nat;
  cr_buf : FixedArray;
}.

Definition cr_wf (c : CircularRing) : bool :=
  (cr_head c <? RING_CAP) && (cr_count c <=? RING_CAP).

Definition cr_empty : CircularRing :=
  mkCircRing 0 0 (mkArray 0 0 0 0).

Definition cr_push (c : CircularRing) (x : nat) : bool * CircularRing :=
  if cr_count c <? RING_CAP
  then
    let tail := (cr_head c + cr_count c) mod RING_CAP in
    (true, mkCircRing (cr_head c) (S (cr_count c)) (fa_set (cr_buf c) tail x))
  else (false, c).

Definition cr_pop (c : CircularRing) : option nat * CircularRing :=
  match cr_count c with
  | O => (None, c)
  | S n =>
      let v := fa_get (cr_buf c) (cr_head c) in
      let head' := (S (cr_head c)) mod RING_CAP in
      (Some v, mkCircRing head' n (cr_buf c))
  end.

Lemma cr_push_wf : forall c x,
  cr_wf c = true -> cr_wf (snd (cr_push c x)) = true.
Proof.
  intros c x Hwf.
  unfold cr_push, cr_wf, RING_CAP in *.
  apply andb_prop in Hwf as [Hh Hc].
  destruct (cr_count c <? 4) eqn:Hlt.
  - simpl. apply andb_true_intro. split; [exact Hh |].
    apply Nat.ltb_lt in Hlt. apply Nat.leb_le. lia.
  - simpl. apply andb_true_intro. split; assumption.
Qed.

Lemma cr_pop_wf : forall c,
  cr_wf c = true -> cr_wf (snd (cr_pop c)) = true.
Proof.
  intros c Hwf.
  unfold cr_pop, cr_wf, RING_CAP in *.
  destruct (cr_count c) as [| n] eqn:Hc; [simpl; rewrite Hc; exact Hwf |].
  apply andb_prop in Hwf as [Hh Hcnt].
  cbn [cr_pop snd cr_head cr_count].
  apply andb_true_intro. split.
  - apply Nat.ltb_lt. apply Nat.mod_upper_bound. discriminate.
  - apply Nat.leb_le in Hcnt. apply Nat.leb_le. lia.
Qed.

Fixpoint cr_to_list_aux (buf : FixedArray) (head count : nat) : list nat :=
  match count with
  | O => []
  | S n => fa_get buf head :: cr_to_list_aux buf ((S head) mod RING_CAP) n
  end.

Definition cr_to_list (c : CircularRing) : list nat :=
  cr_to_list_aux (cr_buf c) (cr_head c) (cr_count c).

Definition cr_of_list (r : ListRing) : CircularRing :=
  let xs := lr_items r in
  let buf := mkArray
    (nth 0 xs 0) (nth 1 xs 0) (nth 2 xs 0) (nth 3 xs 0) in
  mkCircRing 0 (length xs) buf.

Lemma cr_of_list_wf : forall r,
  lr_wf r = true -> cr_wf (cr_of_list r) = true.
Proof.
  intros r Hwf.
  unfold cr_of_list, cr_wf, lr_wf in *.
  simpl. exact Hwf.
Qed.

Lemma cr_to_list_aux_length : forall buf h n,
  length (cr_to_list_aux buf h n) = n.
Proof.
  intros buf h n. revert h.
  induction n as [| n IH]; intro h; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma cr_to_list_wf : forall c,
  cr_wf c = true -> lr_wf (mkListRing (cr_to_list c)) = true.
Proof.
  intros c Hwf.
  unfold cr_wf, lr_wf, cr_to_list in *.
  apply andb_prop in Hwf as [_ Hc].
  simpl. rewrite cr_to_list_aux_length. exact Hc.
Qed.

Lemma cr_to_list_of_list : forall r,
  lr_wf r = true -> cr_to_list (cr_of_list r) = lr_items r.
Proof.
  intros [xs] Hwf.
  unfold lr_wf, RING_CAP in Hwf. simpl in Hwf.
  apply Nat.leb_le in Hwf.
  unfold cr_to_list, cr_of_list. simpl.
  destruct xs as [| x0 [| x1 [| x2 [| x3 [| x4 xs']]]]]; simpl in *; try lia; reflexivity.
Qed.

Lemma mod_ring_cap_step : forall h k,
  ((S h) mod RING_CAP + k) mod RING_CAP = (h + S k) mod RING_CAP.
Proof.
  intros h k.
  replace (S h) with (h + 1) by lia.
  rewrite Nat.Div0.add_mod_idemp_l.
  replace (h + 1 + k) with (h + S k) by lia.
  reflexivity.
Qed.

Lemma mod_ring_cap_distinct : forall h k n,
  k < n ->
  n < RING_CAP ->
  ((h + k) mod RING_CAP) <> ((h + n) mod RING_CAP).
Proof.
  intros h k n Hk Hn Heq.
  unfold RING_CAP in *.
  assert (H1 : 0 <= (h + k) mod 4 < 4) by (apply Nat.mod_bound_pos; lia).
  assert (H2 : 0 <= (h + n) mod 4 < 4) by (apply Nat.mod_bound_pos; lia).
  pose proof (Nat.div_mod (h + k) 4 ltac:(lia)) as Hd1.
  pose proof (Nat.div_mod (h + n) 4 ltac:(lia)) as Hd2.
  lia.
Qed.

Lemma cr_to_list_aux_S : forall buf h n,
  cr_to_list_aux buf h (S n) =
  fa_get buf h :: cr_to_list_aux buf ((S h) mod RING_CAP) n.
Proof. reflexivity. Qed.

Lemma cr_to_list_aux_app_tail : forall buf h n x,
  n < RING_CAP ->
  cr_to_list_aux (fa_set buf ((h + n) mod RING_CAP) x) h (S n) =
  cr_to_list_aux buf h n ++ [x].
Proof.
  intros buf h n x Hn.
  revert h Hn.
  induction n as [| n IH]; intros h Hn.
  - cbn [cr_to_list_aux app]. rewrite Nat.add_0_r, (fa_get_mod _ h), fa_get_set_same. reflexivity.
  - rewrite (cr_to_list_aux_S _ h (S n)).
    rewrite (cr_to_list_aux_S buf h n).
    rewrite <- app_comm_cons.
    f_equal.
    + apply fa_get_set_other.
      rewrite Nat.Div0.mod_mod.
      intro Heq. symmetry in Heq.
      apply (mod_ring_cap_distinct h 0 (S n) ltac:(lia) Hn).
      rewrite Nat.add_0_r. exact Heq.
    + replace ((h + S n) mod RING_CAP) with (((S h) mod RING_CAP + n) mod RING_CAP)
        by apply mod_ring_cap_step.
      rewrite (IH ((S h) mod RING_CAP) ltac:(unfold RING_CAP in *; lia)).
      reflexivity.
Qed.

Lemma cr_to_list_push : forall c x,
  cr_wf c = true ->
  fst (cr_push c x) = (length (cr_to_list c) <? RING_CAP) /\
  cr_to_list (snd (cr_push c x)) =
    if length (cr_to_list c) <? RING_CAP
    then cr_to_list c ++ [x]
    else cr_to_list c.
Proof.
  intros c x Hwf.
  unfold cr_push, cr_to_list.
  rewrite cr_to_list_aux_length.
  destruct (cr_count c <? RING_CAP) eqn:Hlt; simpl; [| split; reflexivity].
  apply Nat.ltb_lt in Hlt.
  split; [reflexivity |].
  apply cr_to_list_aux_app_tail. exact Hlt.
Qed.

Lemma cr_to_list_pop : forall c,
  match cr_pop c with
  | (None, c') => cr_to_list c = [] /\ cr_to_list c' = []
  | (Some v, c') => cr_to_list c = v :: cr_to_list c'
  end.
Proof.
  intros c.
  unfold cr_pop, cr_to_list.
  destruct (cr_count c) as [| n] eqn:Hc; simpl; [rewrite Hc; split; reflexivity | reflexivity].
Qed.

(* ================================================================= *)
(* Part 2: Well-Formed Ring Subtypes and Public Client Contract      *)
(* ================================================================= *)

Lemma bool_uip : forall (b1 b2 : bool) (p q : b1 = b2), p = q.
Proof.
  intros b1 b2 p q.
  exact (UIP_dec bool_dec p q).
Qed.

Record ValidListRing : Type := mkVLR {
  vlr_raw : ListRing;
  vlr_wf : lr_wf vlr_raw = true;
}.

Record ValidCircRing : Type := mkVCR {
  vcr_raw : CircularRing;
  vcr_wf : cr_wf vcr_raw = true;
}.

Lemma vlr_eq_iff : forall r1 r2 : ValidListRing,
  vlr_raw r1 = vlr_raw r2 -> r1 = r2.
Proof.
  intros [x1 H1] [x2 H2] Heq.
  simpl in Heq. subst x2.
  f_equal. apply bool_uip.
Qed.

Definition vlr_count (r : ValidListRing) : nat := lr_count (vlr_raw r).
Definition vlr_push (r : ValidListRing) (x : nat) : bool * ValidListRing :=
  let res := lr_push (vlr_raw r) x in
  (fst res, mkVLR (snd res) (lr_push_wf (vlr_raw r) x (vlr_wf r))).
Definition vlr_pop (r : ValidListRing) : option nat * ValidListRing :=
  let res := lr_pop (vlr_raw r) in
  (fst res, mkVLR (snd res) (lr_pop_wf (vlr_raw r) (vlr_wf r))).

Definition vcr_count (c : ValidCircRing) : nat := cr_count (vcr_raw c).
Definition vcr_push (c : ValidCircRing) (x : nat) : bool * ValidCircRing :=
  let res := cr_push (vcr_raw c) x in
  (fst res, mkVCR (snd res) (cr_push_wf (vcr_raw c) x (vcr_wf c))).
Definition vcr_pop (c : ValidCircRing) : option nat * ValidCircRing :=
  let res := cr_pop (vcr_raw c) in
  (fst res, mkVCR (snd res) (cr_pop_wf (vcr_raw c) (vcr_wf c))).

(* Identical client-level propositions instantiated on ValidListRing and ValidCircRing *)
Definition list_fifo_prop (r : ValidListRing) : Prop :=
  forall x y : nat,
    vlr_count r = 0 ->
    let '(ok1, r1) := vlr_push r x in
    let '(ok2, r2) := vlr_push r1 y in
    let '(v1, r3) := vlr_pop r2 in
    let '(v2, r4) := vlr_pop r3 in
    ok1 = true /\ ok2 = true /\ v1 = Some x /\ v2 = Some y /\ vlr_count r4 = 0.

Definition circ_fifo_prop (c : ValidCircRing) : Prop :=
  forall x y : nat,
    vcr_count c = 0 ->
    let '(ok1, c1) := vcr_push c x in
    let '(ok2, c2) := vcr_push c1 y in
    let '(v1, c3) := vcr_pop c2 in
    let '(v2, c4) := vcr_pop c3 in
    ok1 = true /\ ok2 = true /\ v1 = Some x /\ v2 = Some y /\ vcr_count c4 = 0.

Definition list_count_prop (r : ValidListRing) : Prop :=
  (forall x, vlr_count r < RING_CAP ->
    fst (vlr_push r x) = true /\ vlr_count (snd (vlr_push r x)) = S (vlr_count r)) /\
  (0 < vlr_count r ->
    exists v, fst (vlr_pop r) = Some v /\ S (vlr_count (snd (vlr_pop r))) = vlr_count r).

Definition circ_count_prop (c : ValidCircRing) : Prop :=
  (forall x, vcr_count c < RING_CAP ->
    fst (vcr_push c x) = true /\ vcr_count (snd (vcr_push c x)) = S (vcr_count c)) /\
  (0 < vcr_count c ->
    exists v, fst (vcr_pop c) = Some v /\ S (vcr_count (snd (vcr_pop c))) = vcr_count c).

Definition list_full_refusal_prop (r : ValidListRing) : Prop :=
  forall x, vlr_count r = RING_CAP ->
    fst (vlr_push r x) = false /\
    vlr_count (snd (vlr_push r x)) = RING_CAP /\
    vlr_raw (snd (vlr_push r x)) = vlr_raw r.

Definition circ_full_refusal_prop (c : ValidCircRing) : Prop :=
  forall x, vcr_count c = RING_CAP ->
    fst (vcr_push c x) = false /\
    vcr_count (snd (vcr_push c x)) = RING_CAP /\
    vcr_raw (snd (vcr_push c x)) = vcr_raw c.

(* Concrete client laws proved once on the abstract ListRing model *)
Theorem list_client_fifo : forall r : ValidListRing, list_fifo_prop r.
Proof.
  intros [[xs] Hwf] x y Hzero.
  unfold vlr_count, lr_count in Hzero. simpl in Hzero.
  destruct xs; [| discriminate].
  unfold vlr_push, vlr_pop, lr_push, lr_pop, lr_count, RING_CAP. simpl.
  repeat split; reflexivity.
Qed.

Theorem list_client_count : forall r : ValidListRing, list_count_prop r.
Proof.
  intros [[xs] Hwf]. split.
  - intros x Hlt.
    unfold vlr_push, vlr_count, lr_push, lr_count in *. simpl in *.
    apply Nat.ltb_lt in Hlt. rewrite Hlt. simpl.
    rewrite length_app. simpl. split; [reflexivity | lia].
  - intros Hpos.
    unfold vlr_pop, vlr_count, lr_pop, lr_count in *. simpl in *.
    destruct xs as [| v rest]; simpl in *; [lia |].
    exists v. split; reflexivity.
Qed.

Theorem list_client_full_refusal : forall r : ValidListRing, list_full_refusal_prop r.
Proof.
  intros [[xs] Hwf] x Hfull.
  unfold vlr_push, vlr_count, lr_push, lr_count in *. simpl in *.
  rewrite Hfull.
  replace (RING_CAP <? RING_CAP) with false by (symmetry; apply Nat.ltb_ge; unfold RING_CAP; lia).
  simpl. split; [reflexivity | split; [exact Hfull | reflexivity]].
Qed.

(* ================================================================= *)
(* Part 3: Native Explicit-Relation Baseline                         *)
(* ================================================================= *)

(* BEGIN: native_baseline *)
Definition ring_rel (r : ValidListRing) (c : ValidCircRing) : Prop :=
  lr_items (vlr_raw r) = cr_to_list (vcr_raw c).

Lemma ring_rel_count : forall r c,
  ring_rel r c -> vlr_count r = vcr_count c.
Proof.
  intros r c Hrel.
  unfold ring_rel in Hrel.
  unfold vlr_count, vcr_count, lr_count, cr_to_list in *.
  rewrite Hrel, cr_to_list_aux_length. reflexivity.
Qed.

Lemma ring_rel_push : forall r c x,
  ring_rel r c ->
  fst (vlr_push r x) = fst (vcr_push c x) /\
  ring_rel (snd (vlr_push r x)) (snd (vcr_push c x)).
Proof.
  intros r c x Hrel.
  unfold ring_rel in *.
  pose proof (cr_to_list_push (vcr_raw c) x (vcr_wf c)) as [Hfst Hlst].
  unfold vlr_push, vcr_push, lr_push, lr_count. simpl.
  rewrite Hrel, Hfst.
  destruct (length (cr_to_list (vcr_raw c)) <? RING_CAP) eqn:Hlt; simpl.
  - split; [reflexivity | rewrite Hlst; reflexivity].
  - split; [reflexivity | rewrite Hlst, Hrel; reflexivity].
Qed.

Lemma ring_rel_pop : forall r c,
  ring_rel r c ->
  fst (vlr_pop r) = fst (vcr_pop c) /\
  ring_rel (snd (vlr_pop r)) (snd (vcr_pop c)).
Proof.
  intros r c Hrel.
  unfold ring_rel in *.
  pose proof (cr_to_list_pop (vcr_raw c)) as Hpop.
  unfold vlr_pop, vcr_pop, lr_pop. simpl.
  destruct (cr_pop (vcr_raw c)) as [[v|] c'] eqn:Hcp; simpl.
  - rewrite Hrel, Hpop. simpl. split; reflexivity.
  - destruct Hpop as [Hc Hc']. rewrite Hrel, Hc. simpl. rewrite Hrel, Hc, Hc'. split; reflexivity.
Qed.

Lemma ring_rel_surjective : forall c : ValidCircRing,
  exists r : ValidListRing, ring_rel r c.
Proof.
  intro c.
  exists (mkVLR (mkListRing (cr_to_list (vcr_raw c))) (cr_to_list_wf (vcr_raw c) (vcr_wf c))).
  reflexivity.
Qed.

Lemma fifo_step_transport : forall r c,
  ring_rel r c ->
  list_fifo_prop r ->
  circ_fifo_prop c.
Proof.
  intros r c Hrel Hlist x y Hcz.
  assert (Hrz : vlr_count r = 0) by (rewrite (ring_rel_count r c Hrel); exact Hcz).
  pose proof (Hlist x y Hrz) as Hres.
  destruct (vlr_push r x) as [ok1l r1] eqn:Hp1l.
  destruct (vlr_push r1 y) as [ok2l r2] eqn:Hp2l.
  destruct (vlr_pop r2) as [v1l r3] eqn:Ho1l.
  destruct (vlr_pop r3) as [v2l r4] eqn:Ho2l.
  destruct (vcr_push c x) as [ok1c c1] eqn:Hp1c.
  destruct (vcr_push c1 y) as [ok2c c2] eqn:Hp2c.
  destruct (vcr_pop c2) as [v1c c3] eqn:Ho1c.
  destruct (vcr_pop c3) as [v2c c4] eqn:Ho2c.
  pose proof (ring_rel_push r c x Hrel) as [Eok1 Hrel1].
  rewrite Hp1l, Hp1c in Eok1, Hrel1. simpl in Eok1, Hrel1.
  pose proof (ring_rel_push r1 c1 y Hrel1) as [Eok2 Hrel2].
  rewrite Hp2l, Hp2c in Eok2, Hrel2. simpl in Eok2, Hrel2.
  pose proof (ring_rel_pop r2 c2 Hrel2) as [Ev1 Hrel3].
  rewrite Ho1l, Ho1c in Ev1, Hrel3. simpl in Ev1, Hrel3.
  pose proof (ring_rel_pop r3 c3 Hrel3) as [Ev2 Hrel4].
  rewrite Ho2l, Ho2c in Ev2, Hrel4. simpl in Ev2, Hrel4.
  pose proof (ring_rel_count r4 c4 Hrel4) as Ecnt4.
  destruct Hres as [Hok1 [Hok2 [Hv1 [Hv2 Hcnt4]]]].
  repeat split; congruence.
Qed.

Lemma count_step_transport : forall r c,
  ring_rel r c ->
  list_count_prop r ->
  circ_count_prop c.
Proof.
  intros r c Hrel [Hpush Hpop]. split.
  - intros x Hlt.
    assert (Hrlt : vlr_count r < RING_CAP) by (rewrite (ring_rel_count r c Hrel); exact Hlt).
    destruct (Hpush x Hrlt) as [Hok Hcnt].
    pose proof (ring_rel_push r c x Hrel) as [Efst Hrel'].
    pose proof (ring_rel_count _ _ Hrel') as Ecnt.
    pose proof (ring_rel_count r c Hrel) as Ecnt0.
    split; congruence.
  - intros Hpos.
    assert (Hrpos : 0 < vlr_count r) by (rewrite (ring_rel_count r c Hrel); exact Hpos).
    destruct (Hpop Hrpos) as [v [Hv Hcnt]].
    pose proof (ring_rel_pop r c Hrel) as [Efst Hrel'].
    pose proof (ring_rel_count _ _ Hrel') as Ecnt.
    pose proof (ring_rel_count r c Hrel) as Ecnt0.
    exists v. split; congruence.
Qed.

Lemma full_refusal_step_transport : forall r c,
  ring_rel r c ->
  list_full_refusal_prop r ->
  circ_full_refusal_prop c.
Proof.
  intros r c Hrel Hlist x Hfull.
  assert (Hrfull : vlr_count r = RING_CAP) by (rewrite (ring_rel_count r c Hrel); exact Hfull).
  destruct (Hlist x Hrfull) as [Hok [Hcnt Hraw]].
  pose proof (ring_rel_push r c x Hrel) as [Efst Hrel'].
  pose proof (ring_rel_count _ _ Hrel') as Ecnt.
  split; [congruence |].
  split; [congruence |].
  unfold vcr_push, cr_push, vcr_count in *. simpl in *.
  rewrite Hfull.
  replace (RING_CAP <? RING_CAP) with false by (symmetry; apply Nat.ltb_ge; lia).
  reflexivity.
Qed.

Theorem native_transfer_fifo :
  (forall r : ValidListRing, list_fifo_prop r) ->
  forall c : ValidCircRing, circ_fifo_prop c.
Proof.
  intros Hlist c.
  destruct (ring_rel_surjective c) as [r Hrel].
  exact (fifo_step_transport r c Hrel (Hlist r)).
Qed.

Theorem native_transfer_count :
  (forall r : ValidListRing, list_count_prop r) ->
  forall c : ValidCircRing, circ_count_prop c.
Proof.
  intros Hlist c.
  destruct (ring_rel_surjective c) as [r Hrel].
  exact (count_step_transport r c Hrel (Hlist r)).
Qed.

Theorem native_transfer_full_refusal :
  (forall r : ValidListRing, list_full_refusal_prop r) ->
  forall c : ValidCircRing, circ_full_refusal_prop c.
Proof.
  intros Hlist c.
  destruct (ring_rel_surjective c) as [r Hrel].
  exact (full_refusal_step_transport r c Hrel (Hlist r)).
Qed.
(* END: native_baseline *)

(* ================================================================= *)
(* Part 4: Zero-Axiom Trocq/QuotientTransfer Candidate               *)
(* ================================================================= *)

(* BEGIN: trocq_candidate *)
Definition TrocqRel := QuotientTransfer.ParamRel.

Definition cast_list_to_circ : QuotientTransfer.RepCast ListRing CircularRing :=
  QuotientTransfer.mkRepCast ListRing CircularRing
    cr_of_list
    (fun r => lr_wf r = true)
    (fun c => cr_wf c = true)
    cr_of_list_wf.

Definition cast_circ_to_list : QuotientTransfer.RepCast CircularRing ListRing :=
  QuotientTransfer.mkRepCast CircularRing ListRing
    (fun c => mkListRing (cr_to_list c))
    (fun c => cr_wf c = true)
    (fun r => lr_wf r = true)
    cr_to_list_wf.

Definition cast_roundtrip : QuotientTransfer.RepCast ListRing ListRing :=
  QuotientTransfer.cast_comp cast_circ_to_list cast_list_to_circ (fun _ H => H).

Theorem cast_preserves_ring_wf : forall r : ListRing,
  lr_wf r = true ->
  lr_wf (QuotientTransfer.rc_fwd cast_roundtrip r) = true /\
  QuotientTransfer.rc_fwd cast_roundtrip r = r.
Proof.
  intros [xs] Hwf. split.
  - exact (QuotientTransfer.rc_pres cast_roundtrip (mkListRing xs) Hwf).
  - unfold cast_roundtrip, QuotientTransfer.cast_comp, cast_circ_to_list, cast_list_to_circ.
    simpl. rewrite cr_to_list_of_list by exact Hwf. reflexivity.
Qed.

Definition vlr_to_vcr (r : ValidListRing) : ValidCircRing :=
  mkVCR (cr_of_list (vlr_raw r)) (cr_of_list_wf (vlr_raw r) (vlr_wf r)).

Definition vcr_to_vlr (c : ValidCircRing) : ValidListRing :=
  mkVLR (mkListRing (cr_to_list (vcr_raw c))) (cr_to_list_wf (vcr_raw c) (vcr_wf c)).

Definition ring_trocq_r2b : TrocqRel ValidListRing ValidCircRing QuotientTransfer.R2b :=
  QuotientTransfer.mkParamRel ValidListRing ValidCircRing QuotientTransfer.R2b
    ring_rel
    vlr_to_vcr
    (fun r => eq_sym (cr_to_list_of_list (vlr_raw r) (vlr_wf r)))
    I
    vcr_to_vlr
    (fun _ => eq_refl)
    I
    I.

Theorem trocq_transfer_fifo :
  (forall r : ValidListRing, list_fifo_prop r) ->
  forall c : ValidCircRing, circ_fifo_prop c.
Proof.
  exact (QuotientTransfer.transfer_prop_r2b
    ValidListRing ValidCircRing list_fifo_prop circ_fifo_prop
    ring_trocq_r2b fifo_step_transport).
Qed.

Theorem trocq_transfer_count :
  (forall r : ValidListRing, list_count_prop r) ->
  forall c : ValidCircRing, circ_count_prop c.
Proof.
  exact (QuotientTransfer.transfer_prop_r2b
    ValidListRing ValidCircRing list_count_prop circ_count_prop
    ring_trocq_r2b count_step_transport).
Qed.

Theorem trocq_transfer_full_refusal :
  (forall r : ValidListRing, list_full_refusal_prop r) ->
  forall c : ValidCircRing, circ_full_refusal_prop c.
Proof.
  exact (QuotientTransfer.transfer_prop_r2b
    ValidListRing ValidCircRing list_full_refusal_prop circ_full_refusal_prop
    ring_trocq_r2b full_refusal_step_transport).
Qed.

(* Exact R4 equivalence between ValidListRing and the client-facing CanonicalRingView *)
Record CanonicalRingView : Type := mkCRV {
  crv_items : list nat;
  crv_wf : (length crv_items <=? RING_CAP) = true;
}.

Definition view_fifo_prop (v : CanonicalRingView) : Prop :=
  list_fifo_prop (mkVLR (mkListRing (crv_items v)) (crv_wf v)).

Definition vlr_to_crv (r : ValidListRing) : CanonicalRingView :=
  mkCRV (lr_items (vlr_raw r)) (vlr_wf r).

Definition crv_to_vlr (v : CanonicalRingView) : ValidListRing :=
  mkVLR (mkListRing (crv_items v)) (crv_wf v).

Lemma crv_to_vlr_to_crv : forall v, vlr_to_crv (crv_to_vlr v) = v.
Proof.
  intros [items Hwf]. reflexivity.
Qed.

Lemma vlr_to_crv_to_vlr : forall r, crv_to_vlr (vlr_to_crv r) = r.
Proof.
  intros [[items] Hwf]. reflexivity.
Qed.

Definition ring_view_r4 : TrocqRel ValidListRing CanonicalRingView QuotientTransfer.R4 :=
  QuotientTransfer.mkParamRel ValidListRing CanonicalRingView QuotientTransfer.R4
    (fun r v => vlr_to_crv r = v)
    vlr_to_crv
    (fun _ => eq_refl)
    (fun _ _ _ H1 H2 => eq_trans (eq_sym H1) H2)
    crv_to_vlr
    (fun v => crv_to_vlr_to_crv v)
    vlr_to_crv_to_vlr
    crv_to_vlr_to_crv.

Theorem trocq_r4_equiv_fifo :
  (forall r : ValidListRing, list_fifo_prop r) <->
  (forall v : CanonicalRingView, view_fifo_prop v).
Proof.
  apply (QuotientTransfer.transfer_equiv_r4
    ValidListRing CanonicalRingView list_fifo_prop view_fifo_prop ring_view_r4).
  intros [[items] Hwf] [vitems Hvwf] Hrel.
  unfold QuotientTransfer.pr_R, ring_view_r4, vlr_to_crv in Hrel. simpl in Hrel.
  inversion Hrel. subst vitems.
  replace Hvwf with Hwf by apply bool_uip.
  reflexivity.
Qed.
(* END: trocq_candidate *)

(* ================================================================= *)
(* Part 5: Negative Controls                                         *)
(* ================================================================= *)

Theorem insufficient_class_refused :
  QuotientTransfer.rel_le QuotientTransfer.R2b QuotientTransfer.R1 = false /\
  QuotientTransfer.rel_le QuotientTransfer.R4 QuotientTransfer.R1 = false /\
  exists (p : TrocqRel nat bool QuotientTransfer.R1) (P : nat -> Prop) (Q : bool -> Prop),
    (forall a b, QuotientTransfer.pr_R p a b -> P a -> Q b) /\
    (forall a, P a) /\
    ~ (forall b, Q b).
Proof.
  split; [reflexivity |].
  split; [reflexivity |].
  exists (QuotientTransfer.mkParamRel nat bool QuotientTransfer.R1
    (fun _ b => b = true)
    (fun _ => true)
    (fun _ => eq_refl)
    I
    (fun _ => 0)
    I I I).
  exists (fun _ => True), (fun b => b = true).
  repeat split.
  - intros a b Hab _. exact Hab.
  - intro Hall. specialize (Hall false). discriminate.
Qed.

Definition broken_ring_rel (r : ValidListRing) (c : ValidCircRing) : Prop :=
  vlr_count r = vcr_count c.

Theorem broken_relation_counterexample :
  exists (r : ValidListRing) (c : ValidCircRing),
    broken_ring_rel r c /\
    fst (vlr_pop r) = Some 10 /\
    fst (vcr_pop c) = Some 20 /\
    fst (vlr_pop r) <> fst (vcr_pop c).
Proof.
  assert (Hlr : lr_wf (mkListRing [10; 20]) = true) by reflexivity.
  assert (Hcr : cr_wf (mkCircRing 0 2 (mkArray 20 10 0 0)) = true) by reflexivity.
  exists (mkVLR (mkListRing [10; 20]) Hlr).
  exists (mkVCR (mkCircRing 0 2 (mkArray 20 10 0 0)) Hcr).
  repeat split; try reflexivity.
  discriminate.
Qed.

End ProofTransferTrial.
