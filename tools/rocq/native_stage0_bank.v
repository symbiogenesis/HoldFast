(* SPDX-License-Identifier: Apache-2.0 *)
(* Each [frame](native_stage0_layout.v#position) is a private array of
   granules. Two integer writes cannot reconstruct a capability. Integer
   views expose the cursor and a zero high word, not a hardware encoding. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_layout.
Import NativeStage0IR StageLayout ListNotations.
Local Open Scope nat_scope.

Module StageBank.

Inductive cell := Words (low high : N) | Reference (c : CapVal).
Definition bank := nat -> cell.
Definition empty : bank := fun _ => Words 0 0.
Definition pack v := match v with VInt n => Words n 0 | VCap c => Reference c end.
Definition unpack g := match g with Words n _ => VInt n | Reference c => VCap c end.
Definition tagged g := match g with Words _ _ => false | Reference c => cap_tag c end.
Definition low g := match g with Words a _ => a | Reference c => N.of_nat (cap_addr c) end.
Definition high g := match g with Words _ b => b | Reference _ => 0%N end.
Definition replace (m : bank) i g : bank := fun j => if j =? i then g else m j.

Definition load (m : bank) k u :=
  let g := m (u / 2) in
  match k with
  | SlotCap => unpack g
  | SlotInt => VInt (if u mod 2 =? 0 then low g else high g)
  end.

Definition store (m : bank) k u v :=
  let g := m (u / 2) in
  replace m (u / 2)
    (match k with
     | SlotCap => pack v
     | SlotInt => let n := low (pack v) in
       if u mod 2 =? 0 then Words n (high g) else Words (low g) n
     end).

Theorem clear_tag m u v : tagged (store m SlotInt u v (u / 2)) = false.
Proof. unfold store, replace. rewrite Nat.eqb_refl. now destruct (u mod 2 =? 0). Qed.

Theorem save_cap m u c :
  tagged (store m SlotCap u (VCap c) (u/2)) = cap_tag c /\
  load (store m SlotCap u (VCap c)) SlotCap u = VCap c.
Proof. unfold load,store,replace. rewrite Nat.eqb_refl. auto. Qed.

Definition legal k v :=
  match k,v with SlotInt,VCap _ => False | _,_ => True end.

Lemma reload m k u v :
  legal k v -> load (store m k u v) k u = v.
Proof.
  unfold load,store,replace. rewrite Nat.eqb_refl.
  destruct k,v; try contradiction; try reflexivity. now destruct (u mod 2 =? 0).
Qed.

Lemma half i : i = 2 * (i / 2) + i mod 2 /\ i mod 2 < 2.
Proof. split; [apply Nat.div_mod|apply Nat.mod_upper_bound]; lia. Qed.

Lemma even ks i : position ks SlotCap i mod 2 = 0.
Proof. unfold position. rewrite Nat.mul_comm. apply Nat.Div0.mod_mul. Qed.

Theorem distinct ks i k j h m v :
  nth_error ks i = Some k -> nth_error ks j = Some h -> i <> j ->
  load (store m k (position ks k i) v) h (position ks h j) =
  load m h (position ks h j).
Proof.
  intros A B D. pose proof (separate _ _ _ _ _ A B D) as S.
  pose proof (half (position ks k i)). pose proof (half (position ks h j)).
  pose proof (even ks i). pose proof (even ks j).
  unfold load, store, replace.
  destruct (position ks h j / 2 =? position ks k i / 2) eqn:E; [|reflexivity].
  apply Nat.eqb_eq in E. rewrite E.
  destruct k,h; cbn [width] in S; try lia.
  destruct (position ks SlotInt i mod 2 =? 0) eqn:L,
           (position ks SlotInt j mod 2 =? 0) eqn:R;
    try reflexivity; apply Nat.eqb_eq in L,R || apply Nat.eqb_neq in L,R; lia.
Qed.

Definition slots ks (s : nat -> SlotKind * IRVal) m :=
  forall i k, nth_error ks i = Some k ->
    s i = (k,load m k (position ks k i)).

Lemma zero ks : slots ks (init_frame_slots ks) empty.
Proof.
  intros i k H. unfold init_frame_slots. rewrite (nth_error_nth _ _ _ H).
  unfold load, empty. destruct k; [now destruct (_ =? 0)|reflexivity].
Qed.

Lemma put ks s m i k v :
  slots ks s m -> nth_error ks i = Some k -> legal k v ->
  slots ks (upd_slot s i k v) (store m k (position ks k i) v).
Proof.
  intros A H L j h J. unfold upd_slot.
  destruct (j =? i) eqn:E.
  - apply Nat.eqb_eq in E. subst. rewrite H in J. injection J as <-. now rewrite reload.
  - apply Nat.eqb_neq in E. rewrite (distinct ks i k j h m v H J ltac:(congruence)). auto.
Qed.

(* The first 24 virtual registers use numbers 8 through 31. Each later
   register has a private full granule since it can hold either kind.
   Saving the hardware window at a call uses the same representation. *)
Definition window := 24.
Definition overflow n := 16 * (n - window).
Definition saved n := 16 * Nat.min window n.

Record file := File { hard : nat -> IRVal; soft : bank }.
Definition encode (r : nat -> IRVal) :=
  File (fun j => r (j - 8)) (fun i => pack (r (window + i))).
Definition fetch f i :=
  if i <? window then hard f (8 + i) else unpack (soft f (i-window)).
Definition assign f i v :=
  if i <? window
  then File (upd_reg (hard f) (8 + i) v) (soft f)
  else File (hard f) (replace (soft f) (i-window) (pack v)).
Definition suspend f : bank := fun i => pack (hard f (8 + i)).
Definition restore (m : bank) cold :=
  File (fun j => unpack (m (j - 8))) cold.

Theorem locations n i :
  i < n ->
  (i < window /\ 8 <= 8 + i < 32 /\ 16 * i + 16 <= saved n) \/
  (window <= i /\ 16 * (i - window) + 16 <= overflow n).
Proof. unfold saved,overflow,window. lia. Qed.

Lemma roundtrip v : unpack (pack v) = v.
Proof. now destruct v. Qed.

Lemma encoded r i : fetch (encode r) i = r i.
Proof.
  unfold fetch, encode. cbn [hard soft].
  destruct (i <? window) eqn:H.
  - now replace (8+i-8) with i by lia.
  - apply Nat.ltb_ge in H. rewrite roundtrip. now replace (window + (i-window)) with i by lia.
Qed.

Theorem recovered f i : fetch (restore (suspend f) (soft f)) i = fetch f i.
Proof.
  unfold fetch,restore,suspend. cbn [hard soft].
  destruct (i <? window); [rewrite roundtrip|reflexivity]. now replace (8+i-8) with i by lia.
Qed.

Theorem update f i v j : fetch (assign f i v) j = upd_reg (fetch f) i v j.
Proof.
  unfold fetch, assign, upd_reg, replace.
  destruct (i <? window) eqn:A, (j <? window) eqn:B;
    cbn [hard soft]; try rewrite B; try rewrite roundtrip;
    (apply Nat.ltb_lt in A || apply Nat.ltb_ge in A);
    (apply Nat.ltb_lt in B || apply Nat.ltb_ge in B).
  all: repeat match goal with
    | |- context [if ?x =? ?y then _ else _] =>
      let H := fresh in destruct (x =? y) eqn:H; [apply Nat.eqb_eq in H|apply Nat.eqb_neq in H]
    end; try lia; try reflexivity; apply roundtrip.
Qed.

Example controls :
  let c := mkCapVal true 2 10 3 true false in
  let f := encode (fun _ => VCap c) in
  let g := assign (assign f 23 (VInt 41)) 24 (VCap c) in
  let m := store empty SlotCap 2 (VCap c) in
  fetch (restore (suspend g) (soft g)) 23 = VInt 41 /\
  fetch g 24 = VCap c /\
  tagged (store m SlotInt 2 (VInt 3) 1) = false /\
  tagged (store m SlotInt 3 (VInt 0) 1) = false /\
  tagged (store m SlotInt 4 (VInt 0) 1) = true /\
  load (store m SlotInt 3 (VInt 7)) SlotInt 2 = VInt 3 /\
  load (store m SlotInt 2 (VInt 7)) SlotInt 3 = VInt 0 /\
  tagged (store empty SlotInt 3 (VCap c) 1) = false.
Proof. vm_compute. repeat split. Qed.

End StageBank.
