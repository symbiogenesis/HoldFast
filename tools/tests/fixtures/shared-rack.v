(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import List PeanoNat.
Require Import Rack loan_semantics.
Import ListNotations HoldFast_SharedRack LoanSemantics.

Definition rack (bid first second : nat) : machine_state :=
  {| st_mem := [(1, {| oe_borrowed := true;
                       oe_val := VRecord bid [(1, VScalar first); (2, VScalar second)] |})];
     st_loans := []; st_refs := []; st_next_bid := S bid |}.

Definition first_slot := PField (PRoot 1) 1.
Definition second_slot := PField (PRoot 1) 2.

Fixpoint run_rack (st : machine_state) (ops : list step_op) : option machine_state :=
  match ops with
  | [] => Some st
  | op :: rest =>
      match exec_step st op with
      | None => None
      | Some next => run_rack next rest
      end
  end.

Definition acquire :=
  [OpBorrow 1 1 None (PRoot 1) LSharedMut;
   OpBorrow 2 2 (Some 1) (PRoot 1) LSharedMut].

Definition observe := OpRead first_slot (Some 1).
Definition frame := OpRead second_slot (Some 1).
Definition update_ops (next : nat) (stop : bool) :=
  acquire ++ [observe; frame] ++
  (if stop then [] else [OpStableWrite first_slot (Some 2) next; frame; observe]) ++
  [observe; OpEndLoan 2; OpEndLoan 1].

Definition overwrite := OpStableWrite first_slot None 222.

Lemma rack_restored : forall bid x y next (stop : bool),
  run_rack (rack bid x y) (update_ops next stop) =
  Some (rack bid (if stop then x else next) y).
Proof. intros bid x y next []; repeat (cbn; rewrite Nat.eqb_refl); reflexivity. Qed.

Lemma rack_reused : forall bid x y next (stop : bool),
  run_rack (rack bid x y) (update_ops next stop ++ [overwrite]) =
  Some (rack bid 222 y).
Proof. intros bid x y next []; repeat (cbn; rewrite Nat.eqb_refl); reflexivity. Qed.

Definition nat_of := holdfast_int_to_nat 0.
Definition reused := holdfast_mk_int 0 (holdfast_nat_to_bits 8 222).

Theorem checked_rack_exits : forall bid (x y next : holdfast_int 0) (stop : bool),
  let pair := holdfast_d1_StablePair_ctor x y in
  let current := if stop then x else next in
  let result := holdfast_d5_Reading_ctor x current y in
  let st := rack bid (nat_of x) (nat_of y) in
  let ops := update_ops (nat_of next) stop in
  holdfast_d9_Update pair next stop = result /\
  holdfast_d9_Update_post_pair pair next stop = holdfast_d1_StablePair_ctor current y /\
  holdfast_d11_Reuse pair next stop = result /\
  holdfast_d11_Reuse_post_pair pair next stop = holdfast_d1_StablePair_ctor reused y /\
  run_rack st ops = Some (rack bid (nat_of current) (nat_of y)) /\
  run_rack st (ops ++ [overwrite]) = Some (rack bid (nat_of reused) (nat_of y)).
Proof.
  intros bid x y next []; repeat split; try reflexivity;
    first [apply rack_restored | apply rack_reused].
Qed.

Theorem checked_rack_conflicts : forall bid first second,
  let st := rack bid first second in
  run_rack st (acquire ++ [OpEndLoan 1]) = None /\
  run_rack st (acquire ++ [overwrite]) = None /\
  run_rack st (acquire ++ [OpUnstableWrite (PRoot 1) UDrop]) = None /\
  run_rack st (acquire ++ [OpBorrow 3 3 (Some 1) (PRoot 1) LExclusive]) = None /\
  run_rack st (acquire ++ [OpEndLoan 2; OpStableWrite first_slot (Some 2) 0]) = None /\
  run_rack st (acquire ++ [OpEndLoan 2; OpEndLoan 1; observe]) = None.
Proof. intros. repeat split; reflexivity. Qed.
