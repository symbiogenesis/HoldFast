(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import mutation_cell_laws counter_word counter_history publication_order
  counter_publication counter_footprint counter_receipt counter_pending counter_collection.
Import ListNotations.

(* The straight-line LP64 [development object](../toolchain/counter_probe.py).
   The caller supplies the address interpretation, complete physical
   inventory and private record. Only the declared scalar registers,
   memory effects and return are observed. *)
Module CounterInstructions.
Import MutationCellLaws CounterWord CounterHistory CounterPublication
  CounterFootprint CounterReceipt CounterPending.
Local Open Scope N_scope.

Inductive Op :=
| FetchAdd
| LoadOne
| StoreWord (source offset : N)
| Return.

(* All eight stores use x12 as their base and nonnegative immediates.
   Re-encoding checks the opcode, width, both registers and split immediate. *)
Definition encoding op :=
  match op with
  | FetchAdd => opcode
  | LoadOne => 0x13 + 11 * 2^7 + 1 * 2^20
  | StoreWord r off => 0x23 + (off mod 32) * 2^7 + 3 * 2^12 + 12 * 2^15 +
                       r * 2^20 + (off / 32) * 2^25
  | Return => 0x67 + 1 * 2^15
  end.

Definition decode w :=
  if w =? encoding FetchAdd then Some FetchAdd else
  if w =? encoding LoadOne then Some LoadOne else
  if w =? encoding Return then Some Return else
  let r := (w / 2^20) mod 32 in
  let off := (w / 2^7) mod 32 + (w / 2^25) * 32 in
  if (10 <=? r) && (r <=? 17) && (off <=? 56) && (off mod 8 =? 0) &&
     (w =? encoding (StoreWord r off))
  then Some (StoreWord r off) else None.

Definition body :=
  [FetchAdd; StoreWord 10 56; StoreWord 11 48; LoadOne;
   StoreWord 17 40; StoreWord 16 32; StoreWord 15 24;
   StoreWord 14 16; StoreWord 13 8; StoreWord 11 0; Return].
Definition approved words :=
  if list_eq_dec N.eq_dec words (map encoding body) then true else false.

Theorem decoded words :
  approved words = true ->
  map decode words = map (@Some Op) body /\ length words = 11%nat.
Proof.
  unfold approved. destruct (list_eq_dec _ _ _); [subst|discriminate].
  intros _. vm_compute. split; reflexivity.
Qed.

Record Cpu := cpu {
  regs : N -> N;
  mem : Memory;
  commits : nat;
  stores : nat;
  returned : bool
}.
Definition set (r : N -> N) j v := fun i => if i =? j then v else r i.

Definition issue l m op :=
  let r := regs m in
  if returned m then None else
  match op with
  | FetchAdd =>
      if r 10 =? cursor (count l) then
        match execute (count l) (mem m) opcode (r 11) with
        | Some (old, next) =>
            Some (cpu (set r 10 old) next (S (commits m)) (stores m) false)
        | None => None
        end
      else None
  | LoadOne => Some (cpu (set r 11 1) (mem m) (commits m) (stores m) false)
  | StoreWord source off =>
      if (r 12 =? address l) && (off <=? 56) && (off mod 8 =? 0) then
        Some (cpu r (store_scalar (mem m) (r 12 + off) 8 (r source))
          (commits m) (S (stores m)) false)
      else None
  | Return => Some (cpu r (mem m) (commits m) (stores m) true)
  end.

Fixpoint drive l m words :=
  match words with
  | [] => Some m
  | w :: more =>
      match w with
      | Some op =>
          match issue l m op with
          | Some next => drive l next more
          | None => None
          end
      | None => None
      end
  end.

Definition run_body l m words := drive l m (map decode words).

Definition inputs l c (rest : N -> N) : N -> N :=
  fun i => match i with
  | 10 => cursor (count l)
  | 11 => N.of_nat (amount c)
  | 12 => address l
  | 13 => N.of_nat (ch_cell (worker c))
  | 14 => N.of_nat (ch_gen (worker c))
  | 15 => N.of_nat (ch_index (worker c))
  | 16 => N.of_nat (ticket c)
  | 17 => N.of_nat (revision c)
  | _ => rest i
  end.

Definition entry l c s rest := cpu (inputs l c rest) (bank s) 0 0 false.
Definition outcome l c t rest :=
  cpu (set (set (inputs l c rest) 10 (before c)) 11 1) (bank (counter t)) 1 8 true.

Theorem addresses_fit l cc off :
  check l cc = true -> off <= 56 -> off mod 8 = 0 ->
  base (private l) <= address l + off /\
  address l + off + 8 <= top (private l) /\
  address l + off + 8 <= 2^64 /\ (address l + off) mod 8 = 0.
Proof.
  intros ok within aligned.
  destruct (regions _ _ ok) as [_ [_ [_ [_ [_ [_ [lo [hi [limit' [bound [addr _]]]]]]]]]]].
  rewrite N.Div0.add_mod. rewrite addr, aligned. repeat split; lia.
Qed.

Lemma saved_bytes p c m :
  store_scalar
    (store_scalar
      (store_scalar
        (store_scalar
          (store_scalar
            (store_scalar
              (store_scalar
                (store_scalar m (p + 56) 8 (before c))
                (p + 48) 8 (N.of_nat (amount c)))
              (p + 40) 8 (N.of_nat (revision c)))
            (p + 32) 8 (N.of_nat (ticket c)))
          (p + 24) 8 (N.of_nat (ch_index (worker c))))
        (p + 16) 8 (N.of_nat (ch_gen (worker c))))
      (p + 8) 8 (N.of_nat (ch_cell (worker c))))
    (p + 0) 8 1 = write_words p (fields c) m.
Proof.
  unfold fields, encode. cbn [write_words]. rewrite N.add_0_r, <- !N.add_assoc. reflexivity.
Qed.

Theorem executed words l c s rest m :
  approved words = true ->
  execute (count l) (bank s) opcode (N.of_nat (amount c)) = Some (before c, m) ->
  run_body l (entry l c s rest) words =
    Some (cpu (set (set (inputs l c rest) 10 (before c)) 11 1)
      (write_words (address l) (fields c) m) 1 8 true).
Proof.
  intros ok update. unfold run_body, entry. rewrite (proj1 (decoded _ ok)).
  unfold body. cbn [map drive issue returned mem regs stores commits inputs].
  rewrite N.eqb_refl, update. rewrite <- saved_bytes.
  repeat (cbn [drive issue returned mem regs stores commits set inputs andb N.eqb N.leb N.compare Pos.compare Pos.compare_cont Pos.eqb N.modulo];
          rewrite N.eqb_refl). reflexivity.
Qed.

Lemma accepted_update d h s k n old next :
  step d h s (Commit k n old) = Some next ->
  execute d (bank s) opcode n = Some (old, bank next).
Proof.
  unfold step. destruct (handle_valid _ _); [|discriminate].
  destruct (take_req _ _) as [[tok rest]|]; [|discriminate].
  destruct (cc_commit_add _ _ _); [|discriminate].
  destruct (execute _ _ _ _) as [[seen after]|]; [|discriminate].
  destruct (_ && _) eqn:matched; [|discriminate].
  rewrite andb_true_iff, !N.eqb_eq in matched. destruct matched as [_ ->].
  intro ok. now inversion ok.
Qed.

Theorem bound_to_charge words l h s b xs retired k timing old t rest :
  approved words = true -> storage_valid b -> Valid (count l) s ->
  begin_charge l h s b xs retired k timing old = Some t ->
  let c := expected h k b xs old in
  run_body l (entry l c s rest) words = Some (outcome l c t rest) /\
  Waiting l c t /\ regs (outcome l c t rest) 10 = cc_committed (cell s) /\
  observe (count l) (mem (outcome l c t rest)) = Some (old + N.of_nat (length xs)).
Proof.
  intros accepted good safe started c.
  destruct (reserved _ _ _ _ _ _ _ _ _ _ good safe started) as [live [seen [observed _]]].
  split; [|split; [assumption|split; assumption]].
  unfold begin_charge, consume in started. destruct (_ && _) in started; [|discriminate].
  destruct (deliver _ _ _ _ _) as [[held data]|] eqn:recv; [|discriminate].
  destruct (delivered _ _ _ _ _ _ _ good recv) as [-> _].
  destruct (step _ _ _ _) as [next|] eqn:moved; [|discriminate]. inversion started; subst t.
  exact (executed _ l c s rest _ accepted (accepted_update _ _ _ _ _ _ _ moved)).
Qed.

End CounterInstructions.
