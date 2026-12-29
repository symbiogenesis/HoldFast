(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import mutation_cell_laws counter_word counter_history counter_footprint.
Import ListNotations.

(* Private scalar completion records on the same byte and tag bank as
   the [counter operation](counter_word.v#exact_add). *)
Module CounterReceipt.
Import MutationCellLaws CounterWord CounterHistory CounterFootprint.
Local Open Scope N_scope.

Definition word p m := if tags m p then None else load 8 p (bytes m).

Fixpoint read_words p n m :=
  match n with
  | O => Some []
  | S k =>
      match word p m, read_words (p + 8) k m with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
  end.

Fixpoint write_words p vs m :=
  match vs with
  | [] => m
  | v :: rest => store_scalar (write_words (p + 8) rest m) p 8 v
  end.

Theorem same_words p n m m' :
  Agrees p (8 * N.of_nat n) m m' -> read_words p n m' = read_words p n m.
Proof.
  revert p. induction n as [|n ih]; intros p keep; [reflexivity|].
  cbn [read_words]. rewrite Nat2N.inj_succ in keep.
  rewrite (ih (p + 8)) by (eapply CounterFootprint.subset; [exact keep|lia|lia]).
  destruct keep as [data flag]. unfold word. rewrite flag by lia.
  rewrite (load_ext 8 p (bytes m') (bytes m)) by (intros; apply data; lia).
  reflexivity.
Qed.

Lemma after_store p v m : v <= U64_MAX -> word p (store_scalar m p 8 v) = Some v.
Proof.
  intro fits. unfold word. cbn [store_scalar tags bytes].
  assert (covered : apart p (p + 8) p (p + N.of_nat 8) = false).
  { destruct (apart _ _ _ _) eqn:test; [apply apart_iff in test; lia|reflexivity]. }
  rewrite covered. apply roundtrip.
  change (v < 18446744073709551616). unfold U64_MAX in fits. lia.
Qed.

Theorem exact_record p vs m :
  forallb (fun v => v <=? U64_MAX) vs = true ->
  read_words p (length vs) (write_words p vs m) = Some vs.
Proof.
  revert p. induction vs as [|v vs ih]; intros p fits; [reflexivity|].
  cbn [forallb] in fits. rewrite andb_true_iff, N.leb_le in fits.
  cbn [length read_words write_words]. rewrite after_store by tauto.
  rewrite (same_words (p + 8) (length vs) (write_words (p + 8) vs m))
    by (apply store_preserves; lia). now rewrite ih by tauto.
Qed.

Theorem record_frame p vs m x n :
  p + 8 * N.of_nat (length vs) <= x \/ x + n <= p ->
  Agrees x n m (write_words p vs m).
Proof.
  revert p. induction vs as [|v vs ih]; intros p apart; [apply same|].
  cbn [length] in apart. rewrite Nat2N.inj_succ in apart.
  cbn [write_words]. eapply combine; [apply ih|apply store_preserves]; lia.
Qed.

Definition encode (h : CountHandle) k event amount old :=
  [1; N.of_nat (ch_cell h); N.of_nat (ch_gen h); N.of_nat (ch_index h);
   N.of_nat k; N.of_nat event; N.of_nat amount; old].

Definition vacant := repeat 0 8.
Definition inspect l s := read_words (address l) 8 (bank s).
Definition has l s expected :=
  match inspect l s with
  | Some values => if list_eq_dec N.eq_dec values expected then true else false
  | None => false
  end.

Lemma has_iff l s expected : has l s expected = true <-> inspect l s = Some expected.
Proof.
  unfold has. destruct (inspect l s) as [values|]; [|split; discriminate].
  destruct (list_eq_dec _ _ _); split; congruence.
Qed.

Theorem distinct h k event amount old h' k' event' amount' old' :
  encode h k event amount old = encode h' k' event' amount' old' ->
  h = h' /\ k = k' /\ event = event' /\ amount = amount' /\ old = old'.
Proof.
  destruct h, h'. unfold encode. cbn [ch_cell ch_gen ch_index].
  intro eq. injection eq as a b c d e f g.
  apply Nat2N.inj in a, b, c, d, e, f. subst. auto.
Qed.

Definition on_bank s m := state (cell s) (closed s) (joined s) m.
Definition record l s vs := on_bank s (write_words (address l) vs (bank s)).

Lemma changed_bank d s m : Valid d s -> observe d m = observe d (bank s) -> Valid d (on_bank s m).
Proof.
  intros safe same_count. destruct safe.
  constructor; cbn [on_bank bank joined closed cell]; try assumption.
  unfold represents. now rewrite same_count.
Qed.

Theorem installed l s vs :
  Valid (count l) s -> check l (cell s) = true -> length vs = 8%nat ->
  forallb (fun v => v <=? U64_MAX) vs = true ->
  Valid (count l) (record l s vs) /\ inspect l (record l s vs) = Some vs /\
  Agrees (cursor (count l)) 8 (bank s) (bank (record l s vs)).
Proof.
  intros valid ok size fits.
  assert (framed : Agrees (cursor (count l)) 8 (bank s) (bank (record l s vs))).
  { apply record_frame. rewrite size. destruct (regions _ _ ok) as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ away]]]]]]]]]]].
    exact away. }
  split.
  - apply changed_bank; [assumption|now apply still_observed].
  - split; [|assumption]. unfold inspect. rewrite <- size. now apply exact_record.
Qed.

(* A record adjacent to the counter with a multi-byte old value. *)
Definition demo_history := start demo_counter empty_bank 9 7.
Definition demo := encode a 2 8 2 0x120056.
Definition seeded_record := record demo_layout demo_history demo.

Example record_bytes :
  let m := bank seeded_record in
  inspect demo_layout seeded_record = Some demo /\
  bytes m 40 = Some 1 /\ bytes m 48 = Some 9 /\ bytes m 56 = Some 7 /\
  bytes m 64 = Some 0 /\ bytes m 72 = Some 2 /\ bytes m 80 = Some 8 /\
  bytes m 88 = Some 2 /\ bytes m 96 = Some 0x56 /\ bytes m 98 = Some 0x12 /\
  bytes m 103 = Some 0 /\ bytes m 104 = None /\
  observe demo_counter m = Some 0.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example record_controls :
  inspect demo_layout demo_history = None /\
  inspect demo_layout (on_bank seeded_record
    (memory (bytes (bank seeded_record)) (fun p => p =? 80))) = None /\
  has demo_layout (on_bank seeded_record (store_scalar (bank seeded_record) 103 1 1)) demo = false /\
  has demo_layout seeded_record vacant = false /\
  has demo_layout seeded_record (encode b 2 8 2 0x120056) = false /\
  has demo_layout seeded_record (encode a 2 8 1 0x120056) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

End CounterReceipt.
