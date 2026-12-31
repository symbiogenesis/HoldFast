(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia FSets.FMapPositive.
Require Import packet_steps packet_execution packet_residue packet_scratch packet_capability_bits.
Import ListNotations.

(* Reconstruct visible state using only the effects of a retired prefix.
   The [instruction evaluator](packet_steps.v#execute) derives its operands
   independently from the starting state and the linked text. *)
Module PacketObservation.
Import PacketSteps.
Local Open Scope N_scope.

Definition register v :=
  match v with C.Unknown => None | _ => Some (tag v, packed v) end.

Definition live v :=
  match v with C.Unknown | C.Scalar _ => false | _ => true end.

Definition update r g (state : option (N*N) * C.Value * bool) effect :=
  match effect with
  | Register i flag bits =>
      if r =? i then (Some (flag, bits), PacketCapabilityBits.decode flag bits, snd state) else state
  | Store addr _ flag _ => if g =? addr / 8 then (fst state, flag =? 1) else state
  | _ => state
  end.

Definition view s r g := (register (bank s r), bank s r, live (tags s g)).
Definition predicts s (result : Result) :=
  forall changes t, result = Some (changes, t) ->
    forall r g, fold_left (update r g) changes (view s r g) = view t r g.

Lemma refused s : predicts s None.
Proof. intros es t eq. discriminate. Qed.

Lemma written s next stack rd v : predicts s (write s next stack rd v).
Proof.
  unfold write. destruct (valid v) eqn:ok; [|apply refused].
  destruct (rd =? 0); intros es t eq r g; injection eq as <- <-; [reflexivity|].
  cbn [fold_left update view bank tags]. unfold view. cbn [bank tags]. unfold replace.
  destruct (r =? rd); [|reflexivity].
  rewrite (PacketCapabilityBits.roundtrip _ ok).
  destruct v; try reflexivity; discriminate.
Qed.

Lemma loaded_register s rd addr width bits v : predicts s (loaded s rd addr width bits v).
Proof.
  unfold loaded. pose proof (written s (pc s + 4) (returns s) rd v) as h.
  destruct (write _ _ _ _ _) as [[es t]|]; [|apply refused].
  intros changes u eq. injection eq as <- <-. exact (h _ _ eq_refl).
Qed.

Lemma reading s rd addr width tagged : predicts s (read s rd addr width tagged).
Proof.
  unfold read. destruct (B.little_endian _ _ _); [|apply refused].
  destruct tagged; [destruct (_ && _)|]; first [apply refused|apply loaded_register].
Qed.

Lemma storing s addr width src :
  valid src = true -> predicts s (store_value s addr width src).
Proof.
  intros ok es t eq r g. unfold store_value in eq. injection eq as <- <-.
  unfold view. cbn [fold_left update bank tags]. unfold replace.
  destruct (g =? addr / 8); [destruct src; try reflexivity; discriminate|reflexivity].
Qed.

Lemma access s w rd src base : predicts s (transfer s w rd src base).
Proof.
  unfold transfer. destruct base; try apply refused.
  cbv zeta. destruct (_ && _); [|apply refused].
  destruct (F.bits w 0 7 =? 0x23).
  - destruct (_ && _) eqn:passed; [|apply refused].
    apply storing. now rewrite !andb_true_iff in passed; destruct passed as [[ok _] _].
  - destruct (_ && _); [apply reading|apply refused].
Qed.

Lemma branching s w x y : predicts s (branch s w x y).
Proof.
  unfold branch. destruct x, y; try apply refused.
  match goal with |- predicts _ (match ?b with Some _ => _ | _ => _ end) => destruct b end;
    [|apply refused]. intros es t eq. injection eq as <- <-. reflexivity.
Qed.

Lemma special s next bits : predicts s (Some ([Special 28 1 bits], jump s next)).
Proof. intros es t eq. injection eq as <- <-. reflexivity. Qed.

Theorem instruction s w : predicts s (execute s w).
Proof.
  unfold execute. cbv zeta.
  destruct (existsb _ _); [apply access|].
  destruct (F.bits w 0 7 =? 0x63); [apply branching|].
  destruct (F.bits w 0 7 =? 0x6f).
  - destruct (F.bits w 7 5 =? 1); [apply written|].
    destruct (F.bits w 7 5 =? 0); [|apply refused].
    intros es t eq. injection eq as <- <-. reflexivity.
  - destruct (w =? 0x700e7).
    + destruct (bank s _); first [apply refused|apply written].
    + destruct (w =? 0x8067).
      * destruct (bank s _); try apply refused. destruct (returns s); [apply refused|].
        destruct (_ =? _); [|apply refused]. intros es t eq. injection eq as <- <-. reflexivity.
      * destruct (F.bits w 0 7 =? 0x37); [apply written|].
        destruct (F.bits w 0 7 =? 0x17); [apply written|].
        destruct (w =? 0x03c4805b); [|apply written].
        destruct (bank s _); try apply refused. destruct (_ =? _); [|apply refused].
        apply special.
Qed.

Definition recovered s seen t :=
  (forall r g, fold_left (update r g) (flat_map effects seen) (view s r g) = view t r g) /\
  PacketScratch.reflects (memory s) (PacketExecution.transfers seen) (memory t).

Theorem recover text s seen t : Steps text s seen t -> recovered s seen t.
Proof.
  intro path. split; [|now apply (PacketScratch.all_transfers text)].
  induction path as [s|s w changes u tail last active fetch_at step rest ih]; intros r g.
  - reflexivity.
  - cbn [flat_map effects]. rewrite fold_left_app, (instruction s w _ _ step). apply ih.
Qed.

(* Determinism of a matching prefix is needed even if the purported suffix
   never finishes, or takes a different path to the same final state. *)
Lemma through text s seen u :
  Steps text s seen u -> forall tail t, Steps text s (seen ++ tail) t -> Steps text u tail t.
Proof.
  induction 1 as [s|s w es v more u live fetch_at step later ih]; intros tail t path.
  - exact path.
  - inversion path as [|a x changes b rest z active got ran after]; subst.
    rewrite step in ran. injection ran as <-. eauto.
Qed.

Theorem boundary text s seen row tail last :
  Steps text s (seen ++ row :: tail) last ->
  exists u v,
    Steps text s seen u /\ recovered s seen u /\
    stopped u = false /\ pc u = location row /\
    fetch text (pc u) = Some (word row) /\
    execute u (word row) = Some (effects row, v) /\ Steps text v tail last.
Proof.
  revert s. induction seen as [|first seen ih]; intros s path.
  - inversion path; subst. eexists s, _. split; [constructor|].
    split; [apply (recover text); constructor|]. repeat split; eassumption.
  - inversion path as [|a x changes b rest z active got ran after]; subst.
    destruct (ih _ after) as [u [v [prev [_ next]]]].
    exists u, v. assert (prefix : Steps text s (retired (pc s) x changes :: seen) u)
      by (econstructor; eauto).
    split; [exact prefix|]. split; [now apply (recover text)|exact next].
Qed.

Theorem first_difference text s seen expected tail last actual :
  Steps text s (seen ++ expected :: tail) last -> expected <> actual ->
  forall later other, ~ Steps text s (seen ++ actual :: later) other.
Proof.
  intros path differs later other rival.
  destruct (boundary _ _ _ _ _ _ path) as [u [v [prefix [_ [live [here [got [ran rest]]]]]]]].
  pose proof (through _ _ _ _ prefix _ _ rival) as suffix.
  inversion suffix as [|a x changes b more z active fetched result after]; subst.
  rewrite got in fetched. injection fetched as <-. rewrite ran in result. injection result as <- <-.
  apply differs. rewrite here. now destruct expected.
Qed.

(* Count every dynamic occurrence by PC. Enumerate the entire linked
   segment in word order, including untaken branches and dormant code. *)
Definition hits (table : PositiveMap.t N) addr :=
  match PositiveMap.find (N.succ_pos addr) table with Some n => n | None => 0 end.

Fixpoint collect (rows : list Sample) : PositiveMap.t N :=
  match rows with
  | [] => PositiveMap.empty N
  | row :: rest =>
      let table := collect rest in
      PositiveMap.add (N.succ_pos (location row)) (N.succ (hits table (location row))) table
  end.

Theorem frequency rows addr :
  hits (collect rows) addr = N.of_nat (count_occ N.eq_dec (map location rows) addr).
Proof.
  induction rows as [|row rows ih].
  - unfold hits. cbn [collect]. now rewrite PositiveMap.gempty.
  - cbn [collect map count_occ]. destruct (N.eq_dec (location row) addr) as [same|other].
    + rewrite same, Nat2N.inj_succ. unfold hits at 1. now rewrite PositiveMap.gss, ih.
    + unfold hits at 1. rewrite PositiveMap.gso; [exact ih|].
      intro eq. apply (f_equal Pos.pred_N) in eq. rewrite !N.pos_pred_succ in eq. congruence.
Qed.

Definition address k := F.base + 4 * N.of_nat k.

Definition coverage (text : list N) rows :=
  let table := collect rows in
  map (fun k => hits table (address k)) (seq 0 (length text)).

Theorem site text rows k :
  nth_error (coverage text rows) k =
    if Nat.ltb k (length text) then
      Some (N.of_nat (count_occ N.eq_dec (map location rows) (address k)))
    else None.
Proof.
  unfold coverage. rewrite nth_error_map, nth_error_seq.
  destruct (Nat.ltb _ _); [cbn [option_map]; now rewrite frequency|reflexivity].
Qed.

Definition certified text rows counts :=
  (forall k, nth_error counts k =
    if Nat.ltb k (length text) then
      Some (N.of_nat (count_occ N.eq_dec (map location rows) (address k)))
    else None) /\
  (forall scratch old saved,
    let s := PacketResidue.previous scratch old saved in
    (forall seen row tail, rows = seen ++ row :: tail ->
      exists u v, Steps text s seen u /\ recovered s seen u /\
        stopped u = false /\ pc u = location row /\
        fetch text (pc u) = Some (word row) /\
        execute u (word row) = Some (effects row, v) /\
        (exists last, Steps text v tail last /\ stopped last = true)) /\
    (forall seen row tail actual, rows = seen ++ row :: tail -> row <> actual ->
      forall later other, ~ Steps text s (seen ++ actual :: later) other)).

Theorem certify i entered rows a m es counts :
  PacketResidue.independent i entered rows a m es ->
  coverage (F.linked i) rows = counts ->
  certified (F.linked i) rows counts.
Proof.
  intros history <-. split; [apply site|]. intros scratch old saved.
  destruct (history scratch old saved) as [p [t [u [v [last [_ [[run [done _]] _]]]]]]].
  change (Steps (F.linked i) (PacketResidue.previous scratch old saved) rows last) in run.
  split.
  - intros seen row tail eq. rewrite eq in run.
    destruct (boundary _ _ _ _ _ _ run) as [before [after [path [state [active [here [got [step rest]]]]]]]].
    exists before, after. repeat (split; [assumption|]). now exists last.
  - intros seen row tail actual eq diff. rewrite eq in run.
    now apply (first_difference _ _ _ _ _ _ _ run diff).
Qed.

End PacketObservation.
