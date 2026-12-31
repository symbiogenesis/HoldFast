(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat Lia.
Require Import packet_steps packet_execution packet_residue packet_storage.
Import ListNotations.

(* Compare every prefix in the [stored representation](packet_storage.v#State)
   with the same fetches and effects in the [reference evaluator](packet_steps.v#Steps).
   Refusal stops before retirement. Architectural traps remain outside this model. *)
Module PacketStorageReplay.
Import PacketSteps PacketStorage.
Module R := PacketResidue.
Module E := PacketExecution.
Local Open Scope N_scope.

Lemma directions p s : Represents p s ->
  R.MoreState [] (expand p) s /\ R.MoreState [] s (expand p).
Proof.
  intros [here regs mem caps ret done]. split; constructor;
    try rewrite app_nil_r; try (symmetry; assumption); try assumption.
  all: intro n; right; first [apply regs|apply caps|symmetry; apply regs|symmetry; apply caps].
Qed.

Lemma same x y : R.extends x y -> R.extends y x -> forall i, y i = x i.
Proof.
  intros forward backward i.
  destruct (forward i), (backward i); congruence.
Qed.

Lemma transport p s t : Represents p s ->
  R.MoreState [] s t -> R.MoreState [] t s -> Represents p t.
Proof.
  intros [here regs mem caps ret done] [a f b g c d] [_ f' _ g' _ _].
  rewrite app_nil_r in b. constructor; try congruence.
  - intro r. rewrite (same _ _ f f' r). exact (regs r).
  - intro i. rewrite (same _ _ g g' i). exact (caps i).
Qed.

Definition matched (stored : option (list Effect * State)) (model : Result) :=
  match stored, model with
  | Some (es, q), Some (changes, t) => es = changes /\ Represents q t
  | None, None => True
  | _, _ => False
  end.

Theorem instruction p s w : Represents p s -> matched (step p w) (execute s w).
Proof.
  intro h. destruct (directions p s h) as [to_model from_model].
  pose proof (R.instruction _ _ _ to_model w) as forward.
  pose proof (R.instruction _ _ _ from_model w) as backward.
  unfold step. destruct (execute (expand p) w) as [[es u]|] eqn:run.
  - destruct (forward _ _ eq_refl) as [t [ran gt]]. rewrite ran in backward |- *.
    destruct (backward _ _ eq_refl) as [v [eq lt]]. injection eq as <-.
    split; [reflexivity|]. exact (transport _ _ _ (PacketStorage.instruction _ _ _ _ run) gt lt).
  - destruct (execute s w) as [[es t]|]; [|exact I].
    destruct (backward _ _ eq_refl) as [v [eq _]]. discriminate.
Qed.

Inductive Exit := Halted | Exhausted | NoFetch | Refused (word : N).

(* Both interpreters report the state before a failed fetch or refused
   instruction. Fuel counts retired instructions only. *)
Section Interpreter.
Context {A : Type} (where_at : A -> N) (done : A -> bool)
  (next : A -> N -> option (list Effect * A)) (text : list N).

Fixpoint run (fuel : nat) (s : A) : list Sample * Exit * A :=
  if done s then ([], Halted, s)
  else match fuel with
  | O => ([], Exhausted, s)
  | S n =>
      match fetch text (where_at s) with
      | None => ([], NoFetch, s)
      | Some w =>
          match next s w with
          | None => ([], Refused w, s)
          | Some (changes, u) =>
              let '(rest, reason, t) := run n u in
              (retired (where_at s) w changes :: rest, reason, t)
          end
      end
  end.
End Interpreter.

Definition replay := run address halted step.
Definition reference := run pc stopped execute.

Theorem agreement text fuel p s : Represents p s ->
  fst (replay text fuel p) = fst (reference text fuel s) /\
  Represents (snd (replay text fuel p)) (snd (reference text fuel s)).
Proof.
  unfold replay, reference. revert p s. induction fuel as [|n ih]; intros p s h;
    cbn [run]; rewrite (at_halt _ _ h); try rewrite (at_pc _ _ h);
    destruct (stopped s); try (split; [reflexivity|exact h]).
  destruct (fetch text (pc s)) as [w|]; [|split; [reflexivity|exact h]].
  pose proof (instruction _ _ w h) as ran.
  destruct (step p w) as [[es q]|], (execute s w) as [[changes t]|]; try contradiction.
  - destruct ran as [-> next]. specialize (ih _ _ next).
    destruct (run address _ _ _ _ _) as [[rows reason] v],
             (run pc _ _ _ _ _) as [[log why] u].
    cbn [fst snd] in ih. destruct ih as [eq rep]. injection eq as -> ->. now split.
  - split; [reflexivity|exact h].
Qed.

(* A successful prefix identifies its own final state even when the
   next instruction is unsupported. The halted test precedes exhaustion. *)
Theorem prefix text s rows t : Steps text s rows t ->
  reference text (length rows) s = (rows, if stopped t then Halted else Exhausted, t).
Proof.
  unfold reference. induction 1 as [s|s w es u tail t active got ran later ih].
  - cbn [run length]. now destruct (stopped s).
  - cbn [run length]. now rewrite active, got, ran, ih.
Qed.

Theorem completed text s rows t : Steps text s rows t -> stopped t = true ->
  forall fuel, fst (reference text fuel s) =
    (firstn fuel rows, if Nat.ltb fuel (length rows) then Exhausted else Halted).
Proof.
  unfold reference. induction 1 as [s|s w es u tail t active got ran later ih]; intros done [|n].
  - cbn [run]. now rewrite done.
  - cbn [run]. now rewrite done.
  - cbn [run]. now rewrite active.
  - cbn [run length firstn]. rewrite active, got, ran.
    specialize (ih done n). destruct (run _ _ _ _ _ _) as [[seen reason] v].
    cbn [fst] in ih. injection ih as -> ->. reflexivity.
Qed.

Definition reset (prior : N -> Word) old flags :=
  state F.base (fun r => if r =? 0 then Some (false, 0)
                        else if r =? 1 then Some (true, 0xc800000000000000)
                        else prior r)
    old flags [] false.

Definition background (prior : N -> Word) old flags :=
  R.previous (fun r => operand (prior r)) old (fun g => saved old (flags g) g).

Lemma starting prior old flags :
  Represents (reset prior old flags) (background prior old flags).
Proof.
  constructor; try reflexivity. intro r.
  cbn [bank expand registers reset background R.previous]. unfold replace.
  destruct (N.eqb_spec r 0) as [->|away]; [reflexivity|].
  destruct (r =? 1); reflexivity.
Qed.

Definition certified i entered rows args m es :=
  forall prior old flags,
    let play := fun n => replay (F.linked i) n (reset prior old flags) in
    (forall n, fst (play n) =
      (firstn n rows, if Nat.ltb n (length rows) then Exhausted else Halted)) /\
    exists path,
      E.agrees i entered rows args m es path /\
      let n := length (E.prefix path ++ E.checks path ++ E.body path) in
      let returned := snd (play n) in
      address returned = F.resume i /\
      (entered = false -> registers returned 10 = Some (false, 1)) /\
      forall q b, E.A.private args q = true ->
        B.last_write (E.H.effects m es) q = Some b ->
        B.last_write (bytes returned) q = Some b.

Lemma raw_scalar slot bits :
  operand slot = C.Scalar bits -> slot = Some (false, bits).
Proof.
  destruct slot as [[flag word]|]; [|discriminate].
  cbn [operand]. unfold value. destruct (Bits.checked (bit flag) word) as [v|] eqn:known; [|discriminate].
  intros ->. apply Bits.exact_encoding in known. destruct known as [_ [a b]].
  destruct flag; [discriminate|]. now rewrite <- b.
Qed.

Theorem certify i entered rows args m es :
  R.independent i entered rows args m es -> certified i entered rows args m es.
Proof.
  intros history prior old flags. cbv zeta.
  destruct (history (fun r => operand (prior r)) old (fun g => saved old (flags g) g))
    as (path & t & u & v & last & agreed & (all_steps & done & _) &
        init & guard & body & _ & _ & _ & extension & _ & private).
  change (Steps (F.linked i) (background prior old flags) rows last) in all_steps.
  pose proof (fun n => agreement (F.linked i) n _ _ (starting prior old flags)) as same_run.
  split.
  - intro n. rewrite (proj1 (same_run n)). now apply (completed _ _ _ _ all_steps done).
  - exists path. split; [exact agreed|]. cbv zeta.
    pose proof (compose _ _ _ _ _ _ init (compose _ _ _ _ _ _ guard body)) as to_caller.
    pose proof (proj2 (same_run (length (E.prefix path ++ E.checks path ++ E.body path)))) as at_cut.
    unfold background in at_cut. rewrite (prefix _ _ _ _ to_caller) in at_cut.
    cbn [snd] in at_cut.
    destruct agreed as [(_ & _ & _ & _ & _ & resume & _) (_ & _ & _ & _ & _ & _ & _ & _ & refusal)].
    split.
    + now rewrite (at_pc _ _ at_cut), (R.at_pc _ _ _ extension).
    + split.
      * intro denied. apply raw_scalar.
        pose proof (at_register _ _ at_cut 10) as status.
        destruct (R.registers _ _ _ extension 10) as [unknown|ok];
          rewrite (proj2 (refusal denied)) in *; [discriminate|].
        exact (eq_trans status ok).
      * rewrite (at_memory _ _ at_cut). exact private.
Qed.

End PacketStorageReplay.
