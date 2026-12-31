(* SPDX-License-Identifier: Apache-2.0 *)
(* [Relative completeness](../../docs/assurance/source-theory.md#contract-rules)
   concerns the resolved bounded fragment. The proof must work for
   arbitrary postconditions represented by executable exit tests. *)
From Stdlib Require Import List Bool PeanoNat.
Require Import source_contracts source_contracts_manifest source_contracts_locals
  source_contracts_tables source_contracts_finite_review source_contracts_rank source_contracts_language.
Import ListNotations Contracts.

Module RankReview.
Definition minimum : forall (S : Type) (p : nat -> S -> bool) n s i,
  Rank.measure p n s = Some i <->
  i <= n /\ p i s = true /\ (forall j, j < i -> p j s = false) := @Rank.least.

Definition sufficient : forall (S : Type) (c : @code S (@annotation S)) h Q,
  obligations (Rank.conditions c h Q) ->
  forall s, entry (Rank.conditions c h Q) s -> safe (run (erase c) s) Q := @Rank.safety.

Definition decreasing : forall fields P c Q q, (forall k s, q k s = true <-> Q k s) ->
  derives P c Q <->
  erase (Rank.emit fields c q) = c /\ Rank.certified P (Rank.emit fields c q) [] Q := Rank.derived.

Definition expressions : forall fields p s prefix,
  LocalSource.eval (LocalSource.expression p (length prefix)) (prefix ++ LocalSource.slots fields s) =
    Locals.interpret p s := LocalSource.expressions.

Definition case_split : forall fields rows h n s i,
  Rank.measure (LocalSource.annotation fields rows h) n s = Some i <->
  i <= n /\ Locals.interpret (Tables.lookup fields rows h i) s = true /\
  (forall j, j < i -> Locals.interpret (Tables.lookup fields rows h j) s = false) := LocalSource.variant.

Definition frame : forall fields i v s t, LocalSource.update fields i v s = Some t ->
  exists w, nth_error (LocalSource.slots fields t) i = Some w /\ LocalSource.word_value w = v /\
    forall j, j <> i -> nth_error (LocalSource.slots fields t) j = nth_error (LocalSource.slots fields s) j :=
  LocalSource.assigned.

Definition summary : forall fields rows s Q,
  safe (run (LocalSource.lower fields (LocalSource.Opaque rows)) s) Q <->
  (exists k t, LocalSource.permits fields rows s k t = true) /\
  (forall k t, LocalSource.permits fields rows s k t = true -> Q k t) := LocalSource.public.

Definition erasure : forall fields c s Q,
  safe (LocalSource.execute fields c s) Q ->
  LocalSource.execute fields (LocalSource.strip c) s = LocalSource.execute fields c s :=
  LocalSource.erasure.

Definition call : forall fields i api args s Q,
  safe (run (LocalSource.lower fields (LocalSource.Apply i api args)) s) Q <->
  (exists b t, LocalSource.responds fields i api args s b t) /\
  forall b t, LocalSource.responds fields i api args s b t -> Q Next t := LocalSource.application.

Definition completeness : forall fields (P : Locals.store fields -> Prop) c Q q,
  (forall k s, q k s = true <-> Q k s) ->
  (forall s, P s -> safe (LocalSource.execute fields c s) Q) <->
  derives P (LocalSource.lower fields c) Q /\
  erase (Tables.load fields (LocalSource.output fields c q)) = LocalSource.lower fields c /\
  Rank.certified P (Tables.load fields (LocalSource.output fields c q)) [] Q :=
  LocalSource.relative.

Definition checked : forall fields pre after c supplied,
  Locals.review fields pre after c supplied = true <->
  supplied = Manifest.manifest pre after (Locals.stores fields) c /\
  (forall s, clauses pre s <> None) /\
  forall s, clauses pre s = Some true ->
    Rank.certified (fun t => t = s) (Rank.emit fields c (Manifest.target after s)) []
      (fun k t => clauses (after s k) t = Some true) := Rank.checked.

Import FiniteReview.
Definition selected h :=
  Rank.measure (LocalSource.annotation counters inner_table h) 1 start.

Example saved : selected [1] = Some 1 /\ selected [0] = None /\ selected [] = None.
Proof. vm_compute. repeat split. Qed.

Example nested_valid :
  Rank.certified (fun t => t = start) (Rank.emit counters nested done) [] (fun k s => done k s = true).
Proof.
  apply (proj1 (Rank.exact counters _ _ _ done (fun _ _ => iff_refl _))).
  intros t ->. apply (wp_exact _ done _ (fun _ _ => iff_refl _)). vm_compute. reflexivity.
Qed.

(* A rank constantly one checks the first guard and iteration, but
   cannot justify a continuing edge at the same rank. *)
Definition stationary : @code bool (@annotation bool) :=
  Loop 1 (fun s => Some s) (fun _ j _ => Nat.eqb j 1)
    (Call (fun s => [(Continue,s)])).
Example back_edge : entry (Rank.conditions stationary [] (fun _ _ => True)) true /\
  ~ obligations (Rank.conditions stationary [] (fun _ _ => True)).
Proof.
  split; [exists 1; split; [reflexivity|auto]|].
  intros [_ M]. destruct (M 0 (Nat.lt_0_succ 0)) as [_ V].
  destruct (V true eq_refl) as [_ F]. destruct (F Continue true (or_introl eq_refl)) as [k [E L]].
  inversion E; subst. inversion L.
Qed.

Example inadequate :
  erase Nested.weak = Nested.program /\
  ~ Rank.certified Nested.start Nested.weak [] Nested.final.
Proof.
  split; [reflexivity|]. intros [_ [Z _]].
  destruct (Z Nested.initial eq_refl) as [E _]. discriminate.
Qed.

Import LocalSource.
Definition choice := Opaque [(BoolVal true,Return,BoolVal true); (BoolVal true,Error,BoolVal true)].
Example both_exits :
  map (option_map fst) (execute [1] choice ((false,tt),tt)) =
    [Some Return;Some Return;Some Error;Some Error].
Proof. vm_compute. reflexivity. Qed.

Example check_final_head :
  let step := While 1 (Equals 0 [true]) [Equals 0 [true]] (Assign 0 (Truth (BoolVal false))) in
  execute [1] step ((true,tt),tt) = [None] /\
  execute [1] (strip step) ((true,tt),tt) = [Some (Next,((false,tt),tt))].
Proof. vm_compute. split; reflexivity. Qed.

Definition contract_pair := Interface [(0,1)] [0].
Definition submit y := Apply 0 contract_pair [Equals 0 [true];BoolVal y].
Example requires_entry :
  execute [1] (submit true) ((false,tt),tt) = [None] /\
  execute [1] (submit true) ((true,tt),tt) = [Some (Next,((true,tt),tt))] /\
  execute [1] (Apply 0 (Interface [] [0;1]) [BoolVal false;BoolVal true]) ((false,tt),tt) = [None] /\
  execute [1] (Apply 0 (Interface [] []) []) ((false,tt),tt) =
    [Some (Next,((false,tt),tt)); Some (Next,((true,tt),tt))].
Proof. vm_compute. repeat split. Qed.

Example partial :
  execute [1] (Assign 0 (Predecessor 0)) ((false,tt),tt) = [None] /\
  execute [1] (Assign 0 (Number 2)) ((false,tt),tt) = [None].
Proof. vm_compute. split; reflexivity. Qed.
End RankReview.
