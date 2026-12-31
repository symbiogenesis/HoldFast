(* SPDX-License-Identifier: Apache-2.0 *)

(* Checked statements for the [bounded contract rules](source_contracts.v).
   Include all outcomes of the public summaries, including propagation. *)
From Stdlib Require Import Lists.List.
Require Import source_contracts.
Import ListNotations Contracts.

Module ContractReview.
Definition execution : forall (S : Type) (c : @code S unit) s, run c s <> [] := @total.
Definition derivation : forall (S : Type) (P : S -> Prop) c Q,
  derives P c Q -> forall s, P s -> forall o, In o (run c s) -> allowed Q o := @sound.
Definition vc : forall (S : Type) (P : S -> Prop) c h Q,
  ((forall s, P s -> entry (generate c h Q) s) /\ obligations (generate c h Q)) ->
  forall s, P s -> run (erase c) s <> [] /\ ~ In None (run (erase c) s) /\
    forall k t, In (Some (k,t)) (run (erase c) s) -> Q k t := @obligations_sound.
Definition ordered : forall (S : Type) (gs : list (S -> option bool)) s,
  clauses gs s = Some true <-> Forall (fun g => g s = Some true) gs := @Contracts.ordered.
Definition snapshot : forall (S : Type) pre after (c : @code S (@annotation S)),
  (forall s, clauses pre s <> None) ->
  (forall old, clauses pre old = Some true ->
    verifies (fun s => s = old) c [] (fun k t => clauses (after old k) t = Some true)) ->
  (forall s, clauses pre s <> None) /\
  forall s, clauses pre s = Some true ->
    safe (run (erase c) s) (fun k t => clauses (after s k) t = Some true) := @source_contract.
Definition weakest : forall (S : Type) (outs : S -> @outcomes S) q Q,
  (forall k s, q k s = true <-> Q k s) ->
  forall s, wp outs q s = true <-> forall o, In o (outs s) -> allowed Q o := @wp_exact.
Definition exact : forall (S : Type) (P : S -> Prop) c Q q,
  (forall k s, q k s = true <-> Q k s) ->
  ((forall s, P s -> safe (run c s) Q) <-> derives P c Q) := @relative.
Definition decorate : forall (S : Type) (compile : @test S -> @test S),
  (forall p s, compile p s = p s) -> forall P c Q q,
  (forall k s, q k s = true <-> Q k s) ->
  derives P c Q -> exists a, erase a = c /\
    (forall s, P s -> entry (generate a [] Q) s) /\ obligations (generate a [] Q) := @annotations.
Definition width : forall n p c q Q, represents q Q ->
  (decide (Finite.domain n) p c q = true <->
   verifies (fun s => p s = true)
     (annotate (table (Finite.same n) (Finite.domain n)) c (fun _ => q)) [] Q) := Finite.fixed_width.
Definition answer : forall (S : Type) (domain : list S) p c q Q,
  (forall s, In s domain) -> represents q Q -> forall budget, length domain <= budget ->
  exists b, bounded domain p c q budget = Some b /\
    (b = true <-> derives (fun s => p s = true) c Q) /\
    (b = false <-> ~ valid (fun s => p s = true) c Q) /\
    forall more, budget <= more -> bounded domain p c q more = Some b := @enough.
Definition witness : forall (S : Type) (domain : list S) p c q,
  decide domain p c q = false <-> exists s o,
    In s domain /\ p s = true /\ In o (run c s) /\ accepts q o = false := @counterexample.
Definition protected : contract [Guarded.free] Guarded.guarantee (@Guarded.guarded unit true)
  := Guarded.verified.
Definition nested : verifies Nested.start Nested.generated [] Nested.final := Nested.checked.
End ContractReview.
