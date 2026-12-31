(* SPDX-License-Identifier: Apache-2.0 *)
(* [Finite replay claims](../../docs/assurance/source-theory.md#contract-rules). These statements fix
   the observable exits, state encoding and executable erasure. *)
From Stdlib Require Import List Bool.
Require Import source_contracts source_contracts_manifest source_contracts_locals
  source_contracts_tables.
Import ListNotations Contracts.

Module FiniteReview.

Definition public_calls : forall (S : Type) domain, (forall t : S, In t domain) ->
  forall permits s Q,
  safe (run (Call (Manifest.public domain permits)) s) Q <->
  (exists k t, permits s k t = true) /\ (forall k t, permits s k t = true -> Q k t) :=
  @Manifest.opaque.

Definition execution : forall (S : Type) (c : @code S unit) s,
  Manifest.expand c s = run c s := @Manifest.expansion.

Definition inventory : forall (S : Type) pre after same domain,
  (forall s : S, In s domain) -> forall c supplied,
  Manifest.replay pre after same domain c supplied = true <->
  supplied = Manifest.manifest pre after domain c /\
  (forall s, clauses pre s <> None) /\
  forall s, clauses pre s = Some true ->
    forall o, In o (run c s) -> allowed (fun k t => clauses (after s k) t = Some true) o :=
  @Manifest.exact.

Definition omission : forall (S : Type) pre after same (domain : list S) c left right o,
  Manifest.manifest pre after domain c = left ++ o :: right ->
  Manifest.replay pre after same domain c (left ++ right) = false := @Manifest.missing.

Definition encoding : forall fields (s : Locals.store fields) input,
  Locals.unpack fields input = Some s <-> input = Locals.pack fields s := Locals.roundtrip.

Definition locals : forall fields s,
  In s (Locals.stores fields) := Locals.exhaustive.

Definition express : forall fields p s,
  Locals.interpret (Locals.quote fields p) s = p s := Locals.faithful_cases.

Definition saved : forall contexts n h j,
  In (j::h) (Tables.descend contexts n) <-> In h contexts /\ j < n := Tables.saved.

Definition lookup : forall fields inv contexts n h j,
  In h contexts -> j <= n ->
  Tables.lookup fields (Tables.write fields inv contexts n) h j = inv h j := Tables.cell.

Definition executable : forall fields c q,
  erase (Tables.load fields (Tables.output fields c q)) = c := Tables.executable.

Definition completeness : forall fields P c Q q, (forall k s, q k s = true <-> Q k s) ->
  (valid P c Q <->
    verifies P (Tables.load fields (Tables.output fields c q)) [] Q).
Proof. intros fields P c Q q E. rewrite (relative P c Q q E). exact (Tables.exact fields P c Q q E). Qed.

Definition supplied : forall fields pre after c evidence,
  Locals.review fields pre after c evidence = true <->
  evidence = Manifest.manifest pre after (Locals.stores fields) c /\
  (forall s, clauses pre s <> None) /\
  forall s, clauses pre s = Some true ->
    verifies (fun t => t = s)
      (Tables.load fields (Tables.output fields c (Manifest.target after s))) []
      (fun k t => clauses (after s k) t = Some true) := Tables.snapshot.

(* The helper may return or fail. Both alternatives must discharge the
   exclusive flag and preserve the old two-bit field. *)
Definition fields := [1;2].
Definition state := Locals.store fields.
Definition busy (s : state) := fst (fst s).
Definition payload (s : state) := fst (snd s).
Definition set (v : bool) (s : state) : state := ((v,tt),snd s).
Definition free s := Some (negb (busy s)).
Definition guarded s := if busy s then None else Some true.
Definition pre := [free;guarded].
Definition post s (_ : exit) := [free;fun t => Some (Finite.same 2 (payload s) (payload t))].
Definition permits (cleanup : bool) s k t :=
  Finite.same 2 (payload s) (payload t) &&
  match k with
  | Return => negb (busy t)
  | Error => Bool.eqb (busy t) (negb cleanup)
  | _ => false
  end.
Definition client cleanup : @code state unit :=
  Sequence (Call (fun s => [(Next,set true s)]))
    (Call (Manifest.public (Locals.stores fields) (permits cleanup))).
Definition expected := Manifest.manifest pre post (Locals.stores fields) (client true).
Definition replay := Locals.review fields pre post (client true).

Example complete : replay expected = true /\ length expected = 12.
Proof. vm_compute. split; reflexivity. Qed.

Example missing_error :
  let short := firstn 1 expected ++ skipn 2 expected in
  forallb Manifest.passes short = true /\ replay short = false.
Proof. vm_compute. split; reflexivity. Qed.

Example cleanup :
  let stale := Manifest.manifest pre post (Locals.stores fields) (client false) in
  Locals.review fields pre post (client false) stale = false /\
  Locals.review fields pre post (client false) expected = false.
Proof. vm_compute. split; reflexivity. Qed.

Example order :
  let bad := [guarded;free] in
  Locals.review fields bad post (client true)
    (Manifest.manifest bad post (Locals.stores fields) (client true)) = false.
Proof. vm_compute. reflexivity. Qed.

Example stale :
  let old : state := ((false,tt),((false,(false,tt)),tt)) in
  let changed := fun _ : state => post old in
  Locals.review fields pre changed (client true)
    (Manifest.manifest pre changed (Locals.stores fields) (client true)) = false.
Proof. vm_compute. reflexivity. Qed.

Example framing :
  Locals.unpack fields [true;false] = None /\
  Locals.unpack fields [true;false;true;false] = None /\
  Locals.unpack fields [true;false;true] = Some ((true,tt),((false,(true,tt)),tt)).
Proof. vm_compute. repeat split. Qed.

(* A one-bit inner counter runs before each decrement of a two-bit outer
   counter. The selected node must remember its outer allowance. *)
Definition counters := [2;1].
Definition pair_state := Locals.store counters.
Definition start : pair_state := ((true,(false,tt)),((true,tt),tt)).
Definition positive (s : pair_state) := fst (fst s) || fst (snd (fst s)).
Definition outer (s : pair_state) := Some (positive s).
Definition inner (s : pair_state) := Some (fst (fst (snd s))).
Definition step (s : pair_state) := [(Continue,(fst s,((false,tt),tt)))].
Definition decrement (s : pair_state) :=
  let high := fst (fst s) in
  let low := fst (snd (fst s)) in
  [(Next,((high && low,(negb low,tt)),snd s))].
Definition nested : @code pair_state unit :=
  Loop 2 outer tt (Sequence (Loop 1 inner tt (Call step)) (Call decrement)).
Definition done k (s : pair_state) :=
  match k with
  | Next => negb (positive s) && negb (fst (fst (snd s)))
  | _ => false
  end.
Definition inner_table :=
  match Tables.output counters nested done with
  | Loop _ _ _ (Sequence (Loop _ _ rows _) _) => rows
  | _ => []
  end.
Example histories : map fst inner_table = [[0];[1]] /\
  Locals.interpret (Tables.lookup counters inner_table [1] 1) start = true /\
  Locals.interpret (Tables.lookup counters inner_table [0] 1) start = false /\
  Locals.interpret (Tables.lookup counters inner_table [1] 0) start = false.
Proof. vm_compute. repeat split. Qed.

End FiniteReview.
