(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import source_machine source_machine_progress source_machine_fair
  source_machine_decision source_machine_model source_machine_refinement.
Import ListNotations SourceMachine MachineProgress MachineFair MachineModel MachineRefinement.

Module RefinementReview.

Theorem preservation c a concrete abstract p :
  compare_models c a concrete abstract p = true ->
  validated c concrete /\ validated a abstract /\
  view p (reset (interpret c)) = reset (interpret a) /\
  (forall s i t, reachable (interpret c) s -> transition (interpret c) s i t ->
    match label p i with
    | None => view p s = view p t
    | Some j => transition (interpret a) (view p s) j (view p t)
    end) /\
  forall log t, path (interpret c) (reset (interpret c)) log t ->
    path (interpret a) (reset (interpret a)) (erase p log) (view p t).
Proof.
  intro compared. destruct (refinement _ _ _ _ _ compared) as [left [right sim]].
  split; [assumption|]. split; [assumption|]. split; [exact (proj1 sim)|].
  split; [exact (proj2 sim)|]. intros log t walk.
  rewrite <- (proj1 sim). exact (traces _ _ _ sim _ _ _ walk (Initial _)).
Qed.

Theorem progress c a concrete abstract p height weak strong :
  compare_progress c a concrete abstract p height weak strong = true ->
  forall trigger goal,
  failure (interpret c) (fun s => trigger (view p s)) (fun s => goal (view p s))
    (map fst weak) (map fst strong) ->
  failure (interpret a) trigger goal (map snd weak) (map snd strong).
Proof.
  intro ok. exact (proj2 (proj2 (proj2 (transport _ _ _ _ _ _ _ _ ok)))).
Qed.

(* Preparing a retry toggles a private bit. Committing may always skip
   preparation. Neither a missing edge nor a constant rank is sufficient. *)
Definition write := move (Literal 1) [Some (Literal 1)].
Definition reset_bit := move (Literal 1) [Some (Literal 0)].
Definition simple := resolved [Literal 0] [write;reset_bit] [] [].
Definition staged := resolved [Literal 0;Literal 0]
  [move (Negate (Current 1)) [None;Some (Literal 1)];
   move (Literal 1) [Some (Literal 1);Some (Literal 0)];
   move (Literal 1) [Some (Literal 0);Some (Literal 0)]] [] [].
Definition graph d :=
  let m := interpret d in
  match explore m 4 with Some xs => edges m xs | None => [] end.
Definition projection := binding [0] [None;Some 0;Some 1].
Definition test p rank w f :=
  compare_progress staged simple (graph staged) (graph simple) p rank w f.
Definition remaining (s : state) := 1 - nth 1 s 0.

(* Requiring preparation still permits every visible trace of this
   implementation, but breaks the enabling premise for the fair write. *)
Definition gated := resolved [Literal 0;Literal 0]
  [move (Negate (Current 1)) [None;Some (Literal 1)];
   move (Current 1) [Some (Literal 1);Some (Literal 0)];
   move (Literal 1) [Some (Literal 0);Some (Literal 0)]] [] [].
Definition gate w f :=
  compare_progress gated simple (graph gated) (graph simple) projection remaining w f.

Theorem controls :
  test projection remaining [(1,0)] [(2,1)] = true /\
  gate [] [] = true /\
  gate [(1,0)] [] = false /\
  gate [] [(1,0)] = false /\
  test projection (fun _ => 0) [] [] = false /\
  test projection remaining [(1,1)] [] = false /\
  test projection remaining [] [(0,0)] = false /\
  test (binding [1] [None;Some 0;Some 1]) remaining [] [] = false /\
  compare_models staged simple (tl (graph staged)) (graph simple) projection = false /\
  compare_models staged simple (graph staged) (tl (graph simple)) projection = false.
Proof. vm_compute. repeat split. Qed.

End RefinementReview.
