(* SPDX-License-Identifier: Apache-2.0 *)
(* Compare the two complete [schema 2 exports](native_stage0_export.v#decode).
   Only a statement list can lose a member. Keep the removed objects for
   comparison with the frontend's separate source-site inventory. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Bool.Bool.
Require Import native_stage0_ir native_stage0_export native_stage0_guard.
Import NativeStage0IR StageJSON StageExport ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Module StageErasure.

Definition marker node :=
  match node with
  | Object [("ghost_kind", Text kind); ("op", Text "proof_ghost");
            ("rule_family", Text "sequence"); ("site_id", Text site); ("span", span)] =>
    match kind with
    | "assert" | "proof" | "invariant" | "decreases" =>
      negb (String.eqb site "") && valid_span span
    | _ => false
    end
  | _ => false
  end.

Definition fold_children {A B} (visit : A -> B * list json) (children : list A) :=
  fold_right (fun x '(ys, tail) => let '(y, sites) := visit x in (y :: ys, sites ++ tail))
    ([], []) children.

Definition block site span xs :=
  Object [("op", Text "seq"); ("rule_family", Text "sequence"); ("site_id", site);
          ("span", span); ("stmts", Array xs)].

Definition statements (visit : json -> json * list json) (xs : list json) :=
  fold_right (fun x '(ys, tail) =>
    if marker x then (ys, x :: tail)
    else let '(y, sites) := visit x in (y :: ys, sites ++ tail))
    ([], []) xs.

Fixpoint erase depth (x : json) : json * list json :=
  match depth with
  | O => (x, [])
  | S d =>
    let visit := erase d in
    match x with
    | Object [("op", Text "seq"); ("rule_family", Text "sequence"); ("site_id", site);
              ("span", span); ("stmts", Array xs)] =>
      let '(ys, sites) := statements visit xs in (block site span ys, sites)
    | Object fields =>
      let '(ys, sites) := fold_children
        (fun '(key, v) => let '(y, log) := visit v in ((key, y), log)) fields in
      (Object ys, sites)
    | Array xs =>
      let '(ys, sites) := fold_children visit xs in (Array ys, sites)
    | _ => (x, [])
    end
  end.

Theorem ordered visit xs :
  fst (statements visit xs) =
    map (fun x => fst (visit x)) (filter (fun x => negb (marker x)) xs).
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  change (fst (let '(ys, tail) := statements visit xs in
    if marker x then (ys, x :: tail)
    else let '(y, sites) := visit x in (y :: ys, sites ++ tail)) =
    map (fun z => fst (visit z)) (filter (fun z => negb (marker z)) (x :: xs))).
  destruct (statements visit xs) as [ys sites]. cbn [fst] in IH.
  cbn [filter]. destruct (marker x); [exact IH|].
  cbn [negb map]. destruct (visit x). cbn [fst]. now rewrite IH.
Qed.

Definition erased before := option_map (erase 64) (document before).
Definition matches before after sites :=
  match document after with
  | Some out => erased before = Some (out, sites)
  | None => False
  end.

Definition load_before before client path digest capacity :=
  match decode_document (option_map fst (erased before)) client path digest with
  | Some fs => collect (project capacity) fs
  | None => None
  end.

Theorem projection before after sites client path digest capacity :
  matches before after sites ->
  load_before before client path digest capacity = load after client path digest capacity.
Proof.
  unfold matches, load_before, load, decode. destruct (document after); [|contradiction].
  intro E. now rewrite E.
Qed.

Definition observe entries name policy depth env st :=
  match entries with
  | Some rows =>
    match find (fun row => String.eqb (fst row) name) rows with
    | Some (_, code) => StageGuard.run policy depth env code st []
    | None => None
    end
  | None => None
  end.

Theorem execution before after sites client path digest capacity name policy depth env st :
  matches before after sites ->
  observe (load_before before client path digest capacity) name policy depth env st =
  observe (load after client path digest capacity) name policy depth env st.
Proof. intro E. now rewrite (projection _ _ _ _ _ _ _ E). Qed.

Example controls :
  let span := Array [Number 1; Number 3] in
  let ghost k := Object [("ghost_kind", Text k); ("op", Text "proof_ghost");
    ("rule_family", Text "sequence"); ("site_id", Text "a"); ("span", span)] in
  let store := Object [("op", Text "mem_write")] in
  let nested body := block (Text "b") span [block (Text "c") span body] in
  let proof := ghost "invariant" in
  erase 8 (nested [proof; store; proof]) = (nested [store], [proof; proof]) /\
  erase 8 (nested [proof; store]) <> (nested [], [proof]) /\
  erase 8 (nested [ghost "write"]) <> (nested [], [ghost "write"]) /\
  erase 8 (Array [proof]) = (Array [proof], []) /\
  marker (Object [("ghost_kind", Text "assert"); ("op", Text "proof_ghost");
    ("rule_family", Text "sequence"); ("site_id", Text "x"); ("span", span); ("value", store)]) = false.
Proof. vm_compute. repeat split; discriminate. Qed.
End StageErasure.
