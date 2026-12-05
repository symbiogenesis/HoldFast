# SPDX-License-Identifier: Apache-2.0
"""Bind the [strict fold](../../docs/extensions/graded-foundation.md#dependent-data-and-elimination)
to its checked source, counted reads and erased core result.
"""

import re
from pathlib import Path

from toolchain import elaborate, parser, rocq_cache
from toolchain.hashing import sha256_bytes

SUPPORT = (
    "graded_pure", "graded_domains", "graded_cbv", "graded_cbv_fold", "graded_core",
    "graded_core_source", "graded_core_meta_base", "graded_core_meta_subst_helpers",
    "graded_core_meta_irrelevance", "graded_core_erasure", "graded_core_cbv_fold",
)
FIXTURE = Path("tools/tests/fixtures/graded-fold-source.hf")
THEOREMS = ("source_value", "exact_reads", "bounded_reads", "observed_demand", "represented_value")


def _index(expr: object, names: dict[str, int]) -> str:
    match expr:
        case {"kind": "group", "value": value}:
            return _index(value, names)
        case {"kind": "name", "name": {"text": str(name)}} if name in names:
            return f"(IndexVar {names[name]})"
        case {"kind": "nat", "value": str(n), "suffix": ""} if re.fullmatch(r"[0-9]+", n):
            return f"(IndexLit {int(n)})"
        case {"kind": "binary", "operator": {"text": "+"}, "left": lhs, "right": rhs}:
            return f"(IndexAdd {_index(lhs, names)} {_index(rhs, names)})"
        case {"kind": "call"}:
            raise ValueError("fold step must reuse the evaluated accumulator")
        case _:
            raise ValueError("fold arithmetic is outside the checked natural fragment")


def _project(decl: object) -> tuple[str, str]:
    match decl:
        case {
            "kind": "definition", "generics": [],
            "parameters": [
                {"type": {"name": {"text": "Nat"}}, "name": {"text": str(depth)}, "grade": None},
                {"type": {"name": {"text": "Nat"}}, "name": {"text": str(seed)}, "grade": None},
            ],
            "contracts": [{"role": "decreases", "value": {"kind": "name", "name": {"text": decreasing}}}],
            "result": {"name": {"text": "Nat"}},
            "value": {"kind": "match_expression", "motive": None,
                      "value": {"kind": "name", "name": {"text": scrutinee}}, "cases": [
                {"pattern": {"kind": "nat_pattern", "value": "0", "suffix": ""}, "value": base},
                {"pattern": {"kind": "constructor_pattern", "name": {"text": "Succ"}, "arguments": [
                    {"kind": "binding_pattern", "name": {"text": str(pred)}},
                ]}, "value": step},
            ]},
        } if depth == decreasing == scrutinee:
            pass
        case _:
            raise ValueError("expected structural Nat recursion on depth with a stable seed")
    match step:
        case {"kind": "let_expression", "body": body, "binding": {
            "kind": "let", "name": {"text": str(acc)}, "value": call,
        }}:
            pass
        case _:
            raise ValueError("fold step must bind the previous result once")
    match call:
        case {"kind": "call", "callee": {"kind": "name", "name": {"text": "ReuseAccumulator"}},
              "arguments": [
                  {"label": None, "value": {"kind": "name", "name": {"text": pred_arg}}},
                  {"label": None, "value": {"kind": "name", "name": {"text": seed_arg}}},
              ]} if pred == pred_arg and seed == seed_arg:
            pass
        case _:
            raise ValueError("fold recursion must pass the predecessor and unchanged seed")
    if len({depth, seed, pred, acc}) != 4:
        raise ValueError("fold binders must be distinct")
    return _index(base, {seed: 4}), _index(body, {seed: 4, pred: 1, acc: 2})


def qualify(root: Path, compiled: parser.Build, source: bytes, *, replay: bool = True) -> dict[str, object]:
    parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    folds = []
    match parsed:
        case {"ast": {"declarations": list(declarations)}}:
            for declaration in declarations:
                match declaration:
                    case {"name": {"text": "ReuseAccumulator"}}:
                        folds.append(declaration)
    if len(folds) != 1:
        raise ValueError("expected one ReuseAccumulator declaration")
    base, step = _project(folds[0])
    [emitted] = re.findall(r"^Definition (\w+_ReuseAccumulator) :", checked.gallina, re.MULTILINE)
    module = "GradedFoldBinding"
    binding = rf"""
From Stdlib Require Import List Arith.PeanoNat.
Require Import FoldEmission graded_core_cbv_fold graded_pure graded_cbv graded_cbv_fold
  graded_domains graded_core graded_core_erasure.
Import ListNotations HoldFast_{checked.module} GradedPure GradedDomains GradedCbv GradedCbvFold
  GradedCore GradedCoreErasure GradedCoreCbvFold.
Module {module}.
Definition base := {base}.
Definition step := {step}.

Theorem source_value : forall depth seed, {emitted} depth seed =
  fst (evaluate_fold trial_binders (fun _ => seed) base step depth).
Proof.
  intros depth seed. induction depth as [|depth IH]; [reflexivity |].
  unfold evaluate_fold in *. cbn [base evaluate_index evaluate_steps] in *.
  destruct (evaluate_steps trial_binders (fun _ => seed) step depth seed).
  cbn in IH. cbn [step evaluate_index step_values extend_values trial_binders
    predecessor accumulator fst]. now rewrite <- IH.
Qed.

Theorem exact_reads : forall depth,
  check_fold Nat.eqb trial_captures trial_binders base step depth 1 2 (fun _ => S depth) = true.
Proof. intro depth. cbn.
  first [now rewrite Nat.mul_1_r, Nat.eqb_refl | fail 1 "strict fold demand changed"]. Qed.

Theorem bounded_reads : forall depth limit, depth <= limit ->
  check_fold Nat.leb trial_captures trial_binders base step depth 1 2 (fun _ => S limit) = true.
Proof. intros depth limit within. eapply checked_fold_accepts_shorter_depth; [exact within |].
  cbn. now rewrite Nat.mul_1_r, Nat.leb_refl. Qed.

Theorem observed_demand : forall depth seed,
  count_occ Nat.eq_dec (snd (evaluate_fold trial_binders (fun _ => seed) base step depth)) 4 =
    S depth /\
  (forall initial,
    let rows := snd (evaluate_steps trial_binders (fun _ => seed) step depth initial) in
    length rows = depth /\ Forall (fun row =>
      count_occ Nat.eq_dec row 1 = 1 /\ count_occ Nat.eq_dec row 2 = 2) rows).
Proof.
  intros depth seed.
  destruct (checked_fold_sound (@eq nat) Nat.eqb (fun a b => proj1 (Nat.eqb_eq a b))
    trial_captures trial_binders base step depth 1 2 (fun _ => S depth) (exact_reads depth)
    (fun _ => seed)) as [captures locals].
  split; [apply captures; now left | exact locals].
Qed.

Theorem represented_value : forall (D : JoinDomain) (allowance : grade D) depth seed fuel,
  eval_ecterm (S (S fuel)) [@EVNat D seed]
    (erase_cterm [] (embed_fold trial_binders (fun _ => 0) allowance base step depth)) =
    Some (EVNat ({emitted} depth seed)).
Proof.
  intros. rewrite source_value. apply (erased_fix_agrees_with_counted_fold D [] [seed]);
    unfold matches_index_locations, value_matches_location; intros; reflexivity.
Qed.
End {module}.
""".encode()
    if replay:
        rocq_cache.verify_gallina_units(
            [*((f"{n}.v", (root / "tools" / "rocq" / f"{n}.v").read_bytes()) for n in SUPPORT),
             ("FoldEmission.v", checked.gallina.encode()), (f"{module}.v", binding)],
            audit_imports=(module,), theorem_refs=[f"{module}.{t}" for t in THEOREMS],
            module_name=module,
        )
    return {
        "declaration": "ReuseAccumulator",
        "source_sha256": checked.source_sha256,
        "binding_sha256": sha256_bytes(binding),
        "base": base,
        "step": step,
        "theorems": list(THEOREMS),
        "rocq_verified": replay,
    }
