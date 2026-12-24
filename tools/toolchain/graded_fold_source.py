# SPDX-License-Identifier: Apache-2.0
"""Bind the [strict fold](../../docs/extensions/graded-foundation.md#dependent-data-and-elimination)
to its checked source, counted reads, erased core and represented loops.
"""

import re
from pathlib import Path

from toolchain import elaborate, elaborate_types, parser, rocq_cache, solver_ledger, sync_lowering
from toolchain.hashing import sha256_bytes

SUPPORT = (
    "graded_pure", "graded_domains", "graded_cbv", "graded_cbv_fold", "graded_core",
    "graded_core_source", "graded_core_meta_base", "graded_core_meta_subst_helpers",
    "graded_core_meta_irrelevance", "graded_core_erasure", "graded_core_cbv_fold",
)
FIXTURE = Path("tools/tests/fixtures/graded-fold-source.hf")
THEOREMS = ("source_value", "exact_reads", "bounded_reads", "observed_demand", "represented_value")
BYTE_FIXTURE = Path("tools/tests/fixtures/graded-fold-byte.hf")
BYTE_THEOREMS = ("instrumentation_preserves_value", "projected_result", "exact_result", "represented_demand")

# The closed form avoids replaying the loop under test. At depth eight
# the product vanishes modulo 256. The bias keeps subtraction nonnegative.
_DRIVER = """\
int main(void) {
    unsigned int depth, seed;
    for (depth = 0; depth < 256; ++depth) {
        unsigned int power = depth < 8 ? (1U << depth) : 0U;
        for (seed = 0; seed < 256; ++seed) {
            struct holdfast_Observation observed;
            unsigned char expected = (unsigned char)((2U * seed + 1U) * power + 512U - seed - depth - 1U);
            MeasureFold(&observed, (unsigned char)depth, (unsigned char)seed);
            if (observed.Value != expected) return 1;
            if (FoldByte((unsigned char)depth, (unsigned char)seed) != expected) return 2;
            if (observed.Seeds != depth + 1U) return 3;
            if (observed.Previous != depth) return 4;
            if (observed.Accumulators != 2U * depth) return 5;
        }
    }
    return 0;
}
"""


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


def qualify(
    root: Path, compiled: parser.Build, source: bytes, *, replay: bool = True, ccomp_path: Path | None = None,
) -> dict[str, object]:
    parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    folds = []
    match parsed:
        case {"ast": {"declarations": list(declarations)}}:
            for declaration in declarations:
                match declaration:
                    case {"name": {"text": "ReuseAccumulator"}}:
                        folds.append(declaration)
                    case _:
                        pass
        case _:
            pass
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
Definition authored := {emitted}.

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
    runtime = (root / BYTE_FIXTURE).read_bytes()
    byte_parsed = parser.parse_source(compiled, runtime, surface=True)
    byte_checked = elaborate.elaborate(runtime, byte_parsed)
    words = ("Require Import ByteEmission.\nImport HoldFast_GradedFoldByte.\n"
             + elaborate_types._EXTENT_PRELUDE + elaborate_types._WORD_REPLAY_PRELUDE
             + Path(__file__).with_name("GradedByte.v").read_text(encoding="utf-8"))
    proof = Path(__file__).with_name("GradedFoldByte.v").read_bytes()
    for unit in (checked.gallina, byte_checked.gallina, words, proof.decode()):
        solver_ledger.check_kernel_profile(unit)
        if solver_ledger.ledger(unit):
            raise ValueError("strict fold qualification requires axiom-free units")
    if replay:
        rocq_cache.verify_gallina_units(
            [*((f"{n}.v", (root / "tools" / "rocq" / f"{n}.v").read_bytes()) for n in SUPPORT),
             ("FoldEmission.v", checked.gallina.encode()), (f"{module}.v", binding),
             ("ByteEmission.v", byte_checked.gallina.encode()), ("ByteWords.v", words.encode()),
             ("ByteBinding.v", proof)],
            audit_imports=(module, "ByteBinding"),
            theorem_refs=[*(f"{module}.{t}" for t in THEOREMS), *(f"GradedFoldByte.{t}" for t in BYTE_THEOREMS)],
            module_name=module,
        )
    lowered = sync_lowering.lower_module(runtime, byte_parsed, checked=byte_checked)
    return {
        "declaration": "ReuseAccumulator",
        "source_sha256": checked.source_sha256,
        "binding_sha256": sha256_bytes(binding),
        "base": base,
        "step": step,
        "theorems": list(THEOREMS),
        "rocq_verified": replay,
        "byte_loop": {
            "theorems": list(BYTE_THEOREMS),
            "proof_sha256": sha256_bytes(proof),
            "word_laws_sha256": sha256_bytes(words.encode()),
            "driver_sha256": sha256_bytes(_DRIVER.encode()),
            "cases": 256 * 256,
            "execution": sync_lowering.verify_lowered_c(
                lowered, _DRIVER, ccomp_path=ccomp_path, ccomp_driver_c=_DRIVER,
            ),
            "receipt": lowered.receipt,
        },
    }
