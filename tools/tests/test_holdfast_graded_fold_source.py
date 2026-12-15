# SPDX-License-Identifier: Apache-2.0
"""Replay value agreement between authored structural recursion and the counted fold."""

import hashlib
import re
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_graded import _elaborate_command
from toolchain import graded_fold_source, parser, rocq_cache, sync_lowering


def _fold_source() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-fold-source.hf"
    status, gallina, error = _elaborate_command(source)
    ensure(status == 0, error)
    source_digest = hashlib.sha256(source.read_bytes()).hexdigest()
    ensure(f"Source SHA256: {source_digest} " in gallina, "stale structural fold elaboration")
    [once] = re.findall(r"^Definition (\S+_FoldOnce) :", gallina, re.MULTILINE)
    [reuse] = re.findall(r"^Definition (\S+_ReuseAccumulator) :", gallina, re.MULTILINE)
    proof = rf"""
Require Import GradedFoldSourceEmission graded_pure graded_cbv graded_cbv_fold.
Import HoldFast_GradedFoldSource GradedPure GradedCbv GradedCbvFold.

Module GradedFoldSourceAgreement.

Definition once_step : index := IndexAdd (IndexVar 2) (IndexVar 4).

Theorem fold_once_agrees : forall depth seed,
  {once} depth seed =
    fst (evaluate_fold trial_binders (fun _ => seed) trial_base once_step depth).
Proof.
  intros depth seed. induction depth as [|depth IH]; [reflexivity |].
  change ({once} depth seed + seed =
    fst (evaluate_fold trial_binders (fun _ => seed) trial_base once_step (S depth))).
  unfold evaluate_fold in *.
  cbn [trial_base evaluate_index evaluate_steps] in *.
  destruct (evaluate_steps trial_binders (fun _ => seed) once_step depth seed).
  cbn in IH. now rewrite IH.
Qed.

Theorem reused_accumulator_agrees : forall depth seed,
  {reuse} depth seed =
    fst (evaluate_fold trial_binders (fun _ => seed) trial_base trial_step depth).
Proof.
  intros depth seed. induction depth as [|depth IH]; [reflexivity |].
  change (({reuse} depth seed + {reuse} depth seed) + (seed + depth) =
    fst (evaluate_fold trial_binders (fun _ => seed) trial_base trial_step (S depth))).
  unfold evaluate_fold in *.
  cbn [trial_base evaluate_index evaluate_steps] in *.
  destruct (evaluate_steps trial_binders (fun _ => seed) trial_step depth seed).
  cbn in IH. now rewrite IH.
Qed.

Theorem counted_reuse_requires_both_reads : forall depth,
  check_fold Nat.eqb trial_captures trial_binders trial_base trial_step depth 1 1
    (fun _ => S depth) = false /\
  check_fold Nat.leb trial_captures trial_binders trial_base trial_step depth 1 1
    (fun _ => S depth) = false.
Proof. intro depth. split; reflexivity. Qed.

End GradedFoldSourceAgreement.
"""
    # The two equality proofs concern returned values in the
    # [mathematical prototype](../../docs/tooling/elaboration-prototype.md#types-calls-and-proofs).
    support = ("graded_pure.v", "graded_domains.v", "graded_cbv.v", "graded_cbv_fold.v")
    module = "GradedFoldSourceAgreement"
    rocq_cache.verify_gallina_units(
        [
            *((name, (TOOLS / "rocq" / name).read_bytes()) for name in support),
            ("GradedFoldSourceEmission.v", gallina.encode("utf-8")),
            ("GradedFoldSourceAgreement.v", proof.encode("utf-8")),
        ],
        audit_imports=(module,),
        theorem_refs=tuple(f"{module}.{name}" for name in (
            "fold_once_agrees", "reused_accumulator_agrees", "counted_reuse_requires_both_reads",
        )),
        module_name=module,
    )


def _strict_fold() -> None:
    root = TOOLS.parent
    source = (root / graded_fold_source.FIXTURE).read_bytes()
    with parser.cached_build(root) as compiled:
        report = graded_fold_source.qualify(root, compiled, source)
        ensure(report["rocq_verified"] is True, "source and erased fold replay")
        loop = cast("dict[str, object]", report["byte_loop"])
        ensure(loop["theorems"] == [
            "instrumentation_preserves_value", "projected_result", "exact_result", "represented_demand",
        ], "missing represented fold obligation")
        receipt = cast("dict[str, object]", loop["receipt"])
        expected = hashlib.sha256((root / graded_fold_source.BYTE_FIXTURE).read_bytes()).hexdigest()
        ensure(receipt["source_sha256"] == expected, "represented fold lowered from different bytes")
        execution = cast("dict[str, object]", loop["execution"])
        opts = cast("dict[str, dict[str, object]]", execution["optimizations"])
        ensure(loop["cases"] == 65536 and opts["-O0"]["returncode"] == opts["-O2"]["returncode"] == 0,
               "incomplete byte fold execution")
        duplicate = source.replace(
            b"(accumulator + accumulator)", b"(ReuseAccumulator(previous, seed) + accumulator)"
        )
        try:
            graded_fold_source.qualify(root, compiled, duplicate)
        except ValueError as error:
            ensure("reuse the evaluated accumulator" in str(error), str(error))
        else:
            raise AssertionError("a value-equivalent second recursive call passed the strict fold check")
        changed = source.replace(b"(seed + previous)", b"(seed + seed)")
        try:
            graded_fold_source.qualify(root, compiled, changed)
        except RuntimeError as error:
            ensure("strict fold demand changed" in str(error), str(error))
        else:
            raise AssertionError("a changed capture and predecessor row passed the original demand check")


def _represented_controls() -> None:
    root = TOOLS.parent
    source = (root / graded_fold_source.BYTE_FIXTURE).read_bytes()
    with parser.cached_build(root) as compiled:
        for site, changed, code in (
            (b"let second = ReadOperand(ref accumulators, acc);", b"let second = first;", 5),
            (b"ReadOperand(ref predecessors, previous)", b"ReadOperand(ref seeds, previous)", 3),
            (b"seed.WrappingAdd(previous)", b"seed.WrappingAdd(seed)", 2),
        ):
            mutant = source.replace(site, changed)
            parsed = parser.parse_source(compiled, mutant, surface=True)
            lowered = sync_lowering.lower_module(mutant, parsed)
            with raises(RuntimeError) as refused:
                sync_lowering.verify_lowered_c(lowered, graded_fold_source._DRIVER)
            ensure(f"C11 execution exited {code} at -O0:" in str(refused.exception),
                   f"fold control failed at the wrong observation: {refused.exception}")


def cases() -> list[Case]:
    return [
        Case("authored structural folds agree with the counted model", _fold_source, lane="toolchain"),
        Case("strict fold source binds checked demand and erased evaluation", _strict_fold, lane="toolchain"),
        Case("byte fold refuses missing or displaced reads and changed values", _represented_controls, lane="toolchain"),
    ]
