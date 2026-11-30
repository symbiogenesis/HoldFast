# SPDX-License-Identifier: Apache-2.0
"""Compare branch-specific callback allowances with fixed-mode proofs."""

import hashlib
import json
import re
import tempfile
import time
from pathlib import Path

from tests.graded_certificate import verify_source_certificate
from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_graded_client import _parser_command
from toolchain import rocq_cache

_FIXTURES = TOOLS / "tests" / "fixtures"
_VISITS = """
Definition visit_batch_expected (doubled : bool) (visit : nat -> nat) (left right : nat) :=
  if doubled then visit left + visit right else visit left.

Definition visit_pair_expected first second visit left right :=
  visit_batch_expected first visit left right + visit_batch_expected second visit left right.
"""


def _generated(gallina: str, name: str) -> str:
    [definition] = re.finditer(rf"^Definition (holdfast_d\d+_{name})\s*:", gallina, re.MULTILINE)
    return str(definition[1])


def _batch_traversal() -> None:
    graded = _FIXTURES / "graded-batch-traversal.hf"
    fixed = _FIXTURES / "fixed-batch-traversal.hf"
    status, output, error = _parser_command(["check-grades", str(graded), "VisitGradedPair"])
    ensure(status == 0, error)
    report = json.loads(output)
    ensure(report["source_sha256"] == hashlib.sha256(graded.read_bytes()).hexdigest(), "stale batch demand report")
    ensure([(b["name"], b["computation"], b["type"]) for b in report["binders"]]
           == [("first", 1, 0), ("second", 1, 0)], "both batches must be visited exactly once")

    fixed_name = "FixedBatchClient"
    graded_name = "GradedBatchClient"
    fixed_start = time.perf_counter()
    status, fixed_gallina, error = _parser_command(["elaborate", str(fixed)])
    fixed_elaboration = time.perf_counter() - fixed_start
    ensure(status == 0, error)
    baseline = _generated(fixed_gallina, "VisitFixedPair")
    fixed_proof = _VISITS + f"""
Import HoldFast_FixedBatchTraversal.

Theorem fixed_visits : forall first second visit left right,
  {baseline} first second visit left right = visit_pair_expected first second visit left right.
Proof. intros [] []; reflexivity. Qed.
Print Assumptions fixed_visits.
"""
    fixed_start = time.perf_counter()
    rocq_cache.replay_gallina(fixed_name, fixed_gallina, fixed_proof, expected_reports=1, audit_module=fixed_name)
    fixed_replay = time.perf_counter() - fixed_start

    graded_start = time.perf_counter()
    status, graded_gallina, error = _parser_command(["elaborate", str(graded)])
    graded_elaboration = time.perf_counter() - graded_start
    ensure(status == 0, error)
    box = _generated(graded_gallina, "Box_ctor")
    single = _generated(graded_gallina, "Single")
    pair = _generated(graded_gallina, "Pair")
    single_ctor = _generated(graded_gallina, "Single_ctor")
    pair_ctor = _generated(graded_gallina, "Pair_ctor")
    one = _generated(graded_gallina, "Batch_One")
    two = _generated(graded_gallina, "Batch_Two")
    graded_proof = _VISITS + f"""
Import HoldFast_GradedBatchTraversal.

Definition supply_batch (doubled : bool) (visit : nat -> nat) (left right : nat) :=
  if doubled
  then {two} {single} {pair} ({pair_ctor} ({box} (nat -> nat) 2 visit) left right)
  else {one} {single} {pair} ({single_ctor} ({box} (nat -> nat) 1 visit) left).

Theorem graded_visits : forall first second visit left right,
  holdfast_erased_VisitGradedPair (supply_batch first visit left right) (supply_batch second visit left right)
    = visit_pair_expected first second visit left right.
Proof. destruct first, second; reflexivity. Qed.
Print Assumptions graded_visits.
Print Assumptions holdfast_erased_VisitGradedPair_correspondence.
"""
    graded_start = time.perf_counter()
    rocq_cache.replay_gallina(graded_name, graded_gallina, graded_proof, expected_reports=2, audit_module=graded_name)
    graded_replay = time.perf_counter() - graded_start

    with tempfile.TemporaryDirectory(prefix="holdfast-graded-batch-") as temporary:
        directory = Path(temporary)
        verify_source_certificate(directory, report["kernel_sha256"], report["gallina"], "source_check_core_sound")
        invalid = directory / graded.name
        original = graded.read_text(encoding="utf-8")
        for replacement in ("visit(left) + right", "visit(left) + visit(right) + visit(0)"):
            invalid.write_text(original.replace("visit(left) + visit(right)", replacement), encoding="utf-8")
            status, output, error = _parser_command(["elaborate", str(invalid)])
            ensure(status == 1 and not output and "grade:" in error, error)

        old_fixed = fixed.read_text(encoding="utf-8")
        invalid.write_text(old_fixed.replace("visit(left) + visit(right)", "visit(left) + right"), encoding="utf-8")
        status, changed, error = _parser_command(["elaborate", str(invalid)])
        ensure(status == 0, error)
        try:
            rocq_cache.replay_gallina(fixed_name, changed, fixed_proof, expected_reports=1, audit_module=fixed_name)
        except AssertionError as refusal:
            ensure("Unable to unify" in str(refusal), str(refusal))
        else:
            raise AssertionError("the fixed-mode proof accepted a dropped callback")

    print(json.dumps({
        "fixed": {"allowance_sites": old_fixed.count(" @ "), "edits": 1,
                  "elaborate_s": fixed_elaboration, "replay_s": fixed_replay},
        "graded": {"allowance_sites": original.count(" @ "), "edits": 1,
                   "elaborate_s": graded_elaboration, "replay_s": graded_replay},
    }))


def cases() -> list[Case]:
    return [Case("graded batch traversal checks branch-specific visits at the same endpoint as fixed modes",
                 _batch_traversal, lane="toolchain")]
