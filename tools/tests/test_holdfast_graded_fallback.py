# SPDX-License-Identifier: Apache-2.0
"""Compare branch-specific fallback supply with an ordinary conditional."""

import hashlib
import json
import re
import tempfile
from pathlib import Path

from tests.graded_certificate import verify_source_certificate
from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_graded_client import _parser_command
from toolchain import rocq_cache


def _fallback_supply() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-fallback.hf"
    status, output, error = _parser_command(["check-grades", str(source), "ChooseSupplied"])
    ensure(status == 0, error)
    report = json.loads(output)
    ensure(report["source_sha256"] == hashlib.sha256(source.read_bytes()).hexdigest(), "stale supply report")
    ensure(
        [(item["name"], item["computation"], item["type"]) for item in report["binders"]] == [("supply", 1, 0)],
        "the selector must consume its supply exactly once",
    )
    status, gallina, error = _parser_command(["elaborate", str(source)])
    ensure(status == 0, error)
    [baseline] = re.findall(r"^Definition (\S+_ChooseBaseline) :", gallina, re.MULTILINE)
    [supplied] = re.findall(r"^Definition (\S+_ChooseSupplied) :", gallina, re.MULTILINE)
    proof_name = "supplied_fallback_agrees_with_baseline"
    proof = f"""
Import HoldFast_GradedFallback.
Theorem {proof_name} : forall (empty : bool) (fallback value : nat),
  {supplied} (if empty then inl (fallback, tt) else inr value) =
  {baseline} empty fallback value.
Proof. destruct empty; reflexivity. Qed.
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-fallback-") as temporary:
        directory = Path(temporary)
        verify_source_certificate(directory, report["kernel_sha256"], report["gallina"], "source_check_core_sound")
        rocq_cache.replay_gallina(
            "GradedFallbackClient",
            gallina,
            proof + f"Print Assumptions {proof_name}.\n",
            expected_reports=1,
            audit_module="GradedFallbackClient",
        )

        original = source.read_text(encoding="utf-8")
        changed = directory / source.name
        for body in ("0", "fallback + fallback"):
            changed.write_text(original.replace("Box(fallback) => fallback", f"Box(fallback) => {body}"), encoding="utf-8")
            status, output, error = _parser_command(["elaborate", str(changed)])
            ensure(status == 1 and not output and ": grade: " in error, error)


def cases() -> list[Case]:
    return [Case("graded fallback supply selects one exact branch payload", _fallback_supply, lane="toolchain")]
