# SPDX-License-Identifier: Apache-2.0
"""Replay a proxy match against a dependent motive and the checked callback source."""

import hashlib
import json
import re
import tempfile
from pathlib import Path

from tests.graded_certificate import verify_source_certificate
from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_graded import _elaborate_command, _source_command
from toolchain import rocq_cache


def _proxy_match() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-proxy-match.hf"
    status, output, error = _source_command(source, "ApplyPair")
    ensure(status == 0, error)
    report = json.loads(output)
    source_digest = hashlib.sha256(source.read_bytes()).hexdigest()
    ensure(report["source_sha256"] == source_digest, "stale callback demand report")
    ensure(
        [(item["name"], item["computation"], item["type"]) for item in report["binders"]]
        == [("T", 0, 2), ("combine", 1, 0), ("left", 1, 0), ("right", 1, 0)],
        "the callback and both arguments must each have one computation use",
    )

    status, gallina, error = _elaborate_command(source)
    ensure(status == 0, error)
    ensure(f"Source SHA256: {source_digest} " in gallina, "stale callback emission")
    [apply_pair] = re.findall(r"^Definition (\S+_ApplyPair) :", gallina, re.MULTILINE)
    proof_name = "authored_application_observations_agree"
    model = (TOOLS / "rocq" / "graded_proxy_match.v").read_text(encoding="utf-8")
    proof = f"""
Import ListNotations HoldFast_GradedProxyMatch GradedProxyMatch.

Theorem {proof_name} :
  forall n (combine : nat -> nat -> option nat) (left right : option (Samples n)),
    observe proxy_heads (holdfast_erased_ApplyPair (option nat) combine) left right =
    observe motive_heads ({apply_pair} (option nat) combine) left right.
Proof.
  intros n combine left right.
  change (observe proxy_heads combine left right = observe motive_heads combine left right).
  apply proxy_observations_agree.
Qed.

Print Assumptions proxy_specializes_shared_index.
Print Assumptions proxy_observations_agree.
Print Assumptions proxy_observations_count.
Print Assumptions {proof_name}.
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-proxy-match-") as temporary:
        directory = Path(temporary)
        verify_source_certificate(directory, report["kernel_sha256"], report["gallina"], "source_check_core_sound")
        rocq_cache.replay_gallina(
            "GradedProxyMatchReplay",
            gallina,
            model + proof,
            expected_reports=4,
            audit_module="GradedProxyMatchReplay",
        )

        changed = directory / source.name
        changed.write_text(
            source.read_text(encoding="utf-8").replace("combine @ NatExact(1)", "combine @ NatExact(0)"),
            encoding="utf-8",
        )
        status, output, error = _elaborate_command(changed)
        ensure(status == 1 and not output and "binder 'combine'" in error and "computation demand" in error, error)


def cases() -> list[Case]:
    return [Case("proxy-based indexed matching preserves checked callback observations", _proxy_match, lane="toolchain")]
