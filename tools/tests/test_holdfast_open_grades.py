# SPDX-License-Identifier: Apache-2.0
"""Bind open grade reports to the reconstructed telescope and the computed body."""

import json
import tempfile
from pathlib import Path

from tests.graded_certificate import verify_source_certificate
from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_graded import _demand, _source_command
from toolchain import graded_source

_FIXTURE = TOOLS / "tests" / "fixtures" / "graded-open.hf"


def _open() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-grade-open-") as temp:
        directory = Path(temp)
        status, output, error = _source_command(_FIXTURE, "Extent")
        ensure(status == 0, error)
        report = json.loads(output)
        ensure(_demand(report["binders"]) == [("n", 0, 2), ("m", 0, 1), ("values", 0, 0)],
               "later annotation and direct body counts disagree")
        proof = report["gallina"]
        ensure("apply_top_checks" in proof and "source_type_totals_match" in proof,
               "open report lacks allowance or column replay")
        verify_source_certificate(directory, report["kernel_sha256"], proof, "source_check_core_sound")
        stale = proof.replace("end = [0; 1; 2].", "end = [0; 1; 0].")
        ensure(stale != proof, "no column total to alter")
        code, _ = graded_source.check_certificate_refusal(TOOLS.parent, directory, stale)
        ensure(code != 0, "a stale column sum passed replay")

        source = _FIXTURE.read_text(encoding="utf-8")
        path = directory / _FIXTURE.name
        for allowance in (1, 3):
            path.write_text(source.replace("NatExact(0, 2)", f"NatExact(0, {allowance})"), encoding="utf-8")
            status, output, error = _source_command(path, "Extent")
            ensure(status == 1 and not output and "fails exact type-use demand" in error, error)

        status, output, error = _source_command(_FIXTURE, "Mixed")
        ensure(status == 0, error)
        mixed = json.loads(output)
        ensure("check_open_with_top" in mixed["gallina"] and _demand(mixed["binders"]) == [("n", 0, 1)],
               "an open definition with a closed dependency lost its type row")


def cases() -> list[Case]:
    return [Case("open binder replay checks type-only indices and open and closed definitions", _open, lane="toolchain")]
