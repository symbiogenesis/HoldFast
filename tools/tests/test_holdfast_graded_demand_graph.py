# SPDX-License-Identifier: Apache-2.0
"""Compare sparse capture propagation with independently checked source demand."""

import hashlib
import json
import tempfile
from pathlib import Path

from tests.graded_certificate import verify_source_certificate
from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_graded_client import _fmt, _parser_command
from tests.test_holdfast_packages import _write
from toolchain.graded_demand_graph import transitive_demand

_FIXTURE = TOOLS / "tests" / "fixtures" / "graded-capture-diamond.hf"


def _sparse_paths() -> None:
    rows = ({}, {0: 3}, {0: 5}, {1: 2, 2: 4}, {0: 7})
    ensure(transitive_demand(rows, {3: 2, 0: 1, 4: 0}) == {0: 53, 1: 4, 2: 8, 3: 2},
           "weighted parallel paths, seed demand, or unused vertices were lost")
    try:
        transitive_demand(({1: 1}, {0: 1}), {0: 1})
    except ValueError:
        return
    raise AssertionError("cyclic bindings entered the acyclic replay")


def _source_diamond() -> None:
    original = _FIXTURE.read_text(encoding="utf-8")
    changed = original.replace("source + input", "alternate + input").replace(
        "source @ NatExact(2), Nat alternate @ NatExact(0)",
        "source @ NatExact(1), Nat alternate @ NatExact(1)",
    )
    with tempfile.TemporaryDirectory(prefix="holdfast-grade-diamond-") as temporary:
        workspace = Path(temporary)
        provider = _write(workspace, "library", "v1", {}, "GradedCaptureDiamond") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "CaptureClient") / "module.hf"
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]
        caller = (
            "module CaptureClient;\nimport GradedCaptureDiamond as Provider;\n"
            "public definition Nat Capture(Nat source @ NatExact(2), Nat alternate @ NatExact(0)) "
            "=> Provider.Evaluate(source, alternate);\n"
        )

        def write_client(text: str) -> None:
            client.write_text(text, encoding="utf-8")
            _fmt(client)

        def replay(captured_by_right: int) -> None:
            status, output, error = _parser_command(["check-grades", str(provider), "Evaluate"])
            ensure(status == 0, error)
            report = json.loads(output)
            ensure(report["source_sha256"] == hashlib.sha256(provider.read_bytes()).hexdigest(),
                   "grade report bound to stale provider bytes")
            # The two frozen fixtures differ by one edge from the right lambda.
            rows = ({}, {}, {0: 1}, {captured_by_right: 1}, {2: 1, 3: 1})
            totals = transitive_demand(rows, {4: 1})
            expected = [("source", totals.get(0, 0), 0), ("alternate", totals.get(1, 0), 0)]
            ensure([(b["name"], b["computation"], b["type"]) for b in report["binders"]] == expected,
                   f"graph and checker disagree on binder demand: {expected}")
            verify_source_certificate(workspace, report["kernel_sha256"], report["gallina"], "source_check_core_sound")

        provider.write_text(original, encoding="utf-8")
        write_client(caller)
        replay(0)
        status, _, error = _parser_command(lock_command)
        ensure(status == 0, error)
        status, _, error = _parser_command(build_command)
        ensure(status == 0, error)
        first = bundle.read_bytes()

        provider.write_text(changed, encoding="utf-8")
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "stale" in error, error)
        replay(1)
        status, _, error = _parser_command(lock_command)
        ensure(status == 0, error)
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "demand" in error, error)
        ensure(bundle.read_bytes() == first, "refused provider edit replaced the admitted bundle")

        write_client(caller.replace("NatExact(2)", "NatExact(1)").replace("NatExact(0)", "NatExact(1)"))
        status, _, error = _parser_command(lock_command)
        ensure(status == 0, error)
        status, _, error = _parser_command(build_command)
        ensure(status == 0 and bundle.read_bytes() != first, error)


def cases() -> list[Case]:
    return [
        Case("graded capture graph sums weighted parallel paths", _sparse_paths),
        Case("graded capture diamond replays both sides of a locked provider edit", _source_diamond, lane="toolchain"),
    ]
