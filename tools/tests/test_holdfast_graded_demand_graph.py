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
    ensure(transitive_demand(rows, {3: 2, 0: 1}, allowances={3: 3, 4: 2})
           == {0: 93, 1: 6, 2: 12, 3: 2},
           "loose or unused bounded lets lost their initializer allowance")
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
            graph = report["capture_demand"]
            bindings = graph["bindings"]
            ensure([binding["name"] for binding in bindings] == ["source", "alternate", "left", "right", "both"],
                   "capture graph lost the source binder order")
            ensure([binding["captures"] for binding in bindings] == [
                [], [], [{"binding": 0, "uses": 1}], [{"binding": captured_by_right, "uses": 1}],
                [{"binding": 2, "uses": 1}, {"binding": 3, "uses": 1}],
            ] and graph["result"] == [{"binding": 4, "uses": 1}], "capture graph lost a direct edge or seed")
            expected = [("source", 2 - captured_by_right, 0), ("alternate", captured_by_right, 0)]
            ensure([(b["name"], b["computation"], b["type"]) for b in report["binders"]] == expected,
                   f"graph and checker disagree on binder demand: {expected}")
            ensure([binding["demand"] for binding in bindings] == [2 - captured_by_right, captured_by_right, 1, 1, 1],
                   "sparse propagation disagrees with the source uses")
            ensure("Example source_capture_rows_match :" in report["gallina"], "direct rows lack Rocq replay")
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


def _bounded_capture() -> None:
    original = _FIXTURE.read_text(encoding="utf-8")
    prefix, _ = original.split(" in let Fn(Nat input @ NatExact(2)) -> Nat both")
    source = prefix.replace("NatExact", "NatBound").replace("source @ NatBound(2)", "source @ NatBound(3)")
    source = source.replace("right @ NatBound(1)", "right @ NatBound(2)") + " in left(1);\n"
    with tempfile.TemporaryDirectory(prefix="holdfast-bounded-capture-") as temporary:
        workspace = Path(temporary)
        path = workspace / "bounded.hf"
        path.write_text(source, encoding="utf-8")
        command = ["check-grades", str(path), "Evaluate", "--domain", "NatBound"]
        status, output, error = _parser_command(command)
        ensure(status == 0, error)
        report = json.loads(output)
        bindings = report["capture_demand"]["bindings"]
        ensure([(b["name"], b["allowance"], b["demand"]) for b in bindings] == [
            ("source", 3, 3), ("alternate", 0, 0), ("left", 1, 1), ("right", 2, 0),
        ], "the bounded graph lost the unused closure's positive initializer allowance")
        verify_source_certificate(workspace, report["kernel_sha256"], report["gallina"], "source_check_core_sub_sound")
        path.write_text(source.replace("source @ NatBound(3)", "source @ NatBound(2)"), encoding="utf-8")
        status, output, error = _parser_command(command)
        ensure(status == 1 and not output and "demand" in error, error)


def cases() -> list[Case]:
    return [
        Case("graded capture graph sums weighted parallel paths", _sparse_paths),
        Case("graded capture diamond replays both sides of a locked provider edit", _source_diamond, lane="toolchain"),
        Case("graded bounded capture scales by a loose let allowance", _bounded_capture, lane="toolchain"),
    ]
