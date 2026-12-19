# SPDX-License-Identifier: Apache-2.0
"""Exercise the checked pure comparison through its CLI entry point."""

import json
import tempfile
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure
from toolchain.cli import holdfast
from toolchain.inspection import Snapshot, inspect
from toolchain.schema import validate

INDEPENDENT_CASES = True
SCHEMA = Path(__file__).resolve().parents[1] / "toolchain/inspection_diff.schema.json"
BASE = (b"module Comparison;\npublic const Nat Limit = 1;\n"
        b"public Nat Pick(Nat value) => value + Limit;\n"
        b"public Nat Local(Nat value) => Pick(value);\n"
        b"public bool Old() => true;\n")


def _run(base: Path, head: Path) -> tuple[int, str, str]:
    with redirect_stdout(output := StringIO()), redirect_stderr(errors := StringIO()):
        code = holdfast.main(["inspect-diff", str(base), str(head)])
    return code, output.getvalue(), errors.getvalue()


def _comparison() -> None:
    head_source = ("// \U0001f600\r\nmodule Comparison;\r\npublic const Nat Limit = 2;\r\n"
                   "public const Nat New = 3;\r\n"
                   "public Nat Pick(Nat renamed) => renamed + New + New;\r\n"
                   "public Nat Local(Nat Limit) => Pick(Limit);\r\n").encode()
    with tempfile.TemporaryDirectory(prefix="holdfast-inspection-diff-") as directory:
        base, head = Path(directory) / "base.hf", Path(directory) / "head.hf"
        base.write_bytes(BASE)
        head.write_bytes(head_source)
        code, output, errors = _run(base, head)
        ensure(code == 0 and not errors, f"checked comparison failed: {errors}")
        ensure(_run(base, head) == (code, output, errors), "same revisions changed the report")
        report = json.loads(output)
        validate(SCHEMA, report)
        ensure(report["schema"] == 1 and report["status"] == "checked" and report["module"] == "Comparison"
               and report["base"]["snapshot"] != report["head"]["snapshot"], "report lost its inputs")
        new, local, old, pick = report["changes"]
        ensure([item["name"] for item in (new, local, old, pick)] == ["New", "Local", "Old", "Pick"],
               "comparison changed an unrelated fact or lost a declaration")
        ensure(new["before"] is None and old["after"] is None, "added and removed declarations were ambiguous")
        ensure(local["before"]["parameter_names"] == ["value"] and local["after"]["parameter_names"] == ["Limit"]
               and local["dependencies_added"] == local["dependencies_removed"] == [],
               "a shadowed local parameter resolved to the module constant")
        ensure(pick["before"]["parameter_names"] == ["value"] and pick["after"]["parameter_names"] == ["renamed"],
               "named-call signature change disappeared")
        for key, source, name, count in (("dependencies_added", head_source, "New", 2),
                                         ("dependencies_removed", BASE, "Limit", 1)):
            edge, = pick[key]
            spans = edge["references"]
            ensure(edge["name"] == name and len(spans) == count
                   and all(source[start:end] == name.encode() for start, end in spans),
                   "resolved edge lost its authored byte evidence")
        ensure(base.read_bytes() == BASE and head.read_bytes() == head_source, "comparison rewrote its inputs")


def _no_change_and_refusals() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-inspection-diff-") as directory:
        base, head = Path(directory) / "base.hf", Path(directory) / "head.hf"
        base.write_bytes(BASE)
        head.write_bytes(b"// shifted\r\n" + BASE.replace(b"\n", b"\r\n"))
        code, output, errors = _run(base, head)
        ensure(code == 0 and not errors and json.loads(output)["changes"] == [], "trivia changed checked facts")
        with patch.object(holdfast, "MAX_EXPORT_BYTES", 1):
            code, output, errors = _run(base, head)
        ensure(code == 1 and not output and "export limit" in errors, "truncated comparison succeeded")
        for source, reason in ((BASE.replace(b"Comparison", b"Other"), "same module"),
                               (BASE.replace(b"=> true;", b"=> 1;"), "head snapshot is unavailable")):
            head.write_bytes(source)
            code, output, errors = _run(base, head)
            ensure(code == 1 and not output and reason in errors, f"invalid comparison published: {errors}")


def _stale_source() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-inspection-diff-") as directory:
        base, head = Path(directory) / "base.hf", Path(directory) / "head.hf"
        base.write_bytes(BASE)
        head.write_bytes(BASE)

        def inspect_with_edit(data: bytes, *, uri: str) -> Snapshot:
            result = inspect(data, uri=uri)
            if uri == head.as_uri():
                base.write_bytes(BASE + b"// saved during inspection\n")
            return result

        with patch.object(holdfast, "inspect", side_effect=inspect_with_edit):
            code, output, errors = _run(base, head)
        ensure(code == 1 and not output and "source changed during compilation" in errors,
               "comparison published after one side changed")


def cases() -> list[Case]:
    return [Case("checked signatures, dependencies, and byte evidence", _comparison),
            Case("trivia-neutral comparison and exact input refusals", _no_change_and_refusals),
            Case("changed source before publication refuses the comparison", _stale_source)]
