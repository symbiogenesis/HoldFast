# SPDX-License-Identifier: Apache-2.0
"""Replay the [arithmetic obligations](../../docs/assurance/source-theory.md) at their actual source sites."""

import json
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import clause_models, parser, rocq_cache, source_refinement
from toolchain.cli import holdfast_parser

ROOT = TOOLS.parent
SAMPLE = ROOT / "examples/refinement.hf"
_NAT = b"module M; public Nat F(Nat x) requires x <= 5 ensures x * x != 8 => x;"
_CLAMP = b"module M; public Nat F(Nat x) requires x <= 5 ensures Nat.SaturatingSub(x, 1) != 0 => x;"
_SIGNED = b"module M; public i8 F(i8 x, i8 y) requires y != 0i8 => x / y;"


def _project() -> None:
    examples = [
        (b"module M; public Nat F(Nat n) requires n <= 4 ensures result < 4 => n;", {"n": 4}),
        (b"module M; public Nat F(Nat n) requires n < 3 => n; public Nat G(Nat x) requires x <= 3 => F(x);",
         {"x": 3}),
        (b"module M; public u8 F(u8 slot) => slot + 1u8;", {"slot": 255}),
        (_SIGNED, {"x": -128, "y": -1}),
    ]
    with parser.cached_build(ROOT) as compiled:
        for source, point in examples:
            clauses, emitted, _ = source_refinement._collect(source, parser.parse_source(compiled, source, surface=True))
            clause, = clauses
            entry, text, ref = source_refinement._obligation(clause, source, 256, 0)
            ensure(not emitted and bool(ref) and "Scope.rejects" in text and entry.get("countervaluation") == point,
                   str(entry))
        with patch.object(rocq_cache, "verify_gallina_units", side_effect=AssertionError("exhaustion began proof replay")):
            unbounded = _NAT.replace(b"requires x <= 5 ", b"")
            for source, budget in [(_NAT, 5), (unbounded, 256), (_SIGNED, 0), (SAMPLE.read_bytes(), 254)]:
                report = source_refinement.replay(ROOT, compiled, source, budget)
                ensure(not report["complete"] and not report["accepted"] and not report["audited"]
                       and all(e["status"] == "exhausted" for e in cast("list[source_refinement.Object]", report["obligations"])), str(report))
        with raises(ValueError):
            source_refinement.replay(ROOT, compiled, _SIGNED, -1)


def _word() -> None:
    stdout = StringIO()
    with redirect_stdout(stdout):
        code = holdfast_parser.main(["check-refinement", str(SAMPLE)])
    report = json.loads(stdout.getvalue())
    first, second = report["obligations"]
    ensure(code == 0 and report["accepted"] and report["complete"] and report["scope"] == "word-equations"
           and first["variables"][0]["bounds"] == [0, 254] and first["source"] == "slot + 1u8"
           and second["variables"][0]["bounds"] == [-128, 127] and "Remainder" in second["reification"]
           and all(row["subject"] in report["audited"] and any(name.endswith("." + row["export"])
                   for name in report["audited"]) for row in [first, second]), str(report))
    with tempfile.TemporaryDirectory() as tmp, parser.cached_build(ROOT) as compiled:
        previous = Path(tmp) / "evidence.json"
        previous.write_text(stdout.getvalue(), encoding="utf-8")
        with patch.object(rocq_cache, "verify_gallina_units", return_value=(["unapproved"], 0, 0)) as kernel:
            with raises(ValueError) as trust:
                source_refinement.replay(ROOT, compiled, SAMPLE.read_bytes(), 256, previous)
            ensure("unapproved" in str(trust.exception) and kernel.call_count == 1, "stale replay replaced the kernel")
            first["statement"] = "True"
            previous.write_text(json.dumps(report), encoding="utf-8")
            with raises(ValueError) as changed:
                source_refinement.replay(ROOT, compiled, SAMPLE.read_bytes(), 256, previous)
            ensure("changed" in str(changed.exception) and kernel.call_count == 1, "changed statement survived")


def _residual() -> None:
    with parser.cached_build(ROOT) as compiled:
        proof = source_refinement.replay(ROOT, compiled, _NAT, 6)
        ensure(proof["accepted"] is True and proof["scope"] == "residual-clause", str(proof))
        clamp = source_refinement.replay(ROOT, compiled, _CLAMP, 6)
        entry, = cast("list[source_refinement.Object]", clamp["obligations"])
        ensure(entry.get("countervaluation") == {"x": 0} and "Clause0.verdict" in cast("list[str]", clamp["audited"]),
               str(clamp))
        negative = source_refinement.replay(ROOT, compiled, _SIGNED, 128)
        ensure(negative["complete"] is True and not negative["accepted"] and "Clause0.verdict" in cast("list[str]", negative["audited"]),
               str(negative))
        with patch.object(clause_models._Model, "validate", return_value={"forged": True}):
            with raises(RuntimeError) as forged:
                source_refinement.replay(ROOT, compiled, _SIGNED, 1)
            ensure("Obligations.v" in str(forged.exception), "an invalid candidate survived independent replay")


def cases() -> list[Case]:
    return [
        Case("scalar witnesses keep scoped facts and never promote exhaustion", _project, lane="toolchain"),
        Case("both emitted equations replay against their bounded arithmetic obligations", _word, lane="toolchain"),
        Case("residual arithmetic covers every row and rejects a forged witness", _residual, lane="toolchain"),
    ]
