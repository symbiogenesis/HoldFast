# SPDX-License-Identifier: Apache-2.0
"""Bind [finite contract certificates](../../docs/assurance/source-theory.md#contract-rules) to the caller and provider."""

import json
import tempfile
from contextlib import redirect_stdout
from dataclasses import replace
from io import StringIO
from pathlib import Path
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache, source_contracts, source_theory
from toolchain.cli import holdfast_parser

ROOT = TOOLS.parent
EXAMPLE = ROOT / "examples/finite_contract.hf"
_BRANCH = b"""module Decide;
public bool Select(bool x, bool y)
    ensures result == x
{
    if (y) { return x; } else { return x; }
}
"""


def _inputs() -> None:
    for units, names in [([("source_contracts.v", b"")], ["A.proof"]), ([], []), ([], ["X.p", "X.p"])]:
        with raises(ValueError):
            source_theory.replay_units(ROOT, "contracts", units, names, {"accepted": True}, None)


def _cli() -> None:
    out = StringIO()
    with redirect_stdout(out):
        code = holdfast_parser.main(["check-finite-contract", str(EXAMPLE)])
    report = json.loads(out.getvalue())
    provider, caller = report["functions"]
    ensure(code == 0 and report["accepted"] and caller["calls"][0]["provider"] == provider["span"][0]
           and caller["loops"][1]["outer"] == ["outer"] and caller["edges"].count("Back") == 2
           and caller["edges"].count("Dispatch 5 Function0.api") == 1
           and {"RankReview.call", "RankReview.completeness", "RankReview.erasure", "Function0.proof0",
                "Function1.erased", "Function1.all_inputs", "Function1.coverage", "Function1.obligations"}
           <= set(report["audited"]), "missing declaration, public call, nested edge or theorem")
    with tempfile.TemporaryDirectory() as temp, parser.cached_build(ROOT) as compiled:
        path = Path(temp) / "checked.json"
        path.write_text(out.getvalue(), encoding="utf-8")
        with patch.object(rocq_cache, "verify_gallina_units", return_value=(["unapproved"], 0, 0)) as kernel:
            with raises(ValueError) as axiom:
                source_contracts.replay(ROOT, compiled, EXAMPLE.read_bytes(), path)
            ensure("unapproved" in str(axiom.exception) and kernel.call_count == 1, "a report bypassed kernel replay")
            with raises(ValueError):
                source_contracts.replay(ROOT, compiled, EXAMPLE.read_bytes() + b"\n", path)
            caller["edges"].pop()
            path.write_text(json.dumps(report), encoding="utf-8")
            with raises(ValueError) as changed:
                source_contracts.replay(ROOT, compiled, EXAMPLE.read_bytes(), path)
            ensure("changed" in str(changed.exception) and kernel.call_count == 1, "missing edge survived replay")


def _bindings() -> None:
    with parser.cached_build(ROOT) as compiled:
        source = EXAMPLE.read_bytes()
        checked, resolved = elaborate._checked_elaboration(source, parser.parse_source(compiled, source, surface=True))
        with patch.object(rocq_cache, "verify_gallina_units", side_effect=AssertionError("unexpected proof replay")):
            for altered, reason in [
                (replace(checked, call_declarations={}), "call graph"),
                (replace(checked, gallina=checked.gallina.replace("_ensures_0", "_omitted")), "proof export"),
            ]:
                with patch.object(elaborate, "_checked_elaboration", return_value=(altered, resolved)):
                    with raises(ValueError) as error:
                        source_contracts.replay(ROOT, compiled, source)
                    ensure(reason in str(error.exception), f"wrong binding refusal {error.exception}")
            with raises(ValueError) as bounds:
                source_contracts.replay(ROOT, compiled, source.replace(b"2usize", b"16usize"))
            ensure("counter literals" in str(bounds.exception), "large counters silently narrowed")


def _controls() -> None:
    with parser.cached_build(ROOT) as compiled:
        report = source_contracts.replay(ROOT, compiled, _BRANCH)
        ensure(report["accepted"] is True, "conditional replay failed")
        # Keep all emitted proofs fixed. Remove an arm with identical behavior,
        # then change only the assigned value in the retained graph.
        generate = source_contracts._Projection.emit
        for old, new in [("(If (Equals 1 [true])", "(Then"), ("(Truth (Equals 0 [true]))", "(Truth (BoolVal false))")]:
            def corrupt(self: source_contracts._Projection, export: str,
                        old: str = old, new: str = new) -> tuple[str, list[str]]:
                text, refs = generate(self, export)
                ensure(old in text, "missing mutation site")
                return text.replace(old, new, 1), refs

            with patch.object(source_contracts._Projection, "emit", corrupt), raises(RuntimeError) as error:
                source_contracts.replay(ROOT, compiled, _BRANCH)
            ensure("Certificate.v" in str(error.exception) and "unify" in str(error.exception),
                   f"wrong graph refusal {error.exception}")


def cases() -> list[Case]:
    return [
        Case("per-source proof replay rejects missing and duplicate units or statements", _inputs),
        Case("nested Boolean contract replay audits each public call and erased loop", _cli, lane="toolchain"),
        Case("finite contract replay rejects missing exports and resolved call edges", _bindings, lane="toolchain"),
        Case("independent control inventory and semantics reject a missing arm and a changed result", _controls, lane="toolchain"),
    ]
