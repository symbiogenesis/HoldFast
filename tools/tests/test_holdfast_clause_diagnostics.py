# SPDX-License-Identifier: Apache-2.0
"""Replay clause obligations from source under scalar, SMT and diagnostic budgets."""

import contextlib
import json
import subprocess
import tempfile
from io import BytesIO, StringIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from tests.lsp_wire import frame, read_replies, server_command
from tests.test_holdfast_lsp_projection import _notice, _request
from toolchain import clause_diagnostics as clauses
from toolchain import (
    clause_models,
    elaborate,
    elaborate_proofs,
    lower_bound,
    parser,
    sarif_reader,
    smt_trial,
)
from toolchain.ast import HoldFastError
from toolchain.cli import holdfast_parser
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.source import SourceSnapshot

_PRE = """module Pre;
public Nat Bound(Nat x) requires x < 3 => x;
public Nat Client(Nat x) requires x <= 3 => Bound(x);
"""
_POST = """module Post;
public Nat Bound(Nat x) requires x <= 4 ensures result < 4 => x;
"""
_LOOP = """module Loop;
public usize Visit(usize limit)
    requires limit <= 10usize
{
    var usize seen = 0usize;
    while (seen < limit)
        invariant seen <= limit
        decreases limit - seen
    {
        seen += 1usize;
    }
    return seen;
}
"""
_ADD = """module Add;
public usize Plus(usize x, usize y) => x + y;
"""
_GROUPS = """module Grouping;
public Nat Groups(Nat count, Nat size) {
    if (count != 0) { return count / size; } else { return 0; }
}
"""
_CHAIN = """module Budget;
public Nat Bound(Nat x, Nat y, Nat z) {
    if (x <= y) {
        if (y <= z) {
            assert x <= z;
        }
    }
    return x;
}
"""
_URI = "untitled:clause.hf"


def _snapshot(text: str) -> SourceSnapshot:
    return SourceSnapshot(_URI, 1, text, 1)


def _scalar() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        cases = (
            (_PRE, "precondition", "requires x < 3"),
            (_POST, "postcondition", "ensures result < 4"),
            (_ADD, "representability", "x + y"),
            (_POST.replace("4", "113"), "postcondition", "ensures result < 113"),
            (_ADD.replace("x + y", "x / y"), "representability", "x / y"),
            (_LOOP.replace("seen <= limit", "seen > limit"), "loop-invariant-entry", "invariant seen > limit"),
            (_LOOP.replace("seen <= limit", "seen == 0usize"), "loop-invariant-maintenance", "invariant seen == 0usize"),
            (_LOOP.replace("seen += 1usize;", "seen = seen;"), "decreases-termination", "decreases limit - seen"),
        )
        for text, role, spelling in cases:
            snapshot = _snapshot(text)
            finding, = clauses.diagnose(compiled, snapshot)
            ensure(finding.status == "Refuted" and finding.role == role and finding.witness is not None
                   and snapshot.source[slice(*finding.span)].decode() == spelling, str(finding))
            if role == "precondition":
                ensure(finding.operation is not None and snapshot.source[slice(*finding.operation)] == b"Bound"
                       and finding.witness is not None and finding.witness["values"] == {"x": 3}, str(finding))
            pending, = clauses.diagnose(compiled, snapshot, max_models=0)
            ensure(pending.status == "Unproved" and pending.reason == "budget-exhausted" and pending.witness is None
                   and pending.goal == finding.goal and pending.hypotheses == finding.hypotheses, str(pending))
            with raises(HoldFastError, msg="diagnostics changed the ordinary elaboration verdict"):
                elaborate.elaborate(snapshot.source, parser.parse_source(compiled, snapshot.source, surface=True))
        ensure(not clauses.diagnose(compiled, _snapshot(_POST.replace("result < 4", "result <= 4"))),
               "repaired postcondition retained a finding")
        failure, = clauses.diagnose(compiled, _snapshot(_POST.replace("=> x;", "=> undeclared;")))
        ensure(failure.role is None and failure.status == "Rejected", str(failure))


def _operands() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        cases = (
            (_GROUPS, "0 != 0 is false", "count != 0 gives 1 != 0 (true)"),
            (_POST.replace("result < 4 => x", "result < 5 => x + 1"), "5 < 5 is false", "x <= 4 gives 4 <= 4 (true)"),
            ("module M; public Nat F(Nat x) { assert x == 0; return x; }", "1 == 0 is false", "x = 1"),
            (_ADD.replace("usize", "u8"), "1 + 255 = 256 falls outside u8 [0, 255]", "x = 1, y = 255"),
            (_ADD.replace("x + y", "x % y"), "0 % 0 has a zero divisor", "x = 0, y = 0"),
            (_ADD.replace("usize", "i8").replace("=> x + y", "requires y != 0i8 => x / y"),
             "-128 / -1 = 128 falls outside i8 [-128, 127]", "y != 0i8 gives -1 != 0 (true)"),
        )
        for text, failed, context in cases:
            finding, = clauses.diagnose(compiled, _snapshot(text))
            message = finding.message()
            ensure(finding.witness is not None and failed in message and message.count(context) == 1, str(finding))
            pending, = clauses.diagnose(compiled, _snapshot(text), max_models=0)
            ensure(pending.status == "Unproved" and pending.witness is None and failed not in pending.message(),
                   str(pending))
        diagnostics = clauses.lsp_diagnostics(compiled, _snapshot(_GROUPS))
        data = cast("dict[str, object]", diagnostics[0]["data"])
        witness = cast("dict[str, object]", data["witness"])
        ensure(witness["observed"] == {
            "goal": False, "expression": "size != 0", "left": 0, "operator": "!=", "right": 0,
            "hypotheses": [{"expression": "count != 0", "left": 1, "operator": "!=", "right": 0, "result": True}],
        } and data["message"] == diagnostics[0]["message"], str(diagnostics))
        ensure(not clauses.lsp_diagnostics(compiled, _snapshot(_GROUPS.replace("count !=", "size !="))),
               "repaired guard retained the counterexample")


def _named_clauses() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        for text, role, keyword, name in (
            (_PRE, "precondition", "requires", "WithinLimit"),
            (_POST, "postcondition", "ensures", "StrictBound"),
        ):
            snapshot = _snapshot(text.replace(keyword, f"{keyword} {name}:", 1))
            finding, = clauses.diagnose(compiled, snapshot)
            ensure(finding.status == "Refuted" and finding.role == role and finding.clause_name == name
                   and name in finding.message() and finding.witness is not None, str(finding))
            overlay, = clauses.lsp_diagnostics(compiled, snapshot)
            ensure(cast("dict[str, object]", overlay["data"])["clause_name"] == name, str(overlay))

        source = b"""module Named;
public Nat Bound(Nat x) requires Limit: x <= 4 ensures Bound: result <= 4 => x;
public lemma Reflexive(Nat x) requires Limit: x <= 4 ensures Same: x == x proof {}
"""
        parsed = parser.parse_source(compiled, source, surface=True)
        elaborate.elaborate(source, parsed)
        duplicate = source.replace(b"ensures Bound:", b"ensures Limit:")
        problem, = clauses.diagnose(compiled, _snapshot(duplicate.decode()))
        ensure(problem.reason == "name" and "duplicate contract clause name 'Limit'" in problem.goal
               and problem.span[0] == duplicate.index(b"Limit:", duplicate.index(b"ensures")), str(problem))
        restored = _snapshot("module M; Unit F(ref Nat x) restores Returned: true {}")
        failure, = clauses.diagnose(compiled, restored)
        ensure(failure.reason == "unsupported" and "loan-end witness" in failure.goal, str(failure))
        for invalid in ("decreases Name: x", "requires : true", "ensures Name:", "restores Name:"):
            problem, = clauses.diagnose(compiled, _snapshot(f"module M; Unit F() {invalid} {{}}"))
            ensure(problem.reason == "syntax", str(problem))


def _limits() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        with patch.object(elaborate_proofs, "_MAX_NAT_BOUND_JOINS", 0):
            residual, = clauses.diagnose(compiled, _snapshot(_CHAIN))
        ensure(residual.status == "Unproved" and residual.reason == "budget-exhausted"
               and residual.goal == "<=(x, z)" and residual.hypotheses == ["<=(x, y)", "<=(y, z)"]
               and residual.witness is None, str(residual))
        ensure(not clauses.diagnose(compiled, _snapshot(_CHAIN)), "restored proof budget did not clear the failure")
        with raises(ValueError, msg="accepted negative model budget"):
            clauses.diagnose(compiled, _snapshot(_POST), max_models=-1)


def _smt() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        snapshot = _snapshot(_POST)
        solver = smt_trial._resolve_tool_path("z3", None)
        pinned = smt_trial.PINNED_SMT_TOOLS["z3"]["expected_sha256"]
        live, = clauses.diagnose(compiled, snapshot, smt=True)
        if solver is not None and file_sha256(solver) == pinned:
            ensure(live.status == "Refuted" and live.witness is not None
                   and live.witness["values"] == {"x": 4} and live.witness["solver_sha256"] == pinned, str(live))
        else:
            ensure(live.status == "Unproved" and live.reason in {"solver-mismatch", "solver-unavailable"}, str(live))
        with (patch.object(smt_trial, "_resolve_tool_path", return_value=Path(__file__)),
              patch.object(clause_models, "file_sha256", return_value=pinned)):
            with patch.object(clause_models, "_query", return_value=subprocess.CompletedProcess([], 0, "sat\n((x0 4))")):
                replayed, = clauses.diagnose(compiled, snapshot, smt=True)
            ensure(replayed.status == "Refuted" and "4 < 4 is false" in replayed.message()
                   and "4 <= 4 (true)" in replayed.message(), str(replayed))
            for response in ("sat\n((x0 3))", "sat\n((x0 5))", "sat\n((x1 4))", "unsat\n", "unknown\n"):
                reply = subprocess.CompletedProcess([], 0, response)
                with patch.object(clause_models, "_query", return_value=reply):
                    unproved, = clauses.diagnose(compiled, snapshot, smt=True)
                ensure(unproved.status == "Unproved" and unproved.witness is None
                       and unproved.hypotheses == ["<=(x, 4)"], str(unproved))
            with patch.object(clause_models, "_query", side_effect=subprocess.TimeoutExpired("z3", 3)):
                timeout, = clauses.diagnose(compiled, snapshot, smt=True)
            ensure(timeout.status == "Unproved" and timeout.reason == "timeout" and timeout.witness is None,
                   str(timeout))


def _command() -> None:
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "test.hf"
        raw = _PRE.replace("requires x < 3", "/* \U0001f680 */ requires x < 3").replace("\n", "\r\n").encode()
        source.write_bytes(raw)
        for budget, status in ((0, "Unproved"), (32, "Refuted")):
            outputs = []
            for fmt in ("json", "sarif"):
                with contextlib.redirect_stdout(StringIO()) as stream:
                    result = holdfast_parser.main(["diagnose-clauses", str(source), "--format", fmt,
                                                   "--max-models", str(budget)])
                ensure(result == 0, "diagnostic export failed")
                outputs.append(json.loads(stream.getvalue()))
            report, document = outputs
            diagnostic, = report["diagnostics"]
            run, = document["runs"]
            finding, = run["results"]
            region = finding["locations"][0]["physicalLocation"]["region"]
            column = len(raw.splitlines()[1].split(b"requires")[0].decode().encode("utf-16-le")) // 2 + 1
            ensure(region == {"startLine": 2, "endLine": 2, "startColumn": column,
                              "endColumn": column + len("requires x < 3")}, str(region))
            ensure(diagnostic["status"] == status and diagnostic["role"] == "precondition"
                   and ("3 < 3 is false" in diagnostic["message"]) == (status == "Refuted")
                   and diagnostic["message"] == finding["message"]["text"]
                   and diagnostic["proof_authority"] is False and diagnostic["source_sha256"] == sha256_bytes(raw)
                   and diagnostic == finding["properties"]["holdfast"] and len(finding["relatedLocations"]) == 1
                   and run["invocations"][0]["executionSuccessful"] == (status == "Refuted")
                   and run["artifacts"][0]["hashes"]["sha-256"] == sha256_bytes(raw), str(outputs))
        ensure(source.read_bytes() == raw, "diagnosis rewrote the file")
        for field in ("invocations", "results"):
            altered = {key: run[key] if key != field else [] for key in ("invocations", "results")}
            with (patch.object(sarif_reader, "reader_identity", return_value={}),
                  patch.object(sarif_reader, "_read", return_value=altered),
                  raises(ValueError, msg=f"accepted reader divergence in {field}")):
                clauses.verify_reader(Path(directory), document)


def _wire() -> None:
    original = (TOOLS.parent / lower_bound.EXAMPLE).read_bytes()
    texts = [original.replace(*lower_bound.MUTATIONS[k]).decode() for k in ("overflow", "stall", "off-by-one")]
    texts.extend((_POST.replace("x <= 4", "x <= 12").replace("result < 4 => x", "result != 9 => x * x"),
                  _POST.replace("result < 4", "result <= 4")))
    messages = [_request("initialize"), _notice("initialized"),
                _notice("textDocument/didOpen", {"textDocument": {"uri": _URI, "version": 1,
                                                                "languageId": "holdfast", "text": texts[0]}})]
    for version, text in enumerate(texts[1:], start=2):
        messages.append(_notice("textDocument/didChange", {"textDocument": {"uri": _URI, "version": version},
                                                           "contentChanges": [{"text": text}]}))
    messages.extend((_notice("textDocument/didClose", {"textDocument": {"uri": _URI}}),
                     _request("shutdown", identity=2), _notice("exit")))
    process = subprocess.run([*server_command(), "--clause-diagnostics"], input=b"".join(map(frame, messages)),
                             capture_output=True, timeout=120, check=False)
    ensure(process.returncode == 0 and not process.stderr, repr(process.stderr))
    notices = [cast("dict[str, object]", r["params"]) for r in read_replies(BytesIO(process.stdout))
               if r.get("method") == "textDocument/publishDiagnostics"]
    ensure(len(notices) == 6 and all(n["diagnostics"] == [] for n in notices[-2:]), str(notices))
    for version, role in enumerate(("representability", "decreases-termination", "loop-invariant-maintenance",
                                    "postcondition"), start=1):
        notification = notices[version - 1]
        diagnostics = cast("list[dict[str, object]]", notification["diagnostics"])
        ensure(notification["version"] == version and len(diagnostics) == (1 if version == 4 else 2), str(notification))
        for diagnostic in diagnostics:
            data = cast("dict[str, object]", diagnostic["data"])
            ensure(data["role"] == role and data["source_sha256"] == sha256_bytes(texts[version - 1].encode())
                   and data["proof_authority"] is False, str(diagnostic))
            if version == 4:
                ensure(data["status"] == "Unproved" and data["hypotheses"] == ["<=(x, 12)"]
                       and data["witness"] is None, str(diagnostic))
            else:
                observation = ("sum = ", "next_measure = ", "a[i] = ")[version - 1]
                ensure(data["status"] == "Refuted" and data["witness"] is not None
                       and observation in str(diagnostic["message"]), str(diagnostic))
                if version > 1:
                    ensure("relatedInformation" in diagnostic, "missing failing update")


def cases() -> list[Case]:
    return [
        Case("refuted and pending obligations for all six clause roles", _scalar, lane="toolchain"),
        Case("evaluated operands and premises survive only validated replay", _operands, lane="toolchain"),
        Case("named contracts preserve proof and failure sites", _named_clauses, lane="toolchain"),
        Case("real proof-budget residual and branch facts", _limits, lane="toolchain"),
        Case("linear SMT candidate and rejected models", _smt, lane="toolchain"),
        Case("CLI and SARIF clause identities and Unicode coordinates", _command, lane="toolchain"),
        Case("versioned clause diagnostic overlays over stdio", _wire, lane="toolchain"),
    ]
