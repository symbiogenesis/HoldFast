# SPDX-License-Identifier: Apache-2.0
"""Exercise [proof-aware testing](../../docs/tooling/mutation-testing.md) on standalone modules."""

import json
import subprocess
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import package_cases, parser, suite_mutation
from toolchain.ast import DiagnosticRule, HoldFastError
from toolchain.hashing import sha256_bytes
from toolchain.package_cases import CheckedCase

ROOT = TOOLS.parent
SOURCE = b"""module Permits;

// Do not touch false in a comment.
public definition bool Permit(bool paid, bool valid) => if (paid) valid else false;

public theorem Decline()
    ensures Permit(false, false) == false
    ensures Permit(false, true) == false
proof
{
    assert Permit(false, false) == false;
    assert Permit(false, true) == false;
}

public definition Nat Batches(Nat count, Nat width)
    requires width != 0
=> count / width;

public bool HasItems(u8 count)
{
    assert true;
    return count > 0u8;
}

public bool Allowed(bool paid, bool valid)
    ~> none
    ensures result ==> paid
{
    if (paid) {
        return valid;
    }
    return false;
}

public definition bool Flag() => false;
"""


def _config() -> None:
    spec: suite_mutation.Report = {"function": "Permit"}
    ensure(suite_mutation.parse(spec).limit == 16, "expected bounded automatic mutations")
    change = {"before": "false", "after": "true"}
    for bad in ({"extra": True}, {"function": ""}, {"function": "Permit()"}, {"limit": True}, {"limit": 0},
                {"limit": 65}, {"edits": []}, {"edits": [change, change]}, {"edits": [change], "limit": 1},
                {"edits": [{**change, "occurrence": False}]}, {"edits": [{**change, "occurrence": 0}]},
                {"edits": [{**change, "name": "oops"}]}, {"edits": [{**change, "after": "false"}]},
                {"edits": [{**change, "after": "a || b"}]}, {"edits": [{"before": "*", "after": "+"}]},
                {"edits": [{"before": "1", "after": "/"}]}, {"edits": [None]}):
        with raises(ValueError):
            suite_mutation.parse({**spec, **bad})
    with raises(ValueError):
        suite_mutation.parse({})
    error = HoldFastError("limit", 2, 3, "budget", rule=DiagnosticRule.PROOF_JUSTIFICATION)
    ensure(suite_mutation._refusal(error, [])["status"] == "inconclusive", "budget counted as a kill")
    unknown = HoldFastError("type", 2, 3, "unknown", rule=DiagnosticRule.PROOF_JUSTIFICATION)
    unknown.unknown_obligation = True
    ensure(suite_mutation._refusal(unknown, [])["status"] == "inconclusive", "unknown counted as a kill")
    second = suite_mutation.parse({"function": "Double", "edits": [
        {"before": "x", "after": "1", "occurrence": 2},
    ]})
    first_site = suite_mutation.Site(0, 1, "x", "Nat")
    second_site = suite_mutation.Site(4, 5, "x", "Nat")
    ensure(suite_mutation._select(second, [first_site, second_site]) == [(second_site, "1")],
           "repeated operand was not selected by occurrence")


def _build(compiled: parser.Build) -> CheckedCase:
    case = package_cases.Case("permit", "replay", Path("permits.hf"), None, None, None, None)
    return CheckedCase.check(ROOT, compiled, case, SOURCE)


def _proofs() -> None:
    spec = suite_mutation.parse({"function": "Permit", "edits": [
        {"before": "false", "after": "true"}, {"before": "valid", "after": "true"},
        {"before": "false", "after": "paid"}, {"before": "valid", "after": "0"},
        {"before": "valid", "after": "if"},
    ]})
    with parser.cached_build(ROOT) as compiled:
        build = _build(compiled)
        report = suite_mutation.run(spec, ROOT, compiled, build, lambda _: None)
        rows = json.loads(json.dumps(report))["mutants"]
        ensure(not report["passed"] and [row["status"] for row in rows] == [
            "killed", "survived", "equivalent", "invalid", "invalid",
        ], str(report))
        ensure(rows[4]["diagnostic"]["kind"] == "syntax", str(rows[4]))
        ensure(rows[0]["diagnostic"]["role"] == "assertion" and rows[0]["detection"] == "proof", str(rows[0]))
        ensure(rows[1]["observation"] == {"theorem": "different_result", "arguments": [True, False],
                                          "before": False, "after": True}, str(rows[1]))
        ensure(rows[2]["observation"] == {"theorem": "same_result", "cases": 4}, str(rows[2]))
        for row in rows:
            start, end = row["span"]
            ensure(SOURCE[start:end].decode() == row["before"] and row["line"] == 4, str(row))
            changed = SOURCE[:start] + row["after"].encode() + SOURCE[end:]
            ensure(sha256_bytes(changed) == row["source_sha256"], str(row))
        ensure(build.inputs == SOURCE, "baseline was modified")
        spec = suite_mutation.parse({"function": "Batches", "edits": [{"before": "width", "after": "count"}]})
        report = suite_mutation.run(spec, ROOT, compiled, build, lambda _: None)
        row, = json.loads(json.dumps(report))["mutants"]
        ensure(report["passed"] is True and row["diagnostic"]["rule"] == "refinement.nonzero-divisor", str(report))
        ensure(row["detection"] == "refinement", str(row))
        for function, before, after in (("HasItems", "true", "valid"), ("Decline", "false", "true"),
                                        ("Batches", "!=", "==")):
            invalid = suite_mutation.parse({"function": function, "edits": [{"before": before, "after": after}]})
            with raises(ValueError):
                suite_mutation.run(invalid, ROOT, compiled, build, lambda _: None)


def _automatic() -> None:
    spec = suite_mutation.parse({"function": "HasItems", "limit": 2})
    observed: list[bytes] = []

    def observe(build: CheckedCase) -> str | None:
        observed.append(build.inputs)
        if len(observed) == 3:
            raise subprocess.TimeoutExpired("native", 1)
        return None if build.inputs == SOURCE else "item check failed"

    with parser.cached_build(ROOT) as compiled:
        build = _build(compiled)
        report = suite_mutation.run(spec, ROOT, compiled, build, observe)
        rows = cast("list[suite_mutation.Report]", report["mutants"])
        ensure(observed == [SOURCE, SOURCE.replace(b"count >", b"0u8 >"), SOURCE.replace(b" > ", b" >= ")],
               str(report))
        ensure(not report["passed"] and rows[0]["status"] == "killed"
               and rows[0]["endpoint"] == "runtime-observation" and rows[1]["status"] == "inconclusive", str(report))
        ensure(rows[1]["timeout_seconds"] == 1, str(rows[1]))
        with raises(ValueError) as refusal:
            suite_mutation.run(spec, ROOT, compiled, build, lambda _: "case failed")
        ensure("baseline" in str(refusal.exception), str(refusal.exception))
        with patch.object(package_cases, "_replay", return_value={"kernel_assumptions": ["axiom"]}), \
                raises(suite_mutation.AssumptionError):
            suite_mutation.run(spec, ROOT, compiled, build, lambda _: None)
        replays = [{"kernel_assumptions": []}, {"kernel_assumptions": ["unproved"]}, RuntimeError("tool")]
        with patch.object(package_cases, "_replay", side_effect=replays):
            report = suite_mutation.run(spec, ROOT, compiled, build, lambda _: None)
        ensure(not report["passed"] and report["counts"] == {"inconclusive": 2}, str(report))
        rows = cast("list[suite_mutation.Report]", report["mutants"])
        ensure(rows[0]["failure"] == "AssumptionError" and rows[1]["failure"] == "RuntimeError", str(report))


def _executables() -> None:
    spec = suite_mutation.parse({"function": "Allowed", "edits": [
        {"before": "false", "after": "true"}, {"before": "valid", "after": "true"},
        {"before": "false", "after": "paid"},
    ]})
    with parser.cached_build(ROOT) as compiled:
        build = _build(compiled)
        report = suite_mutation.run(spec, ROOT, compiled, build,
                                    lambda b: "not valid" if b"return true;" in b.inputs else None)
        rows = json.loads(json.dumps(report))["mutants"]
        ensure(report["passed"] is True, str(report))
        ensure(rows[0]["detection"] == "proof" and rows[0]["diagnostic"]["role"] == "postcondition", str(rows))
        ensure(rows[1]["detection"] == "runtime" and rows[1]["observation"]["arguments"] == [True, False], str(rows))
        ensure(rows[2]["status"] == "equivalent", str(rows))
        report = suite_mutation.run(suite_mutation.parse({"function": "Flag"}), ROOT, compiled, build, lambda _: None)
        row, = json.loads(json.dumps(report))["mutants"]
        ensure(row["status"] == "survived" and row["observation"]["arguments"] == [], str(report))


def cases() -> list[Case]:
    return [
        Case("mutation cases reject malformed edits, limits and inconclusive checks", _config),
        Case("standalone mutation replays client proofs and Boolean witnesses", _proofs, lane="toolchain"),
        Case("automatic mutation isolates native failures and tool errors", _automatic, lane="toolchain"),
        Case("mutation distinguishes postcondition and executable predicate detections", _executables, lane="toolchain"),
    ]
