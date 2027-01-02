# SPDX-License-Identifier: Apache-2.0
"""End-to-end controls for [HoldFast test and verify](../../docs/tooling/testing.md)."""

import json
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, temporary_directory
from toolchain import parser, testing
from toolchain.cli import holdfast, holdfast_test
from toolchain.commands import BY_NAME

ROOT = TOOLS.parent
DISPATCH = ROOT / "examples/testing/dispatch/Dispatch.hf"
MANIFEST = ROOT / "holdfast.tests.toml"


def _invoke(*args: str, status: int = 0) -> str:
    with redirect_stdout(out := StringIO()), redirect_stderr(err := StringIO()):
        code = holdfast.main(list(args))
    ensure(code == status, f"{args} exited {code}, expected {status}: {out.getvalue()} {err.getvalue()}")
    if status == 2:
        ensure(not out.getvalue(), "invalid invocation published a receipt")
        return err.getvalue()
    ensure(not err.getvalue(), err.getvalue())
    return out.getvalue()


def _listing() -> None:
    command = BY_NAME["holdfast"]
    ensure(command.guest_only(["test"]) and command.guest_only(["verify", "source.hf"])
           and not command.guest_only(["check", "test"]), "wrong runner lane")
    with patch.object(parser, "cached_build", side_effect=AssertionError("listing invoked the parser")):
        report = json.loads(_invoke("test", str(ROOT), "--list", "--format", "json"))
        ensure(report["listed"] and report["passed"] == 0, "list must not publish a passing result")
        ensure([row["kind"] for row in report["cases"]] == ["unit", "property", "integration", "proof", "reject"],
               "default mode must omit mutation")
        selection = _invoke("test", str(MANIFEST), "--property", "--unit", "--list")
        ensure(selection.index("unready") < selection.index("truth-table") and "2 selected" in selection, selection)
        verify = _invoke("verify", str(MANIFEST), "--list")
        ensure("offline-law" in verify and "1 selected" in verify, verify)
        old = _invoke("test", str(ROOT / "examples/copy_service.cases.toml"), "--integration", "--list")
        ensure("copy-service-observations" in old and "1 selected" in old, old)
        for args in (("--case", "absent"), ("--case", "unready", "--integration"), ("--seed", "-1"),
                     ("--all", "--unit"), ("--replay", "[true]"), ("--replay", "[1.5]"),
                     ("--format", "junit"), ("--save-baseline", "unused")):
            ensure("holdfast test:" in _invoke("test", str(MANIFEST), "--list", *args, status=2), str(args))


def _manifest() -> None:
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        manifest = directory / "holdfast.tests.toml"
        for source in ("X.hf", "Y.hf"):
            (directory / source).touch()
        text = """schema = 2
[[case]]
name = "mutate"
kind = "mutation"
source = "X.hf"
function = "Send"
tests = ["check"]

[[case]]
name = "check"
kind = "property"
source = "X.hf"
function = "Check"
"""
        manifest.write_text(text, encoding="utf-8")
        ensure("1 selected" in _invoke("test", tmp, "--list", "--case", "mutate"), "forward reference failed")
        for before, after in (('["check"]', '["mutate"]'), ('["check"]', "[]"), ('["check"]', '["no"]'),
                              ('"Check"', '"Send"'), ('"Check"', '"Check"\nextra = 2'),
                              ('name = "check"', 'name = "mutate"'), ('"X.hf"', '"../X.hf"'),
                              ('"X.hf"', '"Y.hf"'), ("schema = 2", "schema = 2.0")):
            manifest.write_text(text.replace(before, after, 1), encoding="utf-8")
            _invoke("test", tmp, "--list", status=2)


def _reporting() -> None:
    rows: list[testing.Record] = [
        {"name": "first", "kind": "unit", "status": "failed", "detail": "a < b & c\x1b"},
        {"name": "next", "kind": "property", "status": "skipped", "detail": "stopped"},
    ]
    xml = holdfast_test._junit({"failed": 1, "skipped": 1}, rows)
    ensure('tests="2" failures="1" skipped="1"' in xml and "<failure " in xml and "<skipped " in xml
           and "\x1b" not in xml and "a &lt; b &amp; c" in xml, xml)


def _dispatch() -> None:
    report = json.loads(_invoke("test", str(MANIFEST), "--all", "--format", "json"))
    unit, prop, native, proof, reject, mutation = report["cases"]
    ensure(report["passed"] == 6 and report["failed"] == report["skipped"] == 0, "incomplete suite")
    ensure(unit["actual"] and prop["strategy"] == "exhaustive" and prop["examples"] == 4, "truth table omitted")
    ensure(len({case["source_sha256"] for case in (unit, prop, native, proof, mutation)}) == 1, "source drift")
    ensure("Dispatch.Send" in proof["claim_sha256"] and proof["kernel_assumptions"] == [], str(proof))
    ensure(reject["diagnostic"]["related"] == ["in src", "ref dst"], str(reject))
    runs = native["observations"]["optimizations"]
    ensure(native["provider_units"] == 1 and runs["-O2"]["observation_counts"]["delivered-once"] == 1
           and runs["-O2"]["observation_trace_sha256"] == runs["-O0"]["observation_trace_sha256"],
           "missing separately linked driver or observation trace")
    static, dynamic = mutation["mutants"]
    ensure(static["detection"] == "proof" and dynamic["detection"] == "runtime", str(mutation))
    ensure(mutation["runtime_checks"][dynamic["source_sha256"]][0]["name"] == "unready", str(dynamic))
    ensure("Dispatch.Send" in _invoke("verify", str(MANIFEST)), "verification skipped named claims")
    ensure("Dispatch::Send  proven" in _invoke("verify", str(DISPATCH)), "standalone cold verification failed")


def _counterexample() -> None:
    with temporary_directory() as tmp:
        source = tmp / "Dispatch.hf"
        broken = DISPATCH.read_bytes().replace(b"return ready;", b"return !ready;")
        source.write_bytes(broken)
        report = json.loads(_invoke("test", str(source), "--format", "json", status=1))
        unit, prop = report["cases"]
        ensure(report["failed"] == 2 and not unit["actual"] and prop["counterexample"] == [True, False], str(prop))
        replay = _invoke("test", str(source), "--case", "PropertySend", "--replay", "[true,false]", status=1)
        ensure("1 example (replay)" in replay and "--replay '[true, false]'" in replay, replay)
        xml = _invoke("test", str(source), "--fail-fast", "--format", "junit", status=1)
        ensure('failures="1" skipped="1"' in xml and "stopped after" in xml, xml)
        ensure(source.read_bytes() == broken, "failed execution modified the source")


def _survivor() -> None:
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        (directory / "Dispatch.hf").write_bytes(DISPATCH.read_bytes())
        manifest = directory / "holdfast.tests.toml"
        policy = """schema = 2
[[case]]
name = "decline"
kind = "unit"
source = "Dispatch.hf"
function = "Send"
args = [false, false]
expected = false

[[case]]
name = "ignore-readiness"
kind = "mutation"
source = "Dispatch.hf"
function = "Send"
edits = [{ before = "ready", after = "true" }]
"""
        manifest.write_text(policy, encoding="utf-8")
        command = ("test", tmp, "--mutation", "--format", "json")
        case, = json.loads(_invoke(*command, status=1))["cases"]
        edit, = case["mutants"]
        ensure(edit["status"] == "survived" and edit["observation"]["arguments"] == [True, False],
               "the original offline example should miss a real difference")
        manifest.write_text(policy.replace("[false, false]", "[true, false]"), encoding="utf-8")
        case, = json.loads(_invoke(*command))["cases"]
        edit, = case["mutants"]
        ensure(edit["status"] == "killed" and edit["detection"] == "runtime", "distinguishing example missed")
        manifest.write_text(policy.replace("expected = false", "expected = true"), encoding="utf-8")
        case, = json.loads(_invoke(*command, status=1))["cases"]
        ensure("baseline failed" in case["detail"] and "mutants" not in case, str(case))


def _baseline() -> None:
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        (directory / "Dispatch.hf").write_bytes(DISPATCH.read_bytes())
        baseline = directory / "receipt.json"
        manifest = directory / "holdfast.tests.toml"
        text = """schema = 2
[[case]]
name = "offline"
source = "Dispatch.hf"
kind = "unit"
function = "Send"
args = [false, true]
expected = false

[[case]]
name = "policy"
source = "Dispatch.hf"
kind = "property"
function = "PropertySend"
examples = 2
seed = 12
"""
        manifest.write_text(text, encoding="utf-8")
        save = ("test", tmp, "--save-baseline", str(baseline))
        changed = ("test", tmp, "--affected", str(baseline))
        _invoke(*save)
        ensure("0 selected" in _invoke(*changed, "--list"), "unchanged cases reran")
        manifest.write_text(text.replace("12", "3"), encoding="utf-8")
        replay = json.loads(_invoke(*changed, "--format", "json"))
        first, second = replay["cases"]
        ensure(first["status"] == "skipped" and "passed" not in first and second["seed"] == 3
               and replay["passed"] == 1 and replay["skipped"] == 1, str(replay))
        _invoke(*save)
        last_good = baseline.read_bytes()
        manifest.write_text(text.replace("expected = false", "expected = true"), encoding="utf-8")
        _invoke(*save, status=1)
        ensure(last_good == baseline.read_bytes(), "failed run advanced a baseline")


def cases() -> list[Case]:
    return [
        Case("test selection, backward compatibility and proof dispatch", _listing),
        Case("case kinds, containment and mutation references checked during listing", _manifest),
        Case("JUnit reports preserve skipped checks and escape failures", _reporting),
        Case("same source through proofs, executions, rejection and mutation", _dispatch, lane="toolchain"),
        Case("discover, minimize, replay and stop on real failing examples", _counterexample, lane="toolchain"),
        Case("a distinguishing example closes a gap exposed by a checked survivor", _survivor, lane="toolchain"),
        Case("incremental selection binds example and property settings", _baseline, lane="toolchain"),
    ]
