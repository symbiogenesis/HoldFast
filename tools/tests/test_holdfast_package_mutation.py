# SPDX-License-Identifier: Apache-2.0
"""Check the [dispatch mutation controls](../../docs/tooling/tooling-protocols.md#proof-aware-mutation-checks)."""

import json
import shutil
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import package_mutation
from toolchain.cli import holdfast_parser
from toolchain.hashing import sha256_bytes

ROOT = TOOLS.parent
PACKAGE = Path("examples/mutation/dispatch/v1")


def _freeze() -> None:
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        shutil.copytree(ROOT / PACKAGE, root / PACKAGE)
        for name in ("Policy.hf", "Checks.hf", "holdfast-package.toml"):
            path = root / PACKAGE / name
            data = path.read_bytes()
            path.write_bytes(data + b"\n")
            with raises(ValueError) as error:
                package_mutation.qualify(root)
            ensure("frozen dispatch" in str(error.exception), f"wrong freeze refusal for {name}")
            path.write_bytes(data)


def _replay() -> None:
    buffer = StringIO()
    with redirect_stdout(buffer):
        code = holdfast_parser.main(["check-package-mutation"])
    report = json.loads(buffer.getvalue())
    ensure(code == 0 and report["accepted"] is True, buffer.getvalue())
    results = report["results"]
    baseline = report["baseline"]
    source = (ROOT / PACKAGE / "Policy.hf").read_bytes()
    checks = (ROOT / PACKAGE / "Checks.hf").read_bytes()
    ensure(baseline["inputs"]["Checks.hf"] == sha256_bytes(checks), "theorem input mismatch")
    ensure(baseline["inputs"]["Policy.hf"] == sha256_bytes(source), "provider input mismatch")
    ensure(len({row["lock_sha256"] for row in results.values()} | {baseline["lock_sha256"]}) == 9,
           "each checked edit needs its own lock")
    for row in results.values():
        start, stop = row["span"]
        first, last = row["declaration_span"]
        ensure(first <= start < stop <= last and row["before"].encode() == source[start:stop],
               f"incorrect mutation location for {row}")
        changed = source[:start] + row["after"].encode() + source[stop:]
        ensure(sha256_bytes(changed) == row["source_sha256"], f"unexpected edit for {row}")
    for key, rule, representation in (
        ("zero-width", "contract.boolean-precondition", "(Nat, Nat) -> bool"),
        ("overlap", "loan.span-argument-disjointness", "usize"),
        ("zero-divisor", "refinement.nonzero-divisor", "Nat"),
    ):
        row = results[key]
        ensure(row["status"] == "killed" and row["diagnostic"]["rule"] == rule
               and row["representation"] == representation, f"wrong rejection for {row}")

    offline = results["send-offline"]
    survived = results["ignore-ready"]
    equivalent = results["offline-flag"]
    ensure(offline["status"] == "killed" and offline["diagnostic"]["module"] == "Dispatch.Checks"
           and offline["observation"]["online"] is False, f"wrong offline refusal {offline}")
    ensure(survived["status"] == "survived" and survived["observation"] == {
        "theorem": "different_send", "online": True, "ready": False, "before": False, "after": True,
    }, f"missing survivor counterexample {survived}")
    ensure(equivalent["status"] == "equivalent" and equivalent["observation"] == {
        "theorem": "same_send", "cases": 4,
    }, f"missing equivalence proof {equivalent}")
    for proof in (baseline, survived, equivalent):
        ensure(proof["checked_exports"] == 21 and proof["kernel_assumptions"] == [],
               f"changed proof endpoint {proof}")
    invalid = results["bad-operand"]
    ensure(invalid["status"] == "invalid" and "rule" not in invalid["diagnostic"],
           f"early type failure counted as a kill {invalid}")
    timeout = results["expired-budget"]
    ensure(timeout["status"] == "inconclusive" and timeout["failure"] == "TimeoutExpired"
           and timeout["timeout_seconds"] == 0, f"missing timeout {timeout}")
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "trial.json"
        path.write_text(buffer.getvalue(), encoding="utf-8")
        package_mutation.require_equivalence(path, baseline, equivalent)
        for key, value in (
            ("lock_sha256", survived["lock_sha256"]),
            ("source_sha256", survived["source_sha256"]),
            ("span", survived["span"]),
            ("gallina_sha256", survived["gallina_sha256"]),
            ("kernel_assumptions", ["extra"]),
        ):
            results["offline-flag"] = {**equivalent, key: value}
            path.write_text(json.dumps(report), encoding="utf-8")
            with raises(ValueError) as error:
                package_mutation.require_equivalence(path, baseline, equivalent)
            ensure("stale" in str(error.exception), f"wrong refusal for {key}")
        results["offline-flag"] = equivalent
        report["baseline"] = {**baseline, "lock_sha256": survived["lock_sha256"]}
        path.write_text(json.dumps(report), encoding="utf-8")
        with raises(ValueError):
            package_mutation.require_equivalence(path, baseline, equivalent)


def cases() -> list[Case]:
    return [
        Case("mutations refuse a changed provider, specification or manifest", _freeze),
        Case("typed package mutations replay proofs, distinctions and stale controls", _replay, lane="toolchain"),
    ]
