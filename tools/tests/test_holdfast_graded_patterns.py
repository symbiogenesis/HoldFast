# SPDX-License-Identifier: Apache-2.0
"""Compare checked demand for shared patterns with their explicit graded forms."""

from typing import cast

from tests.graded_certificate import verify_source_certificate
from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from tests.test_holdfast_graded import _elaborate_command
from toolchain import elaborate, graded_source, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError
from toolchain.graded_domains import GradeDomain

_SOURCE = b"""module GradedPatterns;
union Status { Ready; Busy; }
union Retry { Delay(Nat seconds); Wait(Nat seconds); }
definition Nat Seconds(Retry retry @ NatBound(1)) =>
    match (retry) { {Wait, Delay}(n @ NatBound(1)) => n };
definition Nat Select(Status status @ NatBound(1), bool flag @ NatBound(1), Nat n @ NatBound(2)) =>
    match (status) {
        Busy or Ready => match (flag is not false) { true or false => n + n },
    };
definition bool BusyStatus(Status status @ NatBound(1)) => status is not Ready;
lemma Selected() ensures Select(Busy, true, 7) == 14 proof { assert Select(Busy, true, 7) == 14; }
lemma BusyTrue() ensures BusyStatus(Busy) proof { assert BusyStatus(Busy); }
lemma ReadyFalse() ensures !BusyStatus(Ready) proof { assert !BusyStatus(Ready); }
lemma WaitTime() ensures Seconds(Wait(13)) == 13 proof { assert Seconds(Wait(13)) == 13; }
"""


def _replay() -> None:
    branch = b"match (!(flag is false)) { true => n + n, false => n + n }"
    explicit = _SOURCE.replace(
        b"Busy or Ready => match (flag is not false) { true or false => n + n }",
        b"Busy => " + branch + b", Ready => " + branch,
    ).replace(b"status is not Ready", b"!(status is Ready)").replace(
        b"{Wait, Delay}(n @ NatBound(1)) => n", b"Wait(n) => n, Delay(m) => m",
    )
    with temporary_directory(prefix="holdfast-graded-patterns-") as directory:
        path = directory / "Patterns.hf"
        certificates: dict[str, str] = {}
        for source in (_SOURCE, explicit):
            path.write_bytes(source)
            status, gallina, error = _elaborate_command(path)
            ensure(status == 0 and "Graded replay Select NatBound:" in gallina, error)
            module = elaborate.gallina_module_name("GradedPatterns")
            laws = [name for name in solver_ledger.math_exports(gallina)
                    if name.endswith(("_Selected", "_BusyTrue", "_ReadyFalse", "_WaitTime"))]
            ensure(len(laws) == 4, f"missing graded pattern result theorems: {laws}")
            rocq_cache.replay_gallina("GradedPatterns", gallina,
                                      "".join(f"Print Assumptions {module}.{law}.\n" for law in laws),
                                      expected_reports=len(laws), audit_module=module)
            for name, expected in (("Select", [1, 1, 2]), ("BusyStatus", [1]), ("Seconds", [1])):
                receipt = graded_source.check(TOOLS.parent, path, name, domain=GradeDomain.BOUND)
                rows = cast("list[dict[str, object]]", receipt["binders"])
                ensure([row["computation"] for row in rows] == expected, f"incorrect branch demand: {rows}")
                certificate = cast("str", receipt["gallina"])
                normalized = certificate.replace(cast("str", receipt["source_sha256"]), "")
                if source == _SOURCE:
                    certificates[name] = normalized
                    verify_source_certificate(directory, cast("dict[str, str]", receipt["kernel_sha256"]),
                                              certificate, "source_check_core_sub_sound")
                else:
                    ensure(certificates[name] == normalized, f"{name} changed graded core or proof under expansion")

        for before, after, name, reason in (
            (b"Nat n @ NatBound(2)", b"Nat n @ NatBound(1)", "Select", "fails bounded computation demand"),
            (b"Busy or Ready", b"Busy or Busy", "Select", "unreachable graded pattern alternative"),
            (b"true or false =>", b"true or false when flag =>", "Select", "guarded matches"),
            (b"Ready; Busy;", b"Ready(Nat value); Busy;", "BusyStatus", "two-tag enum constructor"),
            (b"status is not Ready", b"status is not true", "BusyStatus", "two-tag enum constructor"),
            (b"Wait(Nat seconds)", b"Wait(bool seconds)", "Seconds", "payload types must agree"),
            (b"{Wait, Delay}(n @ NatBound(1))", b"Wait(n @ NatBound(1)) or Delay(n @ NatBound(2))",
             "Seconds", "payload grades must agree"),
            (b"n @ NatBound(1)) => n", b"n @ NatBound(2)) => n", "Seconds", "fails bounded computation demand"),
        ):
            path.write_bytes(_SOURCE.replace(before, after))
            with raises(HoldFastError, msg=f"{after!r} unexpectedly passed") as failure:
                graded_source.check(TOOLS.parent, path, name, domain=GradeDomain.BOUND)
            ensure(reason in failure.exception.message, str(failure.exception))


def _source_arity() -> None:
    choice = "union Choice { First(Nat a); Second(Nat k); }\n"
    with temporary_directory(prefix="holdfast-graded-arity-") as temporary:
        path = temporary / "Arity.hf"
        for source, reason in (
            (choice.replace("Nat a", "Nat a, Nat b") +
             "definition Choice F(Nat x @ NatExact(0, 0)) => First(1, x);", "one payload"),
            (choice + "definition Choice F(Nat x @ NatExact(0, 0)) => First(1, x);", "one declared payload"),
            (choice + "definition Choice F(Nat x @ NatExact(1)) => Missing.First(x);", "Missing"),
            (choice + "definition Nat F(Choice c @ NatExact(1)) => match (c) { First(a) => a, First(b) => b };",
             "distinct constructors"),
            ("definition Nat F(Nat x @ NatExact(1)) => x();", "empty call"),
            ("definition Fn(Nat n @ NatExact(1)) -> Nat Get() => (Nat n @ NatExact(1)) => n;\n"
             "definition Nat F(Nat x @ NatExact(1)) => Get(x);", "takes no arguments"),
            ("definition Nat F(Fn() -> Nat f @ NatExact(1)) => f;", "nullary function types"),
        ):
            path.write_text("module Arity;\n" + source + "\n", encoding="utf-8")
            with raises(HoldFastError, msg=f"lost arguments in {source}") as failure:
                graded_source.check(TOOLS.parent, path, "F", domain=GradeDomain.EXACT)
            ensure(reason in failure.exception.message, str(failure.exception))


def cases() -> list[Case]:
    return [
        Case("graded alternative pattern expansion and kernel replay", _replay, lane="toolchain"),
        Case("graded source preserves constructor, pattern and callable arity", _source_arity, lane="toolchain"),
    ]
