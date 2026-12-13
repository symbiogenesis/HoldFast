# SPDX-License-Identifier: Apache-2.0
"""Ensure surface projections preserve the graded core's field and domain checks."""

import json
import tempfile
from pathlib import Path

from tests.harness import Case, ensure
from tests.test_holdfast_graded import _elaborate_command, _source_command
from tests.test_holdfast_graded_client import _fmt, _parser_command
from tests.test_holdfast_packages import _write


def _refuse(path: Path, source: str, reason: str, domain: str = "NatExact") -> None:
    path.write_text(source, encoding="utf-8")
    for status, output, error in (_source_command(path, "Read", "--domain", domain), _elaborate_command(path)):
        ensure(status == 1 and not output and reason in error, f"{source}\n{error}")


def _record_projection() -> None:
    source = """module Project;
record Tagged(Nat Hidden @ NatExact(0), Nat Kept @ NatExact(1));
definition Nat Read(Nat x @ NatExact(0), Nat y @ NatExact(1)) => Tagged(x, y).Kept;
definition Nat Get(Tagged item @ NatExact(1)) => item.Kept;
"""
    bounded = """module Project;
record Packet<T>(T First @ NatBound(2), Nat Second @ NatBound(1));
definition Nat Read(Nat x @ NatBound(2), Nat y @ NatBound(1)) => Packet<Nat>(x, y).First;
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-projections-") as temporary:
        path = Path(temporary) / "Project.hf"
        for candidate, domain, expected in ((source, "NatExact", [0, 1]), (bounded, "NatBound", [2, 1])):
            path.write_text(candidate, encoding="utf-8")
            status, output, error = _elaborate_command(path)
            ensure(status == 0 and f"Graded replay Read {domain}" in output, error)
            status, output, error = _source_command(path, "Read", "--domain", domain)
            ensure(status == 0, error)
            report = json.loads(output)
            ensure("CMatchRecord" in report["gallina"]
                   and [row["computation"] for row in report["binders"]] == expected, output)

        hidden = source.replace("x @ NatExact(0), Nat y @ NatExact(1)", "x @ NatExact(1), Nat y @ NatExact(0)")
        _refuse(path, hidden.replace("y).Kept", "y).Hidden"), "fails exact computation demand")
        _refuse(path, source.replace("Hidden @ NatExact(0)", "Hidden @ NatExact(1)"), "expected 1, got 0")
        _refuse(path, source.replace("Hidden @ NatExact(0)", "Hidden @ NatExact(0, 1)"),
                "record fields support only computation grades")
        _refuse(path, bounded.replace("y @ NatBound(1)", "y @ NatBound(0)"),
                "fails bounded computation demand", "NatBound")
        for fields in ("Nat Length @ NatExact(0), Vec<Nat, Length> Values",
                       "Nat Length, Vec<Nat, Length> Values @ NatExact(0)"):
            _refuse(path, f"""module Indexed;
record Frame({fields});
definition Nat Read(Frame item @ NatExact(1)) => item.Length;
""", "dependent records require a shared computation grade")
        _refuse(path, """module Indexed;
record Box<T, grade q : NatExact>(T Value @ q);
record Frame(Nat Length @ NatExact(0), Vec<Nat, (Box<Nat, 0>(Length).Value)> Values);
definition Nat Read(Frame item @ NatExact(1)) => item.Length;
""", "dependent records require a shared computation grade")
        path.write_text("""module Plain;
record Pair(Nat First, Nat Second);
definition Nat Read(Pair item) => item.First;
""", encoding="utf-8")
        status, output, error = _elaborate_command(path)
        ensure(status == 0 and "Graded replay" not in output, error)
        for unchecked in ("definition Nat Leak(Tagged item) => item.Hidden;",
                          "definition Nat Leak(Nat n) => Tagged(n, 0).Hidden;",
                          "definition Nat Leak() => Pack(1).Hidden;"):
            path.write_text(source + "definition Tagged Pack(Nat n @ NatExact(1)) => Tagged(0, n);\n" + unchecked,
                            encoding="utf-8")
            status, output, error = _elaborate_command(path)
            ensure(status == 1 and not output and "graded record operations require" in error, error)


def _locked_record_projection() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-record-imports-") as temporary:
        workspace = Path(temporary)
        lib = _write(workspace, "library", "v1", {}, "Provider") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "Client") / "module.hf"
        lock = workspace / "holdfast.lock.json"
        lib.write_text("""module Provider;
public record Tagged(Nat Hidden @ NatExact(0), Nat Kept @ NatExact(1));
public definition Tagged Pack(Nat n @ NatExact(1)) => Tagged(0, n);
public definition Nat Read(Nat n @ NatExact(1)) => Pack(n).Kept;
""", encoding="utf-8")
        _fmt(lib)
        for expr in ("P.Read(1)", "P.Tagged(0, 1).Hidden", "P.Pack(1).Hidden"):
            client.write_text(f"""module Client;
import Provider as P;
public definition Nat Result() => {expr};
""", encoding="utf-8")
            _fmt(client)
            status, _, error = _parser_command(["lock-package", str(workspace), "main", "v1", "--output", str(lock)])
            ensure(status == 0, error)
            status, output, error = _parser_command(["build-package", str(workspace), str(lock)])
            if expr == "P.Read(1)":
                ensure(status == 0, error)
            else:
                ensure(status == 1 and not output and "graded record operations require" in error, error)


def _grade_parameter_domains() -> None:
    generic = """module Grades;
definition Nat Read<grade q : NatBound>(Nat n @ q) => 0;
"""
    record = """module Grades;
record Packed<grade q : NatBound>(Nat Value @ q);
definition Nat Read(Packed<2> item @ NatBound(1)) => item.Value;
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-grade-parameters-") as temporary:
        path = Path(temporary) / "Grades.hf"
        for source in (generic, record):
            path.write_text(source, encoding="utf-8")
            for status, output, error in (_source_command(path, "Read", "--domain", "NatBound"), _elaborate_command(path)):
                ensure(status == 0 and bool(output), error)
            _refuse(path, source.replace("q : NatBound", "q : Unknown"), "unknown grade domain 'Unknown'", "NatBound")
            path.write_text(source.replace("q : NatBound", "q : NatExact"), encoding="utf-8")
            status, output, error = _source_command(path, "Read", "--domain", "NatBound")
            ensure(status == 1 and not output and "requires the NatBound grade domain" in error, error)
            if source == record:
                status, output, error = _elaborate_command(path)
                ensure(status == 1 and not output and "requires the NatBound grade domain" in error, error)


def _box_arity() -> None:
    header = """module Arity;
record Box<T, grade q : NatExact>(T Value @ q);
"""
    value = "definition Nat Read(Nat n @ NatExact(1)) => Box<Nat, 1>(n).Value;"
    index = """definition Vec<Nat, (Box<Nat, 1>(n).Value)> Read(
    Nat n @ NatExact(0), Vec<Nat, (Box<Nat, 1>(n).Value)> data @ NatExact(1)) => data;
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-box-arity-") as temporary:
        path = Path(temporary) / "Arity.hf"
        for body in (value, index):
            path.write_text(header + body, encoding="utf-8")
            for status, output, error in (_source_command(path, "Read"), _elaborate_command(path)):
                ensure(status == 0 and bool(output), error)
            for call, reason in (
                ("Box<Nat>(n)", "payload type and grade"),
                ("Box<Nat, 1, 1>(n)", "payload type and grade"),
                ("Box<Nat, 1>()", "one payload argument"),
                ("Box<Nat, 1>(n, n)", "one payload argument"),
            ):
                _refuse(path, header + body.replace("Box<Nat, 1>(n)", call), reason)
        _refuse(path, header + index.replace("Box<Nat, 1>", "Box<bool, 1>"), "requires a Nat payload")


def cases() -> list[Case]:
    return [
        Case("record projections check field allowances and the full receiver", _record_projection, lane="toolchain"),
        Case("locked clients preserve graded record interfaces", _locked_record_projection, lane="toolchain"),
        Case("grade parameters retain their declared domain", _grade_parameter_domains, lane="toolchain"),
        Case("Box construction has fixed arity in computations and indices", _box_arity, lane="toolchain"),
    ]
