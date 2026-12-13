# SPDX-License-Identifier: Apache-2.0
"""Exercise agreement between declared grade operations and their replay domains."""

import json
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_graded import _elaborate_command, _source_command
from toolchain import rocq_cache

_BOOL = """module TinyPresence;
domain Seen {
    carrier bool;
    zero false;
    one true;
    add (bool left, bool right) => left || right;
    mul (bool a, bool b) => a && b;
    admits (bool used, bool allowed) => !used || allowed;
    interpret (Nat count) => count != 0;
    laws true;
}
"""


def _tiny_nat() -> str:
    fixture = TOOLS / "tests" / "fixtures" / "graded-domains-polymorphism.hf"
    return fixture.read_text(encoding="utf-8").split("record Box", 1)[0]


def _check_domain_projections() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-domain-projection-") as temporary:
        path = Path(temporary) / "domain.hf"
        for decl, annotation, body, name, join, module in (
            (_tiny_nat(), "TinyNat(2)", "x", "TinyNat", "NatBoundJoin", "GradedDomainsPoly"),
            (_BOOL, "Seen(true)", "x + x", "Seen", "PresenceJoin", "TinyPresence"),
        ):
            path.write_text(decl + f"definition Nat UseTiny(Nat x @ {annotation}) => {body};\n", encoding="utf-8")
            status, output, error = _source_command(path, "UseTiny")
            ensure(status == 0, error)
            report = json.loads(output)
            ensure(report["domain"] == name and f"Definition _D : JoinDomain := {join}." in report["gallina"],
                   f"wrong grade replay projection for {name}")
            status, output, error = _elaborate_command(path)
            ensure(status == 0, error)
            rocq_cache.replay_gallina(
                "DomainReplay", output,
                f"Import HoldFast_{module}.\nPrint Assumptions holdfast_erased_UseTiny_correspondence.\n",
                expected_reports=1,
            )


def _incompatible_operations() -> None:
    nat = _tiny_nat() + "definition Nat UseTiny(Nat x @ TinyNat(2)) => x;\n"
    boolean = _BOOL + "definition Nat UseTiny(Nat x @ Seen(true)) => x;\n"
    with tempfile.TemporaryDirectory(prefix="holdfast-incompatible-domain-") as temporary:
        path = Path(temporary) / "domain.hf"
        for source, old, new, role in (
            (nat, "a <= b", "a == b", "admits"),
            (nat, "a <= b", "b <= a", "admits"),
            (nat, "zero 0", "zero 1", "zero"),
            (nat, "one 1", "one 2", "one"),
            (nat, "a + b", "a + a", "add"),
            (nat, "a * b", "a + b", "mul"),
            (nat, "=> n;", "=> n + 1;", "interpret"),
            (boolean, "!used || allowed", "used || allowed", "admits"),
        ):
            path.write_text(source.replace(old, new), encoding="utf-8")
            for status, output, error in (_source_command(path, "UseTiny"), _elaborate_command(path)):
                ensure(status == 1 and not output and ": unsupported: " in error and role in error,
                       f"{new} accepted or misdiagnosed: {error}")


def _symbolic_domain() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-symbolic-domain-") as temporary:
        path = Path(temporary) / "domain.hf"
        path.write_text(_tiny_nat() + "definition Nat UseTiny<grade q : TinyNat>(Nat x @ TinyNat(q)) => x;\n",
                        encoding="utf-8")
        for status, output, error in (_source_command(path, "UseTiny"), _elaborate_command(path)):
            ensure(status == 1 and not output and ": unsupported: " in error and "symbolic" in error,
                   f"a sample valuation decided a symbolic grade: {error}")


def _presence_inference() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-presence-inference-") as temporary:
        path = Path(temporary) / "domain.hf"
        source = _BOOL + "definition Nat UseTiny(Nat x @ Seen(true)) => let a @ _ = x in a + a;\n"
        path.write_text(source, encoding="utf-8")
        status, output, error = _source_command(path, "UseTiny", "--infer-grades")
        ensure(status == 0, error)
        inferred = json.loads(output)["inferred_grades"]
        ensure(list(inferred["solution"].values()) == ["true"], f"expected presence inference: {inferred}")
        path.write_text(source.replace("Seen(true)", "Seen(false)"), encoding="utf-8")
        for status, output, error in (_source_command(path, "UseTiny", "--infer-grades"),
                                      _elaborate_command(path, "--infer-grades")):
            ensure(status == 1 and not output and ": grade: " in error, error)


def cases() -> list[Case]:
    return [
        Case("declared natural and presence operations agree with Rocq replay", _check_domain_projections, lane="toolchain"),
        Case("changed domain operations block replay", _incompatible_operations, lane="toolchain"),
        Case("symbolic custom grades require universal evidence", _symbolic_domain, lane="toolchain"),
        Case("Boolean domain aliases infer presence allowances", _presence_inference, lane="toolchain"),
    ]
