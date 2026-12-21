# SPDX-License-Identifier: Apache-2.0
"""Polymorphic simulation across a locked module boundary."""

from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import assurance_presets, elaborate, packages, parser
from toolchain.ast import HoldFastError
from toolchain.elaborate import _Elaborator, _SurfaceSyntaxDecoder
from toolchain.elaborate_types import _BOOL, _NAT, _PROP, _SORT, _app, _apps, _constant, _term

ROOT = TOOLS.parent
WORKSPACE = ROOT / "examples/math-packages"


def _domains() -> None:
    elab = _Elaborator(_SurfaceSyntaxDecoder(b"module Domains;"))
    type_var = elab.fresh(_SORT)
    x = elab.fresh(type_var)
    original = elab.types.copy()
    # Both specializations share the binder but their domains differ.
    for domain in (_BOOL, _NAT):
        eq = _apps(_constant("Eq"), domain, x, x)
        lam = _term("lam", domain, eq, value=x.value)
        ensure(elab.infer(lam).args == (domain, _PROP), "specialized function type changed")
        ensure(elab.infer(_term("pi", domain, eq, value=x.value)) == _PROP, "invalid quantified type")
        ensure(elab.infer(_term("ex", domain, lam)) == _PROP, "invalid existential witness type")
    invalid = _term("lam", _BOOL, _app(_constant("Succ"), x), value=x.value)
    with raises(HoldFastError):
        elab.infer(invalid)
    ensure(elab.types == original, "a successful or failed specialization changed the formal parameter")


def _clients() -> None:
    library = (WORKSPACE / "simulation/v1/Simulation.hf").read_bytes()
    cursor = (WORKSPACE / "cursor/v1/Offset.hf").read_bytes()
    with parser.cached_build(ROOT) as compiled:
        def check(provider: bytes, client: bytes) -> None:
            elaborate.elaborate_package([(data, parser.parse_source(compiled, data, surface=True))
                                         for data in (provider, client)])

        check(library, cursor)
        check(library, cursor.replace(b"import Math.Simulation;", b"import Math.Simulation as Sim;")
              .replace(b"Simulation.", b"Sim."))
        for old, new in (
            (b"cursor.Offset + 1", b"cursor.Offset + 2"),
            (b"Preserve<Nat, Cursor>", b"Preserve<Cursor, Nat>"),
            (b"Preserve<Nat, Cursor>", b"Preserve<Nat>"),
            (b"base + offset, Cursor(base, offset), count", b"base + offset, Cursor(base, offset + 1), count"),
        ):
            ensure(old in cursor, str(old))
            with raises(HoldFastError, msg=f"accepted {new!r}") as failure:
                check(library, cursor.replace(old, new))
            ensure(failure.exception.kind == "type", str(failure.exception))
        with raises(HoldFastError) as failure:
            check(library.replace(b"public theorem", b"private theorem"), cursor)
        ensure("private declaration" in failure.exception.message, str(failure.exception))
        shadowed = cursor.replace(b"Agreement(Nat base", b"Agreement(Nat Simulation, Nat base")
        with raises(HoldFastError) as failure:
            check(library, shadowed)
        ensure(failure.exception.kind in {"name", "type", "unsupported"}, str(failure.exception))


def _locked() -> None:
    with TemporaryDirectory() as directory:
        lock = Path(directory) / "cursor.lock"
        packages.lock_package(ROOT, WORKSPACE, "cursor", "v1", lock)
        report = assurance_presets.evaluate_package_assurance(
            ROOT, WORKSPACE, lock, assurance_presets.parse_policy({"preset": "safe"}),
            replay=True, use_replay_cache=False,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"simulation replay failed: {report.violations}")
        checked = {(claim.module, claim.declaration) for claim in report.claims
                   if claim.establishing_outcome == "kernel-proof"}
        ensure(checked == {("Math.Simulation", "Preserve"), ("Cursor.Offset", "Agreement")}, str(checked))


def cases() -> list[Case]:
    return [
        Case("specialized binder types are scoped even after failure", _domains),
        Case("qualified generic calls and simulation refusals", _clients, lane="toolchain"),
        Case("locked simulation theorem and concrete cursor", _locked, lane="toolchain"),
    ]
