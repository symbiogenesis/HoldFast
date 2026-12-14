# SPDX-License-Identifier: Apache-2.0
"""Scoped existential proofs and a locked client of the divisibility laws."""

from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import assurance_presets, elaborate, elaboration_check, packages, parser
from toolchain.ast import HoldFastError

ROOT = TOOLS.parent
WORKSPACE = ROOT / "examples" / "math-packages"
SOURCE = b"""module Witnesses;
public lemma Singleton(Nat x)
    ensures exists (Nat n, Vec<Nat, n> xs) when n > 0 => xs == xs
proof by witness((1, VCons(x, VNil<Nat>())));
public lemma Pair(Nat n)
    ensures exists ((Nat, Nat) pair) => pair.Item1 == n
proof by witness((n, 0));
public lemma UsePair(Nat n)
    ensures exists (Nat k) => k == n
proof {
    let (p, h) = Pair(n);
    assert p.Item1 == n by h;
    assert exists (Nat k) => k == n by witness(p.Item1);
}
public lemma Small(Nat n)
    requires n < 10
    ensures exists (Nat k) when k < 10 => k == n
proof by witness(n);
public Nat Check(Nat n) requires n < 10 {
    assert n < 11 by {
        let (k, _) = Small(n);
        assert k < 10;
        assert k == n;
        assert n < 11;
    }
    return n;
}
public lemma Recover(Nat n)
    requires exists (Nat x) when x < 10 => n == x
    ensures n < 10
proof {
    let (m, _) = (exists (Nat y) when y < 10 => n == y);
    assert n < 10;
}
"""


def _witnesses() -> None:
    with TemporaryDirectory() as directory:
        path = Path(directory) / "witnesses.hf"
        path.write_bytes(SOURCE)
        receipt = elaboration_check.check_arithmetic(ROOT, path)
        ensure(receipt["status"] == "kernel-checked", "witness scopes failed kernel replay")


def _refusals() -> None:
    with parser.cached_build(ROOT) as compiled:
        def check(source: bytes) -> str:
            return elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina

        ensure("@Corelib.Init.Logic.ex_ind" in check(SOURCE), "expected a constructive elimination term")
        for old, new in (
            (b"witness((1, VCons", b"witness((2, VCons"),
            (b"witness((n, 0))", b"witness((0, n))"),
            (b"VNil<Nat>())))", b"VNil<Nat>()), 3))"),
            (b"let (p, h)", b"let (p, p)"),
            (b"let (p, h)", b"let (p, q, h)"),
            (b"let (p, h)", b"let (n, h)"),
            (b"let (p, h) = Pair(n);", b"let (p, h) = Pair(n + 1);"),
            (b"Small(n);", b"Small(n + 1);"),
            (b"return n;", b"return k;"),
            (b"return n;", b"let (item, _) = Small(n); return item;"),
            (b"y < 10", b"y < 9"),
            (b"requires exists (Nat x) when x < 10 => n == x", b""),
            (b"assert n < 10;", b"assert m == 0; assert n < 10;"),
        ):
            changed = SOURCE.replace(old, new)
            syntax = parser.parse_source(compiled, changed, surface=True)
            with raises(HoldFastError, msg=f"accepted {new!r}") as failure:
                elaborate.elaborate(changed, syntax)
            ensure(failure.exception.kind in {"name", "type"}, str(failure.exception))


def _replay_packages() -> None:
    with TemporaryDirectory() as directory:
        lock = Path(directory) / "packing.lock"
        packages.lock_package(ROOT, WORKSPACE, "packing", "v1", lock)
        _, _, modules = packages.checked_modules(ROOT, WORKSPACE, lock, linked_proofs=True)
        client = modules["Packing.Batches"]
        ensure(client.proof_unit is not None and client.proof_unit.dependencies == ("Math.Divisibility",),
               "the client lost its imported proof unit")
        ensure(client.gallina.count("@Corelib.Init.Logic.ex_ind") == 3 and "_Division" in client.gallina
               and "_Add" in client.gallina, "missing imported theorem or existential elimination")
        report = assurance_presets.evaluate_package_assurance(
            ROOT, WORKSPACE, lock, assurance_presets.parse_policy({"preset": "safe"}),
            replay=True, use_replay_cache=False,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"linked proof replay failed: {report.violations}")
        checked = {claim.declaration for claim in report.claims if claim.establishing_outcome == "kernel-proof"}
        expected = {"Reflexive", "Add", "Transitive", "Division", "ExtraBoxes", "DoubleOrder"}
        ensure(expected <= checked, f"missing kernel proofs: {sorted(expected - checked)}")


def cases() -> list[Case]:
    return [
        Case("dependent, paired and local witness replay", _witnesses, lane="toolchain"),
        Case("wrong and escaping witnesses, missing guards and unproved existentials", _refusals, lane="toolchain"),
        Case("linked divisibility and packing proofs", _replay_packages, lane="toolchain"),
    ]
