# SPDX-License-Identifier: Apache-2.0
"""Independent controls for the parsed bounded lower bound searches."""

from bisect import bisect_left
from dataclasses import asdict, replace
from itertools import combinations_with_replacement

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import lower_bound, parser
from toolchain.hashing import sha256_bytes

_ROOT = TOOLS.parent
_SOURCE = _ROOT / lower_bound.EXAMPLE


def _project_both() -> None:
    source = _SOURCE.read_bytes()
    with parser.cached_build(_ROOT) as compiled:
        for raw in (source, "// π\r\n".encode() + source.replace(b"key)", b"key /* search */)")):
            searches = lower_bound.project(compiled, raw)
            ensure([(search.name, search.element) for search in searches] == [
                ("LowerBoundI64", "i64"), ("LowerBoundUsize", "usize"),
            ], "wrong signed or unsigned declaration")
            for search in searches:
                ensure(search.source_sha256 == sha256_bytes(raw), "projection lost the authored source")
                ensure((search.midpoint, search.advance, search.retreat) ==
                       ("lo + (hi - lo) / 2usize", "mid + 1usize", "mid"), "changed half-open search")
                ensure(lower_bound.diagnose(search) is None, "canonical search refuted by model probes")


def _compare_cuts() -> None:
    with parser.cached_build(_ROOT) as compiled:
        signed, unsigned = lower_bound.project(compiled, _SOURCE.read_bytes())
    for search, domain in [
        (signed, (-(2**63), -1, 0, 2**63 - 1)),
        (unsigned, (0, 1, 2**63, 2**64 - 1)),
    ]:
        for length in range(6):
            for values in combinations_with_replacement(domain, length):
                for key in domain:
                    cut = lower_bound.simulate(search, values, key)
                    ensure(cut == bisect_left(values, key), f"{search.name}: {values}, {key}: wrong cut {cut}")
        with raises(ValueError, msg="accepted unsorted input"):
            lower_bound.simulate(search, (5, 1), 2)
        with raises(ValueError, msg="accepted an out-of-range key"):
            lower_bound.simulate(search, (), domain[-1] + 1)
        with raises(ValueError, msg="accepted an out-of-range value"):
            lower_bound.simulate(search, (domain[0] - 1,), 1)


def _refutations() -> None:
    source = _SOURCE.read_bytes()
    maximum = 2**64 - 1
    controls = {
        "overflow": ("representability", b"lo + hi", b"lo + hi", {"sum": 2 * maximum - 1, "maximum": maximum}),
        "off-by-one": ("loop-invariant-maintenance", b"invariant (forall (usize i) when hi", b"hi = mid - 1usize;",
                       {"mid": 1, "a[mid]": 1, "next_hi": 0, "i": 0, "a[i]": 0}),
        "stall": ("decreases-termination", b"decreases hi - lo", b"lo = mid;",
                  {"mid": 0, "a[mid]": 0, "next_lo": 0, "measure": 1, "next_measure": 1}),
    }
    with parser.cached_build(_ROOT) as compiled:
        for label, (role, clause, operation, observations) in controls.items():
            old, new = lower_bound.MUTATIONS[label]
            changed = source.replace(old, new)
            signed, unsigned = lower_bound.project(compiled, changed)
            for search in (signed, unsigned):
                witness = lower_bound.diagnose(search)
                if witness is None:
                    raise AssertionError(f"missed {label} for {search.name}")
                lower_bound.validate_diagnostic(search, witness)
                payload = asdict(witness)
                ensure(payload["status"] == "Refuted" and witness.role == role and bool(witness.goal)
                       and payload["proof_authority"] is False, f"invalid diagnostic {witness}")
                ensure(observations.items() <= witness.observed.items(), f"wrong counterexample: {witness}")
                if witness.model.values:
                    with raises(ArithmeticError, msg="simulation returned a cut after a refuted transition"):
                        lower_bound.simulate(search, witness.model.values, witness.model.key)
                site, edit = witness.site, witness.operation
                ensure(changed[site.start:site.end].startswith(clause) and changed[edit.start:edit.end] == operation
                       and site.line == changed.count(b"\n", 0, site.start) + 1
                       and changed.index(search.name.encode()) < site.start,
                       f"misattributed {label}: {witness}")
                with raises(ValueError, msg="accepted a different observed result"):
                    lower_bound.validate_diagnostic(search, replace(witness, observed={}))
                with raises(ValueError, msg="accepted a witness outside the active search interval"):
                    lower_bound.validate_diagnostic(search, replace(witness, model=replace(witness.model, hi=0)))
                with raises(ValueError, msg="accepted a different declaration's witness"):
                    lower_bound.validate_diagnostic(unsigned if search is signed else signed, witness)


def _reject_unmodeled_edits() -> None:
    source = _SOURCE.read_bytes()
    changes = (
        (b"module LowerBound;", b"module Other;"),
        (b"in Span<i64>", b"ref Span<i64>"),
        (b"usize key", b"i64 key"),
        (b"reads(a)", b"writes(a)"),
        (b"requires a.CanRead", b"requires true"),
        (b"i <= j < a.Length", b"i < j < a.Length"),
        (b"a[i] <= a[j]", b"a[i] >= a[j]"),
        (b"result <= a.Length", b"result < a.Length"),
        (b"i < result", b"i <= result"),
        (b"key <= a[i]", b"key < a[i]"),
        (b"var lo = 0usize", b"var lo = 1usize"),
        (b"lo < hi", b"lo <= hi"),
        (b"lo <= hi <= a.Length", b"lo < hi <= a.Length"),
        (b"i < lo", b"i <= lo"),
        (b"hi <= i", b"hi < i"),
        (b"decreases hi - lo", b"decreases hi"),
        (b"/ 2usize", b"/ 0usize"),
        (b"a[mid] < key", b"a[mid] <= key"),
        (b"lo = mid + 1usize", b"lo = mid + 2usize"),
        (b"return lo;", b"return hi;"),
        (b"return lo;", b"lo = hi; return lo;"),
    )
    with parser.cached_build(_ROOT) as compiled:
        for old, new in changes:
            variant = source.replace(old, new, 1)
            ensure(variant != source, f"mutation missed {old!r}")
            with raises(ValueError, msg=f"unmodeled edit accepted: {new!r}"):
                lower_bound.project(compiled, variant)
        with raises(ValueError, msg="extra declaration accepted"):
            lower_bound.project(compiled, source + b"private Nat Extra() => 1;")
        with raises(ValueError, msg="two interacting edits classified as an isolated counterexample"):
            lower_bound.project(compiled, source.replace(*lower_bound.MUTATIONS["stall"])
                                .replace(*lower_bound.MUTATIONS["overflow"]))


def cases() -> list[Case]:
    return [
        Case("project signed and unsigned lower bound declarations", _project_both, lane="toolchain"),
        Case("compare both projected cuts with bisect_left at signed and unsigned limits",
             _compare_cuts, lane="toolchain"),
        Case("replay three refuted search obligations for both element types", _refutations, lane="toolchain"),
        Case("reject unrelated changes to search predicates and operations", _reject_unmodeled_edits, lane="toolchain"),
    ]
