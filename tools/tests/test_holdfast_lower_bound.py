# SPDX-License-Identifier: Apache-2.0
"""Independent controls for the parsed bounded lower bound searches."""

import re
from bisect import bisect_left
from dataclasses import asdict, replace
from itertools import combinations_with_replacement

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, lower_bound, parser, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError
from toolchain.hashing import sha256_bytes

_ROOT = TOOLS.parent
_SOURCE = _ROOT / lower_bound.SOURCE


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
                       {"mid": 1, "keys[mid]": 1, "next_hi": 0, "i": 0, "keys[i]": 0}),
        "stall": ("decreases-termination", b"decreases hi - lo", b"lo = mid;",
                  {"mid": 0, "keys[mid]": 0, "next_lo": 0, "measure": 1, "next_measure": 1}),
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
        (b"module Sequences.WordSearch;", b"module Other;"),
        (b"in Span<i64>", b"ref Span<i64>"),
        (b"usize key", b"i64 key"),
        (b"reads(keys)", b"writes(keys)"),
        (b"requires keys.CanRead", b"requires true"),
        (b"i <= j < keys.Length", b"i < j < keys.Length"),
        (b"keys[i] <= keys[j]", b"keys[i] >= keys[j]"),
        (b"result <= keys.Length", b"result < keys.Length"),
        (b"i < result", b"i <= result"),
        (b"key <= keys[i]", b"key < keys[i]"),
        (b"var lo = 0usize", b"var lo = 1usize"),
        (b"lo < hi", b"lo <= hi"),
        (b"lo <= hi <= keys.Length", b"lo < hi <= keys.Length"),
        (b"i < lo", b"i <= lo"),
        (b"hi <= i", b"hi < i"),
        (b"decreases hi - lo", b"decreases hi"),
        (b"/ 2usize", b"/ 0usize"),
        (b"keys[mid] < key", b"keys[mid] <= key"),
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


def _ordinary() -> None:
    source = _SOURCE.read_bytes()
    with parser.cached_build(_ROOT) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        try:
            checked = elaborate.elaborate(source, parsed, require_word_proofs=True)
        except HoldFastError as err:
            raise AssertionError(f"{err.line}:{err.column}: {err.message}") from err
    module = elaborate.gallina_module_name(checked.module)
    names = solver_ledger.math_exports(checked.gallina)
    words = solver_ledger.word_exports(checked.gallina)
    ensure(sum("_ensures_" in name for name in names) == 6, str(names))
    ensure(not solver_ledger.ledger(checked.gallina), "the fold must be solver-free")
    for expression in (b"hi - lo", b"(hi - lo) / 2usize", b"lo + (hi - lo) / 2usize", b"mid + 1usize"):
        start = source.find(expression)
        while start >= 0:
            ensure(any(name.startswith(f"holdfast_word_{start}_{start + len(expression)}_") for name in words),
                   f"missing operation {expression!r} at {start} in {words}")
            start = source.find(expression, start + 1)
    audit = [f"{module}.{name}" for name in names + words]
    audit.extend(f"{module}.HoldFastSearch.{name}" for name in ("back_edge", "progress", "correct"))
    units = [("WordSearchPrelude.v", (checked.gallina + f"\nExport {module}.\n").encode())]
    units.extend((name, (TOOLS / "rocq" / name).read_bytes()) for name in ("lower_bound.v", "lower_bound_words.v"))
    audit.extend(f"LowerBoundWords.{name}" for name in (
        "index_value", "value_index", "word_step", "simulation", "represented_search", "i64_cut", "usize_cut", "fold_agrees",
    ))
    bridge = ["From Stdlib Require Import ZArith.", "Require Import WordSearchPrelude lower_bound lower_bound_words."]
    for element, tag, decode in (("i64", 8, "signed"), ("usize", 4, "unsigned")):
        function, = (name for name in names if name.endswith("_LowerBound" + element.capitalize()))
        bridge.append(rf"""
Theorem match_{element} (a : holdfast_WordSpan (holdfast_int {tag})) key :
  holdfast_WordSpan_CanRead _ a = true -> HoldFastSearch.sorted {tag} a ->
  let len := holdfast_WordSpan_Length _ a in let read := holdfast_WordSpan_Read _ a in
  LowerBoundWords.word_search {tag} read key 64 holdfast_usize_zero len = Some ({function} a key) /\
  LowerBound.search LowerBound.binary 64
    (fun i => HoldFastWordReplay.{decode} {tag} (read (LowerBoundWords.index i)))
    (LowerBoundWords.value len) (HoldFastWordReplay.{decode} {tag} key) 0%Z (LowerBoundWords.value len)
    = Some (LowerBoundWords.value ({function} a key)).
Proof. exact (LowerBoundWords.fold_agrees _ _ LowerBoundWords.{element}_cut a key). Qed.

Theorem empty_{element} (key : holdfast_int {tag}) :
  let empty : holdfast_WordSpan (holdfast_int {tag}) :=
    (holdfast_mk_span _ holdfast_usize_zero holdfast_usize_zero true true false holdfast_bs_empty, fun _ => key) in
  holdfast_WordSpan_CanRead _ empty = true /\ HoldFastSearch.sorted {tag} empty /\
  {function} empty key = holdfast_usize_zero.
Proof.
  intro empty. split; [reflexivity |]. split; [|reflexivity].
  intros i j _. exact (holdfast_int_le_refl _ key).
Qed.
""")
        audit.extend((f"match_{element}", f"empty_{element}"))
    units.append(("SearchClient.v", "\n".join(bridge).encode()))
    rocq_cache.verify_gallina_units(units, audit_imports=["WordSearchPrelude", "lower_bound_words", "SearchClient"],
                                    theorem_refs=audit, module_name=module)


def _ordinary_controls() -> None:
    source = _SOURCE.read_bytes()
    with parser.cached_build(_ROOT) as compiled:
        for element in (b"i64", b"usize"):
            body = source.split(b"public usize ")[1 if element == b"i64" else 2]
            renamed = body.replace(b"LowerBound", b"Partition").replace(b"mid", b"center")
            candidate = b"module Independent;\npublic usize " + re.sub(rb"\bkey\b", b"needle", renamed)
            checked = elaborate.elaborate(candidate, parser.parse_source(compiled, candidate, surface=True))
            ensure(not solver_ledger.ledger(checked.gallina), "renaming lost the fold proof")
            for before, after, reason in (
                (b"lo + (hi - lo) / 2usize", b"(lo + hi) / 2usize", "addition"),
                (b"hi = center;", b"hi = center - 1usize;", "subtraction"),
                (b"lo = center + 1usize;", b"lo = center;", "assertion"),
                (b"hi = center;", b"hi = lo;", "assertion"),
                (b"keys[center] < needle", b"keys[center] <= needle", "assertion"),
                (b"requires keys.CanRead", b"", "Span.CanRead"),
                (b"requires (forall (usize i, usize j) when i <= j < keys.Length => keys[i] <= keys[j])", b"", "assertion"),
                (b"keys[i] <= keys[j]", b"keys[j] <= keys[i]", "assertion"),
                (b"decreases hi - lo", b"decreases hi", "assertion"),
                (b"i < lo => keys[i] < needle", b"i < lo => needle < keys[i]", "assertion"),
                (b"hi <= i < keys.Length => needle <= keys[i]", b"hi <= i < keys.Length => needle < keys[i]", "assertion"),
                (b"result <= i < keys.Length => needle <= keys[i]", b"result <= i < keys.Length => needle < keys[i]", "assertion"),
            ):
                invalid = candidate.replace(before, after)
                ensure(invalid != candidate, f"mutation missed {before!r}")
                tree = parser.parse_source(compiled, invalid, surface=True)
                with raises(HoldFastError, msg=f"accepted {after!r}") as failure:
                    elaborate.elaborate(invalid, tree)
                ensure(reason in failure.exception.message, f"{after!r}: {failure.exception.message}")


def cases() -> list[Case]:
    return [
        Case("replay both ordinary lower bound loops", _ordinary, lane="toolchain"),
        Case("renamed loops and changed arithmetic, partitions and steps", _ordinary_controls, lane="toolchain"),
        Case("project signed and unsigned lower bound declarations", _project_both, lane="toolchain"),
        Case("compare both projected cuts with bisect_left at signed and unsigned limits",
             _compare_cuts, lane="toolchain"),
        Case("replay three refuted search obligations for both element types", _refutations, lane="toolchain"),
        Case("reject unrelated changes to search predicates and operations", _reject_unmodeled_edits, lane="toolchain"),
    ]
