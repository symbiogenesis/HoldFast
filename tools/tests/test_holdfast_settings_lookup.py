# SPDX-License-Identifier: Apache-2.0
"""Check the frozen [settings table](../../examples/math-packages/settings/v1/lookup.toml) across two sort networks."""

import re
import shutil
import tomllib
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import assurance_presets, packages, parser, rocq_cache, solver_ledger, sync_lowering
from toolchain.ast import HoldFastError

_ROOT = TOOLS.parent
_WORKSPACE = _ROOT / "examples/math-packages"
_PROVIDER = Path("sequences/v1")
_CALLER = Path("settings/v1")
_SORT = _PROVIDER / "PairedSort.hf"
_SEARCH = _PROVIDER / "Search.hf"
INDEPENDENT_CASES = True


def _other_network(source: bytes) -> bytes:
    first = b"        CompareAdjacent(ref keys, ref payloads, 0usize);\n"
    last = first.replace(b"0usize", b"1usize")
    prefix, middle, suffix = source.split(first)
    ensure(middle.endswith(last), "the reviewed three-comparison network changed")
    two_rows = middle.removesuffix(last).replace(
        b"            return true;", b"    " + first + b"            return true;",
    )
    return prefix + two_rows + last + first + last + suffix


def _workspace(directory: str) -> Path:
    workspace = Path(directory) / "packages"
    for package in ("common", "sequences", "settings"):
        shutil.copytree(_WORKSPACE / package, workspace / package)
    return workspace


def _locked() -> None:
    with TemporaryDirectory() as directory:
        workspace = _workspace(directory)
        lock = Path(directory) / "settings.lock"
        sort = workspace / _SORT
        fixed = (workspace / _CALLER / "Lookup.hf").read_bytes()
        policy = assurance_presets.parse_policy({"preset": "safe"})
        for revision in ("left", "right"):
            if revision == "right":
                sort.write_bytes(_other_network(sort.read_bytes()))
                with raises(ValueError, msg="stale provider accepted") as stale:
                    packages.checked_modules(_ROOT, workspace, lock)
                ensure("stale package lock" in str(stale.exception), str(stale.exception))
            packages.lock_package(_ROOT, workspace, "settings", "v1", lock)
            report = assurance_presets.evaluate_package_assurance(
                _ROOT, workspace, lock, policy, replay=True, use_replay_cache=False,
            )
            ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True,
                   f"kernel replay for {revision}: {report.violations}")
            ensure(not report.coverage["assumptions"], "settings lookup added assumptions")
            proofs = {c.declaration for c in report.claims if c.establishing_outcome == "kernel-proof"}
            required = {"Prepare", "Sort", "LowerBound", "BinarySearch", "SliceIndex", "SliceLength",
                        "FirstMatch", "Gap", "PastEnd", "Locate"}
            ensure(required <= proofs, f"missing proofs: {required - proofs}")
            ensure((workspace / _CALLER / "Lookup.hf").read_bytes() == fixed, "caller changed")


def _refusals() -> None:
    with TemporaryDirectory() as directory:
        workspace = _workspace(directory)
        lock = Path(directory) / "settings.lock"
        search = workspace / _SEARCH
        source = search.read_bytes()
        prefix = b"    ensures (forall (usize i) when 0usize <= i < result => keys[i] < key)\n"
        for old, new, owner in (
            (prefix, b"", "Settings.Lookup"),
            (b"keys[mid] < key", b"keys[mid] <= key", "Sequences.Search"),
            (b"hi = mid;", b"hi = mid - 1usize;", "Sequences.Search"),
            (b"lo = mid + 1usize;", b"lo = mid;", "Sequences.Search"),
        ):
            ensure(source.count(old) == 1, f"mutation missed {old!r}")
            search.write_bytes(source.replace(old, new))
            packages.lock_package(_ROOT, workspace, "settings", "v1", lock)
            with raises(HoldFastError) as failure:
                packages.checked_modules(_ROOT, workspace, lock, linked_proofs=True)
            error = failure.exception
            ensure(error.kind == "type" and owner in error.message, f"wrong refusal for {new!r}: {error}")
            if old == prefix:
                client = (workspace / _CALLER / "Lookup.hf").read_bytes().splitlines()
                ensure(b"i < result => keys[i] < query" in client[error.line - 1], "wrong client claim")


def _standalone() -> None:
    with TemporaryDirectory() as directory:
        lock = Path(directory) / "settings.lock"
        packages.lock_package(_ROOT, _WORKSPACE, "settings", "v1", lock)
        _, _, modules = packages.checked_modules(_ROOT, _WORKSPACE, lock)
        source = modules["Settings.Lookup"].gallina
        module, = re.findall(r"^Module (HoldFastPackage_\w+)\.$", source, re.MULTILINE)
        exports = solver_ledger.math_exports(source)
        names = [name for name in exports if "_FirstMatch_ensures_" in name or "_Prepare_restores_" in name]
        ensure(len(names) == 13, f"expected three first-match and ten descriptor proofs: {names}")
        audit = "\n".join(f"Print Assumptions {module}.{name}." for name in names)
        rocq_cache.replay_gallina("Settings", source, audit, expected_reports=len(names), audit_module=module)


def _array(rows: list[list[int]]) -> str:
    backing = [115, 171, 171, 171, 116, 223, 223, 223, 117]
    for i, (key, value) in enumerate(rows):
        backing[i + 1] = key
        backing[i + 5] = value
    return "(unsigned char[]){" + ", ".join(map(str, backing)) + "}"


def _driver() -> str:
    driver = (TOOLS / "tests/fixtures/settings_lookup.c").read_text(encoding="utf-8")
    cases = tomllib.loads((_WORKSPACE / _CALLER / "lookup.toml").read_text(encoding="utf-8"))
    calls = []
    for table in cases["table"]:
        rows, ordered = table["rows"], table["ordered"]
        ensure(len(rows) == len(ordered) <= 3, "invalid settings extent")
        for query, cut, value in table["queries"]:
            calls.append(f"    {{ int status = settings({len(rows)}, {_array(rows)}, {_array(ordered)}, "
                         f"{query}, {cut}, {value}); if (status) return status; }}")
    ensure(len(calls) == 17 and driver.count("/* FROZEN_CASES */") == 1, "frozen observations lost")
    return driver.replace("/* FROZEN_CASES */", "\n".join(calls))


def _check_scratch(code: str, expected: dict[str, int]) -> None:
    """Check fixed local counts and the nonrecursive calls between emitted helpers."""
    functions = code.rsplit("#endif /* HOLDFAST_SYNC_EXTRA_HELPERS_H */", 1)[-1]
    bodies = re.findall(r"^static inline [\w ]+ (\w+)\([^;\n]*\) \{\n(.*?)^\}", functions, re.MULTILINE | re.DOTALL)
    ensure({name for name, _ in bodies} == set(expected), "unexpected set of emitted bodies")
    allowed = {"holdfast_span_slice", "holdfast_span_read", "holdfast_span_write", "if", "for", "while"}
    for name, body in bodies:
        locals_block = body.split("    (void)backing;")[0].splitlines()
        ensure(len(locals_block) == expected[name] and all(
            re.fullmatch(r"    (unsigned long|unsigned char|int|struct holdfast_span_byte) \w+;", line)
            for line in locals_block
        ), f"unexpected scratch in {name}: {locals_block}")
        calls = set(re.findall(r"\b(\w+)\s*\(", body)) - {"return"}
        ensure(calls <= allowed and "[" not in body, f"unbounded scratch or unreviewed call in {name}: {calls}")
        allowed.add(name)


def _native() -> None:
    driver = _driver()
    with parser.cached_build(_ROOT) as compiled:
        def lower(source: bytes) -> sync_lowering.LoweredModule:
            return sync_lowering.lower_module(source, parser.parse_source(compiled, source, surface=True))

        search = lower((_WORKSPACE / _SEARCH).read_bytes())
        sort = (_WORKSPACE / _SORT).read_bytes()
        networks = (lower(sort), lower(_other_network(sort)))

    _check_scratch(search.c_source, {"LowerBound": 5, "BinarySearch": 3, "Find": 3, "Any": 1, "All": 3})
    for network in networks:
        _check_scratch(network.c_source, {"SwapPairs": 4, "CompareAdjacent": 3, "Sort": 9})
        # Count invocations at the read and compare sites, independent of compiler inlining.
        read = "return backing[s->cursor + idx];"
        compare = "holdfast_span_slice(&keyPair, keys, start, 2UL);"
        ensure(search.c_source.count(read) == network.c_source.count(compare) == 1, "lost count sites")
        code = ("static unsigned long reads, comparisons;\n"
                + search.c_source.replace(read, "++reads; " + read) + "\n"
                + network.c_source.replace(compare, "++comparisons; " + compare))
        result = sync_lowering.verify_lowered_c(replace(search, c_source=code), driver)
        ensure(result["stdout"] == "settings and 66048 search probes passed\n", str(result["stdout"]))

        _mutants(search, code, driver)


def _mutants(search: sync_lowering.LoweredModule, code: str, driver: str) -> None:
    for old, new, status in (
        ("return cut;", "while (cut + 1 < keys->length && backing[keys->cursor + cut + 1] == key) { ++cut; } return cut;", 3),
        ("(hf_tmp_0) > (holdfast_span_read", "(hf_tmp_0) >= (holdfast_span_read", 12),
    ):
        ensure(code.count(old) == 1, f"missing fault site {old}")
        with raises(RuntimeError) as fault:
            sync_lowering.verify_lowered_c(replace(search, c_source=code.replace(old, new)), driver)
        ensure(f"C11 execution exited {status} at -O0" in str(fault.exception), str(fault.exception))


def cases() -> list[Case]:
    return [
        Case("standalone settings export retains both opaque loans and byte search", _standalone, lane="toolchain"),
        Case("locked duplicate and gap proofs across a private sort change", _locked, lane="toolchain"),
        Case("withdraw first index after losing the strict prefix and reject bad cuts", _refusals, lane="toolchain"),
        Case("stable records, traversal stops and logarithmic native lookup", _native, lane="toolchain"),
    ]
