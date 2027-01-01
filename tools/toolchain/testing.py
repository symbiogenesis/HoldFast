# SPDX-License-Identifier: Apache-2.0
"""Run [HoldFast suites](../../docs/tooling/testing.md) with distinct evidence for each check."""

from __future__ import annotations

import re
import subprocess
import time
import tomllib
from contextlib import nullcontext
from dataclasses import dataclass, field
from pathlib import Path
from typing import cast

from filelock import Timeout

from toolchain import (
    HoldFastError,
    package_cases,
    package_selection,
    parser,
    rocq_cache,
    sync_lowering,
)
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest
from toolchain.package_cases import Case, CheckedCase
from toolchain.source_file import SourceFile, ensure_unchanged
lazy from toolchain import contract_audit, suite_mutation, suite_properties

type Record = dict[str, object]
RUNTIME = {"unit", "property", "integration"}
PACKAGE = {"native": "integration", "replay": "proof", "reject": "reject"}
FAILURES = (OSError, RuntimeError, TypeError, ValueError, Timeout, subprocess.SubprocessError)


@dataclass(frozen=True)
class Options:
    names: tuple[str, ...] = ()
    kinds: tuple[str, ...] = ()
    include_all: bool = False
    list_only: bool = False
    fail_fast: bool = False
    seed: int | None = None
    replay: list[int | bool] | None = None
    save_baseline: Path | None = None
    affected: Path | None = None


@dataclass(frozen=True)
class Entry:
    case: Case
    kind: str
    settings: str = ""
    predicate: suite_properties.Property | None = None
    mutation: suite_mutation.Mutation | None = None
    tests: tuple[str, ...] = ()

    def summary(self) -> Record:
        row = self.case.summary()
        row["kind"] = self.kind
        if self.tests:
            row["tests"] = list(self.tests)
        return row


type Suite = dict[str, Entry]


def _entry(directory: Path, name: str, row: Record) -> Entry:
    kind = row.get("kind")
    if not isinstance(kind, str):
        raise TypeError("expected a case kind")
    if kind in {"integration", "proof", *PACKAGE}:
        legacy = {"integration": "native", "proof": "replay"}.get(kind, kind)
        return Entry(package_cases.load_case(directory, {**row, "kind": legacy}), PACKAGE[legacy])
    if kind not in {"unit", "property", "mutation"}:
        raise ValueError(f"unknown case kind {kind!r}")
    source = package_cases._path(directory, row.get("source"), "source")
    case = Case(name, "native" if kind in RUNTIME else "replay", source, None, None, None, None)
    fields = {k: v for k, v in row.items() if k not in {"name", "source", "kind"}}
    if kind == "mutation":
        tests = fields.pop("tests", None)
        if tests is not None and (not isinstance(tests, list) or not tests
                                  or any(not isinstance(t, str) for t in tests) or len(set(tests)) != len(tests)):
            raise ValueError("tests must be a nonempty array of distinct case names")
        return Entry(case, kind, mutation=suite_mutation.parse(fields), tests=tuple(tests or ()))
    return Entry(case, kind, settings=json_digest(row), predicate=suite_properties.parse(kind, fields))


def _load(manifest: SourceFile) -> Suite:
    data = tomllib.loads(manifest.data.decode("utf-8"))
    if data.get("schema") == 1:
        return {c.name: Entry(c, PACKAGE[c.kind]) for c in package_cases._load_cases(manifest)}
    rows = data.get("case")
    if (set(data) != {"schema", "case"} or type(data["schema"]) is not int or data["schema"] != 2
            or not isinstance(rows, list) or not 1 <= len(rows) <= 64):
        raise ValueError("expected a schema-1 or schema-2 manifest with 1 to 64 cases")
    entries: Suite = {}
    for row in rows:
        if not isinstance(row, dict):
            raise TypeError("expected [[case]] tables")
        name = row.get("name")
        if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_-]+", name) or name in entries:
            raise ValueError(f"invalid or duplicate case name {name!r}")
        try:
            entries[name] = _entry(manifest.path.parent, name, row)
        except (OSError, TypeError, ValueError) as exc:
            raise ValueError(f"case {name!r}: {exc}") from exc
    for entry in entries.values():
        if entry.mutation is not None:
            _observers(entries, entry)
    return entries


def _observers(entries: Suite, entry: Entry) -> list[Entry]:
    available = {name: other for name, other in entries.items()
                 if other.kind in RUNTIME and other.case.source == entry.case.source}
    if missing := set(entry.tests) - available.keys():
        raise ValueError(f"{entry.case.name}: expected executable tests of the same source: {sorted(missing)}")
    tests = [available[name] for name in entry.tests] if entry.tests else list(available.values())
    if entry.mutation is not None and any(test.kind == "property" and test.predicate is not None
                                          and test.predicate.function == entry.mutation.function for test in tests):
        raise ValueError("cannot change a property used to judge the mutation")
    return tests


def _discover(source: SourceFile, compiled: parser.Build) -> Suite:
    tree = parser.parse_source(compiled, source.data, surface=True)
    ast = parser._object(tree["ast"], "file")
    entries: Suite = {}
    for item in cast("list[parser.Json]", ast["declarations"]):
        decl = parser._object(item, "declaration")
        if decl["kind"] != "function" or "public" not in cast("list[parser.Json]", decl["modifiers"]):
            continue
        name = str(parser._object(decl["name"], "name")["text"])
        if not name.startswith(("Test", "Property")):
            continue
        if name in entries or len(entries) >= 64:
            raise ValueError("expected at most 64 uniquely named test functions")
        kind = "unit" if name.startswith("Test") else "property"
        entries[name] = _entry(source.path.parent, name, {"kind": kind, "source": source.path.name,
                                                          "name": name, "function": name})
    return entries


def _select(entries: Suite, options: Options) -> list[Entry]:
    if options.include_all and options.kinds:
        raise ValueError("--all cannot be combined with kind filters")
    if sum(x is not None for x in (options.seed, options.replay, options.affected, options.save_baseline)) > 1:
        raise ValueError("seed, replay and baseline options are mutually exclusive")
    if ((options.affected is not None or options.save_baseline is not None)
            and (options.kinds or options.names or options.include_all or (options.save_baseline and options.list_only))):
        raise ValueError("baseline selection requires the complete default suite and saving requires execution")
    if missing := set(options.names) - entries.keys():
        raise ValueError(f"unknown cases: {sorted(missing)}")
    allowed = set(options.kinds) or {entry.kind for entry in entries.values()}
    if not options.kinds and not options.include_all and not options.names:
        allowed.discard("mutation")
    selected = [entry for name, entry in entries.items()
                if entry.kind in allowed and (not options.names or name in options.names)]
    kinds = {entry.kind for entry in selected}
    if not entries:
        raise ValueError("no public Test or Property functions found in the source")
    if absent := set(options.kinds) - kinds:
        raise ValueError(f"no matching cases for kinds {sorted(absent)}")
    if excluded := set(options.names) - {e.case.name for e in selected}:
        raise ValueError(f"kind filters exclude requested cases {sorted(excluded)}")
    if not selected:
        raise ValueError("only mutations found, select them with --mutation or --all")
    if options.seed is not None:
        generated = "property" in kinds or any(
            test.kind == "property" for e in selected if e.mutation for test in _observers(entries, e)
        )
        if not generated or not 0 <= options.seed < 2**64:
            raise ValueError("--seed needs a property and an unsigned 64-bit seed")
    if options.replay is not None and (len(selected) != 1 or kinds != {"property"}):
        raise ValueError("--replay requires exactly one property, select it with --case")
    return selected


@dataclass
class _Execution:
    root: Path
    compiled: parser.Build
    entries: Suite
    options: Options
    builds: dict[Path, CheckedCase] = field(default_factory=dict)
    files: dict[Path, SourceFile] = field(default_factory=dict)

    def freeze(self, selected: list[Entry]) -> None:
        for entry in selected:
            case = entry.case
            for path in (case.source, case.harness, *case.providers):
                if path is not None and path not in self.files:
                    self.files[path] = package_cases._read_input(path)
            if entry.mutation is not None:
                self.freeze(_observers(self.entries, entry))

    def _observe(self, entry: Entry, build: CheckedCase) -> Record:
        if entry.predicate is None:
            return package_cases.run_native(entry.case, build)
        return suite_properties.run(entry.predicate, build,
                                    seed=self.options.seed if entry.kind == "property" else None,
                                    replay=self.options.replay)

    def _mutate(self, entry: Entry, build: CheckedCase, spec: suite_mutation.Mutation) -> Record:
        observers = _observers(self.entries, entry)
        statements = {
            proof.case.name: package_cases._review_claims(proof.case, build)
            for proof in self.entries.values()
            if proof.kind == "proof" and proof.case.source == entry.case.source and proof.case.required_claims
        }
        checks: dict[str, list[Record]] = {}

        def observe(candidate: CheckedCase) -> str | None:
            results = checks.setdefault(sha256_bytes(candidate.inputs), [])
            for test in observers:
                try:
                    with sync_lowering.mutation_build.set(candidate is not build):
                        outcome = self._observe(test, candidate)
                except package_cases.ObservationFailure as exc:
                    outcome = {"passed": False, "detail": str(exc)}
                results.append({"name": test.case.name, "kind": test.kind, "passed": outcome.get("passed", True),
                                **{k: outcome[k] for k in ("detail", "counterexample", "inputs_sha256",
                                                           "harness_sha256", "seed") if k in outcome}})
                if outcome.get("passed") is False:
                    return f"{test.case.name}: {outcome['detail']}"
            return None

        report = suite_mutation.run(spec, self.root, self.compiled, build, observe)
        report["runtime_checks"] = checks
        report["baseline_claims"] = statements
        return report

    def execute(self, entry: Entry) -> Record:
        case = entry.case
        if case.source is None or entry.kind == "reject":
            result = package_cases._run_case(self.root, self.compiled, case)
        else:
            path = case.source
            if path not in self.builds:
                self.builds[path] = CheckedCase.check(self.root, self.compiled, case, self.files[path].data, trace=True)
            build = self.builds[path]
            if entry.mutation is not None:
                result = self._mutate(entry, build, entry.mutation)
            elif entry.kind in RUNTIME:
                result = self._observe(entry, build)
            else:
                result = package_cases._run_case(self.root, self.compiled, case, prepared=build)
            result["source_sha256"] = sha256_bytes(build.inputs)
        if entry.kind == "proof" and result.get("kernel_assumptions") != []:
            raise ValueError(f"unresolved kernel assumptions: {result.get('kernel_assumptions')}")
        return result


def _failure(exc: Exception) -> Record:
    detail = str(exc)
    if isinstance(exc, HoldFastError):
        detail = f"{exc.line}:{exc.column}: {exc.kind}: {exc.message}"
    return {"status": "failed", "passed": False, "detail": detail, "error": type(exc).__name__}


def _attempt(execution: _Execution, entry: Entry) -> Record:
    start = time.perf_counter_ns()
    try:
        evidence = execution.execute(entry)
        evidence.setdefault("passed", True)
        evidence["status"] = "passed" if evidence["passed"] else "failed"
    except (HoldFastError, *FAILURES) as exc:
        evidence = _failure(exc)
    return {**entry.summary(), **evidence, "elapsed_ns": time.perf_counter_ns() - start}


def _plan(
    execution: _Execution, source: SourceFile, selected: list[Entry], report: Record,
) -> tuple[package_selection._Watch, package_selection.Snapshot, dict[str, str]]:
    options = execution.options
    cases = tuple(item.case for item in selected)
    profile = package_selection._profile(execution.root, execution.compiled, cases)
    watch = package_selection._Watch(execution.root, execution.compiled, source, cases, profile,
                                    settings={item.case.name: item.settings for item in selected if item.settings})
    previous = None
    if options.affected is not None:
        saved = watch.read(options.affected, package_selection.MAX_BASELINE)
        previous = package_selection._baseline(saved)
        report["baseline_sha256"] = sha256_bytes(saved.data)
    elif options.save_baseline is not None and options.save_baseline.exists():
        saved = package_cases._read_input(options.save_baseline, package_selection.MAX_BASELINE)
        if package_selection._baseline(saved)["manifest"] != str(source.path):
            raise ValueError("save path contains a baseline for a different manifest")
    snapshot, prepared, plans, components = package_selection._select(watch, previous)
    watch.recheck()
    reasons: dict[str, str] = {}
    for item, plan in zip(selected, plans, strict=True):
        case = item.case
        key = snapshot["cases"][case.name]["component"]
        if case.source is not None and key in prepared:
            execution.builds[case.source] = prepared[key]
        plan["kind"] = item.kind
        if item.predicate is not None:
            plan["endpoint"] = f"native-c11-{item.kind}"
        if not plan["rerun"]:
            reasons[case.name] = str(plan["reason"])
    report.update(selection=plans, components=components, profile=profile, snapshot_sha256=json_digest(snapshot),
                  removed_cases=sorted(previous["cases"].keys() - snapshot["cases"].keys()) if previous else [])
    return watch, snapshot, reasons


def _run(root: Path, source: SourceFile, options: Options, report: Record) -> list[Record]:
    standalone = source.path.suffix == ".hf"
    if standalone and (options.affected is not None or options.save_baseline is not None):
        raise ValueError("affected selection requires a manifest")
    entries = {} if standalone else _load(source)
    need_parser = standalone or not options.list_only or options.affected is not None
    with (parser.cached_build(root) if need_parser else nullcontext()) as compiled:
        if compiled is not None and standalone:
            entries = _discover(source, compiled)
        selected = _select(entries, options)
        if compiled is None:
            return [{**e.summary(), "status": "listed"} for e in selected]
        execution = _Execution(root, compiled, entries, options)
        selection = None
        skipped: dict[str, str] = {}
        if options.affected is not None or options.save_baseline is not None:
            selection = _plan(execution, source, selected, report)
            skipped = selection[2]
        if options.list_only:
            return [{**e.summary(), "status": "listed"} for e in selected if e.case.name not in skipped]
        execution.freeze(selected)
        rows: list[Record] = []
        stopped = False
        for entry in selected:
            if stopped or entry.case.name in skipped:
                reason = skipped.get(entry.case.name, "stopped after an earlier failure")
                rows.append({**entry.summary(), "status": "skipped", "detail": reason})
            else:
                row = _attempt(execution, entry)
                rows.append(row)
                stopped = options.fail_fast and row["status"] == "failed"
        for frozen in execution.files.values():
            ensure_unchanged(frozen)
        if selection:
            watch, snapshot, _ = selection
            watch.recheck()
            if options.save_baseline is not None and all(row["status"] == "passed" for row in rows):
                package_selection._save(options.save_baseline, watch, snapshot, rows)
        return rows


def _verify_source(root: Path, source: SourceFile, options: Options) -> Record:
    if options.names:
        raise ValueError("--case needs a manifest for verification")
    row: Record = {"name": source.path.stem, "kind": "proof", "status": "listed"}
    if not options.list_only:
        start = time.perf_counter_ns()
        try:
            with rocq_cache.bypass_cache():
                audit = contract_audit._audit(root, source, None, None)
            row.update(status="passed", passed=True, endpoint=audit["endpoint"], audit=audit,
                       checked_claims=len(cast("list[str]", audit["assumption_exports"])))
        except (HoldFastError, *FAILURES) as exc:
            row.update(_failure(exc))
        row["elapsed_ns"] = time.perf_counter_ns() - start
    return row


def run(root: Path, target: Path, options: Options, *, verify: bool = False) -> Record:
    """Bind every result to its source or manifest and never promote a skipped case."""
    if target.is_dir():
        target /= "holdfast.tests.toml"
    path = target.absolute().parent.resolve(strict=True) / target.name
    source = package_cases._read_input(path)
    report: Record = {"schema": "holdfast-tests/1", "target": str(target), "target_sha256": sha256_bytes(source.data),
                      "listed": options.list_only}
    if verify and path.suffix == ".hf":
        rows = [_verify_source(root, source, options)]
    else:
        rows = _run(root, source, options, report)
    ensure_unchanged(source)
    report["cases"] = rows
    for status in ("passed", "failed", "skipped"):
        report[status] = sum(row["status"] == status for row in rows)
    return report
