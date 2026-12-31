# SPDX-License-Identifier: Apache-2.0
"""Run the acceptance cases declared beside a HoldFast package or example."""

from __future__ import annotations

import json
import re
import subprocess
import tomllib
from collections.abc import Sequence
from contextlib import nullcontext
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath
from typing import cast

from toolchain import (
    elaborate,
    gallina_module_name,
    packages,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.ast import IDENTIFIER, MAX_SOURCE_BYTES, DiagnosticRule, HoldFastError
from toolchain.elaborate_holes import FailedClause, clause_observer
from toolchain.elaborate_types import CheckedElaboration
from toolchain.hashing import sha256_bytes
from toolchain.package_navigation import Navigation
from toolchain.source_file import SourceFile, ensure_unchanged, read_source
from toolchain.surface_syntax import nodes


@dataclass(frozen=True)
class Diagnostic:
    kind: str
    line: int
    column: int
    message_contains: str | None = field(default=None, repr=False)
    rule: DiagnosticRule | None = None
    module: str | None = None
    clause: str | None = None

    def report(self) -> dict[str, object]:
        result: dict[str, object] = {"kind": self.kind, "line": self.line, "column": self.column}
        if self.rule is not None:
            result["rule"] = self.rule.value
        if self.module is not None:
            result["module"] = self.module
        if self.clause is not None:
            result["clause"] = self.clause
        return result

    def matches(self, observed: Diagnostic, message: str) -> bool:
        facts = observed.report()
        return all(facts.get(key) == value for key, value in self.report().items()) and (
            self.message_contains is None or self.message_contains in message
        )


@dataclass(frozen=True)
class Case:
    name: str
    kind: str
    source: Path | None
    harness: Path | None
    workspace: Path | None
    lock: Path | None
    diagnostic: Diagnostic | None
    production_lock: Path | None = None
    required_observations: tuple[str, ...] = ()

    def summary(self) -> dict[str, object]:
        result: dict[str, object] = {"name": self.name, "kind": self.kind}
        if self.required_observations:
            result["required_observations"] = list(self.required_observations)
        return result


def _read_input(path: Path, limit: int = MAX_SOURCE_BYTES) -> SourceFile:
    snapshot = read_source(path, max_bytes=limit)
    if len(snapshot.data) > limit:
        raise ValueError(f"{path} exceeds the {limit}-byte input limit")
    return snapshot


def _path(directory: Path, value: object, label: str) -> Path:
    if not isinstance(value, str) or not value or "\\" in value or ":" in value:
        raise ValueError(f"{label} must be a package-relative path")
    relative = PurePosixPath(value)
    if relative.is_absolute() or ".." in relative.parts:
        raise ValueError(f"{label} must be a package-relative path")
    path = directory / relative
    if not path.resolve(strict=True).is_relative_to(directory):
        raise ValueError(f"{label} leaves the package directory")
    return path


def _diagnostic(value: object, name: str, *, locked: bool) -> Diagnostic:
    optional = {"message_contains", "rule", "module", "clause"}
    if not isinstance(value, dict) or set(value) - optional != {"kind", "line", "column"}:
        raise ValueError(f"case {name!r} requires a diagnostic kind and positive line and column")
    kind, line, column = value["kind"], value["line"], value["column"]
    message, rule, module = value.get("message_contains"), value.get("rule"), value.get("module")
    if (not isinstance(kind, str) or not re.fullmatch(r"[a-z][a-z0-9_.-]*", kind)
            or type(line) is not int or line < 1 or type(column) is not int or column < 1
            or (message is not None and (not isinstance(message, str) or not message.strip()))):
        raise ValueError(f"case {name!r} requires a diagnostic kind and positive line and column")
    if rule is not None and (not isinstance(rule, str) or rule not in DiagnosticRule):
        raise ValueError(f"case {name!r} has unknown diagnostic rule {rule!r}")
    if module is not None and (not locked or not isinstance(module, str) or not packages.MODULE.fullmatch(module)):
        raise ValueError(f"case {name!r} requires a locked source and a qualified diagnostic module name")
    clause = value.get("clause")
    if clause is not None and (not isinstance(clause, str) or not IDENTIFIER.fullmatch(clause)):
        raise ValueError(f"case {name!r} requires a diagnostic clause identifier")
    return Diagnostic(kind, line, column, message, DiagnosticRule(rule) if rule is not None else None, module, clause)


def _required_observations(value: object, name: str) -> tuple[str, ...]:
    if (not isinstance(value, list) or not 1 <= len(value) <= 64
            or any(not isinstance(label, str) or not re.fullmatch(r"[A-Za-z0-9_-]{1,64}", label)
                   for label in value)
            or len(set(value)) != len(value)):
        raise ValueError(f"case {name!r} requires 1 to 64 unique observation names of 1 to 64 letters, digits, - or _")
    return tuple(cast("list[str]", value))


def _load_cases(manifest: SourceFile) -> tuple[Case, ...]:
    data = tomllib.loads(manifest.data.decode("utf-8"))
    rows = data.get("case")
    if (set(data) != {"schema", "case"} or type(data["schema"]) is not int or data["schema"] != 1
            or not isinstance(rows, list) or not 1 <= len(rows) <= 64):
        raise ValueError("expected a schema-1 package case manifest with 1 to 64 cases")
    directory = manifest.path.parent
    cases: dict[str, Case] = {}
    for row in rows:
        if not isinstance(row, dict):
            raise TypeError("package case must be a TOML table")
        name, kind = row.get("name"), row.get("kind")
        if not isinstance(name, str) or not re.fullmatch(r"[a-zA-Z0-9_-]+", name) or name in cases:
            raise ValueError(f"invalid or duplicate package case name {name!r}")
        if kind not in ("native", "replay", "reject"):
            raise ValueError(f"unknown package case kind {kind!r} for {name!r}")
        keys = {"name", "kind"}
        keys.update({"source"} if "source" in row or kind == "native" else {"workspace", "lock"})
        if kind == "native":
            keys.add("harness")
            if "required_observations" in row:
                keys.add("required_observations")
        if kind == "reject":
            keys.add("diagnostic")
        if kind == "replay" and "lock" in keys and "production_lock" in row:
            keys.add("production_lock")
        if set(row) != keys:
            raise ValueError(f"case {name!r} requires fields {', '.join(sorted(keys))}")
        cases[name] = Case(
            name, kind,
            _path(directory, row["source"], "source") if "source" in row else None,
            _path(directory, row["harness"], "harness") if kind == "native" else None,
            _path(directory, row["workspace"], "workspace") if "workspace" in row else None,
            _path(directory, row["lock"], "lock") if "lock" in row else None,
            _diagnostic(row["diagnostic"], name, locked="lock" in row) if kind == "reject" else None,
            _path(directory, row["production_lock"], "production_lock") if "production_lock" in row else None,
            _required_observations(row["required_observations"], name) if "required_observations" in row else (),
        )
    return tuple(cases.values())


def _native(harness: SourceFile, lowered: sync_lowering.LoweredModule,
            required_observations: tuple[str, ...]) -> dict[str, object]:
    return {
        "endpoint": "native-c11-observation",
        "harness_sha256": sha256_bytes(harness.data),
        "lowering_receipt": lowered.receipt,
        "observations": sync_lowering.verify_lowered_c(
            lowered, harness.data.decode("utf-8"), required_observations=required_observations,
        ),
    }


def _exports(gallina: str, module: str) -> list[str]:
    if solver_ledger.ledger(gallina):
        raise ValueError(f"{module} has unresolved solver obligations")
    return [f"{module}.{name}" for name in (*solver_ledger.math_exports(gallina), *solver_ledger.word_exports(gallina))]


def _replay(
    units: dict[str, str], imports: Sequence[str], claims: Sequence[str], *, endpoint: str,
) -> dict[str, object]:
    payloads = [(name, source.encode("utf-8")) for name, source in units.items()]
    try:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            payloads, audit_imports=imports, theorem_refs=claims, module_name="package cases", use_cache=False,
        )
    except subprocess.CalledProcessError as error:
        raise ValueError(f"cold Rocq replay failed: {error.stderr or error.stdout}") from error
    return {
        "endpoint": endpoint,
        "kernel_assumptions": axioms,
        "gallina_sha256": {name: sha256_bytes(source) for name, source in payloads},
        "checked_claims": len(claims),
    }


@dataclass
class CheckedCase:
    """Share one checked source or locked closure between preview and execution."""

    inputs: bytes
    sources: dict[str, bytes]
    outputs: dict[str, CheckedElaboration]
    navigation: Navigation
    lowered: sync_lowering.LoweredModule | None = None

    @classmethod
    def check(cls, root: Path, compiled: parser.Build, case: Case, inputs: bytes, *, trace: bool = False) -> CheckedCase:
        navigation = Navigation()
        if case.source is not None:
            parsed = parser.parse_source(compiled, inputs, surface=True)
            if trace:
                checked, _ = elaborate._checked_elaboration(inputs, parsed, navigation=navigation)
            else:
                checked = elaborate.elaborate(inputs, parsed)
            return cls(inputs, {checked.module: inputs}, {checked.module: checked}, navigation)
        if case.workspace is None or case.lock is None:
            raise ValueError("locked package case requires a workspace and lock")
        lock, closure, outputs = packages.checked_modules(
            root, case.workspace, case.lock, linked_proofs=True,
            navigation=navigation if trace or case.production_lock is not None else None, compiled=compiled,
        )
        if lock != inputs:
            raise ValueError("package lock changed during the case")
        return cls(inputs, closure.sources, outputs, navigation)

    def lower(self) -> sync_lowering.LoweredModule:
        if self.lowered is None:
            checked, = self.outputs.values()
            self.lowered = sync_lowering.lower_module(self.inputs, json.loads(checked.syntax), checked=checked)
        return self.lowered


def _root_modules(raw: bytes) -> set[str]:
    lock = json.loads(raw)
    return packages.module_names(lock["packages"][lock["root"][0]])


def _check_production(root: Path, compiled: parser.Build, workspace: Path, lock: Path,
                      client: CheckedCase) -> tuple[bytes, dict[str, str]]:
    """Compare production in isolation with its projection from the importing client's build."""
    nav = Navigation()
    raw, closure, outputs = packages.checked_modules(
        root, workspace, lock, linked_proofs=True, navigation=nav, compiled=compiled,
    )
    production = outputs.keys()
    if not production < client.outputs.keys():
        raise ValueError("test client must extend the production closure")
    edges: dict[str, set[str]] = {}
    for site, target in client.navigation.references:
        if site.module not in production:
            edges.setdefault(site.module, set()).add(target.module)
    reached = _root_modules(client.inputs)
    pending = list(reached)
    while pending:
        for target in edges.get(pending.pop(), set()) - reached:
            reached.add(target)
            pending.append(target)
    if not reached.intersection(_root_modules(raw)):
        raise ValueError("test client has no resolved reference to the production package")
    if (nav.references != {edge for edge in client.navigation.references if edge[0].module in production}
            or nav.instances != {s: i for s, i in client.navigation.instances.items() if s.module in production}
            or nav.declarations != {s: d for s, d in client.navigation.declarations.items() if s.module in production}):
        raise ValueError("test client changed production name resolution")

    hashes = {}
    for module, checked in outputs.items():
        source = closure.sources[module]
        imported = client.outputs[module]
        if source != client.sources[module] or checked != imported:
            raise ValueError(f"test client changed production elaboration for {module}")
        parsed = json.loads(checked.syntax)
        if not any(node["kind"] == "function" and node.get("body") is not None for node in nodes(parsed["ast"])):
            continue
        original = sync_lowering.lower_module(source, parsed, checked=checked)
        actual = sync_lowering.lower_module(client.sources[module], json.loads(imported.syntax), checked=imported)
        if original != actual:
            raise ValueError(f"test client changed production lowering for {module}")
        hashes[module] = sha256_bytes(original.c_source.encode("utf-8"))
    return raw, hashes


def _run_case(
    root: Path, compiled: parser.Build, case: Case, *, prepared: CheckedCase | None = None,
) -> dict[str, object]:
    source = _read_input(case.source) if case.source is not None else None
    locked: bytes | None = None
    report: dict[str, object]
    failures: list[FailedClause] = []

    def check(inputs: bytes) -> CheckedCase:
        if case.diagnostic is not None and case.diagnostic.clause is not None:
            with clause_observer.set(failures):
                return CheckedCase.check(root, compiled, case, inputs)
        return prepared or CheckedCase.check(root, compiled, case, inputs)

    try:
        if source is not None:
            build = check(source.data)
            if build.inputs != source.data:
                raise ValueError("source changed after selection")
            checked, = build.outputs.values()
            if case.harness is not None:
                harness = _read_input(case.harness)
                report = _native(harness, build.lower(), case.required_observations)
                ensure_unchanged(harness)
            elif case.diagnostic is None:
                module = gallina_module_name(checked.module)
                report = _replay({"PackageCaseSource.v": checked.gallina}, ["PackageCaseSource"],
                                 _exports(checked.gallina, module), endpoint="emitted-gallina")
            else:
                report = {}
            ensure_unchanged(source)
            report["source_sha256"] = sha256_bytes(source.data)
        else:
            if case.workspace is None or case.lock is None:
                raise ValueError("locked package case requires a workspace and lock")
            locked, _, _, _ = packages.read_lock(case.lock)
            build = check(locked)
            if build.inputs != locked:
                raise ValueError("package lock changed during the case")
            outputs = build.outputs
            report = {"lock_sha256": sha256_bytes(locked)}
            if case.diagnostic is None:
                production = None
                if case.production_lock is not None:
                    production, hashes = _check_production(root, compiled, case.workspace, case.production_lock, build)
                    report["production_lock_sha256"] = sha256_bytes(production)
                    report["production_c_sha256"] = hashes
                imports, claims = [], []
                for output in outputs.values():
                    unit = output.proof_unit
                    if unit is None:
                        raise ValueError("locked replay requires linked proof units")
                    imports.append(unit.name)
                    claims.extend(_exports(output.gallina, unit.module))
                report.update(_replay(packages.proof_sources(outputs), imports, claims, endpoint="source-verified"))
                if production is not None and case.production_lock is not None:
                    packages.recheck_locked_inputs(root, case.workspace, case.production_lock, production, compiled=compiled)
                packages.recheck_locked_inputs(root, case.workspace, case.lock, locked, compiled=compiled)
    except HoldFastError as error:
        label = None
        if len(failures) == 1:
            failure = failures[0]
            if (source is not None and failure.error is error) or (
                    source is None and failure.error is error.__cause__
                    and failure.checker.module_name == error.source_module
                    and failure.checker.protocol.source == error.source_bytes):
                label = failure.authored_name()
        observed = Diagnostic(error.kind, error.line, error.column, rule=error.rule, module=error.source_module,
                              clause=label)
        if case.diagnostic is None:
            raise ValueError(f"{error.line}:{error.column}: {error.kind}: {error.message}") from error
        expected = case.diagnostic
        if expected.matches(observed, error.message):
            result: dict[str, object] = {
                "endpoint": "source-diagnostic",
                "diagnostic": {**expected.report(), "message": error.message},
            }
            if source is not None:
                ensure_unchanged(source)
                result["source_sha256"] = sha256_bytes(source.data)
            else:
                if case.workspace is None or case.lock is None or locked is None:
                    raise ValueError("locked case failed before reading its inputs") from error
                packages.recheck_locked_inputs(root, case.workspace, case.lock, locked, compiled=compiled)
                result["lock_sha256"] = sha256_bytes(locked)
            return result
        text = f" containing {expected.message_contains!r}" if expected.message_contains is not None else ""
        raise ValueError(f"expected diagnostic {expected.report()}{text}, "
                         f"observed {observed.report()}: {error.message}") from error
    if case.diagnostic is not None:
        raise ValueError(f"expected diagnostic {case.diagnostic}, but checking succeeded")
    return report


def run_manifest(
    root: Path, manifest: Path, *, names: Sequence[str] = (), list_only: bool = False,
) -> dict[str, object]:
    """Check named acceptance cases and report the exact inputs exercised."""
    snapshot = _read_input(manifest.absolute().parent.resolve(strict=True) / manifest.name, 64 * 1024)
    cases = _load_cases(snapshot)
    unknown = set(names) - {case.name for case in cases}
    if unknown:
        raise ValueError(f"unknown package cases: {', '.join(sorted(unknown))}")
    selected = [case for case in cases if not names or case.name in names]
    reports = []
    with (nullcontext() if list_only else parser.cached_build(root)) as compiled:
        for case in selected:
            report = case.summary()
            if compiled is not None:
                try:
                    report.update(_run_case(root, compiled, case))
                except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as error:
                    raise ValueError(f"package case {case.name!r}: {error}") from error
            reports.append(report)
    ensure_unchanged(snapshot)
    return {"schema": 1, "manifest_sha256": sha256_bytes(snapshot.data), "listed": list_only, "cases": reports}
