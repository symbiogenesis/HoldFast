# SPDX-License-Identifier: Apache-2.0
"""Run the acceptance cases declared beside a HoldFast package or example."""

from __future__ import annotations

import json
import re
import subprocess
import tomllib
from collections.abc import Sequence
from contextlib import nullcontext
from dataclasses import dataclass, field, replace
from pathlib import Path, PurePosixPath
from typing import cast

from toolchain import (
    assurance_presets,
    elaborate,
    gallina_module_name,
    packages,
    parser,
    rocq_cache,
    solver_ledger,
    statement_review,
    sync_lowering,
)
from toolchain.ast import IDENTIFIER, MAX_SOURCE_BYTES, DiagnosticRule, HoldFastError, SourceSites
from toolchain.elaborate_holes import FailedClause, clause_observer
from toolchain.elaborate_types import CheckedElaboration
from toolchain.hashing import sha256_bytes
from toolchain.package_navigation import Navigation
from toolchain.source_file import SourceFile, ensure_unchanged, read_source
from toolchain.surface_syntax import nodes

ObservationFailure = sync_lowering.ObservationError


@dataclass(frozen=True)
class Diagnostic:
    kind: str
    line: int | None
    column: int | None
    message_contains: str | None = field(default=None, repr=False)
    rule: DiagnosticRule | None = None
    module: str | None = None
    clause: str | None = None
    at: str | None = None
    related: tuple[str, ...] = ()

    def resolve(self, source: bytes | None) -> Diagnostic:
        """Locate the start of one exact source fragment, rejecting even overlapping duplicates."""
        if self.at is None:
            return self
        anchor = self.at.encode("utf-8")
        if source is None or (start := source.find(anchor)) < 0 or start != source.rfind(anchor):
            raise ValueError(f"expected one occurrence of diagnostic anchor {self.at!r}")
        site = SourceSites(source).at(start)
        return replace(self, line=site.line, column=site.column, at=None)

    def report(self) -> dict[str, object]:
        result: dict[str, object] = {"kind": self.kind, "line": self.line, "column": self.column}
        if self.rule is not None:
            result["rule"] = self.rule.value
        if self.module is not None:
            result["module"] = self.module
        if self.clause is not None:
            result["clause"] = self.clause
        if self.related:
            result["related"] = list(self.related)
        return result

    def matches(self, observed: Diagnostic, message: str) -> bool:
        facts = observed.report()
        return all(facts.get(key) == value for key, value in self.report().items()) and (
            self.message_contains is None or self.message_contains in message
        )


@dataclass(frozen=True)
class Provider:
    source: Path
    adapter: Path | None = None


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
    expected_trace: tuple[str, ...] = ()
    units: tuple[Provider, ...] = ()
    expected_stdout: str | None = None
    timeout_seconds: int = 60
    required_claims: tuple[str, ...] = ()
    claim_sha256: tuple[tuple[str, str], ...] = ()

    @property
    def providers(self) -> tuple[Path, ...]:
        return tuple(path for unit in self.units for path in (unit.source, unit.adapter) if path is not None)

    def summary(self) -> dict[str, object]:
        result: dict[str, object] = {"name": self.name, "kind": self.kind}
        if self.required_observations:
            result["required_observations"] = list(self.required_observations)
        if self.expected_trace:
            result["expected_trace"] = list(self.expected_trace)
        if self.required_claims:
            result["required_claims"] = list(self.required_claims)
        if self.units:
            result["provider_units"] = len(self.units)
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
    optional = {"message_contains", "rule", "module", "clause", "related"}
    if not isinstance(value, dict) or set(value) - optional not in ({"kind", "line", "column"}, {"kind", "at"}):
        raise ValueError(f"case {name!r} requires a diagnostic kind with line and column or a source anchor")
    kind, line, column = value["kind"], value.get("line"), value.get("column")
    message, rule, module = value.get("message_contains"), value.get("rule"), value.get("module")
    at = value.get("at")
    if at is not None and (not isinstance(at, str) or not at.strip() or (locked and not module)):
        raise ValueError(f"case {name!r} requires a nonempty diagnostic anchor and its module when locked")
    if (not isinstance(kind, str) or not re.fullmatch(r"[a-z][a-z0-9_.-]*", kind)
            or (at is None and (type(line) is not int or line < 1 or type(column) is not int or column < 1))
            or (message is not None and (not isinstance(message, str) or not message.strip()))):
        raise ValueError(f"case {name!r} requires a diagnostic kind and positive line and column")
    if rule is not None and (not isinstance(rule, str) or rule not in DiagnosticRule):
        raise ValueError(f"case {name!r} has unknown diagnostic rule {rule!r}")
    if module is not None and (not locked or not isinstance(module, str) or not packages.MODULE.fullmatch(module)):
        raise ValueError(f"case {name!r} requires a locked source and a qualified diagnostic module name")
    clause = value.get("clause")
    if clause is not None and (not isinstance(clause, str) or not IDENTIFIER.fullmatch(clause)):
        raise ValueError(f"case {name!r} requires a diagnostic clause identifier")
    related = value.get("related", [])
    if ("related" in value and (not isinstance(related, list) or not 1 <= len(related) <= 64
                                or any(not isinstance(item, str) or not item.strip() for item in related))):
        raise ValueError(f"case {name!r} requires 1 to 64 nonempty related source fragments")
    return Diagnostic(kind, line, column, message, DiagnosticRule(rule) if rule is not None else None,
                      module, clause, at, tuple(related))


def _required_observations(value: object, name: str) -> tuple[str, ...]:
    if (not isinstance(value, list) or not 1 <= len(value) <= 64
            or any(not isinstance(label, str) or not re.fullmatch(r"[A-Za-z0-9_-]{1,64}", label)
                   for label in value)
            or len(set(value)) != len(value)):
        raise ValueError(f"case {name!r} requires 1 to 64 unique observation names of 1 to 64 letters, digits, - or _")
    return tuple(cast("list[str]", value))


def _providers(directory: Path, value: object) -> tuple[Provider, ...]:
    if not isinstance(value, list) or not 1 <= len(value) <= 16:
        raise ValueError("expected 1 to 16 provider units")
    units = []
    for item in value:
        if isinstance(item, str):
            unit = Provider(_path(directory, item, "provider"))
            if unit.source.suffix != ".c":
                raise ValueError("use a C provider or a HoldFast source with a C adapter")
        elif isinstance(item, dict) and set(item) == {"source", "adapter"}:
            source = _path(directory, item["source"], "provider source")
            adapter = _path(directory, item["adapter"], "provider adapter")
            if source.suffix != ".hf" or adapter.suffix != ".c":
                raise ValueError("expected .hf provider source and .c adapter")
            unit = Provider(source, adapter)
        else:
            raise ValueError("expected provider path or source and adapter")
        units.append(unit)
    if len(set(units)) != len(units):
        raise ValueError("duplicate provider unit")
    return tuple(units)


def load_case(directory: Path, row: dict[str, object]) -> Case:
    """Validate one package case independently of the enclosing manifest version."""
    name, kind = row.get("name"), row.get("kind")
    if not isinstance(name, str) or not re.fullmatch(r"[a-zA-Z0-9_-]+", name):
        raise ValueError(f"invalid package case name {name!r}")
    if not isinstance(kind, str) or kind not in ("native", "replay", "reject"):
        raise ValueError(f"unknown package case kind {kind!r} for {name!r}")
    keys = {"name", "kind"}
    keys.update({"source"} if "source" in row or kind == "native" else {"workspace", "lock"})
    if kind == "native":
        keys.add("harness")
        keys.update(row.keys() & {"required_observations", "expected_trace", "providers", "expected_stdout",
                                  "timeout_seconds"})
    elif kind == "reject":
        keys.add("diagnostic")
    else:
        if "lock" in keys and "production_lock" in row:
            keys.add("production_lock")
        if "required_claims" in row:
            keys.update(row.keys() & {"required_claims", "claim_sha256"})
    if set(row) != keys:
        raise ValueError(f"case {name!r} requires fields {', '.join(sorted(keys))}")
    timeout = row.get("timeout_seconds", 60)
    expected = row.get("expected_stdout")
    if type(timeout) is not int or not 1 <= timeout <= 300:
        raise ValueError(f"case {name!r} requires timeout_seconds from 1 to 300")
    if expected is not None and not isinstance(expected, str):
        raise ValueError(f"case {name!r} requires expected_stdout as text")
    required = _required_observations(row["required_observations"], name) if "required_observations" in row else ()
    trace = row.get("expected_trace", [])
    if (not isinstance(trace, list) or len(trace) > 1024 or ("expected_trace" in row and not trace)
            or any(not isinstance(label, str) for label in trace)):
        raise ValueError(f"case {name!r} requires 1 to 1024 trace labels")
    if trace:
        distinct = _required_observations(list(dict.fromkeys(trace)), name)
        if required and set(required) != set(distinct):
            raise ValueError(f"case {name!r} trace must contain exactly the required observation names")
        required = required or distinct
    claims = row.get("required_claims", [])
    if (not isinstance(claims, list) or len(claims) > 64 or ("required_claims" in row and not claims)
            or any(not isinstance(c, str) or "." not in c or not packages.MODULE.fullmatch(c) for c in claims)
            or len(set(claims)) != len(claims)):
        raise ValueError(f"case {name!r} requires 1 to 64 unique module-qualified claims")
    digests = row.get("claim_sha256", {})
    if (not isinstance(digests, dict) or ("claim_sha256" in row and not digests)
            or not digests.keys() <= set(claims)
            or any(not isinstance(d, str) or not re.fullmatch(r"[0-9a-f]{64}", d) for d in digests.values())):
        raise ValueError(f"case {name!r} requires SHA-256 digests of declared claims")
    return Case(
        name, kind,
        _path(directory, row["source"], "source") if "source" in row else None,
        _path(directory, row["harness"], "harness") if kind == "native" else None,
        _path(directory, row["workspace"], "workspace") if "workspace" in row else None,
        _path(directory, row["lock"], "lock") if "lock" in row else None,
        _diagnostic(row["diagnostic"], name, locked="lock" in row) if kind == "reject" else None,
        production_lock=_path(directory, row["production_lock"], "production_lock") if "production_lock" in row else None,
        required_observations=required, expected_trace=tuple(trace),
        units=_providers(directory, row["providers"]) if "providers" in row else (),
        expected_stdout=expected, timeout_seconds=timeout,
        required_claims=tuple(claims), claim_sha256=tuple(sorted(digests.items())),
    )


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
        case = load_case(directory, row)
        if case.name in cases:
            raise ValueError(f"duplicate package case name {case.name!r}")
        cases[case.name] = case
    return tuple(cases.values())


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
    compiled: parser.Build | None = None

    @classmethod
    def from_source(cls, compiled: parser.Build, inputs: bytes, *, trace: bool = False) -> CheckedCase:
        navigation = Navigation()
        parsed = parser.parse_source(compiled, inputs, surface=True)
        if trace:
            checked, _ = elaborate._checked_elaboration(inputs, parsed, navigation=navigation)
        else:
            checked = elaborate.elaborate(inputs, parsed)
        return cls(inputs, {checked.module: inputs}, {checked.module: checked}, navigation, compiled=compiled)

    @classmethod
    def check(cls, root: Path, compiled: parser.Build, case: Case, inputs: bytes, *, trace: bool = False) -> CheckedCase:
        trace = trace or bool(case.required_claims)
        if case.source is not None:
            return cls.from_source(compiled, inputs, trace=trace)
        if case.workspace is None or case.lock is None:
            raise ValueError("locked package case requires a workspace and lock")
        navigation = Navigation()
        lock, closure, outputs = packages.checked_modules(
            root, case.workspace, case.lock, linked_proofs=True,
            navigation=navigation if trace or case.production_lock is not None else None, compiled=compiled,
        )
        if lock != inputs:
            raise ValueError("package lock changed during the case")
        return cls(inputs, closure.sources, outputs, navigation, compiled=compiled)

    def lower(self) -> sync_lowering.LoweredModule:
        if self.lowered is None:
            checked, = self.outputs.values()
            self.lowered = sync_lowering.lower_module(self.inputs, json.loads(checked.syntax), checked=checked)
        return self.lowered


def run_native(case: Case, build: CheckedCase) -> dict[str, object]:
    """Exercise exactly the supplied checked implementation, including a candidate mutant."""
    if case.harness is None:
        raise ValueError("native case requires a C11 harness")
    harness = _read_input(case.harness)
    snapshots = {path: _read_input(path) for path in case.providers}
    lowered = build.lower()
    units = []
    providers = []
    for unit in case.units:
        raw = snapshots[unit.source].data
        metadata: dict[str, object] = {"source_sha256": sha256_bytes(raw)}
        if unit.adapter is None:
            text = raw.decode("utf-8")
        else:
            if build.compiled is None:
                raise ValueError("HoldFast providers require a parser build")
            adapter = snapshots[unit.adapter].data
            provider = CheckedCase.from_source(build.compiled, raw)
            checked, = provider.outputs.values()
            if solver_ledger.ledger(checked.gallina):
                raise ValueError(f"{checked.module} has unresolved solver obligations")
            code = provider.lower()
            text = code.c_source + "\n" + adapter.decode("utf-8")
            metadata.update(adapter_sha256=sha256_bytes(adapter), lowering_receipt=code.receipt)
        metadata["translation_unit_sha256"] = sha256_bytes(text.encode("utf-8"))
        providers.append(metadata)
        units.append(text)
    try:
        observations = sync_lowering.verify_lowered_c(
            lowered, harness.data.decode("utf-8"), required_observations=case.required_observations,
            providers=units, expected_stdout=case.expected_stdout, timeout_seconds=case.timeout_seconds,
            expected_trace=case.expected_trace,
        )
    except sync_lowering.NativeExitError as error:
        raise ObservationFailure(str(error)) from error
    finally:
        for snapshot in (harness, *snapshots.values()):
            ensure_unchanged(snapshot)
    result: dict[str, object] = {
        "endpoint": "native-c11-observation",
        "source_sha256": sha256_bytes(build.inputs),
        "harness_sha256": sha256_bytes(harness.data),
        "lowering_receipt": lowered.receipt,
        "observations": observations,
    }
    if providers:
        result["providers"] = providers
    if case.expected_stdout is not None:
        result["expected_stdout_sha256"] = sha256_bytes(case.expected_stdout.encode("utf-8"))
    return result


def _review_claims(case: Case, build: CheckedCase) -> dict[str, object]:
    """Require a public checked statement and every corresponding audit target."""
    if not case.required_claims:
        return {}
    expected = dict(case.claim_sha256)
    digests = {}
    for claim in case.required_claims:
        review = statement_review.inspect(build.outputs, build.navigation, claim)
        if review is None or not any(c["role"] == "ensures" for c in cast("list[dict[str, object]]", review["clauses"])):
            raise ValueError(f"expected at least one guarantee for {claim}")
        roots = cast("list[str]", review["roots"])
        declaration = cast("dict[str, dict[str, str]]", review["declarations"])[roots[0]]
        module = declaration["module"]
        output = build.outputs[module]
        empty = assurance_presets.empty_public_caller_domains(module, module, build.sources[module], output)
        if claim.removeprefix(module + ".") in empty:
            raise ValueError(f"empty public caller domain for {claim}")
        if not set(roots) <= set(solver_ledger.math_exports(output.gallina)):
            raise ValueError(f"missing audited proof exports for {claim}")
        digest = review["statement_sha256"]
        if claim in expected and digest != expected[claim]:
            raise ValueError(f"statement changed for {claim}: expected {expected[claim]}, observed {digest}")
        digests[claim] = digest
    return {"claim_sha256": digests}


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
                report = run_native(case, build)
            elif case.diagnostic is None:
                module = gallina_module_name(checked.module)
                report = _review_claims(case, build)
                report.update(_replay({"PackageCaseSource.v": checked.gallina}, ["PackageCaseSource"],
                                      _exports(checked.gallina, module), endpoint="emitted-gallina"))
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
                report.update(_review_claims(case, build))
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
        if case.diagnostic is None:
            raise ValueError(f"{error.line}:{error.column}: {error.kind}: {error.message}") from error
        data = source.data if source is not None else error.source_bytes
        expected = case.diagnostic.resolve(data)
        related = ()
        if expected.related and data is not None:
            detail = error.__cause__ if source is None and isinstance(error.__cause__, HoldFastError) else error
            related = tuple(data[start:end].decode("utf-8") for start, end in detail.related_spans)
        observed = Diagnostic(error.kind, error.line, error.column, rule=error.rule, module=error.source_module,
                              clause=label, related=related)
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
