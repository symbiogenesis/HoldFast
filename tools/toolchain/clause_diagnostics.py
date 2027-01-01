# SPDX-License-Identifier: Apache-2.0
"""Project [clause failures](../../docs/language/core-design.md#refinement-effects-and-staging) from one checked input."""

from dataclasses import asdict, dataclass, replace
from pathlib import Path
from typing import cast

from toolchain import clause_models, elaborate, lower_bound, parser, sarif, sarif_reader
from toolchain.ast import FactLoss, HoldFastError, SourceSites
from toolchain.elaborate_holes import FailedClause, OpenGoalsError, clause_observer
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes, json_digest
from toolchain.source import SourceSnapshot

type Object = dict[str, object]
type Span = tuple[int, int]


@dataclass(frozen=True)
class Requirement:
    module: str
    source_sha256: str
    line: int
    column: int
    span: Span
    statement: str


def provider_requirement(clause: FailedClause) -> Requirement | None:
    site = clause.provider_requirement()
    if site is None:
        return None
    module, source, start, end = site
    location = SourceSites(source).at(start)
    return Requirement(module, sha256_bytes(source), location.line, location.column, (start, end),
                       source[start:end].decode("utf-8"))


def explain_package(error: HoldFastError, observed: list[FailedClause]) -> str:
    """Use the failing module snapshot and only the clause that caused this refusal."""
    source = error.source_bytes
    module = error.source_module
    if source is None or module is None:
        return ""
    lines = source.decode("utf-8").splitlines()
    if not 1 <= error.line <= len(lines):
        return ""
    notes = [f"{module}:{error.line}:{error.column}  {lines[error.line - 1].strip()[:512]}"]
    if not observed or observed[0].error is not error.__cause__:
        return notes[0]
    clause = observed[0]
    if clause.checker.module_name != module or clause.checker.protocol.source != source:
        return notes[0]
    status = "Incomplete" if clause.error.budget_exhausted else "Unproved"
    notes.append(f"{status} {clause.role}")
    provider = provider_requirement(clause)
    if provider is not None:
        notes.append(f"{provider.module}:{provider.line}:{provider.column}  {provider.statement[:1024]}")
        notes.append("Prove this requirement at the call using the arguments supplied here.")
    elif clause.role == "postcondition":
        notes.append("Check which guarantees the called functions provide for this return value.")
    else:
        start, end = clause.span
        obligation = source[start:end].decode("utf-8").strip()
        if obligation and obligation != lines[error.line - 1].strip():
            notes.append(obligation[:1024])
    return "\n".join(notes)


def _operands(observed: Object) -> str:
    return f"{observed['left']} {observed['operator']} {observed['right']}".lower()


@dataclass(frozen=True)
class Finding:
    span: Span
    status: str
    role: str | None
    reason: str
    goal: str
    hypotheses: list[str]
    witness: Object | None = None
    operation: Span | None = None
    clause_name: str | None = None
    fact_loss: FactLoss | None = None

    def related(self) -> tuple[tuple[Span, str], ...]:
        if self.fact_loss is not None:
            return self.fact_loss.locations()
        if self.operation and self.operation != self.span:
            return ((self.operation, "Operation on the failing path"),)
        return ()

    def message(self) -> str:
        message = self._message()
        if self.role is not None and self.fact_loss is not None:
            message += f"\n{self.fact_loss.fact}. {self.fact_loss.change}."
        return message[:4096]

    def _message(self) -> str:
        label = f" {self.role}" if self.role is not None else ""
        if self.clause_name is not None:
            label += f" '{self.clause_name}'"
        if self.witness is not None:
            values = cast("Object", self.witness.get("values", self.witness.get("model", {})))
            assignment = ", ".join(f"{name} = {value}" for name, value in values.items())
            observed = cast("Object", self.witness["observed"])
            details = []
            if "operator" in observed:
                operation = _operands(observed)
                if "mathematical_result" in observed:
                    details.append(f"{operation} = {observed['mathematical_result']} falls outside "
                                   f"{observed['type']} [{observed['minimum']}, {observed['maximum']}]")
                elif "type" in observed:
                    details.append(f"{operation} has a zero divisor")
                else:
                    details.append(f"{operation} is false")
            elif self.witness["producer"] == "search-step":
                details.append(", ".join(f"{name} = {value}" for name, value in observed.items()))
            if assignment:
                details.append(assignment)
            details.extend(f"{fact['expression']} gives {_operands(fact)} (true)"
                           for fact in cast("list[Object]", observed.get("hypotheses", [])))
            goal = observed.get("expression", self.goal)
            return "\n".join([f"Refuted{label} — {goal}", *details])
        context = " given " + ", ".join(self.hypotheses) if self.hypotheses else ""
        return f"{self.status}{label} ({self.reason}) — {self.goal}{context}"

    def rule(self) -> str:
        return "HOLDFAST-" + (self.role or self.reason).upper()


def diagnose_clause(clause: FailedClause, *, max_models: int, smt: bool) -> Finding:
    clause.checker.reset_budget()
    try:
        premises = (binding.type for binding in clause.environment.values()
                    if clause.checker._is_prop_type(binding.type))
        clause = replace(clause, hypotheses=tuple(dict.fromkeys((*clause.hypotheses, *premises))))
        goal, hypotheses = clause_models.residual(clause)
    except (HoldFastError, RecursionError):
        return Finding(clause.span, "Incomplete", clause.role, "diagnostic-limit", clause.error.message, [],
                       clause_name=clause.clause_name, fact_loss=clause.error.fact_loss)
    witness, reason = clause_models.search(clause, max_models=max_models, smt=smt)
    return Finding(clause.span, "Refuted" if witness is not None else "Unproved", clause.role, reason, goal,
                   hypotheses, witness, clause.operation, clause.clause_name, clause.error.fact_loss)


def _failure(snapshot: SourceSnapshot, error: HoldFastError, observed: list[FailedClause],
             max_models: int, smt: bool) -> Finding:
    if isinstance(error, OpenGoalsError) and error.stopped is not None:
        error = error.stopped
    if observed and observed[0].error is error:
        return diagnose_clause(observed[0], max_models=max_models, smt=smt)
    if error.source_span:
        span = error.source_span
    else:
        start = snapshot.index.byte_offset(error.line, error.column)
        span = (start, start)
    return Finding(span, "Incomplete" if error.kind in {"unsupported", "limit", "timeout", "inference"} else "Rejected",
                   None, error.kind, error.message, [], fact_loss=error.fact_loss)


def diagnose(compiled: parser.Build, snapshot: SourceSnapshot, *, max_models: int = 128,
             smt: bool = False) -> list[Finding]:
    if not 0 <= max_models <= 1024:
        raise ValueError("model budget must be between 0 and 1024")
    source = snapshot.source
    observed: list[FailedClause] = []
    try:
        parsed = parser.parse_source(compiled, source, surface=True)
        try:
            algorithms = lower_bound.project_parsed(source, parsed)
        except ValueError:
            algorithms = ()
        if algorithms:
            failures = []
            for algorithm in algorithms:
                failure = lower_bound.diagnose(algorithm)
                if failure is not None:
                    lower_bound.validate_diagnostic(algorithm, failure)
                    witness: Object = {"producer": "search-step", "declaration": algorithm.name,
                                       "model": asdict(failure.model), "observed": failure.observed}
                    failures.append(Finding((failure.site.start, failure.site.end), "Refuted", failure.role,
                                            "refuted", failure.goal, [], witness,
                                            (failure.operation.start, failure.operation.end)))
            if failures:
                return failures
        with clause_observer.set(observed):
            elaborate.elaborate(source, parsed)
    except HoldFastError as error:
        return [_failure(snapshot, error, observed, max_models, smt)]
    return []


def _data(snapshot: SourceSnapshot, finding: Finding) -> Object:
    site = SourceSites(snapshot.source).at(finding.span[0])
    fields = asdict(finding)
    if finding.fact_loss is None:
        del fields["fact_loss"]
    return {**fields, "line": site.line, "column": site.column, "message": finding.message(),
            "source_sha256": snapshot.source_sha256, "proof_authority": False}


def _range(snapshot: SourceSnapshot, span: Span) -> dict[str, dict[str, int]]:
    return {"start": snapshot.byte_to_lsp_position(span[0]), "end": snapshot.byte_to_lsp_position(span[1])}


def lsp_diagnostics(compiled: parser.Build, snapshot: SourceSnapshot, *, smt: bool = False) -> list[Object]:
    results = []
    for finding in diagnose(compiled, snapshot, smt=smt):
        item: Object = {"range": _range(snapshot, finding.span), "severity": 1, "source": "holdfast-clauses",
                        "code": finding.rule(), "message": finding.message(),
                        "data": {**_data(snapshot, finding), "snapshot": snapshot.identity,
                                 "generation": snapshot.generation, "unqualified": True}}
        if related := finding.related():
            item["relatedInformation"] = [{"message": label, "location": {
                "uri": snapshot.uri, "range": _range(snapshot, span)}} for span, label in related]
        results.append(item)
    return results


def report(compiled: parser.Build, snapshot: SourceSnapshot, *, producer: str, max_models: int, smt: bool,
           as_sarif: bool) -> Object:
    findings = diagnose(compiled, snapshot, max_models=max_models, smt=smt)
    complete = all(f.status in {"Refuted", "Rejected"} for f in findings)
    manifest: Object = {"scope": "holdfast-standalone-clause-diagnostics-v1", "target": "source",
                        "producer_sha256": producer, "source_sha256": snapshot.source_sha256,
                        "uri": snapshot.uri, "max_models": max_models, "smt": smt,
                        "proof_authority": False, "complete": complete}
    if not as_sarif:
        return {**manifest, "diagnostics": [_data(snapshot, f) for f in findings]}

    def location(span: Span) -> Object:
        points = _range(snapshot, span)
        region = {name + field: position[key] + 1 for name, position in points.items()
                  for field, key in (("Line", "line"), ("Column", "character"))}
        return {"physicalLocation": {"artifactLocation": {"index": 0, "uri": snapshot.uri}, "region": region}}

    results = []
    rules = sorted({finding.rule() for finding in findings})
    for finding in findings:
        item: Object = {"ruleId": finding.rule(), "ruleIndex": rules.index(finding.rule()),
                        "level": "error", "message": {"text": finding.message()},
                        "locations": [location(finding.span)], "properties": {"holdfast": _data(snapshot, finding)}}
        if related := finding.related():
            item["relatedLocations"] = [location(span) for span, _ in related]
        results.append(item)
    document: Object = {"version": "2.1.0", "$schema": sarif.SCHEMA_URI, "runs": [{
        "tool": {"driver": {"name": "holdfast-clauses", "rules": [{"id": name} for name in rules]}},
        "columnKind": "utf16CodeUnits", "results": results, "invocations": [{"executionSuccessful": complete}],
        "artifacts": [{"location": {"uri": snapshot.uri}, "hashes": {"sha-256": manifest["source_sha256"]},
                       "length": len(snapshot.source), "roles": ["analysisTarget"]}],
        "properties": {"holdfast": manifest}}]}
    manifest["binding_sha256"] = json_digest(document)
    return sarif.decode(sarif.encode(document))


def verify_reader(directory: Path, document: Object) -> None:
    """Check independent SARIF import before publishing this exact export."""
    reader = sarif_reader.reader_identity(directory)
    observed = sarif_reader._read(directory, document)
    run, = cast("list[Object]", document["runs"])
    if (reader != sarif_reader.reader_identity(directory)
            or canonical_bytes(observed["results"]) != canonical_bytes(run["results"])
            or canonical_bytes(observed["invocations"]) != canonical_bytes(run["invocations"])):
        raise ValueError("SARIF reader changed the clause diagnostics or analysis outcome")
