# SPDX-License-Identifier: Apache-2.0
"""Replay the [proof-aware mutation trial](../../docs/tooling/tooling-protocols.md#proof-aware-mutation-checks)."""

from __future__ import annotations

import json
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import cast

from toolchain import (
    elaborate,
    guard_mutation,
    package_cases,
    packages,
    parser,
    rocq_cache,
    solver_ledger,
)
from toolchain.ast import DiagnosticRule, HoldFastError
from toolchain.elaborate_types import CheckedElaboration
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes, exceeds_nesting, unique_object
from toolchain.source_file import ensure_unchanged, read_source

POLICY = "Dispatch.Policy"
CHECKS = "Dispatch.Checks"
FROZEN = {
    "Policy.hf": "59da2069f0b9b70972536e917e077df4fa29bdad7c75cd24778958a33a48683a",
    "Checks.hf": "2afb24fc3780e6fd5f3ab51d03e20816e44b93d1a1858d3f98ee2c8989617f6b",
    packages.MANIFEST: "5ab0b48bf778b7bd02d882d8b5fb9b716d0b02d3a3873cece4aa7097a6839562",
}

type Report = dict[str, object]
type Outputs = dict[str, CheckedElaboration]


@dataclass(frozen=True)
class Mutation:
    name: str
    declaration: str
    path: tuple[str | int, ...]
    before: str
    after: str
    refusal: package_cases.Diagnostic | None = None

    def edit(self, source: bytes, checked: CheckedElaboration) -> tuple[bytes, Report]:
        if checked.module != POLICY or checked.source_sha256 != sha256_bytes(source):
            raise ValueError("stale checked mutation input")
        decl, = (node for node in json.loads(checked.syntax)["ast"]["declarations"]
                 if node["name"]["text"] == self.declaration)
        body = decl["body"] if decl["kind"] == "function" else decl["value"]
        node = body
        for key in self.path:
            node = node[key]
        start, stop = node["span"]
        if source[start:stop] != self.before.encode() or self.before == self.after:
            raise ValueError(f"wrong operation at {self.name}")
        if decl["kind"] == "function":
            representation = checked.runtime.representation(node)
        else:
            parameters = {p["name"]["text"]: p["type"]["name"]["text"] for p in decl["parameters"]}
            if self.path[0] == "condition":
                operand = parameters[body["condition"]["left"]["name"]["text"]]
                representation = f"({operand}, {operand}) -> bool" if self.path[-1] == "operator" else operand
            elif node["kind"] == "name":
                representation = parameters[node["name"]["text"]]
            else:
                representation = decl["result"]["name"]["text"]
        mutated = guard_mutation.substitute_at(source, start, self.before.encode(), self.after.encode())
        return mutated, {
            "id": self.name, "declaration": f"{POLICY}.{self.declaration}", "span": [start, stop],
            "declaration_span": decl["span"], "before": self.before, "after": self.after,
            "representation": representation, "source_sha256": sha256_bytes(mutated),
        }


TRIAL = (
    Mutation("zero-width", "Count", ("condition", "operator"), "!=", "==",
             package_cases.Diagnostic("type", 14, 69, rule=DiagnosticRule.BOOLEAN_PRECONDITION, module=POLICY)),
    Mutation("zero-divisor", "FullChunks", ("right",), "width", "size",
             package_cases.Diagnostic("type", 11, 9, rule=DiagnosticRule.NONZERO_DIVISOR, module=POLICY)),
    Mutation("overlap", "SeparateBuffers", ("statements", 1, "value", "arguments", 0, "value"),
             "2usize", "1usize",
             package_cases.Diagnostic("type", 29, 21, rule=DiagnosticRule.SPAN_ARGUMENT_DISJOINTNESS, module=POLICY)),
    Mutation("send-offline", "Send", ("else",), "false", "true",
             package_cases.Diagnostic("type", 12, 5, module=CHECKS)),
    Mutation("ignore-ready", "Send", ("then",), "ready", "true"),
    Mutation("offline-flag", "Send", ("else",), "false", "online"),
    Mutation("bad-operand", "Count", ("condition", "right"), "0", "true",
             package_cases.Diagnostic("type", 14, 72, rule=DiagnosticRule.BOOLEAN_PRECONDITION, module=POLICY)),
    Mutation("expired-budget", "Send", ("then",), "ready", "false"),
)


def _send(checked: CheckedElaboration) -> str:
    unit = checked.proof_unit
    if unit is None:
        raise ValueError("missing linked dispatch proof unit")
    symbol, = (name for name in solver_ledger.math_exports(checked.gallina) if name.endswith("_Send"))
    return f"{unit.name}.{unit.module}.{symbol}"


def _observation(original: CheckedElaboration, changed: CheckedElaboration, name: str) -> tuple[str, Report]:
    before, after = _send(original), _send(changed)
    if name == "offline-flag":
        return (
            f"Theorem same_send (online ready : bool) : {before} online ready = {after} online ready.\n"
            "Proof. destruct online, ready; reflexivity. Qed.\n",
            {"theorem": "same_send", "cases": 4},
        )
    online = name == "ignore-ready"
    inputs = f"{str(online).lower()} false"
    return (
        f"Theorem different_send : {before} {inputs} = false /\\ {after} {inputs} = true.\n"
        "Proof. split; reflexivity. Qed.\n",
        {"theorem": "different_send", "online": online, "ready": False, "before": False, "after": True},
    )


def _replay(outputs: Outputs, *, original: CheckedElaboration | None = None, name: str = "") -> Report:
    units = packages.proof_sources(outputs)
    imports: list[str] = []
    claims: list[str] = []
    for output in outputs.values():
        unit = output.proof_unit
        if unit is None:
            raise ValueError("missing linked mutation proof unit")
        imports.append(unit.name)
        claims.extend(package_cases._exports(output.gallina, unit.module))
    report: Report = {"checked_exports": len(claims)}
    if original is not None and name in {"offline-flag", "ignore-ready", "send-offline"}:
        unit = original.proof_unit
        if unit is None or unit.name in imports:
            raise ValueError("counterpart needs a distinct baseline proof unit")
        units[f"{unit.name}.v"] = original.gallina
        theorem, observation = _observation(original, outputs[POLICY], name)
        witness = f"Require {unit.name} {' '.join(imports)}.\n{theorem}"
        solver_ledger.check_kernel_profile(witness)
        units["Observation.v"] = witness
        imports.append("Observation")
        claims.append(f"Observation.{observation['theorem']}")
        report["observation"] = observation
    payloads = [(filename, body.encode()) for filename, body in units.items()]
    axioms, _, _ = rocq_cache.verify_gallina_units(
        payloads, audit_imports=imports, theorem_refs=claims, module_name="dispatch",
        use_cache=False, timeout=0 if name == "expired-budget" else 180,
    )
    report["kernel_assumptions"] = axioms
    report["gallina_sha256"] = {filename: sha256_bytes(body) for filename, body in payloads}
    return report


def _refused(
    mutation: Mutation, error: HoldFastError, closure: packages.Closure, compiled: parser.Build,
    original: CheckedElaboration,
) -> Report:
    observed = package_cases.Diagnostic(error.kind, error.line, error.column, rule=error.rule, module=error.source_module)
    report: Report = {"status": "invalid", "diagnostic": observed.report(), "message": error.message}
    if error.budget_exhausted or error.unknown_obligation:
        return {**report, "status": "inconclusive"}
    if error.source_module is None or error.source_bytes != closure.sources[error.source_module]:
        return report
    if mutation.refusal is None or not mutation.refusal.matches(observed, error.message):
        return report
    if mutation.refusal.rule is None:
        # The client rejected the changed provider. Recover just that provider under
        # the same locked scope to check the counterexample against both definitions.
        source = closure.sources[POLICY]
        parsed = parser.parse_source(compiled, source, surface=True)
        provider = elaborate.elaborate_package(
            [(source, parsed)], scopes={POLICY: closure.scopes[POLICY]}, linked_proofs=True,
            require_word_proofs=True, output_limit=packages.MAX_GENERATED_BYTES,
        )
        report.update(_replay(provider, original=original, name=mutation.name))
    return {**report, "status": "killed"}


def _check(
    root: Path, compiled: parser.Build, directory: Path, lock: Path, closure: packages.Closure,
    original: CheckedElaboration, mutation: Mutation,
) -> Report:
    try:
        _, _, outputs = packages.checked_modules(
            root, directory, lock, compiled=compiled, linked_proofs=True, closure=closure,
        )
    except HoldFastError as error:
        return _refused(mutation, error, closure, compiled, original)
    evidence = _replay(outputs, original=original, name=mutation.name)
    observation = evidence.get("observation")
    equivalent = isinstance(observation, dict) and observation.get("theorem") == "same_send"
    return {**evidence, "status": "equivalent" if equivalent else "survived"}


def _run(
    root: Path, compiled: parser.Build, directory: Path, baseline: packages.Closure, original: CheckedElaboration,
    mutation: Mutation, manifest: bytes,
) -> Report:
    changed, row = mutation.edit(baseline.sources[POLICY], original)
    project = directory / "dispatch"
    project.mkdir(parents=True)
    (project / packages.MANIFEST).write_bytes(manifest)
    (project / "Policy.hf").write_bytes(changed)
    (project / "Checks.hf").write_bytes(baseline.sources[CHECKS])
    lock = directory / "candidate.lock"
    packages.lock_package(root, directory, "dispatch", "v1", lock)
    raw, locked, name, revision = packages.read_lock(lock)
    row["lock_sha256"] = sha256_bytes(raw)
    closure = packages.resolve(directory, name, revision, cast("Report", baseline.lock["producer"]), locked=locked)
    if closure.sources != {**baseline.sources, POLICY: changed}:
        raise ValueError("mutation changed the package closure outside the selected edit")
    try:
        row.update(_check(root, compiled, directory, lock, closure, original, mutation))
    except (OSError, RuntimeError, subprocess.SubprocessError) as error:
        row.update({"status": "inconclusive", "failure": type(error).__name__, "message": str(error)})
        if isinstance(error, subprocess.TimeoutExpired):
            row["timeout_seconds"] = error.timeout
    packages.recheck_locked_inputs(root, directory, lock, raw, compiled=compiled)
    return row


def require_equivalence(path: Path, baseline: Report, equivalent: Report) -> None:
    """Compare the retained inputs and witness only after checking the two fresh units."""
    retained = read_source(path, max_bytes=65536)
    if len(retained.data) > 65536 or exceeds_nesting(retained.data, 16):
        raise ValueError("equivalence input exceeds the trial report bounds")
    prior = json.loads(retained.data, object_pairs_hook=unique_object)
    ensure_unchanged(retained)
    if (not isinstance(prior, dict) or type(prior.get("schema")) is not int or prior["schema"] != 1
            or not isinstance(prior.get("results"), dict) or prior.get("endpoint") != "locked-source-and-rocq"
            or equivalent.get("status") != "equivalent"
            or canonical_bytes(prior.get("baseline")) != canonical_bytes(baseline)
            or canonical_bytes(prior["results"].get("offline-flag")) != canonical_bytes(equivalent)):
        raise ValueError("stale or malformed mutation equivalence evidence")


def qualify(root: Path, *, replay: Path | None = None) -> Report:
    workspace = root / "examples/testing/mutation"
    frozen = {name: read_source(workspace / "dispatch" / name) for name in FROZEN}
    if {name: sha256_bytes(item.data) for name, item in frozen.items()} != FROZEN:
        raise ValueError("changed frozen dispatch package inputs")
    with tempfile.TemporaryDirectory(prefix="holdfast-mutation-") as tmp, parser.cached_build(root) as compiled:
        lock = Path(tmp) / "baseline.lock"
        packages.lock_package(root, workspace, "dispatch", "v1", lock)
        raw, baseline, outputs = packages.checked_modules(root, workspace, lock, compiled=compiled, linked_proofs=True)
        if baseline.sources != {POLICY: frozen["Policy.hf"].data, CHECKS: frozen["Checks.hf"].data}:
            raise ValueError("baseline sources changed while locking")
        evidence = _replay(outputs)
        evidence.update({"lock_sha256": sha256_bytes(raw), "inputs": FROZEN})
        results: dict[str, Report] = {}
        for mutation in TRIAL:
            try:
                row = _run(root, compiled, Path(tmp) / mutation.name, baseline, outputs[POLICY],
                           mutation, frozen[packages.MANIFEST].data)
            except (OSError, RuntimeError, subprocess.SubprocessError) as error:
                _, row = mutation.edit(baseline.sources[POLICY], outputs[POLICY])
                row.update({"status": "inconclusive", "failure": type(error).__name__, "message": str(error)})
            results[mutation.name] = row
        packages.recheck_locked_inputs(root, workspace, lock, raw, compiled=compiled)
    for snapshot in frozen.values():
        ensure_unchanged(snapshot)
    if replay is not None:
        require_equivalence(replay, evidence, results["offline-flag"])
    expected = {
        "zero-width": "killed", "zero-divisor": "killed", "overlap": "killed", "send-offline": "killed",
        "ignore-ready": "survived", "offline-flag": "equivalent", "bad-operand": "invalid",
        "expired-budget": "inconclusive",
    }
    passed = ({name: row["status"] for name, row in results.items()} == expected
              and results["bad-operand"].get("diagnostic") == package_cases.Diagnostic(
                  "type", 14, 66, module=POLICY,
              ).report()
              and results["expired-budget"].get("failure") == "TimeoutExpired"
              and results["expired-budget"].get("timeout_seconds") == 0)
    return {
        "schema": 1, "accepted": passed, "endpoint": "locked-source-and-rocq",
        "baseline": evidence, "results": results,
    }
