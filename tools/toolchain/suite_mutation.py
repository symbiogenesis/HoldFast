# SPDX-License-Identifier: Apache-2.0
"""Check [single-token mutations](../../docs/tooling/mutation-testing.md) of one standalone declaration."""

import itertools
import json
import re
import subprocess
from collections import Counter
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import cast

from toolchain import elaborate, gallina_module_name, package_cases, parser, solver_ledger
from toolchain.ast import IDENTIFIER, HoldFastError, SourceSites
from toolchain.elaborate_holes import FailedClause, clause_observer
from toolchain.elaborate_types import _INT_SPECS, CheckedElaboration, Node, runtime_site
from toolchain.guard_mutation import substitute_at
from toolchain.hashing import sha256_bytes
from toolchain.package_cases import CheckedCase
from toolchain.surface_syntax import nodes

type Report = dict[str, object]
type Observer = Callable[[CheckedCase], str | None]

_MAX_EDITS = 64
_GROUPS = (("==", "!="), ("<", "<=", ">", ">="), ("+", "-"), ("*", "/", "%"), ("&&", "||"))
_OPERATORS = {op: group for group in _GROUPS for op in group}
_REPLACE = {"<": "<=", "<=": "<", ">": ">=", ">=": ">", "==": "!=", "!=": "==",
            "+": "-", "-": "+", "*": "/", "/": "%", "%": "/", "&&": "||", "||": "&&"}
_NUMBER = re.compile(r"[0-9](?:_?[0-9])*(?:[ui](?:8|16|32|64)|usize)?")
_SCALARS = {"Nat", "bool", *_INT_SPECS}


@dataclass(frozen=True)
class Edit:
    before: str
    after: str
    occurrence: int = 1


@dataclass(frozen=True)
class Mutation:
    function: str
    limit: int = 16
    edits: tuple[Edit, ...] = ()


def _edit(item: object) -> Edit:
    if not isinstance(item, dict) or item.keys() - {"before", "after", "occurrence"}:
        raise ValueError("each mutation edit takes before, after and optional occurrence")
    before, after = item.get("before"), item.get("after")
    occurrence = item.get("occurrence", 1)
    if type(occurrence) is not int or occurrence < 1:
        raise ValueError("mutation occurrence must be a positive integer")
    if (not isinstance(before, str) or not isinstance(after, str) or before == after
            or not all(IDENTIFIER.fullmatch(t) or _NUMBER.fullmatch(t) or t in _OPERATORS for t in (before, after))):
        raise ValueError("mutation edits require two different single tokens")
    if _OPERATORS.get(before) != _OPERATORS.get(after):
        raise ValueError("mutation edits must preserve the operator group or replace an operand")
    return Edit(before, after, occurrence)


def parse(row: Report) -> Mutation:
    """Read only the mutation-specific fields of a case."""
    function = row.get("function")
    if unknown := row.keys() - {"function", "limit", "edits"}:
        raise ValueError(f"unknown mutation fields: {', '.join(sorted(unknown))}")
    if not isinstance(function, str) or not IDENTIFIER.fullmatch(function):
        raise ValueError("mutation requires a function name")
    if "edits" in row:
        items = row["edits"]
        if "limit" in row or not isinstance(items, list) or not 1 <= len(items) <= _MAX_EDITS:
            raise ValueError(f"use 1..{_MAX_EDITS} mutation edits without limit")
        edits = tuple(map(_edit, items))
        if len(set(edits)) != len(edits):
            raise ValueError("duplicate mutation edit")
        return Mutation(function, edits=edits)
    limit = row.get("limit", 16)
    if type(limit) is not int or not 1 <= limit <= _MAX_EDITS:
        raise ValueError(f"mutation limit must be an integer in 1..{_MAX_EDITS}")
    return Mutation(function, limit)


@dataclass(frozen=True)
class Site:
    start: int
    end: int
    before: str
    representation: str

    def replacements(self) -> tuple[str, ...]:
        if self.before in _REPLACE:
            return (_REPLACE[self.before],)
        if self.representation == "bool":
            return tuple(token for token in ("false", "true") if token != self.before)
        suffix = "" if self.representation == "Nat" else self.representation
        zero = re.fullmatch(r"0(?:_?0)*(?:[ui](?:8|16|32|64)|usize)?", self.before)
        return (("1" if zero else "0") + suffix,)


# Traverse executable positions only. Proof statements, loop clauses, types,
# pattern binders, assignment targets and callees never supply candidate sites.
_CHILDREN = {
    "block": ("statements",), "if": ("condition", "then", "else"),
    "if_expression": ("condition", "then", "else"), "while": ("condition", "body"),
    "binary": ("left", "right"), "call": ("arguments",), "index": ("index",),
    "tuple": ("values",), "comparison_chain": ("operands",),
    **dict.fromkeys(("expression_body", "return", "let", "var", "typed_local", "assignment",
                     "expression_statement", "argument", "unary", "group"), ("value",)),
}


def _name(node: Node) -> str:
    name = node.get("name")
    return str(name.get("text", "")) if isinstance(name, dict) else ""


def _sites(source: bytes, checked: CheckedElaboration, declaration: Node) -> list[Site]:
    parameters = {_name(p): _name(cast("Node", p["type"])) for p in cast("list[Node]", declaration["parameters"])}

    def representation(node: Node) -> str:
        key = runtime_site(node)
        if (resolved := checked.runtime.value_types.get(key)) is not None:
            return resolved
        if key[0] == "nat":
            return checked.contextual_literal_types.get(key[1], str(node["suffix"]) or "Nat")
        if key[0] == "bool":
            return "bool"
        if key[0] == "name":
            return parameters.get(_name(node), "")
        return ""

    def walk(value: object) -> Iterator[Site]:
        if isinstance(value, list):
            for child in value:
                yield from walk(child)
        elif isinstance(value, dict):
            kind, start, end = runtime_site(value)
            if kind == "binary":
                operator = value["operator"]
                symbol = operator["text"]
                if symbol in _OPERATORS:
                    operand = representation(value["left"]) or representation(value["right"])
                    result = "bool" if symbol not in {"+", "-", "*", "/", "%"} else operand
                    if operand in _SCALARS:
                        yield Site(*operator["span"], symbol, f"({operand}, {operand}) -> {result}")
            elif kind in {"bool", "name", "nat"}:
                token = source[start:end].decode()
                resolved = representation(value)
                if resolved in _SCALARS and (IDENTIFIER.fullmatch(token) or _NUMBER.fullmatch(token)):
                    yield Site(start, end, token, resolved)
            for child_key in _CHILDREN.get(kind, ()):
                yield from walk(value.get(child_key))

    body = declaration["body"] if declaration["kind"] == "function" else declaration["value"]
    return sorted(walk(body), key=lambda site: site.start)


def _select(spec: Mutation, sites: list[Site]) -> list[tuple[Site, str]]:
    if not spec.edits:
        return [(site, after) for site in sites for after in site.replacements()][:spec.limit]
    selected = []
    for edit in spec.edits:
        matches = [site for site in sites if site.before == edit.before]
        if len(matches) < edit.occurrence:
            raise ValueError(f"{spec.function} has no eligible {edit.before!r} occurrence {edit.occurrence}")
        selected.append((matches[edit.occurrence - 1], edit.after))
    return selected


def _refusal(error: HoldFastError, failures: list[FailedClause], *, assertion: bool = False) -> Report:
    clause = next((f for f in failures if f.error is error), None)
    diagnostic = package_cases.Diagnostic(error.kind, error.line, error.column, rule=error.rule,
                                          clause=clause.authored_name() if clause else None).report()
    result: Report = {"status": "invalid", "endpoint": "source-diagnostic", "diagnostic": diagnostic,
                      "detail": f"{error.line}:{error.column} {error.message}"}
    if error.budget_exhausted or error.unknown_obligation or error.kind not in {"name", "type", "syntax", "inference"}:
        reason = "budget" if error.budget_exhausted else "unknown-obligation" if error.unknown_obligation else error.kind
        result.update(status="inconclusive", failure=reason)
    elif error.kind == "type" and (error.rule is not None or clause is not None or assertion):
        detection = "proof"
        if error.rule is not None:
            detection = error.rule.value.split(".")[0]
        elif clause is not None and clause.role == "representability":
            detection = "refinement"
        result.update(status="killed", detection=detection)
    if clause is not None:
        diagnostic.update(role=clause.role, span=list(clause.span))
    elif assertion and error.source_span is not None:
        diagnostic.update(role="assertion", span=list(error.source_span))
    return result


def _output(build: CheckedCase) -> CheckedElaboration:
    checked, = build.outputs.values()
    if (build.sources != {checked.module: build.inputs}
            or checked.source_sha256 != sha256_bytes(build.inputs) or checked.proof_unit is not None):
        raise ValueError("mutation testing requires one checked standalone source")
    return checked


def _boolean_witness(compiled: parser.Build, declaration: Node, original: CheckedCase,
                     changed: CheckedCase) -> tuple[str, Report] | None:
    """Search with the evaluator. The generated theorem must replay against both emitted units."""
    parameters = cast("list[Node]", declaration["parameters"])
    contracts = cast("list[Node]", declaration["contracts"])
    effects = [c for c in contracts if c["kind"] == "effects"]
    if (any(c["kind"] != "effects" and c.get("role") != "ensures" for c in contracts)
            or (declaration["kind"] == "function" and not effects)
            or any(_name(v) != "none" for c in effects for v in cast("list[Node]", c["values"]))
            or declaration["generics"]
            or len(parameters) > 4 or _name(cast("Node", declaration["result"])) != "bool"
            or any(_name(cast("Node", p["type"])) != "bool" or p.get("grade") for p in parameters)):
        return None
    name = _name(declaration)
    functions = []
    for prefix, build in (("Original", original), ("Changed", changed)):
        checked = _output(build)
        matches = [s for s in solver_ledger.math_exports(checked.gallina)
                   if re.fullmatch(rf"holdfast_d[0-9]+_{re.escape(name)}", s)]
        if len(matches) != 1:
            return None
        functions.append(f"{prefix}.{gallina_module_name(checked.module)}.{matches[0]}")
    left, right = functions

    def result(build: CheckedCase, args: tuple[str, ...]) -> bool:
        call = f"{name}({', '.join(args)})"
        value = elaborate.evaluate(build.inputs, json.loads(_output(build).syntax), call, "bool",
                                   parse=lambda data: parser.parse_source(compiled, data, surface=True))
        return bool(value.value)

    for inputs in itertools.product(("false", "true"), repeat=len(parameters)):
        before, after = result(original, inputs), result(changed, inputs)
        if before != after:
            arguments = " ".join(inputs) or "tt"
            return (
                f"Theorem different_result : {left} {arguments} = {str(before).lower()} /\\ "
                f"{right} {arguments} = {str(after).lower()}.\nProof. split; reflexivity. Qed.\n",
                {"theorem": "different_result", "arguments": [v == "true" for v in inputs],
                 "before": before, "after": after},
            )
    variables = [f"x{i}" for i in range(len(parameters))]
    arguments = " ".join(variables) or "tt"
    binder = f"({arguments} : bool)" if variables else ""
    proof = f"destruct {', '.join(variables)}; " if variables else ""
    return (
        f"Theorem same_result {binder} : {left} {arguments} = {right} {arguments}.\n"
        f"Proof. {proof}reflexivity. Qed.\n",
        {"theorem": "same_result", "cases": 1 << len(parameters)},
    )


class AssumptionError(ValueError):
    """Unresolved solver obligations cannot establish a mutation result."""


def _replay(build: CheckedCase, *, original: CheckedCase | None = None,
            witness: tuple[str, Report] | None = None) -> Report:
    checked = _output(build)
    module = gallina_module_name(checked.module)
    if solver_ledger.ledger(checked.gallina):
        raise AssumptionError(f"{module} has unresolved solver obligations")
    prefix = "Original" if original is None else "Changed"
    units = {f"{prefix}.v": checked.gallina}
    imports = [prefix]
    exports = (*solver_ledger.math_exports(checked.gallina), *solver_ledger.word_exports(checked.gallina))
    claims = [f"{prefix}.{module}.{name}" for name in exports]
    if witness is not None and original is not None:
        theorem, observation = witness
        solver_ledger.check_kernel_profile(theorem)
        units["Original.v"] = _output(original).gallina
        units["Observation.v"] = f"Require Changed Original.\n{theorem}"
        imports.extend(("Original", "Observation"))
        claims.append(f"Observation.{observation['theorem']}")
    report = package_cases._replay(units, imports, claims, endpoint="emitted-gallina")
    if report.get("kernel_assumptions") != []:
        raise AssumptionError(f"{module} has no clean assumption audit")
    return report


def _check(root: Path, compiled: parser.Build, original: CheckedCase, declaration: Node,
           source: bytes, observe: Observer) -> Report:
    failures: list[FailedClause] = []
    # The source case checks the supplied bytes in memory. No edited source is published.
    case = package_cases.Case("mutant", "replay", Path("mutant.hf"), None, None, None, None)
    try:
        with clause_observer.set(failures):
            build = CheckedCase.check(root, compiled, case, source)
    except HoldFastError as error:
        # Standalone theorem assertions lack the inline assertion observer.
        # Bind the exact failing span to a frozen assertion, never a subexpression.
        assertion = (error.kind == "type" and error.source_span is not None and error.rule is None
                     and any(n["kind"] == "assert" and n["span"] == list(error.source_span)
                             for n in nodes(parser.parse_source(compiled, source, surface=True))))
        return _refusal(error, failures, assertion=assertion)
    witness = _boolean_witness(compiled, declaration, original, build)
    report = _replay(build, original=original, witness=witness)
    report.update(status="survived", detail="All selected checks passed")
    if witness is not None:
        observation = witness[1]
        report["observation"] = observation
        if observation["theorem"] == "same_result":
            report.update(status="equivalent", detail="Rocq proved equal results for every Boolean input")
        else:
            report["detail"] = (f"Result changed for {observation['arguments']} "
                                f"from {observation['before']} to {observation['after']}")
    if (failure := observe(build)) is not None:
        report.update(status="killed", detection="runtime", detail=failure, endpoint="runtime-observation")
    return report


def run(spec: Mutation, root: Path, compiled: parser.Build, build: CheckedCase, observe: Observer) -> Report:
    """Require a passing baseline, then replay the same checks on each independent edit."""
    checked = _output(build)
    declarations = [d for d in json.loads(checked.syntax)["ast"]["declarations"]
                    if d["kind"] in {"definition", "function"} and _name(d) == spec.function]
    if len(declarations) != 1:
        raise ValueError(f"mutation requires exactly one definition or function named {spec.function}")
    declaration, = declarations
    selected = _select(spec, _sites(build.inputs, checked, declaration))
    if not selected:
        raise ValueError(f"no eligible mutation sites in {spec.function}")
    baseline = _replay(build)
    baseline["source_sha256"] = checked.source_sha256
    if (failure := observe(build)) is not None:
        raise ValueError(f"mutation baseline failed: {failure}")
    positions = SourceSites(build.inputs)
    rows: list[Report] = []
    for site, replacement in selected:
        source = substitute_at(build.inputs, site.start, site.before.encode(), replacement.encode())
        position = positions.at(site.start)
        try:
            result = _check(root, compiled, build, declaration, source, observe)
        except (HoldFastError, OSError, RuntimeError, TypeError, ValueError, subprocess.SubprocessError) as error:
            result = {"status": "inconclusive", "failure": type(error).__name__, "detail": str(error)}
            if isinstance(error, subprocess.TimeoutExpired):
                result["timeout_seconds"] = error.timeout
        rows.append({
            "declaration": f"{checked.module}.{spec.function}", "declaration_span": declaration["span"],
            "line": position.line, "column": position.column, "span": [site.start, site.end],
            "before": site.before, "after": replacement, "representation": site.representation,
            "source_sha256": sha256_bytes(source), **result,
        })
    counts = Counter(str(row["status"]) for row in rows)
    summary = ", ".join(f"{counts[k]} {k}" for k in ("killed", "equivalent", "survived", "invalid", "inconclusive"))
    failed = next((r for r in rows if r["status"] not in {"killed", "equivalent"}), None)
    if failed is not None:
        summary += (f". {spec.function} at {failed['line']}:{failed['column']} "
                    f"{failed['before']} -> {failed['after']} {failed['status']}. {failed['detail']}")
    return {"endpoint": "proof-aware-mutation", "passed": failed is None, "detail": summary,
            "baseline": baseline, "mutants": rows, "counts": dict(counts)}
