# SPDX-License-Identifier: Apache-2.0
"""Try one [proof expression](../../docs/tooling/agent-proof-playbook.md#trying-a-proof-expression) without publishing an edit."""

import re
from pathlib import Path
from typing import cast, override

from toolchain import elaborate, mathematical, parser
from toolchain.ast import MAX_SOURCE_BYTES, HoldFastError
from toolchain.elaborate_holes import FailedClause, HoleInspection, clause_observer
from toolchain.elaborate_types import Node, _Binding, _Term
from toolchain.hashing import sha256_bytes
from toolchain.surface_syntax import nodes

MAX_CANDIDATE_BYTES = 4096
_HOLE = re.compile(rb"\?[A-Za-z_][A-Za-z_0-9]*")


def validate_probe(response: Node, request: Node) -> None:
    """Keep the observation bound to the requested conjecture and open source occurrence."""
    source = cast("str", request["source"]).encode("utf-8")
    offset = cast("int", request["offset"])
    hole = _HOLE.match(source, offset)
    candidate = cast("str", request["candidate"]).encode("utf-8")
    diagnostic = response.get("diagnostic")
    if (set(response) != {"ok", "sourceHash", "candidateHash", "offset", "hole", "status", "kernelReplayed",
                          "expected", "context", "fits", "inferred", "missingPremise", "diagnostic"}
            or response["sourceHash"] != sha256_bytes(source) or response["candidateHash"] != sha256_bytes(candidate)
            or type(response["offset"]) is not int or response["offset"] != offset
            or hole is None or response["hole"] != hole[0].decode("ascii")
            or response["status"] != "unresolved" or response["kernelReplayed"] is not False
            or response["fits"] is not (diagnostic is None)
            or not all(isinstance(response[key], str) and response[key] for key in ("expected", "context"))
            or not all(response[key] is None or isinstance(response[key], str) for key in ("inferred", "missingPremise"))
            or (diagnostic is None and response["missingPremise"] is not None)
            or (diagnostic is not None and (not isinstance(diagnostic, dict) or set(diagnostic) != {"kind", "message"}
                                            or not all(isinstance(v, str) for v in diagnostic.values())))):
        raise ValueError("invalid or stale proof observation")


class _ObservedError(Exception):
    """Stop this diagnostic pass at the selected justification, before any export."""

    def __init__(self, result: Node) -> None:
        super().__init__()
        self.result = result


class _Probe(elaborate._Elaborator):
    target: list[int]
    inferred: _Term | None = None
    premise: _Term | None = None

    @override
    def expression(self, node: Node, environment: dict[str, _Binding], *, standalone_call: bool = False) -> _Binding:
        binding = super().expression(node, environment, standalone_call=standalone_call)
        if node.get("span") == self.target:
            self.inferred = binding.type
        return binding

    @override
    def _prove_proposition(
        self, goal: _Term, environment: dict[str, _Binding], facts: tuple[_Binding, ...], node: Node,
        *, allow_refl: bool = True, include_env: bool = True, split_depth: int = 0,
    ) -> _Term:
        # Implicit proof arguments can fail speculatively. Retain a premise only for
        # an unsuccessful attempt at the selected expression itself.
        try:
            proof = super()._prove_proposition(goal, environment, facts, node, allow_refl=allow_refl,
                                               include_env=include_env, split_depth=split_depth)
        except HoldFastError:
            if node.get("span") == self.target:
                self.premise = goal
            raise
        if node.get("span") == self.target:
            self.premise = None
        return proof

    @override
    def _elaborate_by_expression(
        self, goal: _Term, by_node: Node, environment: dict[str, _Binding], facts: tuple[_Binding, ...],
        assert_node: Node,
    ) -> _Term:
        if by_node["span"] != self.target:
            return super()._elaborate_by_expression(goal, by_node, environment, facts, assert_node)
        renderer = HoleInspection(self)
        names = renderer._names(environment)

        def show(term: _Term) -> str:
            parts: list[str] = []
            renderer._term(parts, term, names)
            return "".join(parts)

        expected = show(goal)
        context = renderer._context(environment, facts, names)
        failures: list[FailedClause] = []
        missing = None
        diagnostic = None
        with clause_observer.set(failures):
            try:
                proof = super()._elaborate_by_expression(goal, by_node, environment, facts, assert_node)
                self.complete(proof)
            except HoldFastError as error:
                diagnostic = {"kind": error.kind, "message": error.message}
                if failures and failures[0].error is error and failures[0].role == "precondition":
                    missing = show(failures[0].goal)
                elif self.premise is not None:
                    missing = show(self.premise)
        raise _ObservedError({"expected": expected, "context": context, "fits": diagnostic is None,
                              "inferred": show(self.inferred) if self.inferred is not None else None,
                              "missingPremise": missing, "diagnostic": diagnostic})


def _direct_by(root: object, span: list[int]) -> bool:
    for item in nodes(cast("parser.Json", root)):
        if item["kind"] in {"assert", "calc_step", "proof_by"}:
            operand = item.get("value" if item["kind"] == "proof_by" else "by")
            if isinstance(operand, dict) and operand.get("span") == span:
                return True
    return False


def probe(source: bytes, offset: int, candidate: str, executable: Path) -> Node:
    """Bind a diagnostic to the original UTF-8 occurrence and one complete replacement expression."""
    proposed = candidate.encode("utf-8")
    if not proposed.strip() or len(proposed) > MAX_CANDIDATE_BYTES:
        raise HoldFastError("limit", 1, 1, "expected a nonempty proof expression of at most 4096 UTF-8 bytes")
    if len(source) > MAX_SOURCE_BYTES or type(offset) is not int or not 0 <= offset < len(source):
        raise HoldFastError("limit", 1, 1, "invalid source size or byte offset")
    build = mathematical._build(executable)
    original = elaborate._prepare_module(source, parser.parse_source(build, source, surface=True))
    site = original.elaborator.protocol.holes.get(offset)
    if site is None or not _direct_by(original.root, cast("list[int]", site["span"])):
        raise HoldFastError("unsupported", 1, 1, "select the '?' of a named hole directly after 'by'")
    end = cast("list[int]", site["span"])[1]
    overlay = source[:offset] + proposed + source[end:]
    prepared = elaborate._prepare_module(overlay, parser.parse_source(build, overlay, surface=True))
    target = [offset, offset + len(proposed)]
    checker = _Probe(prepared.elaborator.protocol)
    if not _direct_by(prepared.root, target) or any(offset <= n < target[1] for n in checker.protocol.holes):
        raise checker.fail("syntax", "expected one complete proof expression without holes")
    checker.module_name = prepared.name
    checker.target = target
    checker.hole_inspection = HoleInspection(checker)
    try:
        for declaration in checker.nodes(prepared.root["declarations"]):
            checker.declaration(declaration)
            checker.hole_inspection._resolved_types()
    except _ObservedError as observed:
        return {"ok": True, "sourceHash": sha256_bytes(source), "candidateHash": sha256_bytes(proposed),
                "offset": offset, "hole": source[offset:end].decode("ascii"), "status": "unresolved",
                "kernelReplayed": False, **observed.result}
    raise checker.fail("unsupported", "checking did not reach the selected proof expression")
