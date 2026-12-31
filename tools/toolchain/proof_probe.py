# SPDX-License-Identifier: Apache-2.0
"""Fork an open [proof goal](../../docs/tooling/agent-proof-playbook.md#trying-a-proof-expression) without publishing an edit."""

import copy
import re
from collections.abc import Iterator
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Never, cast, override

from toolchain import elaborate, mathematical, parser
from toolchain.ast import MAX_SOURCE_BYTES, HoldFastError
from toolchain.elaborate_holes import (
    MAX_BRANCH_FACTS,
    FailedClause,
    HoleInspection,
    clause_observer,
)
from toolchain.elaborate_types import Node, PackageScope, _Binding, _Term
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest
from toolchain.surface_syntax import nodes

MAX_CANDIDATE_BYTES = 4096
MAX_CANDIDATES = 8
MAX_PREMISES = MAX_BRANCH_FACTS
type PremiseFilter = str | list[str]
_HOLE = re.compile(rb"\?[A-Za-z_][A-Za-z_0-9]*")
_GOAL_FIELDS = {"ok", "sourceHash", "offset", "hole", "status", "kernelReplayed", "expected", "context"}
_RESULT_FIELDS = {"candidateHash", "fits", "inferred", "missingPremise", "diagnostic"}


def checked_candidates(value: object) -> list[str]:
    if (not isinstance(value, list) or not 1 <= len(value) <= MAX_CANDIDATES
            or not all(isinstance(item, str) for item in value)):
        raise ValueError(f"expected 1 to {MAX_CANDIDATES} proof expressions")
    return cast("list[str]", value)


def checked_premises(value: object) -> PremiseFilter:
    if isinstance(value, str) and value in {"all", "established"}:
        return value
    if (not isinstance(value, list) or len(value) > MAX_PREMISES
            or not all(isinstance(item, str) and re.fullmatch("[0-9a-f]{64}", item) for item in value)
            or len(value) != len(set(value))):
        raise ValueError(f"expected 'all', 'established' or up to {MAX_PREMISES} distinct premise IDs")
    return cast("list[str]", value)


def _catalog(identity: Node, lock_hash: str | None, selection: PremiseFilter, rows: list[Node]) -> list[Node]:
    # Bind every selector to the whole ordered context, including the package lock when present.
    digest = json_digest([identity["sourceHash"], identity["offset"], lock_hash, rows])
    result: list[Node] = []
    for index, row in enumerate(rows):
        selector = json_digest([digest, index])
        selected = (selector in selection if isinstance(selection, list)
                    else selection == "all" or not row["provisional"])
        result.append({**row, "id": selector, "selected": selected})
    if isinstance(selection, list) and sum(bool(row["selected"]) for row in result) != len(selection):
        raise ValueError("unknown or stale premise ID")
    return result


def _validate_premises(response: Node, request: Node, lock_hash: str | None) -> None:
    selection = checked_premises(request["premises"])
    catalog = response["premises"]
    if response["premiseFilter"] != selection or not isinstance(catalog, list) or len(catalog) > MAX_PREMISES:
        raise ValueError("wrong proof premise selection")
    rows: list[Node] = []
    for row in catalog:
        if (not isinstance(row, dict) or row.get("kind") not in ("branch", "hypothesis")
                or not isinstance(row.get("proposition"), str) or not row["proposition"]
                or type(row.get("provisional")) is not bool or type(row.get("selected")) is not bool):
            raise ValueError("invalid proof premise")
        rows.append({k: row[k] for k in ("kind", "proposition", "provisional")})
    if catalog != _catalog(response, lock_hash, selection, rows):
        raise ValueError("invalid or stale proof premises")


def _validate_result(result: Node, candidate: str) -> None:
    diagnostic = result.get("diagnostic")
    if (result["candidateHash"] != sha256_bytes(candidate.encode("utf-8"))
            or result["fits"] is not (diagnostic is None)
            or not all(result[key] is None or isinstance(result[key], str) for key in ("inferred", "missingPremise"))
            or (diagnostic is None and result["missingPremise"] is not None)
            or (diagnostic is not None and (not isinstance(diagnostic, dict) or set(diagnostic) != {"kind", "message"}
                                            or not all(isinstance(v, str) for v in diagnostic.values())))):
        raise ValueError("invalid or stale proof observation")


def validate_probe(response: Node, request: Node, *, lock_hash: str | None = None) -> None:
    """Keep the observation bound to the requested conjecture and open source occurrence."""
    source = cast("str", request["source"]).encode("utf-8")
    offset = cast("int", request["offset"])
    hole = _HOLE.match(source, offset)
    batch = "candidates" in request
    fields = _GOAL_FIELDS | ({"results"} if batch else _RESULT_FIELDS)
    if "premises" in request:
        fields.update(("premiseFilter", "premises"))
    if (batch == ("candidate" in request)
            or set(response) != fields
            or response["ok"] is not True or response["sourceHash"] != sha256_bytes(source)
            or type(response["offset"]) is not int or response["offset"] != offset
            or hole is None or response["hole"] != hole[0].decode("ascii")
            or response["status"] != "unresolved" or response["kernelReplayed"] is not False
            or not all(isinstance(response[key], str) and response[key] for key in ("expected", "context"))):
        raise ValueError("invalid or stale proof observation")
    if "premises" in request:
        _validate_premises(response, request, lock_hash)
    if not batch:
        _validate_result(response, cast("str", request["candidate"]))
        return
    candidates = checked_candidates(request["candidates"])
    results = response["results"]
    if not isinstance(results, list) or len(results) != len(candidates):
        raise ValueError("wrong proof candidate count")
    for result, candidate in zip(results, candidates, strict=True):
        if not isinstance(result, dict) or set(result) != _RESULT_FIELDS:
            raise ValueError("invalid proof candidate result")
        _validate_result(result, candidate)


class _ObservedError(Exception):
    """Stop this diagnostic pass at the selected justification, before any export."""

    def __init__(self, result: Node) -> None:
        super().__init__()
        self.result = result


class _CapturedError(Exception):
    def __init__(self, state: _GoalState) -> None:
        super().__init__()
        self.state = state


class _Probe(elaborate._Elaborator):
    target: list[int]
    inferred: _Term | None = None
    premise: _Term | None = None
    withheld_projections: frozenset[_Term] = frozenset()

    @override
    def _fact_bool_terms(self, facts: tuple[_Binding, ...] | list[_Binding],
                         environment: dict[str, _Binding]) -> list[_Term]:
        terms = super()._fact_bool_terms(facts, environment)
        if not environment or self.withheld_projections.isdisjoint(terms):
            return terms
        # The [contract solver](elaborate_solver.py#_SolverMixin) also derives invariants
        # from live record values. Keep a fresh proof inside the candidate usable.
        proofs = [b for b in environment.values() if b.term != self.current_rec_var and self._is_prop_type(b.type)]
        hidden = self.withheld_projections.difference(super()._fact_bool_terms([*facts, *proofs], {}))
        return [term for term in terms if term not in hidden]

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
        expected = _show(renderer, names, goal)
        context = renderer._context(environment, facts, names)
        state = _GoalState(self, goal, environment, facts, assert_node, renderer, names, expected, context)
        if by_node["kind"] == "hole":
            # Unwinding restores branch facts and recursive-call guards. Detach before it starts.
            raise _CapturedError(copy.deepcopy(state))
        raise _ObservedError({"expected": expected, "context": context, **self.observe(state, by_node)})

    def observe(self, state: _GoalState, by_node: Node) -> Node:
        failures: list[FailedClause] = []
        missing = None
        diagnostic = None
        with clause_observer.set(failures):
            try:
                proof = super()._elaborate_by_expression(
                    state.goal, by_node, state.environment, state.facts, state.assertion,
                )
                self.complete(proof)
                # A probe stops before the declaration's final recursive-reference check.
                self._check_proof_recursion(proof, by_node)
            except HoldFastError as error:
                diagnostic = {"kind": error.kind, "message": error.message}
                if not error.budget_exhausted:
                    if failures and failures[0].error is error and failures[0].role == "precondition":
                        missing = _show(state.renderer, state.names, failures[0].goal)
                    elif self.premise is not None:
                        missing = _show(state.renderer, state.names, self.premise)
        return {"fits": diagnostic is None,
                "inferred": _show(state.renderer, state.names, self.inferred) if self.inferred is not None else None,
                "missingPremise": missing, "diagnostic": diagnostic}


def _show(renderer: HoleInspection, names: dict[int, str], term: _Term) -> str:
    parts: list[str] = []
    renderer._term(parts, term, names)
    return "".join(parts)


@dataclass(frozen=True, slots=True)
class _GoalState:
    checker: _Probe
    goal: _Term
    environment: dict[str, _Binding]
    facts: tuple[_Binding, ...]
    assertion: Node
    renderer: HoleInspection
    names: dict[int, str]
    expected: str
    context: str


def _select_premises(state: _GoalState, identity: Node, selection: PremiseFilter,
                     lock_hash: str | None) -> tuple[_GoalState, list[Node]]:
    """Remove a hypothesis from the proof engine and its Boolean mirror from contract checking."""
    # Discovering projections can reduce terms. Leave the captured budgets and caches intact.
    checker = copy.deepcopy(state.checker)
    holes = checker.hole_inspection.placeholders if checker.hole_inspection else {}
    renderer = HoleInspection(checker)
    indices: dict[tuple[_Term, bool], int] = {}
    projections: dict[_Term, set[int]] = {}
    bindings: dict[_Binding, int] = {}
    rows: list[Node] = []
    memo: dict[int, tuple[_Term, frozenset[int]]] = {}

    def register(proposition: _Term, proof: _Term | None = None) -> int:
        terms = (proposition,) if proof is None else (proof, proposition)
        provisional = bool(holes) and any(not checker.free(term, memo).isdisjoint(holes) for term in terms)
        key = (proposition, provisional)
        if key not in indices:
            if len(rows) >= MAX_PREMISES:
                raise checker.fail("limit", "too many local premises for proof selection")
            indices[key] = len(rows)
            rows.append({"kind": "branch" if proof is None else "hypothesis",
                         "proposition": _show(renderer, state.names, proposition),
                         "provisional": provisional})
        return indices[key]

    for binding in (*state.facts, *checker.induction_facts, *checker.call_guards, *state.environment.values(),
                    *checker.entry_env.values(), *checker.post_env.values()):
        if (binding not in bindings and binding.term != checker.current_rec_var
                and checker._is_prop_type(binding.type)):
            index = register(binding.type, binding.term)
            bindings[binding] = index
            for term in checker._fact_bool_terms(checker._expand_fact_bindings((binding,)), {}):
                projections.setdefault(term, set()).add(index)
    for term in checker.active_facts:
        if term not in projections:
            projections[term] = {register(term)}
    try:
        catalog = _catalog(identity, lock_hash, selection, rows)
    except ValueError as error:
        raise checker.fail("unsupported", str(error)) from error
    if all(row["selected"] for row in catalog):
        return state, catalog
    selected = {i for i, row in enumerate(catalog) if row["selected"]}
    hidden = {binding for binding, index in bindings.items() if index not in selected}
    filtered = copy.deepcopy(state)
    withheld = frozenset(term for term, owners in projections.items() if owners.isdisjoint(selected))
    filtered.checker.withheld_projections = withheld
    filtered.checker.active_facts = [term for term in checker.active_facts if term not in withheld]
    filtered.checker.induction_facts = tuple(b for b in checker.induction_facts if b not in hidden)
    filtered.checker.call_guards = tuple(b for b in checker.call_guards if b not in hidden)

    def visible(env: dict[str, _Binding]) -> dict[str, _Binding]:
        return {name: binding for name, binding in env.items() if binding not in hidden}

    filtered.checker.entry_env = visible(checker.entry_env)
    filtered.checker.post_env = visible(checker.post_env)
    return replace(filtered, environment=visible(state.environment),
                   facts=tuple(b for b in state.facts if b not in hidden)), catalog


@dataclass(slots=True)
class GoalSnapshot:
    """Private to one caller. No process-wide index or client-provided handle."""

    _state: _GoalState | None
    _build: parser.Build


def direct_justifications(root: object) -> Iterator[Node]:
    for item in nodes(cast("parser.Json", root)):
        if item["kind"] in {"assert", "calc_step", "proof_by"}:
            operand = item.get("value" if item["kind"] == "proof_by" else "by")
            if isinstance(operand, dict) and operand["kind"] != "block":
                yield dict(operand)


def _direct_by(root: object, span: list[int]) -> Node | None:
    return next((operand for operand in direct_justifications(root) if operand.get("span") == span), None)


def _candidate(candidate: str) -> bytes:
    proposed = candidate.encode("utf-8")
    if not proposed.strip() or len(proposed) > MAX_CANDIDATE_BYTES:
        raise HoldFastError("limit", 1, 1, "expected a nonempty proof expression of at most 4096 UTF-8 bytes")
    return proposed


def _select(source: bytes, offset: int, build: parser.Build) -> tuple[elaborate._PreparedModule, list[int]]:
    if len(source) > MAX_SOURCE_BYTES or type(offset) is not int or not 0 <= offset < len(source):
        raise HoldFastError("limit", 1, 1, "invalid source size or byte offset")
    original = elaborate._prepare_module(source, parser.parse_source(build, source, surface=True))
    site = original.elaborator.protocol.holes.get(offset)
    if site is None or _direct_by(original.root, cast("list[int]", site["span"])) is None:
        raise HoldFastError("unsupported", 1, 1, "select the '?' of a named hole directly after 'by'")
    return original, cast("list[int]", site["span"])


def _overlay(source: bytes, span: list[int], proposed: bytes,
             build: parser.Build) -> tuple[elaborate._PreparedModule, Node]:
    offset, end = span
    overlay = source[:offset] + proposed + source[end:]
    prepared = elaborate._prepare_module(overlay, parser.parse_source(build, overlay, surface=True))
    target = [offset, offset + len(proposed)]
    operand = _direct_by(prepared.root, target)
    if operand is None or any(offset <= n < target[1] for n in prepared.elaborator.protocol.holes):
        raise prepared.elaborator.fail("syntax", "expected one complete proof expression without holes")
    return prepared, operand


def _reach(prepared: elaborate._PreparedModule, target: list[int]) -> Never:
    checker = _Probe(prepared.elaborator.protocol)
    checker.module_name = prepared.name
    checker.target = target
    checker.hole_inspection = HoleInspection(checker)
    try:
        for declaration in checker.nodes(prepared.root["declarations"]):
            checker.declaration(declaration)
            checker.hole_inspection._resolved_types()
    except RecursionError as error:
        raise checker.fail("limit", "proof probe nesting exceeds the host stack bound") from error
    raise checker.fail("unsupported", "checking did not reach the selected proof expression")


def _identity(source: bytes, span: list[int]) -> Node:
    return {"ok": True, "sourceHash": sha256_bytes(source), "offset": span[0],
            "hole": source[slice(*span)].decode("ascii"), "status": "unresolved", "kernelReplayed": False}


def probe(source: bytes, offset: int, candidate: str, executable: Path) -> Node:
    """Cold single-candidate path. Elaborate the entire prefix of the replaced module."""
    proposed = _candidate(candidate)
    build = mathematical._build(executable)
    _, span = _select(source, offset, build)
    prepared, operand = _overlay(source, span, proposed, build)
    try:
        _reach(prepared, cast("list[int]", operand["span"]))
    except _ObservedError as observed:
        return {**_identity(source, span), "candidateHash": sha256_bytes(proposed), **observed.result}


def capture_goal(source: bytes, offset: int, executable: Path) -> GoalSnapshot:
    build = mathematical._build(executable)
    original, span = _select(source, offset, build)
    # Match the diagnostic budget of a full overlay, which reserves space only for other holes.
    del original.elaborator.protocol.holes[offset]
    try:
        _reach(original, span)
    except _CapturedError as captured:
        return GoalSnapshot(captured.state, build)


def release_goal(snapshot: GoalSnapshot) -> None:
    snapshot._state = None


def locked_attempt(request: Node, build: parser.Build, locked: elaborate._Elaborator,
                   ast: Node, scope: PackageScope, *, lock_hash: str) -> tuple[Node, str]:
    """Reopen exactly one checked justification with its locked imports and binder namespace."""
    source = cast("str", request["source"]).encode("utf-8")
    offset = cast("int", request["offset"])
    prepared, span = _select(source, offset, build)
    original = locked.protocol.source
    end = span[1] + len(original) - len(source)
    if (original[:offset] != source[:offset] or original[end:] != source[span[1]:]
            or _direct_by(ast, [offset, end]) is None or prepared.name != locked.module_name):
        raise ValueError("expected one named hole in place of a locked justification")
    justification = original[offset:end].decode("utf-8")

    checker = _Probe(prepared.elaborator.protocol)
    checker.target = span
    del checker.protocol.holes[offset]
    try:
        elaborate._elaborate_module(
            replace(prepared, elaborator=checker), available_modules=locked.available_modules,
            package_scope=scope, navigation=None, require_word_proofs=True, enable_zero_type_use_skip=True,
        )
    except _CapturedError as captured:
        if "candidate" not in request and "candidates" not in request:
            return {**_identity(source, span), "expected": captured.state.expected,
                    "context": captured.state.context}, justification
        snapshot = GoalSnapshot(captured.state, build)
    else:
        raise ValueError("locked probe missed the selected justification")
    try:
        result = probe_request(snapshot, request, lock_hash=lock_hash)
        validate_probe(result, request, lock_hash=lock_hash)
        return result, justification
    finally:
        release_goal(snapshot)


def _branch(state: _GoalState, proposed: bytes, build: parser.Build) -> Node:
    span = state.checker.target
    try:
        prepared, operand = _overlay(state.checker.protocol.source, span, proposed, build)
        branch = copy.deepcopy(state, {id(state.checker.protocol): prepared.elaborator.protocol})
        checker = branch.checker
        checker.target = cast("list[int]", operand["span"])
        start, end = cast("list[int]", branch.assertion["span"])
        branch.assertion.update(by=operand, span=[start, end + checker.target[1] - span[1]])
        return checker.observe(branch, operand)
    except RecursionError:
        diagnostic = {"kind": "limit", "message": "proof probe nesting exceeds the host stack bound"}
    except HoldFastError as error:
        diagnostic = {"kind": error.kind, "message": error.message}
    return {"fits": False, "inferred": None, "missingPremise": None, "diagnostic": diagnostic}


def probe_request(snapshot: GoalSnapshot, request: Node, *, lock_hash: str | None = None) -> Node:
    selection = checked_premises(request["premises"]) if "premises" in request else None
    candidates = [cast("str", request["candidate"])] if "candidate" in request else checked_candidates(request["candidates"])
    result = probe_candidates(snapshot, candidates, premises=selection, lock_hash=lock_hash)
    if "candidate" in request:
        result.update(cast("list[Node]", result.pop("results"))[0])
    return result


def probe_candidates(snapshot: GoalSnapshot, candidates: list[str], *, premises: PremiseFilter | None = None,
                     lock_hash: str | None = None) -> Node:
    state = snapshot._state
    if state is None:
        raise ValueError("proof snapshot has been released")
    proposals = [_candidate(item) for item in checked_candidates(candidates)]
    identity = _identity(state.checker.protocol.source, state.checker.target)
    if premises is not None:
        state, catalog = _select_premises(state, identity, checked_premises(premises), lock_hash)
        identity.update(premiseFilter=premises, premises=catalog)
    return {**identity, "expected": state.expected, "context": state.context,
            "results": [{"candidateHash": sha256_bytes(item), **_branch(state, item, snapshot._build)}
                        for item in proposals]}
