# SPDX-License-Identifier: Apache-2.0
"""Directional comparison of [public clauses](../../docs/language/first-release.md#public-api-evolution).

Use bounded search to propose implications or separating valuations. Only
publish them after replaying the propositions together in one kernel unit.
"""

from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from itertools import islice, product, zip_longest
from typing import cast

from toolchain import rocq_cache, smt_trial
from toolchain.contract_diff import Node, _conjuncts, _contract_roles, _name, _operator, _ungroup
from toolchain.elaborate_types import _INT_SPECS, _parse_numeric_magnitude
from toolchain.hashing import sha256_bytes

_UNKNOWN = "incomparable/unknown"
_ROLES = ("requires", "ensures", "restores", "effects")


class _UnsupportedError(ValueError):
    """The projection cannot justify a verdict for this clause."""


@dataclass(frozen=True)
class _Linear:
    """An affine term. As a predicate it denotes term <= 0."""

    constant: int = 0
    terms: tuple[tuple[int, int], ...] = ()

    def plus(self, other: "_Linear", sign: int = 1) -> "_Linear":
        coefficients = dict(self.terms)
        for idx, weight in other.terms:
            coefficients[idx] = coefficients.get(idx, 0) + sign * weight
        return _Linear(self.constant + sign * other.constant,
                       tuple(sorted((i, w) for i, w in coefficients.items() if w)))

    def row(self) -> dict[str, object]:
        return {"const": self.constant, "terms": [list(term) for term in self.terms]}

    def holds(self, values: tuple[int, ...]) -> bool:
        return self.constant + sum(values[i] * w for i, w in self.terms) <= 0

    def predicate(self) -> str:
        expr = " + ".join([f"({self.constant})", *(f"({w}) * x{i}" for i, w in self.terms)])
        return f"({expr} <= 0)"


def _bounds(kind: str) -> tuple[int, int | None]:
    if kind == "Nat":
        return 0, None
    if kind == "bool":
        return 0, 1
    if spec := _INT_SPECS.get(kind):
        return spec.min_val, spec.max_val
    raise _UnsupportedError("unsupported scalar type")


def _scalar(node: Node) -> str:
    if node["kind"] == "type" and node["arguments"] == []:
        name = _name(node)
        return "u8" if name == "byte" else name
    if node["kind"] == "modified_type" and node["modifier"] in ("ref", "in", "out", "ghost"):
        return _scalar(cast("Node", node["type"]))
    raise _UnsupportedError("unsupported binder type")


class _Projection:
    def __init__(self, declaration: Node, role: str) -> None:
        self.role = role
        self.variables: dict[str, str] = {}
        self.binders: dict[str, Node] = {}
        for param in cast("Sequence[Node]", declaration.get("parameters", [])):
            if param.get("name") is None or (key := _name(param)) in self.binders or key == "result":
                raise _UnsupportedError("ambiguous parameter")
            self.binders[key] = cast("Node", param["type"])
        if role != "requires" and declaration.get("result") is not None:
            self.binders["result"] = cast("Node", declaration["result"])

    def term(self, node: Node) -> tuple[_Linear, str]:
        node = _ungroup(node)
        if node["kind"] == "bool":
            return _Linear(int(node["value"] is True)), "bool"
        if node["kind"] == "nat":
            if len(str(node["value"])) > 64:
                raise _UnsupportedError("literal budget")
            return _Linear(_parse_numeric_magnitude(str(node["value"]))), str(node["suffix"])
        if node["kind"] == "binary" and _operator(node) == "+":
            left, lt = self.term(cast("Node", node["left"]))
            right, rt = self.term(cast("Node", node["right"]))
            if lt in ("", "Nat") and rt in ("", "Nat") and min(left.constant, right.constant) >= 0:
                return left.plus(right), "Nat"
        if node["kind"] == "unary" and _operator(node) == "-":
            val, kind = self.term(cast("Node", node["value"]))
            if not val.terms and kind != "bool":
                return _Linear(-val.constant), kind
        phase = ""
        if node["kind"] == "call":
            callee = cast("Node", node["callee"])
            args = cast("Sequence[Node]", node["arguments"])
            if callee["kind"] != "name" or len(args) != 1 or args[0]["label"] is not None:
                raise _UnsupportedError("unsupported snapshot expression")
            phase = _name(callee)
            if not ((phase == "old" and self.role != "requires") or (phase == "final" and self.role == "restores")):
                raise _UnsupportedError("unsupported call")
            node = _ungroup(cast("Node", args[0]["value"]))
        if node["kind"] != "name" or (key := _name(node)) not in self.binders:
            raise _UnsupportedError("unresolved or unsupported scalar expression")
        binder = self.binders[key]
        mode = binder.get("modifier")
        if (mode == "out" and (self.role == "requires" or phase == "old")) or (phase and key == "result"):
            raise _UnsupportedError("unavailable snapshot")
        if phase == "final" and mode != "ref":
            raise _UnsupportedError("expected a loan for final")
        if phase and mode == "ref":
            key = f"{phase}({key})"
        kind = _scalar(binder)
        self.variables[key] = kind
        return _Linear(0, ((list(self.variables).index(key), 1),)), kind

    def predicate(self, node: Node) -> Iterator[_Linear]:
        if node["kind"] == "binary":
            op = _operator(node)
            left, lt = self.term(cast("Node", node["left"]))
            right, rt = self.term(cast("Node", node["right"]))
            if lt and rt and lt != rt:
                raise _UnsupportedError("incompatible operand types")
            kind = lt or rt or "Nat"
            if kind == "bool" and (op != "==" or not lt or not rt):
                raise _UnsupportedError("unsupported Boolean comparison")
            low, high = _bounds(kind)
            for value in (left, right):
                if not value.terms and (value.constant < low or (high is not None and value.constant > high)):
                    raise _UnsupportedError("unrepresentable literal")
            if op in ("<", "<=", "=="):
                yield left.plus(right, -1).plus(_Linear(int(op == "<")))
            if op in (">", ">=", "=="):
                yield right.plus(left, -1).plus(_Linear(int(op == ">")))
            if op not in ("<", "<=", "==", ">", ">="):
                raise _UnsupportedError("unsupported predicate")
            return
        negated = node["kind"] == "unary" and _operator(node) == "!"
        term, kind = self.term(_ungroup(cast("Node", node["value"])) if negated else node)
        if kind != "bool":
            raise _UnsupportedError("expected predicate")
        yield term if negated else _Linear(1).plus(term, -1)

    def clauses(self, clauses: list[Node]) -> list[_Linear]:
        return [row for clause in clauses for part in _conjuncts(cast("Node", clause["value"]))
                for row in self.predicate(part)]

    def domain(self) -> list[_Linear]:
        rows = []
        for index, kind in enumerate(self.variables.values()):
            low, high = _bounds(kind)
            rows.append(_Linear(low, ((index, -1),)))
            if high is not None:
                rows.append(_Linear(-high, ((index, 1),)))
        return rows


def _effects(clauses: list[Node], declaration: Node, aliases: dict[str, Node]) -> tuple[set[str], set[str]]:
    if len(clauses) != 1:
        raise _UnsupportedError("a single explicit effect bound is required on each side")
    params = {_name(p): cast("Node", p["type"]).get("modifier")
              for p in cast("Sequence[Node]", declaration.get("parameters", [])) if p.get("name") is not None}
    if "owner_generics" in declaration:
        params["this"] = "ref"
    allowed: set[str] = set()
    denied: set[str] = set()
    closed = False
    budget = 128

    def expand(item: Node, target: set[str], *, alias: bool = False) -> None:
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise _UnsupportedError("effect expansion budget")
        item = _ungroup(item)
        if item["kind"] == "binary" and _operator(item) == "|":
            expand(cast("Node", item["left"]), target, alias=True)
            expand(cast("Node", item["right"]), target, alias=True)
            return
        if item["kind"] == "name":
            named = aliases.get(_name(item))
            if named is None or named["canceled_by"] is not None:
                raise _UnsupportedError("unresolved or canceling effect set")
            expand(cast("Node", named["value"]), target, alias=True)
            return
        if item["kind"] != "call" or item["arguments"] == []:
            raise _UnsupportedError("unsupported effect item")
        callee = cast("Node", item["callee"])
        if callee["kind"] != "name" or (op := _name(callee)) not in ("calls", "reads", "writes"):
            raise _UnsupportedError("unsupported effect operation")
        for arg in cast("Sequence[Node]", item["arguments"]):
            value = _ungroup(cast("Node", arg["value"]))
            if arg["label"] is not None or value["kind"] != "name":
                raise _UnsupportedError("unsupported effect target")
            name = _name(value)
            if op != "calls" and (alias or name not in params
                                  or (op == "writes" and params[name] not in ("ref", "out"))
                                  or (op == "reads" and params[name] == "out")):
                raise _UnsupportedError("invalid memory effect")
            target.add(f"{op}({name})")

    for raw in cast("Sequence[Node]", clauses[0]["values"]):
        node = _ungroup(raw)
        if node["kind"] == "unary" and _operator(node) == "!":
            expand(cast("Node", node["value"]), denied)
        else:
            closed = True
            if node["kind"] != "name" or _name(node) != "none":
                expand(node, allowed)
    if not closed or allowed & denied:
        raise _UnsupportedError("open or conflicting effect bound")
    for key, mode in params.items():
        if mode == "ref" and f"writes({key})" in allowed and f"reads({key})" not in denied:
            allowed.add(f"reads({key})")
    return allowed, denied


def _effect_rows(
    old: tuple[set[str], set[str]], new: tuple[set[str], set[str]], projection: _Projection,
) -> tuple[list[_Linear], list[_Linear]]:
    # Observe the allowed footprint and explicit policy separately. A removed
    # prohibition relaxes policy even if the direct footprint is unchanged.
    before, after = old[0], new[0]
    old_deny, new_deny = old[1], new[1]
    observations = sorted(before | after) + ["policy:" + key for key in sorted(old_deny | new_deny)]
    projection.variables = dict.fromkeys(observations, "bool")

    def restrictions(allowed: set[str], denied: set[str]) -> list[_Linear]:
        return [_Linear(0, ((idx, 1),)) for idx, key in enumerate(observations)
                if (key[7:] in denied if key.startswith("policy:") else key not in allowed)]

    return restrictions(before, old_deny), restrictions(after, new_deny)


def _entails(premises: list[_Linear], goals: list[_Linear]) -> bool:
    rows = [p.row() for p in premises]
    for goal in goals:
        if goal in premises:
            continue
        target = goal.row()
        try:
            cert = smt_trial.synthesize_farkas_cert(rows, target)
        except smt_trial.SearchTimeoutError:
            return False
        obligation = {"kind": "QFLIA", "premises": rows, "goal": target}
        if cert is None or not smt_trial.check_qf_cert_py(obligation, cert):
            return False
    return True


def _counterexample(
    variables: dict[str, str], premises: list[_Linear], goals: list[_Linear],
) -> tuple[int, ...] | None:
    constants = {abs(p.constant) for p in (*premises, *goals)} | {0, 1}
    probes = sorted({sign * n + d for n in constants for sign in (1, -1) for d in (-1, 0, 1)}, key=lambda x: (abs(x), x))
    pools = []
    for kind in variables.values():
        low, high = _bounds(kind)
        pools.append([n for n in probes if low <= n and (high is None or n <= high)])
    return next((values for values in islice(product(*pools), 4096)
                 if all(p.holds(values) for p in premises) and not all(g.holds(values) for g in goals)), None)


def _direction(
    variables: dict[str, str], premises: list[_Linear], goals: list[_Linear], proofs: list[str],
) -> dict[str, object]:
    def conjunction(rows: list[_Linear]) -> str:
        return " /\\ ".join(p.predicate() for p in rows) or "True"

    premise, goal = conjunction(premises), conjunction(goals)
    binders = " ".join(f"x{i}" for i in range(len(variables)))
    evidence: dict[str, object]
    if _entails(premises, goals):
        quantifier = f"forall {binders} : Z, " if binders else ""
        statement = f"{quantifier}({premise}) -> ({goal})"
        tactic = "intros. lia."
        evidence = {"status": "proved"}
    elif (witness := _counterexample(variables, premises, goals)) is not None:
        quantifier = f"exists {binders} : Z, " if binders else ""
        statement = f"{quantifier}({premise}) /\\ ~ ({goal})"
        tactic = "".join(f"exists ({v}). " for v in witness) + "lia."
        evidence = {"status": "refuted", "witness": dict(zip(variables, witness, strict=True))}
    else:
        return {"status": "unknown"}
    theorem = f"direction_{len(proofs)}"
    proofs.append(f"Theorem {theorem} : {statement}.\nProof. {tactic} Qed.\nPrint Assumptions {theorem}.")
    return {**evidence, "theorem": theorem, "proposition": statement}


def _compare_role(
    decl: Node, role: str, prior: list[Node], current: list[Node],
    aliases: tuple[dict[str, Node], dict[str, Node]], proofs: list[str],
) -> dict[str, object]:
    projection = _Projection(decl, role)
    if role == "effects":
        old, new = _effect_rows(_effects(prior, decl, aliases[0]), _effects(current, decl, aliases[1]), projection)
    else:
        old, new = projection.clauses(prior), projection.clauses(current)
    if len(projection.variables) > 16 or len(old) + len(new) > 64:
        raise _UnsupportedError("clause comparison budget")
    domain = projection.domain()
    forward = _direction(projection.variables, domain + old, new, proofs)
    reverse = _direction(projection.variables, domain + new, old, proofs)
    good, bad = (forward, reverse) if role == "requires" else (reverse, forward)
    verdict = _UNKNOWN
    if good["status"] == bad["status"] == "proved":
        verdict = "equivalent"
    elif good["status"] == "proved" and bad["status"] == "refuted":
        verdict = "compatible-refinement"
    elif good["status"] == "refuted" and bad["status"] == "proved":
        verdict = "breaking-strengthening" if role == "requires" else "breaking-weakening"
    bindings = [{"source": name, "binder": f"x{i}", "type": kind}
                for i, (name, kind) in enumerate(projection.variables.items())]
    return {"verdict": verdict, "variables": bindings,
            "old_implies_new": forward, "new_implies_old": reverse}


def _pairs(old: list[Node], new: list[Node]) -> Iterator[tuple[int | None, list[Node], list[Node]]]:
    # Repeated clauses also need a joint comparison. Reordering can change
    # corresponding slots without changing the conjunction.
    if max(len(old), len(new)) > 1:
        for i, (a, b) in enumerate(zip_longest(old, new), 1):
            if a != b:
                yield i, [a] if a else [], [b] if b else []
    yield None, old, new


def compare_clauses(
    before: dict[str, Node], after: dict[str, Node], old_ast: Node, new_ast: Node, *, resolution_changed: bool,
) -> dict[str, object]:
    def effect_sets(ast: Node) -> dict[str, Node]:
        definitions: dict[str, Node] = {}
        for node in cast("Sequence[Node]", ast["declarations"]):
            if node["kind"] == "effect_set":
                name = _name(node)
                if name in definitions:
                    raise ValueError(f"ambiguous effect set '{name}'")
                definitions[name] = node
        return definitions

    aliases = effect_sets(old_ast), effect_sets(new_ast)
    proofs: list[str] = []
    rows: list[dict[str, object]] = []
    for name in sorted(before.keys() & after.keys()):
        old, new = before[name], after[name]
        prior, current = _contract_roles(old.get("contracts")), _contract_roles(new.get("contracts"))
        changed_type = any(old.get(k) != new.get(k) for k in (old.keys() | new.keys()) - {"contracts", "value"})
        for role in _ROLES:
            left, right = prior.get(role, []), current.get(role, [])
            if left == right and not (role == "effects" and left and aliases[0] != aliases[1]):
                continue
            for index, a, b in _pairs(left, right):
                row: dict[str, object] = {"declaration": name, "role": role, "index": index}
                if changed_type or resolution_changed or old.get("generics", []) != [] or old.get("owner_generics", []) != []:
                    row.update(verdict=_UNKNOWN, reason="changed signature, resolution or generic context")
                elif len(rows) >= 128:
                    row.update(verdict=_UNKNOWN, reason="module comparison budget")
                else:
                    try:
                        row.update(_compare_role(old, role, a, b, aliases, proofs))
                    except _UnsupportedError as error:
                        row.update(verdict=_UNKNOWN, reason=str(error))
                rows.append(row)
    unit = "From Stdlib Require Import ZArith Lia.\nOpen Scope Z_scope.\n" + "\n".join(proofs) + "\n"
    if proofs:
        try:
            rocq_cache.replay_gallina("ContractDirections", unit, "", expected_reports=len(proofs))
        except AssertionError as error:
            raise ValueError(f"contract implication replay failed: {error}") from error
    return {"clauses": rows, "theorems": len(proofs),
            "rocqchk": "passed" if proofs else "no-proofs", "unit_sha256": sha256_bytes(unit.encode()) if proofs else None}
