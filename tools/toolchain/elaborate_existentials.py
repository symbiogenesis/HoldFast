# SPDX-License-Identifier: Apache-2.0
"""Constructive introduction and elimination of existentials in proof blocks."""

from typing import TYPE_CHECKING, cast

from toolchain.elaborate_types import Node, _app, _apps, _Binding, _constant, _Term, _term

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


def introduce(
    elab: _Elaborator, goal: _Term, value: Node, environment: dict[str, _Binding],
    facts: tuple[_Binding, ...], site: Node,
) -> _Term:
    """Check each witness at the domain instantiated by its predecessors."""
    unwrapped = elab._unwrap_group(value)
    parts = [value]
    if unwrapped["kind"] == "tuple" and elab.whnf(goal.args[1].args[1]).kind == "ex":
        parts = elab.nodes(unwrapped["values"])
    layers: list[tuple[_Term, _Term, _Term]] = []
    for part in parts:
        current = elab.whnf(goal)
        if current.kind != "ex":
            raise elab.fail("type", "too many witnesses for the existential proposition", part)
        domain, predicate = current.args
        witness = elab.check(part, domain, environment)
        layers.append((domain, predicate, witness))
        goal = elab.substitute(predicate.args[1], cast("int", predicate.value), witness)
    proof = elab._prove_proposition(goal, environment, facts, site)
    for domain, predicate, witness in reversed(layers):
        proof = _term("ex_intro", domain, predicate, witness, proof)
    return proof


class ExistentialScope:
    """Keep the continuation for each opened proof until the enclosing goal is proved."""

    def __init__(self, goal: _Term) -> None:
        self.goal = goal
        self.layers: list[tuple[_Binding, _Term, _Term]] = []

    def unpack(
        self, elab: _Elaborator, statement: Node, environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
    ) -> tuple[dict[str, _Binding], _Binding | None]:
        value = elab.node(statement["value"])
        source = elab._unwrap_group(value)
        if source["kind"] == "quantifier" and source["quantifier"] == "exists":
            proposition = elab.asserted_proposition(source, environment)
            binding = _Binding(elab._prove_proposition(proposition, environment, facts, value), proposition)
        else:
            binding = elab.expression(value, environment)
            result = elab.whnf(binding.type)
            while result.kind == "pi" and elab._is_prop_type(result.args[0]):
                result = elab.whnf(result.args[1])
            if result.kind != "ex":
                return elab.local(statement, environment, pattern_value=binding), None
            while (signature := elab.whnf(binding.type)).kind == "pi":
                premise = elab._prove_proposition(signature.args[0], environment, facts, value)
                binding = _Binding(
                    _app(binding.term, premise),
                    elab.substitute(signature.args[1], cast("int", signature.value), premise),
                )
        pattern = elab.node(statement["pattern"])
        if pattern["kind"] != "tuple_pattern":
            raise elab.fail("type", "expected a tuple of witnesses followed by evidence", pattern)
        items = elab.nodes(pattern["patterns"])
        extended = dict(environment)
        seen: set[str] = set()
        for index, item in enumerate(items):
            elab.site = item
            if item["kind"] not in {"binding_pattern", "wildcard_pattern"}:
                raise elab.fail("type", "a witness or its evidence needs a name or '_'", item)
            names = elab._parse_pattern(item, seen).names
            if index < len(items) - 1:
                current = elab.whnf(binding.type)
                if current.kind != "ex":
                    raise elab.fail("type", "too many witness names for the existential proposition", item)
                domain, predicate = current.args
                witness = elab.fresh(domain)
                instance = elab.substitute(predicate.args[1], cast("int", predicate.value), witness)
                evidence = elab.fresh(instance)
                self.layers.append((_Binding(binding.term, current), witness, evidence))
                binding = _Binding(evidence, instance)
                local = _Binding(witness, domain)
            else:
                local = binding
            for name in names:
                elab.bind_local(extended, name, local)
        return extended, binding

    def close(self, elab: _Elaborator, proof: _Term) -> _Term:
        free_goal = elab.free(self.goal) if self.layers else set()
        for source, witness, evidence in reversed(self.layers):
            if witness.value in free_goal or evidence.value in free_goal:
                raise elab.fail("type", "an existential witness cannot escape its proof")
            continuation = elab.wrap("lam", [witness, evidence], proof)
            proof = _apps(_constant("ExInd"), *source.type.args, self.goal, continuation, source.term)
        return proof
