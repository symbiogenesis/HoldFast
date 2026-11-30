# SPDX-License-Identifier: Apache-2.0
"""Find and certify reordered closed equality statements for package review."""

from __future__ import annotations

import re
from dataclasses import dataclass
from itertools import permutations

from toolchain.hashing import sha256_bytes

_NAT = "Corelib.Init.Datatypes.nat"
_BOOL = "Corelib.Init.Datatypes.bool"
_UNIT = "Corelib.Init.Datatypes.unit"
_EQ = "@Corelib.Init.Logic.eq"
_ADD = "@Corelib.Init.Nat.add"
_CARRIERS = {_NAT, _BOOL, _UNIT}
_VARIABLE = re.compile(r"holdfast_v[0-9]+|_")
_NUMERAL = re.compile(r"[0-9]{1,64}")
_MAX_BINDERS = 5
_MAX_STATEMENT = 2048
_MAX_DEPTH = 32

type Syntax = str | tuple[Syntax, ...]
type Expression = tuple[str, tuple[Expression, ...]]


@dataclass(frozen=True)
class EqualityStatement:
    source: str
    carriers: tuple[str, ...]
    order: tuple[int, ...]
    reversed: bool
    fingerprint: str


def _parse(tokens: list[str], depth: int = 0) -> Syntax:
    if depth == _MAX_DEPTH or not tokens:
        raise ValueError("unclosed or deeply nested statement")
    head = tokens.pop()
    if head == ")":
        raise ValueError("unexpected closing parenthesis")
    if head != "(":
        return head
    parts: list[Syntax] = []
    while tokens and tokens[-1] != ")":
        parts.append(_parse(tokens, depth + 1))
    if not tokens:
        raise ValueError("unclosed parenthesis")
    tokens.pop()
    return tuple(parts)


def _expression(node: Syntax, carrier: str, environment: dict[str, tuple[int, str]]) -> Expression:
    if isinstance(node, str):
        if node in environment and environment[node][1] == carrier:
            return f"bound:{environment[node][0]}", ()
        if carrier == _BOOL and node in {"true", "false", "Corelib.Init.Datatypes.true", "Corelib.Init.Datatypes.false"}:
            return node.rsplit(".", 1)[-1], ()
        if carrier == _UNIT and node in {"tt", "Corelib.Init.Datatypes.tt"}:
            return "tt", ()
    elif len(node) == 3 and carrier == _NAT:
        head, left, right = node
        if isinstance(head, str) and _NUMERAL.fullmatch(head) and left == ":" and right == _NAT:
            return f"nat:{int(head)}", ()
        if head == _ADD:
            a, b = _expression(left, carrier, environment), _expression(right, carrier, environment)
            return b if a == ("nat:0", ()) else ("add", (a, b))
    raise ValueError("unsupported equality operand")


def fingerprint(statement: str) -> EqualityStatement | None:
    """Canonicalize simple closed equalities up to binder permutation and symmetry."""
    if len(statement) > _MAX_STATEMENT:
        return None
    tokens = re.findall(r"\(|\)|[^\s()]+", statement)[::-1]
    try:
        node = _parse(tokens)
        parameters: list[tuple[str, str]] = []
        while isinstance(node, tuple) and len(node) == 4 and node[0] == "forall" and node[2] == ",":
            binder = node[1]
            if not isinstance(binder, tuple) or len(binder) != 3 or binder[1] != ":":
                return None
            name, _, carrier = binder
            if (not isinstance(name, str) or not _VARIABLE.fullmatch(name) or
                    not isinstance(carrier, str) or carrier not in _CARRIERS or len(parameters) == _MAX_BINDERS):
                return None
            parameters.append((name, carrier))
            node = node[3]
        if tokens or not isinstance(node, tuple) or len(node) != 4 or node[0] != _EQ:
            return None
        _, carrier, left, right = node
        if not isinstance(carrier, str) or carrier not in _CARRIERS:
            return None
        binders = tuple(kind for _, kind in parameters)
        canonical_binders = tuple(sorted(binders))
        names = [name for name, _ in parameters if name != "_"]
        if len(set(names)) != len(names):
            return None
        best: tuple[Expression, Expression] | None = None
        selected_order: tuple[int, ...] = ()
        reverse = False
        for order in permutations(range(len(parameters))):
            if tuple(binders[index] for index in order) != canonical_binders:
                continue
            environment = {parameters[index][0]: (rank, binders[index]) for rank, index in enumerate(order)
                           if parameters[index][0] != "_"}
            a, b = _expression(left, carrier, environment), _expression(right, carrier, environment)
            ordered = min((a, b), (b, a))
            if best is None or ordered < best:
                best, selected_order, reverse = ordered, order, b < a
        digest = sha256_bytes(repr((canonical_binders, carrier, best)).encode("ascii"))
        return EqualityStatement(statement, binders, selected_order, reverse, digest)
    except ValueError:
        return None


def equivalence(name: str, baseline: EqualityStatement, candidate: EqualityStatement) -> str:
    """Emit the two proof directions for a candidate hit for kernel replay."""
    if baseline.fingerprint != candidate.fingerprint:
        raise ValueError("mismatched theorem fingerprints")

    def direction(source: EqualityStatement, target: EqualityStatement) -> str:
        binders = "".join(f" (a{index} : {carrier})" for index, carrier in enumerate(target.carriers))
        alignment = dict(zip(source.order, target.order, strict=True))
        arguments = "".join(f" a{alignment[index]}" for index in range(len(source.carriers)))
        term = f"(@proof{arguments})" if arguments else "proof"
        if source.reversed != target.reversed:
            term = f"(@Corelib.Init.Logic.eq_sym _ _ _ {term})"
        return f"(fun (proof : {source.source}){binders} => {term})"

    return (
        f"Definition {name} : ({baseline.source}) <-> ({candidate.source}) :=\n"
        f"  Corelib.Init.Logic.conj {direction(baseline, candidate)}\n                         {direction(candidate, baseline)}.\n"
    )
