# SPDX-License-Identifier: Apache-2.0
"""Project the two [lower bound searches](../../stdlib/sequences/word-search/WordSearch.hf) at the surface AST boundary.

The projection accepts the reviewed algorithm and its three single-edit controls.
Counterexamples exercise individual loop obligations. They carry no proof authority.
"""

from collections.abc import Sequence
from dataclasses import dataclass
from typing import Literal, cast

from toolchain import elaborate_types, parser
from toolchain.ast import SourceSites
from toolchain.elaborate_search import _SEARCH_PRELUDE
from toolchain.elaborate_types import _INT_SPECS
from toolchain.hashing import sha256_bytes
from toolchain.surface_syntax import nodes, strip_spans

SOURCE = "stdlib/sequences/word-search/WordSearch.hf"
MUTATIONS = {
    "overflow": (b"lo + (hi - lo) / 2usize", b"(lo + hi) / 2usize"),
    "off-by-one": (b"hi = mid;", b"hi = mid - 1usize;"),
    "stall": (b"lo = mid + 1usize;", b"lo = mid;"),
}
_MAX = _INT_SPECS["usize"].max_val
_FUNCTIONS = (("LowerBoundI64", "i64"), ("LowerBoundUsize", "usize"))
_MID = "lo + (hi - lo) / 2usize"
_SUM_MID = "(lo + hi) / 2usize"
_NEXT = "mid + 1usize"
_PREVIOUS = "mid - 1usize"
_FORMS = ((_MID, _NEXT, "mid"), (_SUM_MID, _NEXT, "mid"), (_MID, _NEXT, _PREVIOUS), (_MID, "mid", "mid"))

type Node = dict[str, parser.Json]


def word_prelude() -> bytes:
    """Build the [represented search](../rocq/lower_bound_words.v) dependency from the elaborator's definitions."""
    source = (
        f"{elaborate_types._PRELUDE}\n{elaborate_types._WORD_SPAN_PRELUDE}\n"
        f"{elaborate_types._EXTENT_PRELUDE}\n{elaborate_types._WORD_REPLAY_PRELUDE}\n"
        f"{elaborate_types._MIDPOINT_PRELUDE}\n{_SEARCH_PRELUDE}"
    )
    return source.encode("utf-8")


@dataclass(frozen=True, slots=True)
class Site:
    start: int
    end: int
    line: int
    column: int


@dataclass(frozen=True, slots=True)
class Algorithm:
    name: str
    element: str
    midpoint: str
    advance: str
    retreat: str
    source_sha256: str
    addition: Site
    left_update: Site
    right_update: Site
    right_invariant: Site
    measure: Site


def _name(name: str) -> Node:
    return {"kind": "name", "name": {"text": name}}


def _type(name: str, *arguments: Node) -> Node:
    return {"kind": "type", "name": {"text": name}, "arguments": list(arguments)}


def _parameter(name: str, annotation: Node) -> Node:
    return {"kind": "parameter", "name": {"text": name}, "type": annotation, "grade": None}


def _literal(digit: int) -> Node:
    return {"kind": "nat", "suffix": "usize", "value": str(digit)}


def _binary(left: Node, operator: str, right: Node) -> Node:
    return {"kind": "binary", "operator": {"text": operator}, "left": left, "right": right}


def _bounds(start: Node, index: Node, stop: Node, *, inclusive: bool = False) -> Node:
    return {"kind": "comparison_chain", "operands": [start, index, stop],
            "operators": [{"text": "<="}, {"text": "<=" if inclusive else "<"}]}


def _forall(names: tuple[str, ...], guard: Node, predicate: Node) -> Node:
    return {"kind": "group", "value": {
        "kind": "quantifier", "quantifier": "forall", "guard": guard, "value": predicate,
        "parameters": [_parameter(name, _type("usize")) for name in names],
    }}


def _clause(role: str, value: Node) -> Node:
    return {"kind": "contract", "role": role, "value": value}


def _at(index: Node) -> Node:
    return {"kind": "index", "value": _name("keys"), "index": index}


def _block(*statements: Node) -> Node:
    return {"kind": "block", "statements": list(statements)}


def _local(kind: str, name: str, value: Node) -> Node:
    return {"kind": kind, "name": {"text": name}, "grade": None, "type": None, "value": value}


def _assign(target: Node, value: Node) -> Node:
    return {"kind": "assignment", "operator": {"text": "="}, "target": target, "value": value}


def _declaration(name: str, element: str, midpoint: str, advance: str, retreat: str) -> Node:
    """Construct the complete span-free syntax specified by one model instance."""
    lo, hi, mid = _name("lo"), _name("hi"), _name("mid")
    i, j, key, result = _name("i"), _name("j"), _name("key"), _name("result")
    length: Node = {"kind": "member", "value": _name("keys"), "name": {"text": "Length"}}
    readable: Node = {"kind": "member", "value": _name("keys"), "name": {"text": "CanRead"}}
    borrow: Node = {"kind": "modified_type", "modifier": "in", "lifetime": None,
                    "type": _type("Span", _type(element))}
    reads: Node = {"kind": "effects", "values": [{"kind": "call", "callee": _name("reads"),
                    "arguments": [{"kind": "argument", "label": None, "value": _name("keys")}]}]}

    def partition(role: str, left: Node, right: Node) -> list[Node]:
        return [
            _clause(role, _forall(("i",), _bounds(_literal(0), i, left), _binary(_at(i), "<", key))),
            _clause(role, _forall(("i",), _bounds(right, i, length), _binary(key, "<=", _at(i)))),
        ]

    width = _binary(hi, "-", lo)
    numerator = width if midpoint == _MID else _binary(lo, "+", hi)
    half = _binary({"kind": "group", "value": numerator}, "/", _literal(2))
    middle = _binary(lo, "+", half) if midpoint == _MID else half
    branch: Node = {
        "kind": "if", "condition": _binary(_at(mid), "<", key),
        "then": _block(_assign(lo, _binary(mid, "+", _literal(1)) if advance == _NEXT else mid)),
        "else": _block(_assign(hi, _binary(mid, "-", _literal(1)) if retreat == _PREVIOUS else mid)),
    }
    loop: Node = {
        "kind": "while", "condition": _binary(lo, "<", hi),
        "contracts": [_clause("invariant", _bounds(lo, hi, length, inclusive=True)),
                      *partition("invariant", lo, hi), _clause("decreases", width)],
        "body": _block(_local("let", "mid", middle), branch),
    }
    return {
        "kind": "function", "name": {"text": name}, "modifiers": ["public"], "generics": [],
        "parameters": [_parameter("keys", borrow), _parameter("key", _type(element))],
        "result": _type("usize"), "cancel": None,
        "contracts": [reads, _clause("requires", readable),
                      _clause("requires", _forall(("i", "j"), _bounds(i, j, length), _binary(_at(i), "<=", _at(j)))),
                      _clause("ensures", _binary(result, "<=", length)), *partition("ensures", result, result)],
        "body": _block(_local("var", "lo", _literal(0)), _local("var", "hi", length), loop,
                       {"kind": "return", "value": lo}),
    }


def project(compiled: parser.Build, source: bytes) -> tuple[Algorithm, ...]:
    """Parse exact source and require all declarations, predicates, and statements in order."""
    return project_parsed(source, parser.parse_source(compiled, source, surface=True))


def project_parsed(source: bytes, parsed: dict[str, parser.Json]) -> tuple[Algorithm, ...]:
    """Reuse the immediately preceding surface parse for diagnostic publication."""
    if parsed.get("source_sha256") != sha256_bytes(source):
        raise ValueError("stale search projection")
    ast = cast("Node", parsed["ast"])
    declarations = cast("list[parser.Json]", ast["declarations"])
    module: Node = {"kind": "surface_file", "name": {"text": "Sequences.WordSearch"}, "declarations": []}
    if strip_spans({**ast, "declarations": []}) != module or len(declarations) != len(_FUNCTIONS):
        raise ValueError("expected the two standalone LowerBound declarations")
    sites = SourceSites(source)

    def site(node: Node) -> Site:
        start, end = cast("Sequence[int]", node["span"])
        position = sites.at(start)
        return Site(start, end, position.line, position.column)

    projected = []
    for declaration, (name, element) in zip(declarations, _FUNCTIONS, strict=True):
        shape = strip_spans(declaration)
        form = next((form for form in _FORMS if shape == _declaration(name, element, *form)), None)
        if form is None:
            raise ValueError(f"{name}: unsupported LowerBound signature, specification or search step")
        # Locate only after matching the entire tree, so an unrelated expression
        # cannot stand in for a missing proof site.
        tree = list(nodes(declaration))
        addition = next(node for node in tree if node["kind"] == "binary"
                        and cast("Node", node["operator"])["text"] == "+"
                        and strip_spans(node["left"]) == _name("lo"))
        left = next(node for node in tree if node["kind"] == "assignment" and strip_spans(node["target"]) == _name("lo"))
        right = next(node for node in tree if node["kind"] == "assignment" and strip_spans(node["target"]) == _name("hi"))
        _, _, suffix, measure = (node for node in tree if node.get("role") in {"invariant", "decreases"})
        projected.append(Algorithm(name, element, *form, sha256_bytes(source), site(addition), site(left),
                                   site(right), site(suffix), site(measure)))
    return tuple(projected)


@dataclass(frozen=True, slots=True)
class Model:
    """A sorted input at loop entry. An empty values tuple encodes a constant zero span."""

    lo: int
    hi: int
    length: int
    key: int
    values: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class Diagnostic:
    declaration: str
    source_sha256: str
    role: str
    goal: str
    site: Site
    operation: Site
    model: Model
    observed: dict[str, int]
    status: Literal["Refuted"] = "Refuted"
    proof_authority: Literal[False] = False


def _check_model(algorithm: Algorithm, model: Model) -> None:
    if ((algorithm.name, algorithm.element) not in _FUNCTIONS
            or (algorithm.midpoint, algorithm.advance, algorithm.retreat) not in _FORMS):
        raise ValueError("unknown search operations")
    lo, hi, length, key, values = model.lo, model.hi, model.length, model.key, model.values
    spec = _INT_SPECS[algorithm.element]
    if (any(type(n) is not int for n in (lo, hi, length, key, *values))
            or not 0 <= lo <= hi <= length <= _MAX
            or not all(spec.min_val <= value <= spec.max_val for value in (key, *values))
            or (values and (len(values) != length or tuple(sorted(values)) != values))):
        raise ValueError("invalid sorted span model")


def _step(algorithm: Algorithm, model: Model) -> tuple[int, int] | Diagnostic:
    _check_model(algorithm, model)
    lo, hi, length, key, values = model.lo, model.hi, model.length, model.key, model.values
    if lo == hi:
        raise ValueError("inactive search loop")

    def read(index: int) -> int:
        if not 0 <= index < length:
            raise ValueError("model read outside the span")
        return values[index] if values else 0

    # Monotonicity reduces each range check to its boundary, including for a
    # sparse constant span whose length is the maximum represented usize.
    if (lo and read(lo - 1) >= key) or (hi < length and read(hi) < key):
        raise ValueError("model does not satisfy the entry partition")
    left, right = (lo, hi) if algorithm.midpoint == _SUM_MID else (lo, (hi - lo) // 2)
    total = left + right
    if total > _MAX:
        return Diagnostic(algorithm.name, algorithm.source_sha256, "representability", f"lo + hi <= {_MAX}",
                          algorithm.addition, algorithm.addition, model, {"sum": total, "maximum": _MAX})
    mid = total // 2 if algorithm.midpoint == _SUM_MID else total
    if not lo <= mid < hi:
        raise ValueError("invalid midpoint in witness")
    if read(mid) < key:
        new_lo, new_hi = (mid + 1 if algorithm.advance == _NEXT else mid), hi
        operation = algorithm.left_update
    else:
        new_lo, new_hi = lo, (mid - 1 if algorithm.retreat == _PREVIOUS else mid)
        operation = algorithm.right_update
    if not 0 <= new_lo <= new_hi <= length:
        raise ValueError("model violates the interval bound before the selected obligation")
    if new_lo and read(new_lo - 1) >= key:
        raise ValueError("model violates the left partition")
    observed = {"mid": mid, "keys[mid]": read(mid), "next_lo": new_lo, "next_hi": new_hi}
    if new_hi < length and read(new_hi) < key:
        observed.update({"i": new_hi, "keys[i]": read(new_hi)})
        return Diagnostic(algorithm.name, algorithm.source_sha256, "loop-invariant-maintenance",
                          "forall i, next_hi <= i < keys.Length -> key <= keys[i]", algorithm.right_invariant,
                          operation, model, observed)
    if new_hi - new_lo >= hi - lo:
        observed.update({"measure": hi - lo, "next_measure": new_hi - new_lo})
        return Diagnostic(algorithm.name, algorithm.source_sha256, "decreases-termination",
                          "next_hi - next_lo < hi - lo", algorithm.measure, operation, model, observed)
    return new_lo, new_hi


def simulate(algorithm: Algorithm, values: tuple[int, ...], key: int) -> int:
    """Exercise the projected transitions on a concrete sorted input."""
    lo, hi = 0, len(values)
    if not values:
        _check_model(algorithm, Model(0, 0, 0, key, values))
    while lo < hi:
        outcome = _step(algorithm, Model(lo, hi, len(values), key, values))
        if isinstance(outcome, tuple):
            lo, hi = outcome
            continue
        raise ArithmeticError(f"{algorithm.name}: {outcome.role}: {outcome.goal}")
    return lo


def diagnose(algorithm: Algorithm) -> Diagnostic | None:
    """Return the first validated refutation. Passing these probes proves no universal claim."""
    for model in (Model(0, 2, 2, 1, (0, 1)), Model(0, 1, 1, 1, (0,)), Model(_MAX - 1, _MAX, _MAX, 1, ())):
        witness = _step(algorithm, model)
        if isinstance(witness, Diagnostic):
            return witness
    return None


def validate_diagnostic(algorithm: Algorithm, witness: Diagnostic) -> None:
    if any(type(value) is not int for value in witness.observed.values()) or witness != _step(algorithm, witness.model):
        raise ValueError("refutation does not match the checked search step")
