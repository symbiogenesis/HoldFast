# SPDX-License-Identifier: Apache-2.0
"""Explore the finite machine subset of the HoldFast development surface.

The explorer is development tooling. Its verdict concerns the source model
described by the [reachability contract](../../docs/language/reference.md#finite-state-model-checking).
"""

import hashlib
import operator
import os
import selectors
import subprocess
import tempfile
import time
from array import array
from dataclasses import dataclass
from io import BytesIO
from itertools import combinations
from typing import TYPE_CHECKING, cast

from toolchain.ast import DECIMAL, IDENTIFIER, HoldFastError, position, source_text
from toolchain.jsonutil import canonical_bytes
from toolchain.protocol_json import decode_object
from toolchain.source_file import ensure_unchanged, read_source

if TYPE_CHECKING:
    from collections.abc import Callable, Iterator
    from pathlib import Path

    from toolchain.ast import Site
    from toolchain.parser import Json

type Node = dict[str, Json]
type _Observer = Callable[[tuple[str, ...], int], bytes]

DEFAULT_MAX_STATES = 100_000
MAX_STATES = 1_000_000
MAX_STATE_BITS = 256
MAX_DIRECT_STATES = 65_536
MAX_WORK = 20_000_000
MAX_TRACE_BYTES = 4 * 1024 * 1024
MAX_PROGRESS_EDGES = 100_000
MAX_FAIR_ACTIONS = 16
MAX_PROGRESS_REPLAY_WORK = 8192
MAX_OBSERVER_REPLAY_ROWS = 2048
MAX_OBSERVER_REPLAY_WORK = 131_072
MAX_OBSERVER_REPLAY_FIELDS = 65_536
MAX_CROSSCHECK_STATES = 8
MAX_CROSSCHECK_EDGES = 256
MAX_RUNS = 10_000
MAX_OBSERVATIONS = 100_000
MAX_OBSERVER_BYTES = 64 * 1024 * 1024
OBSERVER_TIMEOUT = 5
_WIDTHS = {"bool": 1, "u8": 8}
_ARITHMETIC = {"+": operator.add, "-": operator.sub, "*": operator.mul}
_ORDER = {"<": operator.lt, "<=": operator.le, ">": operator.gt, ">=": operator.ge}
_EQUALITY = {"==": operator.eq, "!=": operator.ne, "<==>": operator.eq}


@dataclass(frozen=True)
class _Expression:
    type_name: str
    evaluate: Callable[[int], int]
    work: int = 1


@dataclass(frozen=True)
class _Field:
    name: str
    type_name: str
    offset: int
    mask: int

    def read(self, state: int) -> int:
        return (state >> self.offset) & self.mask

    def write(self, state: int, value: int) -> int:
        return (state & ~(self.mask << self.offset)) | (value << self.offset)


@dataclass(frozen=True)
class _Action:
    name: str
    name_node: Node
    guard: _Expression
    writes: tuple[tuple[_Field, _Expression], ...]

    @property
    def work(self) -> int:
        return self.guard.work + sum(expr.work for _, expr in self.writes)

    def successor(self, state: int) -> int | None:
        if not self.guard.evaluate(state):
            return None
        successor = state
        for field, value in self.writes:
            successor = field.write(successor, value.evaluate(state))
        return successor


@dataclass(frozen=True)
class _Model:
    initial: int
    fields: dict[str, _Field]
    invariants: tuple[tuple[str, _Expression], ...]
    actions: tuple[_Action, ...]
    always: tuple[tuple[str, _Expression], ...]

    @property
    def property_work(self) -> int:
        return sum(expr.work for _, expr in (*self.invariants, *self.always))

    @property
    def step_size(self) -> int:
        return 64 + sum(len(name) + 32 for name in self.fields)

    def violation(self, previous: int, state: int) -> dict[str, Json] | None:
        if (failed := self.broken_step(previous, state)) is not None:
            return {"always": failed}
        for name, invariant in self.invariants:
            if not invariant.evaluate(state):
                return {"invariant": name}
        return None

    def broken_step(self, previous: int, current: int) -> str | None:
        pair = current | (previous << MAX_STATE_BITS)
        return next((name for name, predicate in self.always if not predicate.evaluate(pair)), None)

    def unpack(self, state: int) -> dict[str, Json]:
        result: dict[str, Json] = {}
        for field in self.fields.values():
            value = field.read(state)
            result[field.name] = bool(value) if field.type_name == "bool" else value
        return result


def _constant(type_name: str, value: int) -> _Expression:
    return _Expression(type_name, lambda _: value)


class _Compiler:
    def __init__(self, source: bytes) -> None:
        source_text(source)
        self.source = source

    def site(self, node: Node | None) -> Site:
        span = None if node is None else node.get("span")
        start = span[0] if isinstance(span, list) and span else 0
        offset = start if isinstance(start, int) and 0 <= start <= len(self.source) else 0
        return position(self.source[:offset].decode("utf-8", errors="ignore"))

    def error(self, message: str, node: Node | None = None, *, kind: str = "model") -> HoldFastError:
        site = self.site(node)
        return HoldFastError(kind, site.line, site.column, message)

    def node(self, value: Json, owner: Node | None = None) -> Node:
        if not isinstance(value, dict):
            raise self.error("expected a located syntax node", owner, kind="protocol")
        return value

    def nodes(self, owner: Node, key: str) -> list[Node]:
        values = owner.get(key)
        if not isinstance(values, list):
            raise self.error(f"expected a syntax list for {key}", owner, kind="protocol")
        return [self.node(value, owner) for value in values]

    def text(self, value: Json, owner: Node) -> str:
        text = self.node(value, owner).get("text")
        if not isinstance(text, str):
            raise self.error("expected located text", owner, kind="protocol")
        return text

    def name(self, owner: Node) -> str:
        name = self.text(owner.get("name"), owner)
        if not IDENTIFIER.fullmatch(name):
            raise self.error("expected a simple name", owner)
        return name

    def declaration(self, tree: Json, digest: str, machine: str) -> Node:
        envelope = self.node(tree)
        if envelope.get("schema") != 2 or envelope.get("source_sha256") != digest:
            raise self.error("expected a surface syntax tree bound to this source", kind="protocol")
        root = self.node(envelope.get("ast"))
        if root.get("kind") != "surface_file":
            raise self.error("expected a surface syntax file", root, kind="protocol")
        matches = [candidate for candidate in self.nodes(root, "declarations")
                   if candidate.get("kind") == "machine" and self.name(candidate) == machine]
        if not matches:
            raise self.error(f"unknown machine '{machine}'", root, kind="name")
        if len(matches) > 1:
            raise self.error(f"duplicate machine '{machine}'", matches[1], kind="name")
        return matches[0]

    def type_name(self, node: Node) -> str:
        if node.get("kind") != "type" or node.get("arguments") != []:
            raise self.error("expected a bool or u8 type", node, kind="type")
        name = self.name(node)
        if name not in _WIDTHS:
            raise self.error(f"expected a bool or u8 type, found '{name}'", node, kind="type")
        return name

    def require(self, expression: _Expression, type_name: str, node: Node) -> _Expression:
        if expression.type_name != type_name:
            raise self.error(f"expected {type_name}, found {expression.type_name}", node, kind="type")
        return expression

    def word(self, value: int, node: Node) -> int:
        if not 0 <= value < 256:
            raise self.error("u8 arithmetic result is out of range", node, kind="type")
        return value

    def expression(self, node: Node, fields: dict[str, _Field]) -> _Expression:
        kind = node.get("kind")
        if kind == "nat":
            spelling, suffix = node.get("value"), node.get("suffix")
            if not isinstance(spelling, str) or not DECIMAL.fullmatch(spelling):
                raise self.error("expected a decimal literal", node, kind="protocol")
            if suffix not in ("", "u8"):
                raise self.error("expected an unsuffixed or u8 literal", node, kind="type")
            digits = spelling.replace("_", "").lstrip("0") or "0"
            if len(digits) > 3 or int(digits) >= 256:
                raise self.error("u8 literal is out of range", node, kind="type")
            return _constant("u8", int(digits))
        if kind == "bool":
            value = node.get("value")
            if not isinstance(value, bool):
                raise self.error("expected a Boolean literal", node, kind="protocol")
            return _constant("bool", int(value))
        if kind == "name":
            name = self.name(node)
            field = fields.get(name)
            if field is None:
                raise self.error(f"unknown state field '{name}'", node, kind="name")
            return _Expression(field.type_name, field.read)
        if kind == "call":
            callee = self.node(node.get("callee"), node)
            args = self.nodes(node, "arguments")
            if (callee.get("kind") == "name" and self.name(callee) == "old" and len(args) == 1
                    and args[0].get("label") is None):
                arg = self.node(args[0].get("value"), args[0])
                if arg.get("kind") == "name" and (prior := fields.get(f"old({self.name(arg)})")) is not None:
                    return _Expression(prior.type_name, prior.read)
            raise self.error("only old(field) in an always clause can read the previous state", node)
        if kind == "group":
            return self.expression(self.node(node.get("value"), node), fields)
        if kind == "unary" and self.text(node.get("operator"), node) == "!":
            operand = self.node(node.get("value"), node)
            value = self.require(self.expression(operand, fields), "bool", operand)
            return _Expression("bool", lambda state: int(not value.evaluate(state)), value.work + 1)
        if kind == "binary":
            return self.binary(node, fields)
        if kind == "if_expression":
            condition_node = self.node(node.get("condition"), node)
            condition = self.require(self.expression(condition_node, fields), "bool", condition_node)
            then_branch = self.expression(self.node(node.get("then"), node), fields)
            else_node = self.node(node.get("else"), node)
            else_branch = self.require(self.expression(else_node, fields), then_branch.type_name, else_node)
            return _Expression(then_branch.type_name,
                               lambda state: (
                                   then_branch if condition.evaluate(state) else else_branch
                               ).evaluate(state),
                               condition.work + then_branch.work + else_branch.work + 1)
        raise self.error(f"unsupported machine expression '{kind}'", node)

    def binary(self, node: Node, fields: dict[str, _Field]) -> _Expression:
        op = self.text(node.get("operator"), node)
        left_node = self.node(node.get("left"), node)
        right_node = self.node(node.get("right"), node)
        left = self.expression(left_node, fields)
        right = self.expression(right_node, fields)
        work = left.work + right.work + 1
        if op in _ARITHMETIC or op in _ORDER:
            operand_type = "u8"
        elif op in {"&&", "||", "==>", "<==>"}:
            operand_type = "bool"
        elif op in _EQUALITY:
            operand_type = left.type_name
        else:
            raise self.error(f"unsupported machine operator '{op}'", node)
        self.require(left, operand_type, left_node)
        self.require(right, operand_type, right_node)
        if arithmetic := _ARITHMETIC.get(op):
            return _Expression("u8",
                               lambda state: self.word(arithmetic(left.evaluate(state), right.evaluate(state)), node),
                               work)
        if op == "&&":
            return _Expression("bool", lambda state: left.evaluate(state) and right.evaluate(state), work)
        if op == "||":
            return _Expression("bool", lambda state: left.evaluate(state) or right.evaluate(state), work)
        if op == "==>":
            return _Expression("bool", lambda state: right.evaluate(state) if left.evaluate(state) else 1, work)
        compare = _ORDER[op] if op in _ORDER else _EQUALITY[op]
        return _Expression("bool", lambda state: int(compare(left.evaluate(state), right.evaluate(state))), work)

    def modifiers(self, node: Node, *, visible: bool = False) -> None:
        modifiers = node.get("modifiers")
        allowed = ([], ["public"], ["private"], ["internal"]) if visible else ([],)
        if modifiers not in allowed:
            raise self.error("unsupported machine declaration modifiers", node)

    def action(self, node: Node, fields: dict[str, _Field]) -> _Action:
        if node.get("parameters") != []:
            raise self.error("machine transitions must be parameterless", node)
        guard_node = node.get("guard")
        guard = _constant("bool", 1) if guard_node is None else self.invariant(self.node(guard_node, node), fields)
        block = self.node(node.get("body"), node)
        if block.get("kind") != "block":
            raise self.error("expected a transition block", block)
        writes: dict[str, tuple[_Field, _Expression]] = {}
        for statement in self.nodes(block, "statements"):
            if statement.get("kind") != "next":
                raise self.error("transition bodies contain only next assignments", statement)
            target = self.node(statement.get("target"), statement)
            if target.get("kind") != "name":
                raise self.error("next targets must be simple state fields", target)
            name = self.name(target)
            field = fields.get(name)
            if field is None:
                raise self.error(f"unknown state field '{name}'", target, kind="name")
            if name in writes:
                raise self.error(f"duplicate next assignment to '{name}'", target, kind="name")
            value = self.node(statement.get("value"), statement)
            writes[name] = (field, self.require(self.expression(value, fields), field.type_name, value))
        return _Action(self.name(node), self.node(node.get("name"), node), guard, tuple(writes.values()))

    def invariant(self, node: Node, fields: dict[str, _Field]) -> _Expression:
        return self.require(self.expression(node, fields), "bool", node)

    def compile(self, node: Node) -> _Model:
        self.modifiers(node, visible=True)
        if node.get("generics") != []:
            raise self.error("finite machines cannot have generic parameters", node)
        fields: dict[str, _Field] = {}
        actions: list[Node] = []
        names: set[str] = set()
        offset, initial = 0, 0
        for member in self.nodes(node, "declarations"):
            self.modifiers(member)
            name = self.name(member)
            if name in names:
                raise self.error(f"duplicate machine member '{name}'", member, kind="name")
            names.add(name)
            if member.get("kind") == "transition":
                actions.append(member)
                continue
            if member.get("kind") != "state":
                raise self.error("machine members must be state fields or transitions", member)
            type_name = self.type_name(self.node(member.get("type"), member))
            width = _WIDTHS[type_name]
            if offset + width > MAX_STATE_BITS:
                raise self.error(f"machine state exceeds {MAX_STATE_BITS} packed bits", member, kind="limit")
            field = _Field(name, type_name, offset, (1 << width) - 1)
            fields[name] = field
            value = self.node(member.get("value"), member)
            initializer = self.require(self.expression(value, {}), type_name, value)
            initial = field.write(initial, initializer.evaluate(0))
            offset += width

        invariants: dict[str, _Expression] = {}
        always: dict[str, _Expression] = {}
        paired = fields | {f"old({name})": _Field(name, field.type_name, field.offset + MAX_STATE_BITS, field.mask)
                           for name, field in fields.items()}
        for contract in self.nodes(node, "contracts"):
            role = contract.get("role")
            if contract.get("kind") != "contract" or role not in ("invariant", "always") or contract.get("name") is None:
                raise self.error("finite machines accept only named invariant or always clauses", contract)
            name = self.name(contract)
            if name in invariants or name in always:
                raise self.error(f"duplicate invariant '{name}'", contract, kind="name")
            value = self.node(contract.get("value"), contract)
            if role == "always":
                always[name] = self.invariant(value, paired)
            else:
                invariants[name] = self.invariant(value, fields)
        if not invariants and not always:
            raise self.error("finite machines require at least one named invariant or always clause", node)
        return _Model(initial, fields, tuple(invariants.items()), tuple(self.action(action, fields) for action in actions),
                      tuple(always.items()))


type _Edge = tuple[int, _Action]
type _Graph = dict[int, tuple[tuple[str, int], ...]]


class _History:
    """Discovery order doubles as the queue. Parent and action IDs are local to this search."""

    def __init__(self, initial: int, bits: int) -> None:
        self.states: array[int] | list[int] = array("I", [initial]) if bits <= 32 else [initial]
        self.parents: array[int] = array("I", [0])
        self.actions: array[int] = array("I", [0])


def _predicate(model: _Model, tests: tuple[str, ...]) -> Callable[[int], bool]:
    """Compile a conjunction of typed field equalities into a packed comparison."""
    mask = expected = 0
    for test in tests:
        name, _, literal = test.partition("=")
        field = model.fields.get(name)
        if field is None:
            raise ValueError(f"unknown state field '{name}'")
        if field.read(mask):
            raise ValueError(f"repeated state field '{name}' in one condition")
        if field.type_name == "bool" and literal in ("true", "false"):
            value = int(literal == "true")
        elif (field.type_name == "u8" and len(literal) <= 3 and literal.isascii()
              and literal.isdecimal() and int(literal) <= 255):
            value = int(literal)
        else:
            raise ValueError(f"expected {name}=VALUE with a {field.type_name} value")
        mask = field.write(mask, field.mask)
        expected = field.write(expected, value)
    return lambda state: state & mask == expected


@dataclass
class _StateQuery:
    tests: tuple[str, ...]
    predicate: Callable[[int], bool]
    matching_states: int = 0
    witness: int | None = None

    def observe(self, state: int, index: int, *, candidate: bool) -> None:
        if self.predicate(state):
            self.matching_states += 1
            if self.witness is None and candidate:
                self.witness = index


@dataclass(frozen=True)
class Progress:
    """Check a response between two field equalities with explicit scheduling assumptions."""

    trigger: str
    goal: str
    weak_fair: tuple[str, ...] = ()
    strong_fair: tuple[str, ...] = ()

    def bind(self, model: _Model) -> tuple[Callable[[int], bool], Callable[[int], bool]]:
        names = self.weak_fair + self.strong_fair
        if len(names) > MAX_FAIR_ACTIONS or len(names) != len(set(names)):
            raise ValueError(f"select at most {MAX_FAIR_ACTIONS} fair transitions, each once")
        unknown = set(names) - {action.name for action in model.actions}
        if unknown:
            raise ValueError(f"unknown fair transitions: {sorted(unknown)}")

        return _predicate(model, (self.trigger,)), _predicate(model, (self.goal,))


def _path(
    model: _Model,
    index: int,
    history: _History,
    suffix: tuple[_Edge, ...] = (),
) -> list[_Edge] | None:
    """Recover a shortest prefix and append a walk, even through previously seen states."""
    # Bound the decoded trace before allocating it, including JSON whitespace.
    step_size = model.step_size
    size = step_size + sum(step_size + len(action.name) for _, action in suffix)
    if size > MAX_TRACE_BYTES:
        return None
    steps = list(reversed(suffix))
    while index:
        action = model.actions[history.actions[index]]
        size += step_size + len(action.name)
        if size > MAX_TRACE_BYTES:
            return None
        steps.append((history.states[index], action))
        index = int(history.parents[index])
    steps.reverse()
    return steps


def _counterexample(
    model: _Model,
    index: int,
    name: str,
    history: _History,
    final_edge: _Edge | None = None,
) -> dict[str, Json] | None:
    steps = _path(model, index, history, () if final_edge is None else (final_edge,))
    if steps is None:
        return None
    state = model.initial
    trace: list[Json] = [{"action": None, "state": model.unpack(state)}]
    previous = state
    for expected, action in steps:
        previous = state
        successor = action.successor(state)
        if successor != expected:
            raise RuntimeError("could not replay a counterexample transition")
        state = expected
        trace.append({"action": action.name, "state": model.unpack(state)})
    if any(label == name for label, _ in model.always):
        if model.broken_step(previous, state) != name:
            raise RuntimeError("could not replay the event counterexample")
        return {"always": name, "trace": trace}
    witness = next(invariant for invariant_name, invariant in model.invariants if name == invariant_name)
    if witness.evaluate(state):
        raise RuntimeError("could not replay the counterexample")
    return {"invariant": name, "trace": trace}


def _state_verdict(
    source: bytes, tree: Json, machine: str, model: _Model, history: _History, search: dict[str, Json],
    reach: _StateQuery | None, deadlock_free: _StateQuery | None,
) -> dict[str, Json]:
    """Report [reachable states and deadlocks](../../docs/tooling/model-checking.md#finding-states-and-deadlocks)."""
    result: dict[str, Json] = {**search, "status": "queries-checked"}
    for key, query in (("reach", reach), ("deadlock_free", deadlock_free)):
        if query is None:
            continue
        details: dict[str, Json] = {"condition": list(query.tests), "matching_states": query.matching_states}
        result[key] = details
        if not query.matching_states:
            result["status"] = details["status"] = "unreachable-state" if query is reach else "unreachable-condition"
            continue
        if query is deadlock_free and query.witness is None:
            details["status"] = "deadlock-free"
            continue
        if query.witness is None:
            raise RuntimeError("missing witness for reachable state")
        path = _path(model, query.witness, history)
        if path is None:
            return {**search, "status": "incomplete", "reason": "trace-limit"}
        previous = model.unpack(model.initial)
        trace: list[Json] = [{"action": None, "state": previous}]
        changes: list[Json] = []
        for state, action in path:
            current = model.unpack(state)
            trace.append({"action": action.name, "state": current})
            changes.append({"action": action.name, "fields": {
                name: {"before": previous[name], "after": value}
                for name, value in current.items() if previous[name] != value
            }})
            previous = current
        recording: dict[str, Json] = {"machine": machine, "source_sha256": search["source_sha256"], "trace": trace}
        raw = canonical_bytes(recording)
        if len(raw) > MAX_TRACE_BYTES:
            return {**search, "status": "incomplete", "reason": "trace-limit"}
        checked = replay(source, tree, machine, raw)
        if checked["status"] == "incomplete":
            return {**search, "status": "incomplete", "reason": checked["reason"]}
        final = path[-1][0] if path else model.initial
        if checked["status"] != "prefix-checked" or not query.predicate(final):
            raise RuntimeError("could not replay the state witness")
        if query is deadlock_free:
            if any(action.guard.evaluate(final) for action in model.actions):
                raise RuntimeError("deadlock witness still has an enabled action")
            result["status"] = details["status"] = "deadlock"
        else:
            details["status"] = "reachable"
        details["recording"] = recording
        details["changes"] = changes
    return result


@dataclass(frozen=True)
class Exploration:
    """A complete, safe graph in discovery order, with shortest paths from reset."""

    compiler: _Compiler
    declaration: Node
    model: _Model
    history: _History
    edges: _Graph


def check(source: bytes, tree: Json, machine: str, *, max_states: int = DEFAULT_MAX_STATES,
          observer: _Observer | None = None, observer_depth: int = 1, progress: Progress | None = None,
          reach: tuple[str, ...] = (), deadlock_free: tuple[str, ...] = (),
          profile_frontier: bool = False, replay_rocq: bool = False,
          collect: Callable[[Exploration], None] | None = None) -> dict[str, Json]:
    """Explore the machine before any optional observation or progress analysis."""
    if type(max_states) is not int or not 1 <= max_states <= MAX_STATES:
        raise ValueError(f"max_states must be between 1 and {MAX_STATES}")
    if type(observer_depth) is not int or not 1 <= observer_depth <= MAX_OBSERVATIONS:
        raise ValueError(f"observer_depth must be between 1 and {MAX_OBSERVATIONS}")
    if observer_depth != 1 and observer is None:
        raise ValueError("observer_depth requires an observer")
    started = time.perf_counter_ns() if profile_frontier else 0
    digest = hashlib.sha256(source).hexdigest()
    compiler = _Compiler(source)
    declaration = compiler.declaration(tree, digest, machine)
    model = compiler.compile(declaration)
    retain_graph = progress is not None or collect is not None
    if replay_rocq and progress is None and observer is None:
        raise ValueError("Rocq replay requires --leads-to or --observer")
    if progress is not None and observer is not None:
        raise ValueError("select either observation or progress checking")
    if (reach or deadlock_free) and (progress is not None or observer is not None):
        raise ValueError("state queries require exploration without observation or progress checking")
    target = _StateQuery(reach, _predicate(model, reach)) if reach else None
    required = _StateQuery(deadlock_free, _predicate(model, deadlock_free)) if deadlock_free else None
    predicates = progress.bind(model) if progress is not None else None
    edges: _Graph = {}
    bits = sum(field.mask.bit_length() for field in model.fields.values())
    history = _History(model.initial, bits)
    states = history.states
    # Direct addressing costs at most 64 KiB and four bytes per admitted state.
    dense = bytearray(1 << bits) if (1 << bits) <= min(MAX_DIRECT_STATES, 4 * max_states) else None
    seen: set[int] = set()
    if dense is None:
        seen.add(model.initial)
    else:
        dense[model.initial] = 1
    enabled = bytearray(len(model.actions))
    transitions = 0
    work = 0
    completed = expanded = 0
    widest = 1
    ready = time.perf_counter_ns() if profile_frontier else 0

    def report(status: str, *, reason: str | None = None, counterexample: Json = None) -> dict[str, Json]:
        result: dict[str, Json] = {
            "scope": "finite-source-model",
            "source_sha256": digest,
            "machine": machine,
            "status": status,
            "states": len(states),
            "transitions": transitions,
            "max_states": max_states,
            "counterexample": counterexample,
        }
        if reason is not None:
            result["reason"] = reason
        if profile_frontier:
            result["frontier"] = {
                "state_bits": bits, "membership": "direct" if dense is not None else "set",
                "completed_layers": completed, "peak_width": widest, "expanded_states": expanded,
                "work_requested": work, "setup_ns": ready - started, "search_ns": time.perf_counter_ns() - ready,
            }
        return result

    invariant_work = sum(invariant.work for _, invariant in model.invariants)

    def inspect(state: int) -> dict[str, Json] | None:
        nonlocal work
        work += invariant_work
        if work > MAX_WORK:
            return report("incomplete", reason="work-limit")
        for name, invariant in model.invariants:
            if not invariant.evaluate(state):
                witness = _counterexample(model, len(states) - 1, name, history)
                if witness is None:
                    return report("incomplete", reason="trace-limit")
                return report("counterexample", counterexample=witness)
        return None

    step_work = sum(clause.work for _, clause in model.always)

    def inspect_step(index: int, state: int, edge: _Edge | None = None) -> dict[str, Json] | None:
        nonlocal work
        work += step_work
        if work > MAX_WORK:
            return report("incomplete", reason="work-limit")
        name = model.broken_step(state, state if edge is None else edge[0])
        if name is None:
            return None
        witness = _counterexample(model, index, name, history, edge)
        return report("incomplete", reason="trace-limit") if witness is None else report(
            "counterexample", counterexample=witness)

    if model.always and (result := inspect_step(0, model.initial)) is not None:
        return result
    if (result := inspect(model.initial)) is not None:
        return result
    action_work = [(i, action, action.work) for i, action in enumerate(model.actions)]
    outgoing: list[tuple[str, int]] = []
    end = 1
    while expanded < len(states):
        state = states[expanded]
        before = transitions
        for action_id, action, cost in action_work:
            work += cost
            if work > MAX_WORK:
                return report("incomplete", reason="work-limit")
            successor = action.successor(state)
            if successor is None:
                continue
            enabled[action_id] = 1
            transitions += 1
            if retain_graph and transitions > MAX_PROGRESS_EDGES:
                return report("incomplete", reason="progress-edge-limit" if progress is not None else "graph-edge-limit")
            if retain_graph or (observer is not None and transitions <= MAX_OBSERVATIONS):
                outgoing.append((action.name, successor))
            if model.always and (result := inspect_step(expanded, state, (successor, action))) is not None:
                return result
            duplicate = dense[successor] if dense is not None else successor in seen
            if duplicate:
                continue
            if len(states) == max_states:
                return report("incomplete", reason="state-limit")
            if dense is None:
                seen.add(successor)
            else:
                dense[successor] = 1
            states.append(successor)
            history.parents.append(expanded)
            history.actions.append(action_id)
            if (result := inspect(successor)) is not None:
                return result
        if retain_graph or (observer is not None and transitions <= MAX_OBSERVATIONS):
            edges[state] = tuple(outgoing)
            outgoing.clear()
        if target is not None or required is not None:
            work += len(reach) + len(deadlock_free)
            if work > MAX_WORK:
                return report("incomplete", reason="work-limit")
            if target is not None:
                target.observe(state, expanded, candidate=True)
            if required is not None:
                required.observe(state, expanded, candidate=transitions == before)
        expanded += 1
        if expanded == end:
            completed += 1
            end = len(states)
            widest = max(widest, end - expanded)
    unreachable: list[Json] = []
    for action_id, action in enumerate(model.actions):
        if not enabled[action_id]:
            site = compiler.site(action.name_node)
            unreachable.append({"name": action.name, "line": site.line, "column": site.column})
    if unreachable:
        return {**report("unreachable-transitions"), "unreachable_transitions": unreachable}
    if collect is not None:
        collect(Exploration(compiler, declaration, model, history, edges))
    if target is not None or required is not None:
        return _state_verdict(source, tree, machine, model, history, report("safe"), target, required)
    if observer is not None:
        if replay_rocq and len(edges) * max(1, transitions) > MAX_PROGRESS_REPLAY_WORK:
            return report("incomplete", reason="observer-replay-limit")
        samples: list[list[Json]] | None = [] if replay_rocq else None
        result = _observe_edges(source, tree, machine, model, history, edges, transitions,
                                observer, observer_depth, report("safe"), samples)
        if samples is not None and result["status"] == "edges-checked":
            from toolchain import model_replay

            result["rocq"] = model_replay.observations(compiler, declaration, model, edges, samples)
        return result
    if progress is not None and predicates is not None:
        search = report("safe")
        result = _check_progress(source, tree, machine, model, edges, search, progress, *predicates)
        if replay_rocq and result["status"] in ("progress-checked", "counterexample"):
            from toolchain import model_replay

            if len(edges) * max(1, transitions) * (1 << len(progress.strong_fair)) > MAX_PROGRESS_REPLAY_WORK:
                return {**search, "status": "incomplete", "reason": "progress-replay-limit"}
            result["rocq"] = model_replay.audit(compiler, declaration, model, edges, progress, result)
        return result
    return report("safe")


def _matches(snapshot: object, expected: dict[str, Json]) -> bool:
    return (isinstance(snapshot, dict) and snapshot == expected
            and all(type(snapshot[k]) is type(v) for k, v in expected.items()))


def replay(source: bytes, tree: Json, machine: str, raw: bytes) -> dict[str, Json]:
    """Check a bounded recording against the same actions and predicates as exploration."""
    document = decode_object(raw, max_bytes=MAX_TRACE_BYTES)
    digest = hashlib.sha256(source).hexdigest()
    trace = document.get("trace")
    if (set(document) != {"source_sha256", "machine", "trace"} or document["source_sha256"] != digest
            or document["machine"] != machine or not isinstance(trace, list) or not trace):
        raise ValueError("expected a nonempty trace bound to this source and machine")
    compiler = _Compiler(source)
    model = compiler.compile(compiler.declaration(tree, digest, machine))
    actions = {action.name: action for action in model.actions}
    cost = model.property_work
    action_cost = {name: action.work for name, action in actions.items()}
    work = 0
    state = model.initial
    report: dict[str, Json] = {
        "scope": "recorded-event-prefixes", "source_sha256": digest, "machine": machine,
        "trace_sha256": hashlib.sha256(raw).hexdigest(),
    }
    for index, step in enumerate(trace):
        if not isinstance(step, dict) or set(step) != {"action", "state"}:
            raise ValueError(f"expected action and state at trace index {index}")
        label, snapshot = step["action"], step["state"]
        previous = state
        work += cost
        if index == 0:
            if label is not None:
                raise ValueError("initial trace action must be null")
        elif not isinstance(label, str) or label not in actions:
            raise ValueError(f"unknown action at trace index {index}")
        else:
            work += action_cost[label]
        if work > MAX_WORK:
            return {**report, "status": "incomplete", "reason": "work-limit", "index": index}
        if isinstance(label, str):
            successor = actions[label].successor(state)
            if successor is None:
                return {**report, "status": "mismatch", "reason": "disabled-action", "index": index, "action": label}
            state = successor
        expected = model.unpack(state)
        if not _matches(snapshot, expected):
            return {**report, "status": "mismatch", "reason": "state", "index": index, "expected": expected}
        if (broken := model.violation(previous, state)) is not None:
            return {**report, "status": "counterexample", "index": index, **broken}
    return {**report, "status": "prefix-checked", "events": len(trace) - 1}


def trace_bytes(source: bytes, tree: Json, machine: str, report: dict[str, Json]) -> bytes | None:
    """Select one witness and require independent prefix replay before publishing it."""
    if report["status"] == "incomplete":
        return None
    witness = report.get("counterexample")
    expected: dict[str, Json] = {"status": "prefix-checked"}
    if isinstance(witness, dict):
        trace = witness["trace"]
        if not isinstance(trace, list) or not trace:
            raise ValueError("missing counterexample trace")
        recording: Json = {"machine": machine, "source_sha256": report["source_sha256"], "trace": trace}
        for key in ("invariant", "always"):
            if key in witness:
                expected = {"status": "counterexample", key: witness[key], "index": len(trace) - 1}
    else:
        recording = report.get("recording")
        if report["status"] == "mismatch" and recording is not None:
            expected = {key: report[key] for key in ("status", "reason", "index", "expected")}
        if recording is None:
            for key in ("deadlock_free", "reach"):
                query = report.get(key)
                if isinstance(query, dict) and "recording" in query:
                    recording = query["recording"]
                    break
    if recording is None:
        return None
    raw = canonical_bytes(recording)
    if len(raw) > MAX_TRACE_BYTES:
        raise ValueError("recording exceeds trace byte limit")
    checked = replay(source, tree, machine, raw)
    if any(checked.get(key) != value for key, value in expected.items()):
        raise ValueError("recording did not reproduce the reported event prefix")
    return raw


def _small_progress_holds(edges: _Graph, query: Progress, trigger: Callable[[int], bool],
                          goal: Callable[[int], bool]) -> bool | None:
    """Independently check all possible sets of states that recur infinitely often."""
    if len(edges) > MAX_CROSSCHECK_STATES or sum(map(len, edges.values())) > MAX_CROSSCHECK_EDGES:
        return None

    # All states are reachable from reset. Follow pending paths only, stopping at the first response.
    pending: set[int] = set()
    todo = [state for state in edges if trigger(state)]
    while todo:
        state = todo.pop()
        if state in pending or goal(state):
            continue
        if not edges[state]:
            return False
        pending.add(state)
        todo.extend(target for _, target in edges[state])

    enabled = {state: {label for label, _ in edges[state]} for state in pending}
    for size in range(1, len(pending) + 1):
        for group in combinations(pending, size):
            recurring = set(group)
            # Nonempty paths within this subset must connect every ordered pair, including self-pairs.
            paths = {state: {target for _, target in edges[state] if target in recurring} for state in group}
            for via in group:
                for targets in paths.values():
                    if via in targets:
                        targets.update(paths[via])
            if any(targets != recurring for targets in paths.values()):
                continue

            # A repeating walk can take every internal edge. Exits count for enabling, never for taking.
            taken = {name for state in group for name, target in edges[state] if target in recurring}
            if any(name not in taken and all(name in enabled[s] for s in group) for name in query.weak_fair):
                continue
            if any(name not in taken and any(name in enabled[s] for s in group) for name in query.strong_fair):
                continue
            return False
    return True


def _check_progress(
    source: bytes, tree: Json, machine: str, model: _Model, edges: _Graph, search: dict[str, Json],
    query: Progress, trigger: Callable[[int], bool], goal: Callable[[int], bool],
) -> dict[str, Json]:
    """Use the closed HoldFast graph for [response checking](../../docs/tooling/model-checking.md#checking-progress)."""
    from importlib.metadata import version

    from musil import Graph, path_to
    from musil.liveness import check_liveness_of

    triggers = sum(map(trigger, edges))
    details: dict[str, Json] = {
        "checker": "musil", "version": version("musil"), "trigger": query.trigger, "goal": query.goal,
        "weak_fair": list(query.weak_fair), "strong_fair": list(query.strong_fair), "trigger_states": triggers,
    }

    def verdict(status: str, **extra: Json) -> dict[str, Json]:
        return {**search, "status": status, "progress": details, **extra}

    if not triggers:
        return verdict("unreachable-trigger")

    graph = Graph((model.initial,), tuple(edges), edges)
    result = check_liveness_of(graph, goal=goal, leadsto_from=trigger,
                               fair=query.weak_fair, fair_strong=query.strong_fair)
    if result.truncated or result.states_explored != len(edges):
        return verdict("incomplete", reason="progress-search")
    if result.ok:
        independent = _small_progress_holds(edges, query, trigger, goal)
        details["independent_check"] = independent
        if independent is False:
            return verdict("incomplete", reason="progress-disagreement")
        return verdict("progress-checked")

    if result.kind == "p-unreachable" and result.stem and edges[result.stem[-1].state]:
        # A prefix into a closed trap is not a maximal execution. To recover a witness,
        # give each nonterminal an optional exit to a fresh goal. No violating run can
        # use that exit, and it changes neither terminal states nor any fair action.
        extended = {state: (*steps, ("<exit>", -1)) if steps else () for state, steps in edges.items()}
        extended[-1] = ()
        result = check_liveness_of(Graph(graph.initial, tuple(extended), extended),
                                   goal=lambda s: s == -1 or goal(s), leadsto_from=trigger,
                                   fair=query.weak_fair, fair_strong=query.strong_fair)
    if result.ok or result.truncated or not result.stem:
        return verdict("incomplete", reason="progress-witness")

    # The response search starts at the trigger. Reattach a path from reset.
    start = result.stem[0].state
    prefix = path_to(graph, start)
    if prefix is None or not prefix or prefix[-1].state != start or not trigger(start):
        raise RuntimeError("progress witness has no reachable trigger")
    steps = (*prefix, *result.stem[1:], *result.cycle)
    trigger_index = len(prefix) - 1
    if any(step.state not in edges or goal(step.state) for step in steps[trigger_index:]):
        raise RuntimeError("progress witness does not keep the goal pending")
    cycle_start: int | None = None
    fairness: dict[str, Json] = {}
    if result.cycle:
        cycle_start = len(steps) - 1 - len(result.cycle)
        if steps[cycle_start].state != steps[-1].state:
            raise RuntimeError("progress witness cycle does not close")
        for name in (*query.weak_fair, *query.strong_fair):
            enabled = sum(any(label == name for label, _ in edges[step.state]) for step in result.cycle)
            taken = sum(step.action == name for step in result.cycle)
            if not taken and (enabled == len(result.cycle) or (name in query.strong_fair and enabled)):
                raise RuntimeError(f"progress witness violates fairness of {name}")
            fairness[name] = {"enabled_steps": enabled, "taken_steps": taken}
    elif edges[steps[-1].state]:
        raise RuntimeError("finite progress witness does not end at a terminal state")

    step_size = model.step_size
    if sum(step_size + len(step.action) for step in steps) > MAX_TRACE_BYTES:
        return verdict("incomplete", reason="trace-limit")
    trace: list[Json] = [{"action": step.action if index else None, "state": model.unpack(step.state)}
                         for index, step in enumerate(steps)]
    recording = canonical_bytes({"machine": machine, "source_sha256": search["source_sha256"], "trace": trace})
    if len(recording) > MAX_TRACE_BYTES:
        return verdict("incomplete", reason="trace-limit")
    checked = replay(source, tree, machine, recording)
    if checked["status"] == "incomplete":
        return verdict("incomplete", reason=checked["reason"])
    if checked["status"] != "prefix-checked":
        raise RuntimeError("could not replay the progress witness")
    return verdict("counterexample", counterexample={
        "trace": trace, "trigger_index": trigger_index, "cycle_start": cycle_start, "fairness": fairness,
    })


def _paths(model: _Model, history: _History, edges: _Graph, depth: int) -> Iterator[list[_Edge] | None]:
    """Emit one path per enabled walk of the requested depth and each earlier terminal history."""
    if not model.actions:
        yield []
        return
    actions = {action.name: action for action in model.actions}
    distance = [0]
    tree: set[tuple[int, str]] = set()
    for index in range(1, len(history.states)):
        parent = history.parents[index]
        distance.append(distance[parent] + 1)
        tree.add((parent, model.actions[history.actions[index]].name))

    # Each requested history follows the discovery tree up to a unique first
    # departure, after which at most depth actions (including that departure)
    # remain. Visit tree children in the outer loop so convergent histories
    # stay distinct without generating duplicate paths or expanding cycles forever.
    for index, state in enumerate(history.states):
        stack = [iter(edges[state])]
        walk: list[_Edge] = []
        while stack:
            edge = next(stack[-1], None)
            if edge is None:
                stack.pop()
                if walk:
                    walk.pop()
                continue
            name, successor = edge
            step = (successor, actions[name])
            if distance[index] + len(walk) + 1 >= depth or not edges[successor]:
                yield _path(model, index, history, (*walk, step))
            if len(walk) + 1 < depth and (walk or (index, name) not in tree):
                walk.append(step)
                stack.append(iter(edges[successor]))


def _observe_edges(
    source: bytes,
    tree: Json,
    machine: str,
    model: _Model,
    history: _History,
    edges: _Graph,
    transitions: int,
    observer: _Observer,
    depth: int,
    search: dict[str, Json],
    samples: list[list[Json]] | None,
) -> dict[str, Json]:
    """Compare exact observations with previously checked states, including every intermediate step."""
    checked: set[tuple[int, str]] = set()
    sequences = events = runs = received = 0
    observations = hashlib.sha256()

    def verdict(status: str, **detail: Json) -> dict[str, Json]:
        return {**search, "scope": "observed-reachable-edges", "status": status,
                "observer_depth": depth, "checked_sequences": sequences, "checked_edges": len(checked),
                "runs": runs, "events": events, "observations_sha256": observations.hexdigest(), **detail}

    if depth == 1 and transitions > MAX_RUNS:
        return verdict("incomplete", reason="run-limit")
    if transitions >= MAX_OBSERVATIONS:
        return verdict("incomplete", reason="observation-limit")
    for path in _paths(model, history, edges, depth):
        if runs >= MAX_RUNS:
            return verdict("incomplete", reason="run-limit")
        limit = min(MAX_TRACE_BYTES, MAX_OBSERVER_BYTES - received)
        if path is None or limit <= 0:
            return verdict("incomplete", reason="trace-limit")
        if events + runs + len(path) + 1 > MAX_OBSERVATIONS:
            return verdict("incomplete", reason="observation-limit")
        if samples is not None:
            rows = events + runs + len(path) + 1
            if (rows > MAX_OBSERVER_REPLAY_ROWS or rows * len(model.fields) > MAX_OBSERVER_REPLAY_FIELDS
                    or (events + len(path)) * transitions > MAX_OBSERVER_REPLAY_WORK):
                return verdict("incomplete", reason="observer-replay-limit")
        requested = tuple(action.name for _, action in path)
        runs += 1
        try:
            raw = observer(requested, limit)
        except subprocess.TimeoutExpired:
            return verdict("incomplete", reason="observer-timeout", actions=list(requested))
        if len(raw) > limit:
            return verdict("incomplete", reason="trace-limit")
        received += len(raw)
        observations.update(hashlib.sha256(raw).digest())
        trace: list[Json] = []
        lines = BytesIO(raw)
        for index in range(len(path) + 1):
            label = None if index == 0 else requested[index - 1]
            line = next(lines, None)
            if line is None:
                return verdict("mismatch", reason="missing-step", index=index, actions=list(requested))
            step = decode_object(line, max_bytes=MAX_TRACE_BYTES)
            if set(step) != {"action", "state"}:
                raise ValueError(f"expected action and state in observer run {runs} at index {index}")
            if step["action"] != label:
                return verdict("mismatch", reason="action", index=index, actions=list(requested),
                               observed_action=cast("Json", step["action"]))
            trace.append({"action": label, "state": cast("Json", step["state"])})
            expected = model.unpack(model.initial if index == 0 else path[index - 1][0])
            if not _matches(step["state"], expected):
                # Publish a standalone failing prefix only after ordinary replay confirms the same failure.
                recording: dict[str, Json] = {"machine": machine, "source_sha256": search["source_sha256"],
                                              "trace": trace}
                encoded = canonical_bytes(recording)
                if len(encoded) > MAX_TRACE_BYTES:
                    return verdict("incomplete", reason="trace-limit")
                failure = replay(source, tree, machine, encoded)
                if failure["status"] == "incomplete":
                    return verdict("incomplete", reason=failure["reason"])
                if (failure.get("reason"), failure.get("index"), failure.get("expected")) != ("state", index, expected):
                    raise RuntimeError("could not replay the observation mismatch")
                return verdict("mismatch", reason="state", index=index, expected=expected,
                               actions=list(requested), recording=recording)
            if index:
                events += 1
        if next(lines, None) is not None:
            return verdict("mismatch", reason="extra-step", index=len(trace), actions=list(requested))
        if samples is not None:
            samples.append(trace)
        if len(path) >= depth:
            sequences += 1
        previous = model.initial
        for state, action in path:
            checked.add((previous, action.name))
            previous = state
    if len(checked) != transitions:
        raise RuntimeError("observer coverage differs from the explored graph")
    return verdict("edges-checked")


def _run_observer(executable: Path, actions: tuple[str, ...], limit: int, deadline: float) -> bytes:
    # Prefill the bounded input so a writer that never reads cannot block the deadline.
    with tempfile.TemporaryFile() as commands:
        commands.writelines(name.encode() + b"\n" for name in actions)
        commands.seek(0)
        start = time.monotonic()
        timeout = min(OBSERVER_TIMEOUT, deadline - start)
        if timeout <= 0:
            raise subprocess.TimeoutExpired(str(executable), 60)
        stop = start + timeout
        with subprocess.Popen([str(executable)], stdin=commands, stdout=subprocess.PIPE) as process:
            try:
                if process.stdout is None:
                    raise RuntimeError("missing observer output pipe")
                fd = process.stdout.fileno()
                data = bytearray()
                with selectors.DefaultSelector() as selector:
                    selector.register(fd, selectors.EVENT_READ)
                    while True:
                        remaining = stop - time.monotonic()
                        if remaining <= 0 or not selector.select(timeout=remaining):
                            raise subprocess.TimeoutExpired(str(executable), timeout)
                        chunk = os.read(fd, min(65_536, limit + 1 - len(data)))
                        if not chunk:
                            break
                        data.extend(chunk)
                        if len(data) > limit:
                            return data.take_bytes()
                if process.wait(timeout=stop - time.monotonic()):
                    raise ValueError(f"observer exited with {process.returncode} for actions {actions}")
                return data.take_bytes()
            finally:
                if process.poll() is None:
                    process.kill()
                    process.wait()


def conform(source: bytes, tree: Json, machine: str, executable: Path,
            *, max_states: int = DEFAULT_MAX_STATES, observer_depth: int = 1,
            replay_rocq: bool = False) -> dict[str, Json]:
    """Run a trusted [reset observer](../../docs/tooling/model-checking.md#checking-every-edge) per path."""
    snapshot = read_source(executable.absolute(), max_bytes=MAX_OBSERVER_BYTES)
    if len(snapshot.data) > MAX_OBSERVER_BYTES:
        raise ValueError("observer executable exceeds size limit")
    deadline = time.monotonic() + 60

    def observe(actions: tuple[str, ...], limit: int) -> bytes:
        return _run_observer(snapshot.path, actions, limit, deadline)

    result = check(source, tree, machine, max_states=max_states, observer=observe,
                   observer_depth=observer_depth, replay_rocq=replay_rocq)
    ensure_unchanged(snapshot)
    return {**result, "observer_sha256": hashlib.sha256(snapshot.data).hexdigest()}
