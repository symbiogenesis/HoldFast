# SPDX-License-Identifier: Apache-2.0
"""Check closed cell clients with [scoped callbacks](../../docs/extensions/interior-mutability.md#checked-dynamic-borrows).

Only the bracket operations can manufacture or release a guard. The source
asserts the outcome of each call. The [protocol checker](mutation_laws.py)
independently derives those outcomes before a trace can reach Rocq.
"""

from collections.abc import Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import cast

from toolchain import parser, rocq_cache, solver_ledger
from toolchain.ast import DECIMAL, HoldFastError, position, source_text
from toolchain.hashing import sha256_bytes
from toolchain.mutation_laws import (
    MutationCellChecker,
    MutationScenario,
    MutationStep,
    ResourceNode,
    capture_profile,
    retained_frames,
)

type Node = Mapping[str, object]
type Trace = list[tuple[MutationStep, Node]]
type Binding = _Cell | _Scalar | _Callback
type Action = _Call | _Access | _Delegate | _Checkpoint


@dataclass(frozen=True)
class _Cell:
    name: str
    resource: ResourceNode


@dataclass(frozen=True)
class _Scalar:
    typ: str
    resource: ResourceNode
    literal: int | bool | None


@dataclass(frozen=True)
class _Callback:
    identity: int
    source: Node
    mode: str
    actions: list[Action]
    resource: ResourceNode
    captures: dict[str, Binding]

    def receipt(self) -> dict[str, object]:
        return {
            "callback_id": self.identity, "span": self.source["span"], "mode": self.mode,
            "captures": _captures(self.captures), "structural": capture_profile(self.resource),
            **{key: capture_profile(node) for key, node in retained_frames((self.resource,)).items()},
        }


def _captures(bindings: dict[str, Binding]) -> list[dict[str, object]]:
    captures: list[dict[str, object]] = []
    for name, binding in bindings.items():
        if isinstance(binding, _Cell):
            captures.append({"name": name, "cell_id": binding.resource.cell_id})
        elif isinstance(binding, _Scalar):
            captures.append({"name": name, "slot": binding.resource.value, "type": binding.typ})
        else:
            captures.append({"name": name, "callback_id": binding.identity})
    return captures


@dataclass(frozen=True)
class _Checkpoint:
    source: Node
    bindings: dict[str, Binding]


@dataclass(frozen=True)
class _Call:
    source: Node
    claim: Node
    cell: _Cell
    callback: _Callback
    expected: str


@dataclass(frozen=True)
class _Access:
    source: Node
    index: int
    operand: int | bool | _Scalar
    snapshot: bool = False


@dataclass(frozen=True)
class _Delegate:
    source: Node
    callback_id: int


@dataclass
class _Scope:
    parent: _Scope | None = None
    # A view or outcome reserves a name but is never an eligible capture.
    bindings: dict[str, Binding | None] = field(default_factory=dict)
    captures: dict[str, Binding] = field(default_factory=dict)

    def bound(self, name: str) -> bool:
        return name in self.bindings or (self.parent is not None and self.parent.bound(name))

    def resolve(self, name: str) -> Binding | None:
        if name in self.bindings:
            return self.bindings[name]
        if self.parent is None:
            return None
        # Crossing each lexical boundary retains the binding there, even
        # when its only use is in a further nested callback.
        binding = self.parent.resolve(name)
        if binding is not None:
            self.captures[name] = binding
        return binding


def _node(raw: object) -> Node:
    if not isinstance(raw, dict):
        raise HoldFastError("protocol", 1, 1, "expected a located syntax node")
    return cast("Node", raw)


class _Client:
    def __init__(self, source: bytes, capacity: int) -> None:
        self.source = source
        self.capacity = capacity
        self.calls = 0
        self.executed_calls = 0
        self.access_count = 0
        self.callback_count = 0
        self.callbacks: list[_Callback] = []
        self.slot_count = 0
        self.storage: dict[str, list[int | bool]] = {}
        self.delegations: list[dict[str, object]] = []
        self.checkpoints: list[dict[str, object]] = []
        self.helper: str | None = None
        self.capture_budget = 8192
        self.payload_type = "byte"
        self.records: dict[str, dict[str, str]] = {}
        self.fields: dict[tuple[str, ...], tuple[int, str]] = {}

    def error(self, node: Node, message: str) -> HoldFastError:
        start = cast("list[int]", node["span"])[0]
        site = position(self.source[:start].decode("utf-8"))
        return HoldFastError("type", site.line, site.column, message)

    def byte(self, node: Node) -> int:
        raw = node.get("value")
        if node.get("kind") == "nat" and node.get("suffix") == "u8" and isinstance(raw, str) and DECIMAL.fullmatch(raw):
            digits = raw.replace("_", "").lstrip("0") or "0"
            if len(digits) <= 3 and int(digits) <= 255:
                return int(digits)
        raise self.error(node, "expected a byte literal in range")

    def binding(self, stmt: Node, scope: _Scope) -> str:
        name = _node(stmt["name"])["text"]
        if (not isinstance(name, str) or scope.bound(name) or name in {"BorrowCell", "Dup", "Dispose", "_", "this", self.helper}
                or name in self.records):
            raise self.error(stmt, "a cell, guard or result name cannot shadow another binding")
        if stmt.get("grade") is not None or stmt.get("const"):
            raise self.error(stmt, "expected an ungraded cell binding")
        return name

    def call(self, stmt: Node) -> tuple[str, str, Node]:
        match stmt:
            case {"type": None, "value": {"kind": "call",
                  "callee": {"kind": "member", "name": {"text": str(method)},
                             "value": {"kind": "name", "name": {"text": str(receiver)}}},
                  "arguments": [{"kind": "argument", "label": None, "value": dict(arg)}]}}:
                return receiver, method, _node(arg)
            case _:
                raise self.error(stmt, "expected a sealed cell operation with one positional argument")

    def declare_record(self, declaration: Node) -> None:
        match declaration:
            case {"kind": "record", "name": {"text": str(name)}, "modifiers": [] | ["public"],
                  "generics": [], "parameters": [_, *_] as params, "contracts": [], "declarations": []}:
                if name in self.records or name in {
                    "BorrowCell", "LocalCell", "Dup", "Dispose", "byte", "bool", "Unit", "Nat", "Type", "_", "this",
                    "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "usize", "char",
                }:
                    raise self.error(declaration, "expected a fresh payload record name")
                fields: dict[str, str] = {}
                for raw in params:
                    field = _node(raw)
                    match field:
                        case {"kind": "parameter", "name": {"text": str(label)}, "grade": None,
                              "type": {"kind": "type", "arguments": [], "name": {"text": str(typ)}}} if (
                                  not field.get("const") and label not in {"_", "this", "Type"}
                                  and (typ in {"byte", "u8", "bool"} or typ in self.records)
                              ):
                            if label in fields:
                                raise self.error(field, "duplicate scoped cell field")
                            fields[label] = "byte" if typ == "u8" else typ
                        case _:
                            raise self.error(field, "a scoped cell record requires named, ungraded byte, bool or earlier record fields")
                self.records[name] = fields
                self.payload_type = name
            case _:
                raise self.error(declaration, "expected a nonempty plain record for the scoped cell payload")

    def literal(self, node: Node, typ: str) -> int | bool:
        if typ == "byte":
            return self.byte(node)
        raw = node.get("value")
        if node.get("kind") == "bool" and isinstance(raw, bool):
            return raw
        raise self.error(node, "expected a Boolean literal")

    def initialize_fields(
        self, node: Node, typ: str, path: tuple[str, ...], values: list[int | bool],
    ) -> None:
        fields = self.records.get(typ)
        if fields is None:
            if len(values) >= 32:
                raise self.error(node, "scoped cell exceeds 32 payload fields")
            self.fields[path] = len(values), typ
            values.append(self.literal(node, typ))
            return
        match node:
            case {"kind": "call", "callee": {"kind": "name", "name": {"text": name}},
                  "arguments": list(args)} if name == typ and len(args) == len(fields):
                for (label, child_type), arg in zip(fields.items(), args, strict=True):
                    match arg:
                        case {"kind": "argument", "label": None, "value": dict(child)}:
                            self.initialize_fields(child, child_type, (*path, label), values)
                        case _:
                            raise self.error(_node(arg), "expected a positional field initializer")
            case _:
                raise self.error(node, f"expected {typ} constructed with {len(fields)} positional arguments")

    def view_path(self, node: Node, view: str) -> tuple[str, ...] | None:
        labels: list[str] = []
        while node["kind"] == "member":
            labels.append(str(_node(node["name"])["text"]))
            node = _node(node["value"])
        if node["kind"] != "name" or _node(node["name"])["text"] != view:
            return None
        path = tuple(reversed(labels))
        return path if path in self.fields or (not self.fields and not path) else None

    def outcome(self, stmt: Node, name: str) -> str:
        match stmt:
            case {"kind": "assert", "by": None,
                  "value": {"kind": "is", "value": {"kind": "name", "name": {"text": used}},
                            "pattern": {"kind": "constructor_pattern", "name": {"text": tag},
                                        "arguments": args}}} if used == name:
                match tag, args:
                    case "Updated", [{"kind": "unit_pattern"}]:
                        return "ok"
                    case "BorrowConflict", []:
                        return "conflict"
                    case "CapacityExhausted", []:
                        return "capacity"
                    case _:
                        pass
            case _:
                pass
        raise self.error(stmt, f"expected an immediate outcome assertion for '{name}'")

    def slot(self) -> ResourceNode:
        self.slot_count += 1
        return ResourceNode("scalar", value=self.slot_count)

    def initialize(self, stmt: Node, scope: _Scope) -> MutationStep:
        if len(self.storage) >= 32:
            raise self.error(stmt, "cell client exceeds 32 fresh cells")
        name = self.binding(stmt, scope)
        constructor, method, value = self.call(stmt)
        if (constructor, method) != ("BorrowCell", "New"):
            raise self.error(stmt, "expected a fresh BorrowCell")
        identity = len(self.storage) + 1
        # The protocol language has a separate namespace for cell identities.
        key = f"bcell{identity}"
        args: dict[str, object] = {"cell": key, "cell_id": identity, "max_readers": self.capacity}
        if not self.storage and not self.records and value["kind"] == "bool":
            self.payload_type = "bool"
        values: list[int | bool] = []
        if self.payload_type == "byte":
            values.append(self.byte(value))
            args["val"] = values[0]
            payload = self.slot()
        else:
            self.initialize_fields(value, self.payload_type, (), values)
            args["fields"] = values
            payload = ResourceNode("frame", children=tuple(self.slot() for _ in values))
        self.storage[key] = values.copy()
        scope.bindings[name] = _Cell(key, ResourceNode("borrow_cell", cell_id=identity, children=(payload,)))
        return MutationStep("init_borrow_cell", args)

    def callback(self, node: Node, parent: _Scope, required: str = "") -> _Callback:
        self.callback_count += 1
        if self.callback_count > 32:
            raise self.error(node, "cell client exceeds 32 callback definitions")
        identity = self.callback_count
        scope = _Scope(parent)
        match node:
            case {"kind": "lambda", "body": {"kind": "block", "statements": list(body)},
                  "parameters": [{"kind": "lambda_parameter",
                                  "type": {"kind": "modified_type", "modifier": "scoped", "lifetime": None,
                                           "type": {"kind": "modified_type", "modifier": "in" | "ref" as modifier,
                                                    "lifetime": None, "type": {"kind": "type", "arguments": [],
                                                                                "name": {"text": payload}}}}} as param]} if payload == self.payload_type:
                mode = "read" if modifier == "in" else "write"
                if required and required != mode:
                    raise self.error(node, f"expected a {required} callback with the matching parameter mode")
                view = self.binding(_node(param), scope)
                scope.bindings[view] = None
            case _:
                raise self.error(node, f"expected a scoped {self.payload_type} callback with the matching parameter mode")

        actions = self.block([_node(s) for s in body], node, scope, mode, view)
        resource = ResourceNode("closure", children=tuple(b.resource for b in scope.captures.values()))
        self.charge(node, [resource])
        closure = _Callback(identity, node, mode, actions, resource, scope.captures)
        self.callbacks.append(closure)
        return closure

    def charge(self, site: Node, pending: list[ResourceNode]) -> None:
        # Acyclic references between named callbacks can still produce
        # exponentially large trees. Bound expansion before classification.
        while pending:
            self.capture_budget -= 1
            if self.capture_budget < 0:
                raise self.error(site, "cell client exceeds 8192 retained resource nodes")
            node = pending.pop()
            pending.extend(node.children)

    def bracket(self, stmt: Node, claim: Node, result: str, scope: _Scope) -> _Call:
        self.calls += 1
        if self.calls > 32:
            raise self.error(stmt, "cell client exceeds 32 scoped calls")
        receiver, method, argument = self.call(stmt)
        cell = scope.resolve(receiver)
        if not isinstance(cell, _Cell) or method not in ("WithTryRead", "WithTryWrite"):
            raise self.error(stmt, "only a known cell's scoped read or write may acquire a guard")
        mode = "read" if method == "WithTryRead" else "write"
        expected = self.outcome(claim, result)
        if argument["kind"] == "name":
            callback = scope.resolve(str(_node(argument["name"])["text"]))
            if not isinstance(callback, _Callback) or callback.mode != mode:
                raise self.error(argument, f"expected a checked {mode} callback with the matching parameter mode")
        else:
            callback = self.callback(argument, scope, mode)
        return _Call(stmt, claim, cell, callback, expected)

    def access(
        self, stmt: Node, target: Node, value: Node | None, scope: _Scope, mode: str, view: str, *, writing: bool,
    ) -> _Access:
        path = self.view_path(target, view)
        required = "write" if writing else "read"
        if mode != required or path is None:
            action = "assignment" if writing else "an observation"
            raise self.error(stmt, f"{action} requires the current scoped {required} view")
        index, typ = self.fields[path] if self.fields else (0, "byte")
        if value is None:
            return _Access(stmt, index, _Scalar(typ, self.slot(), None), snapshot=True)
        if value["kind"] == "name":
            operand = scope.resolve(str(_node(value["name"])["text"]))
            if not isinstance(operand, _Scalar) or operand.typ != typ:
                raise self.error(value, f"expected a copied {typ} value without a guard or cell")
            return _Access(stmt, index, operand)
        return _Access(stmt, index, self.literal(value, typ))

    def block(
        self, statements: list[Node], owner: Node, scope: _Scope, mode: str = "", view: str = "",
    ) -> list[Action]:
        if not statements or statements[-1]["kind"] != "return":
            raise self.error(owner, "guard scope must end with a unit return")
        terminal = statements[-1]
        if not isinstance(terminal.get("value"), dict) or _node(terminal["value"])["kind"] != "unit":
            raise self.error(terminal, "a scoped view cannot escape in a callback result")
        actions: list[Action] = []
        replaced = False
        remaining = iter(statements[:-1])
        for stmt in remaining:
            match stmt:
                case {"kind": "let", "type": None, "value": dict(value)}:
                    name = self.binding(stmt, scope)
                    match value:
                        case {"kind": "unary", "operator": {"text": "shared_ref"},
                              "value": {"kind": "name", "name": {"text": str(base)}}}:
                            cell = scope.resolve(base)
                            if not isinstance(cell, _Cell):
                                raise self.error(stmt, "only a known cell may supply a shared cell alias")
                            scope.bindings[name] = cell
                        case {"kind": "lambda"}:
                            scope.bindings[name] = self.callback(value, scope)
                        case {"kind": "nat" | "bool" as kind}:
                            typ = "bool" if kind == "bool" else "byte"
                            scope.bindings[name] = _Scalar(typ, self.slot(), self.literal(value, typ))
                        case {"kind": "name" | "member"}:
                            copied = self.access(stmt, value, None, scope, mode, view, writing=False)
                            scope.bindings[name] = cast("_Scalar", copied.operand)
                            actions.append(copied)
                        case _:
                            actions.append(self.bracket(stmt, next(remaining, terminal), name, scope))
                            scope.bindings[name] = None
                case {"kind": "assert", "by": None, "value": {"kind": "call",
                      "callee": {"kind": "name", "name": {"text": "Dup" | "Dispose" as predicate}},
                      "arguments": [{"kind": "argument", "label": None,
                                     "value": {"kind": "name", "name": {"text": str(subject)}}}]}} if not mode:
                    closure = scope.resolve(subject)
                    if not isinstance(closure, _Callback):
                        raise self.error(stmt, "expected a checked callback for a capture assertion")
                    if not capture_profile(closure.resource)[str(predicate).lower()]:
                        raise self.error(stmt, f"{predicate} fails for the transitive captures of '{subject}'")
                case {"kind": "assert", "by": None, "value": {"kind": "binary", "operator": {"text": "=="},
                      "left": dict(observed), "right": dict(expected)}}:
                    actions.append(self.access(stmt, observed, expected, scope, mode, view, writing=False))
                case {"kind": "assignment", "operator": {"text": "="},
                      "target": dict(target), "value": dict(rhs)}:
                    actions.append(self.access(stmt, target, rhs, scope, mode, view, writing=True))
                    if not self.fields and replaced:
                        raise self.error(stmt, "one replacement per scoped byte write is supported")
                    replaced = True
                case {"kind": "expression_statement", "value": {"kind": "unary", "operator": {"text": "await"},
                      "value": {"kind": "call", "callee": {"kind": "name", "name": {"text": str(helper)}},
                                "arguments": []}}} if not mode:
                    if helper != self.helper:
                        raise self.error(stmt, "await requires the checked direct helper of an async client")
                    bindings = {k: v for k, v in scope.bindings.items() if v is not None}
                    self.charge(stmt, [binding.resource for binding in bindings.values()])
                    actions.append(_Checkpoint(stmt, bindings))
                case {"kind": "expression_statement", "value": {"kind": "call",
                      "callee": {"kind": "name", "name": {"text": str(delegate)}},
                      "arguments": [{"kind": "argument", "label": None,
                                     "value": {"kind": "unary", "operator": {"text": modifier},
                                               "value": {"kind": "name", "name": {"text": argument}}}}]}} if mode:
                    callback = scope.resolve(delegate)
                    if not isinstance(callback, _Callback):
                        raise self.error(stmt, "a guard scope excludes unsealed calls")
                    if (callback.mode != mode or argument != view
                            or modifier != ("ref" if mode == "write" else "in")):
                        raise self.error(stmt, "delegation requires the current scoped view with its original mode")
                    # A synchronous delegate has no continuation after the
                    # call. Its already resolved operations use this guard.
                    if len(actions) + len(callback.actions) >= 160:
                        raise self.error(stmt, "callback exceeds 160 expanded actions")
                    if mode == "write" and not self.fields and any(isinstance(a, _Access) for a in callback.actions):
                        if replaced:
                            raise self.error(stmt, "one replacement per scoped byte write is supported")
                        replaced = True
                    actions.append(_Delegate(stmt, callback.identity))
                    actions.extend(callback.actions)
                case _:
                    raise self.error(stmt, "a guard scope excludes suspension, capture, early exit and unsealed calls")
        return actions

    def execute(
        self, call: _Call, trace: Trace, captured: dict[int, int | bool], parents: tuple[ResourceNode, ...] = (),
    ) -> None:
        # Only successful acquisitions execute a body. The protocol checker
        # independently computes the verdict before accepting the trace.
        self.executed_calls += 1
        if self.executed_calls > 32:
            raise self.error(call.source, "cell client exceeds 32 executed scoped calls")
        guard = f"guard{self.executed_calls}"
        cell = call.cell.name
        mode = call.callback.mode
        acquire = MutationStep(f"try_{mode}", {
            "cell": cell, "guard": guard, "expect": call.expected, "verdict": guard,
            "callback_id": call.callback.identity, "call_span": call.source["span"],
        })
        trace.append((acquire, call.claim))
        if call.expected != "ok":
            trace.append((MutationStep("consume_verdict", {"verdict": guard}), call.claim))
            return
        stack = (*parents, call.callback.resource)
        self.charge(call.source, list(stack))
        trace.append((MutationStep("check_guarded_capture", {
            "guard": guard, "resource": call.callback.resource,
        }), call.source))
        snapshots = captured.copy()
        release: dict[str, object] = {"cell": cell, "guard": guard}
        for action in call.callback.actions:
            if isinstance(action, _Call):
                self.execute(action, trace, snapshots, stack)
                continue
            if isinstance(action, _Delegate):
                self.delegations.append({
                    "guard": guard, "cell": cell, "callback_id": action.callback_id, "span": action.source["span"],
                })
                continue
            if isinstance(action, _Checkpoint):
                raise self.error(action.source, "a guard scope excludes suspension")
            self.access_count += 1
            if self.access_count > 128:
                raise self.error(action.source, "cell client exceeds 128 executed scalar accesses")
            operand = action.operand
            args: dict[str, object] = {"cell": cell, "guard": guard}
            if isinstance(operand, _Scalar):
                slot = operand.resource.value
                if action.snapshot:
                    snapshots[slot] = self.storage[cell][action.index]
                    args["snapshot_slot"] = slot
                value = operand.literal if operand.literal is not None else snapshots[slot]
            else:
                value = operand
            if mode == "write":
                self.storage[cell][action.index] = value
                if not self.fields:
                    release["val"] = value
                    continue
            if self.fields:
                op = "write_field" if mode == "write" else "observe_field"
                args.update(index=action.index, value=value)
            else:
                op = "observe_read"
                args["val"] = value
            trace.append((MutationStep(op, args), action.source))
        trace.append((MutationStep(f"release_{mode}", release), call.callback.source))

    def unit_body(self, body: object, owner: Node) -> None:
        match body:
            case {"kind": "block", "statements": [{"kind": "return", "value": {"kind": "unit"}}]}:
                return
            case _:
                raise self.error(owner, "ready helper and cancellation paths require exactly a unit return")

    def ready_helper(self, decl: Node, entry: str) -> None:
        match decl:
            case {"kind": "function", "modifiers": ["async"], "name": {"text": str(name)},
                  "result": {"kind": "type", "arguments": [], "name": {"text": "Unit"}},
                  "generics": [], "parameters": [], "contracts": [], "body": body, "cancel": cancel}:
                if name == entry or name in self.records or name in {"BorrowCell", "Dup", "Dispose"}:
                    raise self.error(decl, "expected a fresh ready helper name")
                self.unit_body(body, decl)
                self.unit_body(cancel, decl)
                self.helper = name
            case _:
                raise self.error(decl, "expected a closed async Unit helper")

    def checkpoint(self, checkpoint: _Checkpoint, trace: Trace) -> None:
        if len(self.checkpoints) >= 32:
            raise self.error(checkpoint.source, "cell client exceeds 32 ready checkpoints")
        frames = retained_frames(tuple(binding.resource for binding in checkpoint.bindings.values()))
        self.checkpoints.append({
            "span": checkpoint.source["span"], "helper": self.helper, "captures": _captures(checkpoint.bindings),
            **{key: capture_profile(node) for key, node in frames.items()},
        })
        trace.append((MutationStep("check_exit", {"kind": "await"}), checkpoint.source))
        for resource in frames.values():
            for op in ("check_capture", "check_suspend", "check_dispose"):
                trace.append((MutationStep(op, {"resource": resource}), checkpoint.source))

    def compile(self, root: Node) -> Trace:
        match root["declarations"]:
            case [*records, {"kind": "function", "modifiers": ["public"] | ["public", "async"] as modifiers,
                  "name": {"text": str(entry)},
                  "result": {"kind": "type", "arguments": [], "name": {"text": "Unit"}},
                  "generics": [], "parameters": [], "contracts": [], "cancel": cancel,
                  "body": {"kind": "block", "statements": [{"kind": "var"} as declaration, *rest]}} as function]:
                helper = _node(records.pop()) if records and modifiers == ["public", "async"] else None
                for record in records:
                    self.declare_record(_node(record))
                if entry in self.records or entry in {"BorrowCell", "Dup", "Dispose"}:
                    raise self.error(_node(function), "expected a fresh cell client name")
                if modifiers == ["public", "async"]:
                    if helper is None:
                        raise self.error(_node(function), "an async cell client requires a ready helper")
                    self.ready_helper(helper, entry)
                    self.unit_body(cancel, _node(function))
                elif cancel is not None:
                    raise self.error(_node(function), "cancellation requires an async client")
            case _:
                raise self.error(root, "expected one closed public Unit function beginning with a fresh cell")
        scope = _Scope()
        initial = _node(declaration)
        trace: Trace = [(self.initialize(initial, scope), initial)]
        statements = [_node(s) for s in rest]
        while statements and statements[0]["kind"] == "var":
            stmt = statements.pop(0)
            trace.append((self.initialize(stmt, scope), stmt))
        for action in self.block(statements, root, scope):
            if isinstance(action, _Call):
                self.execute(action, trace, {})
            elif isinstance(action, _Checkpoint):
                self.checkpoint(action, trace)
        if self.helper is not None and not self.checkpoints:
            raise self.error(initial, "an async cell client must await its checked helper")
        if not self.executed_calls:
            raise self.error(initial, "a cell client must exercise at least one scoped call")
        trace.append((MutationStep("check_exit"), statements[-1]))
        return trace


def check_source(compiled: parser.Build, source: bytes, *, capacity: int, replay_rocq: bool) -> dict[str, object]:
    """Check a source-bound client at a given reader capacity, retaining each step's source location."""
    source_text(source)
    if not 0 <= capacity <= 32:
        raise ValueError("expected a reader capacity from 0 through 32")
    parsed = parser.parse_source(compiled, source, surface=True)
    client = _Client(source, capacity)
    trace = client.compile(_node(parsed["ast"]))
    callbacks = sorted(client.callbacks, key=lambda callback: callback.identity)
    for callback in callbacks:
        for resource in (callback.resource, *retained_frames((callback.resource,)).values()):
            trace.append((MutationStep("check_capture", {"resource": resource}), callback.source))
    scenario = MutationScenario("ScopedBorrow", tuple(step for step, _ in trace))
    verdict = MutationCellChecker().verify(scenario)
    if not verdict.accepted:
        failure = verdict.diagnostics[0]
        raise client.error(trace[failure.step_index][1], f"{failure.code}: {failure.message}")
    proof = verdict.emitted_gallina.encode("utf-8")
    solver_ledger.check_kernel_profile(verdict.emitted_gallina)
    if solver_ledger.ledger(verdict.emitted_gallina):
        raise ValueError("guard replay introduced solver assumptions")
    if replay_rocq:
        laws = Path(__file__).resolve().parents[1] / "rocq" / "mutation_cell_laws.v"
        axioms, _, _ = rocq_cache.verify_gallina_units(
            [("mutation_cell_laws.v", laws.read_bytes()), ("scoped_borrow.v", proof)],
            audit_imports=("scoped_borrow",),
            theorem_refs=("MutationProtocol_ScopedBorrow.protocol_sound",),
            module_name="MutationProtocol_ScopedBorrow",
            audit_filename="AuditBorrow.v",
            prefix="holdfast-scoped-borrow-",
        )
        if axioms:
            raise ValueError(f"guard replay relies on assumptions {axioms}")
    return {
        "source_sha256": sha256_bytes(source),
        "gallina_sha256": sha256_bytes(proof),
        "max_readers": capacity,
        "payload_type": client.payload_type,
        "callbacks": [callback.receipt() for callback in callbacks],
        "checkpoints": client.checkpoints,
        "delegations": client.delegations,
        "guarded_profiles": verdict.summary["guarded_profiles"],
        "fields": [{"path": list(path), "type": typ, "index": index} for path, (index, typ) in client.fields.items()],
        "trace": [{"op": step.op, "span": node["span"], **step.args} for step, node in trace
                  if "resource" not in step.args],
        "rocq_verified": replay_rocq,
    }
