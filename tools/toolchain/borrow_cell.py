# SPDX-License-Identifier: Apache-2.0
"""Check closed cell clients with [scoped callbacks](../../docs/extensions/interior-mutability.md#checked-dynamic-borrows).

Only the bracket operations can manufacture or release a guard. The source
asserts the outcome of each call. The [protocol checker](mutation_laws.py)
independently derives those outcomes before a trace can reach Rocq.
"""

from collections.abc import Mapping
from pathlib import Path
from typing import cast

from toolchain import parser, rocq_cache, solver_ledger
from toolchain.ast import DECIMAL, HoldFastError, position, source_text
from toolchain.hashing import sha256_bytes
from toolchain.mutation_laws import MutationCellChecker, MutationScenario, MutationStep

type Node = Mapping[str, object]
type Trace = list[tuple[MutationStep, Node]]


def _node(raw: object) -> Node:
    if not isinstance(raw, dict):
        raise HoldFastError("protocol", 1, 1, "expected a located syntax node")
    return cast("Node", raw)


class _Client:
    def __init__(self, source: bytes, capacity: int) -> None:
        self.source = source
        self.capacity = capacity
        self.calls = 0
        self.payload_type = "byte"
        self.fields: dict[str, str] = {}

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

    def binding(self, stmt: Node, names: set[str]) -> str:
        name = _node(stmt["name"])["text"]
        if not isinstance(name, str) or name in names or name == "BorrowCell" or (self.fields and name == self.payload_type):
            raise self.error(stmt, "a cell, guard or result name cannot shadow another binding")
        if stmt.get("grade") is not None:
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

    def declare_payload(self, declaration: Node) -> None:
        match declaration:
            case {"name": {"text": str(name)}, "modifiers": [] | ["public"],
                  "generics": [], "parameters": [dict(first), dict(second)], "contracts": [], "declarations": []}:
                if name not in {"BorrowCell", "byte", "Unit", "Nat", "Type", "bool", "_", "this"}:
                    fields: list[str] = []
                    for field in (first, second):
                        match field:
                            case {"kind": "parameter", "name": {"text": str(field_name)}, "grade": None,
                                  "type": {"kind": "type", "arguments": [], "name": {"text": "byte"}}} if not field.get("const") and field_name not in {"_", "this", "Type"}:
                                fields.append(field_name)
                            case _:
                                raise self.error(field, "a scoped cell record requires named, ungraded byte fields")
                    if fields[0] != fields[1]:
                        self.payload_type = name
                        self.fields = dict(zip(fields, ("val", "aux"), strict=True))
                        return
        raise self.error(declaration, "expected a plain record with two distinct byte fields for the scoped cell payload")

    def initial_payload(self, node: Node) -> dict[str, int]:
        if not self.fields:
            return {"val": self.byte(node)}
        match node:
            case {"kind": "call", "callee": {"kind": "name", "name": {"text": name}},
                  "arguments": [{"kind": "argument", "label": None, "value": dict(first)},
                                {"kind": "argument", "label": None, "value": dict(second)}]} if name == self.payload_type:
                return {"val": self.byte(first), "aux": self.byte(second)}
        raise self.error(node, f"expected {self.payload_type} constructed with two positional byte literals")

    def view_field(self, node: Node, view: str) -> str | None:
        match node:
            case {"kind": "name", "name": {"text": name}} if name == view and not self.fields:
                return "val"
            case {"kind": "member", "name": {"text": str(field)},
                  "value": {"kind": "name", "name": {"text": name}}} if name == view:
                return self.fields.get(field)
            case _:
                return None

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
        raise self.error(stmt, f"expected an immediate outcome assertion for '{name}'")

    def bracket(self, stmt: Node, claim: Node, result: str, cells: set[str], names: set[str]) -> Trace:
        self.calls += 1
        if self.calls > 32:
            raise self.error(stmt, "cell client exceeds 32 scoped calls")
        receiver, method, callback = self.call(stmt)
        if receiver not in cells or method not in ("WithTryRead", "WithTryWrite"):
            raise self.error(stmt, "only a known cell's scoped read or write may acquire a guard")
        mode = "read" if method == "WithTryRead" else "write"
        expected = self.outcome(claim, result)
        match callback:
            case {"kind": "lambda", "body": {"kind": "block", "statements": list(body)},
                  "parameters": [{"kind": "lambda_parameter",
                                  "type": {"kind": "modified_type", "modifier": "scoped", "lifetime": None,
                                           "type": {"kind": "modified_type", "modifier": modifier, "lifetime": None,
                                                    "type": {"kind": "type", "arguments": [], "name": {"text": payload_type}}}}} as param]} if payload_type == self.payload_type and modifier == ("in" if mode == "read" else "ref"):
                view = self.binding(_node(param), names)
            case _:
                raise self.error(callback, f"expected a scoped {self.payload_type} {mode} callback with the matching parameter mode")

        # Check skipped bodies for forbidden captures and writes, but only a
        # successful acquisition executes the body or acquires a release duty.
        guard = f"guard{self.calls}"
        inner, replacement = self.block([_node(s) for s in body], callback, cells, names | {view}, mode, view, guard)
        trace: Trace = [(MutationStep(f"try_{mode}", {"guard": guard, "expect": expected, "verdict": guard}), claim)]
        if expected != "ok":
            trace.append((MutationStep("consume_verdict", {"verdict": guard}), claim))
            return trace
        trace.extend(inner)
        args: dict[str, object] = {"guard": guard}
        if replacement is not None:
            field, value = replacement
            if self.fields:
                args.update(field=field, value=value)
            else:
                args["val"] = value
        trace.append((MutationStep(f"release_{mode}", args), callback))
        return trace

    def block(
        self, statements: list[Node], owner: Node, cells: set[str], names: set[str],
        mode: str = "", view: str = "", guard: str = "",
    ) -> tuple[Trace, tuple[str, int] | None]:
        if not statements or statements[-1]["kind"] != "return":
            raise self.error(owner, "guard scope must end with a unit return")
        terminal = statements[-1]
        if not isinstance(terminal.get("value"), dict) or _node(terminal["value"])["kind"] != "unit":
            raise self.error(terminal, "a scoped view cannot escape in a callback result")
        trace: Trace = []
        replacement: tuple[str, int] | None = None
        remaining = iter(statements[:-1])
        for stmt in remaining:
            match stmt:
                case {"kind": "let", "type": None, "value": {"kind": "unary", "operator": {"text": "shared_ref"},
                      "value": {"kind": "name", "name": {"text": str(base)}}}} if not mode and base in cells:
                    alias = self.binding(stmt, names)
                    cells.add(alias)
                    names.add(alias)
                case {"kind": "let"}:
                    result = self.binding(stmt, names)
                    names.add(result)
                    trace.extend(self.bracket(stmt, next(remaining, terminal), result, cells, names))
                case {"kind": "assert", "by": None, "value": {"kind": "binary", "operator": {"text": "=="},
                      "left": dict(observed), "right": dict(value)}}:
                    field = self.view_field(observed, view)
                    if mode != "read" or field is None:
                        raise self.error(stmt, "an observation requires the current scoped read view")
                    trace.append((MutationStep("observe_read", {"guard": guard, field: self.byte(value)}), stmt))
                case {"kind": "assignment", "operator": {"text": "="},
                      "target": dict(target), "value": dict(value)}:
                    field = self.view_field(target, view)
                    if mode != "write" or field is None:
                        raise self.error(stmt, "assignment requires the current scoped write view")
                    if replacement is not None:
                        raise self.error(stmt, "one replacement per scoped write is supported")
                    replacement = field, self.byte(value)
                case _:
                    raise self.error(stmt, "a guard scope excludes suspension, capture, early exit and unsealed calls")
        return trace, replacement

    def compile(self, root: Node) -> Trace:
        declarations = root["declarations"]
        match declarations:
            case [{"kind": "record"} as record, function]:
                self.declare_payload(_node(record))
                declarations = [function]
        match declarations:
            case [{"kind": "function", "modifiers": ["public"],
                  "result": {"kind": "type", "arguments": [], "name": {"text": "Unit"}},
                  "generics": [], "parameters": [], "contracts": [], "cancel": None,
                  "body": {"kind": "block", "statements": [{"kind": "var"} as declaration, *rest]}}]:
                initial = _node(declaration)
                name = self.binding(initial, set())
                constructor, method, value = self.call(initial)
                if (constructor, method) != ("BorrowCell", "New"):
                    raise self.error(initial, "expected a fresh BorrowCell")
            case _:
                raise self.error(root, "expected one closed public Unit function beginning with a fresh cell")
        init = MutationStep("init_borrow_cell", {"max_readers": self.capacity, **self.initial_payload(value)})
        body, _ = self.block([_node(s) for s in rest], root, {name}, {name})
        if not self.calls:
            raise self.error(initial, "a cell client must exercise at least one scoped call")
        return [(init, initial), *body, (MutationStep("check_exit"), _node(rest[-1]))]


def check_source(compiled: parser.Build, source: bytes, *, capacity: int, replay_rocq: bool) -> dict[str, object]:
    """Check a source-bound client at a given reader capacity, retaining each step's source location."""
    source_text(source)
    if not 0 <= capacity <= 32:
        raise ValueError("expected a reader capacity from 0 through 32")
    parsed = parser.parse_source(compiled, source, surface=True)
    client = _Client(source, capacity)
    trace = client.compile(_node(parsed["ast"]))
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
        "trace": [{"op": step.op, "span": node["span"], **step.args} for step, node in trace],
        "rocq_verified": replay_rocq,
    }
