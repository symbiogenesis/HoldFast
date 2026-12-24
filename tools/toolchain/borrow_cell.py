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

    def binding(self, stmt: Node, names: set[str]) -> str:
        name = _node(stmt["name"])["text"]
        if not isinstance(name, str) or name in names or name == "BorrowCell" or name in self.records:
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

    def declare_record(self, declaration: Node) -> None:
        match declaration:
            case {"kind": "record", "name": {"text": str(name)}, "modifiers": [] | ["public"],
                  "generics": [], "parameters": [_, *_] as params, "contracts": [], "declarations": []}:
                if name in self.records or name in {
                    "BorrowCell", "LocalCell", "byte", "bool", "Unit", "Nat", "Type", "_", "this",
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
            args["val"] = replacement
        trace.append((MutationStep(f"release_{mode}", args), callback))
        return trace

    def block(
        self, statements: list[Node], owner: Node, cells: set[str], names: set[str],
        mode: str = "", view: str = "", guard: str = "",
    ) -> tuple[Trace, int | None]:
        if not statements or statements[-1]["kind"] != "return":
            raise self.error(owner, "guard scope must end with a unit return")
        terminal = statements[-1]
        if not isinstance(terminal.get("value"), dict) or _node(terminal["value"])["kind"] != "unit":
            raise self.error(terminal, "a scoped view cannot escape in a callback result")
        trace: Trace = []
        replacement: int | None = None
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
                    path = self.view_path(observed, view)
                    if mode != "read" or path is None:
                        raise self.error(stmt, "an observation requires the current scoped read view")
                    if self.fields:
                        index, typ = self.fields[path]
                        trace.append((MutationStep("observe_field", {"guard": guard, "index": index, "value": self.literal(value, typ)}), stmt))
                    else:
                        trace.append((MutationStep("observe_read", {"guard": guard, "val": self.byte(value)}), stmt))
                case {"kind": "assignment", "operator": {"text": "="},
                      "target": dict(target), "value": dict(value)}:
                    path = self.view_path(target, view)
                    if mode != "write" or path is None:
                        raise self.error(stmt, "assignment requires the current scoped write view")
                    if self.fields:
                        index, typ = self.fields[path]
                        trace.append((MutationStep("write_field", {"guard": guard, "index": index, "value": self.literal(value, typ)}), stmt))
                    else:
                        if replacement is not None:
                            raise self.error(stmt, "one replacement per scoped byte write is supported")
                        replacement = self.byte(value)
                case _:
                    raise self.error(stmt, "a guard scope excludes suspension, capture, early exit and unsealed calls")
        return trace, replacement

    def compile(self, root: Node) -> Trace:
        match root["declarations"]:
            case [*records, {"kind": "function", "modifiers": ["public"],
                  "result": {"kind": "type", "arguments": [], "name": {"text": "Unit"}},
                  "generics": [], "parameters": [], "contracts": [], "cancel": None,
                  "body": {"kind": "block", "statements": [{"kind": "var"} as declaration, *rest]}}]:
                for record in records:
                    self.declare_record(_node(record))
                initial = _node(declaration)
                name = self.binding(initial, set())
                constructor, method, value = self.call(initial)
                if (constructor, method) != ("BorrowCell", "New"):
                    raise self.error(initial, "expected a fresh BorrowCell")
            case _:
                raise self.error(root, "expected one closed public Unit function beginning with a fresh cell")
        args: dict[str, object] = {"max_readers": self.capacity}
        if self.records or value["kind"] == "bool":
            if not self.records:
                self.payload_type = "bool"
            values: list[int | bool] = []
            self.initialize_fields(value, self.payload_type, (), values)
            args["fields"] = values
        else:
            args["val"] = self.byte(value)
        init = MutationStep("init_borrow_cell", args)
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
        "payload_type": client.payload_type,
        "fields": [{"path": list(path), "type": typ, "index": index} for path, (index, typ) in client.fields.items()],
        "trace": [{"op": step.op, "span": node["span"], **step.args} for step, node in trace],
        "rocq_verified": replay_rocq,
    }
