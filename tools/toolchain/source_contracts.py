# SPDX-License-Identifier: Apache-2.0
"""Bind [finite contract replay](../../docs/assurance/source-theory.md#contract-rules) to one elaborated file."""

from pathlib import Path
from typing import cast

from toolchain import (
    elaborate,
    gallina_module_name,
    math_inspection,
    parser,
    solver_ledger,
    source_theory,
)
from toolchain.elaborate_types import Node
from toolchain.hashing import sha256_bytes


def _require(condition: object, expected: str) -> None:
    if not condition:
        raise ValueError(f"finite contract replay requires {expected}")


def _node(item: object) -> Node:
    if not isinstance(item, dict):
        raise TypeError("expected a finite contract syntax node")
    return cast("Node", item)


def _items(items: object) -> list[Node]:
    if not isinstance(items, list):
        raise TypeError("expected a finite contract syntax list")
    return [_node(item) for item in items]


def _name(item: Node) -> str:
    return str(_node(item["name"])["text"])


def _variable(item: Node) -> str:
    _require(item["kind"] == "name", "a local variable")
    return _name(item)


def _operator(item: Node) -> str:
    return str(_node(item["operator"])["text"])


def _literal(item: Node) -> int:
    _require(item["kind"] == "nat" and item["suffix"] in {"", "usize"}, "a usize literal")
    n = int(str(item["value"]))
    _require(0 <= n <= 15, "counter literals from 0 to 15")
    return n


def _list(items: list[str]) -> str:
    return "[" + "; ".join(items) + "]"


def _sequence(items: list[str]) -> str:
    result = "(Stop Next)"
    for item in reversed(items):
        result = f"(Then {item} {result})"
    return result


def _statements(block: Node) -> list[Node]:
    _require(block["kind"] == "block", "a block body")
    return _items(block["statements"])


def _counter_limit(stmts: list[Node]) -> int:
    limit = 0
    for stmt in stmts:
        if stmt["kind"] in {"var", "assignment"}:
            value = _node(stmt["value"])
            if value["kind"] == "nat":
                limit = max(limit, _literal(value))
        for key in ("body", "then", "else"):
            if stmt.get(key) is not None:
                limit = max(limit, _counter_limit(_statements(_node(stmt[key]))))
    return limit


class _Projection:
    """No implicit narrowing. Counters can only be set to literals or decremented."""

    def __init__(self, decl: Node, providers: dict[str, "_Projection"]) -> None:
        self.providers = providers
        self.module = f"Function{len(providers)}"
        self.calls: dict[int, int] = {}
        _require(decl["kind"] == "function" and not decl["generics"] and not decl["cancel"]
                 and decl["modifiers"] == ["public"] and _name(_node(decl["result"])) == "bool",
                 "a public Boolean function without generics or effects")
        self.decl = decl
        self.slots: dict[str, int] = {}
        for param in _items(decl["parameters"]):
            _require(_name(_node(param["type"])) == "bool" and not param["grade"], "ordinary Boolean parameters")
            self.bind(_name(param))
        self.parameters = tuple(self.slots)
        self.bind("result")
        self.counters: set[str] = set()
        self.mutable: set[str] = set()
        self.heads: list[Node] = []
        self.work = 0
        stmts = _statements(_node(decl["body"]))
        self.bound = _counter_limit(stmts)
        self.width = max(1, self.bound.bit_length())
        self.body = self.block(stmts, (), 1)
        self.events = self.inventory(stmts)
        self.widths = [self.width if name in self.counters else 1 for name in self.slots]
        _require(sum(self.widths) <= 10 and self.work * (1 << sum(self.widths)) <= 100_000,
                 "at most ten state bits and 100000 total statement visits")

    def inventory(self, stmts: list[Node]) -> list[str]:
        """Visit every source edge, including unchosen arms and implicit back edges."""
        result: list[str] = []
        for item in stmts:
            kind = item["kind"]
            if kind == "if":
                result.append("Yes")
                result.extend(self.inventory(_statements(_node(item["then"]))))
                result.append("No")
                if item["else"] is not None:
                    result.extend(self.inventory(_statements(_node(item["else"]))))
                result.append("Join")
            elif kind == "while":
                result.append("Head")
                result.extend(self.inventory(_statements(_node(item["body"]))))
                result.append("Back")
            elif kind == "break":
                result.append("Leave Break")
            else:
                if kind == "return":
                    target = "result"
                elif kind == "assignment":
                    target = _variable(_node(item["target"]))
                else:
                    target = _name(item)
                slot = self.slots[target]
                value = _node(item["value"])
                if value["kind"] == "call":
                    provider = self.providers[_variable(_node(value["callee"]))]
                    result.append(f"Dispatch {slot} {provider.module}.api")
                else:
                    result.append(f"Write {slot}")
                if kind == "return":
                    result.append("Leave Return")
        return result

    def bind(self, name: str) -> int:
        _require(name not in self.slots, "distinct names")
        slot = len(self.slots)
        self.slots[name] = slot
        return slot

    def boolean(self, expr: Node) -> str:
        kind = expr["kind"]
        if kind == "bool":
            return f"(BoolVal {str(expr['value']).lower()})"
        if kind == "name":
            name = _name(expr)
            _require(name in self.slots and name not in self.counters and name != "result", "a Boolean variable")
            return f"(Equals {self.slots[name]} [true])"
        if kind == "group":
            return self.boolean(_node(expr["value"]))
        if kind == "unary" and _operator(expr) == "!":
            return f"(Not {self.boolean(_node(expr['value']))})"
        if kind == "binary":
            op = {"==": "Same", "&&": "Both", "||": "Either"}.get(_operator(expr))
            if op is not None:
                return f"({op} {self.boolean(_node(expr['left']))} {self.boolean(_node(expr['right']))})"
        raise ValueError("unsupported finite Boolean expression")

    def loop(self, stmt: Node, active: tuple[str, ...], visits: int) -> str:
        test = _node(stmt["condition"])
        _require(test["kind"] == "binary" and _operator(test) == ">" and _literal(_node(test["right"])) == 0,
                 "a positive counter test")
        name = _variable(_node(test["left"]))
        _require(name in self.counters and name not in active, "a fresh loop counter")
        clauses = _items(stmt["contracts"])
        _require(clauses and clauses[-1]["role"] == "decreases" and _variable(_node(clauses[-1]["value"])) == name
                 and all(clause["role"] == "invariant" for clause in clauses[:-1]), "decreases on the tested counter")
        stmts = _statements(_node(stmt["body"]))
        _require(stmts and stmts[-1]["kind"] == "assignment" and _operator(stmts[-1]) == "-="
                 and _variable(_node(stmts[-1]["target"])) == name and _literal(_node(stmts[-1]["value"])) == 1,
                 "a final decrement on each loop back edge")
        slot = self.slots[name]
        self.heads.append({"span": stmt["span"], "counter": name, "bound": self.bound, "outer": list(active),
                           "clauses": [c["span"] for c in clauses]})
        invariants = _list([self.boolean(_node(c["value"])) for c in clauses[:-1]])
        prefix = self.block(stmts[:-1], (*active, name), visits * self.bound)
        self.work += visits * self.bound
        guard = f"(Not (Equals {slot} {_list(['false'] * self.width)}))"
        return f"(While {self.bound} {guard} {invariants} (Then {prefix} (Assign {slot} (Predecessor {slot}))))"

    def assign(self, slot: int, value: Node) -> str:
        if value["kind"] != "call":
            return f"(Assign {slot} (Truth {self.boolean(value)}))"
        name = _variable(_node(value["callee"]))
        _require(name in self.providers and name not in self.slots, "a previously checked provider")
        provider = self.providers[name]
        args = _items(value["arguments"])
        _require(len(args) == len(provider.parameters) and all(not a.get("label") for a in args),
                 "positional arguments matching the provider")
        actual = [self.boolean(_node(arg["value"])) for arg in args]
        self.calls[cast("list[int]", value["span"])[0]] = cast("list[int]", provider.decl["span"])[0]
        return f"(Apply {slot} {provider.module}.api {_list(actual)})"

    def block(self, stmts: list[Node], active: tuple[str, ...], visits: int, *, nested: bool = False) -> str:
        code: list[str] = []
        declarations = not active and not nested
        for stmt in stmts:
            self.work += visits
            kind = stmt["kind"]
            if kind == "var":
                _require(declarations and stmt["grade"] is None and stmt["type"] is None, "initial ungraded var bindings")
                name = _name(stmt)
                value = _node(stmt["value"])
                if value["kind"] == "nat":
                    _require(value["suffix"] == "usize", "explicit usize counter initializers")
                    self.counters.add(name)
                    code.append(f"(Assign {self.bind(name)} (Number {_literal(value)}))")
                else:
                    init = self.assign(len(self.slots), value)
                    self.bind(name)
                    code.append(init)
                self.mutable.add(name)
                continue
            declarations = False
            if kind == "return":
                slot = self.slots["result"]
                code.append(f"(Then {self.assign(slot, _node(stmt['value']))} (Stop Return))")
            elif kind == "assignment":
                name = _variable(_node(stmt["target"]))
                _require(name in self.mutable and name not in active and _operator(stmt) == "=", "a writable target outside the active counters")
                value = _node(stmt["value"])
                slot = self.slots[name]
                code.append(f"(Assign {slot} (Number {_literal(value)}))" if name in self.counters else self.assign(slot, value))
            elif kind == "if":
                guard = self.boolean(_node(stmt["condition"]))
                yes = self.block(_statements(_node(stmt["then"])), active, visits, nested=True)
                no = self.block(_statements(_node(stmt["else"])), active, visits, nested=True) if stmt["else"] else "(Stop Next)"
                code.append(f"(If {guard} {yes} {no})")
            elif kind == "while":
                code.append(self.loop(stmt, active, visits))
            elif kind == "break" and active:
                code.append("(Stop Break)")
            else:
                raise ValueError(f"unsupported finite contract statement {kind}")
        return _sequence(code)

    def emit(self, export: str) -> tuple[str, list[str]]:
        args = " ".join(f"x{i}" for i in range(len(self.parameters)))
        binders = f"forall {args} : bool, " if args else ""
        inputs = [f"(bit old {i})" for i in range(len(self.parameters))]
        args_at_entry = " ".join(inputs)
        compiled = f"(@{export} {args})"
        expected: list[str] = []
        pre: list[str] = []
        post: list[str] = []
        hypotheses = ""
        for clause in _items(self.decl["contracts"]):
            expression = _node(clause["value"])
            _require(expression["kind"] == "binary" and _operator(expression) == "==", "Boolean equality clauses")
            left, right = (_variable(_node(expression[key])) for key in ("left", "right"))
            if clause["role"] == "requires":
                _require(not post and left in self.parameters and right in self.parameters, "parameter comparisons before ensures")
                i, j = self.slots[left], self.slots[right]
                pre.append(f"({i},{j})")
                hypotheses += f"(if x{i} then x{j} else negb x{j}) = true -> "
            else:
                _require(clause["role"] == "ensures" and left == "result" and right in self.parameters,
                         "ensures result == PARAMETER")
                index = self.slots[right]
                expected.append(f"Definition proof{len(post)} : {binders}{hypotheses}{compiled} = x{index} := "
                                f"@{export}_ensures_{len(post)}.")
                post.append(str(index))
        _require(post, "at least one postcondition")
        conditions = ["(fun _ => Some (matches_exit k Return))",
                      f"(fun t => Some (Bool.eqb (answer t) (@{export} {args_at_entry})))"]
        body = [
            f"Module {self.module}.",
            f"Definition api := Interface {_list(pre)} {_list(post)}.",
            *expected,
            f"Definition fields := {_list(list(map(str, self.widths)))}.",
            "Definition state := Locals.store fields.",
            "Definition bit (s : state) := literal [true] (slots fields s).",
            f"Definition answer (s : state) := bit s {self.slots['result']}.",
            f"Definition inputs (old : state) := {_list(inputs)} : list bool.",
            "Definition pre : list (@Contracts.guard state) :=",
            "  map (fun p old => Some (same_input (inputs old) p)) (requires api).",
            "Definition after (old : state) (k : exit) : list (@Contracts.guard state) :=",
            f"  {_list(conditions)} ++ map (fun i t => Some (agrees (inputs old) (answer t) i)) (ensures api).",
            f"Definition program : statement := {self.body}.",
            "Definition code := lower fields program.",
            f"Theorem coverage : inventory (strip program) = {_list(self.events)}.",
            "Proof. reflexivity. Qed.",
            "Theorem obligations : Rank.package fields pre after code.",
            "Proof. apply (proj1 (Rank.correspondence fields pre after code)).",
            "  apply (proj1 (Manifest.all_exits pre after _ (Locals.exhaustive fields) code)).",
            "  vm_compute. reflexivity. Qed.",
            "Theorem all_inputs : forall old, clauses pre old = Some true ->",
            "  safe (execute fields program old) (fun k t => clauses (after old k) t = Some true).",
            "Proof. intros old P. rewrite simulation.",
            "  exact (proj2 (proj2 (Rank.correspondence fields pre after code) obligations) old P). Qed.",
            "Theorem erased : forall old, clauses pre old = Some true ->",
            "  execute fields (strip program) old = execute fields program old.",
            "Proof. intros old P. exact (erasure _ _ _ _ (all_inputs old P)). Qed.",
            f"End {self.module}.",
        ]
        subjects = [*(f"proof{i}" for i in range(len(expected))), "coverage", "obligations", "all_inputs", "erased"]
        return "\n".join(body) + "\n", [f"{self.module}.{subject}" for subject in subjects]


def replay(root: Path, compiled: parser.Build, source: bytes, check: Path | None = None) -> Node:
    producer = math_inspection.producer_identity(root, compiled)["version"]
    syntax = parser.parse_source(compiled, source, surface=True)
    declarations = _items(_node(syntax["ast"])["declarations"])
    _require(1 <= len(declarations) <= 16, "one to sixteen functions")
    checked, resolved = elaborate._checked_elaboration(source, syntax)
    symbols = {original: name for name, original in resolved.callable_source_names.items()}
    prefix = f"Emitted.{gallina_module_name(checked.module)}."
    providers: dict[str, _Projection] = {}
    calls: dict[int, int] = {}
    exports: list[str] = []
    subjects: list[str] = []
    functions: list[Node] = []
    body = [
        "From Stdlib Require Import List Bool.",
        "Require Import source_contracts source_contracts_manifest source_contracts_locals",
        "  source_contracts_rank source_contracts_language Emitted.",
        "Import ListNotations Contracts LocalSource.",
    ]
    for decl in declarations:
        _require(decl["kind"] == "function", "standalone functions only")
        name = _name(decl)
        _require(name in symbols and name not in providers, "a uniquely resolved function")
        projection = _Projection(decl, providers)
        symbol = symbols[name]
        clauses = _items(decl["contracts"])
        exports.append(symbol)
        exports.extend(f"{symbol}_ensures_{i}" for i in range(sum(c["role"] == "ensures" for c in clauses)))
        unit, refs = projection.emit(prefix + symbol)
        body.append(unit)
        subjects.extend(refs)
        providers[name] = projection
        calls.update(projection.calls)
        functions.append({
            "name": name, "export": symbol, "span": decl["span"], "fields": list(projection.slots),
            "widths": projection.widths, "edges": projection.events, "loops": projection.heads, "clauses": [c["span"] for c in clauses],
            "calls": [{"site": site, "provider": target} for site, target in projection.calls.items()],
        })
    _require(calls == checked.call_declarations, "the exact elaborated call graph")
    _require(exports == solver_ledger.math_exports(checked.gallina), "each function and authored proof export in order")
    certificate = "\n".join(body)
    report: Node = {
        "schema": "holdfast-finite-contract/1", "source_sha256": sha256_bytes(source), "producer": producer,
        "functions": functions, "reification": certificate, "accepted": True,
    }
    units = [("Emitted.v", checked.gallina.encode()), ("Certificate.v", certificate.encode())]
    source_theory.replay_units(root, "contracts", units, [*(prefix + name for name in exports), *subjects], report, check)
    if math_inspection.producer_identity(root, compiled)["version"] != producer:
        raise ValueError("finite contract inputs changed during replay")
    return report
