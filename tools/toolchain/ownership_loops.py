# SPDX-License-Identifier: Apache-2.0
"""Check the [two bounded loops](../../docs/language/core-design.md#ownership-loops).

This is a closed fragment over the Done, Advance and TryPublish interfaces.
Each reachable branch has one linear owner or one permit for the same slot.
The checker follows moves in operand order. Only the current representation
and budget survive the back edge.
"""

from collections.abc import Sequence
from dataclasses import dataclass
from typing import Never, cast

from toolchain import parser
from toolchain.ast import HoldFastError, SourceSites
from toolchain.surface_syntax import nodes

type Node = dict[str, parser.Json]


def _child(parent: Node, key: str) -> Node:
    return cast("Node", parent[key])


def _items(parent: Node, key: str) -> Sequence[Node]:
    return cast("Sequence[Node]", parent[key])


def _name(node: Node) -> str:
    match node:
        case {"name": {"text": str(name)}}:
            return name
        case _:
            return ""


def _operator(node: Node) -> str:
    match node:
        case {"operator": {"text": str(op)}}:
            return op
        case _:
            return ""


def _is(node: Node, name: str) -> bool:
    return node["kind"] == "name" and _name(node) == name


def _type(node: Node) -> str:
    if node["kind"] == "modified_type" and node["lifetime"] is None:
        return f"{node['modifier']} {_type(_child(node, 'type'))}"
    if node["kind"] != "type":
        return "?"
    args = _items(node, "arguments")
    return _name(node) + ("<" + ",".join(map(_type, args)) + ">" if args else "")


def _literal(node: Node, value: int) -> bool:
    return node["kind"] == "nat" and node["value"] == str(value) and node["suffix"] in ("", "usize")


def _span(node: Node) -> tuple[int, int]:
    start, end = cast("Sequence[int]", node["span"])
    return start, end


@dataclass(frozen=True)
class Lowered:
    c_source: str
    transfers: list[dict[str, object]]


@dataclass
class _Checker:
    sites: SourceSites
    transfers: list[dict[str, object]]

    def fail(self, node: Node, message: str, *related: Node) -> Never:
        span = _span(node)
        site = self.sites.at(span[0])
        if related:
            locations = (self.sites.at(_span(item)[0]) for item in related)
            message += " (related " + ", ".join(f"{pos.line}:{pos.column}" for pos in locations) + ")"
        error = HoldFastError("ownership", site.line, site.column, message)
        error.source_span = span
        error.related_spans = tuple(map(_span, related))
        raise error

    def expect(self, node: Node, kind: str, message: str) -> None:
        if node["kind"] != kind:
            self.fail(node, message)

    def bind(self, node: Node, occupied: set[str]) -> str:
        name = _name(node)
        if not name or name == "_" or name in occupied or name in {
            "TryPublish", "Done", "Advance", "Success", "Retry", "id",
        }:
            self.fail(node, "expected distinct, named binders without shadowing")
        occupied.add(name)
        return name

    def call(self, node: Node, name: str, arity: int) -> list[Node]:
        if node["kind"] != "call" or not _is(_child(node, "callee"), name):
            self.fail(node, f"expected {name} with its checked effects")
        args = _items(node, "arguments")
        if len(args) != arity or any(arg["label"] for arg in args):
            self.fail(node, f"{name} requires {arity} positional arguments including every linear transfer")
        return [_child(arg, "value") for arg in args]

    def move(self, node: Node, owner: str, resource: str, target: str) -> None:
        if _operator(node) in {"ref", "in", "&"}:
            self.fail(node, "an iteration-local loan cannot escape with the owner")
        if node["kind"] != "unary" or _operator(node) != "move" or not _is(_child(node, "value"), owner):
            self.fail(node, f"expected move of the unique live {resource} '{owner}' to {target}")
        self.transfers.append({"span": _span(node), "from": owner, "to": target, "resource": resource})

    def statements(self, block: Node, count: int) -> Sequence[Node]:
        self.expect(block, "block", "expected a braced block")
        body = _items(block, "statements")
        if len(body) < count:
            self.fail(block, "fallthrough or incomplete ownership transfer")
        if len(body) > count:
            self.fail(body[count], "unexpected statement beyond the checked path")
        return body

    def stop(self, branch: Node, left: str, minimum: int, job: str = "") -> Node:
        if branch["kind"] != "if" or branch["else"] is not None:
            self.fail(branch, "expected guard before repeat")
        test = _child(branch, "condition")
        if job:
            if _operator(test) != "||":
                self.fail(test, "test the budget before borrowing the job")
            arg, = self.call(_child(test, "right"), "Done", 1)
            if _operator(arg) != "in" or not _is(_child(arg, "value"), job):
                self.fail(arg, "Done borrows the current job until the call returns")
            self.transfers.append({"span": _span(arg), "borrow": job, "restored": "before branch"})
            test = _child(test, "left")
        if (_operator(test) != "==" or not _is(_child(test, "left"), left)
                or not _literal(_child(test, "right"), minimum)):
            self.fail(test, "repeat must preserve the invariant without unsigned underflow")
        then = _child(branch, "then")
        if then["kind"] == "block":
            then, = self.statements(then, 1)
        self.expect(then, "value_break", "expected break with the unique result")
        return _child(then, "value")

    def recur(self, node: Node, owner: str, resource: str, left: str, *, advance: bool = False) -> str:
        self.expect(node, "recur", "expected recur with the successor tuple")
        args = _items(node, "arguments")
        if len(args) != 2:
            self.fail(node, "recur requires exactly one argument per binder")
        first, second = args
        moved = first
        if advance:
            moved, = self.call(first, "Advance", 1)
            self.move(moved, owner, resource, "Advance")
            self.transfers.append({"span": _span(first), "from": "Advance", "to": "binder 0", "resource": resource})
        else:
            self.move(first, owner, resource, "binder 0")
        for use in nodes(second):
            if _is(use, owner):
                self.fail(use, f"'{owner}' was moved by an earlier argument", moved)
            if use["kind"] == "propagate":
                self.fail(use, f"failure leaves transferred {resource} unaccounted for", first)
        if (_operator(second) != "-" or second["kind"] != "binary" or not _is(_child(second, "left"), left)
                or not _literal(_child(second, "right"), 1)):
            self.fail(second, "repeat must strictly decrease the remaining budget by one")
        return "        --left;\n        continue;"

    def worker(self, block: Node, current: str, left: str, occupied: set[str]) -> str:
        body = _items(block, "statements")
        direct = len(body) == 2 and body[1]["kind"] == "recur"
        stop, *locals_, repeat = self.statements(block, 2 if direct else 3)
        result = self.stop(stop, left, 0, current)
        self.move(result, current, "Job", "loop result")
        if direct:
            jump = self.recur(repeat, current, "Job", left, advance=True)
        else:
            successor, = locals_
            if successor["kind"] != "let" or successor["type"] is not None or successor["grade"] is not None:
                self.fail(successor, "expected an immutable successor")
            arg, = self.call(_child(successor, "value"), "Advance", 1)
            self.move(arg, current, "Job", "Advance")
            owner = self.bind(successor, occupied)
            jump = self.recur(repeat, owner, "Job", left)
        return f"""Word Work(Word job, Word left)
{{
    for (;;) {{
        if (left == 0 || Done(job)) return job;
        job = Advance(job);
{jump}
    }}
}}"""

    def publisher(self, block: Node, current: str, left: str, slot: str, occupied: set[str]) -> str:
        match, = self.statements(block, 1)
        if match["kind"] != "match" or match["motive"] is not None:
            self.fail(match, "publication branches on the represented outcome")
        place, permit = self.call(_child(match, "value"), "TryPublish", 2)
        if _operator(place) != "ref" or not _is(_child(place, "value"), slot):
            self.fail(place, "publication requires exclusive access to the same slot")
        self.transfers.append({"span": _span(place), "borrow": slot, "restored": "before match"})
        self.move(permit, current, "Populated", "TryPublish")
        arms: dict[str, str] = {}
        for case in _items(match, "cases"):
            pat = _child(case, "pattern")
            tag = _name(pat)
            if (pat["kind"] != "constructor_pattern" or case.get("guard") is not None
                    or pat.get("grade") is not None or tag in arms or tag not in {"Retry", "Success"}):
                self.fail(pat, "expected one unguarded case per publication outcome")
            names = _items(pat, "arguments")
            arity = 1 if tag == "Success" else 2
            if len(names) != arity or any(arg["kind"] != "binding_pattern" or arg.get("grade") is not None for arg in names):
                self.fail(pat, "each outcome must bind its permit and any error")
            scope = occupied.copy()
            bindings = [self.bind(arg, scope) for arg in names]
            branch, = _items(case, "statements")
            if tag == "Success":
                exit_node, = self.statements(branch, 1)
                self.expect(exit_node, "value_break", "success must exit with the published permit")
                value, = self.call(_child(exit_node, "value"), tag, 1)
                self.move(value, bindings[0], "Published", "Success")
                arms[tag] = "        if (result.success) return result;"
            else:
                guard, repeat = self.statements(branch, 2)
                result = self.stop(guard, left, 1)
                error, restored = self.call(result, tag, 2)
                if not _is(error, bindings[0]):
                    self.fail(error, "exhaustion returns the final publication error")
                self.move(restored, bindings[1], "Populated", "Retry")
                back = self.recur(repeat, bindings[1], "Populated", left)
                arms[tag] = "        if (left == 1) return result;\n" + back
        if set(arms) != {"Success", "Retry"}:
            self.fail(match, "incomplete publication outcomes")
        return f"""Result Publish(Slot *slot, Word left)
{{
    for (;;) {{
        Result result = TryPublish(slot);
{arms['Success']}
{arms['Retry']}
    }}
}}"""

    def contracts(self, loop: Node, left: str, budget: str, *, publishing: bool) -> None:
        *clauses, measure = _items(loop, "contracts")
        if not _is(_child(measure, "value"), left):
            self.fail(measure, "measure must be the remaining unsigned budget")
        terms = []
        labels = set()
        for clause in clauses:
            label = _name(clause)
            if label and label in labels:
                self.fail(clause, "duplicate loop invariant")
            labels.add(label)
            value = _child(clause, "value")
            if _operator(value) == "&&":
                terms.extend([_child(value, "left"), _child(value, "right")])
            else:
                terms.append(value)
        if publishing:
            positive = terms.pop(0)
            if (_operator(positive) != "<" or not _literal(_child(positive, "left"), 0)
                    or not _is(_child(positive, "right"), left)):
                self.fail(positive, "publication must retain a positive budget")
        if (len(terms) != 1 or _operator(terms[0]) != "<=" or not _is(_child(terms[0], "left"), left)
                or not _is(_child(terms[0], "right"), budget)):
            self.fail(loop, "expected the entry and repeat invariant bounding the remaining budget")

    def signature(self, function: Node, publishing: bool, occupied: set[str]) -> list[str]:
        result = "PublishResult<id>" if publishing else "Job"
        inputs = (["ref PublicationSlot<id>", "tracked PublishPermit<id,Populated>", "usize"]
                  if publishing else ["owned Job", "usize"])
        params = _items(function, "parameters")
        generics = _items(function, "generics")
        if (function["modifiers"] != ["public"] or function["cancel"] is not None or function["body"] is None
                or _type(_child(function, "result")) != result or len(generics) != int(publishing)
                or [_type(_child(p, "type")) for p in params] != inputs
                or any(p["grade"] is not None or p.get("const") is not None for p in params)):
            self.fail(function, "unsupported synchronous ownership-loop signature")
        names = [self.bind(p, occupied) for p in params]
        clauses = _items(function, "contracts")
        if publishing:
            identity, = generics
            if (identity["mode"] != "ghost" or _name(identity) != "id" or identity["type"] is None
                    or _type(_child(identity, "type")) != "Identity"):
                self.fail(identity, "slot and permit require a common ghost identity")
            if len(clauses) != 2 or clauses[0]["kind"] != "effects" or len(_items(clauses[0], "values")) != 1:
                self.fail(function, "expected writes(slot) and positive attempts")
            slot, = self.call(_items(clauses[0], "values")[0], "writes", 1)
            if not _is(slot, names[0]):
                self.fail(slot, "must account for writes to the publication slot")
            if clauses[1].get("role") != "requires":
                self.fail(clauses[1], "positive attempts required at entry")
            pre = _child(clauses[1], "value")
            if (_operator(pre) != ">" or not _is(_child(pre, "left"), names[2])
                    or not _literal(_child(pre, "right"), 0)):
                self.fail(pre, "positive attempts required at entry")
        elif clauses:
            self.fail(clauses[0], "the worker has no external effects or additional contracts")
        return names

    def check_local_loans(self, block: Node) -> None:
        """Explain a captured local loan at its move before rejecting a wider block."""
        loans: dict[str, tuple[str, Node]] = {}
        moved: dict[str, Node] = {}
        for stmt in _items(block, "statements"):
            kind = stmt["kind"]
            if kind == "let":
                value = _child(stmt, "value")
                if _operator(value) in {"in", "ref"} and _child(value, "value")["kind"] == "name":
                    loans[_name(stmt)] = _name(_child(value, "value")), value
                elif value["kind"] == "name" and _name(value) in loans:
                    loans[_name(stmt)] = loans[_name(value)]
            if kind not in {"let", "recur", "value_break"}:
                continue
            for use in nodes(stmt):
                if _operator(use) == "move" and _child(use, "value")["kind"] == "name":
                    moved[_name(_child(use, "value"))] = use
                if use["kind"] == "name" and _name(use) in loans:
                    owner, origin = loans[_name(use)]
                    if owner in moved:
                        self.fail(moved[owner], f"'{owner}' still has a live loan", origin, use)
                    if kind in {"recur", "value_break"}:
                        self.fail(use, "iteration-local loan cannot escape in a transfer", origin)

    def function(self, function: Node, publishing: bool) -> str:
        occupied: set[str] = set()
        *places, seed, budget = self.signature(function, publishing, occupied)
        body = _child(function, "body")
        first, *tail = self.statements(body, 1 if publishing else 2)
        if publishing:
            self.expect(first, "return", "publication returns the loop result directly")
        elif first["kind"] != "let" or first["grade"] is not None or first["type"] is not None:
            self.fail(first, "the worker binds a single job")
        if first.get("value") is None:
            self.fail(first, "missing loop result")
        loop = _child(first, "value")
        self.expect(loop, "ownership_loop", "expected an ownership loop")
        bindings = _items(loop, "bindings")
        resource = "Populated" if publishing else "Job"
        binder_type = "tracked PublishPermit<id,Populated>" if publishing else "Job"
        if [_type(_child(b, "type")) for b in bindings] != [binder_type, "usize"]:
            self.fail(loop, "expected the owner and unsigned budget in declaration order")
        self.move(_child(bindings[0], "value"), seed, resource, "binder 0")
        if not _is(_child(bindings[1], "value"), budget):
            self.fail(bindings[1], "initialize the budget from the outer scope")
        current, left = [self.bind(b, occupied) for b in bindings]
        self.contracts(loop, left, budget, publishing=publishing)
        block = _child(loop, "body")
        for item in nodes(block):
            if item["kind"] == "block":
                self.check_local_loans(item)
            if item["kind"] in {"using", "using_block", "open_invariant"}:
                self.fail(item, "ownership transfer cannot cross cleanup or an open invariant")
            if item["kind"] in {"while", "foreach", "foreach_collection", "ownership_loop"}:
                self.fail(item, "an intervening loop changes the jump target")
            if item["kind"] in {"break", "continue", "return"}:
                self.fail(item, "jump omits the loop result or bypasses a transfer")
        if publishing:
            return self.publisher(block, current, left, places[0], occupied)
        code = self.worker(block, current, left, occupied)
        result = self.bind(first, {*places, seed, budget})
        if tail[0]["kind"] != "return" or tail[0]["value"] is None:
            self.fail(tail[0], "worker must return the final owner")
        self.move(_child(tail[0], "value"), result, resource, "caller")
        return code


_ABI = """typedef unsigned long Word;
typedef struct { Word failures, frame; } Slot;
typedef struct { unsigned success, error; } Result;
extern int Done(Word);
extern Word Advance(Word);
extern Result TryPublish(Slot *);
"""


def lower(compiled: parser.Build, source: bytes) -> Lowered:
    checker = _Checker(SourceSites(source), [])
    tree = _child(parser.parse_source(compiled, source, surface=True), "ast")
    functions: dict[str, str] = {}
    for declaration in _items(tree, "declarations"):
        name = _name(declaration)
        if declaration["kind"] != "function" or name not in {"Work", "Publish"} or name in functions:
            checker.fail(declaration, "only the two synchronous ownership loop clients are supported")
        functions[name] = checker.function(declaration, name == "Publish")
    if set(functions) != {"Work", "Publish"}:
        checker.fail(tree, "both the worker and publication client are required")
    return Lowered(_ABI + "\n" + "\n\n".join(functions.values()) + "\n", checker.transfers)
