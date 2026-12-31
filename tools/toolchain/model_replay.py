# SPDX-License-Identifier: Apache-2.0
"""Check production progress verdicts against the [machine decision](../rocq/source_machine_decision.v#decision)."""

import subprocess
from pathlib import Path
from typing import TYPE_CHECKING, cast

from toolchain import rocq_cache, solver_ledger, source_theory
from toolchain.hashing import file_sha256, sha256_bytes

if TYPE_CHECKING:
    from collections.abc import Iterable

    from toolchain.model_check import Node, Progress, _Compiler, _Graph, _Model
    from toolchain.parser import Json

_OPERATORS = {
    "+": "Add", "-": "Sub", "*": "Mul", "<": "Lt", "<=": "Le", ">": "Gt", ">=": "Ge",
    "==": "Eq", "<==>": "Eq", "!=": "Ne", "&&": "And", "||": "Or", "==>": "Implies",
}


def _list(values: Iterable[str]) -> str:
    return "[" + "; ".join(values) + "]"


def _declaration(compiler: _Compiler, decl: Node, fields: dict[str, int]) -> str:
    """Resolve the typed tree independently of packed state execution."""
    def expr(raw: Json) -> str:
        node = compiler.node(raw)
        match node["kind"]:
            case "nat":
                value = str(node["value"]).replace("_", "").lstrip("0") or "0"
                return f"(Literal {int(value)})"
            case "bool":
                return "(Literal 1)" if node["value"] is True else "(Literal 0)"
            case "name":
                return f"(Current {fields[compiler.name(node)]})"
            case "call":
                arg = compiler.nodes(node, "arguments")[0]
                return f"(Prior {fields[compiler.name(compiler.node(arg['value']))]})"
            case "group":
                return expr(node["value"])
            case "unary":
                return f"(Negate {expr(node['value'])})"
            case "binary":
                operator = _OPERATORS[compiler.text(node["operator"], node)]
                return f"(Binary {operator} {expr(node['left'])} {expr(node['right'])})"
            case "if_expression":
                return f"(Choose {expr(node['condition'])} {expr(node['then'])} {expr(node['else'])})"
            case _:
                raise ValueError("unsupported expression in machine replay")

    initial: list[str] = []
    rules: list[str] = []
    for item in compiler.nodes(decl, "declarations"):
        if item["kind"] == "state":
            initial.append(expr(item["value"]))
            continue
        guard = "(Literal 1)" if item.get("guard") is None else expr(item["guard"])
        writes = ["None"] * len(fields)
        for update in compiler.nodes(compiler.node(item["body"]), "statements"):
            writes[fields[compiler.name(compiler.node(update["target"]))]] = f"Some {expr(update['value'])}"
        rules.append(f"move {guard} {_list(writes)}")

    def clauses(role: str) -> str:
        return _list(expr(c["value"]) for c in compiler.nodes(decl, "contracts") if c["role"] == role)

    return f"resolved {_list(initial)} {_list(rules)} {clauses('invariant')} {clauses('always')}"


def _recording(data: Node, fields: dict[str, int], actions: dict[str, int]) -> str:
    recorded = data["trace"]
    if not isinstance(recorded, list) or not recorded or any(not isinstance(row, dict) for row in recorded):
        raise ValueError("missing progress witness trace")
    trace = [cast("Node", row) for row in recorded]
    trigger = cast("int", data["trigger_index"])
    cycle = data["cycle_start"]
    stop = len(trace) - 1 if cycle is None else cast("int", cycle)
    if not 0 <= trigger <= stop < len(trace) or (cycle is not None and stop == len(trace) - 1):
        raise ValueError("invalid progress witness indices")
    states = [_list(str(int(cast("int", cast("Node", row["state"])[name]))) for name in fields) for row in trace]
    steps = [f"({states[i - 1]}, {actions[str(trace[i]['action'])]}, {states[i]})" for i in range(1, len(trace))]
    return (f"witness {_list(steps[:trigger])} {states[trigger]} {_list(steps[trigger:stop])} "
            f"{states[stop]} {_list(steps[stop:])}")


def emit(compiler: _Compiler, decl: Node, model: _Model, edges: _Graph, query: Progress,
         report: Node) -> tuple[bytes, list[str]]:
    """Emit only closed syntax, numeric field/action indices and the exact proposed answer."""
    fields = {name: i for i, name in enumerate(model.fields)}
    actions = {action.name: i for i, action in enumerate(model.actions)}
    terms = {s: _list(str(field.read(s)) for field in model.fields.values()) for s in edges}
    graph = _list(f"({terms[s]}, {actions[a]}, {terms[t]})" for s, steps in edges.items() for a, t in steps)

    def predicate(test: str) -> str:
        field, _, value = test.partition("=")
        n = int(value == "true") if value in {"true", "false"} else int(value)
        return f"Binary Eq (Current {fields[field]}) (Literal {n})"

    if report["status"] not in ("progress-checked", "counterexample"):
        raise ValueError("Rocq requires a complete progress verdict")
    answer = "true" if report["status"] == "progress-checked" else "false"
    statements = ["Decision.answer"]
    unit = f"""From Stdlib Require Import Lists.List.
Require Import source_machine source_machine_progress source_machine_model.
Import ListNotations SourceMachine MachineProgress MachineModel.
Module Decision.
Definition specification := {_declaration(compiler, decl, fields)}.
Definition graph : list event := {graph}.
Definition request := {predicate(query.trigger)}.
Definition response_test := {predicate(query.goal)}.
Definition weak : list nat := {_list(str(actions[a]) for a in query.weak_fair)}.
Definition strong : list nat := {_list(str(actions[a]) for a in query.strong_fair)}.
Theorem answer : result specification graph request response_test weak strong {answer}.
Proof. apply correspondence. vm_compute. reflexivity. Qed.
"""
    if answer == "false":
        statements.append("Decision.recorded")
        unit += f"""Definition supplied := {_recording(cast("Node", report["counterexample"]), fields, actions)}.
Theorem recorded :
  violation (interpret specification) (test request) (test response_test) weak strong supplied.
Proof. apply counterexample. vm_compute. reflexivity. Qed.
"""
    return (unit + "End Decision.\n").encode(), statements


def audit(compiler: _Compiler, decl: Node, model: _Model, edges: _Graph,
          query: Progress, report: Node) -> dict[str, Json]:
    unit, statements = emit(compiler, decl, model, edges, query, report)
    base = Path(__file__).resolve().parents[1] / "rocq"
    groups = source_theory._groups("machines")
    names, _ = groups["machines"]
    sources = [(f"{name}.v", (base / f"{name}.v").read_bytes()) for name in names]
    digests = {name: sha256_bytes(raw) for name, raw in sources}
    source_theory._review(groups, digests)
    if any(solver_ledger.ledger(raw.decode()) for _, raw in sources):
        raise ValueError("machine replay requires an empty assumption ledger")
    try:
        assumptions, _, _ = rocq_cache.verify_gallina_units(
            [*sources, ("MachineInstance.v", unit)], audit_imports=["MachineInstance"], theorem_refs=statements,
            module_name="Decision", prefix="holdfast-machine-", use_cache=False,
        )
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"progress replay rejected the proposed verdict: {exc.stderr}") from exc
    if assumptions:
        raise ValueError(f"unexpected progress assumptions {assumptions}")
    if any(file_sha256(base / name) != digest for name, digest in digests.items()):
        raise ValueError("machine proof inputs changed during replay")
    return {"instance_sha256": sha256_bytes(unit), "statements": list(statements), "units": dict(digests),
            "assumptions": [], "rocqchk": True}
