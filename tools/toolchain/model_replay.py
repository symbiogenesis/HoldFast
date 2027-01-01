# SPDX-License-Identifier: Apache-2.0
"""Check production progress verdicts against the [machine decision](../rocq/source_machine_decision.v#decision)."""

import subprocess
from pathlib import Path
from typing import TYPE_CHECKING, cast

from toolchain import rocq_cache, solver_ledger, source_theory
from toolchain.hashing import file_sha256, sha256_bytes

if TYPE_CHECKING:
    from collections.abc import Iterable

    from toolchain.model_check import Exploration, Node, Progress, _Compiler, _Graph, _Model
    from toolchain.model_refinement import Binding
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


def _graph(model: _Model, edges: _Graph) -> tuple[dict[str, int], dict[int, str], str]:
    actions = {action.name: i for i, action in enumerate(model.actions)}
    terms = {s: _list(str(field.read(s)) for field in model.fields.values()) for s in edges}
    graph = _list(f"({terms[s]}, {actions[a]}, {terms[t]})" for s, steps in edges.items() for a, t in steps)
    return actions, terms, graph


def _predicate(test: str, fields: dict[str, int]) -> str:
    field, _, value = test.partition("=")
    n = int(value == "true") if value in {"true", "false"} else int(value)
    return f"Binary Eq (Current {fields[field]}) (Literal {n})"


def refinement(concrete: Exploration, abstract: Exploration, binding: Binding, heights: dict[int, int] | None) -> Node:
    """Replay both ordered graphs and the proposed simulation in one kernel audit."""
    fields = {name: i for i, name in enumerate(concrete.model.fields)}
    spec = {name: i for i, name in enumerate(abstract.model.fields)}
    actions, terms, left = _graph(concrete.model, concrete.edges)
    targets, _, right = _graph(abstract.model, abstract.edges)
    view = _list(str(fields[binding.fields[name]]) for name in spec)
    labels = _list("None" if (label := binding.labels[name]) is None else f"Some {targets[label]}" for name in actions)
    code = f"""From Stdlib Require Import Lists.List.
Require Import source_machine source_machine_progress source_machine_fair source_machine_model
  source_machine_refinement source_machine_refinement_review.
Import ListNotations SourceMachine MachineProgress MachineFair MachineModel MachineRefinement.
Module Comparison.
Definition implementation := {_declaration(concrete.compiler, concrete.declaration, fields)}.
Definition specification := {_declaration(abstract.compiler, abstract.declaration, spec)}.
Definition left : list event := {left}.
Definition right : list event := {right}.
Definition projection := binding {view} {labels}.
Theorem checked : compare_models implementation specification left right projection = true.
Proof. vm_compute. reflexivity. Qed.
Theorem behavior : forall log t, path (interpret implementation) (reset (interpret implementation)) log t ->
  path (interpret specification) (reset (interpret specification)) (erase projection log) (view projection t).
Proof. exact (proj2 (proj2 (proj2 (proj2 (RefinementReview.preservation _ _ _ _ _ checked))))). Qed.
"""
    refs = ["Comparison.checked", "Comparison.behavior"]
    if heights is not None:
        def pairs(names: tuple[str, ...]) -> str:
            return _list(f"({actions[n]}, {targets[str(binding.labels[n])]})" for n in names)

        rows = _list(f"({terms[s]}, {heights[s]})" for s in terms if heights[s])
        code += f"""Definition remaining := heights {rows}.
Definition weak : list (nat * nat) := {pairs(binding.weak)}.
Definition strong : list (nat * nat) := {pairs(binding.strong)}.
Theorem bounded :
  compare_progress implementation specification left right projection remaining weak strong = true.
Proof. unfold compare_progress. rewrite checked. vm_compute. reflexivity. Qed.
Theorem progress : forall trigger goal,
  failure (interpret implementation) (fun s => trigger (view projection s)) (fun s => goal (view projection s))
    (map fst weak) (map fst strong) ->
  failure (interpret specification) trigger goal (map snd weak) (map snd strong).
Proof. exact (RefinementReview.progress _ _ _ _ _ _ _ _ bounded). Qed.
"""
        refs.extend(("Comparison.bounded", "Comparison.progress"))
    if binding.response is not None:
        code += f"""Definition request := {_predicate(binding.response.trigger, spec)}.
Definition answer := {_predicate(binding.response.goal, spec)}.
Definition starts s := test request (view projection s).
Definition responds s := test answer (view projection s).
Theorem contract : result specification right request answer (map snd weak) (map snd strong) true.
Proof. apply correspondence. vm_compute. reflexivity. Qed.
Theorem transferred :
  match_reached (interpret implementation) starts /\\
  ~ failure (interpret implementation) starts responds (map fst weak) (map fst strong).
Proof.
  split.
  - apply (proj1 (matches_iff (interpret implementation) (length left)
      {_list(terms.values())} starts ltac:(vm_compute; reflexivity))). vm_compute. reflexivity.
  - intro failed. pose proof (progress (test request) (test answer) failed) as impossible.
    discriminate (proj2 (proj2 contract) impossible).
Qed.
"""
        refs.extend(("Comparison.contract", "Comparison.transferred"))
    unit = (code + "End Comparison.\n").encode()
    report: dict[str, object] = {"accepted": True, "assumptions": [], "rocqchk": True}
    source_theory.replay_units(Path(__file__).resolve().parents[2], "machines",
                               [("MachineComparison.v", unit)], refs, report, None)
    return {name: cast("Json", value) for name, value in report.items()}


def emit(compiler: _Compiler, decl: Node, model: _Model, edges: _Graph, query: Progress,
         report: Node) -> tuple[bytes, list[str]]:
    """Emit only closed syntax, numeric field/action indices and the exact proposed answer."""
    fields = {name: i for i, name in enumerate(model.fields)}
    actions, _, graph = _graph(model, edges)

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
Definition request := {_predicate(query.trigger, fields)}.
Definition response_test := {_predicate(query.goal, fields)}.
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
    return _verify(unit, statements)


def observations(compiler: _Compiler, decl: Node, model: _Model, edges: _Graph,
                 samples: list[list[Json]]) -> Node:
    """Reconstruct every observed start, event and endpoint from the decoded lines."""
    fields = {name: i for i, name in enumerate(model.fields)}
    actions, _, graph = _graph(model, edges)

    def sample(rows: list[Json]) -> str:
        trace = [cast("Node", row) for row in rows]
        states = [_list(str(int(cast("int", cast("Node", step["state"])[name]))) for name in fields)
                  for step in trace]
        events = _list(f"({states[i - 1]}, {actions[str(trace[i]['action'])]}, {states[i]})"
                       for i in range(1, len(trace)))
        return f"sample {states[0]} {events} {states[-1]}"

    unit = f"""From Stdlib Require Import Lists.List.
Require Import source_machine source_machine_progress source_machine_model source_machine_observation_review.
Import ListNotations SourceMachine MachineProgress MachineModel Observation.
Module Decision.
Definition specification := {_declaration(compiler, decl, fields)}.
Definition graph : list event := {graph}.
Definition records : list recording := {_list(sample(trace) for trace in samples)}.
Theorem observations : conforms specification graph records.
Proof. apply agreement. vm_compute. reflexivity. Qed.
End Decision.
"""
    return _verify(unit.encode(), ["Decision.observations"])


def _verify(unit: bytes, statements: list[str]) -> Node:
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
        raise ValueError(f"machine replay rejected the proposed verdict: {exc.stderr}") from exc
    if assumptions:
        raise ValueError(f"unexpected machine assumptions {assumptions}")
    if any(file_sha256(base / name) != digest for name, digest in digests.items()):
        raise ValueError("machine proof inputs changed during replay")
    return {"instance_sha256": sha256_bytes(unit), "statements": list(statements), "units": dict(digests),
            "assumptions": [], "rocqchk": True}
