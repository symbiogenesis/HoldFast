# SPDX-License-Identifier: Apache-2.0
"""Check [finite machine refinement](../../docs/tooling/model-checking.md#extension-contract)."""

from collections import deque
from dataclasses import dataclass
from typing import TYPE_CHECKING, cast

from toolchain import model_check
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes, json_digest
from toolchain.parser import Json

if TYPE_CHECKING:
    from toolchain.model_check import Exploration, Node

type Input = tuple[bytes, Json, str]


@dataclass(frozen=True)
class Projection:
    """Fields point from abstract to concrete. Actions point from concrete to abstract."""

    fields: tuple[str, ...]
    actions: tuple[str, ...]
    stutter: tuple[str, ...] = ()
    progress: bool = False
    weak: tuple[str, ...] = ()
    strong: tuple[str, ...] = ()
    leads_to: tuple[str, str] | None = None


@dataclass(frozen=True)
class Binding:
    fields: dict[str, str]
    labels: dict[str, str | None]
    weak: tuple[str, ...]
    strong: tuple[str, ...]
    response: model_check.Progress | None = None


def _pairs(entries: tuple[str, ...]) -> dict[str, str]:
    pairs: dict[str, str] = {}
    for entry in entries:
        left, _, right = entry.partition("=")
        if not left or not right or "=" in right or left in pairs:
            raise ValueError(f"expected a unique NAME=NAME mapping, got {entry!r}")
        pairs[left] = right
    return pairs


def _bind(concrete: Exploration, abstract: Exploration, mapping: Projection) -> Binding:
    fields = _pairs(mapping.fields)
    if fields.keys() != abstract.model.fields.keys():
        raise ValueError("map each abstract state field exactly once")
    for name, field in abstract.model.fields.items():
        source = concrete.model.fields.get(fields[name])
        if source is None or field.type_name != source.type_name:
            raise ValueError(f"expected a concrete {field.type_name} field for {name}")
    names = _pairs(mapping.actions)
    unknown = set(names.values()) - {action.name for action in abstract.model.actions}
    if unknown:
        raise ValueError(f"unknown abstract actions: {sorted(unknown)}")
    labels: dict[str, str | None] = dict(names)
    for action in mapping.stutter:
        if action in labels:
            raise ValueError(f"repeated action mapping for {action}")
        labels[action] = None
    if labels.keys() != {action.name for action in concrete.model.actions}:
        raise ValueError("map or explicitly hide each concrete action exactly once")
    fair = mapping.weak + mapping.strong
    if fair and not mapping.progress:
        raise ValueError("fairness assumptions require --preserve-progress")
    if len(fair) > model_check.MAX_FAIR_ACTIONS or any(action not in names for action in fair):
        raise ValueError(f"select up to {model_check.MAX_FAIR_ACTIONS} visible concrete actions for fairness")
    if len({names[action] for action in fair}) != len(fair):
        raise ValueError("use one concrete action for each fair abstract action")
    response = None
    if mapping.leads_to is not None:
        if not mapping.progress:
            raise ValueError("--leads-to requires --preserve-progress")
        response = model_check.Progress(*mapping.leads_to, tuple(names[n] for n in mapping.weak),
                                        tuple(names[n] for n in mapping.strong))
    return Binding(fields, labels, mapping.weak, mapping.strong, response)


def _rank(graph: model_check._Graph, binding: Binding) -> tuple[dict[int, int], int | None]:
    """Peel sinks of the hidden subgraph. Each remaining state can reach a hidden cycle."""
    parents: dict[int, list[int]] = {}
    count = dict.fromkeys(graph, 0)
    for state, outgoing in graph.items():
        for action, target in outgoing:
            if binding.labels[action] is None:
                parents.setdefault(target, []).append(state)
                count[state] += 1
    ready = deque(s for s in graph if count[s] == 0)
    height: dict[int, int] = {}
    while ready:
        target = ready.popleft()
        depth = height.setdefault(target, 0) + 1
        for state in parents.get(target, ()):
            height[state] = max(depth, height.get(state, 0))
            count[state] -= 1
            if count[state] == 0:
                ready.append(state)
    unresolved = next((s for s in graph if count[s]), None)
    return {s: h for s, h in height.items() if count[s] == 0}, unresolved


def _compare(source: Input, reference: Input, concrete: Exploration, abstract: Exploration,
             binding: Binding, progress: bool, replay_rocq: bool, report: Node) -> Node:
    model, spec = concrete.model, abstract.model
    edges = concrete.edges
    actions = {a.name: a for a in model.actions}
    work = len(edges) * (1 + len(binding.fields) + len(binding.weak) + len(binding.strong))
    if work > model_check.MAX_WORK:
        return {**report, "status": "incomplete", "reason": "projection-limit"}
    moves = {s: dict(steps) for s, steps in abstract.edges.items()}

    def project(state: int) -> int:
        result = 0
        for name, field in spec.fields.items():
            result = field.write(result, model.fields[binding.fields[name]].read(state))
        return result

    view = {s: project(s) for s in edges}

    def reject(reason: str, state: int, suffix: tuple[model_check._Edge, ...] = (), **details: Json) -> Node:
        index = concrete.history.states.index(state)
        path = model_check._path(model, index, concrete.history, suffix)
        if path is None:
            return {**report, "status": "incomplete", "reason": "trace-limit"}
        trace: list[Json] = [{"action": None, "state": model.unpack(model.initial)}]
        trace.extend({"action": action.name, "state": model.unpack(s)} for s, action in path)
        raw, tree, name = source
        recording: Node = {"source_sha256": sha256_bytes(raw), "machine": name, "trace": trace}
        payload = canonical_bytes(recording)
        if len(payload) > model_check.MAX_TRACE_BYTES:
            return {**report, "status": "incomplete", "reason": "trace-limit"}
        checked = model_check.replay(raw, tree, name, payload)
        if checked["status"] == "incomplete":
            return {**report, "status": "incomplete", "reason": "witness-work-limit"}
        if checked["status"] != "prefix-checked":
            raise RuntimeError("could not reproduce the concrete refinement witness")
        return {**report, "status": "refused", "reason": reason, "recording": recording,
                "projected": spec.unpack(view[path[-1][0] if path else model.initial]), **details}

    if view[model.initial] != spec.initial:
        return reject("reset", model.initial, expected=spec.unpack(spec.initial))
    hidden = 0
    for state, outgoing in edges.items():
        current = view[state]
        for name, target in outgoing:
            label = binding.labels[name]
            expected = current if label is None else moves[current].get(label)
            if expected != view[target]:
                reason = "stutter-changed-state" if label is None else (
                    "disabled-action" if expected is None else "successor")
                return reject(reason, state, ((target, actions[name]),), abstract_action=label,
                              expected=None if expected is None else spec.unpack(expected))
            hidden += label is None
    report["stuttering_edges"] = hidden
    heights = None
    if progress:
        fair = binding.weak + binding.strong
        for state, outgoing in edges.items():
            available = moves[view[state]]
            if not outgoing and available:
                return reject("premature-stop", state)
            if fair:
                enabled = {name for name, _ in outgoing}
                for name in fair:
                    if binding.labels[name] in available and name not in enabled:
                        return reject("fair-action-disabled", state, concrete_action=name,
                                      abstract_action=binding.labels[name])
        heights, start = _rank(edges, binding)
        if start is not None:
            seen: dict[int, int] = {}
            walk: list[model_check._Edge] = []
            state = start
            while state not in seen:
                seen[state] = len(walk)
                name, state = next((n, t) for n, t in edges[state] if binding.labels[n] is None and t not in heights)
                walk.append((state, actions[name]))
            return reject("stutter-cycle", start, tuple(walk), cycle_length=len(walk) - seen[state])
        report["max_consecutive_stutters"] = max(heights.values())
    if binding.response is not None:
        predicates = binding.response.bind(spec)
        trigger_count = sum(map(predicates[0], view.values()))
        report["concrete_trigger_states"] = trigger_count
        if not trigger_count:
            return {**report, "status": "refused", "reason": "unreachable-concrete-trigger"}
        response = model_check._check_progress(*reference, spec, abstract.edges, cast("Node", report["abstract"]),
                                               binding.response, *predicates)
        report["abstract_response"] = response
        if response["status"] != "progress-checked":
            return {**report, "status": "incomplete" if response["status"] == "incomplete" else "refused",
                    "reason": "abstract-response"}
    if replay_rocq:
        from toolchain import model_replay

        def cost_of(g: Exploration) -> int:
            return len(g.edges) * max(1, sum(map(len, g.edges.values())))

        cost = cost_of(concrete) + cost_of(abstract) * (1 if binding.response is None else 1 << len(binding.strong))
        if cost > model_check.MAX_PROGRESS_REPLAY_WORK:
            return {**report, "status": "incomplete", "reason": "refinement-replay-limit"}
        report["rocq"] = model_replay.refinement(concrete, abstract, binding, heights)
    return {**report, "status": "refinement-checked"}


def check(concrete: Input, abstract: Input, mapping: Projection, *,
          max_states: int = model_check.DEFAULT_MAX_STATES, replay_rocq: bool = False) -> Node:
    """Require two complete, safe explorations before comparing their observable behavior."""
    graphs: list[Exploration] = []
    report: Node = {"scope": "finite-source-refinement", "preserve_progress": mapping.progress}
    for side, subject in (("concrete", concrete), ("abstract", abstract)):
        result = model_check.check(*subject, max_states=max_states, collect=graphs.append)
        report[side] = result
        if result["status"] != "safe":
            return {**report, "status": "incomplete" if result["status"] == "incomplete" else "refused",
                    "reason": f"{side}-exploration"}
    left, right = graphs
    binding = _bind(left, right, mapping)
    report.update(fields=dict(binding.fields), actions=dict(binding.labels), weak_fair=list(binding.weak),
                  strong_fair=list(binding.strong))
    if mapping.leads_to is not None:
        report["leads_to"] = list(mapping.leads_to)
    report["comparison_sha256"] = json_digest(report)
    return _compare(concrete, abstract, left, right, binding, mapping.progress, replay_rocq, report)
