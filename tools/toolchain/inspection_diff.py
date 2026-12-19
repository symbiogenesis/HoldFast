# SPDX-License-Identifier: Apache-2.0
"""Compare declaration signatures and resolved dependencies from pure snapshots."""

from bisect import bisect_right
from dataclasses import dataclass, field
from typing import cast

from toolchain.inspection import Snapshot

type Record = dict[str, object]
type Span = list[int]
type DeclarationKey = tuple[str, str]


@dataclass
class Declaration:
    span: Span
    signature: Record
    dependencies: dict[DeclarationKey, list[Span]] = field(default_factory=dict)


def _facts(publication: Record) -> tuple[object, dict[DeclarationKey, Declaration]]:
    nodes = cast("list[Record]", publication["syntax"])
    by_id = {node["id"]: node for node in nodes}
    module = next(node for node in nodes if node["kind"] == "module")
    module_children = [by_id[child] for child in cast("list[str]", module["children"])]
    module_name = next(child["value"] for child in module_children if child["role"] == "name")
    symbols = {tuple(cast("Span", symbol["span"])): symbol
               for symbol in cast("list[Record]", publication["symbols"])}

    declarations: dict[DeclarationKey, Declaration] = {}
    handles: dict[object, DeclarationKey] = {}
    starts: list[int] = []
    for node in module_children:
        if node["role"] != "declarations":
            continue
        children = [by_id[child] for child in cast("list[str]", node["children"])]
        name = next(child for child in children if child["role"] == "name")
        symbol = symbols[tuple(cast("Span", name["span"]))]
        key = (cast("str", symbol["kind"]), cast("str", symbol["name"]))
        span = cast("Span", node["span"])
        parameters = [
            by_id[identifier]["value"]
            for child in children if child["role"] == "parameters"
            for identifier in cast("list[str]", child["children"]) if by_id[identifier]["role"] == "name"
        ]
        declarations[key] = Declaration(span, {"type": symbol["type"], "parameter_names": parameters})
        handles[symbol["id"]] = key
        starts.append(span[0])

    ordered = list(declarations.values())
    for occurrence in cast("list[Record]", publication["occurrences"]):
        dependency = handles.get(occurrence["symbol"])
        if occurrence["declaration"] or dependency is None:
            continue
        span = cast("Span", occurrence["span"])
        owner = bisect_right(starts, span[0]) - 1
        if owner < 0 or span[1] > ordered[owner].span[1]:
            raise ValueError("resolved dependency lies outside its owning declaration")
        ordered[owner].dependencies.setdefault(dependency, []).append(span)
    return module_name, declarations


def _edges(dependencies: dict[DeclarationKey, list[Span]],
           other: dict[DeclarationKey, list[Span]]) -> list[Record]:
    return [{"kind": kind, "name": name, "references": dependencies[kind, name]}
            for kind, name in sorted(dependencies.keys() - other.keys())]


def compare(base: Snapshot, head: Snapshot) -> Record:
    """Compare two complete, same-producer snapshots by module and declaration name.
    [Semantic comparison contract](../../docs/tooling/semantic-inspection.md#compare-checked-sources)
    """
    before, after = base.export(), head.export()
    bindings = []
    for label, publication in (("base", before), ("head", after)):
        if publication["status"] != "checked" or publication["complete"] is not True:
            raise ValueError(f"{label} snapshot is {publication['status']}: {publication['reason']}")
        bindings.append(cast("Record", publication["binding"]))
    base_binding, head_binding = bindings
    if any(base_binding[field] != head_binding[field] for field in ("configuration", "producer", "target")):
        raise ValueError("snapshot producer, configuration and target must match")

    module, former = _facts(before)
    head_module, current = _facts(after)
    if module != head_module:
        raise ValueError("base and head must declare the same module")

    changes = []
    for key in sorted(former.keys() | current.keys()):
        previous, following = former.get(key), current.get(key)
        removed = _edges(previous.dependencies if previous else {}, following.dependencies if following else {})
        added = _edges(following.dependencies if following else {}, previous.dependencies if previous else {})
        if previous and following and previous.signature == following.signature and not removed and not added:
            continue
        kind, name = key
        changes.append({
            "kind": kind,
            "name": name,
            "before": {"span": previous.span, **previous.signature} if previous else None,
            "after": {"span": following.span, **following.signature} if following else None,
            "dependencies_removed": removed,
            "dependencies_added": added,
        })

    return {
        "schema": 1,
        "scope": "holdfast-pure-inspection-diff",
        "status": "checked",
        "module": module,
        "producer_version": cast("Record", base_binding["producer"])["version"],
        "configuration": base_binding["configuration"],
        "target": base_binding["target"],
        "coordinate_unit": "utf8-byte",
        "base": {"snapshot": before["snapshot"], "uri": base_binding["uri"],
                 "source_sha256": base_binding["source_sha256"]},
        "head": {"snapshot": after["snapshot"], "uri": head_binding["uri"],
                 "source_sha256": head_binding["source_sha256"]},
        "changes": changes,
    }
