# SPDX-License-Identifier: Apache-2.0
"""Bounded import reachability from locked mathematical inspection facts.

[Derived compiler facts](../../docs/tooling/tooling-protocols.md#derived-compiler-facts)
"""

from bisect import bisect_right
from collections import deque
from pathlib import Path
from typing import cast

from toolchain import math_inspection
from toolchain.hashing import sha256_bytes

RULE = "reachable-import"
MAX_WORK = 100_000

type Record = dict[str, object]
type Definition = tuple[str, str]
type Span = tuple[int, int]
type Graph = dict[Definition, dict[Definition, Span]]


def _definition(row: Record) -> Definition:
    return cast("str", row["module"]), cast("str", row["name"])


def _name(definition: Definition) -> dict[str, str]:
    module, name = definition
    return {"module": module, "name": name}


def _graph(resolved: Record, module: str, entry: Definition) -> Graph:
    imports = {row["target_module"] for row in cast("list[Record]", resolved["imports"])
               if row["module"] == module}
    definitions = [row for row in cast("list[Record]", resolved["declarations"])
                   if row["kind"] == "definition" and row["visibility"] != "local"
                   and (row["module"] == module or (row["module"] in imports and row["visibility"] == "public"))]
    targets = {row["id"]: _definition(row) for row in definitions}
    if len(set(targets.values())) != len(definitions):
        raise ValueError("resolved definition names are ambiguous")
    local = sorted((row for row in definitions if row["module"] == module), key=lambda row: cast("Span", row["span"]))
    if not any(_definition(row) == entry and row["visibility"] == "public" for row in local):
        raise ValueError(f"{entry[1]!r} is not a public definition of {module}")

    ranges = [cast("Span", row["span"]) for row in local]
    starts = [start for start, _ in ranges]
    graph: Graph = {_definition(row): {} for row in local}
    for row in cast("list[Record]", resolved["references"]):
        target = targets.get(row["symbol"])
        if row["declaration"] or row["module"] != module or target is None:
            continue
        start, end = cast("Span", row["span"])
        owner = bisect_right(starts, start) - 1
        if owner >= 0 and end <= ranges[owner][1]:
            edges = graph[_definition(local[owner])]
            edges[target] = min(edges.get(target, (start, end)), (start, end))
    return graph


def _reachable(graph: Graph, entry: Definition, max_work: int) -> tuple[set[Definition], list[Record], int]:
    """Reach the least fixed point and retain one finite supporting path per node."""
    pending = deque([entry])
    seen = {entry}
    imported: set[Definition] = set()
    derivations: list[Record] = []
    work = 0
    while pending:
        source = pending.popleft()
        for target, span in sorted(graph[source].items()):
            work += 1
            if work > max_work:
                raise ValueError(f"derived fact work budget exhausted (limit {max_work})")
            if target in seen:
                continue
            seen.add(target)
            derivations.append({"definition": _name(target), "premise": _name(source), "reference_span": span})
            if target[0] == entry[0]:
                pending.append(target)
            else:
                imported.add(target)
    return imported, derivations, work


def _inspect(
    root: Path, workspace: Path, lock: Path, entry: Definition, max_work: int,
) -> tuple[math_inspection.MathSnapshot, Record, set[Definition]]:
    snapshot = math_inspection.inspect_locked_package(
        root, workspace, lock, module=entry[0], require_complete_references=True,
    )
    publication = snapshot.export()
    if publication["status"] != "checked" or publication["complete"] is not True:
        raise ValueError("derived facts require a complete checked package snapshot")
    resolved = cast("Record", publication["resolved"])
    if resolved["module"] != entry[0]:
        raise ValueError("checked package snapshot differs from the selected module")
    facts, derivations, work = _reachable(_graph(resolved, entry[0], entry), entry, max_work)
    return snapshot, {
        "binding": publication["binding"],
        "imports": [_name(definition) for definition in sorted(facts)],
        "derivations": derivations,
        "work": work,
    }, facts


def _recheck(workspace: Path, lock: Path, snapshot: math_inspection.MathSnapshot, side: Record) -> None:
    current = math_inspection.locked_snapshot_inputs(workspace, lock, snapshot.uri)
    if (current.dependencies != snapshot.dependencies
            or sha256_bytes(current.sources[current.module]) != cast("Record", side["binding"])["source_sha256"]):
        raise ValueError("locked package snapshot became stale during derived fact analysis")


def analyze(
    root: Path, workspace: Path, lock: Path, module: str, entry: str, *,
    against: tuple[Path, Path] | None = None, rule: str = RULE, max_work: int = MAX_WORK,
) -> Record:
    if rule != RULE:
        raise ValueError(f"unsupported derived rule {rule!r}; {RULE} admits positive reachability only")
    if not 1 <= max_work <= MAX_WORK:
        raise ValueError(f"derived fact work limit must be between 1 and {MAX_WORK}")

    selected = module, entry
    snapshot, base, before = _inspect(root, workspace, lock, selected, max_work)
    report: Record = {"schema": 1, "rule": RULE, "entry": _name(selected), "base": base}
    if against is not None:
        head_snapshot, head, after = _inspect(root, *against, selected, max_work)
        if (head_snapshot.producer, head_snapshot.configuration, head_snapshot.target) != (
                snapshot.producer, snapshot.configuration, snapshot.target):
            raise ValueError("derived fact comparison requires the same producer, configuration and target")
        report.update({"head": head, "added": [_name(item) for item in sorted(after - before)],
                       "removed": [_name(item) for item in sorted(before - after)]})
        _recheck(*against, head_snapshot, head)
    _recheck(workspace, lock, snapshot, base)
    return report


def _import_tree(entry: Definition, side: Record) -> list[str]:
    """Keep only paths supporting imports in the checked derivation tree."""
    imports = {_definition(row) for row in cast("list[Record]", side["imports"])}
    children: dict[Definition, list[tuple[Definition, Span]]] = {}
    # Premises precede their uses. Walking backwards keeps their shared paths once.
    for edge in reversed(cast("list[Record]", side["derivations"])):
        target = _definition(cast("Record", edge["definition"]))
        if target in imports or target in children:
            source = _definition(cast("Record", edge["premise"]))
            children.setdefault(source, []).append((target, cast("Span", edge["reference_span"])))

    lines: list[str] = []
    pending = [(entry, 0, ".".join(entry))]
    max_indent = 12
    while pending:
        source, depth, label = pending.pop()
        lines.append("  " * min(depth, max_indent) + label)
        # Bound indentation even for long chains. Keep the parent explicit beyond the limit.
        parent = f"{source[1]} " if depth >= max_indent else ""
        for target, (first, last) in children.get(source, []):
            name = ".".join(target) + " (public import)" if target in imports else target[1]
            pending.append((target, depth + 1, f"{parent}-> {name}  bytes [{first}, {last})"))
    if not imports:
        lines.append("  No reachable public imports.")
    return lines


def format_human(report: Record) -> str:
    """Present the same checked paths and revision differences as the JSON report."""
    entry = _definition(cast("Record", report["entry"]))
    lines = [
        f"Reachable public imports ({report['rule']})",
        "One path per import through checked scalar references, ending at the imported declaration.",
        f"Byte offsets refer to the UTF-8 source of {entry[0]}.",
    ]
    for revision in ("base", "head"):
        if revision in report:
            side = cast("Record", report[revision])
            binding = cast("Record", side["binding"])
            dependencies = cast("dict[str, str]", binding["dependencies"])
            lines.extend(("", f"{revision.title()} lock SHA-256  {dependencies['lock_sha256']}"))
            lines.extend(_import_tree(entry, side))
    if "head" in report:
        lines.append("")
        for change in ("added", "removed"):
            names = [f"{row['module']}.{row['name']}" for row in cast("list[Record]", report[change])]
            lines.append(f"{change.title()}  {', '.join(names) or 'none'}")
    return "\n".join(lines)
