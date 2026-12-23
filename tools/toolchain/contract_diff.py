# SPDX-License-Identifier: Apache-2.0
"""Compare authored public declarations for review of a module upgrade."""

import json
from collections import Counter
from collections.abc import Iterator, Sequence
from typing import cast

from toolchain.hashing import sha256_bytes
from toolchain.parser import Json
from toolchain.surface_syntax import strip_spans

type Node = dict[str, Json]
type Changes = dict[str, dict[str, Json]]


def _name(node: Node) -> str:
    name = node.get("name")
    if not isinstance(name, dict) or not isinstance(text := name.get("text"), str):
        raise TypeError("authored contract requires named public declarations")
    return text


def _public_methods(ast: Node) -> dict[str, Node]:
    """Project published methods even when the owner has a private name."""
    methods: dict[str, Node] = {}
    for owner in cast("Sequence[Node]", ast["declarations"]):
        if owner["kind"] not in ("record", "distinct"):
            continue
        defaults = _contract_roles(owner["contracts"]).get("effects", [])
        for member in cast("Sequence[Node]", owner["declarations"]):
            if member["kind"] != "function" or "public" not in cast("list[Json]", member["modifiers"]):
                continue
            name = f"{_name(owner)}.{_name(member)}"
            if name in methods:
                raise ValueError(f"ambiguous public method '{name}'")
            signature = dict(member)
            del signature["body"]
            signature["owner_generics"] = owner["generics"]
            if defaults and "effects" not in _contract_roles(member["contracts"]):
                signature["contracts"] = [*cast("list[Json]", member["contracts"]), *defaults]
            methods[name] = signature
    return methods


def public_interface(ast: Node) -> tuple[dict[str, Node], list[Node]]:
    """Collect the named public declarations and their resolution context."""
    declarations = _public_methods(ast)
    resolution = []
    for source in cast("Sequence[Node]", ast["declarations"]):
        declaration = dict(source)
        kind = declaration["kind"]
        if kind in ("record", "distinct", "interface", "impl"):
            # Match the [frozen contract view](contract_audit.py) without changing the parsed tree.
            declaration["declarations"] = [
                {**member, "body": None} if member["kind"] in ("function", "lemma", "theorem") else member
                for member in cast("Sequence[Node]", source["declarations"])
            ]
        if kind in ("import", "impl"):
            # These declarations can change the meaning of an unchanged spelling.
            resolution.append(declaration)
            continue
        if "public" not in cast("list[Json]", declaration["modifiers"]):
            continue
        name = _name(declaration)
        if name in declarations:
            raise ValueError(f"ambiguous public declaration '{name}'")
        if kind in ("function", "lemma", "theorem"):
            del declaration["body"]
        declarations[name] = declaration
    return declarations, resolution


def _changes(before: Node, after: Node) -> Changes:
    return {key: {"before": before.get(key), "after": after.get(key)}
            for key in sorted(before.keys() | after.keys()) if before.get(key) != after.get(key)}


def _ungroup(node: Node) -> Node:
    while node["kind"] == "group":
        node = cast("Node", node["value"])
    return node


def _operator(node: Node) -> Json:
    return cast("Node", node["operator"])["text"]


def _conjuncts(node: Node) -> Iterator[Node]:
    node = _ungroup(node)
    if node["kind"] == "binary" and _operator(node) == "&&":
        yield from _conjuncts(cast("Node", node["left"]))
        yield from _conjuncts(cast("Node", node["right"]))
    else:
        yield node


def _postconditions(clauses: list[Node], *, compound_only: bool = False) -> Counter[str]:
    result: Counter[str] = Counter()
    for clause in clauses:
        parts = list(_conjuncts(cast("Node", clause["value"])))
        if not compound_only or len(parts) > 1:
            result.update(json.dumps(term, sort_keys=True) for term in parts)
    return result


def _prohibitions(clauses: list[Node]) -> set[str]:
    return {json.dumps(item["value"], sort_keys=True)
            for clause in clauses for raw in cast("Sequence[Node]", clause["values"])
            if (item := _ungroup(raw))["kind"] == "unary" and _operator(item) == "!"}


def _contract_roles(contracts: object) -> dict[str, list[Node]]:
    grouped: dict[str, list[Node]] = {}
    if not isinstance(contracts, list):
        return grouped
    for item in contracts:
        if not isinstance(item, dict):
            continue
        role = item.get("role") if item.get("kind") == "contract" else item.get("kind")
        if isinstance(role, str):
            grouped.setdefault(role, []).append(cast("Node", item))
    return grouped


def _named_clauses(declaration: Node) -> dict[tuple[str, str], tuple[int, Node]]:
    entries: dict[tuple[str, str], tuple[int, Node]] = {}
    seen: set[str] = set()
    for role, clauses in _contract_roles(declaration.get("contracts")).items():
        if role not in {"requires", "ensures", "restores", "invariant"}:
            continue
        for index, clause in enumerate(clauses, 1):
            if "name" in clause:
                label = _name(clause)
                if label in seen:
                    raise ValueError(f"duplicate contract clause name '{label}' on '{_name(declaration)}'")
                seen.add(label)
                entries[role, label] = index, clause
    return entries


def label_changes(before: dict[str, Node], after: dict[str, Node]) -> list[dict[str, object]]:
    """Track each name across edits without giving it authority over the predicates."""
    rows: list[dict[str, object]] = []
    for declaration in sorted(before.keys() | after.keys()):
        old = _named_clauses(before.get(declaration, {}))
        new = _named_clauses(after.get(declaration, {}))
        for key in sorted(old.keys() | new.keys()):
            prior, current = old.get(key), new.get(key)
            if prior == current:
                continue
            role, label = key
            if prior is None:
                change = "added"
            elif current is None:
                change = "removed"
            else:
                change = "moved" if prior[1] == current[1] else "changed"
            rows.append({
                "declaration": declaration, "role": role, "name": label,
                "baseline_index": prior[0] if prior else None,
                "candidate_index": current[0] if current else None,
                "change": change,
            })
    return rows


def format_labels(rows: Sequence[dict[str, object]]) -> Iterator[str]:
    for row in rows:
        old = f"#{row['baseline_index']}" if row["baseline_index"] else "absent"
        new = f"#{row['candidate_index']}" if row["candidate_index"] else "absent"
        yield f"  - {row['declaration']} {row['role']} {row['name']} ({old} -> {new}, {row['change']})"


def _review_entry(name: str, delta: Changes, *, effect_set: bool) -> tuple[dict[str, object], list[str]]:
    notes: list[str] = []
    flags: list[str] = []
    if "contracts" in delta:
        before_roles = _contract_roles(delta["contracts"].get("before"))
        after_roles = _contract_roles(delta["contracts"].get("after"))
        if before_roles.get("requires", []) != after_roles.get("requires", []):
            flags.append("precondition-changed")
            notes.append("requires clause changed; verify old caller domains remain admitted")
            if len(after_roles.get("requires", [])) > len(before_roles.get("requires", [])):
                flags.append("requires-added")
                notes.append("additional requires clause")
        if before_roles.get("ensures", []) != after_roles.get("ensures", []):
            flags.append("postcondition-changed")
            notes.append("ensures clause changed; verify downstream proofs remain discharged")
            old = before_roles.get("ensures", [])
            new = after_roles.get("ensures", [])
            if len(new) < len(old):
                flags.append("ensures-removed")
                notes.append("fewer ensures clauses")
            if _postconditions(old, compound_only=True) - _postconditions(new):
                flags.append("ensures-conjunct-removed")
                notes.append("a prior ensures conjunct is missing")
        if before_roles.get("restores", []) != after_roles.get("restores", []):
            flags.append("restores-changed")
            notes.append("restores clause changed; verify borrow-end invariants")
        before_eff = before_roles.get("effects", [])
        after_eff = after_roles.get("effects", [])
        if before_eff != after_eff:
            flags.append("effects-changed")
            notes.append("effects clause changed; inspect footprint and policy bounds")
            if _prohibitions(before_eff) - _prohibitions(after_eff):
                flags.append("prohibition-removed")
                notes.append("effect prohibition ('!') removed")
        other_roles = (set(before_roles) | set(after_roles)) - {"requires", "ensures", "restores", "effects"}
        if any(before_roles.get(role, []) != after_roles.get(role, []) for role in other_roles):
            flags.append("signature-changed")
            notes.append("other contract or constraint clauses changed")
    remaining = set(delta) - {"contracts"}
    if effect_set:
        flags.append("effect-set-changed")
        notes.append("effect set changed")
        remaining -= {"value", "canceled_by"}
    if remaining:
        flags.append("signature-changed")
        notes.append("declaration fields changed: " + ", ".join(sorted(remaining)))
    return {"declaration": name, "changed_fields": sorted(delta), "notes": notes}, flags


def _build_review_summary(
    added: dict[str, Node],
    removed: dict[str, Node],
    changed: dict[str, Changes],
    resolution_changed: bool,
    effect_sets: list[str],
) -> dict[str, object]:
    risk_flags: set[str] = set()
    entries: list[dict[str, object]] = []
    for name in sorted(removed):
        risk_flags.add("public-declaration-removed")
        entries.append({
            "declaration": name,
            "changed_fields": ["removed"],
            "notes": [f"public {removed[name].get('kind', 'declaration')} removed"],
        })
    entries.extend({
        "declaration": name,
        "changed_fields": ["added"],
        "notes": [f"public {added[name].get('kind', 'declaration')} added"],
    } for name in sorted(added))
    for name in sorted(changed):
        entry, flags = _review_entry(name, changed[name], effect_set=name in effect_sets)
        entries.append(entry)
        risk_flags.update(flags)
    if resolution_changed:
        risk_flags.add("resolution-changed")
        entries.append({
            "declaration": "<module-resolution>",
            "changed_fields": ["imports/impls"],
            "notes": ["imports or interface impl declarations changed; unchanged spellings may resolve differently"],
        })
    return {
        "compatibility_verdict": "unverified-syntax-diff",
        "risk_flags": sorted(risk_flags),
        "changed_effect_sets": effect_sets,
        "entries": entries,
    }


def format_human(report: dict[str, object]) -> str:
    """Render a plain-text PR audit summary for human review of authored contract changes."""
    summary = cast("dict[str, object]", report.get("review_summary", {}))
    flags = cast("list[str]", summary.get("risk_flags", []))
    entries = cast("list[dict[str, object]]", summary.get("entries", []))
    lines = [
        f"Contract audit for module {report.get('module', '<unknown>')}",
        f"  baseline : {report.get('baseline_sha256', '')}",
        f"  candidate: {report.get('candidate_sha256', '')}",
        f"  verdict  : {summary.get('compatibility_verdict', 'unverified-syntax-diff')} "
        "(module compatibility requires client replay)",
        "  risks    : " + (", ".join(flags) if flags else "none detected"),
    ]
    if entries:
        lines.append("Changes:")
        for entry in entries:
            fields = ", ".join(cast("list[str]", entry.get("changed_fields", [])))
            notes = "; ".join(cast("list[str]", entry.get("notes", [])))
            lines.append(f"  - {entry.get('declaration')} [{fields}]: {notes}")
    else:
        lines.append("Changes: none (trivia/implementation bodies only)")
    lines.extend(format_labels(cast("list[dict[str, object]]", report.get("named_clauses", []))))
    if isinstance(semantic := report.get("semantic"), dict):
        lines.append("Directional clause replay")
        for row in cast("list[dict[str, object]]", semantic["clauses"]):
            index = f" #{row['index']}" if row["index"] is not None else ""
            reason = f" ({row['reason']})" if "reason" in row else ""
            lines.append(f"  - {row['declaration']} {row['role']}{index}  {row['verdict']}{reason}")
    return "\n".join(lines)


def compare(
    baseline: bytes, baseline_tree: Node, candidate: bytes, candidate_tree: Node, *, semantic: bool = False,
) -> dict[str, object]:
    old_ast = cast("Node", strip_spans(baseline_tree["ast"]))
    new_ast = cast("Node", strip_spans(candidate_tree["ast"]))
    module = _name(old_ast)
    if _name(new_ast) != module:
        raise ValueError("contract revisions must declare the same module")
    before, old_resolution = public_interface(old_ast)
    after, new_resolution = public_interface(new_ast)
    changed: dict[str, Changes] = {}
    for name in sorted(before.keys() & after.keys()):
        changes = _changes(before[name], after[name])
        if changes:
            changed[name] = changes
    added = {name: after[name] for name in sorted(after.keys() - before.keys())}
    removed = {name: before[name] for name in sorted(before.keys() - after.keys())}
    resolution = {"before": old_resolution, "after": new_resolution} if old_resolution != new_resolution else {}
    effect_sets = [name for name, delta in changed.items()
                   if before[name]["kind"] == "effect_set" and ("value" in delta or "canceled_by" in delta)]
    report: dict[str, object] = {
        "schema": 1,
        "status": "authored-contract-diff",
        "module": module,
        "baseline_sha256": sha256_bytes(baseline),
        "candidate_sha256": sha256_bytes(candidate),
        "added": added,
        "removed": removed,
        "changed": changed,
        "named_clauses": label_changes(before, after),
        "resolution": resolution,
        "review_summary": _build_review_summary(added, removed, changed, bool(resolution), effect_sets),
    }
    if semantic:
        from toolchain.contract_refinement import compare_clauses

        report["semantic"] = compare_clauses(before, after, old_ast, new_ast, resolution_changed=bool(resolution))
    return report
