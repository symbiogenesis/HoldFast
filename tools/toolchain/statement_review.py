# SPDX-License-Identifier: Apache-2.0
"""Review the [checked statements](../../docs/tooling/authoring-tools.md#reviewing-a-checked-statement) of an audit."""

import json
import re
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import cast

from toolchain import obligations
from toolchain.elaborate_types import CheckedElaboration
from toolchain.jsonutil import json_digest
from toolchain.package_navigation import Navigation, Site
from toolchain.parser import Json

type _Node = dict[str, Json]

# The elaborator prints explicit types and a newline before each term. Splitting
# on the first assignment would truncate a dependent type containing a let.
_DEFINITION = re.compile(r"^Definition (holdfast_\w+) : (.+) :=\n  (.+)\.$", re.MULTILINE | re.ASCII)
_SYMBOL = re.compile(r"\bholdfast_\w+\b", re.ASCII)
_LOCAL = re.compile(r"holdfast_(?:m[0-9a-f_]+_)?d\d+_")


@dataclass(frozen=True)
class _Owner:
    subject: str
    kind: str
    public: bool
    span: list[int]
    clauses: Sequence[_Node]


@dataclass(frozen=True)
class _Entry:
    module: str
    signature: str
    definition: str | None
    owner: _Owner | None

    def references(self) -> set[str]:
        return set(_SYMBOL.findall(self.signature + " " + (self.definition or "")))


def _index(
    outputs: Mapping[str, CheckedElaboration], navigation: Navigation, standalone: Mapping[str, str] | None,
) -> tuple[dict[str, _Owner], dict[str, _Entry]]:
    owners: dict[str, _Owner] = {}
    entries: dict[str, _Entry] = {}
    for module, checked in outputs.items():
        ast = json.loads(checked.syntax)["ast"]
        for name, node in obligations.declarations(ast):
            site = Site.at(module, cast("_Node", node["name"]))
            declaration = navigation.declarations.get(site)
            symbol = standalone.get(name) if standalone is not None else declaration.emitted if declaration else None
            if symbol is None:
                continue
            owners[symbol] = _Owner(f"{module}.{name}", str(node["kind"]),
                                    "public" in cast("list[Json]", node["modifiers"]), [site.start, site.end],
                                    cast("Sequence[_Node]", node["contracts"]))
        for match in _DEFINITION.finditer(checked.gallina):
            symbol, signature, body = match.groups()
            if not _LOCAL.match(symbol):
                continue
            owner = owners.get(symbol)
            # The type of an obligation is part of the interface. Its witness
            # and the body of an ordinary opaque function are implementation.
            proof = re.search(r"_ensures_[0-9]+$", symbol) if owner is None else None
            if proof:
                owner = owners.get(symbol[:proof.start()])
            opaque = proof is not None or (owner is not None and owner.kind in {"function", "theorem", "lemma"})
            entries[symbol] = _Entry(module, signature, None if opaque else body, owner)
    return owners, entries


def _walk(roots: list[str], entries: Mapping[str, _Entry], owners: Mapping[str, _Owner],
          *, require_complete: bool) -> dict[str, list[str]]:
    graph: dict[str, list[str]] = {}
    pending = list(roots)
    while pending:
        symbol = pending.pop()
        if symbol in graph:
            continue
        entry = entries.get(symbol)
        if entry is None:
            if require_complete:
                raise ValueError(f"unsupported statement review for {symbol}")
            continue
        references = sorted(key for key in entry.references() if _LOCAL.match(key))
        graph[symbol] = references
        for key in references:
            target = entries.get(key)
            owner = target.owner if target else owners.get(key)
            if owner and not owner.public and owner.kind in {"lemma", "theorem"}:
                raise ValueError(f"specification {symbol} depends on private proof {owner.subject}")
            pending.append(key)
    return graph


def inspect(
    outputs: Mapping[str, CheckedElaboration], navigation: Navigation, show: str | None, *,
    standalone: Mapping[str, str] | None = None,
) -> dict[str, object] | None:
    """Check public dependencies and optionally project one replayed declaration."""
    owners, entries = _index(outputs, navigation, standalone)
    if any(not item.public and item.kind in {"lemma", "theorem"} for item in owners.values()):
        _walk([k for k, v in entries.items() if v.owner and v.owner.public], entries, owners, require_complete=False)
    if show is None:
        return None
    subject = f"{next(iter(outputs))}.{show}" if standalone is not None else show
    matches = [key for key, owner in owners.items() if owner.subject == subject and owner.public]
    if len(matches) != 1:
        raise ValueError(f"expected one public callable or theorem for statement review: {subject}")
    root, = matches
    roots = [root]
    clauses: list[dict[str, object]] = []
    guarantee = 0
    owner = owners[root]
    for clause in owner.clauses:
        role = clause.get("role")
        if role not in ("requires", "ensures", "restores"):
            continue
        label = clause.get("name")
        item: dict[str, object] = {"role": role, "name": label.get("text") if isinstance(label, dict) else None,
                                  "span": clause["span"]}
        if role == "ensures":
            if guarantee or owner.kind not in {"theorem", "lemma"}:
                roots.append(f"{root}_ensures_{guarantee}")
            item["target"] = roots[-1]
            guarantee += 1
        clauses.append(item)
    graph = _walk(roots, entries, owners, require_complete=True)
    rows: dict[str, dict[str, object]] = {}
    for key, reads in sorted(graph.items()):
        entry = entries[key]
        row: dict[str, object] = {"module": entry.module, "type": entry.signature, "reads": reads}
        if entry.definition is not None:
            row["definition"] = entry.definition
        if entry.owner:
            row.update(subject=entry.owner.subject, kind=entry.owner.kind, name_span=entry.owner.span)
        rows[key] = row
    # A declaration's byte position can change when a preceding proof is edited.
    meaning = {key: {k: v for k, v in row.items() if k != "name_span"} for key, row in rows.items()}
    contract_sites = [Site.at(entries[root].module, clause) for clause in owner.clauses]
    return {
        "subject": subject, "roots": roots, "clauses": clauses, "declarations": rows, "assumptions": [],
        "statement_sha256": json_digest(meaning),
        "instances": [
            {"module": use.module, "span": [use.start, use.end], "target": target.module,
             "target_span": [target.start, target.end], "arguments": list(arguments)}
            for use, (target, arguments) in sorted(navigation.instances.items())
            if any(site.module == use.module and site.start <= use.start and use.end <= site.end
                   for site in contract_sites)
        ],
    }
