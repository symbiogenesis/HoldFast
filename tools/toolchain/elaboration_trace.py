# SPDX-License-Identifier: Apache-2.0
"""Bounded unfolding observations for the [mathematical elaborator](../../docs/tooling/elaboration-prototype.md)."""

from __future__ import annotations

import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING, cast

from toolchain.ast import HoldFastError
from toolchain.elaborate_types import CheckedElaboration, Node
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import json_digest

if TYPE_CHECKING:
    from toolchain.elaborate_types import _Term
    from toolchain.parser import Build

MAX_ROWS = 256
MAX_DEFINITIONS = 1024
MAX_NAME_LENGTH = 256
MAX_TERM_NODES = 50_000
MAX_EXPANDED_NODES = (1 << 63) - 1


@dataclass(slots=True)
class _Declaration:
    kind: str
    span: tuple[int, int]
    name: str | None
    complete: bool = False
    definitions: dict[str, int] = field(default_factory=dict)
    terms: dict[str, object] | None = None


def _term_sharing(roots: tuple[_Term, ...], *, node_limit: int) -> dict[str, int] | None:
    """Count expanded occurrences, existing identities and exact structural classes in one DAG walk."""
    identities: dict[int, tuple[int, int]] = {}
    classes: dict[tuple[str, str | int, tuple[int, ...]], int] = {}
    pending = [(term, False) for term in roots]
    while pending:
        term, children_seen = pending.pop()
        identity = id(term)
        if identity in identities:
            continue
        if not children_seen:
            if len(identities) + len(pending) >= node_limit:
                return None
            pending.append((term, True))
            pending.extend((child, False) for child in term.args)
            continue
        children = [identities[id(child)] for child in term.args]
        expanded = min(MAX_EXPANDED_NODES + 1, 1 + sum(count for _, count in children))
        key = (term.kind, term.value, tuple(structure for structure, _ in children))
        structural_id = classes.setdefault(key, len(classes))
        identities[identity] = structural_id, expanded
        if len(identities) > node_limit:
            return None
    expanded = sum(identities[id(root)][1] for root in roots)
    return {"tree_nodes": min(expanded, MAX_EXPANDED_NODES),
            "tree_nodes_capped": expanded > MAX_EXPANDED_NODES,
            "identity_nodes": len(identities), "structural_nodes": len(classes)}


class Recorder:
    def __init__(self, *, measure_terms: bool = False, max_rows: int = MAX_ROWS,
                 max_definitions: int = MAX_DEFINITIONS) -> None:
        if not 1 <= max_rows <= MAX_ROWS or not 1 <= max_definitions <= MAX_DEFINITIONS:
            raise ValueError("unfolding trace limits exceed the supported range")
        self.measure_terms = measure_terms
        self.max_rows = max_rows
        self.max_definitions = max_definitions
        self.rows: list[_Declaration] = []
        self.current: _Declaration | None = None
        self.definition_count = 0
        self.dropped_declarations = 0
        self.dropped_unfoldings = 0
        self.remaining_term_nodes = MAX_TERM_NODES

    def start(self, declaration: Node) -> None:
        self.current = None
        if len(self.rows) >= self.max_rows:
            self.dropped_declarations += 1
            return
        start, end = cast("list[int]", declaration["span"])
        kind = cast("str", declaration["kind"])
        raw_name = declaration.get("name")
        name = raw_name.get("text") if isinstance(raw_name, dict) else None
        retained_name = name if isinstance(name, str) and len(name) <= MAX_NAME_LENGTH else None
        self.current = _Declaration(kind, (start, end), retained_name)
        self.rows.append(self.current)

    def finish(self) -> None:
        if self.current is not None:
            self.current.complete = True
        self.current = None

    def unfold(self, name: str) -> None:
        current = self.current
        if current is None or len(name) > MAX_NAME_LENGTH:
            self.dropped_unfoldings += 1
            return
        if name not in current.definitions:
            if self.definition_count >= self.max_definitions:
                self.dropped_unfoldings += 1
                return
            self.definition_count += 1
            current.definitions[name] = 0
        current.definitions[name] += 1

    def terms(self, signature: _Term, body: _Term) -> None:
        if not self.measure_terms or self.current is None:
            return
        sharing = _term_sharing((signature, body), node_limit=self.remaining_term_nodes)
        if sharing is None:
            self.current.terms = {"complete": False}
            self.remaining_term_nodes = 0
            return
        self.current.terms = {"complete": True, **sharing}
        self.remaining_term_nodes -= sharing["identity_nodes"]

    def document(self) -> dict[str, object]:
        return {
            "complete": self.dropped_declarations == 0 and self.dropped_unfoldings == 0 and all(
                row.complete and (row.terms is None or row.terms["complete"] is True) for row in self.rows),
            "dropped_declarations": self.dropped_declarations,
            "dropped_unfoldings": self.dropped_unfoldings,
            "declarations": [
                {"kind": row.kind, "span": list(row.span), "name": row.name, "complete": row.complete,
                 "unfolded_definitions": dict(sorted(row.definitions.items())), "term_sharing": row.terms}
                for row in self.rows
            ],
        }


def producer_identity(compiled: Build) -> dict[str, str]:
    from toolchain.elaborate import FRONTEND_SOURCES  # noqa: PLC0415

    toolchain = Path(__file__).parent
    return {
        "frontend_sha256": json_digest({name: file_sha256(toolchain / name) for name in FRONTEND_SOURCES}),
        "parser_sha256": file_sha256(compiled.executable),
        "python": sys.version,
    }


def diagnostic(error: HoldFastError) -> dict[str, str | int]:
    return {"kind": error.kind, "line": error.line, "column": error.column, "message": error.message[:1024]}


def report(compiled: Build, source: bytes, *, infer_grades: bool, measure_terms: bool) -> dict[str, object]:
    from toolchain import elaborate, parser  # noqa: PLC0415

    recorder = Recorder(measure_terms=measure_terms)
    producer = producer_identity(compiled)
    result: dict[str, object] = {
        "schema": 1, "source_sha256": sha256_bytes(source), "source_bytes": len(source),
        "producer": producer, "infer_grades": infer_grades, "measure_terms": measure_terms,
        "syntax_sha256": None, "gallina_sha256": None, "accepted": False, "diagnostic": None,
    }
    try:
        syntax = parser.parse_source(compiled, source, surface=True)
        result["syntax_sha256"] = sha256_bytes(CheckedElaboration.encode_syntax(syntax))
        checked, _ = elaborate._checked_elaboration(source, syntax, infer_grades=infer_grades,
                                                    unfolding_trace=recorder)
        result.update(module=checked.module, gallina_sha256=sha256_bytes(checked.gallina.encode("utf-8")),
                      accepted=True)
    except HoldFastError as error:
        result["diagnostic"] = diagnostic(error)
    if producer_identity(compiled) != producer:
        raise ValueError("elaboration trace producer changed during recording")
    return {**result, **recorder.document()}
