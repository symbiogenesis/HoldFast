# SPDX-License-Identifier: Apache-2.0
"""Compare [retained lowering snapshots](../../docs/tooling/semantic-inspection.md#compare-retained-lowerings)."""

from collections.abc import Iterator
from itertools import zip_longest
from typing import cast

from tree_sitter import Node

from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes
from toolchain.lowering_inspection import VerifiedSnapshot
from toolchain.sync_lowering import lookup_source_for_c_line

type Record = dict[str, object]
type Path = list[str | int]

_MAX_DEPTH = 128
_MAX_REPORT = 262_144


def _origin(snapshot: VerifiedSnapshot, node: Node | None) -> Record | None:
    if node is None:
        return None
    line = snapshot.structure.line(node)
    site = lookup_source_for_c_line(cast("list[Record]", snapshot.publication["source_map"]), line)
    if site is None:
        site = next((sig for sig in snapshot.signatures if sig["c_prototype_line"] == line or
                     cast("int", sig["c_definition_line"]) <= line <= snapshot.function_ends[str(sig["declaration"])]), None)
    return {
        "declaration": site["declaration"] if site is not None else None,
        "source_span": site["source_span"] if site is not None else None,
        "c_line": line,
        "kind": node.type,
        "token": (node.text or b"").decode() if not node.child_count else None,
    }


def _children(node: Node) -> Iterator[tuple[str, Node]]:
    """Keep operators and delimiters, numbering arguments independently of punctuation."""
    argument = 0
    for index, child in enumerate(node.children):
        if child.type == "comment":
            continue
        role = node.field_name_for_child(index)
        if node.type == "argument_list" and child.is_named:
            role = f"argument[{argument}]"
            argument += 1
        yield role or "", child


def _first_node(
    left: Node | None, right: Node | None, path: Path, *, headers: bool = False, depth: int = 0,
) -> tuple[Path, Node | None, Node | None] | None:
    if depth > _MAX_DEPTH:
        raise ValueError("C comparison exceeds the syntax depth limit")
    if left is None or right is None or left.type != right.type:
        return path, left, right
    if not left.child_count and not right.child_count:
        return None if left.text == right.text else (path, left, right)
    for index, (a, b) in enumerate(zip_longest(_children(left), _children(right), fillvalue=None)):
        if a is None or b is None or a[0] != b[0]:
            return [*path, left.type, index], a[1] if a is not None else None, b[1] if b is not None else None
        role = a[0]
        at: Path = [*path, left.type, role or index]
        # Only direct children of the translation unit are indexed separately.
        # Keep helper bodies under preprocessor guards in the declaration walk.
        if headers and depth == 1 and left.type == "function_definition" and role == "body":
            continue
        if headers and depth == 0 and a[1].type == b[1].type and a[1].text == b[1].text:
            continue
        change = _first_node(a[1], b[1], at, headers=headers, depth=depth + 1)
        if change:
            return change
    return None


def _bodies(snapshot: VerifiedSnapshot) -> dict[str, Node]:
    result = {}
    for node in snapshot.structure.root.named_children:
        if node.type != "function_definition":
            continue
        declarator = node.child_by_field_name("declarator")
        name = declarator.child_by_field_name("declarator") if declarator else None
        body = node.child_by_field_name("body")
        if name is None or name.type != "identifier" or body is None:
            raise ValueError("unsupported C function definition in lowering comparison")
        key = (name.text or b"").decode()
        if key in result:
            raise ValueError(f"duplicate C definition for {key}")
        result[key] = body
    return result


def _syntax(base: VerifiedSnapshot, head: VerifiedSnapshot) -> Iterator[Record]:
    if base.binding["lowered_c_sha256"] == head.binding["lowered_c_sha256"]:
        return
    left, right = _bodies(base), _bodies(head)
    for name in sorted(left.keys() | right.keys()):
        a, b = left.get(name), right.get(name)
        if a is not None and b is not None and a.text == b.text:
            continue
        change = _first_node(a, b, ["functions", name, "body"])
        if change:
            path, before, after = change
            yield {"path": path, "base": _origin(base, before), "head": _origin(head, after)}
            break
    header = _first_node(base.structure.root, head.structure.root, ["declarations"], headers=True)
    if header:
        path, before, after = header
        yield {"path": path, "base": _origin(base, before), "head": _origin(head, after)}


def _rows(snapshot: VerifiedSnapshot, section: str) -> Iterator[Record]:
    receipt = cast("Record", snapshot.publication["receipt"])
    for row in cast("list[Record]", receipt[section]):
        if section == "erased_proof_sites":
            start, end = cast("list[int]", row["span"])
            yield {**row, "erased_sha256": sha256_bytes(snapshot.source[start:end])}
        else:
            yield row


def _receipt_origin(row: Record | None, field: str | None) -> Record | None:
    if row is None:
        return None
    return {
        "declaration": row.get("declaration") or row.get("caller") or row.get("name"),
        "source_span": row["span"],
        "c_line": row.get("c_start_line"),
        "value": row[field] if field is not None else row.get("kind") or row.get("callee") or row.get("holdfast_op"),
    }


def _receipts(base: VerifiedSnapshot, head: VerifiedSnapshot) -> Iterator[Record]:
    projections = {
        "executable_signatures": ("name", "parameters", "result"),
        "resolved_calls": ("caller", "callee"),
        "two_phase_calls": ("caller", "callee", "method", "mode", "receiver_expr", "field_path"),
        "operation_receipts": ("declaration", "holdfast_op", "c_symbol", "rocq_theorem"),
        "erased_proof_sites": ("declaration", "kind", "erased_sha256"),
    }
    for section, fields in projections.items():
        for index, (a, b) in enumerate(zip_longest(_rows(base, section), _rows(head, section))):
            field = None
            path: Path = [section, index]
            if a and b:
                field = next((key for key in fields if a[key] != b[key]), None)
                if field is None:
                    continue
                path.append(field)
            yield {"path": path, "base": _receipt_origin(a, field), "head": _receipt_origin(b, field)}
            break
    pending = "pending_external_producers"
    left = cast("Record", cast("Record", base.publication["receipt"])[pending])
    right = cast("Record", cast("Record", head.publication["receipt"])[pending])
    for key in sorted(left.keys() | right.keys()):
        if left.get(key) != right.get(key):
            yield {"path": [pending, key], "base": left.get(key), "head": right.get(key)}
            break


def compare(base: VerifiedSnapshot, head: VerifiedSnapshot) -> Record:
    """Locate the first structural divergence independently in each projection."""
    common = ("module", "configuration", "target", "coordinate_unit", "producer")
    for key in common:
        if base.binding[key] != head.binding[key]:
            raise ValueError(f"lowering snapshots must have the same {key}")

    def identity(snapshot: VerifiedSnapshot) -> Record:
        return {key: value for key, value in snapshot.binding.items() if key not in common}

    report = {
        "schema": 1,
        "scope": "holdfast-lowering-structural-diff",
        "status": "checked",
        "equivalence": "not-assessed",
        "producer_version": cast("Record", base.binding["producer"])["version"],
        **{key: base.binding[key] for key in common if key != "producer"},
        "base": identity(base),
        "head": identity(head),
        "changes": [*_syntax(base, head), *_receipts(base, head)],
    }
    if len(canonical_bytes(report)) > _MAX_REPORT:
        raise ValueError("lowering comparison exceeds the report limit")
    return report
