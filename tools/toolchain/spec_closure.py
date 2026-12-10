# SPDX-License-Identifier: Apache-2.0
"""Extract, render, and verify canonical golden specification closures for HoldFast modules."""

from __future__ import annotations

import difflib
import json
from collections import deque
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import TYPE_CHECKING, Literal, cast

from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes
from toolchain.surface_syntax import strip_spans

if TYPE_CHECKING:
    from toolchain.parser import Json

type Node = dict[str, Json]

_EXECUTABLE_DECL_KINDS = frozenset({"function", "lemma", "theorem"})
_SPEC_HELPER_KINDS = frozenset({
    "definition",
    "const",
    "constant",
    "record",
    "union",
    "effect",
    "effect_set",
    "domain",
    "alias",
    "interface",
})


def _decl_name(node: Node) -> str | None:
    name = node.get("name")
    if isinstance(name, dict) and isinstance(text := name.get("text"), str):
        return text
    if isinstance(name, str) and name:
        return name
    return None


def _is_public(node: Node) -> bool:
    modifiers = node.get("modifiers")
    return isinstance(modifiers, list) and "public" in modifiers


def _canonical_decl(node: Node) -> Node:
    kind = str(node.get("kind", ""))
    cleaned = dict(node)
    if kind in _EXECUTABLE_DECL_KINDS:
        cleaned.pop("body", None)
        cleaned.pop("proof", None)
    return cleaned


def _collect_symbol_refs(node: object, out: set[str]) -> None:
    if isinstance(node, dict):
        kind = node.get("kind")
        if kind in {"name", "identifier", "var", "type_name", "path"} and isinstance(text := node.get("text"), str):
            out.add(text)
        if isinstance(text := node.get("text"), str) and kind is None:
            out.add(text)
        for key, value in node.items():
            if key in {"body", "proof", "span", "source_sha256"}:
                continue
            _collect_symbol_refs(value, out)
    elif isinstance(node, list):
        for item in node:
            _collect_symbol_refs(item, out)


def extract_closure(source: bytes, tree: Mapping[str, Json] | dict[str, Json]) -> dict[str, object]:
    """Extract the canonical transitive specification closure from a parsed HoldFast AST."""
    raw_ast = tree.get("ast")
    if not isinstance(raw_ast, dict):
        raise ValueError("parsed tree missing 'ast' mapping")
    ast_node = cast("Node", strip_spans(cast("Json", raw_ast)))
    module = _decl_name(ast_node)
    if module is None:
        raise ValueError("module declaration missing name")

    raw_decls = ast_node.get("declarations")
    if not isinstance(raw_decls, list):
        raise ValueError("module AST missing 'declarations' list")

    resolution: list[Node] = []
    public_items: dict[str, Node] = {}
    helper_pool: dict[str, Node] = {}

    for item in cast("Sequence[Node]", raw_decls):
        if not isinstance(item, dict):
            continue
        kind = str(item.get("kind", ""))
        if kind in {"import", "impl"}:
            resolution.append(item)
        name = _decl_name(item)
        if name is None:
            continue
        if _is_public(item):
            if name in public_items:
                raise ValueError(f"duplicate public declaration {name!r}")
            public_items[name] = _canonical_decl(item)
        elif kind in _SPEC_HELPER_KINDS:
            helper_pool[name] = _canonical_decl(item)

    # Transitively close over private spec helpers referenced from public signatures/contracts/specs.
    queue: deque[str] = deque()
    seed_refs: set[str] = set()
    for decl in public_items.values():
        _collect_symbol_refs(decl, seed_refs)
    for item in resolution:
        _collect_symbol_refs(item, seed_refs)
    for ref in sorted(seed_refs):
        if ref in helper_pool:
            queue.append(ref)

    transitive_helpers: dict[str, Node] = {}
    while queue:
        helper_name = queue.popleft()
        if helper_name in transitive_helpers:
            continue
        helper_decl = helper_pool[helper_name]
        transitive_helpers[helper_name] = helper_decl
        sub_refs: set[str] = set()
        _collect_symbol_refs(helper_decl, sub_refs)
        for ref in sorted(sub_refs):
            if ref in helper_pool and ref not in transitive_helpers:
                queue.append(ref)

    ordered_public = {k: public_items[k] for k in sorted(public_items)}
    ordered_helpers = {k: transitive_helpers[k] for k in sorted(transitive_helpers)}
    core_payload = {
        "module": module,
        "resolution": resolution,
        "public_items": ordered_public,
        "transitive_helpers": ordered_helpers,
    }
    closure_sha = sha256_bytes(canonical_bytes(core_payload))
    return {
        "schema": "holdfast-spec-closure/1",
        "module": module,
        "source_sha256": sha256_bytes(source),
        "spec_closure_sha256": closure_sha,
        "resolution": resolution,
        "public_items": ordered_public,
        "transitive_helpers": ordered_helpers,
    }


def format_golden(closure: dict[str, object]) -> str:
    """Render a deterministic, human-diffable golden spec closure artifact."""
    module = closure["module"]
    digest = closure["spec_closure_sha256"]
    lines = [
        f"# HoldFast Canonical Spec Closure ({module})",
        f"# spec_closure_sha256: {digest}",
        "",
        "## Resolution",
    ]
    resolution = cast("list[object]", closure.get("resolution", []))
    if resolution:
        for idx, entry in enumerate(resolution):
            lines.append(f"[{idx}] {json.dumps(entry, sort_keys=True, ensure_ascii=False)}")
    else:
        lines.append("(none)")
    lines.append("")
    lines.append("## Public Specifications")
    public_items = cast("dict[str, object]", closure.get("public_items", {}))
    if public_items:
        for name in sorted(public_items):
            lines.append(f"### {name}")
            lines.append(json.dumps(public_items[name], indent=2, sort_keys=True, ensure_ascii=False))
    else:
        lines.append("(none)")
    lines.append("")
    lines.append("## Transitive Specification Helpers")
    helpers = cast("dict[str, object]", closure.get("transitive_helpers", {}))
    if helpers:
        for name in sorted(helpers):
            lines.append(f"### {name}")
            lines.append(json.dumps(helpers[name], indent=2, sort_keys=True, ensure_ascii=False))
    else:
        lines.append("(none)")
    return "\n".join(lines) + "\n"


def render_golden_bytes(closure: dict[str, object], *, fmt: Literal["json", "text"] = "text") -> bytes:
    """Serialize a golden closure artifact deterministically."""
    if fmt == "json":
        payload = {
            "schema": closure["schema"],
            "module": closure["module"],
            "spec_closure_sha256": closure["spec_closure_sha256"],
            "resolution": closure["resolution"],
            "public_items": closure["public_items"],
            "transitive_helpers": closure["transitive_helpers"],
        }
        return (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    return format_golden(closure).encode("utf-8")


def check_golden(
    closure: dict[str, object],
    golden_path: Path,
    *,
    fmt: Literal["json", "text"] = "text",
) -> dict[str, object]:
    """Compare a freshly extracted spec closure against a checked-in golden file."""
    actual_bytes = render_golden_bytes(closure, fmt=fmt)
    actual_sha = sha256_bytes(actual_bytes)
    if not golden_path.is_file():
        return {
            "schema": 1,
            "status": "drifted",
            "accepted": False,
            "module": closure["module"],
            "spec_closure_sha256": closure["spec_closure_sha256"],
            "golden_path": str(golden_path),
            "expected_sha256": None,
            "actual_sha256": actual_sha,
            "diff": f"missing golden spec closure file: {golden_path}",
        }
    expected_bytes = golden_path.read_bytes()
    expected_sha = sha256_bytes(expected_bytes)
    if expected_bytes == actual_bytes:
        return {
            "schema": 1,
            "status": "matched",
            "accepted": True,
            "module": closure["module"],
            "spec_closure_sha256": closure["spec_closure_sha256"],
            "golden_path": str(golden_path),
            "expected_sha256": expected_sha,
            "actual_sha256": actual_sha,
            "diff": "",
        }
    diff_text = "".join(
        difflib.unified_diff(
            expected_bytes.decode("utf-8", errors="replace").splitlines(keepends=True),
            actual_bytes.decode("utf-8", errors="replace").splitlines(keepends=True),
            fromfile=f"{golden_path} (expected)",
            tofile=f"{golden_path} (actual)",
        ),
    )
    return {
        "schema": 1,
        "status": "drifted",
        "accepted": False,
        "module": closure["module"],
        "spec_closure_sha256": closure["spec_closure_sha256"],
        "golden_path": str(golden_path),
        "expected_sha256": expected_sha,
        "actual_sha256": actual_sha,
        "diff": diff_text,
    }
