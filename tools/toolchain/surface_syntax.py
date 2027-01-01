# SPDX-License-Identifier: Apache-2.0
"""Project syntax nodes and structure from located parser JSON."""

from collections.abc import Iterator
from typing import TYPE_CHECKING, cast

from toolchain.jsonutil import canonical_bytes

if TYPE_CHECKING:
    from toolchain.parser import Json


def nodes(value: Json) -> Iterator[dict[str, Json]]:
    """Visit AST roles in preorder without inferring their source syntax."""
    if isinstance(value, dict):
        if isinstance(value.get("kind"), str):
            yield value
        for child in value.values():
            yield from nodes(child)
    elif isinstance(value, list):
        for child in value:
            yield from nodes(child)


def strip_spans(node: Json) -> Json:
    """Erase locations and source identities for structural syntax comparison."""
    if isinstance(node, list):
        return [strip_spans(item) for item in node]
    if isinstance(node, dict):
        return {
            key: strip_spans(value)
            for key, value in node.items()
            if key not in {"span", "source_sha256"}
        }
    return node


def pattern_grade(node: dict[str, object]) -> bytes | None:
    """Compare grade annotations without making source byte positions significant."""
    value = node.get("grade")
    return canonical_bytes(strip_spans(cast("Json", value))) if value is not None else None


def arm_alternatives(pattern: dict[str, object]) -> Iterator[dict[str, object]]:
    """Yield ordinary patterns in source order, retaining shared argument locations."""
    if pattern["kind"] == "or_pattern":
        for child in cast("list[dict[str, object]]", pattern["patterns"]):
            yield from arm_alternatives(child)
    elif pattern["kind"] == "grouped_pattern":
        for name in cast("list[dict[str, object]]", pattern["names"]):
            yield {"kind": "constructor_pattern", "name": name,
                   "span": name["span"], "arguments": pattern["arguments"]}
    else:
        yield pattern


def expanded_cases(cases: list[dict[str, object]]) -> Iterator[dict[str, object]]:
    """Expand match arms after syntax validation, keeping the original subject and body."""
    for case in cases:
        pattern = cast("dict[str, object]", case["pattern"])
        for alternative in arm_alternatives(pattern):
            yield case if alternative is pattern else {**case, "pattern": alternative}


def scoped_using_projection(root: dict[str, object]) -> dict[str, object]:
    """Project scoped using onto the existing block-scoped cleanup semantics.

    Call after validating the authored syntax. The input remains unchanged for
    source identity and inspection. All original expression spans are retained;
    the synthetic block and cleanup declaration share the authored using span.
    """
    def project(value: object) -> object:
        if isinstance(value, list):
            projected_list = [project(child) for child in value]
            return value if all(left is right for left, right in zip(value, projected_list, strict=True)) else projected_list
        if not isinstance(value, dict):
            return value
        projected = {key: project(child) for key, child in value.items()}
        if projected.get("kind") == "using_block":
            body = projected.get("body")
            if (not isinstance(body, dict) or body.get("kind") != "block"
                    or not isinstance(statements := body.get("statements"), list)):
                return value  # Unvalidated diagnostics will refuse this unprojected role.
            return {
                "kind": "block",
                "span": projected["span"],
                "statements": [
                    {"kind": "using", "span": projected["span"], "binding": projected["binding"]},
                    *statements,
                ],
            }
        return value if all(value[key] is child for key, child in projected.items()) else projected

    return cast("dict[str, object]", project(root))
