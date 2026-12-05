# SPDX-License-Identifier: Apache-2.0
"""Project syntax nodes and structure from located parser JSON."""

from collections.abc import Iterator
from typing import TYPE_CHECKING, cast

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
