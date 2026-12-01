# SPDX-License-Identifier: Apache-2.0
"""Project syntax nodes and structure from located parser JSON."""

from collections.abc import Iterator
from typing import TYPE_CHECKING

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
