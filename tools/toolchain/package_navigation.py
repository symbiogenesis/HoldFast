# SPDX-License-Identifier: Apache-2.0
"""Source-bound navigation decisions recorded by the locked mathematical elaborator."""

import json
from collections.abc import Mapping, Set
from dataclasses import dataclass, field
from typing import cast

from toolchain.elaborate_types import CheckedElaboration, Node


@dataclass(frozen=True, order=True)
class Site:
    module: str
    start: int
    end: int

    @classmethod
    def at(cls, module: str, node: Mapping[str, object]) -> Site:
        start, end = cast("list[int]", node["span"])
        return cls(module, start, end)


@dataclass(frozen=True)
class Declaration:
    name: str
    kind: str
    emitted: str | None = None
    implements: Site | None = None


@dataclass
class Navigation:
    declarations: dict[Site, Declaration] = field(default_factory=dict)
    references: set[tuple[Site, Site]] = field(default_factory=set)
    instances: dict[Site, tuple[Site, tuple[str, ...]]] = field(default_factory=dict)
    bindings: dict[str | int, Site] = field(default_factory=dict)
    methods: dict[tuple[str, str], Site] = field(default_factory=dict)

    def declare(self, module: str, name: object, kind: str, *, binding: str | int | None = None,
                emitted: str | None = None, implements: Site | None = None) -> Site:
        ident = cast("Node", name)
        site = Site.at(module, ident)
        decl = Declaration(cast("str", ident["text"]), kind, emitted, implements)
        if site in self.declarations and self.declarations[site] != decl:
            raise ValueError("ambiguous elaboration origin for a navigation declaration")
        self.declarations[site] = decl
        if binding is not None:
            self.bindings[binding] = site
        return site

    def reference(self, module: str, name: object, binding: str | int) -> None:
        if binding in self.bindings:
            self.references.add((Site.at(module, cast("Node", name)), self.bindings[binding]))


def has_complete_reference_coverage(module: str, output: CheckedElaboration, nav: Navigation, *,
                                    qualified_imports: bool = False) -> bool:
    """Check authored value-use coverage for scalar expression-bodied definitions."""
    uses = [use for use, _ in nav.references if use.module == module]
    referenced = set(uses)
    if len(uses) != len(referenced):
        return False
    return covers_scalar_uses(module, json.loads(output.syntax)["ast"], referenced, qualified_imports=qualified_imports)


def covers_scalar_uses(module: str, ast: Mapping[str, object], referenced: Set[Site], *,
                       qualified_imports: bool) -> bool:
    """Check scalar syntax against uniquely resolved uses, keyed by module and span."""
    aliases = {
        cast("Node", declaration["alias"])["text"]
        for declaration in cast("list[Node]", ast.get("declarations", []))
        if qualified_imports and declaration["kind"] == "import" and "alias" in declaration
    }

    # Inspect syntax for coverage only. All symbol identities come from the elaborator.
    def supported(value: object) -> bool:
        if isinstance(value, list):
            return all(supported(child) for child in value)
        if not isinstance(value, dict):
            return True
        node = cast("Node", value)
        kind = node.get("kind")
        if kind is None:
            return True
        if kind == "import":
            return qualified_imports and "alias" in node and not node.get("items")
        if kind == "member":
            receiver = cast("Node", node["value"])
            return (qualified_imports and receiver["kind"] == "name"
                    and cast("Node", receiver["name"])["text"] in aliases
                    and Site.at(module, cast("Node", node["name"])) in referenced)
        if kind not in {"surface_file", "definition", "parameter", "type", "call", "argument", "name",
                        "expression_body", "nat", "bool", "group", "binary", "unary"}:
            return False
        if kind == "type" and cast("Node", node["name"])["text"] not in {"Nat", "bool"}:
            return False
        if kind == "argument" and node.get("label") is not None:
            return False
        if kind == "name" and Site.at(module, cast("Node", node["name"])) not in referenced:
            return False
        return all(supported(child) for child in node.values())

    return supported(ast)
