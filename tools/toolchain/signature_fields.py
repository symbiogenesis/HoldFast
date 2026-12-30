# SPDX-License-Identifier: Apache-2.0
"""Extract the [searchable parts of a signature](../../docs/tooling/authoring-tools.md#search-by-signature-and-contract)."""

from collections.abc import Sequence
from typing import TYPE_CHECKING, cast

if TYPE_CHECKING:
    from toolchain import contract_diff


def search_fields(source: bytes, declaration: contract_diff.Node) -> dict[str, object]:
    """Keep the checked structure, using its byte spans for the authored spellings."""
    def text(node: object) -> str:
        start, end = cast("Sequence[int]", cast("contract_diff.Node", node)["span"])
        return source[start:end].decode()

    def nodes(field: str) -> Sequence[contract_diff.Node]:
        return cast("Sequence[contract_diff.Node]", declaration.get(field, []))

    parameters = []
    for parameter in nodes("parameters"):
        annotation = cast("contract_diff.Node", parameter["type"])
        spelling = ("const " if parameter.get("const") is True else "") + text(annotation)
        if parameter.get("grade") is not None:
            spelling += " @ " + text(parameter["grade"])
        modes = []
        while annotation["kind"] == "modified_type":
            modes.append(str(annotation["modifier"]).replace("_", " "))
            annotation = cast("contract_diff.Node", annotation["type"])
        parameters.append({"spelling": spelling, "modes": modes, "type": text(annotation)})
    contracts: dict[str, list[str]] = {}
    effects = []
    for clause in nodes("contracts"):
        if clause["kind"] == "effects":
            effects.extend(text(value) for value in cast("Sequence[contract_diff.Node]", clause["values"]))
        elif clause["kind"] == "contract":
            contracts.setdefault(str(clause["role"]), []).append(text(clause["value"]))
    return {
        "parameters": parameters,
        "generics": [text(item["name"]) for item in nodes("generics") if item["mode"] == "type"],
        "result": text(declaration["result"]) if declaration.get("result") is not None else None,
        "contracts": contracts, "effects": effects,
    }
