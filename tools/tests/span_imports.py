# SPDX-License-Identifier: Apache-2.0
"""Link a locked library caller and its span provider for instrumented C tests."""

import json
from collections import Counter
from dataclasses import replace
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, ensure, temporary_directory
from toolchain import packages, sync_lowering
from toolchain.elaborate_types import Node, runtime_site
from toolchain.package_navigation import Navigation, Site
from toolchain.parser import Json
from toolchain.source import SourceIndex
from toolchain.surface_syntax import nodes, scoped_using_projection

_ROOT = TOOLS.parent


def lower_pair(package: str, caller: str, provider: str, expected: dict[str, int], *,
               workspace: Path = _ROOT / "stdlib") -> tuple[sync_lowering.LoweredModule, str]:
    """Match call sites to the elaborator's declaration identities and check the call counts."""
    with temporary_directory() as directory:
        lock = directory / f"{package}.lock"
        packages.lock_package(_ROOT, workspace, package, "v1", lock)
        nav = Navigation()
        _, closure, modules = packages.checked_modules(_ROOT, workspace, lock, navigation=nav)

    def emitter(name: str) -> sync_lowering._ModuleLowerer:
        ast = scoped_using_projection(json.loads(modules[name].syntax)["ast"])
        return sync_lowering._ModuleLowerer(SourceIndex(closure.sources[name]), ast, modules[name])

    library = emitter(provider)
    linked = library.lower()
    exports = {Site.at(provider, cast("Node", decl["name"])): (decl, sig) for decl, sig in library.functions}
    imports = {use: exports[target] for use, target in nav.references if use.module == caller and target in exports}
    client = emitter(caller)
    for decl in cast("list[Node]", client.ast_root["declarations"]):
        if decl["kind"] != "function":
            continue
        for item in nodes(cast("Json", decl["body"])):
            if item["kind"] != "call":
                continue
            call: Node = dict(item)
            callee = cast("Node", call["callee"])
            if callee["kind"] == "member":
                use = Site.at(caller, cast("Node", callee["name"]))
                if use in imports:
                    client.span_imports[runtime_site(call)] = imports[use]
    counts = Counter(sig.name for _, sig in client.span_imports.values())
    ensure(counts == expected, f"unexpected calls from {caller} to {provider}: {counts}")
    unit = client.lower()
    return replace(unit, c_source=linked.c_source + "\n" + unit.c_source), modules[caller].gallina
