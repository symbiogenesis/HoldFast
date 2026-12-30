# SPDX-License-Identifier: Apache-2.0
"""Replay the [settings caller](../../docs/language/first-release.md#composing-sort-and-lookup) on represented spans."""

import json
import re
import tomllib
from dataclasses import replace
from pathlib import Path
from typing import cast

from toolchain import lowering_inspection, sync_lowering
from toolchain.elaborate_types import CheckedElaboration, Node, RuntimeSignature, runtime_site
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest
from toolchain.package_navigation import Navigation, Site
from toolchain.parser import Json
from toolchain.source import SourceIndex
from toolchain.surface_syntax import nodes, scoped_using_projection

FROZEN = "examples/math-packages/settings/v1/lookup.toml"
EXPECTED = "17 frozen, 87040 accepted, 32768 refused\n"
_ORDER = ("Sequences.Search", "Settings.PairedSort", "Settings.Lookup", "Client.Resolve")
_EDGES = {
    ("Settings.Lookup", "Settings.PairedSort", "Sort"),
    ("Settings.Lookup", "Sequences.Search", "LowerBound"),
    ("Client.Resolve", "Settings.Lookup", "Prepare"),
    ("Client.Resolve", "Settings.Lookup", "Locate"),
}
_STATEMENTS = {
    "Sort": "return Sort(backing, keys, values);",
    "LowerBound": "return LowerBound(backing, keys, query);",
    "Prepare": "accepted = Prepare(backing, keys, values);",
    "Locate": "return Locate(backing, keys, query);",
}
_SIZES = {"unsigned long": 8, "unsigned char": 1, "int": 4, "struct holdfast_span_byte": 40}
_CALLS = {
    "SwapPairs": {"holdfast_span_read", "holdfast_span_write"},
    "CompareAdjacent": {"holdfast_span_slice", "holdfast_span_read", "SwapPairs"},
    "Sort": {"CompareAdjacent"},
    "Prepare": {"Sort"},
    "LowerBound": {"holdfast_span_read"},
    "Locate": {"LowerBound"},
    "LookupCut": {"Prepare", "Locate"},
}
_END_HELPERS = "#endif /* HOLDFAST_SYNC_EXTRA_HELPERS_H */"
_ENTRY = """unsigned long settings_lookup(unsigned char *bank, struct holdfast_span_byte *keys,
                              struct holdfast_span_byte *values, unsigned char query) {
    return LookupCut(bank, keys, values, query);
}
"""


def _map_imports(unit: sync_lowering.LoweredModule, imports: list[Node]) -> None:
    """Require the exact emitted arguments in each imported call's owning statement."""
    if not imports:
        return
    lines = unit.c_source.splitlines()
    signatures = cast("list[Node]", unit.receipt["executable_signatures"])
    structure = lowering_inspection._parse_c(unit.c_source.encode("utf-8"))
    if structure.root.has_error:
        raise ValueError("invalid emitted C in settings caller")
    lowering_inspection._c_function_origins(signatures, unit.source_map, lines, structure)
    for site in imports:
        start, end = cast("list[int]", site["span"])
        statements = [
            item for item in unit.source_map
            if item["rule_family"] == "value" and item["declaration"] == site["caller"]
            for lo, hi in (cast("list[int]", item["source_span"]),) if lo <= start < end <= hi
        ]
        if len(statements) != 1:
            raise ValueError(f"expected one statement for imported {site['callee']}")
        statement = statements[0]
        line = cast("int", statement["c_start_line"])
        if line != statement["c_end_line"] or lines[line - 1].strip() != _STATEMENTS[cast("str", site["callee"])]:
            raise ValueError(f"wrong emitted statement for imported {site['callee']}")
        site.update({"source_line": statement["source_line"], "c_line": line})


def lower(sources: dict[str, bytes], modules: dict[str, CheckedElaboration], nav: Navigation) -> list[sync_lowering.LoweredModule]:
    """Use the locked declaration identities for each cross-module call in this byte-span closure."""
    exports: dict[Site, tuple[Node, RuntimeSignature]] = {}
    refs: dict[Site, Site] = {}
    for use, target in nav.references:
        if use.module != target.module and refs.setdefault(use, target) != target:
            raise ValueError("ambiguous imported declaration in settings caller")
    units = []
    edges: set[tuple[str, str, str]] = set()
    symbols: set[str] = set()
    for module in _ORDER:
        source, checked = sources[module], modules[module]
        if checked.source_sha256 != sha256_bytes(source) or checked.module != module:
            raise ValueError(f"stale settings module {module}")
        ast = scoped_using_projection(json.loads(checked.syntax)["ast"])
        emitter = sync_lowering._ModuleLowerer(SourceIndex(source), ast, checked)
        imports: list[Node] = []
        for decl in cast("list[Node]", ast["declarations"]):
            if decl["kind"] != "function":
                continue
            for item in nodes(cast("Json", decl["body"])):
                if item["kind"] != "call":
                    continue
                call: Node = dict(item)
                callee = cast("Node", call["callee"])
                if callee["kind"] != "member":
                    continue
                use = Site.at(module, cast("Node", callee["name"]))
                if (target := refs.get(use)) is None:
                    continue
                if target not in exports:
                    raise ValueError(f"unavailable settings provider at {target}")
                function, signature = exports[target]
                edge = (module, target.module, signature.name)
                if edge not in _EDGES or edge in edges or source[use.start:use.end].decode() != signature.name:
                    raise ValueError(f"unexpected imported call {edge}")
                edges.add(edge)
                emitter.span_imports[runtime_site(call)] = function, signature
                caller = checked.runtime.signatures[runtime_site(decl)[1]].name
                imports.append({"caller": caller, "span": call["span"], "callee": signature.name, "callee_module": target.module,
                                "callee_span": function["span"], "callee_sha256": modules[target.module].source_sha256})
        if any(edge[0] == module and edge not in edges for edge in _EDGES):
            raise ValueError(f"incomplete settings call graph in {module}")
        unit = emitter.lower()
        _map_imports(unit, imports)
        unit.receipt["span_imports"] = imports
        units.append(unit)
        for declaration, signature in emitter.functions:
            if signature.name in symbols or not emitter.fn_needs_backing[signature.name]:
                raise ValueError(f"expected unique backed function {signature.name}")
            symbols.add(signature.name)
            exports[Site.at(module, cast("Node", declaration["name"]))] = declaration, signature
    return units


def _scratch(units: list[sync_lowering.LoweredModule]) -> dict[str, int]:
    """Count named C locals on the two call paths, excluding parameters and compiler stack layout."""
    sizes: dict[str, int] = {}
    for unit in units:
        functions = unit.c_source.rsplit(_END_HELPERS, 1)[-1]
        bodies = re.findall(r"^static inline [\w ]+ (\w+)\([^;\n]*\) \{\n(.*?)^\}", functions, re.MULTILINE | re.DOTALL)
        for name, body in bodies:
            if name not in _CALLS:
                continue
            declarations, marker, rest = body.partition("    (void)backing;")
            calls = set(re.findall(r"\b(\w+)\s*\(", rest)) - {"if", "return", "while"}
            if (not marker or name in sizes or calls != _CALLS[name] or "[" in body
                    or re.search(r"^\s*(?:unsigned|int|struct|static|const)\b", rest, re.MULTILINE)):
                raise ValueError(f"unreviewed settings calls or storage in {name}")
            sizes[name] = 0
            for line in declarations.splitlines():
                local = re.fullmatch(r"    (unsigned long|unsigned char|int|struct holdfast_span_byte) \w+;", line)
                if not local:
                    raise ValueError(f"unreviewed settings local {line!r} in {name}")
                sizes[name] += _SIZES[local[1]]
    if set(sizes) != set(_CALLS):
        raise ValueError("incomplete settings scratch inventory")
    return sizes


def _instrument(code: str, observer: str) -> str:
    for anchor, probe in (
        ("static inline unsigned char holdfast_span_read(", observer),
        ("return backing[s->cursor + idx];", "if (!allowed(s, idx, 0)) return 0;"),
        ("backing[s->cursor + idx] = val;", "if (!allowed(s, idx, 1)) return;"),
        ("return Sort(backing, keys, values);", "++observed.prepares;"),
        ("return LowerBound(backing, keys, query);", "++observed.lookups;"),
        ("if (((hf_tmp_0) > (holdfast_span_read", "++observed.compares;"),
        ("if (((hf_tmp_1) < (key)))", "++observed.probes;"),
    ):
        if code.count(anchor) != 1:
            raise ValueError(f"missing or ambiguous settings probe {anchor!r}")
        code = code.replace(anchor, f"{probe}\n    {anchor}")
    return code


def driver(fixtures: Path, frozen: bytes) -> str:
    """Replay the [frozen lookup exercise](../../examples/math-packages/settings/v1/lookup.toml) with the same oracle."""
    def column(rows: list[list[int]], index: int) -> str:
        return "{" + (", ".join(str(row[index]) for row in rows) or "0") + "}"

    examples = []
    for table in tomllib.loads(frozen.decode())["table"]:
        rows, ordered = table["rows"], table["ordered"]
        if len(rows) != len(ordered) or len(rows) > 3 or any(
            len(pair) != 2 or any(type(x) is not int or not 0 <= x <= 255 for x in pair)
            for pair in (*rows, *ordered)
        ):
            raise ValueError("invalid frozen settings rows")
        columns = ", ".join(column(pairs, index) for pairs in (rows, ordered) for index in (0, 1))
        for query, cut, first in table["queries"]:
            if (any(type(x) is not int for x in (query, cut, first))
                    or not (0 <= query <= 255 and 0 <= cut <= len(rows) and -1 <= first <= 255)):
                raise ValueError("invalid frozen settings query")
            examples.append(f"{{{len(rows)}, {columns}, {query}, {cut}, {first}}},")
    template = (fixtures / "settings_backing.c").read_text(encoding="utf-8")
    if len(examples) != 17 or template.count("/* FROZEN_CASES */") != 1:
        raise ValueError("incomplete frozen settings exercise")
    return template.replace("/* FROZEN_CASES */", "\n    ".join(examples))


def program(fixtures: Path, units: list[sync_lowering.LoweredModule]) -> tuple[str, str]:
    """Share one copy of the byte-span runtime between the four emitted modules."""
    shared = units[0].c_source.split(_END_HELPERS, 1)[0].split("\n", 2)[2]
    bodies = [units[0].c_source]
    for unit in units[1:]:
        preamble, body = unit.c_source.split(_END_HELPERS, 1)
        if preamble.split("\n", 2)[2] != shared:
            raise ValueError("settings modules have different runtime helpers")
        bodies.append(body)
    code = "\n".join(bodies)
    observed = _instrument(code, (fixtures / "settings_observe.c").read_text(encoding="utf-8"))
    return code, observed


def replay(fixtures: Path, units: list[sync_lowering.LoweredModule], oracle: str) -> dict[str, object]:
    sizes = _scratch(units)
    refusal = sum(sizes[name] for name in ("LookupCut", "Prepare", "Sort"))
    sorting = refusal + sizes["CompareAdjacent"] + sizes["SwapPairs"]
    searching = sizes["LookupCut"] + sizes["Locate"] + sizes["LowerBound"]
    if (refusal, sorting, searching) != (64, 149, 37):
        raise ValueError(f"settings scratch bounds changed: {sizes}")
    code, observed = program(fixtures, units)
    native = sync_lowering.verify_lowered_c(replace(units[-1], c_source=code), oracle, ccomp_driver_c=_ENTRY)
    probes = sync_lowering.verify_lowered_c(replace(units[-1], c_source=observed), oracle)
    if native["stdout"] != EXPECTED or probes["stdout"] != native["stdout"]:
        raise ValueError("incomplete represented settings observations")
    return {
        "endpoint": "host-c11", "linked_c_sha256": sha256_bytes(code.encode()),
        "observer_c_sha256": sha256_bytes(observed.encode()), "driver_sha256": sha256_bytes(oracle.encode()),
        "modules": {unit.module_name: {
            "source_sha256": unit.receipt["source_sha256"], "c_sha256": unit.receipt["lowered_c_sha256"],
            "receipt_sha256": json_digest(unit.receipt), "imports": unit.receipt["span_imports"],
        } for unit in units},
        "named_local_bytes": sizes, "path_bounds": {"refusal": refusal, "sort": sorting, "lookup": searching},
        "optimizations": native["optimizations"], "observations": probes["optimizations"],
        "compcert": native["compcert_sail"], "pending_external_producers": sync_lowering.PENDING_EXTERNAL_PRODUCERS,
    }
