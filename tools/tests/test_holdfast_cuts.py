# SPDX-License-Identifier: Apache-2.0
"""Check the [duplicate range](../../stdlib/cuts/Cuts.hf) as a client of the locked byte search."""

import json
import re
from dataclasses import replace
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import elaborate, packages, parser, rocq_cache, solver_ledger, sync_lowering
from toolchain.ast import HoldFastError
from toolchain.elaborate_types import CheckedElaboration, Node, runtime_site
from toolchain.package_navigation import Navigation, Site
from toolchain.parser import Json
from toolchain.source import SourceIndex
from toolchain.surface_syntax import nodes, scoped_using_projection

_ROOT = TOOLS.parent
_LIB = _ROOT / "stdlib"
_CUTS = "Sequences.Cuts"
_SEARCH = "Sequences.Search"


def _proofs(gallina: str) -> None:
    module, = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
    exports = solver_ledger.math_exports(gallina)
    names = ["Matches_First", "Matches_End", "LowerBound", "UpperBound", "EqualRange", "CountEqual"]
    for search, clauses in (("LowerBound", 3), ("UpperBound", 1), ("EqualRange", 2), ("CountEqual", 1)):
        names.extend(f"{search}_ensures_{i}" for i in range(clauses))
    aliases = [f"Import {module}."]
    for name in names:
        symbol, = [export for export in exports if export.endswith("_" + name)]
        aliases.append(f"Local Abbreviation {name} := {symbol}.")
    proof = (_LIB / "cuts/Cuts.v").read_text(encoding="utf-8")
    rocq_cache.replay_gallina("CheckedCuts", gallina, "\n".join([*aliases, proof]), expected_reports=3, audit_module=module)


def _lower(sources: dict[str, bytes], modules: dict[str, CheckedElaboration], nav: Navigation) -> sync_lowering.LoweredModule:
    def emitter(name: str) -> sync_lowering._ModuleLowerer:
        ast = scoped_using_projection(json.loads(modules[name].syntax)["ast"])
        return sync_lowering._ModuleLowerer(SourceIndex(sources[name]), ast, modules[name])

    provider = emitter(_SEARCH)
    search = provider.lower()
    lower, = [(decl, sig) for decl, sig in provider.functions if sig.name == "LowerBound"]
    target = Site.at(_SEARCH, cast("Node", lower[0]["name"]))
    imported = {use for use, dest in nav.references if use.module == _CUTS and dest == target}
    cuts = emitter(_CUTS)
    for decl in cast("list[Node]", cuts.ast_root["declarations"]):
        if decl["kind"] != "function":
            continue
        for item in nodes(cast("Json", decl["body"])):
            if item["kind"] == "call":
                call: Node = dict(item)
                callee = cast("Node", call["callee"])
                if callee["kind"] == "member" and Site.at(_CUTS, cast("Node", callee["name"])) in imported:
                    cuts.span_imports[runtime_site(call)] = lower
    ensure(len(cuts.span_imports) == 2, "expected a lower-bound call in each endpoint")
    unit = cuts.lower()
    return replace(unit, c_source=search.c_source + "\n" + unit.c_source)


_DRIVER = r"""
#include <stdio.h>
#include <string.h>

static int check(unsigned char *bank, unsigned long n) {
    struct holdfast_span_byte keys = {.cursor = 3, .base = 3, .length = n, .tag = 1, .perm_read = 1};
    unsigned long budget = 0;
    for (unsigned long w = n; w; w /= 2) ++budget;
    unsigned long end = 0;
    for (unsigned q = 0; q < 256; ++q) {
        unsigned long first = end;
        while (end < n && bank[3 + end] == q) ++end;
        unsigned long upper_budget = q == 255 ? 0 : budget;
        reads = 0;
        if (UpperBound(bank, &keys, q) != end || reads > upper_budget) return 1;
        struct holdfast_Matches run;
        reads = 0;
        EqualRange(bank, &run, &keys, q);
        if (run.First != first || run.End != end || reads > budget + upper_budget) return 2;
        reads = 0;
        if (CountEqual(bank, &keys, q) != end - first || reads > budget + upper_budget) return 3;
    }
    return end == n ? 0 : 4;
}

int main(void) {
    static unsigned char bank[65541], before[65541];
    static const unsigned long lengths[] = {0, 1, 2, 3, 7, 8, 9, 255, 256, 257, 65535, 65536, 65537};
    for (unsigned pattern = 0; pattern < 5; ++pattern) {
        for (unsigned k = 0; k < sizeof lengths / sizeof *lengths; ++k) {
            unsigned long n = lengths[k];
            memset(bank, 91, sizeof bank);
            for (unsigned long i = 0; i < n; ++i) {
                bank[3 + i] = pattern == 0 ? 0 : pattern == 1 ? 255 : pattern == 2 ? 127 :
                              pattern == 3 ? 256 * i / n : 255 * (i >= n / 2);
            }
            memcpy(before, bank, sizeof bank);
            int failure = check(bank, n);
            if (failure) return failure;
            if (memcmp(before, bank, sizeof bank)) return 5;
        }
    }
    puts("all byte queries passed");
    return 0;
}
"""


def _cuts() -> None:
    with temporary_directory() as directory:
        lock = directory / "cuts.lock"
        packages.lock_package(_ROOT, _LIB, "cuts", "v1", lock)
        nav = Navigation()
        _, closure, modules = packages.checked_modules(_ROOT, _LIB, lock, navigation=nav)
    _proofs(modules[_CUTS].gallina)
    unit = _lower(closure.sources, modules, nav)
    read = "return backing[s->cursor + idx];"
    ensure(unit.c_source.count(read) == 2, "expected a guarded span helper per module")
    code = "extern void abort(void);\nstatic unsigned long reads;\n" + unit.c_source.replace(
        read, "if (idx >= s->length) { abort(); } ++reads; " + read,
    )
    sync_lowering.verify_lowered_c(replace(unit, c_source=code), _DRIVER, expected_stdout="all byte queries passed\n")


def _client() -> None:
    search = (_LIB / "sequences/Search.hf").read_bytes()
    cuts = (_LIB / "cuts/Cuts.hf").read_bytes()
    guide = (_LIB / "cuts/README.md").read_text(encoding="utf-8")
    client, = re.findall(r"```hf\n(.*?)```", guide, re.DOTALL)
    source = client.encode()
    with parser.cached_build(_ROOT) as compiled:
        def check(provider: bytes, caller: bytes) -> None:
            modules = [(raw, parser.parse_source(compiled, raw, surface=True)) for raw in (search, provider, caller)]
            elaborate.elaborate_package(modules, require_word_proofs=True)

        check(cuts, source)
        for old, new in (
            (b"if (key < 255u8)\n", b"if (key <= 255u8)\n"),
            (b"return Matches(first, end);", b"return Matches(end, first);"),
            (b"return run.End - run.First;", b"return run.First - run.End;"),
        ):
            ensure(cuts.count(old) == 1, f"missing fault site {old!r}")
            with raises(HoldFastError) as failed:
                check(cuts.replace(old, new), source)
            ensure(failed.exception.kind == "type" and _CUTS in failed.exception.message, str(failed.exception))
        unordered = re.sub(rb"    requires \(forall .*\n", b"", source)
        with raises(HoldFastError) as failed:
            check(cuts, unordered)
        error = failed.exception
        ensure(error.kind == "type" and "Client.Channels" in error.message
               and b"Cuts.CountEqual" in unordered.splitlines()[error.line - 1], str(error))


def cases() -> list[Case]:
    return [
        Case("checked partition, exact multiplicity and logarithmic native reads", _cuts, lane="toolchain"),
        Case("documented client, missing order, overflow and swapped cuts", _client, lane="toolchain"),
    ]
