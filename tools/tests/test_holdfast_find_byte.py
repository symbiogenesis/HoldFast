# SPDX-License-Identifier: Apache-2.0
"""Independent access and dispatch controls for the bounded search leaf."""

import platform
import tempfile
from dataclasses import replace
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import find_byte as search
from toolchain import find_byte_image as machine
from toolchain import parser
from toolchain.ast import HoldFastError


def _reads() -> None:
    for n in (0, 1, 31, 32, 33, 63, 64, 65, 255):
        for hit in range(n + 1):
            data = bytes(hit) + bytes([255]) * (n - hit)
            for feature in (True, False):
                for mode in range(4):
                    r = machine.execute(machine.WORDS, data, 255, mode, feature)
                    ensure((r.index, r.evidence, r.reads) == search.expected(data, 255, mode, feature),
                           f"search evidence drift for {(n, hit, mode, feature)}")
                    if mode == 3 or (mode == 2 and not feature):
                        ensure(not r.reads and not r.evidence, "refusal touched the input")
                    else:
                        ensure(r.index == hit and all(p+w <= n for p, w in r.reads), "missed first match or overread")
                        ensure(sum(w for _, w in r.reads) <= n + 32, "read bound exceeded")
    # The first pair misses. The final byte is in the scalar tail.
    r = machine.execute(machine.WORDS, bytes(32) + b"\x09", 9, 0, True)
    ensure(r.reads == ((0, 32), (32, 1)) and r.evidence == 6, "incorrect probe count or widened read")
    for i in (3, 5, 7, 14, 16, 19, 23, 28, 32):
        corrupt = list(machine.WORDS)
        corrupt[i] ^= 1
        with raises(ValueError):
            machine.execute(tuple(corrupt), b"", 0, 1, False)


def _records() -> None:
    runs = [(bytes(32), 7)]
    observations = bytes([1, 32, 1, 32, 1, 0, 0, 0, 0, 32, 6, 32, 1, 32, 6, 0, 0])
    search.compare(machine.WORDS, runs, observations)
    for i in (0, 1, 2, 5, 9, 10, 12, 14, 16):
        changed = bytearray(observations)
        changed[i] ^= 1
        with raises(ValueError):
            search.compare(machine.WORDS, runs, bytes(changed))


def _replay() -> None:
    source = (TOOLS.parent / search.SOURCE).read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        for data in (source.replace(b"Sequences.Search", b"Unrelated.Search", 1),
                     source.replace(b"item == key", b"item != key", 1),
                     source.replace(b"return i;", b"return keys.Length;", 1)):
            with raises(HoldFastError):
                search.project(compiled, data)
    shortened = list(machine.WORDS)
    shortened[13] -= 1 << 10
    with raises(RuntimeError) as error:
        search.proof(TOOLS.parent, tuple(shortened))
    ensure("SearchImage.v failed" in str(error.exception), "the stale load bound escaped kernel replay")
    missing = machine.DRIVER["hf_receive"]
    with raises(RuntimeError) as error:
        search.proof(TOOLS.parent, machine.WORDS, machine.DRIVER | {"hf_receive": missing[:1] + missing[2:]})
    ensure("SearchImage.v failed" in str(error.exception), "a missing completion barrier passed replay")
    if platform.machine() != "aarch64":
        search.proof(TOOLS.parent, machine.WORDS)
        with raises(ValueError):
            search.qualify(TOOLS.parent)
        return
    report = search.qualify(TOOLS.parent)
    ensure(report["accepted"] is True and report["rebuilt"] is True, "missing linked replay")
    proof = cast("dict[str, object]", report["proof"])
    ensure(proof["rocqchk_axioms"] == [], "unexpected assumptions")
    ensure({"SearchImage.dispatch", "SearchImage.staged", "SearchDevice.release", "SearchDevice.reuse",
            "SearchImage.submitted", "SearchImage.cancelled", "SearchImage.reclaimed", "SearchImage.reissued"}
           <= set(cast("list[str]", proof["theorems"])), "unbound image, grant or completion")
    audit = cast("dict[str, object]", report["audit"])
    ensure(audit["bytes"] == 144 and audit["verdict"] == "passed", "incomplete static check")
    replay = cast("dict[str, object]", report["replay"])
    ensure((replay["inputs"], replay["calls"], replay["asimd"]) == (3540, 28320, 7080),
           "dropped a search case or selector")


def _maps() -> None:
    sources = {name: (TOOLS / "toolchain" / name).read_bytes() for name in search._FILES}
    with tempfile.TemporaryDirectory(prefix="search-controls-") as tmp:
        image = search._build(Path(tmp) / "leaf", sources)
    assembly = sources["find_byte.S"]
    region = machine.locate(image, assembly)
    ensure(machine.driver(image) == machine.DRIVER, "wrong device functions")
    for name, words in machine.DRIVER.items():
        start, _, _ = machine.function(image, name)
        for index in range(len(words)):
            changed = bytearray(image)
            changed[start + 4 * index] ^= 1
            with raises(ValueError):
                machine.driver(bytes(changed))
    moved = assembly.replace(b"    mov x5, #0", b"    // optional comment\nmov x5, #0")
    ensure(machine.locate(image, moved).lines[0] == region.lines[0] + 1, "comment counted as an instruction")
    with raises(ValueError):
        machine.locate(image, assembly.replace(b"b.lo .Lscalar", b"b.ls .Lscalar"))
    for stale in (replace(region, offset=region.offset+4), replace(region, size=region.size-4),
                  replace(region, lines=region.lines[::-1])):
        with raises(ValueError):
            machine.audit(image, assembly, stale)
    with raises(ValueError):
        machine.audit(image, assembly + b"\n", region)


def cases() -> list[Case]:
    checks = [
        Case("byte search keeps every scalar and vector read within the caller extent", _reads),
        Case("reject wrong feature, route, index or probe observations", _records),
        Case("relate the search proof to the surface declaration and replay supported routes",
             _replay, lane="toolchain"),
    ]
    if platform.machine() == "aarch64":
        checks.append(Case("refuse stale linked search offsets and source maps", _maps, lane="guest"))
    return checks
