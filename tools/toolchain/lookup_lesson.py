# SPDX-License-Identifier: Apache-2.0
"""Shared inputs for the [lookup exercise](../../examples/lookup/README.md) and its rehearsals."""

import shutil
from pathlib import Path
from typing import cast

import starter
from toolchain import packages

type Object = dict[str, object]
CALLER = "examples/library-clients/settings/Lookup.hf"
SORT = "stdlib/sequences/byte-sequences/PairedSort.hf"
SEARCH = "stdlib/sequences/byte-sequences/Search.hf"
NATIVE = "duplicate-and-miss"
PROOF = "lookup-proof"
CASES = (NATIVE, PROOF)
LOCK = starter.LOCK
EXPECTED_STDOUT = "First 8 at index 1. Missing 6 inserts at index 1. Bytes unchanged.\n"


def sources(root: Path) -> list[str]:
    """Select exactly the files needed by the caller and the lesson."""
    root = root.resolve()
    inputs = packages.resolve(root, "settings", "v1", {}).files
    return sorted([*starter.ASSETS, *(path.relative_to(root).as_posix() for path in inputs)])


def stage(root: Path, folder: Path) -> None:
    """Prepare the same project as the installer, before generating its local lock."""
    for name in sources(root):
        target = folder / starter.project_path(name)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / name, target)
    starter.create_workspace_roots(folder)


def cases(report: Object) -> list[Object]:
    """Retain every case field except per-run wall time when comparing replays."""
    return [{k: v for k, v in row.items() if k != "elapsed_ns"} for row in cast("list[Object]", report["cases"])]


def other_network(source: bytes) -> bytes:
    """Exchange the three-row comparison order, retaining the two-row path."""
    first = b"        CompareAdjacent(ref keys, ref payloads, 0usize);\n"
    last = first.replace(b"0usize", b"1usize")
    prefix, middle, suffix = source.split(first)
    if not middle.endswith(last) or middle.count(b"            return true;") != 1:
        raise ValueError("the reviewed three-comparison network changed")
    two_rows = middle.removesuffix(last).replace(
        b"            return true;", b"    " + first + b"            return true;",
    )
    return prefix + two_rows + last + first + last + suffix


def edits(workspace: Path) -> dict[str, bytes]:
    head, locate = (workspace / CALLER).read_bytes().split(b"public usize Locate(")
    sortedness = b"    requires (forall (usize i, usize j) when i <= j < keys.Length => keys[i] <= keys[j])\n"
    search = (workspace / SEARCH).read_bytes()
    prefix = b"    ensures (forall (usize i) when 0usize <= i < result => keys[i] < key)\n"
    if locate.count(sortedness) != 1 or search.count(prefix) != 1:
        raise ValueError("missing or ambiguous lookup edit")
    return {CALLER: head + b"public usize Locate(" + locate.replace(sortedness, b""),
            SORT: other_network((workspace / SORT).read_bytes()), SEARCH: search.replace(prefix, b"")}
