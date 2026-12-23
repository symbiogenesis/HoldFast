# SPDX-License-Identifier: Apache-2.0
"""Replay an [independent caller](../../docs/language/first-release.md#composing-sort-and-lookup) on both layouts."""

import shutil
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_settings_lookup import _workspace
from toolchain import packages, stable_lookup
from toolchain.ast import HoldFastError

_SORT = Path("settings/v2/PairedSort.hf")
_LOOKUP = Path("settings/v2/Lookup.hf")
_CLIENT = Path("settings-caller/v1/Resolve.hf")


def _client(directory: str) -> Path:
    workspace = _workspace(directory)
    shutil.copytree(TOOLS.parent / "examples/math-packages/settings-caller", workspace / "settings-caller")
    return workspace


def _composition() -> None:
    evidence = stable_lookup.qualify(TOOLS.parent)
    ensure(evidence["endpoint"] == "source-verified" and not evidence["kernel_assumptions"],
           "unexpected trust at the source endpoint")
    ensure(evidence["theorems_per_binding"] == [
        "lookup_cut_status", "lookup_cut_hit", "lookup_cut_miss", "lookup_cut_refusal",
        "lookup_cut_example", "lookup_cut_readable",
    ], "missing public lookup proof")


def _controls() -> None:
    with tempfile.TemporaryDirectory() as directory:
        workspace = _client(directory)
        lock = Path(directory) / "test.lock"

        def check() -> None:
            packages.lock_package(TOOLS.parent, workspace, "settings-caller", "v1", lock)
            packages.checked_modules(TOOLS.parent, workspace, lock, linked_proofs=True)

        def refuse(path: Path, target: bytes) -> None:
            with raises(HoldFastError) as refused:
                check()
            error = refused.exception
            lines = path.read_bytes().splitlines()
            ensure(error.kind == "type" and target in lines[error.line - 1],
                   f"expected refusal at {target!r}, got {error.line}: {error.message}")

        client = workspace / _CLIENT
        source = client.read_bytes()
        call = b"return Lookup.Locate"
        client.write_bytes(source.replace(b"if (accepted)", b"if (!accepted)"))
        refuse(client, call)
        for field in (b"keys", b"values"):
            updated = source.replace(b"    requires keys.Disjoint(values)",
                                     b"    requires keys.Disjoint(values)\n    requires 0usize < " + field + b".Length")
            client.write_bytes(updated.replace(call, field + b"[0usize] = 7u8;\n        " + call))
            if field == b"keys":
                refuse(client, call)
            else:
                check()
        client.write_bytes(source)
        lookup = workspace / _LOOKUP
        original = lookup.read_bytes()
        start = original.index(b"    ensures result ==")
        stop = original.index(b"    ensures result ==> Span.StablePairs")
        written = original[:start] + b"    requires 0usize < values.Length\n" + original[stop:]
        lookup.write_bytes(written.replace(
            b"return PairedSort.Sort(ref keys, ref values);",
            b"let ok = PairedSort.Sort(ref keys, ref values);\n    values[0usize] = 7u8;\n    return ok;",
        ))
        refuse(lookup, b"Span.StablePairs")
        lookup.write_bytes(original)
        sort = workspace / _SORT
        model = sort.read_bytes()
        changed = model.replace(b"keyPair[0usize] >", b"keyPair[0usize] >=")
        ensure(model != changed, "missing tie comparison")
        sort.write_bytes(changed)
        refuse(sort, b"Span.StablePairs")
        sort.write_bytes(model)

        for path, clause, target in (
            (_SORT, b"Span.StablePairs", b"Span.StablePairs"),
            (Path("sequences/v1/Search.hf"), b"i < result => keys[i] < key", b"i < result => keys[i] < query"),
        ):
            provider = workspace / path
            content = provider.read_bytes()
            ensure(content.count(clause) == 1, "ambiguous weakened contract")
            provider.write_bytes(b"".join(line for line in content.splitlines(keepends=True) if clause not in line))
            refuse(lookup, target)
            provider.write_bytes(content)


def cases() -> list[Case]:
    return [
        Case("stability and order invalidation", _controls, lane="toolchain"),
        Case("stable first payload through both opaque providers", _composition, lane="toolchain"),
    ]
