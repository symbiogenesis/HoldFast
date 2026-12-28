# SPDX-License-Identifier: Apache-2.0
"""Bind complete [schema 2 exports](native_stage0_ir.py) to the [Rocq reader](../rocq/native_stage0_export.v#load)."""

from typing import Any

from toolchain.jsonutil import canonical_bytes


def _literal(text: str) -> str:
    if not text.isascii() or not text.isprintable():
        raise ValueError("expected printable Stage 0 ASCII")
    return '"' + text.replace('"', '""') + '"'


def module(ir: dict[str, Any], label: str, entries: dict[str, str], capacity: str) -> tuple[str, str]:
    """Embed bytes without tokenizing. The theorem compares the ordered function list."""
    data = canonical_bytes(ir).decode("ascii")
    chunks = ";\n".join(_literal(data[i:i + 256]) for i in range(0, len(data), 256))
    definition = f'Definition {label}_json := String.concat "" [\n{chunks}].'
    identity = " ".join(_literal(ir[key]) for key in ("module", "source_path", "source_sha256"))
    names = [row["name"] for row in ir["functions"]]
    if len(names) != len(entries) or set(names) != entries.keys():
        raise ValueError(f"unexpected {label} function inventory")
    expected = ";\n    ".join(f"({_literal(name)}, {entries[name]})" for name in names)
    return definition, f"  StageExport.load {label}_json {identity} {capacity} = Some [\n    {expected}]"
