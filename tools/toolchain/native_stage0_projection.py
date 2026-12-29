# SPDX-License-Identifier: Apache-2.0
"""Bind complete [schema 2 exports](native_stage0_ir.py) to the [Rocq reader](../rocq/native_stage0_export.v#load)."""

from typing import Any

from toolchain.jsonutil import canonical_bytes


def _literal(text: str) -> str:
    if not text.isascii() or not text.isprintable():
        raise ValueError("expected printable Stage 0 ASCII")
    return '"' + text.replace('"', '""') + '"'


def embed(ir: dict[str, Any], label: str) -> str:
    data = canonical_bytes(ir).decode("ascii")
    chunks = ";\n".join(_literal(data[i:i + 256]) for i in range(0, len(data), 256))
    return f'Definition {label}_json := String.concat "" [\n{chunks}].'


def erasure(source: dict[str, Any], *, after: str = "client_json") -> str:
    """Reconstruct the marker inventory from source spans, independently of the IR statements."""
    sites = []
    counters: dict[str, int] = {}
    for row in source["erased_proof_sites"]:
        fn, kind = row["declaration"], row["kind"]
        start, stop = row["span"]
        counters[fn] = counters.get(fn, 0) + 1
        site = f"{source['module']}.{fn}@{start}:{stop}#ghost_{kind}:g{counters[fn]}"
        sites.append(f'Object [("ghost_kind", Text {_literal(kind)}); ("op", Text "proof_ghost"); '
                     f'("rule_family", Text "sequence"); ("site_id", Text {_literal(site)}); '
                     f'("span", Array [Number {start}; Number {stop}])]')
    if len(sites) != source["proof_erasure"]["ghost_nodes_removed"]:
        raise ValueError("Stage 0 erasure count disagrees with the source-site inventory")
    before = embed(source["pre_erasure_ir"], "annotated")
    return f"""{before}
Import StageJSON.
Theorem client_erasure :
  StageErasure.matches annotated_json {after} [{'; '.join(sites)}].
Proof. vm_compute. reflexivity. Qed.
"""


def identity(ir: dict[str, Any]) -> str:
    return " ".join(_literal(ir[key]) for key in ("module", "source_path", "source_sha256"))


def rows(ir: dict[str, Any], label: str, entries: dict[str, str]) -> str:
    names = [row["name"] for row in ir["functions"]]
    if len(names) != len(entries) or set(names) != entries.keys():
        raise ValueError(f"unexpected {label} function inventory")
    expected = ";\n    ".join(f"({_literal(name)}, {entries[name]})" for name in names)
    return f"[\n    {expected}]"


def module(ir: dict[str, Any], label: str, entries: dict[str, str], capacity: str) -> tuple[str, str]:
    """Embed bytes without tokenizing. The theorem compares the ordered function list."""
    definition = embed(ir, label)
    expected = rows(ir, label, entries)
    return definition, f"  StageExport.load {label}_json {identity(ir)} {capacity} = Some {expected}"
