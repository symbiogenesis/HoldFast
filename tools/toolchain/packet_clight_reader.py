# SPDX-License-Identifier: Apache-2.0
"""Check the complete [packet reader observation](PacketReader.ml) in the Q39 expression replay."""

from pathlib import Path
from typing import Final

from toolchain import packet_bundle, packet_clight_dump, packet_clight_nodes
from toolchain.hashing import read_bounded, sha256_bytes
from toolchain.jsonutil import canonical_bytes

type Record = dict[str, object]

# Signatures give result and argument types. The observer checks the actual
# EF_builtin signature against those types and the default calling convention.
NODES: Final = (
    "holdfast_span_read#50 compartment#48 u8 default",
    "parameters backing#43:*u8 s#48:*struct#1 idx#49:u64",
    "temporaries __vos_typed_50_7_result#206:u8 __vos_typed_50_6_result#205:*u8 "
    "__vos_typed_50_5_result#204:u64 __vos_typed_50_4_result#203:u64 __vos_typed_50_3_result#202:*u64 "
    "__vos_typed_50_2_result#201:*struct#1 __vos_typed_50_1_result#200:*u8",
    "builtin 200 __vos_typed_50_1 *u8(*u8) backing#43:*u8",
    "builtin 201 __vos_typed_50_2 *struct#1(*struct#1) s#48:*struct#1",
    "builtin 202 __vos_typed_50_3 *u64(*struct#1,i64) __vos_typed_50_2_result#201:*struct#1 0:i64",
    "builtin 203 __vos_typed_50_4 u64(*u64) __vos_typed_50_3_result#202:*u64",
    "builtin 204 __vos_typed_50_5 u64(u64) idx#49:u64",
    "builtin 205 __vos_typed_50_6 *u8(*u8,i64) __vos_typed_50_1_result#200:*u8 "
    "mul:i64(cast:i64(add:u64(__vos_typed_50_4_result#203:u64,__vos_typed_50_5_result#204:u64)),1:i64)",
    "builtin 206 __vos_typed_50_7 u8(*u8) __vos_typed_50_6_result#205:*u8",
    "return __vos_typed_50_7_result#206:u8",
    "body (((200,((((201,202),203),204),205)),206),return)",
)
_EXPECTED: Final = ("\n".join(NODES) + "\n").encode("ascii")


def _declarations(dump: bytes, manifest: Record, temps: dict[str, Record]) -> None:
    """Join the fixed helper to Q39's ordered parameter and temporary declarations."""
    # The [dump reader](packet_clight_dump.py#typed_temporaries) checks the
    # complete helper, including operation kinds, widths, effects and order.
    if canonical_bytes(packet_clight_dump.typed_temporaries(dump, manifest)) != canonical_bytes(temps):
        raise ValueError("packet reader temporary bindings differ from the typed manifest")
    function, = (row for row in packet_clight_dump._records(manifest, "functions")
                 if row.get("name") == "holdfast_span_read")
    identifiers = [row["value_id"] for row in packet_clight_dump._records(function, "values")]
    if (packet_clight_dump._identifier(function, "function_id") != 50
            or packet_clight_dump._identifier(function, "compartment_id") != 48
            or identifiers != [43, 48, 49, 206, 205, 204, 203, 202, 201, 200]):
        raise ValueError("packet reader declaration differs from the checked function")


def _check(raw: bytes) -> None:
    if raw != _EXPECTED:
        raise ValueError("internal packet reader differs from the checked function")


def _controls(raw: bytes) -> list[str]:
    """Mutate only internal nodes, holding the typed manifest and printed dump fixed."""
    refused = []
    for label, old, new in (
        ("sequence_tree", b"((201,202),203)", b"(201,(202,203))"),
        ("cursor_field", b"0:i64", b"8:i64"),
        ("index_move", b"u64(u64) idx#49", b"u64(u64) idx#48"),
        ("read_signature", b" u8(*u8)", b" i32(*u8)"),
        ("return_temporary", b"return __vos_typed_50_7_result#206", b"return __vos_typed_50_6_result#205"),
    ):
        try:
            _check(raw.replace(old, new, 1))
        except ValueError:
            refused.append(label)
        else:
            raise ValueError(f"packet reader control passed unexpectedly: {label}")
    return refused


def observe(work: Path, compiler: Path, observer: bytes, sites: list[Record], dump: bytes,
            temps: dict[str, Record], typed_record: Record, *, manifest: Record) -> Record:
    """Compare the reader and expression nodes from the same private compiler invocation."""
    _declarations(dump, manifest, temps)
    report = packet_clight_nodes.observe(work, compiler, observer, sites, dump, temps, typed_record)
    if report["span_tag"] != 1:
        raise ValueError("packet reader differs from the observed span type")
    with packet_bundle.subject(work / "observed", "packet-reader.txt").open("rb") as stream:
        raw = read_bounded(stream, len(_EXPECTED))
    _check(raw)
    report["reader"] = {
        "nodes": raw.decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(raw),
        "refused_observations": _controls(raw),
    }
    return report
