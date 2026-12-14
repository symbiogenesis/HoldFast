# SPDX-License-Identifier: Apache-2.0
"""Compare the [observed internal program](PacketObserver.ml) with the [Clight proof](packet_clight.py)."""

import re
import subprocess
from pathlib import Path
from typing import cast

from toolchain import env, packet_bundle, packet_clight, packet_clight_observer
from toolchain.hashing import file_sha256, read_bounded, sha256_bytes

type Record = dict[str, object]


def _operands(sites: list[Record], dump: bytes) -> dict[str, str]:
    """Recover the operands in the order used by the generated Clight proof."""
    names: dict[str, str] = {}
    for role, site, expressions in zip(("index", "packet", "destination"), sites, packet_clight._EXPRESSIONS, strict=True):
        names[role] = cast("str", site["temporary"])
        spans = cast("dict[str, list[int]]", site["expression_spans"])
        for label, pattern in expressions.items():
            start, end = spans[label]
            match = re.fullmatch(pattern, dump[start:end].decode("ascii"))
            if match is None:
                raise ValueError(f"unexpected Clight spelling at {label}")
            for index in range(1, match.re.groups + 1):
                names[f"{label}_{index}"] = match[index]
    if len(set(names.values())) != 16:
        raise ValueError("expected 16 distinct packet operands")
    return names


def _expected(names: dict[str, str], temps: dict[str, Record], tag: int) -> list[str]:
    """Construct the exact annotated trees of the five expression theorems."""
    def atom(name: str, ty: str) -> str:
        return f"{name.removeprefix('$')}#{temps[name]['value_id']}:{ty}"

    def word(role: str) -> str:
        return atom(names[role], "u64")

    reader = temps[names["read_offset_1"]]["function_id"]
    checksum = temps[names["index"]]["function_id"]
    validator = temps[names["packet"]]["function_id"]
    pointers = [name for name, row in temps.items()
                if row["function_id"] == reader and row["type"] == "unsigned char *"]
    backing, = (name for name in pointers if cast("Record", temps[name]["operation"])["name"] == "move")
    address, = (name for name in pointers if cast("Record", temps[name]["operation"])["name"] == "advance")
    builtin = address.removeprefix("$").removesuffix("_result")
    span = f"*struct#{tag}"
    signature = f"u8(*u8,{span},u64)"
    read = f"holdfast_span_read#{reader}"
    loop = f"ComputePacketChecksum#{checksum}"
    check = f"PrepareAndValidatePacket#{validator} set"
    return [
        f"span {tag} cursor:u64 base:u64 length:u64 tag:i32 perm_read:i32 perm_write:i32",
        f"{read} signature {signature}",
        f"{read} builtin {builtin} {atom(backing, '*u8')} "
        f"mul:i64(cast:i64(add:u64({word('read_offset_1')},{word('read_offset_2')})),1:i64)",
        f"{loop} guard lt:i32({word('bound_1')},4:u64)",
        f"{loop} guard lt:i32({word('selected_1')},{word('selected_2')})",
        f"{loop} call {read} {signature} {atom(names['pointers_1'], '*u8')} {atom(names['pointers_2'], span)} "
        f"add:u64(4:u64,{word('index')})",
        f"{check} cast:u64({atom(names['widen_1'], 'u8')})",
        f"{check} gt:i32({word('limit_1')},4:u64)",
        f"{check} add:u64(4:u64,{word('packet')})",
        f"{check} gt:i32({word('packet_test_1')},{word('packet_test_2')})",
        f"{check} add:u64(4:u64,{word('destination')})",
        f"{check} gt:i32({word('destination_test_1')},{word('destination_test_2')})",
    ]


def _check(raw: bytes, names: dict[str, str], temps: dict[str, Record]) -> tuple[int, list[str]]:
    match = re.match(rb"span ([1-9][0-9]{0,18}) ", raw)
    if match is None or (tag := int(match[1])) >= 2**62:
        raise ValueError("invalid Clight span tag")
    lines = _expected(names, temps, tag)
    if raw != ("\n".join(lines) + "\n").encode("ascii"):
        raise ValueError("internal Clight nodes differ from the checked expressions")
    return tag, lines


def _controls(raw: bytes, names: dict[str, str], temps: dict[str, Record]) -> list[str]:
    """Change only the observation. Keep the printed dump and proof operands fixed."""
    refused = []
    for label, old, new in (
        ("signed_sum", b"add:u64(4:u64", b"add:i64(4:u64"),
        ("unsigned_displacement", b"mul:i64", b"mul:u64"),
        ("wrong_span_tag", b"*struct#", b"*struct#9"),
        ("narrow_comparison", b"gt:i32", b"gt:u8"),
    ):
        changed = raw.replace(old, new, 1)
        try:
            _check(changed, names, temps)
        except ValueError:
            refused.append(label)
        else:
            raise ValueError(f"Clight node control passed unexpectedly: {label}")
    return refused


def observe(work: Path, compiler: Path, observer: bytes, sites: list[Record], dump: bytes,
            temps: dict[str, Record], typed_record: Record) -> Record:
    """Run the private rebuild on exactly the preprocessing output of the unmodified compiler."""
    names = _operands(sites, dump)
    ids = [str(temps[name]["value_id"]) for name in names.values()]
    build = work / "observer"
    build.mkdir()
    executable, evidence = packet_clight_observer.build(build, compiler, observer)
    run = work / "observed"
    run.mkdir()
    (run / "packet-operands.txt").write_text(" ".join(ids) + "\n", encoding="ascii")
    source = run / "first_slice.i"
    source.write_bytes((work / "first_slice/first_slice.i").read_bytes())
    if file_sha256(source) != typed_record["preprocessed_sha256"]:
        raise ValueError("packet observer input differs from the Q39 record")
    command = [str(executable), env.typed_ccomp_flag(), "-dclight", "-S", source.name, "-o", "first_slice.s"]
    result = subprocess.run(command, cwd=run, env={"PATH": "/usr/bin:/bin", "LC_ALL": "C"},
                            timeout=120, capture_output=True, check=False)
    if result.returncode:
        raise ValueError(f"packet observer failed: {result.stderr[-1500:].decode(errors='replace')}")
    if (file_sha256(source) != typed_record["preprocessed_sha256"]
            or file_sha256(executable) != evidence["instrumented_compiler_sha256"]
            or file_sha256(packet_bundle.subject(run, "first_slice.light.c")) != sha256_bytes(dump)
            or file_sha256(packet_bundle.subject(run, "first_slice.s")) != typed_record["stripped_assembly_sha256"]):
        raise ValueError("observed compiler input, Clight or assembly differs from Q39")
    with packet_bundle.subject(run, "packet-nodes.txt").open("rb") as stream:
        raw = read_bounded(stream, 16384)
    tag, nodes = _check(raw, names, temps)
    return {
        "build": evidence, "span_tag": tag, "nodes": nodes, "nodes_sha256": sha256_bytes(raw),
        "operand_count": len(ids), "refused_observations": _controls(raw, names, temps),
    }
