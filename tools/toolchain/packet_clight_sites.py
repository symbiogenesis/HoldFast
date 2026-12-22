# SPDX-License-Identifier: Apache-2.0
"""Check the Q39 typed operation records against the [packet replay](packet_clight.py)."""

import json
import re
from pathlib import Path
from typing import Final, NamedTuple, cast

from toolchain import compiler_diff, env, packet_bundle
from toolchain.hashing import read_bounded, sha256_bytes
from toolchain.jsonutil import canonical_bytes, exceeds_nesting, unique_object

type Record = dict[str, object]

_LIMIT: Final = 1024 * 1024


def _signature(operation: Record, parameters: list[str], result: list[str], effect: str) -> bytes:
    return canonical_bytes({
        "operation": operation, "parameter_kinds": parameters, "result_kind": result,
        "parameter_handle_ids": [[] for _ in parameters], "result_handle_id": [], "ordered_effects": [effect],
    })


class Instruction(NamedTuple):
    """Each supported signature selects an instruction and its applicable Clight laws."""

    assembly: str
    primitive: str | None = None
    rejection: str | None = None


# Format arguments are the input registers followed by the result.
_INSTRUCTIONS: Final = {
    _signature({"name": "move", "payload_kind": "I32"}, ["I32"], ["I32"], "pure"):
        Instruction("\tmv\tx{1}, x{0}\n", "Move32"),
    _signature({"name": "move", "payload_kind": "I64"}, ["I64"], ["I64"], "pure"):
        Instruction("\tmv\tx{1}, x{0}\n", "Move64"),
    _signature({"name": "move", "payload_kind": "Cap"}, ["Cap"], ["Cap"], "pure"):
        Instruction("\tcmove c{1}, c{0}\n", "MoveCap", "CopyPtr"),
    _signature({"name": "address"}, ["Cap"], ["Cap"], "pure"):
        Instruction("\tcmove c{1}, c{0}\n", rejection="FieldAddr"),
    _signature({"name": "advance"}, ["Cap", "I64"], ["Cap"], "pure"):
        Instruction("\tcincoffset c{2}, c{0}, x{1}\n", "Advance", "Shift"),
    _signature({"name": "load", "payload_kind": "I32", "width": 1, "extension": "unsigned"},
               ["Cap"], ["I32"], "memory_read"): Instruction("\tlbu x{1}, 0(c{0})\n", "Load8"),
    _signature({"name": "load", "payload_kind": "I32", "width": 4, "extension": "none"},
               ["Cap"], ["I32"], "memory_read"): Instruction("\tlw x{1}, 0(c{0})\n"),
    _signature({"name": "load", "payload_kind": "I64", "width": 8, "extension": "none"},
               ["Cap"], ["I64"], "memory_read"): Instruction("\tld x{1}, 0(c{0})\n", "Load64", "ReadLong"),
    _signature({"name": "store", "payload_kind": "I32", "width": 1},
               ["Cap", "I32"], [], "memory_write"): Instruction("\tsb x{1}, 0(c{0})\n", "Store8"),
    _signature({"name": "store", "payload_kind": "I32", "width": 4},
               ["Cap", "I32"], [], "memory_write"): Instruction("\tsw x{1}, 0(c{0})\n", rejection="WriteInt"),
    _signature({"name": "store", "payload_kind": "I64", "width": 8},
               ["Cap", "I64"], [], "memory_write"): Instruction("\tsd x{1}, 0(c{0})\n", rejection="WriteLong"),
}


def _read(directory: Path, name: str) -> bytes:
    with packet_bundle.subject(directory, name).open("rb") as stream:
        raw = read_bounded(stream, _LIMIT)
    if len(raw) > _LIMIT:
        raise ValueError(f"oversized packet Clight output {name}")
    return raw


def _manifest(directory: Path, name: str, expected: Record, fields: set[str]) -> tuple[Record, str]:
    raw = _read(directory, name)
    if exceeds_nesting(raw, 16):
        raise ValueError(f"excessive nesting in {name}")
    data = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    if (not isinstance(data, dict) or data.keys() != expected.keys() | fields
            or any(data[key] != value for key, value in expected.items())):
        raise ValueError(f"packet Clight {name} differs from the requested compilation")
    return cast("Record", data), sha256_bytes(raw)


def _rows(value: object) -> list[Record]:
    if not isinstance(value, list) or not value or not all(isinstance(row, dict) for row in value):
        raise ValueError("expected a nonempty typed packet table")
    return cast("list[Record]", value)


def instruction(operation: Record) -> Instruction:
    signature = {k: v for k, v in operation.items() if k not in {"function_id", "operation_id", "label", "token"}}
    pattern = _INSTRUCTIONS.get(canonical_bytes(signature))
    if pattern is None:
        raise ValueError(f"unsupported typed packet signature for {operation.get('token')}")
    return pattern


def _instruction(operation: Record, site: Record) -> str:
    pattern = instruction(operation)
    args, result = site.get("argument_registers"), site.get("result_register")
    if (not isinstance(args, list) or not isinstance(result, list)
            or len(args) != len(cast("list[str]", operation["parameter_kinds"]))
            or len(result) != len(cast("list[str]", operation["result_kind"]))
            or any(type(register) is not int or not 1 <= register <= 31 for register in args + result)
            or canonical_bytes(site) != canonical_bytes({**operation, "argument_registers": args, "result_register": result})):
        raise ValueError("typed packet site has a different operation, signature or registers")
    return pattern.assembly.format(*args, *result)


def _builtin_owners(dump: bytes) -> dict[str, str]:
    """Match calls by token because the printer can put a loop step before its body."""
    text = dump.decode("ascii")
    owners: dict[str, str] = {}
    for function in re.finditer(r"(?ms)^[\w ]+\b(\w+)\([^;{}]*\)\n\{(.*?)^\}", text):
        for token in re.findall(r'builtin builtin\s+"([^"]+)"\s*\(', function[2]):
            if token in owners:
                raise ValueError(f"repeated Clight builtin {token}")
            owners[token] = function[1]
    if len(owners) != text.count("builtin builtin"):
        raise ValueError("incomplete Clight builtin inventory")
    return owners


def _strip_labels(assembly: str, dump: bytes, functions: list[Record], operations: list[Record], sites: list[Record]) -> bytes:
    owners = _builtin_owners(dump)
    lines = assembly.splitlines(keepends=True)
    positions: list[tuple[int, str]] = []
    name = ""
    for index, line in enumerate(lines):
        if line.startswith("__vos_typed_"):
            positions.append((index, name))
        elif line.endswith(":\n") and not line.startswith("."):
            name = line[:-2]
    next_id: dict[int, int] = {}
    definitions: dict[int, object] = {}
    declarations: dict[int, bytes] = {}
    for function in functions:
        number, defined = function.get("function_id"), function.get("defined")
        if (type(number) is not int or number <= 0 or type(defined) is not int or defined not in (0, 1)
                or number in next_id):
            raise ValueError("invalid or repeated packet function definition")
        # Q39 repeats identical external declarations. Only definitions can own operations.
        record = canonical_bytes(function)
        if declarations.setdefault(number, record) != record:
            raise ValueError("conflicting packet function declarations")
        if defined:
            next_id[number] = 1
            definitions[number] = function.get("name")
    for operation, site, (index, name) in zip(operations, sites, positions, strict=True):
        owner, number = operation.get("function_id"), operation.get("operation_id")
        if type(owner) is not int or type(number) is not int or number <= 0 or next_id.get(owner) != number:
            raise ValueError("typed packet operation is missing, repeated or outside a defined function")
        next_id[owner] += 1
        token = f"__vos_typed_{owner}_{number}"
        label = f"{token}_site"
        if (owners.pop(token, None) != name or definitions[owner] != name
                or operation.get("token") != token or operation.get("label") != label
                or lines[index] != f"{label}:\n" or index + 1 >= len(lines)
                or lines[index + 1] != _instruction(operation, site)):
            raise ValueError(f"typed packet label or instruction differs for {token}")
        lines[index] = ""
    if owners:
        raise ValueError("typed packet records omit Clight builtins")
    return "".join(lines).encode()


def replay(work: Path, compiler: Path, compiler_sha256: str, preprocessed_sha256: str,
           dump: bytes, assembly_sha256: str) -> tuple[Record, Record]:
    """Observe the typed packet sites in a fresh compilation of the verified preprocessed bytes."""
    directory = work / "recorded"
    directory.mkdir()
    command = [str(compiler), env.typed_ccomp_flag(), "-dclight", "-fverifiedos-typed-record", "typed"]
    result = compiler_diff.compile_c(command, work / "first_slice/first_slice.i", directory)
    argv = [*command, "-S", "first_slice.i", "-o", "first_slice.s"]
    if result.stream is None or result.exit_code:
        raise ValueError(f"typed packet compilation failed: {result.output}")
    if (result.argv != tuple(argv) or result.preprocessed.source_sha256 != preprocessed_sha256
            or result.preprocessed.sha256 != preprocessed_sha256 or _read(directory, "first_slice.light.c") != dump
            or sha256_bytes(result.stream.encode()) != result.stream_sha256):
        raise ValueError("typed packet compilation differs from the verified command, input, Clight or assembly")
    context = {"source_profile": "verifiedos-scalar-source-v1", "source_sha256": preprocessed_sha256,
               "compiler_sha256": compiler_sha256}
    source, source_sha = _manifest(directory, "typed.source.json", {
        "schema": "verifiedos-typed-source-manifest-v1", "context": context, "argv": argv,
    }, {"functions", "operations"})
    symbolic, sites_sha = _manifest(directory, "typed.sites.json", {
        "schema": "verifiedos-typed-symbolic-sites-v1", "context": context, "source_manifest_sha256": source_sha,
    }, {"sites"})
    functions, operations, sites = _rows(source["functions"]), _rows(source["operations"]), _rows(symbolic["sites"])
    stripped = _strip_labels(result.stream, dump, functions, operations, sites)
    if sha256_bytes(stripped) != assembly_sha256:
        raise ValueError("removing typed packet labels did not recover the retained assembly")
    return source, {
        "source_manifest_sha256": source_sha, "symbolic_sites_sha256": sites_sha,
        "preprocessed_sha256": preprocessed_sha256, "recorded_assembly_sha256": result.stream_sha256,
        "stripped_assembly_sha256": assembly_sha256, "function_count": sum(row["defined"] == 1 for row in functions),
        "operation_count": len(operations), "matched_instruction_count": len(sites),
    }
