# SPDX-License-Identifier: Apache-2.0
"""Check direct call destinations in the [host trials](../../docs/assurance/workflow-contract.md#reusing-a-compiled-caller)."""

import re
import subprocess
from pathlib import Path

from toolchain.hashing import file_sha256

_LABEL = re.compile(r"^\s*([0-9a-f]+) <([^>]+)>:$")
_RELOCATION = re.compile(r"^\s*([0-9a-f]+):\s+(R_\w+)\s+(\w+)(?:[+-]0x[0-9a-f]+)?$")
_CALL = re.compile(r"^\s*([0-9a-f]+):.*\b(?:bl|callq?)\s+([0-9a-f]+) <([^>]+)>$")
_DISPLACEMENT = {"R_AARCH64_CALL26": 0, "R_X86_64_PLT32": 1, "R_X86_64_PC32": 1}
COMPILE = ("-std=c11", "-O0", "-Wall", "-Wextra", "-Werror", "-fno-lto")


def execute(directory: Path, *command: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(command, cwd=directory, capture_output=True, text=True, check=False, timeout=60)


def output(directory: Path, *command: str) -> str:
    result = execute(directory, *command)
    if result.returncode:
        raise RuntimeError(f"{command[0]} failed ({result.returncode}): {result.stderr.strip()}")
    return result.stdout


def checked_calls(
    directory: Path, objdump: str, caller: Path, image: Path, symbols: frozenset[str],
    *, expected: dict[str, list[str]] | None = None,
) -> dict[str, list[int]]:
    """Match each ABI call's offset in its function and its destination after linking."""
    relocations: dict[str, list[tuple[int, str]]] = {}
    function = ""
    start = 0
    call_address: int | None = None
    for line in output(directory, objdump, "-dr", str(caller)).splitlines():
        if label := _LABEL.fullmatch(line):
            function = label[2]
            start = int(label[1], 16)
            call_address = None
        if call := _CALL.fullmatch(line):
            call_address = int(call[1], 16)
        if function and (relocation := _RELOCATION.fullmatch(line)) and relocation[3] in symbols:
            # An AArch64 branch relocates at its instruction. A direct x86 call relocates its displacement.
            if call_address is None or int(relocation[1], 16) - call_address != _DISPLACEMENT.get(relocation[2]):
                raise ValueError("ABI relocation does not belong to a direct call")
            relocations.setdefault(function, []).append((call_address - start, relocation[3]))
            call_address = None
    if {name for calls in relocations.values() for _, name in calls} != symbols:
        raise ValueError("the retained caller object does not reference the full trial ABI")
    if expected is not None and {fn: [name for _, name in calls] for fn, calls in relocations.items()} != expected:
        raise ValueError("object calls differ from the expected provider bindings")

    addresses: dict[str, int] = {}
    observed: dict[str, list[tuple[int, str]]] = {}
    targets: dict[str, list[int]] = {name: [] for name in sorted(symbols)}
    function = ""
    for line in output(directory, objdump, "-d", str(image)).splitlines():
        if label := _LABEL.fullmatch(line):
            function = label[2]
            start = int(label[1], 16)
            if function in symbols:
                if function in addresses:
                    raise ValueError(f"ambiguous linked destination for {function}")
                addresses[function] = start
        if function in relocations and (call := _CALL.fullmatch(line)) and call[3] in targets:
            observed.setdefault(function, []).append((int(call[1], 16) - start, call[3]))
            targets[call[3]].append(int(call[2], 16))
    if observed != relocations:
        raise ValueError("linked caller destinations differ from the retained object relocations")
    for name, sites in targets.items():
        if any(address != addresses.get(name) for address in sites):
            raise ValueError(f"linked caller destinations differ from the trial ABI for {name}")
    return targets


def check_image_pin(image: Path, expected: str) -> None:
    if file_sha256(image) != expected:
        raise ValueError("linked image differs from the receipt subject")
