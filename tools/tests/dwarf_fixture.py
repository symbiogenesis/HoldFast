# SPDX-License-Identifier: Apache-2.0
"""Independent ELF64 edits for packet and synchronous DWARF refusal controls."""

import hashlib
import json
import struct
from collections.abc import Callable
from pathlib import Path

from cheriasm import image
from tests.harness import ensure, raises


def refusal(action: Callable[[], object], expected_fragment: str) -> None:
    with raises(ValueError) as caught:
        action()
    ensure(
        expected_fragment in str(caught.exception),
        f"expected refusal containing {expected_fragment!r}, got {caught.exception!r}",
    )


def rewrite_elf_section(
    elf_bytes: bytes, section_name: str, new_data: bytes, *, new_flags: int | None = None,
) -> bytes:
    """Edit one ELF64 section without using the verifier's reader."""
    e_shoff = struct.unpack_from("<Q", elf_bytes, 40)[0]
    e_shnum, e_shstrndx = struct.unpack_from("<HH", elf_bytes, 60)
    _, _, _, _, str_off, str_size, *_ = struct.unpack_from(
        "<IIQQQQIIQQ", elf_bytes, e_shoff + e_shstrndx * image.SHDR_SIZE
    )
    shstrtab = elf_bytes[str_off:str_off + str_size]
    for idx in range(e_shnum):
        hdr_off = e_shoff + idx * image.SHDR_SIZE
        sh_name, _, _, _, offset, size, *_ = struct.unpack_from("<IIQQQQIIQQ", elf_bytes, hdr_off)
        end = shstrtab.index(b"\0", sh_name)
        if shstrtab[sh_name:end].decode("ascii") != section_name:
            continue
        out = bytearray(elf_bytes)
        if len(new_data) > size:
            offset = len(out)
            struct.pack_into("<Q", out, hdr_off + 24, offset)
        out[offset:offset + len(new_data)] = new_data
        struct.pack_into("<Q", out, hdr_off + 32, len(new_data))
        if new_flags is not None:
            struct.pack_into("<Q", out, hdr_off + 8, new_flags)
        return bytes(out)
    raise AssertionError(f"missing ELF section {section_name!r}")


def rebind_manifest_sidecar(manifest_path: Path, sidecar_path: Path, sidecar_bytes: bytes) -> None:
    """Update the digest with mutated sidecar bytes to reach the DWARF parser."""
    sidecar_path.write_bytes(sidecar_bytes)
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    manifest["sidecar"]["size"] = len(sidecar_bytes)
    manifest["sidecar"]["sha256"] = hashlib.sha256(sidecar_bytes).hexdigest()
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
