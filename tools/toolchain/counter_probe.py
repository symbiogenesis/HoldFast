# SPDX-License-Identifier: Apache-2.0
"""Check the [counter operation](../rocq/counter_word.v#commit_refines) against an RV64 object."""

from __future__ import annotations

import shutil
import subprocess
import tempfile
from io import BytesIO
from pathlib import Path
from typing import Final

from elftools.elf.constants import SH_FLAGS
from elftools.elf.elffile import ELFFile
from elftools.elf.sections import SymbolTableSection

from toolchain import rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes

_ROCQ: Final = Path(__file__).resolve().parents[1] / "rocq"
_FLAGS: Final = ("--target=riscv64-unknown-unknown-elf", "-march=rv64ia", "-mabi=lp64", "-O2", "-ffreestanding")
_SOURCE: Final = b"""unsigned long commit_add(unsigned long *p, unsigned long n) {
    return __atomic_fetch_add(p, n, __ATOMIC_RELAXED);
}
"""
_WORD_LAWS: Final = (
    "access_required", "put_exact", "exact_add", "commit_refines", "carries_across_seven_bytes", "rejects_bad_footprints",
)
_HISTORY_LAWS: Final = ("one_step", "history", "from_zero", "joined_reset", "no_revival", "interleaved", "refused_histories")
_PUBLICATION_LAWS: Final = (
    "visibility", "coherent", "represented", "through_reader", "reuse_iff", "reuse_exact", "shortened", "ordering_matters",
)
_SERVICE_LAWS: Final = (
    "delivered", "charged", "collected", "while_pending", "service", "combined_client", "refused_compositions",
)
_FOOTPRINT_LAWS: Final = ("regions", "alias_exclusion", "peer_execution", "isolated_store", "touching", "alias_controls")
_RECEIPT_LAWS: Final = (
    "same_words", "exact_record", "record_frame", "distinct", "installed", "record_bytes", "record_controls",
)
_PENDING_LAWS: Final = ("only_owner", "reserved", "survives", "pending_history", "protected")
_COLLECTION_LAWS: Final = (
    "take_exactly", "taken", "reset_after_take", "packet_to_collection", "joined_service", "collection_controls",
)


def _operation(obj: bytes) -> int:
    """Extract the one operation before the return in a locally produced object."""
    elf = ELFFile(BytesIO(obj))
    if elf.elfclass != 64 or not elf.little_endian or elf["e_machine"] != "EM_RISCV" or elf["e_type"] != "ET_REL":
        raise ValueError("expected a little-endian RISC-V 64 relocatable")
    tables = [section for section in elf.iter_sections() if isinstance(section, SymbolTableSection)]
    code = [(i, s) for i, s in enumerate(elf.iter_sections()) if s["sh_flags"] & SH_FLAGS.SHF_EXECINSTR]
    if len(tables) != 1 or len(code) != 1:
        raise ValueError("expected one symbol table and one executable section")
    index, section = code[0]
    symbols = tables[0].get_symbol_by_name("commit_add")
    if (
        symbols is None or len(symbols) != 1 or symbols[0]["st_info"]["type"] != "STT_FUNC"
        or symbols[0]["st_shndx"] != index or symbols[0]["st_value"] != 0 or symbols[0]["st_size"] != 8
        or section["sh_size"] != 8 or section["sh_type"] != "SHT_PROGBITS"
        or any(s["sh_type"] in ("SHT_RELA", "SHT_REL") and s["sh_info"] == index for s in elf.iter_sections())
    ):
        raise ValueError("expected an eight-byte commit_add function with no code relocation")
    code_bytes = section.data()
    if code_bytes[4:] != bytes.fromhex("67800000"):
        raise ValueError("commit_add must end with a direct return")
    return int.from_bytes(code_bytes[:4], "little")


def _compile(clang: str, source: bytes) -> tuple[int, str]:
    with tempfile.TemporaryDirectory(prefix="holdfast-counter-") as directory:
        command = [clang, *_FLAGS, "-x", "c", "-c", "-", "-o", "counter.o"]
        subprocess.run(command, cwd=directory, input=source, check=True, capture_output=True, timeout=30)
        obj = (Path(directory) / "counter.o").read_bytes()
        return _operation(obj), sha256_bytes(obj)


def _probe(clang: str) -> tuple[dict[str, object], bytes]:
    word, digest = _compile(clang, _SOURCE)
    if word != 0x00B5352F:
        raise ValueError(f"expected amoadd.d a0,a1,(a0), found {word:#010x}")
    controls = {
        "word_width": (_SOURCE.replace(b"long", b"int"), 0x00B5252F),
        "acquire": (_SOURCE.replace(b"RELAXED", b"ACQUIRE"), 0x04B5352F),
        "release": (_SOURCE.replace(b"RELAXED", b"RELEASE"), 0x02B5352F),
        "swap": (_SOURCE.replace(b"fetch_add", b"exchange_n"), 0x08B5352F),
    }
    refused: dict[str, int] = {}
    for name, (source, expected) in controls.items():
        actual, _ = _compile(clang, source)
        if actual != expected or actual == word:
            raise ValueError(f"counter control {name} did not produce the distinguishing instruction")
        refused[name] = actual

    claims = [f"opcode = {word}"]
    claims.extend(f"execute d m {value} n = None" for value in refused.values())
    statement = " /\\\n    ".join(claims)
    unit = f"""From Stdlib Require Import NArith.NArith.
Require Import counter_word.
Import CounterWord.
Local Open Scope N_scope.
Theorem object_words d m n :
    {statement}.
Proof. repeat split; reflexivity. Qed.
"""
    return {
        "source_sha256": sha256_bytes(_SOURCE),
        "object_sha256": digest,
        "compiler_sha256": sha256_bytes(Path(clang).read_bytes()),
        "flags": list(_FLAGS),
        "word": word,
        "controls": refused,
    }, unit.encode()


def qualify(*, replay_rocq: bool) -> dict[str, object]:
    """Replay the memory laws, binding available development object words in the same audit."""
    names = (
        "mutation_cell_laws", "counter_word", "counter_history", "publication_order", "counter_publication",
        "counter_footprint", "counter_receipt", "counter_pending", "counter_collection",
    )
    units = [(f"{name}.v", (_ROCQ / f"{name}.v").read_bytes()) for name in names]
    references = [f"CounterWord.{name}" for name in _WORD_LAWS]
    references.extend(f"CounterHistory.{name}" for name in _HISTORY_LAWS)
    references.extend(f"PublicationOrder.{name}" for name in _PUBLICATION_LAWS)
    references.extend(f"CounterPublication.{name}" for name in _SERVICE_LAWS)
    references.extend(f"CounterFootprint.{name}" for name in _FOOTPRINT_LAWS)
    references.extend(f"CounterReceipt.{name}" for name in _RECEIPT_LAWS)
    references.extend(f"CounterPending.{name}" for name in _PENDING_LAWS)
    references.extend(f"CounterCollection.{name}" for name in _COLLECTION_LAWS)
    imports = list(names[1:])
    probe = None
    if (clang := shutil.which("clang")) is not None:
        probe, unit = _probe(clang)
        units.append(("counter_object.v", unit))
        references.append("counter_object.object_words")
        imports.append("counter_object")
    for filename, data in units:
        solver_ledger.check_kernel_profile(data.decode())
        if solver_ledger.ledger(data.decode()):
            raise ValueError(f"counter replay forbids assumed laws in {filename}")
    if replay_rocq:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            units, audit_imports=imports, theorem_refs=references, module_name="CounterWord",
            audit_filename="AuditCounter.v", prefix="holdfast-counter-",
        )
        if axioms:
            raise ValueError(f"counter replay found unexpected axioms: {axioms}")
    return {"rocq_verified": replay_rocq, "theorems": references, "rv64_object": probe}
