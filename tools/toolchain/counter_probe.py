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
_CHARGE: Final = b"""typedef unsigned long word;
word charge(word *count, word amount, volatile word *receipt,
            word cell, word generation, word index, word key, word event) {
    word old = __atomic_fetch_add(count, amount, __ATOMIC_RELAXED);
    receipt[7] = old;
    receipt[6] = amount;
    receipt[5] = event;
    receipt[4] = key;
    receipt[3] = index;
    receipt[2] = generation;
    receipt[1] = cell;
    receipt[0] = 1;
    return old;
}
"""
_CHARGE_BYTES: Final = bytes.fromhex(
    "2f35b500 233ca602 2338b602 93051000 23341603 23300603 233cf600 2338e600 2334d600 2330b600 67800000"
)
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
_INSTRUCTION_LAWS: Final = ("decoded", "addresses_fit", "executed", "bound_to_charge")
_CHECKPOINT_LAWS: Final = (
    "sticky", "masked_run", "every_boundary", "cancellation_race", "live_last", "all_arrivals", "marker_controls",
)
_INTERFERENCE_LAWS: Final = (
    "peer_agreement", "simulate", "dispatched", "prefix", "visible", "concurrent_return",
    "all_cuts", "all_refusals", "held_device",
)
_OBSERVATION_LAWS: Final = (
    "start_pair", "paired_steps", "paired_run", "paired_collection", "public_trace", "adaptive",
    "private_reads", "public_controls", "different_public_input",
)
_INVENTORY_LAWS: Final = (
    "exact_coverage", "physical_access", "mapped_write", "mapped_atomic", "scatter",
    "projected", "translated_refusals", "scattered_bytes",
)
_DMA_LAWS: Final = (
    "submitted", "paired", "withheld", "confirmed", "history", "from_instructions", "cancellation_and_reuse",
)


def _function(obj: bytes, name: str) -> bytes:
    """Require a complete function with no code relocations or extra executable bytes."""
    elf = ELFFile(BytesIO(obj))
    if elf.elfclass != 64 or not elf.little_endian or elf["e_machine"] != "EM_RISCV" or elf["e_type"] != "ET_REL":
        raise ValueError("expected a little-endian RISC-V 64 relocatable")
    tables = [section for section in elf.iter_sections() if isinstance(section, SymbolTableSection)]
    code = [(i, s) for i, s in enumerate(elf.iter_sections()) if s["sh_flags"] & SH_FLAGS.SHF_EXECINSTR]
    if len(tables) != 1 or len(code) != 1:
        raise ValueError("expected one symbol table and one executable section")
    index, section = code[0]
    symbols = tables[0].get_symbol_by_name(name)
    if (
        symbols is None or len(symbols) != 1 or symbols[0]["st_info"]["type"] != "STT_FUNC"
        or symbols[0]["st_shndx"] != index or symbols[0]["st_value"] != 0 or symbols[0]["st_size"] != section["sh_size"]
        or section["sh_type"] != "SHT_PROGBITS"
        or any(s["sh_type"] in ("SHT_RELA", "SHT_REL") and s["sh_info"] == index for s in elf.iter_sections())
    ):
        raise ValueError(f"expected a single {name} function with no code relocation")
    code_bytes = section.data()
    if len(code_bytes) % 4 or code_bytes[-4:] != bytes.fromhex("67800000"):
        raise ValueError(f"{name} must end with a direct return")
    return code_bytes


def _compile(clang: str, source: bytes, name: str) -> tuple[bytes, str]:
    with tempfile.TemporaryDirectory(prefix="holdfast-counter-") as directory:
        command = [clang, *_FLAGS, "-x", "c", "-c", "-", "-o", "counter.o"]
        subprocess.run(command, cwd=directory, input=source, check=True, capture_output=True, timeout=30)
        obj = (Path(directory) / "counter.o").read_bytes()
        return _function(obj, name), sha256_bytes(obj)


def _operation(clang: str, source: bytes) -> tuple[int, str]:
    code, digest = _compile(clang, source, "commit_add")
    if len(code) != 8:
        raise ValueError("expected a single atomic operation before the return")
    return int.from_bytes(code[:4], "little"), digest


def _words(code: bytes) -> list[int]:
    return [int.from_bytes(code[i:i + 4], "little") for i in range(0, len(code), 4)]


def _charge_probe(clang: str) -> tuple[dict[str, object], str]:
    code, digest = _compile(clang, _CHARGE, "charge")
    if code != _CHARGE_BYTES:
        raise ValueError(f"unexpected charge and receipt instructions: {code.hex()}")
    controls = {
        "wrong_old": _CHARGE.replace(b"[7] = old", b"[7] = amount"),
        "wrong_generation": _CHARGE.replace(b"[2] = generation", b"[2] = index"),
        "lost_key": _CHARGE.replace(b"[4] = key", b"[5] = key"),
        "early_live": _CHARGE.replace(b"[1] = cell;\n    receipt[0] = 1", b"[0] = 1;\n    receipt[1] = cell"),
        "second_commit": _CHARGE.replace(b"return old", b"return __atomic_fetch_add(count, amount, __ATOMIC_RELAXED)"),
        "missing_event": _CHARGE.replace(b"receipt[5] = event;", b""),
    }
    rejected: dict[str, list[int]] = {}
    for label, source in controls.items():
        changed, _ = _compile(clang, source, "charge")
        if code == changed:
            raise ValueError(f"charge control {label} left the compiled body unchanged")
        rejected[label] = _words(changed)
    words = _words(code)
    definitions = "\n".join(
        f"Definition {label} := [{'; '.join(map(str, values))}]." for label, values in rejected.items()
    )
    checks = [f"approved {label} = false" for label in rejected]
    checks.extend((
        "probe wrong_old = Some [1; 9; 7; 0; 2; 8; 2; 2]",
        "probe wrong_generation = Some [1; 9; 0; 0; 2; 8; 2; 0]",
        "probe lost_key = Some [1; 9; 7; 0; 0; 2; 2; 0]",
        "probe missing_event = Some [1; 9; 7; 0; 2; 0; 2; 0]",
        "probe early_live = probe compiled",
        "probe (firstn 9 early_live) = Some [1; 0; 7; 0; 2; 8; 2; 0]",
        "probe (firstn 9 compiled) = Some [0; 9; 7; 0; 2; 8; 2; 0]",
    ))
    statement = " /\\\n    ".join(checks)
    unit = f"""Require Import counter_instructions counter_checkpoint.
Import CounterInstructions CounterCheckpoint.
{definitions}
Definition compiled := [{'; '.join(map(str, words))}].
Theorem charge_body : approved compiled = true.
Proof. vm_compute. reflexivity. Qed.
Theorem charge_controls :
    {statement}.
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    return {
        "source_sha256": sha256_bytes(_CHARGE),
        "object_sha256": digest,
        "words": words,
        "controls": rejected,
    }, unit


def _probe(clang: str) -> tuple[dict[str, object], bytes]:
    word, digest = _operation(clang, _SOURCE)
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
        actual, _ = _operation(clang, source)
        if actual != expected or actual == word:
            raise ValueError(f"counter control {name} did not produce the distinguishing instruction")
        refused[name] = actual

    claims = [f"opcode = {word}"]
    claims.extend(f"execute d m {value} n = None" for value in refused.values())
    statement = " /\\\n    ".join(claims)
    charge, proof = _charge_probe(clang)
    unit = f"""From Stdlib Require Import NArith.NArith Lists.List.
Import ListNotations.
Require Import counter_word.
Import CounterWord.
Local Open Scope N_scope.
Theorem object_words d m n :
    {statement}.
Proof. repeat split; reflexivity. Qed.
{proof}"""
    return {
        "charge": charge,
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
        "counter_instructions", "counter_checkpoint", "counter_interference", "counter_observation",
        "counter_inventory", "arena_systems_trial", "publication_dma", "counter_dma",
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
    references.extend(f"CounterInstructions.{name}" for name in _INSTRUCTION_LAWS)
    references.extend(f"CounterCheckpoint.{name}" for name in _CHECKPOINT_LAWS)
    references.extend(f"CounterInterference.{name}" for name in _INTERFERENCE_LAWS)
    references.extend(f"CounterObservation.{name}" for name in _OBSERVATION_LAWS)
    references.extend(f"CounterInventory.{name}" for name in _INVENTORY_LAWS)
    references.extend(f"CounterDma.{name}" for name in _DMA_LAWS)
    imports = list(names[1:])
    probe = None
    if (clang := shutil.which("clang")) is not None:
        probe, unit = _probe(clang)
        units.append(("counter_object.v", unit))
        references.extend(("counter_object.object_words", "counter_object.charge_body", "counter_object.charge_controls"))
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
