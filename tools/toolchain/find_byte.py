# SPDX-License-Identifier: Apache-2.0
"""Replay [bounded byte search](../../docs/language/systems-profile.md#bounded-byte-search)."""

import platform
import subprocess
import tempfile
from collections.abc import Iterator
from pathlib import Path

from toolchain import find_byte_image as machine
from toolchain import handler_source, parser, rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes

SOURCE = "examples/math-packages/sequences/v1/Search.hf"
_SHAPE = b"""module Sequences.Search;
public usize Find(in Span<byte> keys, byte key)
    ~> reads(keys)
    requires keys.CanRead
{
    foreach (in item, let i in keys)
    {
        if (item == key)
        {
            return i;
        }
    }
    return keys.Length;
}
"""
_FLAGS = ("-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-fno-pie", "-no-pie")
_FILES = ("find_byte.S", "find_byte_driver.c", "find_byte_mmio.S")
_LAWS = ("earliest", "lanes", "block_test", "scalar_run", "vector_run", "selection", "unavailable",
         "address", "masked_tail")


def project(compiled: parser.Build, source: bytes) -> dict[str, object]:
    tree = parser.parse_source(compiled, source, surface=True)["ast"]
    expected = parser.parse_source(compiled, _SHAPE, surface=True)["ast"]
    if not isinstance(tree, dict) or not isinstance(expected, dict):
        raise TypeError("expected a sequence search module")
    node = handler_source.node_at(source, tree, "declarations", 2)
    canonical = handler_source.node_at(_SHAPE, expected, "declarations", 0)
    handler_source.match_tree(source, tree | {"declarations": [node]},
                              expected | {"declarations": [canonical]}, tree, "first byte search")
    return {"source": SOURCE, "sha256": sha256_bytes(source), "span": node["span"],
            "parser": compiled.receipt["scope"]}


def cases() -> Iterator[tuple[bytes, int]]:
    # Every position around both block boundaries. Vary the key over the
    # whole byte domain, including signed-byte boundaries and zero.
    for n in (*range(67), 95, 96, 97, 127, 128, 129, 255):
        key = (17 * n) % 256
        absent = bytes([key ^ 255]) * n
        yield absent, key
        for i in range(n):
            yield absent[:i] + bytes([key]) + absent[i+1:], key
        if n > 1:
            yield bytes([key]) * n, key
    for key in range(256):
        yield bytes((i * 37 + key + 1) % 256 for i in range(33)) + bytes([key, key]), key


def expected(data: bytes, key: int, mode: int, feature: bool) -> tuple[int, int, tuple[tuple[int, int], ...]]:
    """Derive the entire access sequence from the first index, independent of the code."""
    if mode not in (0, 1, 2) or (mode == 2 and not feature):
        return 0, 0, ()
    vector = feature and mode != 1
    hit = data.find(bytes([key]))
    index = len(data) if hit == -1 else hit
    full = len(data) // 32
    blocks = min(full, index // 32 + 1) if vector else 0
    reads = [(32 * i, 32) for i in range(blocks)]
    start = 32 * (index // 32) if vector else 0
    reads.extend((i, 1) for i in range(start, min(index + 1, len(data))))
    return index, 4 * blocks + (2 if vector else 1), tuple(reads)


def compare(code: tuple[int, ...], runs: list[tuple[bytes, int]], observed: bytes) -> dict[str, object]:
    if len(observed) != 1 + 16 * len(runs) or observed[0] != 1:
        raise ValueError("full replay requires Linux HWCAP_ASIMD and all eight observations per input")
    counts = [0, 0, 0]
    loaded = instructions = 0
    examples: list[dict[str, object]] = []
    cursor = 1
    for data, key in runs:
        for feature in (False, True):
            for mode in range(4):
                step = machine.execute(code, data, key, mode, feature)
                actual = observed[cursor:cursor+2]
                cursor += 2
                if (actual != bytes((step.index, step.evidence))
                        or (step.index, step.evidence, step.reads) != expected(data, key, mode, feature)
                        or step.steps > 7 * len(data) + 26):
                    raise ValueError(f"search disagreement at length {len(data)}, key {key}, mode {mode}, feature {feature}")
                route = step.evidence % 4
                counts[route] += 1
                traffic = sum(w for _, w in step.reads)
                loaded += traffic
                instructions += step.steps
                if feature and mode <= 1 and len(data) in (0, 31, 32, 33) and key not in data[:-1]:
                    examples.append({
                        "length": len(data), "request": mode, "route": route, "result": step.index,
                        "probes": step.evidence // 4, "read_bytes": traffic, "steps": step.steps,
                    })
    return {
        "inputs": len(runs), "calls": sum(counts), "refused": counts[0], "scalar": counts[1],
        "asimd": counts[2], "native_sha256": sha256_bytes(observed), "examples": examples,
        "modeled_instructions": instructions, "modeled_read_bytes": loaded,
    }


def _build(directory: Path, sources: dict[str, bytes]) -> bytes:
    directory.mkdir()
    for name, data in sources.items():
        (directory / name).write_bytes(data)
    result = subprocess.run(["cc", *_FLAGS, *_FILES, "-o", "probe"], cwd=directory,
                            capture_output=True, timeout=45, check=False)
    if result.returncode:
        raise RuntimeError(result.stderr.decode(errors="replace"))
    return (directory / "probe").read_bytes()


def witness(code: tuple[int, ...], driver: dict[str, tuple[int, ...]]) -> bytes:
    words = "; ".join(f"0x{word:08x}" for word in code)
    leaves = []
    for name in machine.DRIVER:
        values = "; ".join(f"0x{word:08x}" for word in driver[name])
        leaves.extend((
            f"Definition {name} : list N := [{values}]%N.",
            f"Lemma {name}_linked : {name} = map SearchMMIO.encode SearchMMIO.{name.removeprefix('hf_')}.",
            "Proof. vm_compute. reflexivity. Qed.",
        ))
    block = "\n".join(leaves)
    return f"""(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List NArith.NArith.
Require Import find_byte find_byte_blocks find_byte_device find_byte_mmio.
Import ListNotations SearchBlocks.
Definition linked : list N := [{words}]%N.
Theorem body_matches : linked = body.
Proof. reflexivity. Qed.
Definition dispatch := fun m f k xs => simulation linked m f k xs body_matches.
Definition staged := fun m limit bank a s off al ready a' s' r z u f k =>
  SearchDevice.delivered linked m limit bank a s off al ready a' s' r z u f k body_matches.
{block}
Definition submitted := fun m limit bank a s off al ready a' s' r z u f k =>
  SearchMMIO.search linked hf_submit m limit bank a s off al ready a' s' r z u f k
    body_matches hf_submit_linked.
Definition cancelled := fun m a s r prefix tail =>
  SearchMMIO.until_drained hf_cancel hf_receive m a s r prefix tail hf_cancel_linked hf_receive_linked.
Definition reclaimed := fun m a s r prefix tail =>
  SearchMMIO.reclaimed hf_cancel hf_receive m a s r prefix tail hf_cancel_linked hf_receive_linked.
Definition reissued := fun m prior old a s off al ready a' s' r z u =>
  SearchMMIO.late hf_receive m prior old a s off al ready a' s' r z u hf_receive_linked.
""".encode("ascii")


def proof(root: Path, code: tuple[int, ...], driver: dict[str, tuple[int, ...]] | None = None) -> dict[str, object]:
    units = [(name, (root / "tools" / "rocq" / name).read_bytes())
             for name in ("mutation_cell_laws.v", "arena_systems_trial.v", "publication_dma.v",
                          "find_byte.v", "find_byte_blocks.v", "find_byte_device.v", "find_byte_mmio.v")]
    units.append(("SearchImage.v", witness(code, machine.DRIVER if driver is None else driver)))
    for name, source in units:
        text = source.decode("utf-8")
        solver_ledger.check_kernel_profile(text)
        if solver_ledger.ledger(text):
            raise ValueError(f"unexpected assumption in {name}")
    refs = [f"FindByte.{name}" for name in _LAWS]
    refs.extend(f"SearchBlocks.{name}" for name in (
        "scalar_loop", "vector_loop", "simulation", "encoded_limit", "changed_image",
    ))
    refs.extend(f"SearchDevice.{name}" for name in (
        "frame", "ordered", "delivered", "exact", "stale", "timeout", "release", "reuse", "controls",
    ))
    refs.extend(f"SearchMMIO.{name}" for name in (
        "issued", "search", "cancellation", "latched", "poll_exact", "through_match",
        "until_drained", "reclaimed", "late", "controls",
    ))
    refs.extend(("SearchImage.body_matches", "SearchImage.dispatch", "SearchImage.staged",
                 "SearchImage.submitted", "SearchImage.cancelled", "SearchImage.reclaimed", "SearchImage.reissued"))
    try:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            units, audit_imports=["find_byte", "find_byte_blocks", "find_byte_device", "find_byte_mmio", "SearchImage"],
            theorem_refs=refs,
            module_name="FindByte", prefix="holdfast-find-byte-",
        )
    except subprocess.CalledProcessError as exc:
        raise RuntimeError(f"byte search replay failed {exc.stderr or exc.stdout}") from exc
    if axioms:
        raise ValueError(f"unexpected search assumptions {axioms}")
    return {"theorems": refs, "rocqchk_axioms": axioms,
            "units": {name: sha256_bytes(data) for name, data in units}}


def qualify(root: Path) -> dict[str, object]:
    if platform.system() != "Linux" or platform.machine() != "aarch64":
        raise ValueError("this search image requires AArch64 Linux")
    tools = root / "tools" / "toolchain"
    with parser.cached_build(root) as compiled:
        authored = project(compiled, (root / SOURCE).read_bytes())
    sources = {name: (tools / name).read_bytes() for name in _FILES}
    assembly = sources["find_byte.S"]
    runs = list(cases())
    inputs = b"".join(bytes([len(data), key]) + data for data, key in runs)
    with tempfile.TemporaryDirectory(prefix="holdfast-search-") as tmp:
        directory = Path(tmp)
        image = _build(directory / "first", sources)
        if image != _build(directory / "rebuilt", sources):
            raise ValueError("the search executable did not reproduce")
        region = machine.locate(image, assembly)
        audit = machine.audit(image, assembly, region)
        if audit["verdict"] != "passed":
            raise ValueError(f"incomplete search audit {audit}")
        controls = machine.controls(image, assembly, region)
        driver = machine.driver(image)
        result = subprocess.run([str(directory / "first" / "probe")], input=inputs,
                                capture_output=True, timeout=60, check=False)
        if result.returncode:
            raise RuntimeError(f"register replay or guard-page search failed with status {result.returncode}")
        code = machine.words(image, region)
        replay = compare(code, runs, result.stdout)
    compiler = subprocess.run(["cc", "--version"], capture_output=True, text=True, check=True, timeout=15)
    return {
        "accepted": True, "scope": "AArch64 Linux AAPCS64 host, immutable ordinary memory",
        "source": authored, "proof": proof(root, code, driver), "audit": audit, "controls": controls,
        "device": {
            "scope": "ordinary host memory, modeled register effects and device ordering",
            "assembly_sha256": sha256_bytes(sources["find_byte_mmio.S"]),
            "functions": {name: {"words": words, "address": machine.function(image, name)[1]}
                          for name, words in driver.items()},
        },
        "replay": replay, "compiler": compiler.stdout.splitlines()[0], "flags": _FLAGS,
        "rebuilt": True, "inputs_sha256": sha256_bytes(inputs), "feature": "AT_HWCAP.HWCAP_ASIMD",
        "driver_sha256": sha256_bytes(sources["find_byte_driver.c"]),
        "harness_sha256": sha256_bytes((tools / "find_byte.py").read_bytes()),
        "decoder_sha256": sha256_bytes((tools / "find_byte_image.py").read_bytes()),
    }
