# SPDX-License-Identifier: Apache-2.0
"""Generate and replay bounded [ordered scans](../../docs/language/first-release.md#ordered-checksum-scan)."""

import platform
import statistics
import subprocess
import tempfile
from dataclasses import dataclass, replace
from io import BytesIO
from itertools import accumulate
from pathlib import Path

from elftools.elf.constants import SH_FLAGS
from elftools.elf.elffile import ELFFile

from toolchain import elaborate, host_link, parser, rocq_cache, solver_ledger, sync_lowering
from toolchain.hashing import sha256_bytes

# Freeze all four helper bodies and their contracts for this development workload.
SOURCE = "stdlib/sequences/checksum/StreamingChecksum.hf"
_SUBJECT = "a6a2591ae5fbaf6c0fa086d97171c628f3959c2a399bb072ff21c72094b43114"
_COMMON_FLAGS = ("-pthread", "-Wall", "-Wextra", "-Werror")
_FLAGS = ("-std=c11", *_COMMON_FLAGS)
_PEER_FLAGS = ("-std=c++17", *_COMMON_FLAGS)
_SIZE_FLAGS = ("-O2", "-DSIZE_PROBE", "-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections")
_ROUTES = {1: "forced scalar", 2: "automatic threaded", 3: "C++ striped",
           4: "packed scalar", 5: "packed threaded"}
type Ranges = tuple[tuple[int, int], ...]


@dataclass(frozen=True, slots=True)
class Schedule:
    widths: tuple[int, ...]
    chunks: Ranges
    workers: Ranges


def _ranges(widths: tuple[int, ...]) -> Ranges:
    return tuple(zip(accumulate(widths[:-1], initial=0), widths, strict=True)) if widths else ()


def schedule(widths: tuple[int, ...], lanes: int) -> Schedule:
    if (type(lanes) is not int or not 1 <= lanes <= 8 or len(widths) > 256
            or any(type(n) is not int or n < 0 for n in widths) or sum(widths) > 2**24):
        raise ValueError("scan exceeds the bounded input, descriptor or worker reservation")
    # Keep the requested number of workers even when some have no chunks.
    q, r = divmod(len(widths), lanes)
    return Schedule(widths, _ranges(widths), _ranges(tuple(q + (i < r) for i in range(lanes))))


def corpus(measure: bool) -> list[Schedule]:
    if measure:
        return [schedule((n // 32,) * 32 + (19,), lanes)
                for n in (4096, 65536, 1048576, 4194304) for lanes in (2, 4)]
    return [schedule(widths, lanes) for widths, lanes in (
        ((), 2), ((0, 0, 0), 4), ((1,), 1), ((0, 1, 0), 2),
        ((64, 64, 64, 64, 19), 2), ((0, 31, 32, 33, 0, 65, 0), 3),
        ((1, 0, 63, 0, 2, 5, 0, 31, 0, 1, 7), 8),
        (tuple(range(16, 32)), 2),
    )]


def _witness(plans: list[Schedule]) -> bytes:
    def spans(rows: Ranges) -> str:
        return "[" + ";".join(f"({start},{n})" for start, n in rows) + "]%N"

    lines = [
        "(* SPDX-License-Identifier: Apache-2.0 *)",
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import streaming_schedule.",
        "Import ListNotations StreamingSchedule.",
    ]
    reference = schedule((64, 64, 19), 2)
    controls = [
        replace(reference, chunks=(*reference.chunks[:-1], (128, 18))),
        replace(reference, workers=((0, 2), (1, 2))),
        replace(reference, chunks=((0, 63), (63, 65), (128, 19))),
    ]
    for i, p in enumerate(plans + controls):
        widths = "[" + ";".join(map(str, p.widths)) + "]%N"
        ids = "[" + ";".join(map(str, range(len(p.workers)))) + "]"
        verdict = "true" if i < len(plans) else "false"
        lines.extend((
            f"Definition p{i} := Plan {spans(p.chunks)} {spans(p.workers)} {ids} {ids}.",
            f"Theorem verdict{i} : accepts {sum(p.widths)}%N {widths} p{i} = {verdict}.",
            "Proof. vm_compute. reflexivity. Qed.",
        ))
    return ("\n".join(lines) + "\n").encode("ascii")


def proof(root: Path, plans: list[Schedule], gallina: str) -> dict[str, object]:
    units = [(name, (root / "tools" / "rocq" / name).read_bytes())
             for name in ("streaming_checksum.v", "streaming_schedule.v", "streaming_columns.v")]
    units.extend([("StreamingChecksum.v", gallina.encode("utf-8")), ("ScanTables.v", _witness(plans))])
    for name, data in units:
        text = data.decode("utf-8")
        if solver_ledger.ledger(text):
            raise ValueError(f"unexpected assumptions in {name}")
    refs = [f"StreamingSchedule.{law}" for law in (
        "ownership", "partition", "carry", "parallel", "barriers", "layout", "complete", "no_partial_result", "routes",
        "full_mask", "publication",
    )]
    refs.extend(f"ScanTables.verdict{i}" for i in range(len(plans) + 3))
    refs.extend(f"StreamingColumns.{law}" for law in (
        "columns", "period", "collapse", "loop", "equivalent", "retained", "all_workers", "short_tail",
    ))
    refs.extend(f"HoldFast_Sequences_StreamingChecksum.holdfast_{lemma}" for lemma in (
        "d1_Update", "d2_Summarize", "d2_Summarize_post_weight", "d4_Advance_ensures_0",
        "d6_Compose_post_weight", "d6_Compose_ensures_0", "d6_Compose_ensures_1",
    ))
    try:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            units, audit_imports=[Path(name).stem for name, _ in units], theorem_refs=refs,
            module_name="StreamingSchedule", prefix="holdfast-scan-",
        )
    except subprocess.CalledProcessError as exc:
        raise RuntimeError(f"schedule replay failed: {exc.stderr or exc.stdout}") from exc
    if axioms:
        raise ValueError(f"unexpected schedule assumptions {axioms}")
    return {"theorems": refs, "rocqchk_axioms": axioms,
            "units": {name: sha256_bytes(data) for name, data in units}}


def _tables(plans: list[Schedule]) -> str:
    def spans(rows: Ranges) -> str:
        return ", ".join(f"{{{start}, {n}}}" for start, n in rows) or "{0, 0}"

    lines = [
        f"enum {{ INPUT = {max(1, *(sum(p.widths) for p in plans))},",
        f"       PARTS = {max(1, *(len(p.widths) for p in plans))},",
        f"       LANES = {max(len(p.workers) for p in plans)} }};",
        "static const struct plan schedules[] = {",
    ]
    lines.extend(f"    {{{sum(p.widths)}, {len(p.widths)}, {len(p.workers)}, "
                 f"(const struct range[]){{{spans(p.chunks)}}}, (const struct range[]){{{spans(p.workers)}}}}},"
                 for p in plans)
    return "\n".join([*lines, "};"])


def _oracle(widths: tuple[int, ...], seed: int) -> bytes:
    # Work back from each chunk end. The generated helpers read forwards.
    pos = 0
    prefixes = bytearray()
    for n in widths:
        weight, offset = 1, 0
        for i in range(pos + n - 1, pos - 1, -1):
            offset = (offset + weight * ((37 * i + i // 5 + 11) & 255)) & 255
            weight = (31 * weight) & 255
        seed = (weight * seed + offset) & 255
        prefixes.append(seed)
        pos += n
    return bytes([*prefixes, seed])


def _compare(plans: list[Schedule], observed: bytes, *, peer: bool,
             timed_answers: list[bytes] | None = None) -> dict[str, object]:
    cursor = 0
    counts = [0] * (1 + max(_ROUTES))
    checked = 0
    for i, p in enumerate(plans):
        mask = (1 << len(p.workers)) - 1
        routes = (
            (1, 0, 0), (1, 0, 0), (0, 0, 0), (2, mask, mask), (1, 0, 0), (2, mask, mask),
            (0, mask >> 1, 0), (0, mask, mask >> 1),
            (4, 0, 0), (5, mask, mask), (0, 0, 0),
        )
        if peer:
            routes += ((3, 0, 0),)
        for seed in range(256 if timed_answers is None else 1):
            answer = _oracle(p.widths, seed) if timed_answers is None else timed_answers[i]
            # Each row has route, reduction and scan masks, prefixes and final state.
            for route, up, down in routes:
                expected = bytes((route, up, down)) + (answer if route else b"\xa5" * len(answer))
                if observed[cursor:cursor + len(expected)] != expected:
                    label = _ROUTES.get(route, "refusal")
                    raise ValueError(f"scan disagreement in plan {i}, seed {seed}, {label}, observation {sum(counts)}")
                counts[route] += 1
                checked += len(p.widths) if route else 0
                cursor += len(expected)
    if cursor != len(observed):
        raise ValueError("unconsumed scan observations")
    return {"refused": counts[0], "scalar": counts[1], "threaded": counts[2],
            "peer": counts[3], "packed_scalar": counts[4], "packed_threaded": counts[5],
            "prefixes": checked, "sha256": sha256_bytes(observed)}


def _samples(plans: list[Schedule], records: list[str]) -> list[dict[str, object]]:
    times: dict[tuple[int, int, int], int] = {}
    order = [(i, step, 1 + (step + slot) % len(_ROUTES)) for i in range(len(plans))
             for step in (0, 2, 3, 4, 5, 6) for slot in range(len(_ROUTES))]
    if len(records) != len(order):
        raise ValueError("incomplete or unexpected route timings")
    for line, expected in zip(records, order, strict=True):
        i, step, route, ns = map(int, line.split())
        if (i, step, route) != expected or ns <= 0:
            raise ValueError(f"invalid timing sample, expected plan, round and route {expected}")
        times[expected] = ns
    rows: list[dict[str, object]] = []
    for i, p in enumerate(plans):
        for route, label in _ROUTES.items():
            warm = [times[i, step, route] for step in range(2, 7)]
            median = statistics.median(warm)
            size = sum(p.widths)
            rows.append({"input_bytes": size, "lanes": len(p.workers),
                         "route": label, "workers": len(p.workers) if route in (2, 5) else 1,
                         "initial_ns": times[i, 0, route], "warm_ns": warm, "median_ns": median,
                         "p95_ns": max(warm), "max_ns": max(warm),
                         "median_bytes_per_second": size * 10**9 // median})
    return rows


def _build(directory: Path, helpers: str, program: bytes, opt: str, cc: str, cxx: str, peer: bytes,
           defines: tuple[str, ...]) -> bytes:
    directory.mkdir()
    (directory / "lowered.h").write_bytes(helpers.encode("utf-8"))
    (directory / "scan.c").write_bytes(program)
    extra: tuple[str, ...] = ()
    if peer:
        (directory / "peer.cpp").write_bytes(peer)
        host_link.output(directory, cxx, *_PEER_FLAGS, opt, "-c", "peer.cpp", "-o", "peer.o")
        extra = ("peer.o",)
    host_link.output(directory, cc, *_FLAGS, opt, *defines, "scan.c", *extra, "-o", "scan")
    return (directory / "scan").read_bytes()


def _footprint(directory: Path, cc: str, plans: list[Schedule], answers: list[bytes]) -> dict[str, object]:
    """Compare like-for-like probe images, excluding timing code and the C++ peer."""
    sizes: dict[str, object] = {}
    code_sizes: list[int] = []
    for label, flags in (("baseline", ("-DSCALAR_ONLY",)), ("combined", ())):
        command = (cc, *_FLAGS, *_SIZE_FLAGS, *flags, "scan.c", "-o", "probe")
        host_link.output(directory, *command)
        probe = directory / "probe"
        image = probe.read_bytes()
        host_link.output(directory, *command)
        if image != probe.read_bytes():
            raise ValueError("size probe did not reproduce")
        elf = ELFFile(BytesIO(image))
        allocated = [s for s in elf.iter_sections() if s["sh_flags"] & SH_FLAGS.SHF_ALLOC]
        executable = sum(s.data_size for s in allocated if s["sh_flags"] & SH_FLAGS.SHF_EXECINSTR)
        writable = sum(s.data_size for s in allocated if s["sh_flags"] & SH_FLAGS.SHF_WRITE)
        code_sizes.append(executable)
        sizes[label] = {"image_sha256": sha256_bytes(image), "extra_flags": flags, "elf_bytes": len(image),
                        "executable_bytes": executable, "writable_bytes": writable}
        for mode in (1, 2, 4, 5, 255):
            expected = bytearray()
            for plan, answer in zip(plans, answers, strict=True):
                enabled = mode == 1 or (label == "combined" and mode != 255)
                mask = (1 << len(plan.workers)) - 1 if enabled and mode in (2, 5) else 0
                expected.extend((mode if enabled else 0, mask, mask))
                expected.extend(answer if enabled else b"\xa5" * len(answer))
            run = subprocess.run([str(probe)], cwd=directory, input=bytes([mode]), capture_output=True,
                                 timeout=60, check=False)
            if run.returncode or run.stdout != expected:
                raise ValueError(f"unexpected {label} size probe result at selector {mode}")
    return {"flags": _SIZE_FLAGS, "images": sizes, "growth_bytes": code_sizes[1] - code_sizes[0]}


def _target(root: Path, cc: str, cxx: str | None) -> str:
    target = host_link.output(root, cc, "-dumpmachine").strip()
    if cxx is not None:
        peer_target = host_link.output(root, cxx, "-dumpmachine").strip()
        if not target or peer_target != target:
            raise ValueError(f"scan compiler targets differ: {cc} {target}, {cxx} {peer_target}")
    return target


def replay(root: Path, lowered: sync_lowering.LoweredModule, plans: list[Schedule],
           *, driver: str, peer: bytes, measure: bool, cc: str, cxx: str) -> dict[str, object]:
    target = _target(root, cc, cxx if peer else None)
    defines = ("-DCOMPARE_PEER",) if peer else ()
    answers = None
    if measure:
        if not peer:
            raise ValueError("scan timing requires the C++ comparison")
        defines += ("-DMEASURE",)
        answers = [_oracle(p.widths, 0) for p in plans]
    tables = _tables(plans)
    program = ('#define _POSIX_C_SOURCE 200809L\n#include "lowered.h"\n'
               + driver.replace("/* INSERT TABLES */", tables)).encode("utf-8")
    reports: dict[str, object] = {}
    with tempfile.TemporaryDirectory(prefix="holdfast-scan-") as tmp:
        for opt in (("-O2",) if measure else ("-O0", "-O2")):
            directory = Path(tmp) / opt
            inputs = lowered.c_source, program, opt, cc, cxx, peer, defines
            image = _build(directory, *inputs)
            if image != _build(Path(tmp) / f"rebuilt{opt}", *inputs):
                raise ValueError("scan image did not reproduce")
            command = [str(directory / "scan")]
            run = subprocess.run(command, cwd=directory, input=b"".join(answers or ()),
                                 capture_output=True, timeout=90, check=False)
            if run.returncode:
                raise RuntimeError(f"{opt} scan replay exited {run.returncode}: {run.stderr!r}")
            result = _compare(plans, run.stdout, peer=bool(peer), timed_answers=answers)
            storage, *records = run.stderr.decode("ascii").splitlines()
            scratch, data, output = map(int, storage.split())
            code = ELFFile(BytesIO(image)).get_section_by_name(".text")
            if code is None:
                raise ValueError("scan executable has no text section")
            reports[opt] = {
                "image_sha256": sha256_bytes(image), "elf_bytes": len(image), "text_bytes": code.data_size, "rebuilt": True,
                "workspace_bytes": scratch, "input_bytes": data, "output_bytes": output,
                "footprint": _footprint(directory, cc, plans, answers) if answers is not None else None,
                "observations": result, "samples": _samples(plans, records) if measure else [],
            }
    return {"program_sha256": sha256_bytes(program), "tables_sha256": sha256_bytes(tables.encode("ascii")),
            "cc": host_link.output(root, cc, "--version").splitlines()[0],
            "target": target, "defines": defines, "clock": "CLOCK_MONOTONIC" if measure else None,
            "peer": {"sha256": sha256_bytes(peer), "flags": _PEER_FLAGS, "target": target,
                     "compiler": host_link.output(root, cxx, "--version").splitlines()[0]} if peer else None,
            "builds": reports}


def subject(source: bytes) -> None:
    if sha256_bytes(source) != _SUBJECT:
        raise ValueError("source differs from the frozen checksum and scan contracts")


def qualify(root: Path, *, measure: bool = False) -> dict[str, object]:
    source = (root / SOURCE).read_bytes()
    subject(source)
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    cases = corpus(False)
    timings = corpus(True) if measure else []
    driver = (root / "tools/toolchain/streaming_schedule.c").read_text(encoding="utf-8")
    peer = (root / "tools/toolchain/streaming_peer.cpp").read_bytes() if measure else b""
    evidence = proof(root, cases + timings, checked.gallina)
    return {
        "accepted": True, "scope": "development host", "source": SOURCE, "source_sha256": _SUBJECT,
        "lowered_c_sha256": lowered.receipt["lowered_c_sha256"], "proof": evidence,
        "host": platform.platform(), "flags": _FLAGS,
        "plans": [{"widths": p.widths, "workers": p.workers} for p in cases + timings],
        "replay": replay(root, lowered, cases, driver=driver, peer=peer, measure=False,
                         cc="gcc" if measure else "cc", cxx="g++"),
        "clang_replay": replay(root, lowered, cases, driver=driver, peer=peer, measure=False,
                               cc="clang", cxx="clang++") if measure else None,
        "timings": [replay(root, lowered, timings, driver=driver, peer=peer, measure=True, cc=cc, cxx=cxx)
                    for cc, cxx in (("gcc", "g++"), ("clang", "clang++"))] if timings else None,
    }
