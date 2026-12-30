# SPDX-License-Identifier: Apache-2.0
"""Compare the [packet walkthrough](../../docs/tooling/packet-walkthrough.md)
with [source operations](../../docs/tooling/tooling-protocols.md#runtime-costs-at-a-source-site).
"""

import json
import re
import shutil
import subprocess
import tempfile
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import cast

from toolchain import math_inspection, packet_source_core
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import exceeds_nesting, json_digest, unique_object

type Row = dict[str, object]

PACKETS = {
    "short-header": bytes.fromhex("56 02 6B"),
    "bad-checksum": bytes.fromhex("56 02 FF 01 11 22"),
    "success": bytes.fromhex("56 02 6B 01 11 22"),
    "successive": bytes.fromhex("56 00 5A 01 56 00 5A 01"),
}

# The reviewed component ends before the unrelated qualification harness.
# Freeze all helper bodies, calls, automatic objects and backing accesses.
# The source hash in the omitted preamble is checked by the [projection](packet_source_core.py).
_COMPONENT = "f240028016bc8179f0dca06d01ffcae00e8308c88829613c0cec4ad0e8b32665"
_DRIVER = "12ebb0b9878562c847b1739363cbcb6ad59d800dffa452971e1dd2f431ae14b3"
_VALIDATOR = "PrepareAndValidatePacket"
_HEADER = ("magic", "rawLen", "expectedChecksum", "flags")
_OPTIMIZATIONS = ("-O0", "-O2")
_SCOPE = "authored conditions and backing bytes within the validator call, excluding metadata and loop mechanics"
_STORAGE_SCOPE = "walkthrough call, named automatic objects excluding parameters, probes and stack overhead"
MAX_BASELINE_BYTES = 2 ** 20


@dataclass(frozen=True)
class Site:
    name: str
    metric: str
    start: int
    end: int
    expression: str
    declaration: str = _VALIDATOR


@dataclass(frozen=True)
class Program:
    binding: Row
    sites: tuple[Site, ...]
    source: bytes
    generated: str
    driver: str
    model: Row


@dataclass(frozen=True)
class Run:
    build_id: str
    packet: bytes
    stdout: str
    events: str


@dataclass(frozen=True)
class Trial:
    build: Row
    runs: dict[str, Run]


def prepare(root: Path, source: bytes) -> Program:
    """Use the checked packet projection, including helper bodies and all ordered guards."""
    core = packet_source_core.extract_authored_packet_core(root, source)
    generated = bytes.fromhex(str(core["lowered_c_hex"])).decode()
    driver = (root / "tools/toolchain/packet_example.c").read_bytes()
    component = generated[generated.index("/* Source profile:"):generated.index("static int packet_view_matches")]
    if sha256_bytes(component.encode()) != _COMPONENT or sha256_bytes(driver) != _DRIVER:
        raise ValueError("unreviewed packet C closure or walkthrough driver")

    def span(group: str, index: int, key: str = "span") -> tuple[int, int]:
        item = cast("list[Row]", core[group])[index]
        start, end = cast("list[int]", item[key])
        return start, end

    sites = [
        Site("dst-min", "bounds", *span("framing_sites", 0), "holdfast_eval_0 < 8UL"),
        Site("pkt-min", "bounds", *span("framing_sites", 1), "holdfast_eval_1 < 4UL"),
        Site("disjoint", "overlap", *span("framing_sites", 2), "holdfast_span_disjoint(dst, pkt)"),
        Site("clear", "clear", *span("scrub_calls", 0), "holdfast_span_fill(backing, dst, 0UL, 8UL, 0x00U)"),
    ]
    inputs = cast("dict[str, Row]", core["guard_input_bindings"])
    for i, name in enumerate(_HEADER):
        start, end = cast("list[int]", inputs[name]["value_span"])
        sites.append(Site(f"read-{i}", "read", start, end, f"{name} = holdfast_span_read(backing, pkt, {i}UL)"))
    sites.extend([
        Site("magic", "validation", *span("header_sites", 1), "magic != 0x56U"),
        Site("flags", "validation", *span("header_sites", 3), "flags != 0x01U"),
        Site("payload-limit", "bounds", *span("length_sites", 2), "payloadLen > 4UL"),
        Site("pkt-end", "bounds", *span("length_sites", 3), "holdfast_eval_3 > holdfast_eval_4"),
        Site("dst-end", "bounds", *span("length_sites", 4), "holdfast_eval_6 > holdfast_eval_7"),
        Site("payload-guard", "bounds", *span("checksum_sites", 2), "i < payloadLen", "ComputePacketChecksum"),
        Site("payload-read", "read", *span("checksum_sites", 3),
             "holdfast_span_read(backing, pkt, (4UL + i))", "ComputePacketChecksum"),
        Site("checksum", "validation", *span("guard_headers", 3, "condition_span"), "actualChecksum != expectedChecksum"),
    ])
    for i, name in enumerate(_HEADER):
        sites.append(Site(f"write-{i}", "header", *span("copy_sites", i),
                          f"holdfast_span_write(backing, dst, {i}UL, {name})"))
    sites.append(Site("payload-copy", "copy", *span("copy_sites", -1),
                      "holdfast_span_copy_prefix(backing, &payloadView, &pktPayload, payloadLen)", "CopyPacketToDst"))
    headers = cast("dict[str, Row]", core["declaration_headers"])
    contracts = cast("dict[str, Row]", core["contract_blocks"])
    binding: Row = {
        **cast("Row", core["source_package"]),
        "runtime_projection_sha256": core["runtime_projection_sha256"],
        "producer_sha256": math_inspection.current_producer(root)["version"],
        "contract_sha256": json_digest(contracts),
        "interface_sha256": json_digest({name: [headers[name]["header_hex"], block["contract_hex"]]
                                         for name, block in contracts.items()}),
        "driver_sha256": _DRIVER, "component_sha256": _COMPONENT,
        "coordinate_unit": "UTF-8 byte, half-open", "c_line_base": 1,
        "proof_status": "checked elaboration and projection, no cost theorem replayed",
    }
    model = {key: core[key] for key in ("framing_program", "length_program", "header_program", "checksum_program",
                                        "copy_program", "scrub_calls", "expected_checksum_offset",
                                        "helper_call_statements")}
    binding["model_sha256"] = json_digest(model)
    binding["sites_sha256"] = json_digest([asdict(site) for site in sites])
    return Program(binding, tuple(sites), source, generated, driver.decode(), model)


def mappings(program: Program) -> dict[str, Row]:
    lines = program.generated.splitlines()
    calls = cast("dict[str, Row]", program.model["helper_call_statements"])
    result: dict[str, Row] = {}
    for site in program.sites:
        found = [i for i, line in enumerate(lines, 1) if site.expression in line]
        if len(found) == 1:
            result[site.name] = {
                "line": found[0], "expression": site.expression, "span": [site.start, site.end],
                "lowered_c_sha256": program.binding["lowered_c_sha256"],
            }
            if site.declaration != _VALIDATOR:
                entries = [i for i, line in enumerate(lines, 1) if f"{site.declaration}(backing," in line]
                if len(entries) != 1:
                    del result[site.name]
                    continue
                start, end = cast("list[int]", calls[site.declaration]["span"])
                result[site.name]["caller"] = {
                    "declaration": _VALIDATOR, "span": [start, end], "line": entries[0],
                    "text": program.source[start:end].decode(),
                }
    return result


def _replace_once(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise ValueError(f"missing or ambiguous packet cost probe {old!r}")
    return text.replace(old, new)


def _instrument(program: Program) -> tuple[bytes, bytes]:
    """Observe comparisons at evaluation and traffic inside the actual span primitives."""
    text = program.generated
    for site in program.sites:
        if site.metric in ("bounds", "validation", "overlap"):
            text = _replace_once(text, site.expression, f'check_cost("{site.name}", ({site.expression}))')
    text = _replace_once(text, "return backing[s->cursor + idx];", r"""unsigned char byte = backing[s->cursor + idx];
    fprintf(stderr, "read %lu %u\n", s->cursor + idx, (unsigned)byte);
    return byte;""")
    for statement, probe in (
        ("backing[s->cursor + idx] = val;", r'fprintf(stderr, "header %lu %u\n", s->cursor + idx, (unsigned)val);'),
        ("backing[s->cursor + off + i] = val;", r'fprintf(stderr, "clear %lu %u\n", s->cursor + off + i, (unsigned)val);'),
        ("backing[dst->cursor + i] = backing[src->cursor + i];",
         r'fprintf(stderr, "copy %lu %lu\n", src->cursor + i, dst->cursor + i);'),
        ("out->cursor = base;", r'fprintf(stderr, "allocate %lu %lu\n", base, length);'),
    ):
        text = _replace_once(text, statement, f"{statement}\n    {probe}")
    # Observe the loop index at entry even when the payload has no bytes.
    loop = "for (i = 0UL; i < count; i++) {\n        "
    for anchor, name, objects in (
        ("holdfast_eval_0 = dst->length;", "validator",
         (*_HEADER, "payloadLen", "actualChecksum", *(f"holdfast_eval_{i}" for i in range(9)))),
        ("acc = (unsigned char)((unsigned int)0x5AU", "checksum", ("acc", "i", "holdfast_eval_0")),
        ("holdfast_span_slice(&payloadView, dst,", "copy", ("payloadView", "pktPayload")),
        (loop + "backing[s->cursor + off + i] = val;", "fill-loop", ("i",)),
        (loop + "backing[dst->cursor + i] = backing[src->cursor + i];", "copy-loop", ("i",)),
    ):
        size = " + ".join(f"sizeof({obj})" for obj in objects)
        trace = f'fprintf(stderr, "locals {name} %zu\\n", {size});'
        text = _replace_once(text, anchor, f"{trace}\n    {anchor}")
    text = r"""static int check_cost(const char *name, int result) {
    fprintf(stderr, "check %s %d\n", name, result);
    return result;
}
""" + text
    call = "PrepareAndValidatePacket(backing, &result, &dst, &pkt);"
    driver = _replace_once(program.driver, call, r"""fprintf(stderr, "begin %zu %zu %zu\n", sizeof(backing), sizeof(dst) + sizeof(pkt), sizeof(result));
    PrepareAndValidatePacket(backing, &result, &dst, &pkt);
    fprintf(stderr, "end\n");""")
    return text.encode(), driver.encode()


def observe(program: Program) -> list[Trial]:
    compiler = shutil.which("cc")
    if compiler is None:
        raise RuntimeError("packet costs require the C11 compiler cc")
    cc = Path(compiler).resolve()
    code, driver = _instrument(program)
    def compiler_info(option: str) -> str:
        result = subprocess.run([compiler, option], capture_output=True, text=True, timeout=10, check=False)
        if result.returncode or not result.stdout.strip():
            raise RuntimeError(f"cannot identify the cost probe compiler via {option}")
        return result.stdout.splitlines()[0]

    common = {
        "input_sha256": json_digest(program.binding),
        "instrumented_c_sha256": sha256_bytes(code), "instrumented_driver_sha256": sha256_bytes(driver),
        "compiler_sha256": file_sha256(cc),
        "compiler": compiler_info("--version"), "host_target": compiler_info("-dumpmachine"),
    }
    trials: list[Trial] = []
    with tempfile.TemporaryDirectory(prefix="holdfast-costs-") as tmp:
        directory = Path(tmp)
        (directory / "packet.c").write_bytes(code)
        (directory / "walk.c").write_bytes(driver)
        for opt in _OPTIMIZATIONS:
            command = [compiler, "-std=c11", opt, "walk.c", "-o", "walk"]
            compilation = subprocess.run(command, cwd=directory, timeout=30, capture_output=True, check=False)
            if compilation.returncode:
                raise RuntimeError(f"packet cost probe failed to compile: {compilation.stderr.decode(errors='replace')}")
            executable = directory / "walk"
            build: Row = {**common, "command": command, "executable_sha256": file_sha256(executable)}
            runs: dict[str, Run] = {}
            for name, packet in PACKETS.items():
                result = subprocess.run([str(executable)], cwd=directory, timeout=5, input=packet,
                                        capture_output=True, check=False)
                if result.returncode or file_sha256(executable) != build["executable_sha256"]:
                    raise ValueError("packet cost execution failed or changed executable")
                runs[name] = Run(json_digest(build), packet, result.stdout.decode("ascii"), result.stderr.decode("ascii"))
            trials.append(Trial(build, runs))
    if file_sha256(cc) != common["compiler_sha256"]:
        raise ValueError("compiler changed during packet observation")
    return trials


def _bytes(data: bytes | bytearray) -> str:
    return data.hex(" ").upper()


def _predict(program: Program, packet: bytes) -> tuple[list[str], str]:
    """Compute source work independently of the C probes for each walkthrough input."""
    framing = cast("dict[str, int]", program.model["framing_program"])
    header = cast("dict[str, int]", program.model["header_program"])
    length = cast("dict[str, int]", program.model["length_program"])
    checksum = cast("dict[str, int]", program.model["checksum_program"])
    scrub, = cast("list[dict[str, int]]", program.model["scrub_calls"])
    copy = cast("Row", program.model["copy_program"])
    dst = bytearray([0xCC] * 8 + [0xA5])
    pkt_base = 16
    events: list[str] = []
    before = f"packet {_bytes(packet)}\nbefore {_bytes(dst)}\n"

    def check(site: str, condition: bool) -> bool:
        events.append(f"check {site} {int(condition)}")
        return condition

    def read(index: int) -> int:
        events.append(f"read {pkt_base + index} {packet[index]}")
        return packet[index]

    if check("dst-min", len(dst) < framing["destination_minimum"]) or check(
        "pkt-min", len(packet) < framing["packet_minimum"]
    ) or not check("disjoint", len(dst) <= pkt_base):
        outcome = "Err(FramingShort)"
    else:
        for i in range(scrub["offset"], scrub["offset"] + scrub["length"]):
            dst[i] = scrub["fill"]
            events.append(f"clear {i} {dst[i]}")
        magic = read(header["magic_offset"])
        size = read(length["byte_offset"])
        expected = read(cast("int", program.model["expected_checksum_offset"]))
        flags = read(header["flags_offset"])
        if (check("magic", magic != header["magic_byte"]) or check("flags", flags != header["flags_byte"])
                or check("payload-limit", size > length["payload_limit"])
                or check("pkt-end", length["packet_offset"] + size > len(packet))
                or check("dst-end", length["destination_offset"] + size > len(dst))):
            raise ValueError("input outside the packet walkthrough paths")
        actual = checksum["seed"] ^ size
        for i in range(checksum["start"], checksum["limit"]):
            if check("payload-guard", i < size):
                actual ^= read(checksum["payload_offset"] + i)
        if check("checksum", actual != expected):
            outcome = "Err(ChecksumRejected)"
        else:
            for target, origin in cast("list[list[int]]", copy["header_writes"]):
                dst[target] = packet[origin]
                events.append(f"header {target} {dst[target]}")
            start = cast("int", copy["destination_offset"])
            for i in range(size):
                origin = cast("int", copy["packet_offset"]) + i
                dst[start + i] = packet[origin]
                events.append(f"copy {pkt_base + origin} {start + i}")
            outcome = f"Ok copied={size} offset={start} length={size} read=1 write=0\npayload"
            if size:
                outcome += f" {_bytes(dst[start:start + size])}"
    return events, f"{before}{outcome}\nafter  {_bytes(dst)}\n"


def _by_site(events: list[str]) -> dict[str, list[str]]:
    grouped: dict[str, list[str]] = {}
    for event in events:
        kind, index, _ = event.split()
        if kind == "check":
            name = index
        elif kind == "read":
            offset = int(index) - 16
            name = f"read-{offset}" if offset < 4 else "payload-read"
        elif kind == "header":
            name = f"write-{index}"
        else:
            name = "payload-copy" if kind == "copy" else kind
        grouped.setdefault(name, []).append(event)
    return grouped


def _measurement(run: Run, expected: list[str], output: str) -> tuple[dict[str, list[str]], Row]:
    lines = run.events.splitlines()
    setup = ["allocate 0 9", "locals fill-loop 8", *(f"clear {i} 204" for i in range(8)), "header 8 165", "allocate 16 8"]
    if (lines[:len(setup)] != setup or lines[-1:] != ["end"]
            or len(lines) < len(setup) + 2 or lines[len(setup)] != "begin 32 80 56" or run.stdout != output):
        raise ValueError("incomplete walkthrough trace, unsupported host layout or unexpected result")
    local_bytes: dict[str, int] = {}
    traffic: list[str] = []
    for line in lines[len(setup) + 1:-1]:
        if line.startswith("locals "):
            _, name, size = line.split()
            if name in local_bytes:
                raise ValueError("duplicate local storage observation")
            local_bytes[name] = int(size)
        else:
            traffic.append(line)
    if traffic != expected:
        raise ValueError("instrumented walkthrough disagrees with source events")
    # Independent LP64 totals for named, non-parameter C objects in the
    # [walkthrough driver](packet_example.c) and the [packet lowerer](first_slice.py).
    sizes = {"validator": 5 + 7 * 8 + 3 * 4}
    if any(e.startswith("clear ") for e in expected):
        sizes.update({"fill-loop": 8, "checksum": 2 + 8})
    if any(e.startswith("header ") for e in expected):
        sizes.update({"copy": 2 * 40, "copy-loop": 8})
    if sizes != local_bytes:
        raise ValueError("missing or inconsistent live storage observation")
    _, backing, descriptors, result = lines[len(setup)].split()
    peak, at_peak = _peak_locals(local_bytes)
    storage: Row = {
        "unit": "bytes", "status": "observed C11 object sizes",
        "scope": _STORAGE_SCOPE,
        "caller_backing": int(backing), "caller_descriptors": int(descriptors), "caller_result": int(result),
        "caller_span_reservations": [[0, 9], [16, 24]], "locals": local_bytes,
        "peak_live": int(backing) + int(descriptors) + int(result) + peak,
        "peak_scopes": ["caller", *at_peak],
        "validator_span_allocations": 0, "validator_heap_calls": 0,
        "allocation_evidence": {"unit": "calls", "span": "two observed caller reservations before entry",
                                "heap": "static inspection of reviewed C call closure excluding probes"},
        "stack_peak": {"status": "unknown", "reason": "object sizes do not measure machine stack frames"},
    }
    return _by_site(traffic), storage


def _peak_locals(local_bytes: dict[str, int]) -> tuple[int, tuple[str, ...]]:
    scopes = [("validator",)]
    if "checksum" in local_bytes:
        scopes.extend([("validator", "fill-loop"), ("validator", "checksum")])
    if "copy" in local_bytes:
        scopes.append(("validator", "copy", "copy-loop"))
    if local_bytes.keys() != set().union(*scopes):
        raise ValueError("incomplete packet local storage inventory")
    peaks = {scope: sum(local_bytes[name] for name in scope) for scope in scopes}
    at_peak = max(peaks, key=peaks.__getitem__)
    return peaks[at_peak], at_peak


def _unit(site: Site) -> str:
    return "evaluations" if site.metric in ("bounds", "overlap", "validation") else "bytes"


def _totals(sites: tuple[Site, ...], events: dict[str, list[str]], known: set[str]) -> Row:
    def total(*metrics: str) -> int | None:
        names = [site.name for site in sites if site.metric in metrics]
        if not all(name in known for name in names):
            return None
        return sum(len(events.get(name, [])) for name in names)

    return {
        "bounds_checks": total("bounds"), "overlap_checks": total("overlap"), "validation_checks": total("validation"),
        "cleared_bytes": total("clear"), "header_bytes_written": total("header"), "payload_bytes_copied": total("copy"),
        "backing_bytes_read": total("read", "copy"), "backing_bytes_written": total("clear", "header", "copy"),
    }


def explain(
    program: Program, mapping: dict[str, Row], trials: list[Trial], *,
    path: str | None = None, operation: str | None = None,
) -> Row:
    if (program.binding.get("source_sha256") != sha256_bytes(program.source)
            or program.binding.get("lowered_c_sha256") != sha256_bytes(program.generated.encode())
            or program.binding.get("driver_sha256") != sha256_bytes(program.driver.encode())
            or program.binding.get("model_sha256") != json_digest(program.model)
            or program.binding.get("sites_sha256") != json_digest([asdict(site) for site in program.sites])):
        raise ValueError("stale packet source, lowering or projection")
    if path is not None and path not in PACKETS:
        raise ValueError("unknown packet path")
    sites = [s for s in program.sites if operation is None or s.name == operation]
    if not sites:
        raise ValueError(f"unknown packet operation {operation!r}")
    expected_map = mappings(program)
    known = {name for name, entry in expected_map.items() if json_digest(mapping.get(name)) == json_digest(entry)}
    all_names = {site.name for site in program.sites}
    builds: dict[str, Row] = {}
    code, driver = _instrument(program)
    for trial in trials:
        build_id = json_digest(trial.build)
        if (trial.build.get("input_sha256") != json_digest(program.binding) or build_id in builds
                or trial.build.get("instrumented_c_sha256") != sha256_bytes(code)
                or trial.build.get("instrumented_driver_sha256") != sha256_bytes(driver)):
            raise ValueError("stale or duplicate packet build")
        if any(run.build_id != build_id or run.packet != PACKETS.get(name) for name, run in trial.runs.items()):
            raise ValueError("trace belongs to another packet build or input")
        builds[build_id] = trial.build
    paths: dict[str, Row] = {}
    for name, packet in PACKETS.items():
        if path is not None and path != name:
            continue
        expected, stdout = _predict(program, packet)
        source = _by_site(expected)
        if source.keys() - all_names:
            raise ValueError("source includes unaccounted packet work")
        observed: dict[str, Row] = {}
        measured: dict[str, dict[str, list[str]]] = {}
        for trial in trials:
            build_id = json_digest(trial.build)
            if (run := trial.runs.get(name)) is None:
                observed[build_id] = {"status": "unknown", "reason": "missing observation"}
                continue
            counts, storage = _measurement(run, expected, stdout)
            measured[build_id] = counts
            observed[build_id] = {
                "status": "observed", "trace_sha256": sha256_bytes(run.events.encode()),
                "input_sha256": sha256_bytes(packet),
                "stdout_sha256": sha256_bytes(run.stdout.encode()), "storage": storage,
                "totals": _totals(program.sites, counts, known),
            }
        rows: dict[str, Row] = {}
        for site in sites:
            mapped = site.name in known
            records = source.get(site.name, [])
            costs: dict[str, Row] = {}
            for build_id in builds:
                if not mapped or build_id not in measured:
                    costs[build_id] = {"status": "unknown", "reason": "missing mapping" if not mapped else "missing observation"}
                else:
                    events = measured[build_id].get(site.name, [])
                    costs[build_id] = {"status": "observed", "count": len(events), "events": events}
            lowered: Row = {"decision": "retained", **mapping[site.name]} if mapped else {"decision": "unknown"}
            if mapped and site.metric in ("read", "clear", "header", "copy"):
                lowered["additional_bounds_check"] = "none in reviewed span helper"
            rows[site.name] = {
                "declaration": site.declaration, "span": [site.start, site.end],
                "text": program.source[site.start:site.end].decode(), "metric": site.metric,
                "unit": _unit(site),
                "source": {"status": "model", "count": len(records), "events": records},
                "C11": lowered,
                "runs": costs,
            }
        paths[name] = {
            "packet_hex": _bytes(packet), "expected_output": stdout,
            "source_totals": _totals(program.sites, source, all_names),
            "operations": rows, "runs": observed,
        }
    report: Row = {
        "schema": 1, "binding": program.binding, "map_sha256": json_digest(mapping),
        "builds": builds, "paths": paths,
        "scope": _SCOPE,
        "source_storage": {"status": "model", "allocation_calls": 0, "scope": "validator and its two helpers",
                           "evidence": "closed runtime projection, backing supplied by caller"},
        "target": {"status": "unknown", "reason": "no exact-image correspondence"},
    }
    return {**report, "evidence_sha256": json_digest(report)}


type Counters = dict[tuple[str, str, str], int]


def _row(value: object) -> Row:
    if not isinstance(value, dict):
        raise TypeError("expected a packet cost record")
    return cast("Row", value)


def _count(value: object) -> int:
    if not isinstance(value, int) or isinstance(value, bool) or value < 0:
        raise ValueError(f"invalid packet cost {value!r}")
    return value


def _require_digests(record: Row, *fields: str) -> None:
    for field in fields:
        value = record[field]
        if not isinstance(value, str) or not re.fullmatch("[a-f0-9]{64}", value):
            raise ValueError(f"invalid packet cost evidence for {field}")


def _storage_counts(storage: Row) -> dict[str, int]:
    if (storage["status"] != "observed C11 object sizes" or storage["unit"] != "bytes"
            or storage["scope"] != _STORAGE_SCOPE or _row(storage["allocation_evidence"])["unit"] != "calls"):
        raise ValueError("missing C11 storage sizes")
    caller = ("caller_backing", "caller_descriptors", "caller_result")
    counts = {key: _count(storage[key]) for key in (*caller, "peak_live", "validator_span_allocations",
                                                    "validator_heap_calls")}
    sizes = {name: _count(value) for name, value in _row(storage["locals"]).items()}
    peak, scope = _peak_locals(sizes)
    if (counts["peak_live"] != sum(counts[key] for key in caller) + peak
            or storage["peak_scopes"] != ["caller", *scope]):
        raise ValueError("inconsistent peak live storage")
    counts.update({f"locals.{key}": value for key, value in sizes.items()})
    return counts


def _builds(builds: Row, binding: Row) -> tuple[dict[str, str], Row]:
    profiles: dict[str, str] = {}
    environment: Row = {}
    for key, value in builds.items():
        build = _row(value)
        _require_digests(build, "compiler_sha256", "instrumented_c_sha256", "executable_sha256",
                         "instrumented_driver_sha256")
        command = build["command"]
        if (json_digest(build) != key or build["input_sha256"] != json_digest(binding)
                or not isinstance(command, list) or len(command) != 6 or command[2] not in _OPTIMIZATIONS
                or command[1:] != ["-std=c11", command[2], "walk.c", "-o", "walk"]
                or command[2] in profiles):
            raise ValueError("invalid or repeated packet cost build")
        profiles[command[2]] = key
        settings = {name: build[name] for name in ("compiler", "compiler_sha256", "host_target",
                                                   "instrumented_driver_sha256")}
        if environment and environment != settings:
            raise ValueError("inconsistent packet cost build environments")
        environment = settings
    if profiles.keys() != set(_OPTIMIZATIONS):
        raise ValueError("packet costs require both -O0 and -O2 builds")
    return profiles, environment


def _check_sites(sites: tuple[Site, ...], operations: Row, builds: Row, binding: Row,
                 map_digest: object) -> dict[str, list[str]]:
    if operations.keys() != {s.name for s in sites}:
        raise ValueError("packet cost operation inventory changed")
    events: dict[str, list[str]] = {}
    mapping: dict[str, Row] = {}
    for site in sites:
        op = _row(operations[site.name])
        c, model, runs = _row(op["C11"]), _row(op["source"]), _row(op["runs"])
        mapping[site.name] = {k: v for k, v in c.items() if k not in {"decision", "additional_bounds_check"}}
        records = model["events"]
        if (op["metric"] != site.metric or op["declaration"] != site.declaration or op["unit"] != _unit(site)
                or c["decision"] != "retained" or c["lowered_c_sha256"] != binding["lowered_c_sha256"]
                or c["span"] != op["span"] or runs.keys() != builds.keys()
                or model["status"] != "model" or not isinstance(records, list)
                or _count(model["count"]) != len(records) or any(not isinstance(e, str) for e in records)
                or (records and _by_site(records) != {site.name: records})):
            raise ValueError(f"incompatible packet cost operation {site.name}")
        for value in runs.values():
            run = _row(value)
            if (run["status"] != "observed" or _count(run["count"]) != len(records)
                    or run["events"] != records):
                raise ValueError(f"missing or inconsistent packet cost observation at {site.name}")
        events[site.name] = records
    if json_digest(mapping) != map_digest:
        raise ValueError("inconsistent packet cost mapping")
    return events


def _counters(program: Program, report: Row) -> tuple[Counters, Row]:
    content = {k: v for k, v in report.items() if k != "evidence_sha256"}
    if (type(report["schema"]) is not int or report["schema"] != 1 or report["scope"] != _SCOPE
            or report["evidence_sha256"] != json_digest(content)):
        raise ValueError("invalid packet cost schema, scope or evidence digest")
    binding, paths, builds = _row(report["binding"]), _row(report["paths"]), _row(report["builds"])
    # Schema 1 reports predating the position-independent interface digest require the exact contract spans.
    contract = "interface_sha256" if "interface_sha256" in binding else "contract_sha256"
    for field in ("module", "driver_sha256", contract):
        if binding[field] != program.binding[field]:
            raise ValueError(f"packet cost comparison changed {field}")
    _require_digests(binding, "source_sha256", "lowered_c_sha256", "contract_sha256", "producer_sha256",
                     "model_sha256", "sites_sha256", "component_sha256", "syntax_sha256", "elaboration_sha256")
    if paths.keys() != PACKETS.keys():
        raise ValueError("incomplete packet path inventory")
    profiles, environment = _builds(builds, binding)
    counters: Counters = {}
    for name, packet in PACKETS.items():
        path = _row(paths[name])
        runs = _row(path["runs"])
        _, output = _predict(program, packet)
        if (path["packet_hex"] != _bytes(packet) or path["expected_output"] != output
                or runs.keys() != builds.keys()):
            raise ValueError(f"incompatible packet workload or missing runs on {name}")
        events = _check_sites(program.sites, _row(path["operations"]), builds, binding, report["map_sha256"])
        totals = _totals(program.sites, events, set(events))
        if json_digest(totals) != json_digest(path["source_totals"]):
            raise ValueError(f"inconsistent packet source totals on {name}")
        for opt, key in profiles.items():
            run = _row(runs[key])
            _require_digests(run, "trace_sha256")
            if (run["status"] != "observed" or run["input_sha256"] != sha256_bytes(packet)
                    or run["stdout_sha256"] != sha256_bytes(output.encode())
                    or json_digest(run["totals"]) != json_digest(totals)):
                raise ValueError(f"inconsistent packet observations on {name} at {opt}")
            for site, records in events.items():
                counters[name, opt, f"operations.{site}"] = len(records)
            for metric, count in totals.items():
                counters[name, opt, f"totals.{metric}"] = _count(count)
            for field, count in _storage_counts(_row(run["storage"])).items():
                counters[name, opt, f"storage.{field}"] = count
    return counters, environment


def _ratchet(program: Program, report: Row, baseline: bytes | None) -> Row:
    try:
        current, environment = _counters(program, report)
        if baseline is None:
            return report
        if len(baseline) > MAX_BASELINE_BYTES or exceeds_nesting(baseline, 32):
            raise ValueError("packet cost baseline exceeds size or nesting limit")
        previous = _row(json.loads(baseline.decode(), object_pairs_hook=unique_object))
        limits, settings = _counters(program, previous)
    except KeyError as exc:
        raise ValueError(f"missing packet cost evidence {exc}") from exc
    except TypeError as exc:
        raise ValueError(f"invalid packet cost evidence {exc}") from exc
    if environment != settings or current.keys() != limits.keys():
        raise ValueError("packet cost build environment or measured counters changed")
    changes: list[Row] = []
    regressed = False
    for key, before in sorted(limits.items()):
        path, opt, metric = key
        after = current[key]
        if before != after:
            regressed |= after > before
            changes.append({"path": path, "optimization": opt, "metric": metric,
                            "baseline": before, "current": after, "delta": after - before})
    return {
        "schema": 1, "status": "regressed" if regressed else "passed", "accepted": not regressed,
        "baseline_sha256": previous["evidence_sha256"], "baseline_source_sha256": _row(previous["binding"])["source_sha256"],
        "counters_checked": len(current), "changes": changes, "current": report,
    }


def inspect(root: Path, source: bytes, *, path: str | None = None, operation: str | None = None,
            save_baseline: bool = False, ratchet: bytes | None = None) -> Row:
    if (save_baseline or ratchet is not None) and (path is not None or operation is not None):
        raise ValueError("packet cost baselines require all paths and operations")
    program = prepare(root, source)
    report = explain(program, mappings(program), observe(program), path=path, operation=operation)
    if (file_sha256(root / "tools/toolchain/packet_example.c") != _DRIVER
            or math_inspection.current_producer(root)["version"] != program.binding["producer_sha256"]):
        raise ValueError("packet producer or driver changed during inspection")
    if save_baseline or ratchet is not None:
        return _ratchet(program, report, ratchet)
    return report
