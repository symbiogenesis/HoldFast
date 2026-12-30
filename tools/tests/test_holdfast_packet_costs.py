# SPDX-License-Identifier: Apache-2.0
"""Independent [walkthrough](../../docs/tooling/packet-walkthrough.md) totals and cost evidence controls."""

import json
import re
from contextlib import redirect_stdout
from dataclasses import replace
from io import StringIO
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import packet_costs
from toolchain.cli import holdfast_parser
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest
from toolchain.packet_costs import Row

ROOT = TOOLS.parent


def _row(value: object) -> Row:
    return cast("Row", value)


def _rows(value: object) -> dict[str, Row]:
    return cast("dict[str, Row]", value)


def _walkthrough() -> None:
    guide = (ROOT / "docs/tooling/packet-walkthrough.md").read_text(encoding="utf-8")
    packets = re.findall(r'holdfast-parser packet-example "([^"]+)"', guide)
    ensure(list(packet_costs.PACKETS.values()) == [bytes.fromhex(text) for text in packets],
           "the cost trial diverged from the walkthrough")


def _profile() -> None:
    source = (ROOT / "examples/first_slice.hf").read_bytes()
    program = packet_costs.prepare(ROOT, source)
    mapping = packet_costs.mappings(program)
    trials = packet_costs.observe(program)
    report = packet_costs.explain(program, mapping, trials)
    ensure(report.pop("evidence_sha256") == json_digest(report), "cost evidence identity mismatch")
    ensure(_row(report["binding"])["source_sha256"] == sha256_bytes(source)
           and _row(report["target"])["status"] == "unknown", "source or target identity mismatch")
    builds = _rows(report["builds"])
    ensure(len(builds) == 2 and {cast("list[str]", b["command"])[2] for b in builds.values()} == {"-O0", "-O2"},
           "missing native optimization control")
    expected = {
        "short-header": (2, 0, 0, 0, 0, 0, 0, 0, 241),
        "bad-checksum": (9, 1, 3, 8, 0, 0, 6, 8, 251),
        "success": (9, 1, 3, 8, 4, 2, 8, 14, 329),
        "successive": (9, 1, 3, 8, 4, 0, 4, 12, 329),
    }
    fields = ("bounds_checks", "overlap_checks", "validation_checks", "cleared_bytes",
              "header_bytes_written", "payload_bytes_copied", "backing_bytes_read", "backing_bytes_written")
    paths = _rows(report["paths"])
    ensure(paths.keys() == expected.keys(), "missing walkthrough path")
    for name, totals in expected.items():
        path = paths[name]
        want = dict(zip(fields, totals[:-1], strict=True))
        ensure(path["source_totals"] == want, f"wrong source costs for {name}")
        operations = _rows(path["operations"])
        ensure(len(operations) == 21 and operations.keys() == mapping.keys(), "incomplete operation inventory")
        for operation, site in operations.items():
            left, right = cast("list[int]", site["span"])
            c = _row(site["C11"])
            ensure(site["text"] == source[left:right].decode() and c["decision"] == "retained"
                   and str(c["expression"]) in program.generated.splitlines()[cast("int", c["line"]) - 1],
                   f"unbound mapping at {operation}")
            for row in _rows(site["runs"]).values():
                ensure(row["status"] == "observed" and row["events"] == _row(site["source"])["events"],
                       f"lost native observation at {operation}")
        runs = _rows(path["runs"])
        ensure(runs.keys() == builds.keys(), "missing run")
        for run in runs.values():
            storage = _row(run["storage"])
            ensure(run["totals"] == want and storage["peak_live"] == totals[-1]
                   and storage["caller_backing"] == 32 and storage["validator_span_allocations"] == 0
                   and storage["validator_heap_calls"] == 0 and _row(storage["stack_peak"])["status"] == "unknown",
                   f"incorrect traffic, double-counted shared storage or unsupported stack claim for {name}")
    operations = _rows(paths["success"]["operations"])
    ensure(_row(_row(operations["payload-copy"]["C11"])["caller"])["text"]
           == "CopyPacketToDst(ref dst, in pkt, payloadLen);", "lost the caller of the copy helper")
    ensure(operations["payload-copy"]["text"] == "payloadView.CopyPrefix(pktPayload, payloadLen)"
           and operations["clear"]["text"] == "dst.Fill(0, 8, 0x00);"
           and operations["disjoint"]["text"] == "dst.Disjoint(pkt)"
           and operations["pkt-end"]["text"] == "4 + payloadLen > pkt.Length",
           "cost assigned to a different source operation")
    for row in _rows(operations["payload-copy"]["runs"]).values():
        ensure(row["events"] == ["copy 20 4", "copy 21 5"], "incorrect source or destination addresses")

    # Reuse the observed builds for the public query and the damaged-evidence controls.
    with (patch.object(packet_costs, "prepare", return_value=program),
          patch.object(packet_costs, "observe", return_value=trials),
          redirect_stdout(stdout := StringIO())):
        status = holdfast_parser.main(["packet-costs", "--source", str(ROOT / "examples/first_slice.hf"),
                                       "--path", "bad-checksum", "--operation", "payload-copy"])
    selected = json.loads(stdout.getvalue())["paths"]
    ensure(status == 0 and list(selected) == ["bad-checksum"]
           and list(selected["bad-checksum"]["operations"]) == ["payload-copy"], "wrong path or site selection")
    for row in selected["bad-checksum"]["operations"]["payload-copy"]["runs"].values():
        ensure(row["count"] == 0 and row["status"] == "observed", "lost measured zero")
    with raises(ValueError):
        packet_costs.explain(program, mapping, trials, operation="missing-site")

    damaged = mapping.copy()
    del damaged["payload-copy"]
    partial = packet_costs.explain(program, damaged, trials)
    for path in _rows(partial["paths"]).values():
        site = _rows(path["operations"])["payload-copy"]
        ensure(site["C11"] == {"decision": "unknown"} and all(
            obs["status"] == "unknown" and "count" not in obs for obs in _rows(site["runs"]).values()),
            "missing projection became zero or measured work")
        for run in _rows(path["runs"]).values():
            costs = _row(run["totals"])
            ensure(costs["payload_bytes_copied"] is costs["backing_bytes_read"] is costs["backing_bytes_written"] is None
                   and costs["cleared_bytes"] is not None, "failed to withdraw only dependent costs")

    first, second = trials
    empty = first.runs["successive"]
    extra_read = replace(empty, events=empty.events.replace("end\n", "read 20 86\nend\n"))
    with raises(ValueError, msg="read of the second header went unnoticed"):
        packet_costs.explain(program, mapping, [replace(first, runs={"successive": extra_read})])
    with raises(ValueError):
        packet_costs.explain(program, mapping, [replace(first, runs=second.runs)])
    with raises(ValueError):
        packet_costs.explain(replace(program, source=source + b"\n"), mapping, trials)
    with raises(ValueError):
        packet_costs.explain(replace(program, generated=program.generated + "\n"), mapping, trials)
    success = first.runs["success"]
    for altered in (
        replace(success, events=success.events.replace("clear 7 0\n", "")),
        replace(success, events=success.events.replace("copy 20 4", "copy 21 4")),
        replace(success, events=success.events.replace("check payload-guard 1", "check payload-guard 0", 1)),
        replace(success, events=success.events.replace("locals copy 80\n", "")),
        replace(success, events=success.events.removesuffix("end\n")),
        replace(success, packet=first.runs["bad-checksum"].packet),
    ):
        with raises(ValueError):
            packet_costs.explain(program, mapping, [replace(first, runs={"success": altered})])
    missing = packet_costs.explain(program, mapping, [replace(first, runs={})], path="success")
    path = _rows(missing["paths"])["success"]
    run_id = json_digest(first.build)
    ensure(_rows(path["runs"])[run_id]["status"] == "unknown"
           and "count" not in _rows(_rows(path["operations"])["clear"]["runs"])[run_id],
           "missing observation became zero")


def cases() -> list[Case]:
    return [
        Case("packet cost inputs match the walkthrough", _walkthrough),
        Case("source costs, instrumented C traffic, live storage and stale evidence", _profile, lane="toolchain"),
    ]
