# SPDX-License-Identifier: Apache-2.0
"""Independent [walkthrough](../../docs/tooling/packet-walkthrough.md) totals and cost evidence controls."""

import json
import re
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from dataclasses import replace
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import packet_costs
from toolchain.cli import holdfast_parser
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest
from toolchain.packet_costs import Program, Row, Trial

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


def _ratchet(program: Program, trials: list[Trial], directory: Path) -> None:
    baseline = directory / "baseline.json"
    source = directory / "candidate.hf"
    source.write_bytes(program.source)

    def cli(*args: str, status: int = 0) -> Row:
        with redirect_stderr(err := StringIO()), redirect_stdout(out := StringIO()):
            code = holdfast_parser.main(["packet-costs", "--source", str(source), *args])
        ensure(code == status, f"unexpected packet cost result {code} {err.getvalue()}")
        return _row(json.loads(out.getvalue())) if out.getvalue() else {}

    def updated(report: Row) -> bytes:
        report.pop("evidence_sha256")
        report["evidence_sha256"] = json_digest(report)
        return json.dumps(report).encode()

    with (patch.object(packet_costs, "prepare", return_value=program),
          patch.object(packet_costs.math_inspection, "current_producer",
                       return_value={"version": program.binding["producer_sha256"]}),
          patch.object(packet_costs, "observe", return_value=trials)):
        saved = cli("--save-baseline", str(baseline))
        ensure(saved == json.loads(baseline.read_bytes()), "saved a different packet cost report")
        result = cli("--ratchet", str(baseline))
        ensure(result["status"] == "passed" and result["changes"] == [] and result["current"] == saved,
               "a repeated walkthrough regressed")
        cli("--save-baseline", str(baseline), "--path", "success", status=1)
        cli("--ratchet", str(baseline), "--operation", "disjoint", status=1)
        ensure(saved == json.loads(baseline.read_bytes()), "a partial report replaced a complete baseline")
        cli("--save-baseline", str(source), status=1)
        limit = baseline.stat().st_size - 1
        previous_bytes = json.dumps(saved).encode()
        baseline.write_bytes(previous_bytes)
        with patch.object(packet_costs, "MAX_BASELINE_BYTES", limit):
            cli("--save-baseline", str(baseline), status=1)
        ensure(baseline.read_bytes() == previous_bytes, "an oversized report replaced the saved baseline")

        # Keep the path totals equal. Previously the first guard ran twice and the second never ran.
        changed = deepcopy(saved)
        short = _rows(changed["paths"])["short-header"]
        for name, events in (("dst-min", ["check dst-min 0"] * 2), ("pkt-min", [])):
            op = _rows(short["operations"])[name]
            for row in (_row(op["source"]), *_rows(op["runs"]).values()):
                row.update(count=len(events), events=events)
        baseline.write_bytes(updated(changed))
        result = cli("--ratchet", str(baseline), status=1)
        ensure(result["status"] == "regressed" and result["accepted"] is False
               and result["changes"] == [
                   {"path": "short-header", "optimization": opt, "metric": f"operations.{name}",
                    "baseline": 1 - delta, "current": 1, "delta": delta}
                   for opt in ("-O0", "-O2") for name, delta in (("dst-min", -1), ("pkt-min", 1))
               ], "site regression was offset by a saving elsewhere")

        # A different build identity from another revision must still pair by optimization.
        revised = replace(program, binding={**program.binding, "producer_sha256": "f" * 64})
        revised_trials = []
        for trial in trials:
            build = {**trial.build, "input_sha256": json_digest(revised.binding)}
            runs = {k: replace(v, build_id=json_digest(build)) for k, v in trial.runs.items()}
            revised_trials.append(replace(trial, build=build, runs=runs))
        old = packet_costs.explain(revised, packet_costs.mappings(revised), revised_trials)
        builds = _rows(old["builds"])
        opt = next(k for k, b in builds.items() if cast("list[str]", b["command"])[2] == "-O2")
        path = _rows(old["paths"])["success"]
        store = _row(_rows(path["runs"])[opt]["storage"])
        for size, status in ((74, 0), (72, 1)):
            _row(store["locals"])["validator"] = size
            store["peak_live"] = 329 - 73 + size
            baseline.write_bytes(updated(old))
            result = cli("--ratchet", str(baseline), status=status)
            ensure(result["changes"] == [
                {"path": "success", "optimization": "-O2", "metric": f"storage.{metric}",
                 "baseline": current + size - 73, "current": current, "delta": 73 - size}
                for metric, current in (("locals.validator", 73), ("peak_live", 329))
            ], "per-build storage comparison changed")

        # Even correctly re-digested reports must cover every observation, including measured zero.
        bad = deepcopy(saved)
        path = _rows(bad["paths"])["successive"]
        site = _rows(path["operations"])["payload-copy"]
        run = next(iter(_rows(site["runs"]).values()))
        for row, key, value in (
            (run, "count", False), (run, "status", "unknown"), (site, "unit", "checks"),
            (path, "packet_hex", ""), (path, "runs", {}), (path, "operations", {}),
            (_row(path["source_totals"]), "payload_bytes_copied", None),
            (bad, "paths", {}), (bad, "builds", {}), (bad, "schema", 2), (bad, "map_sha256", "0" * 64),
            (next(iter(_rows(path["runs"]).values())), "trace_sha256", None),
        ):
            previous = row[key]
            row[key] = value
            with raises(ValueError, msg=f"accepted incompatible baseline {key}"):
                packet_costs.inspect(ROOT, program.source, ratchet=updated(bad))
            row[key] = previous
        for raw in (b'{"schema":1,"schema":1}', b"[" * 40, b"{}", json.dumps(bad).encode()):
            with raises(ValueError):
                packet_costs.inspect(ROOT, program.source, ratchet=raw)


def _profile() -> None:
    source = (ROOT / "examples/first_slice.hf").read_bytes()
    program = packet_costs.prepare(ROOT, source)
    mapping = packet_costs.mappings(program)
    trials = packet_costs.observe(program)
    with TemporaryDirectory() as temporary:
        _ratchet(program, trials, Path(temporary))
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
