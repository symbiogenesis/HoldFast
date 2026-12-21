# SPDX-License-Identifier: Apache-2.0
"""Replay [application maintenance](../../docs/language/application-profile.md#application-maintenance-comparison)."""

import difflib
import json
import os
import platform
import sqlite3
import subprocess
import time
from contextlib import closing
from datetime import UTC, datetime
from pathlib import Path
from statistics import median
from typing import TypedDict, cast

from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import canonical_bytes, unique_object
from toolchain.rain_measurement import order
from toolchain.source_file import SourceFile

PAIRS = 5
STAGES = ("base", "broken", "helper", "stale", "upgrade")
DIAGNOSTICS = {
    "broken": {"diagnostic": "key is not defined", "line": 5},
    "stale": {"diagnostic": "obsolete store import", "line": 1},
}
FROZEN = {
    "reference": "de3b5a5a9dd839ec66b64c631c2178dcc760d030a25b80ba31f627ce9e0846fa",
    "hosted": "21a533056f5df40ffd455aa40de0cac5d3a534273ca353edd0d81df91b537312",
}
type Rows = list[tuple[bytes, int, int]]


class Sample(TypedDict):
    pair: int
    side: str
    stage: str
    started: str
    install_or_edit_ns: int
    feedback_ns: int
    batch_ns: int
    feedback: dict[str, object]
    interruption: dict[str, object] | None
    restart: dict[str, object] | None
    rows: int


def _replace(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise ValueError(f"missing or ambiguous application edit site: {old}")
    return text.replace(old, new)


def variants(source: bytes, side: str) -> dict[str, str]:
    """Keep each server's original HTTP, binding, classification and deduplication paths."""
    if sha256_bytes(source) != FROZEN[side]:
        raise ValueError(f"changed frozen {side} application")
    hosted = side == "hosted"
    statement, result = ("write", "result") if hosted else ("insert", "band")
    declaration = f"const {statement} = db.prepare("
    text = source.decode()
    line = next(line.strip() for line in text.splitlines() if declaration in line)
    expression = line.removeprefix(f"const {statement} = ").removesuffix(";")
    text = _replace(text, line, f"const {statement} = watch(db, {expression});")
    call = f"{statement}.run(key, rain, {result})"
    if hosted:
        text = _replace(text, "catch {", "catch (error) {\n                    failed(error);")
    else:
        text = _replace(text, call + ";", (
            "try {\n"
            f"            {call};\n"
            "        } catch (error) {\n"
            "            failed(error);\n"
            '            return send(503, "Indeterminate");\n'
            "        }"
        ))
    imports = 'import { store } from "./store.mts";\nimport { watch, failed } from "./watch.mts";\n'
    base = imports + _replace(text, call, f"store({statement}, key, rain, {result})")
    if hosted:
        text = _replace(text, 'request.on("end", () =>', 'request.on("end", async () =>')
    helper = (
        'import type { StatementSync } from "node:sqlite";\n'
        "async function persist(statement: StatementSync, key: Uint8Array, rain: number, band: number) {\n"
        "    return store(statement, key, rain, band);\n"
        "}\n"
    )
    extracted = imports + helper + _replace(text, call, f"await persist({statement}, key, rain, {result})")
    broken = _replace(extracted, "key: Uint8Array", "id: Uint8Array")
    upgraded = _replace(extracted, "import { store }", "import { append }")
    upgraded = _replace(upgraded, "store(statement, key, rain, band)", "append(statement, {key, rain, band})")
    return {"base": base, "broken": broken, "helper": extracted, "stale": extracted, "upgrade": upgraded}


def _run(node: Path, cwd: Path, side: str, stage: str, mode: str) -> dict[str, object]:
    process = subprocess.run(
        [str(node), "--experimental-strip-types", "--no-warnings", "trial.mts", side, stage, mode],
        cwd=cwd, text=True, capture_output=True, check=False, timeout=30,
        env={"PATH": os.environ["PATH"], "LC_ALL": "C.UTF-8"},
    )
    if process.returncode or process.stderr:
        raise ValueError(f"{cwd.name}/{stage}/{mode}: {process.returncode}: {process.stderr}")
    reply = json.loads(process.stdout, object_pairs_hook=unique_object)
    if not isinstance(reply, dict):
        raise TypeError("missing application observations")
    return cast("dict[str, object]", reply)


def _verify(cwd: Path, rows: Rows) -> None:
    uri = (cwd / "readings.sqlite").as_uri() + "?mode=ro"
    with closing(sqlite3.connect(uri, uri=True)) as db:
        actual = db.execute("SELECT key, rain, band FROM readings ORDER BY rowid").fetchall()
    if actual != rows:
        raise ValueError(f"incorrect durable effects in {cwd.name}: {actual} != {rows}")


def _trial(
    node: Path, cwd: Path, pair: int, side: str, programs: dict[str, str], inputs: dict[str, bytes], addon: str,
) -> list[Sample]:
    rows: Rows = []
    samples: list[Sample] = []
    for stage, server in programs.items():
        started = datetime.now(UTC).isoformat()
        start = time.monotonic_ns()
        if stage == "base":
            cwd.mkdir()
            if side == "hosted":
                module = cwd / "application.node"
                module.write_bytes((cwd.parent / "application.node").read_bytes())
                if file_sha256(module) != addon:
                    raise ValueError("stale installed add-on")
            (cwd / "watch.mts").write_bytes(inputs["rain_watch.mts"])
            (cwd / "trial.mts").write_bytes(inputs["rain_maintenance.mts"])
            (cwd / "store.mts").write_bytes(inputs["rain_store_v1.mts"])
        if stage == "stale":
            (cwd / "store.mts").write_bytes(inputs["rain_store_v2.mts"])
        else:
            (cwd / "server.mts").write_text(server, encoding="utf-8")
        edited = time.monotonic_ns()
        feedback = _run(node, cwd, side, stage, "smoke")
        stamp = feedback.pop("stamp")
        if type(stamp) is not int or not edited < stamp <= time.monotonic_ns():
            raise ValueError("incompatible guest and host monotonic clocks")
        interruption = restart = None
        if stage not in DIAGNOSTICS:
            rows.append(((stage + "-ok").encode(), 100, 2))
            _verify(cwd, rows)
            interruption = _run(node, cwd, side, stage, "interrupt")
            prefix = stage[0] + "-"
            rows.extend(((prefix + cut).encode(), 100, 2) for cut in ("queued", "writing", "committed"))
            rows.append(((prefix + "live").encode(), 0, 0))
            _verify(cwd, rows)
            restart = _run(node, cwd, side, stage, "recover")
            rows.append(((stage + "-after").encode(), 1, 1))
        _verify(cwd, rows)
        samples.append(Sample(
            pair=pair, side=side, stage=stage, started=started,
            install_or_edit_ns=edited - start, feedback_ns=stamp - edited, batch_ns=time.monotonic_ns() - start,
            feedback=feedback, interruption=interruption, restart=restart, rows=len(rows),
        ))
    return samples


def _stats(values: list[int]) -> dict[str, float]:
    return {"median": median(values), "p95": sorted(values)[(95 * len(values) - 1) // 100], "max": max(values)}


def summarize(samples: list[Sample]) -> dict[str, object]:
    expected = [(pair, side, stage) for pair in range(PAIRS) for side in order(pair) for stage in STAGES]
    if len(samples) != len(expected):
        raise ValueError("incomplete maintenance workload")
    for item, (pair, side, stage) in zip(samples, expected, strict=True):
        if type(item["pair"]) is not int or (item["pair"], item["side"], item["stage"]) != (pair, side, stage):
            raise ValueError("wrong application maintenance order")
        edit, feedback, batch = item["install_or_edit_ns"], item["feedback_ns"], item["batch_ns"]
        if any(type(t) is not int or t <= 0 for t in (edit, feedback, batch)) or edit + feedback > batch:
            raise ValueError("invalid application duration")
        if type(item["rows"]) is not int or item["rows"] != 6 * (1 + STAGES.index(stage) // 2):
            raise ValueError("missing durable reading")
        if stage in DIAGNOSTICS:
            if (canonical_bytes(item["feedback"]) != canonical_bytes(DIAGNOSTICS[stage])
                    or item["interruption"] is not None or item["restart"] is not None):
                raise ValueError("missing intended application diagnostic")
            continue
        prefix = stage[0] + "-"
        checkpoints = ("queued", "writing", "committed")
        trace = [
            prefix + key + "/" + point for key in (*checkpoints, "abort", "live")
            for point in checkpoints if (key, point) != ("abort", "committed")
        ]
        frames = [len(prefix + key) + 3 for key in (*checkpoints, "abort", "live")]
        interruption = {
            "events": [*trace, "database closed"], "timeout": "writing",
            "rollback": True, "calibration": side == "hosted",
            "transfers": {
                "callbacks": len(frames) + 1 if side == "hosted" else 0,
                "submittedBytes": sum(frames) + frames[-1] if side == "hosted" else 0,
                "returnedBytes": sum(frames) + len(frames) if side == "hosted" else 0,
                "records": len(frames) if side == "hosted" else 0,
            },
        }
        observed = [item["feedback"], item["restart"], item["interruption"]]
        required = [{"status": 201}, {"reconciled": 3, "conflict": True, "reuse": True}, interruption]
        if canonical_bytes(observed) != canonical_bytes(required):
            raise ValueError("incorrect application recovery")
    durations = {
        side: {
            stage: _stats([s["feedback_ns"] for s in samples if s["stage"] == stage and s["side"] == side])
            for stage in STAGES
        }
        for side in FROZEN
    }
    limit = 2_000_000_000
    return {
        "pairs": PAIRS, "feedback_ns": durations,
        "installation_ns": {
            side: _stats([s["install_or_edit_ns"] for s in samples if s["side"] == side and s["stage"] == "base"])
            for side in FROZEN
        },
        "diagnostic_limit_ns": limit,
        "within_limits": all(side[stage]["p95"] <= limit for side in durations.values() for stage in DIAGNOSTICS),
    }


def _edits(before: str, after: str) -> dict[str, object]:
    changes = list(difflib.unified_diff(before.splitlines(), after.splitlines(), lineterm=""))
    return {
        "sha256": sha256_bytes(after.encode()), "diff": changes,
        "insertions": sum(line.startswith("+") for line in changes[2:]),
        "deletions": sum(line.startswith("-") for line in changes[2:]),
    }


def compare(
    node: Path, directory: Path, qualification: dict[str, object], addon: str, extra: list[SourceFile],
) -> dict[str, object]:
    inputs = {s.path.name: s.data for s in extra}
    sources = {
        "reference": (directory / "tests/fixtures/rain_reference.mts").read_bytes(),
        "hosted": (directory / "toolchain/rain_host.mts").read_bytes(),
    }
    programs = {side: variants(source, side) for side, source in sources.items()}
    edits: dict[str, object] = {}
    for side, source in sources.items():
        previous = source.decode()
        for stage, text in programs[side].items():
            edits[f"{side}/{stage}"] = _edits(previous, text)
            previous = text
    edits["storage"] = _edits(inputs["rain_store_v1.mts"].decode(), inputs["rain_store_v2.mts"].decode())
    samples = [
        sample for pair in range(PAIRS) for side in order(pair)
        for sample in _trial(node, directory / f"{pair}-{side}", pair, side, programs[side], inputs, addon)
    ]
    return {
        "schema": 1, "qualification": qualification,
        "qualification_sha256": sha256_bytes(canonical_bytes(qualification)),
        "sources": {name: sha256_bytes(data) for name, data in inputs.items()},
        "system": platform.platform(), "python": platform.python_version(), "sqlite_reader": sqlite3.sqlite_version,
        "clock": time.get_clock_info("monotonic").implementation,
        "edits": edits, "summary": summarize(samples), "samples": samples,
    }
