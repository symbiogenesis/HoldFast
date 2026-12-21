# SPDX-License-Identifier: Apache-2.0
"""Measure the [paired HTTP trial](../../docs/language/application-profile.md#rain-gauge-application)."""

import os
import platform
import sqlite3
import subprocess
import time
from contextlib import closing
from datetime import UTC, datetime
from http.client import HTTPConnection
from pathlib import Path
from statistics import median
from typing import TypedDict

from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import canonical_bytes

PAIRS = 30
REQUESTS = 256
WORKLOAD = ((0, 0), (1, 1), (99, 1), (100, 2), (999, 2))
ROWS = [(str(i).encode(), *WORKLOAD[i % len(WORKLOAD)]) for i in range(REQUESTS)]
FRAMES = [(bytes([len(key)]) + key + raw.to_bytes(2), str(band).encode()) for key, raw, band in ROWS]


class Sample(TypedDict):
    pair: int
    server: str
    latency_ns: list[int]
    peak_kib: int
    rows: int


def _requests(port: int) -> list[int]:
    samples: list[int] = []
    with closing(HTTPConnection("127.0.0.1", port, timeout=5)) as connection:
        for body, expected in FRAMES:
            start = time.perf_counter_ns()
            connection.request("POST", "/rain", body=body)
            response = connection.getresponse()
            band = response.read()
            samples.append(time.perf_counter_ns() - start)
            if response.status != 201 or band != expected:
                raise ValueError(f"incorrect rain response to request {len(samples)}")
    return samples


def _sample(node: Path, directory: Path, pair: int, server: str) -> Sample:
    cwd = directory / f"{pair}-{server}"
    cwd.mkdir()
    ready = cwd / "ready"
    command = [
        str(node), "--experimental-strip-types", "--no-warnings",
        str(directory / "tests/fixtures/rain_measure.mts"), server, str(directory / "application.node"),
    ]
    with subprocess.Popen(
        command, cwd=cwd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        text=True, env={"PATH": os.environ["PATH"], "LC_ALL": "C.UTF-8"},
    ) as child:
        try:
            deadline = time.monotonic() + 15
            while not ready.exists():
                if child.poll() is not None:
                    raise ValueError(f"rain server exited during startup: {child.communicate()[1]}")
                if time.monotonic() >= deadline:
                    raise TimeoutError("rain server startup timeout")
                time.sleep(0.01)
            elapsed = _requests(int(ready.read_text(encoding="ascii")))
            stdout, stderr = child.communicate(timeout=15)
        finally:
            if child.poll() is None:
                child.kill()
                child.communicate()
    if child.returncode or stderr:
        raise ValueError(f"rain server failure at pair {pair} ({server}): {stderr}")
    database = (cwd / "trial.sqlite").as_uri() + "?mode=ro"
    with closing(sqlite3.connect(database, uri=True)) as db:
        rows = db.execute("SELECT key, rain, band FROM readings ORDER BY rowid").fetchall()
    if rows != ROWS:
        raise ValueError(f"incorrect rain store at pair {pair} ({server})")
    return Sample(pair=pair, server=server, latency_ns=elapsed, peak_kib=int(stdout), rows=len(rows))


def order(pair: int) -> tuple[str, str]:
    return ("reference", "hosted") if pair % 2 == 0 else ("hosted", "reference")


def summarize(samples: list[Sample]) -> dict[str, object]:
    if len(samples) != 2 * PAIRS:
        raise ValueError("incomplete rain measurement")
    latencies: dict[str, list[int]] = {"reference": [], "hosted": []}
    peak = dict.fromkeys(latencies, 0)
    for index, sample in enumerate(samples):
        pair, position = divmod(index, 2)
        server = order(pair)[position]
        if (type(sample["pair"]) is not int or sample["pair"] != pair or sample["server"] != server
                or type(sample["rows"]) is not int or sample["rows"] != REQUESTS
                or type(sample["peak_kib"]) is not int or sample["peak_kib"] <= 0
                or len(sample["latency_ns"]) != REQUESTS
                or any(type(t) is not int or t <= 0 for t in sample["latency_ns"])):
            raise ValueError(f"invalid rain sample at pair {pair} ({server})")
        latencies[server].extend(sample["latency_ns"])
        peak[server] = max(peak[server], sample["peak_kib"])
    typical = {side: median(values) for side, values in latencies.items()}
    p95 = {side: sorted(values)[(95 * len(values) - 1) // 100] for side, values in latencies.items()}
    latency_ratio = typical["hosted"] / typical["reference"]
    memory_ratio = peak["hosted"] / peak["reference"]
    return {
        "pairs": PAIRS, "requests_per_run": REQUESTS, "median_latency_ns": typical,
        "p95_latency_ns": p95, "max_latency_ns": {side: max(values) for side, values in latencies.items()},
        "peak_server_kib": peak, "latency_ratio": latency_ratio, "peak_ratio": memory_ratio,
        "ratio_limit": 2, "within_limits": latency_ratio <= 2 and memory_ratio <= 2,
    }


def measure(node: Path, directory: Path, qualification: dict[str, object]) -> dict[str, object]:
    started = datetime.now(UTC).isoformat()
    samples = [_sample(node, directory, pair, server) for pair in range(PAIRS) for server in order(pair)]
    return {
        "schema": 1, "started": started, "finished": datetime.now(UTC).isoformat(),
        "kernel": platform.release(), "machine": platform.machine(), "processor": platform.processor(),
        "python": platform.python_version(), "sqlite_reader": sqlite3.sqlite_version,
        "clock": time.get_clock_info("perf_counter").implementation, "cpu_count": os.cpu_count(),
        "qualification": qualification, "qualification_sha256": sha256_bytes(canonical_bytes(qualification)),
        "runner_sha256": file_sha256(Path(__file__)),
        "server_sha256": file_sha256(directory / "tests/fixtures/rain_measure.mts"),
        "summary": summarize(samples),
        "samples": [
            {**sample, "sum_ns": sum(sample["latency_ns"]), "median_ns": median(sample["latency_ns"])}
            for sample in samples
        ],
    }
