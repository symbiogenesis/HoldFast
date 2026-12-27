# SPDX-License-Identifier: Apache-2.0
"""Offline qualification of a pinned independent Perfetto trace importer."""

import copy
import csv
import json
import subprocess
import tempfile
from io import StringIO
from pathlib import Path
from typing import cast

from toolchain import compiler_trace as trace
from toolchain.hashing import DigestLimitError, digest_stream, file_sha256
from toolchain.jsonutil import json_digest

RELEASE = "v60.0"
REVISION = "94182a3dcb832f85f16f14f5788e9e93e4b5425e"
PINS = {
    "windows-amd64": "3227674c9abb7338a6e2480dc887b09bb0d9dc8fd7a4ec840c8684e747327f4e",
    "linux-amd64": "57f1f64decc7be0b8251d9ad15e2917efbb737c0ca7b320ad3211a419f3f20cf",
    "linux-arm64": "eb0f338765532d24d7509f2551d5c7cb315f11e67bae3906cd4c9e87aa98f9cc",
}
MAX_READER_BYTES = 20_000_000
MAX_OUTPUT_BYTES = 65_536
MAX_REPORT_BYTES = 524_288
TIMEOUT_SECONDS = 30
SOURCE = b"module Timed; public Nat Twice(Nat x) => x + x;"
FIXTURE_PRODUCER = "a" * 64
SLICES_SQL = (
    "SELECT s.name, s.ts, s.dur, s.depth, t.tid, p.pid FROM slice s "
    "JOIN thread_track tt ON tt.id = s.track_id JOIN thread t ON t.utid = tt.utid "
    "JOIN process p ON p.upid = t.upid ORDER BY s.ts, s.depth"
)
COUNTERS_SQL = (
    "SELECT t.name, c.ts, CAST(c.value AS INT) AS value FROM counter c "
    "JOIN counter_track t ON t.id = c.track_id ORDER BY c.ts, t.name"
)
EXPECTED_SLICES = [
    ["name", "ts", "dur", "depth", "tid", "pid"],
    ["compile", "0", "13000", "0", "1", "1"],
    ["parse", "2000", "5000", "1", "1", "1"],
    ["checked-parse", "3000", "1000", "2", "1", "1"],
    ["syntax-decode", "5000", "1000", "2", "1", "1"],
    ["elaborate-and-emit", "8000", "3000", "1", "1", "1"],
    ["declaration", "9000", "1000", "2", "1", "1"],
]
EXPECTED_COUNTERS = [
    ["name", "ts", "value"],
    ["source_bytes bytes", "1000", "47"],
    ["gallina_bytes bytes", "12000", "48"],
]
PURE_QUERIES = {"slices": (SLICES_SQL, EXPECTED_SLICES), "counters": (COUNTERS_SQL, EXPECTED_COUNTERS)}
NEGATIVE_CONTROLS = ("stale-source", "stale-producer", "missing-phase", "crossing-span",
                     "negative-timestamp", "dropped-events", "cancelled")
type Object = dict[str, object]


def reader_identity(executable: Path) -> Object:
    """Refuse unreviewed bytes before executing the externally provisioned reader."""
    with executable.open("rb") as stream:
        try:
            digest, _ = digest_stream(stream, limit=MAX_READER_BYTES)
        except DigestLimitError as error:
            raise ValueError("trace reader exceeds executable byte limit") from error
    for target, expected in PINS.items():
        if digest == expected:
            return {"release": RELEASE, "revision": REVISION, "target": target, "sha256": digest}
    raise ValueError("trace reader does not match a pinned Perfetto executable")


def harness_identity() -> str:
    root = Path(__file__).resolve().parent
    modules = ("atomic.py", "compiler_trace.py", "hashing.py", "jsonutil.py", "trace_viewer.py", "cli/holdfast.py")
    return json_digest({name: file_sha256(root / name) for name in modules})


def check_current(executable: Path, report: Object) -> None:
    if (reader_identity(executable) != report["reader"]
            or harness_identity() != report["harness_sha256"]):
        raise ValueError("reader or qualification harness changed before publication")


def decode(raw: bytes) -> Object:
    """Decode a bounded retained receipt, refusing duplicates and deep objects."""
    if len(raw) > MAX_REPORT_BYTES:
        raise ValueError("trace viewer report exceeds byte limit")
    return trace.decode(raw)


def _validate_transcript(value: object) -> Object:
    if not isinstance(value, dict) or set(value) != {"stdout", "stderr", "returncode"}:
        raise ValueError("invalid retained reader transcript")
    transcript = cast("Object", value)
    if type(transcript["returncode"]) is not int or transcript["returncode"] != 0:
        raise ValueError("retained reader did not complete successfully")
    for field in ("stdout", "stderr"):
        output = transcript[field]
        if not isinstance(output, str) or len(output.encode("utf-8")) > MAX_OUTPUT_BYTES:
            raise ValueError("invalid or oversized retained reader output")
    return transcript


def validate(document: object, executable: Path) -> Object:
    """Check retained observations for staleness and consistency against current identities.
    Transcript authentication and fresh observations require separate evidence.
    """
    report_fields = {"schema", "scope", "accepted", "reader", "harness_sha256", "version", "trace",
              "source", "producer_sha256", "negative_controls", "queries", "binding_sha256"}
    if (not isinstance(document, dict) or set(document) != report_fields
            or len(json.dumps(document).encode("utf-8")) > MAX_REPORT_BYTES):
        raise ValueError("unsupported or oversized trace viewer report")
    report = cast("Object", document)
    report_without_binding = {key: value for key, value in report.items() if key != "binding_sha256"}
    if report["binding_sha256"] != json_digest(report_without_binding):
        raise ValueError("trace viewer report binding mismatch")
    if (type(report["schema"]) is not int or report["schema"] != 1
            or report["scope"] != "pure-trace-independent-importer" or report["accepted"] is not True
            or report["source"] != SOURCE.decode("ascii")
            or report["producer_sha256"] != FIXTURE_PRODUCER):
        raise ValueError("unsupported trace viewer qualification subject or outcome")
    check_current(executable, report)
    trace.validate(report["trace"], SOURCE, FIXTURE_PRODUCER)
    fixture = cast("Object", report["trace"])
    if (fixture["traceEvents"] != _fixture()["traceEvents"]
            or report["negative_controls"] != list(NEGATIVE_CONTROLS)
            or _negative_controls(fixture) != list(NEGATIVE_CONTROLS)):
        raise ValueError("retained fixture or negative controls disagree with qualification")
    check_version(report["version"])
    check_queries(report["queries"], PURE_QUERIES)
    check_current(executable, report)
    return report


def _fixture() -> Object:
    ticks_ns = iter(range(1_000_000, 1_020_000, 1000))
    recorder = trace.Recorder(clock=ticks_ns.__next__)
    with recorder.span("compile"):
        recorder.counter("source_bytes", len(SOURCE))
        with recorder.span("parse"):
            with recorder.span("checked-parse"):
                pass
            with recorder.span("syntax-decode"):
                pass
        with recorder.span("elaborate-and-emit"), recorder.declaration("Twice", "function", 1, 26):
            pass
        recorder.counter("gallina_bytes", 48)
    return recorder.export(SOURCE, FIXTURE_PRODUCER, outcome="success")


def _negative_controls(document: Object) -> list[str]:
    rejected_controls: list[str] = []
    for name in NEGATIVE_CONTROLS:
        modified_trace = copy.deepcopy(document)
        manifest = cast("Object", modified_trace["holdfast"])
        events = cast("list[Object]", modified_trace["traceEvents"])
        source, producer = SOURCE, FIXTURE_PRODUCER
        if name == "stale-source":
            source += b" "
        elif name == "stale-producer":
            producer = "b" * 64
        elif name == "missing-phase":
            events[2]["name"] = "elaborate-and-emit"
        elif name == "crossing-span":
            events[2]["dur"] = 100
        elif name == "negative-timestamp":
            events[2]["ts"] = -1
        elif name == "dropped-events":
            manifest.update(dropped_events=1, complete=False)
        else:
            manifest.update(outcome="cancelled", complete=False)
        manifest.pop("binding_sha256")
        manifest["binding_sha256"] = json_digest(modified_trace)
        try:
            trace.validate(modified_trace, source, producer)
        except ValueError:
            rejected_controls.append(name)
        else:
            raise ValueError(f"trace handoff accepted negative control: {name}")
    return rejected_controls


def _run(executable: Path, arguments: list[str]) -> Object:
    try:
        result = subprocess.run([str(executable), *arguments], stdin=subprocess.DEVNULL,
                                capture_output=True, check=False, timeout=TIMEOUT_SECONDS)
    except subprocess.SubprocessError as error:
        raise ValueError("independent trace reader timed out or could not finish") from error
    if (result.returncode or len(result.stdout) > MAX_OUTPUT_BYTES
            or len(result.stderr) > MAX_OUTPUT_BYTES):
        raise ValueError("independent trace reader failed or exceeded output bounds")
    return {"stdout": result.stdout.decode("utf-8", errors="strict"),
            "stderr": result.stderr.decode("utf-8", errors="strict"), "returncode": result.returncode}


def _parse_csv_rows(transcript: Object) -> list[list[str]]:
    try:
        return list(csv.reader(StringIO(cast("str", transcript["stdout"])), strict=True))
    except csv.Error as error:
        raise ValueError("malformed independent reader CSV") from error


type Queries = dict[str, tuple[str, list[list[str]]]]


def read_queries(executable: Path, document: Object, queries: Queries) -> Object:
    """Import the trace and retain each exact query, transcript and parsed result."""
    query_results: Object = {}
    with tempfile.TemporaryDirectory(prefix="holdfast-trace-viewer-") as temporary:
        trace_path = Path(temporary) / "fixture.json"
        trace_path.write_text(json.dumps(document), encoding="utf-8")
        for name, (sql, _) in queries.items():
            transcript = _run(executable, ["query", "--format", "csv", str(trace_path), sql])
            query_results[name] = {"sql": sql, "transcript": transcript, "rows": _parse_csv_rows(transcript)}
    check_queries(query_results, queries)
    return query_results


def check_queries(queries: object, expected: Queries) -> None:
    if not isinstance(queries, dict) or set(queries) != set(expected):
        raise ValueError("invalid retained reader queries")
    for name, (expected_sql, expected_rows) in expected.items():
        query = queries[name]
        if (not isinstance(query, dict) or set(query) != {"sql", "transcript", "rows"}
                or query["sql"] != expected_sql or query["rows"] != expected_rows
                or _parse_csv_rows(_validate_transcript(query["transcript"])) != expected_rows):
            raise ValueError("independent reader disagrees with expected query observations")


def check_version(version: object) -> None:
    stdout = cast("str", _validate_transcript(version)["stdout"])
    banner = stdout.replace("\r\n", "\n").partition("\n")[0]
    prefix = f"Perfetto {RELEASE}-"
    suffix = f" ({REVISION})"
    short_revision = banner.removeprefix(prefix).removesuffix(suffix)
    if banner != f"{prefix}{short_revision}{suffix}" or len(short_revision) < 7 or not REVISION.startswith(short_revision):
        raise ValueError("independent reader version disagrees with its pinned release")


def qualify(executable: Path) -> Object:
    """Validate the deterministic fixture, then compare its independent nanosecond rows
    with an existing pinned importer supplied by the caller.
    """
    executable = executable.resolve(strict=True)
    reader, harness_sha256 = reader_identity(executable), harness_identity()
    fixture_trace = _fixture()
    trace.validate(fixture_trace, SOURCE, FIXTURE_PRODUCER)
    rejected_controls = _negative_controls(fixture_trace)
    version_transcript = _run(executable, ["--version"])
    check_version(version_transcript)
    queries = read_queries(executable, fixture_trace, PURE_QUERIES)
    if reader_identity(executable) != reader or harness_identity() != harness_sha256:
        raise ValueError("reader or qualification harness changed during qualification")
    report: Object = {
        "schema": 1, "scope": "pure-trace-independent-importer", "accepted": True,
        "reader": reader, "harness_sha256": harness_sha256, "version": version_transcript,
        "trace": fixture_trace, "source": SOURCE.decode("ascii"), "producer_sha256": FIXTURE_PRODUCER,
        "negative_controls": rejected_controls,
        "queries": queries,
    }
    report["binding_sha256"] = json_digest(report)
    return report
