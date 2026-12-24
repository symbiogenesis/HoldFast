# SPDX-License-Identifier: Apache-2.0
"""Explicitly selected Chromium browser qualification of the offline trace viewer."""

import base64
import hashlib
import json
import re
import subprocess
import tempfile
from html.parser import HTMLParser
from pathlib import Path
from typing import cast, override

from toolchain import compiler_trace, trace_html, trace_viewer
from toolchain.hashing import DigestLimitError, digest_stream, file_sha256, sha256_bytes
from toolchain.jsonutil import json_digest, unique_object

MAX_EXECUTABLE_BYTES = 512 * 1024 * 1024
MAX_OUTPUT_BYTES = 2_097_152
TIMEOUT_SECONDS = 30
_SHA256 = re.compile(r"[0-9a-f]{64}\Z")
type Object = dict[str, object]
_LAYOUT_PROBE_SCRIPT = """
const svg = document.querySelector('svg');
const timelineBounds = svg.getBoundingClientRect();
const roundPixels = value => Math.round(value * 1000) / 1000;
const spans = [...svg.querySelectorAll('g')].map(group => {
  const bar = group.querySelector('rect');
  const bounds = bar.getBoundingClientRect();
  return [group.dataset.name, Number(group.dataset.start), Number(group.dataset.duration),
    Number(group.dataset.depth), roundPixels(bounds.x - timelineBounds.x), roundPixels(bounds.y - timelineBounds.y),
    roundPixels(bounds.width), roundPixels(bounds.height), getComputedStyle(bar).fill, group.tabIndex];
});
const counters = [...document.querySelectorAll('#counters tbody tr')].map(
  row => [...row.cells].map(cell => cell.textContent));
const filter = document.getElementById('filter');
filter.value = 'twice'; filter.dispatchEvent(new Event('input'));
const visibleRows = [...document.querySelectorAll('#spans tbody tr')].filter(row => !row.hidden);
const result = {width: roundPixels(timelineBounds.width), spans, counters,
  visible: visibleRows.map(row => row.cells[1].textContent),
  titles: [...svg.querySelectorAll('title')].map(title => title.textContent)};
const report = document.createElement('pre'); report.id = 'holdfast-browser-observation';
report.textContent = JSON.stringify(result); document.body.append(report);
"""
EXPECTED: Object = {
    "width": 1000,
    "spans": [
        ["compile", 0, 13, 0, 0, 0, 1000, 36, "rgb(53, 105, 168)", 0],
        ["parse", 2, 5, 1, 153.846, 44, 384.615, 36, "rgb(50, 121, 109)", 0],
        ["checked-parse", 3, 1, 2, 230.769, 88, 76.923, 36, "rgb(128, 92, 166)", 0],
        ["syntax-decode", 5, 1, 2, 384.615, 88, 76.923, 36, "rgb(128, 92, 166)", 0],
        ["elaborate-and-emit", 8, 3, 1, 615.385, 44, 230.769, 36, "rgb(50, 121, 109)", 0],
        ["declaration", 9, 1, 2, 692.308, 88, 76.923, 36, "rgb(128, 92, 166)", 0],
    ],
    "counters": [["source_bytes", "1", "47"], ["gallina_bytes", "12", "48"]],
    "visible": ["declaration: function Twice at 1:26"],
    "titles": [
        "compile | 0 us + 13 us | synchronous host worker 1:1",
        "parse | 2 us + 5 us | synchronous host worker 1:1",
        "checked-parse | 3 us + 1 us | synchronous host worker 1:1",
        "syntax-decode | 5 us + 1 us | synchronous host worker 1:1",
        "elaborate-and-emit | 8 us + 3 us | synchronous host worker 1:1",
        "declaration | 9 us + 1 us | function Twice at 1:26",
    ],
}


def browser_identity(executable: Path, expected: str) -> str:
    if not isinstance(expected, str) or _SHA256.fullmatch(expected) is None:
        raise ValueError("browser SHA-256 must be explicitly selected")
    with executable.open("rb") as stream:
        try:
            digest, _ = digest_stream(stream, limit=MAX_EXECUTABLE_BYTES)
        except DigestLimitError as error:
            raise ValueError("browser executable exceeds byte limit") from error
    if digest != expected:
        raise ValueError("browser executable differs from selected SHA-256")
    return expected


class _BrowserObservationParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.in_observation = False
        self.json_fragments: list[str] = []
        self.observation_count = 0

    @override
    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag == "pre" and ("id", "holdfast-browser-observation") in attrs:
            self.observation_count += 1
            self.in_observation = True

    @override
    def handle_endtag(self, tag: str) -> None:
        if tag == "pre":
            self.in_observation = False

    @override
    def handle_data(self, data: str) -> None:
        if self.in_observation:
            self.json_fragments.append(data)


def read_observation(raw: bytes) -> object:
    if len(raw) > MAX_OUTPUT_BYTES:
        raise ValueError("browser DOM exceeds byte limit")
    parser = _BrowserObservationParser()
    parser.feed(raw.decode("utf-8", errors="strict"))
    if parser.observation_count != 1:
        raise ValueError("browser did not render the qualification probe")
    return json.loads("".join(parser.json_fragments), object_pairs_hook=unique_object)


def observe(raw: bytes) -> Object:
    result = read_observation(raw)
    if json.dumps(result, sort_keys=True, allow_nan=False) != json.dumps(EXPECTED, sort_keys=True):
        raise ValueError("browser layout, styles, filter, source details or counters disagree")
    return cast("Object", result)


def _fixture() -> str:
    artifact = trace_html.render(trace_viewer._fixture(), trace_viewer.SOURCE,
                                 trace_viewer.FIXTURE_PRODUCER)
    probe_hash = base64.b64encode(hashlib.sha256(_LAYOUT_PROBE_SCRIPT.encode()).digest()).decode()
    artifact = artifact.replace("'; base-uri", f"' 'sha256-{probe_hash}'; base-uri")
    return artifact.replace("</body>", f"<script>{_LAYOUT_PROBE_SCRIPT}</script></body>")


def harness_identity() -> str:
    modules = (Path(__file__), Path(trace_html.__file__), Path(trace_viewer.__file__),
               Path(compiler_trace.__file__), Path(__file__).with_name("jsonutil.py"),
               Path(__file__).with_name("hashing.py"), Path(__file__).with_name("atomic.py"),
               Path(__file__).parent / "cli" / "holdfast.py")
    return sha256_bytes(json.dumps({path.name: file_sha256(path) for path in modules}, sort_keys=True).encode())


def check_current(executable: Path, expected: str, report: Object) -> None:
    browser_identity(executable, expected)
    if (report["browser_sha256"] != expected or report["viewer_sha256"] != trace_html.identity()
            or report["harness_sha256"] != harness_identity()):
        raise ValueError("browser, viewer or qualification harness changed before publication")


def dump_dom(executable: Path, profile: Path, url: str, *, virtual_time_ms: int = 1000,
             extra_args: tuple[str, ...] = ()) -> subprocess.CompletedProcess[bytes]:
    try:
        completed = subprocess.run([
            str(executable), "--headless", "--disable-gpu", "--no-first-run",
            "--no-default-browser-check", "--disable-background-networking", "--disable-extensions",
            "--dump-dom", f"--virtual-time-budget={virtual_time_ms}", "--window-size=1280,800",
            f"--user-data-dir={profile}", *extra_args, url,
        ], stdin=subprocess.DEVNULL, capture_output=True, check=False, timeout=TIMEOUT_SECONDS)
    except subprocess.SubprocessError as error:
        raise ValueError("browser qualification did not finish within its bound") from error
    if (completed.returncode or len(completed.stdout) > MAX_OUTPUT_BYTES
            or len(completed.stderr) > MAX_OUTPUT_BYTES):
        raise ValueError("browser failed or exceeded output bounds")
    return completed


def qualify(executable: Path, expected: str) -> Object:
    """Run a caller-pinned existing Chromium browser; never download or install one."""
    executable = executable.resolve(strict=True)
    browser_identity(executable, expected)
    harness_sha256 = harness_identity()
    viewer_sha256 = trace_html.identity()
    fixture_html = _fixture()
    with tempfile.TemporaryDirectory(prefix="holdfast-trace-browser-") as temporary:
        root = Path(temporary)
        fixture_path = root / "timeline.html"
        fixture_path.write_text(fixture_html, encoding="utf-8", newline="")
        completed = dump_dom(executable, root / "profile", fixture_path.as_uri())
        observations = observe(completed.stdout)
    browser_identity(executable, expected)
    if harness_sha256 != harness_identity() or viewer_sha256 != trace_html.identity():
        raise ValueError("browser harness or viewer changed during qualification")
    report: Object = {
        "schema": 1, "scope": "pure-trace-offline-browser-rendering", "accepted": True,
        "browser_sha256": expected, "harness_sha256": harness_sha256, "viewer_sha256": viewer_sha256,
        "fixture_sha256": sha256_bytes(fixture_html.encode()),
        "observations": observations,
        "browser_stderr": completed.stderr.decode("utf-8", errors="replace"),
    }
    report["binding_sha256"] = json_digest(report)
    return report
