# SPDX-License-Identifier: Apache-2.0
"""Public inputs and untrusted replies for the [suggestion trial](../../docs/tooling/tooling-protocols.md#independent-proof-suggestions)."""

import json
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import cast

from toolchain import lsp_workspace, math_inspection, parser, proof_probe
from toolchain.ast import SourceSites
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes, exceeds_nesting, unique_object
from toolchain.proof_probe import MAX_CANDIDATE_BYTES, MAX_CANDIDATES
from toolchain.source import SourceSnapshot
from toolchain.source_file import ensure_unchanged, read_source

_MAX_REPLY = 65536
type Record = dict[str, object]


def _probe(workspace: Path, lock: Path, client: Path, source: str, offset: int, **options: object) -> Record:
    uri = client.resolve().as_uri()
    overlay = SourceSnapshot(uri, 0, source, 1)
    return lsp_workspace.probe(workspace.resolve(), lock.resolve(), uri, {"source": source, "offset": offset, **options},
                                {uri: overlay}, set())


def request(root: Path, workspace: Path, lock: Path, client: Path, source: str, offset: int, *,
            alternatives: bool = False) -> bytes:
    """Open one justification in memory. Never send previous proof bytes to the tool."""
    goal = _probe(workspace, lock, client, source, offset)
    snapshot, laws = math_inspection.inspect_imported_laws(root, workspace, lock, str(goal["module"]))
    if snapshot.uri != client.resolve().as_uri() or goal["lockHash"] != snapshot.dependencies["lock_sha256"]:
        raise ValueError("proof goal and inspection use different locks or modules")
    binding = cast("dict[str, object]", snapshot.export()["binding"])
    return canonical_bytes({"schema": 1, "producer": snapshot.producer["version"],
                            "snapshot": binding["snapshot_sha256"], "probe": goal,
                            "laws": laws, **({"alternatives": True} if alternatives else {})})


def _reply(current_request: bytes, reply: bytes, *, batch: bool) -> Record:
    if len(reply) > (_MAX_REPLY if batch else 32768) or exceeds_nesting(reply, 3 if batch else 2):
        raise ValueError("oversized suggestion reply")
    result = json.loads(reply.decode("utf-8"), object_pairs_hook=unique_object)
    fields = {"candidates"} if batch else {"candidate", "candidateHash"}
    if (not isinstance(result, dict) or set(result) != {"schema", "requestHash"} | fields
            or type(result["schema"]) is not int or result["schema"] != 1
            or result["requestHash"] != sha256_bytes(current_request)):
        raise ValueError("stale or malformed suggestion reply")
    return cast("Record", result)


def _expression(result: Record) -> str:
    expression = result["candidate"]
    if (not isinstance(expression, str) or not expression.strip()
            or len(expression.encode()) > MAX_CANDIDATE_BYTES
            or result["candidateHash"] != sha256_bytes(expression.encode())):
        raise ValueError("invalid suggestion expression or digest")
    return expression


def candidate(current_request: bytes, reply: bytes) -> str | None:
    """Extract a fresh expression for a separate compiler check."""
    result = _reply(current_request, reply, batch=False)
    if result["candidate"] is None and result["candidateHash"] is None:
        return None
    return _expression(result)


def candidates(current_request: bytes, reply: bytes) -> list[str]:
    """Accept only distinct, bounded expressions. The tool supplies no verdicts."""
    rows = _reply(current_request, reply, batch=True)["candidates"]
    if not isinstance(rows, list) or len(rows) > MAX_CANDIDATES:
        raise ValueError("invalid suggestion count")
    choices = []
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"candidate", "candidateHash"}:
            raise ValueError("malformed suggestion")
        expression = _expression(row)
        if expression in choices:
            raise ValueError("duplicate suggestion")
        choices.append(expression)
    return choices


def _invoke_example(root: Path, payload: bytes) -> bytes:
    tool = root / "examples/proof-suggestions/suggest.py"
    if len(payload) > 1 << 20:
        raise ValueError("suggestion request exceeds 1 MiB")
    with tempfile.TemporaryDirectory() as cwd, tempfile.TemporaryFile() as output:
        result = subprocess.run([sys.executable, "-I", str(tool)], input=payload, cwd=cwd, stdout=output,
                                stderr=subprocess.DEVNULL, timeout=5, check=False)
        if result.returncode:
            raise ValueError("the independent proof suggestion example failed")
        output.seek(0)
        return output.read(_MAX_REPLY + 1)


def suggest(root: Path, workspace: Path, lock: Path, client: Path, line: int, column: int | None) -> Record:
    """Reopen a locked proof in memory and try all suggestions in one established-premise probe."""
    original = read_source(client)
    sites = SourceSites(original.data)
    with parser.cached_build(root) as compiled:
        tree = parser.parse_source(compiled, original.data, surface=True)
    spans = []
    for operand in proof_probe.direct_justifications(tree["ast"]):
        span = cast("list[int]", operand["span"])
        site = sites.at(span[0])
        if site.line == line and (column is None or site.column == column):
            spans.append(span)
    if len(spans) != 1:
        raise ValueError("select one expression after 'by' with --line and optionally --column")
    start, end = spans[0]
    source = (original.data[:start] + b"?suggest" + original.data[end:]).decode("utf-8")
    payload = request(root, workspace, lock, client, source, start, alternatives=True)
    goal = json.loads(payload)["probe"]
    choices = candidates(payload, _invoke_example(root, payload))
    attempts: list[Record] = []
    if choices:
        observed = _probe(workspace, lock, client, source, start, candidates=choices, premises="established")
        for expression, result in zip(choices, cast("list[Record]", observed["results"]), strict=True):
            attempts.append({"candidate": expression, **result})
    else:
        observed = _probe(workspace, lock, client, source, start)
    if any(observed[key] != value for key, value in goal.items()):
        raise ValueError("locked goal changed while checking suggestions")
    ensure_unchanged(original)
    return {"schema": 1, "goal": goal, "premiseFilter": "established", "attempts": attempts,
            "source_sha256": sha256_bytes(original.data), "span": [start, end],
            "candidate": next((item["candidate"] for item in attempts if item["fits"]), None)}


def format_human(report: Record) -> str:
    lines = []
    for attempt in cast("list[Record]", report["attempts"]):
        if attempt["fits"]:
            break
        reason = attempt["missingPremise"]
        detail = f"needs {reason}" if reason else cast("Record", attempt["diagnostic"])["message"]
        lines.append(f"Skipped {attempt['candidate']} ({detail})")
    if report["candidate"] is None:
        lines.append("No fitting suggestion found within the search bounds.")
    else:
        lines.append(f"Try {report['candidate']}")
    lines.append("The goal remains open. No files changed and no kernel replay ran.")
    return "\n".join(lines)
