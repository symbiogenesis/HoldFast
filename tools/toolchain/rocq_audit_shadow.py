# SPDX-License-Identifier: Apache-2.0
"""Measure reuse predictions against fresh static Rocq source audits."""

import json
import os
import re
import sys
import time
from collections.abc import Callable
from pathlib import Path
from uuid import uuid4

from toolchain import trace_runtime
from toolchain.atomic import publish_report
from toolchain.hashing import file_sha256, read_bounded, sha256_bytes
from toolchain.jsonutil import json_digest, unique_object

ENV = "HOLDFAST_ROCQ_AUDIT_SHADOW"


def _context() -> str:
    if os.environ.get("PYTHONPATH", "") != "":
        raise ValueError("additional Python import paths")
    implementation = Path(__file__).resolve().parent
    files = trace_runtime.installation_files()
    files["python-executable"] = Path(sys.executable)
    files.update({f"image/{name}": path for name, path in trace_runtime.process_images(os.getpid()).items()})
    return json_digest({
        "python": trace_runtime.file_identity(files), "version": sys.version,
        "platform": sys.platform, "flags": repr(sys.flags),
        "checker": {name: file_sha256(implementation / name) for name in (
            "graded_core_closure.py", "solver_ledger.py", "rocq_audit_shadow.py", "jsonutil.py",
        )},
    })


def _previous(path: Path, key: str) -> tuple[str | None, str]:
    try:
        with path.open("rb") as stream:
            data = read_bounded(stream, 1024)
        if len(data) <= 1024:
            entry = json.loads(data, object_pairs_hook=unique_object)
            if (isinstance(entry, dict) and set(entry) == {"key", "report_sha256"} and entry["key"] == key
                    and isinstance(entry["report_sha256"], str) and re.fullmatch("[a-f0-9]{64}", entry["report_sha256"])):
                return entry["report_sha256"], "matching inputs"
    except FileNotFoundError:
        return None, "no passing observation for these inputs"
    except (OSError, ValueError, RecursionError):
        pass
    return None, "unusable passing observation"


def observe(directory: Path, sources: dict[str, bytes],
            audit: Callable[[dict[str, bytes]], dict[str, object]]) -> dict[str, object]:
    start = time.perf_counter_ns()
    key = predicted = context = None
    try:
        context = _context()
        key = json_digest({"schema": 1, "checker": context,
                           "sources": [(name, sha256_bytes(data)) for name, data in sources.items()]})
        predicted, reason = _previous(directory / f"passing-{key}.json", key)
    except (OSError, RuntimeError, ValueError) as error:
        reason = f"unbound inputs: {error}"
    ready = time.perf_counter_ns()
    def record(actual_digest: str | None) -> None:
        finished = time.perf_counter_ns()
        match = None if predicted is None else predicted == actual_digest
        try:
            directory.mkdir(parents=True, exist_ok=True)
            if (key is not None and actual_digest is not None
                    and predicted is None and context is not None and _context() == context):
                publish_report(directory / f"passing-{key}.json", {"key": key, "report_sha256": actual_digest})
            publish_report(directory / f"run-{uuid4().hex}.json", {
                "producer": "static-rocq-tree-audit", "key": key, "units": len(sources),
                "prediction": "miss" if predicted is None else "reuse", "reason": reason,
                "predicted_report_sha256": predicted, "actual_report_sha256": actual_digest,
                "actual_verdict": "passed" if actual_digest is not None else "failed", "matched": match,
                "lookup_ns": ready - start, "audit_ns": finished - ready,
            })
        except (OSError, RuntimeError, ValueError) as error:
            print(f"Rocq audit shadow observation unavailable: {error}", file=sys.stderr)

    try:
        report = audit(sources)
    except BaseException:
        record(None)
        raise
    record(json_digest(report))
    return report
