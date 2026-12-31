# SPDX-License-Identifier: Apache-2.0
"""Bounded, isolated pure compiler queries for host tools."""

import json
import sys
from pathlib import Path
from typing import cast

from toolchain import MAX_SOURCE_BYTES, HoldFastError
from toolchain._isolated_worker import (
    IsolatedBatchWorker,
    cast_str_list,
    decode_header_pair,
    read_exact,
    worker_env_key,
    write_batch_reply,
)
from toolchain.authoring import format_source
from toolchain.completion import recover, suggest_name
from toolchain.concrete import parts
from toolchain.hashing import sha256_bytes
from toolchain.protocol_json import MAX_BODY_BYTES, decode_message
from toolchain.pure_session import PureSession

_BATCH_WORKER = IsolatedBatchWorker()
_WORKER_TIMEOUT_SECONDS = 5


def reset_worker() -> None:
    """Terminate the isolated compiler worker and release its session."""
    _BATCH_WORKER.reset()


def run_worker(source: bytes, *args: str) -> bytes:
    """Run one isolated compiler operation with fixed time and output bounds."""
    bounded = source[:MAX_SOURCE_BYTES + 1]
    args_json = json.dumps(list(args), ensure_ascii=True, separators=(",", ":")).encode("utf-8")
    header = f"{len(bounded)} ".encode("ascii") + args_json + b"\n"
    tools = str(Path(__file__).resolve().parents[1])
    script = (f"import sys; sys.path.insert(0, {tools!r}); "
              "from toolchain.compiler_worker import serve_batch; raise SystemExit(serve_batch())")
    return _BATCH_WORKER.run(
        command=[sys.executable, "-I", "-c", script],
        key=worker_env_key(max_body_bytes=MAX_BODY_BYTES),
        header=header,
        payload=bounded,
        timeout_seconds=_WORKER_TIMEOUT_SECONDS,
        max_body_bytes=MAX_BODY_BYTES,
        error_message="compiler worker failed or exceeded its output bound",
    )


def run_json_worker(
    source: bytes,
    *args: str,
    verify_source_sha256: bool = True,
    pop_source_sha256: bool = True,
    mismatch_message: str = "Worker result differs from the current source",
) -> dict[str, object]:
    """Run the isolated compiler worker and verify its JSON response."""
    result = decode_message(run_worker(source, *args))
    if verify_source_sha256:
        digest = result.pop("source_sha256", None) if pop_source_sha256 else result.get("source_sha256")
        if digest != sha256_bytes(source):
            raise ValueError(mismatch_message)
    return result


def _execute(session: PureSession, source: bytes, argv_tail: list[str]) -> tuple[int, bytes]:
    result: dict[str, object]
    match argv_tail:
        case []:
            error_data = None
            try:
                session.translate(source)
            except HoldFastError as error:
                error_data = {"kind": error.kind, "line": error.line, "column": error.column,
                              "message": error.message[:4096]}
            result = {"diagnostic": error_data}
        case ["--comparison-action", first, last]:
            # The preview consumes the snapshot worker, which imports this entry point.
            from toolchain.authoring_preview import selection

            try:
                start, end = int(first), int(last)
                preview = selection(source, start, end)
            except (ValueError, HoldFastError, OSError):
                return 2, b""
            result = {"selection": [start, end], "edit": None}
            if preview is not None:
                binding = cast("dict[str, object]", preview["binding"])
                result["edit"] = {key: preview[key] for key in ("span", "replacement", "candidate_sha256")}
                result["producer"] = cast("dict[str, object]", binding["producer"])["version"]
        case [("--complete-at" | "--suggest-name") as operation, cursor]:
            try:
                result = (recover if operation == "--complete-at" else suggest_name)(source, int(cursor))
            except (ValueError, HoldFastError):
                return 2, b""
        case ["--format"]:
            try:
                result = {"status": "ok", "formatted": format_source(source, syntax_only=True).decode("utf-8")}
            except HoldFastError as error:
                result = {"status": "unavailable", "reason": error.kind}
        case [("--inspect" | "--inspect-snapshot" | "--inspect-completion") as mode]:
            try:
                result = session.inspect(source, syntax_tree=mode == "--inspect-snapshot",
                                         completion_options=mode == "--inspect-completion")
                if mode == "--inspect-snapshot":
                    result["concrete"] = parts(source)
            except HoldFastError as error:
                result = {"status": "unavailable", "reason": error.kind}
        case _:
            return 2, b""

    digest = sha256_bytes(source)
    result["source_sha256"] = digest
    encoded = json.dumps(result, ensure_ascii=True)
    if len(encoded) > MAX_BODY_BYTES:
        if argv_tail not in (["--inspect"], ["--inspect-snapshot"], ["--inspect-completion"]):
            return 1, b""
        encoded = json.dumps({"status": "unavailable", "reason": "inspection-limit", "source_sha256": digest})
    return 0, encoded.encode("utf-8")


def serve_batch() -> int:
    """Process length-framed compiler requests sequentially in an isolated worker."""
    stdin = sys.stdin.buffer
    stdout = sys.stdout.buffer
    session = PureSession()
    while line := stdin.readline(8192):
        parsed = decode_header_pair(line)
        if parsed is None:
            return 2
        length, raw_args = parsed
        if length > MAX_SOURCE_BYTES + 1:
            return 1
        source = read_exact(stdin, length)
        if source is None:
            return 2
        try:
            argv_tail = cast_str_list(json.loads(raw_args))
        except ValueError:
            return 2
        code, body = _execute(session, source, argv_tail)
        write_batch_reply(stdout, code, body)
    return 0
