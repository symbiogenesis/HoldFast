# SPDX-License-Identifier: Apache-2.0
"""Bounded pure compiler operations shared by batch and interactive tools."""

import hashlib
import subprocess
from collections.abc import Callable
from typing import cast

from toolchain.ast import MAX_SOURCE_BYTES
from toolchain.compiler_worker import run_json_worker
from toolchain.inspection_facts import InspectionError
from toolchain.protocol_json import encode_message
from toolchain.source import SourceIndex, SourceSnapshot

type Checker = Callable[[bytes], dict[str, object] | None]
type Inspector = Callable[[bytes], dict[str, object]]
type Formatter = Callable[[bytes], dict[str, object]]


def _diagnostic(source: bytes, reply: dict[str, object]) -> dict[str, object] | None:
    if len(source) > MAX_SOURCE_BYTES:
        raise ValueError("diagnostic source exceeds pure prototype source limit")
    if set(reply) != {"diagnostic"}:
        raise ValueError("invalid diagnostic response")
    if reply["diagnostic"] is None:
        return None
    result = reply["diagnostic"]
    if (not isinstance(result, dict) or set(result) != {"kind", "line", "column", "message"}
            or not isinstance(result["kind"], str)
            or result["kind"] not in {"syntax", "name", "type", "unsupported", "limit", "encoding"}
            or not isinstance(result["message"], str)
            or type(result["line"]) is not int or type(result["column"]) is not int):
        raise ValueError("invalid pure diagnostic worker result")
    encode_message(result)
    # Validate producer sites before either consumer tries to publish a location.
    SourceIndex(source).byte_offset(result["line"], result["column"])
    return cast("dict[str, object]", result)


def diagnose(source: bytes) -> dict[str, object] | None:
    """Use the same interpreter and compiler checkout, without client-selected paths."""
    try:
        return _diagnostic(source, run_json_worker(source))
    except subprocess.TimeoutExpired:
        return {"kind": "timeout", "line": 1, "column": 1,
                "message": "Pure prototype check exceeded 5 seconds; no acceptance verdict"}
    except (OSError, ValueError):
        return {"kind": "internal", "line": 1, "column": 1,
                "message": "Pure prototype diagnostic worker unavailable; no acceptance verdict"}


def inspect_document(source: bytes, *, concrete: bool = False,
                     completion: bool = False) -> dict[str, object]:
    """Run only the checkout's fixed fact producer, never a client-selected tool."""
    try:
        mode = "--inspect-snapshot" if concrete else "--inspect-completion" if completion else "--inspect"
        return run_json_worker(
            source, mode, mismatch_message="Inspection result differs from the requested source",
        )
    except subprocess.TimeoutExpired as error:
        raise InspectionError("Pure prototype inspection exceeded 5 seconds") from error
    except (OSError, ValueError) as error:
        raise InspectionError("Pure prototype inspection worker unavailable") from error


def inspect_completions(source: bytes) -> dict[str, object]:
    """Request the same pure facts with bounded resolver-owned value choices."""
    return inspect_document(source, completion=True)


def format_document(source: bytes) -> dict[str, object]:
    """Run the fixed compiler library without invoking its file-writing command."""
    try:
        return run_json_worker(source, "--format", verify_source_sha256=False)
    except subprocess.TimeoutExpired as error:
        raise InspectionError("Pure prototype formatting exceeded 5 seconds") from error
    except (OSError, ValueError) as error:
        raise InspectionError("Pure prototype formatting worker unavailable") from error


def validate_format(snapshot: SourceSnapshot, raw: dict[str, object]) -> str | None:
    """Return exact canonical text, or None when the source cannot be formatted."""
    try:
        if not isinstance(raw, dict):
            raise InspectionError("Invalid pure prototype formatting object")
        encode_message(raw)
        if raw.get("source_sha256") != hashlib.sha256(snapshot.source).hexdigest():
            raise InspectionError("Formatting result differs from the current source")
        if raw.get("status") == "unavailable":
            if (set(raw) == {"status", "reason", "source_sha256"}
                    and raw["reason"] in {"syntax", "name", "type", "unsupported", "encoding"}):
                return None
            raise InspectionError("Pure prototype formatter unavailable or exceeds its bounds")
        formatted = raw.get("formatted")
        if (set(raw) != {"status", "formatted", "source_sha256"} or raw["status"] != "ok"
                or not isinstance(formatted, str) or not formatted
                or len(formatted.encode("utf-8")) > MAX_SOURCE_BYTES):
            raise InspectionError("Invalid pure prototype formatting result")
    except (ValueError, TypeError, KeyError) as error:
        raise InspectionError("Invalid pure prototype formatting result") from error
    else:
        return formatted
