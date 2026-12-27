# SPDX-License-Identifier: Apache-2.0
"""Isolated compiler worker for the local browser playground."""

import subprocess
import sys
import time
from contextlib import nullcontext
from dataclasses import asdict
from pathlib import Path
from typing import cast

from toolchain import (
    HoldFastError,
    Translation,
    ValueType,
    translate,
)
from toolchain._isolated_worker import decode_header_pair, read_exact, write_batch_reply
from toolchain.authoring import OPT_IN_MATHEMATICAL_LINTS, lint_source, preview_bindings
from toolchain.elaborate_holes import (
    AssertionGoalError,
    FailedClause,
    OpenGoalsError,
    clause_observer,
)
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.protocol_json import MAX_BODY_BYTES, FrameError, decode_message, encode_body

TIMEOUT_EXIT = 124


def _translate_pure_source(source: bytes) -> Translation | HoldFastError | None:
    """Check compatibility with the pure editor services and their canonical emitter."""
    try:
        return translate(source)
    except HoldFastError as error:
        return error
    except (OSError, RuntimeError, ValueError):
        return None


def _assertion_goal(error: AssertionGoalError) -> dict[str, object]:
    goal: dict[str, object] = {"status": error.goal.status, "expected": error.goal.expected,
                               "context": error.goal.context}
    if error.branch_facts is not None:
        goal["branchFacts"] = list(error.branch_facts)
    return goal


def handle_compiler_request(request: dict[str, object], *, mathematical_parser: Path) -> dict[str, object]:
    source = cast("str", request["source"]).encode("utf-8")
    source_sha256 = sha256_bytes(source)
    if "mode" in request:
        raise ValueError("The playground does not accept a language mode")
    failed_clauses: list[FailedClause] = []
    try:
        if request["action"] == "probe":
            from toolchain.proof_probe import (
                capture_goal,
                checked_candidates,
                probe,
                probe_candidates,
                release_goal,
            )

            offset = cast("int", request["offset"])
            if "candidates" in request:
                candidates = checked_candidates(request["candidates"])
                snapshot = capture_goal(source, offset, mathematical_parser)
                try:
                    return probe_candidates(snapshot, candidates)
                finally:
                    release_goal(snapshot)
            return probe(source, offset, cast("str", request["candidate"]), mathematical_parser)
        if request["action"] == "authoring":
            preview = preview_bindings(source)
            findings = lint_source(preview)
            return {"ok": True, "sourceHash": source_sha256,
                    "findings": [{"code": finding.code, "message": finding.message,
                                  "line": finding.line, "column": finding.column}
                                 for finding in findings],
                    "bindingPreview": preview.decode("utf-8")}
        from toolchain import mathematical as holdfast_mathematical

        if request["action"] == "compile":
            with clause_observer.set(failed_clauses):
                compiled = holdfast_mathematical.compile_source(source, mathematical_parser, inspect_assertions=True)
            pure_result = _translate_pure_source(source)
            result: dict[str, object] = {
                "ok": True, "sourceHash": source_sha256, "module": compiled.module,
                "gallina": pure_result.gallina if isinstance(pure_result, Translation) else compiled.gallina,
                "editorServices": isinstance(pure_result, Translation),
                "findings": [{"code": finding.code, "message": finding.message,
                              "line": finding.line, "column": finding.column}
                             for finding in compiled.findings if finding.code not in OPT_IN_MATHEMATICAL_LINTS]}
            if compiled.checked_assertions and not isinstance(pure_result, Translation):
                result["checkedAssertions"] = [
                    {"line": item.site.line, "column": item.site.column, "expected": item.expected,
                     "branchFacts": list(item.branch_facts)}
                    for item in compiled.checked_assertions]
            return result
        if request["action"] != "evaluate":
            raise ValueError("Unknown compiler request")
        evaluated = holdfast_mathematical.evaluate_source(
            source, cast("str", request["expression"]), cast("ValueType", request["valueType"]), mathematical_parser)
        value = ("true" if evaluated.value else "false") if evaluated.value_type == "bool" else str(evaluated.value)
    except HoldFastError as error:
        message = error.message
        if failed_clauses and failed_clauses[0].error is error and error.kind == "type":
            from toolchain.clause_diagnostics import diagnose_clause

            finding = diagnose_clause(failed_clauses[0], max_models=128, smt=False)
            if finding.witness is not None:
                message += "\n" + finding.message()
        response: dict[str, object] = {
            "ok": False, "sourceHash": source_sha256,
            "error": {"kind": error.kind, "message": message,
                      "line": error.line, "column": error.column}}
        if request["action"] == "compile":
            if isinstance(error, OpenGoalsError):
                response["goals"] = [asdict(goal) for goal in error.goals]
                primary_error = error.stopped
                response["error"] = {"kind": primary_error.kind if primary_error else "open-goals",
                                     "message": primary_error.message if primary_error else "Provide a term at each named hole",
                                     "line": error.line, "column": error.column}
                if isinstance(primary_error, AssertionGoalError):
                    response["assertionGoal"] = _assertion_goal(primary_error)
                response["editorServices"] = False
                return response
            if isinstance(error, AssertionGoalError):
                response["assertionGoal"] = _assertion_goal(error)
                response["editorServices"] = False
                return response
            pure_result = _translate_pure_source(source)
            editor_services_available = (
                isinstance(pure_result, HoldFastError)
                and pure_result.kind == error.kind and error.kind in {"name", "type"}
            )
            if not editor_services_available:
                from toolchain import diagnostic_session

                loan_conflict = diagnostic_session.extract_loan_conflict(
                    source, error, mathematical_parser=mathematical_parser,
                )
                if loan_conflict is not None:
                    response["loanConflict"] = loan_conflict
            response["editorServices"] = editor_services_available
        return response
    return {"ok": True, "sourceHash": source_sha256, "valueType": evaluated.value_type, "value": value}


def _encode_reply(response: dict[str, object]) -> bytes:
    try:
        return encode_body(response)
    except FrameError:
        if "checkedAssertions" in response:
            response.pop("checkedAssertions")
            return encode_body(response)
        if isinstance(goal := response.get("assertionGoal"), dict) and "branchFacts" in goal:
            goal.pop("branchFacts", None)
            return encode_body(response)
        if "loanConflict" in response:
            response.pop("loanConflict")
            return encode_body(response)
        raise


def verify_parser_digest(parser: Path, digest: str) -> None:
    if file_sha256(parser) != digest:
        raise ValueError("prepared mathematical parser is unavailable or changed")


def serve_batch(*, mathematical_parser: Path, parser_sha256: str) -> int:
    """Process length-framed playground requests sequentially in an isolated worker."""
    stdin = sys.stdin.buffer
    stdout = sys.stdout.buffer
    while header_line := stdin.readline(64):
        header = decode_header_pair(header_line)
        if header is None:
            return 1
        payload_size, budget_text = header
        if payload_size > MAX_BODY_BYTES + 1:
            return 1
        payload = read_exact(stdin, payload_size)
        if payload is None:
            return 1
        try:
            timeout_seconds = float(budget_text)
            request = decode_message(payload)
            if request["action"] == "authoring":
                replay = nullcontext()
            else:
                verify_parser_digest(mathematical_parser, parser_sha256)
                deadline = time.monotonic() + timeout_seconds
                from toolchain.graded_source import REPLAY_DEADLINE

                replay = REPLAY_DEADLINE.set(deadline)
            with replay:
                response = handle_compiler_request(request, mathematical_parser=mathematical_parser)
            reply_bytes = _encode_reply(response)
        except subprocess.TimeoutExpired:
            return TIMEOUT_EXIT
        except (KeyError, TypeError, ValueError, UnicodeError, OSError, RuntimeError):
            write_batch_reply(stdout, 1, b"")
            continue
        write_batch_reply(stdout, 0, reply_bytes)
    return 0
