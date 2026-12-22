# SPDX-License-Identifier: Apache-2.0
"""Read-only LSP hover for exact-source mathematical proof observations."""

import re
from collections.abc import Callable
from typing import cast

from toolchain.lsp_services import InspectionError, Position
from toolchain.source import SourceSnapshot

type Compiler = Callable[[dict[str, object]], dict[str, object]]

_ASSERT = re.compile(r"(?<![A-Za-z_0-9])assert(?![A-Za-z_0-9])")
_STEP = re.compile(r"(?:==|[<>]=?)(?![=>])")


def assertion_token(lines: list[str], line: int, column: int) -> str:
    """Bind a proof observation to the assertion keyword or a calculation operator."""
    if not 1 <= line <= len(lines) or column < 1:
        raise ValueError("invalid assertion location")
    text = lines[line - 1]
    if match := _ASSERT.match(text, column - 1):
        return match[0]
    if match := _STEP.match(text, column - 1):
        prefix = text[:column - 1].rstrip()
        if not prefix or prefix.endswith((";", "}", "*/")):
            return match[0]
    raise ValueError("assertion location differs from source")


def hover(snapshot: SourceSnapshot, position: Position, compile_source: Compiler) -> dict[str, object] | None:
    """Project the bounded worker's validated hole and assertion inventory."""
    result = compile_source({"action": "compile", "source": snapshot.text})
    if result.get("sourceHash") != snapshot.source_sha256:
        raise InspectionError("Mathematical proof observations differ from the open source")
    error = cast("dict[str, object]", result.get("error", {}))
    if error.get("kind") in {"internal", "timeout"}:
        raise InspectionError("Mathematical proof inspection failed or exceeded bounds")

    source_lines = snapshot.text.replace("\r\n", "\n").replace("\r", "\n").split("\n")

    def selected(observation: dict[str, object], spelling: str | None = None) -> dict[str, object] | None:
        line, column = cast("int", observation["line"]), cast("int", observation["column"])
        if spelling is None:
            spelling = assertion_token(source_lines, line, column)
        start = snapshot.diagnostic_position(line, column)
        end = snapshot.diagnostic_position(line, column + len(spelling))
        if position[0] == start["line"] and start["character"] <= position[1] < end["character"]:
            return {"start": start, "end": end}
        return None

    for goal in cast("list[dict[str, object]]", result.get("goals", [])):
        if (span := selected(goal, cast("str", goal["name"]))) is not None:
            lines = [f"Named proof or term hole {goal['name']} ({goal['status']})"]
            if goal["expected"] is not None:
                lines.append(f"Expected {goal['expected']}")
            lines.append(cast("str", goal["context"]))
            return {"contents": {"kind": "plaintext", "value": "\n".join(lines)}, "range": span}

    if (pending := result.get("assertionGoal")) is not None and (span := selected(error)) is not None:
        goal = cast("dict[str, object]", pending)
        status = "search budget exhausted" if error["kind"] == "limit" else "unresolved"
        value = f"Assertion {status}\nExpected {goal['expected']}\n{goal['context']}"
        value += f"\n{error['message']}"
        return {"contents": {"kind": "plaintext", "value": value}, "range": span}

    for assertion in cast("list[dict[str, object]]", result.get("checkedAssertions", [])):
        if (span := selected(assertion)) is not None:
            lines = ["Assertion reconstructed by elaboration", f"Proposition {assertion['expected']}"]
            lines.extend(f"Branch fact {fact}" for fact in cast("list[str]", assertion["branchFacts"]))
            return {"contents": {"kind": "plaintext", "value": "\n".join(lines)}, "range": span}
    return None
