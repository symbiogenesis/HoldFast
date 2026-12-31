# SPDX-License-Identifier: Apache-2.0
"""Recover complete positional arguments using resolved pure calls and concrete delimiters."""

from collections.abc import Iterator
from dataclasses import dataclass
from itertools import pairwise
from typing import cast

from toolchain import concrete
from toolchain.ast import HoldFastError
from toolchain.inspection_facts import Inspection, InspectionError
from toolchain.source import SourceSnapshot


@dataclass(frozen=True, slots=True)
class Argument:
    start: int
    end: int
    parameter: int
    hint: bool


@dataclass(frozen=True, slots=True)
class Call:
    start: int
    end: int
    positional: tuple[Argument, ...]


def calls(snapshot: SourceSnapshot, facts: Inspection) -> Iterator[Call]:
    """Yield inner calls first, keeping nested commas and comments out of the argument list."""
    if facts.snapshot_id != snapshot.identity:
        raise InspectionError("Call arguments differ from the current snapshot")
    if not any(not use.declaration and facts.symbols[use.symbol].kind == "function" for use in facts.occurrences):
        return
    try:
        tokens: list[tuple[str, int, int]] = []
        for part in concrete.parts(snapshot.source):
            if part["kind"] in concrete.TOKEN_KINDS:
                begin, end = cast("list[int]", part["span"])
                tokens.append((cast("str", part["text"]), begin, end))
    except (ValueError, HoldFastError) as error:
        raise InspectionError("Call argument tokens unavailable or exceed bounds") from error
    stack: list[list[int]] = []
    for index, (text, _, end) in enumerate(tokens):
        if text == "(":
            stack.append([index])
        elif text == "," and stack:
            stack[-1].append(index)
        elif text == ")" and stack:
            delimiters = stack.pop()
            if not delimiters[0]:
                continue
            start = tokens[delimiters[0] - 1][1]
            callee = facts.occurrence_at(start)
            if callee is None or callee.declaration:
                continue
            signature = facts.symbols[callee.symbol].value_type.parameters
            if signature is None:
                continue
            repeated = {kind for kind in ("Nat", "bool") if sum(t == kind for t, _ in signature) > 1}
            delimiters.append(index)
            positional = []
            for n, (before, after) in enumerate(pairwise(delimiters)):
                if before + 1 == after or tokens[before + 2][0] == ":":
                    break
                if n >= len(signature):
                    raise InspectionError("Call arity differs from the resolved signature")
                parameter = callee.symbol + 1 + n
                first, offset, _ = tokens[before + 1]
                single = before + 2 == after
                hint = ((signature[n][0] in repeated or (single and first in {"true", "false"}))
                        and not (single and first == facts.symbols[parameter].name))
                positional.append(Argument(offset, tokens[after - 1][2], parameter, hint))
            yield Call(start, end, tuple(positional))
