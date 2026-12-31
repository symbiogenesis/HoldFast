# SPDX-License-Identifier: Apache-2.0
"""Suggest direct applications of imported laws from a read-only JSON request."""

import hashlib
import json
import re
import sys

MAX_REQUEST_BYTES = 1 << 20
MAX_CANDIDATES = 8
IDENTIFIER_PATTERN = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
SHA256_PATTERN = re.compile(r"[0-9a-f]{64}")
ATOM_PATTERN = rf"(?:{IDENTIFIER_PATTERN.pattern}|[0-9]+)"
OPERAND_PATTERN = rf"({ATOM_PATTERN})(?:\s*([+*-])\s*({ATOM_PATTERN}))?"
COMPARISON_PATTERN = re.compile(rf"\s*{OPERAND_PATTERN}\s*(<=|>=|<|>)\s*{OPERAND_PATTERN}\s*")
LOCAL_NAT_PATTERN = re.compile(rf"(?:Context:|,)\s*({IDENTIFIER_PATTERN.pattern}): Nat(?=,|$)")
TOKEN_PATTERN = re.compile(rf"{ATOM_PATTERN}|<=|>=|\S")


def prefix_operand(first: str, operator: str | None, second: str | None) -> list[str]:
    if operator is None or second is None:
        return [first]
    return [operator, "(", first, ",", second, ")"]


def match_arguments(
    statement: str, parameters: list[str], goal_tokens: list[str], local_names: set[str]
) -> str | None:
    """Match one infix conclusion against the probe's prefix display."""
    match = COMPARISON_PATTERN.fullmatch(statement)
    if match is None:
        return None
    left_first, left_operator, left_second, relation, right_first, right_operator, right_second = match.groups()
    pattern = [
        relation, "(",
        *prefix_operand(left_first, left_operator, left_second), ",",
        *prefix_operand(right_first, right_operator, right_second), ")",
    ]
    if len(pattern) != len(goal_tokens):
        return None
    bindings = {}
    for formal, actual in zip(pattern, goal_tokens, strict=True):
        if formal in parameters:
            if actual not in local_names or bindings.setdefault(formal, actual) != actual:
                return None
        elif formal != actual:
            return None
    if len(bindings) != len(parameters):
        return None
    return ", ".join(bindings[name] for name in parameters)


def suggestions(probe: dict, laws: list[dict], limit: int) -> list[str]:
    if (
        probe["ok"] is not True
        or probe["status"] != "unresolved"
        or probe["kernelReplayed"] is not False
        or not SHA256_PATTERN.fullmatch(probe["sourceHash"])
        or not SHA256_PATTERN.fullmatch(probe["lockHash"])
        or not probe["module"]
        or not re.fullmatch(rf"\?{IDENTIFIER_PATTERN.pattern}", probe["hole"])
        or type(probe["offset"]) is not int
        or probe["offset"] < 0
    ):
        raise ValueError("expected a locked open goal")
    tokens = TOKEN_PATTERN.findall(probe["expected"])
    if tokens[:4] != ["Eq", "(", "bool", ","] or tokens[-3:] != [",", "true", ")"]:
        return []
    goal_tokens = tokens[4:-3]
    local_names = set(LOCAL_NAT_PATTERN.findall(probe["context"]))
    matches = []
    for law in laws:
        declaration = law["declaration"]
        if declaration["visibility"] != "public" or declaration["kind"] not in ("lemma", "theorem"):
            continue
        if not IDENTIFIER_PATTERN.fullmatch(law["alias"]) or not IDENTIFIER_PATTERN.fullmatch(declaration["name"]):
            continue
        if any(
            parameter["type"] != "Nat" or parameter["modifier"] is not None or parameter["const"]
            or not parameter["name"] or not IDENTIFIER_PATTERN.fullmatch(parameter["name"])
            for parameter in declaration["parameters"]
        ):
            continue
        parameters = [parameter["name"] for parameter in declaration["parameters"]]
        for statement in law["ensures"]:
            arguments = match_arguments(statement, parameters, goal_tokens, local_names)
            if arguments is not None:
                candidate = f"{law['alias']}.{declaration['name']}({arguments})"
                if len(candidate.encode()) <= 4096 and candidate not in matches:
                    matches.append(candidate)
                    if len(matches) == limit:
                        return matches
    return matches


def application(candidate: str | None) -> dict[str, str | None]:
    return {"candidate": candidate,
            "candidateHash": hashlib.sha256(candidate.encode()).hexdigest() if candidate else None}


def reject_duplicate_fields(pairs: list[tuple[str, object]]) -> dict:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate field")
    return result


def main() -> None:
    request_bytes = sys.stdin.buffer.read(MAX_REQUEST_BYTES + 1)
    if len(request_bytes) > MAX_REQUEST_BYTES:
        raise SystemExit("request too large")
    try:
        request = json.loads(request_bytes.decode("utf-8"), object_pairs_hook=reject_duplicate_fields)
        if type(request["schema"]) is not int or request["schema"] != 1:
            raise SystemExit("unsupported request schema")
        if not isinstance(request["producer"], str) or not request["producer"].strip():
            raise ValueError("missing producer")
        if not SHA256_PATTERN.fullmatch(request["snapshot"]):
            raise ValueError("missing snapshot")
        batch = request.get("alternatives", False)
        if type(batch) is not bool:
            raise ValueError("invalid alternatives option")
        matches = suggestions(request["probe"], request["laws"], MAX_CANDIDATES if batch else 1)
    except (KeyError, TypeError, ValueError, RecursionError) as error:
        raise SystemExit("invalid suggestion request") from error
    reply = {"schema": 1, "requestHash": hashlib.sha256(request_bytes).hexdigest()}
    if batch:
        reply["candidates"] = [application(match) for match in matches]
    else:
        reply.update(application(matches[0] if matches else None))
    print(json.dumps(reply))


if __name__ == "__main__":
    main()
