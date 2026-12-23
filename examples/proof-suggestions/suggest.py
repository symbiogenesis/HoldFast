# SPDX-License-Identifier: Apache-2.0
"""Suggest a direct application of an imported law from a read-only JSON request."""

import hashlib
import json
import re
import sys

REQUEST_LIMIT = 1 << 20
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
DIGEST = re.compile(r"[0-9a-f]{64}")
ATOM = rf"(?:{IDENTIFIER.pattern}|[0-9]+)"
OPERAND = rf"({ATOM})(?:\s*([+*-])\s*({ATOM}))?"
COMPARISON = re.compile(rf"\s*{OPERAND}\s*(<=|>=|<|>)\s*{OPERAND}\s*")
LOCAL = re.compile(rf"(?:Context:|,)\s*({IDENTIFIER.pattern}): Nat(?=,|$)")
TOKEN = re.compile(rf"{ATOM}|<=|>=|\S")


def operand(first: str, op: str | None, second: str | None) -> list[str]:
    if op is None or second is None:
        return [first]
    return [op, "(", first, ",", second, ")"]


def instantiate(
    statement: str, parameters: list[str], goal: list[str], names: set[str]
) -> str | None:
    """Match one infix conclusion against the probe's prefix display."""
    match = COMPARISON.fullmatch(statement)
    if match is None:
        return None
    a, op1, b, relation, c, op2, d = match.groups()
    pattern = [relation, "(", *operand(a, op1, b), ",", *operand(c, op2, d), ")"]
    if len(pattern) != len(goal):
        return None
    values = {}
    for formal, actual in zip(pattern, goal, strict=True):
        if formal in parameters:
            if actual not in names or values.setdefault(formal, actual) != actual:
                return None
        elif formal != actual:
            return None
    if len(values) != len(parameters):
        return None
    return ", ".join(values[name] for name in parameters)


def suggest(probe: dict, laws: list[dict]) -> str | None:
    if (
        probe["ok"] is not True
        or probe["status"] != "unresolved"
        or probe["kernelReplayed"] is not False
        or not DIGEST.fullmatch(probe["sourceHash"])
        or not DIGEST.fullmatch(probe["lockHash"])
        or not probe["module"]
        or not re.fullmatch(rf"\?{IDENTIFIER.pattern}", probe["hole"])
        or type(probe["offset"]) is not int
        or probe["offset"] < 0
    ):
        raise ValueError("expected a locked open goal")
    tokens = TOKEN.findall(probe["expected"])
    if tokens[:4] != ["Eq", "(", "bool", ","] or tokens[-3:] != [",", "true", ")"]:
        return None
    goal = tokens[4:-3]
    names = set(LOCAL.findall(probe["context"]))
    for law in laws:
        decl = law["declaration"]
        if decl["visibility"] != "public" or decl["kind"] not in ("lemma", "theorem"):
            continue
        if not IDENTIFIER.fullmatch(law["alias"]) or not IDENTIFIER.fullmatch(decl["name"]):
            continue
        if any(
            p["type"] != "Nat" or p["modifier"] is not None or p["const"]
            or not p["name"] or not IDENTIFIER.fullmatch(p["name"])
            for p in decl["parameters"]
        ):
            continue
        parameters = [p["name"] for p in decl["parameters"]]
        for statement in law["ensures"]:
            arguments = instantiate(statement, parameters, goal, names)
            if arguments is not None:
                candidate = f"{law['alias']}.{decl['name']}({arguments})"
                if len(candidate.encode()) <= 4096:
                    return candidate
    return None


def unique_fields(pairs: list[tuple[str, object]]) -> dict:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate field")
    return result


def main() -> None:
    raw = sys.stdin.buffer.read(REQUEST_LIMIT + 1)
    if len(raw) > REQUEST_LIMIT:
        raise SystemExit("request too large")
    try:
        request = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_fields)
        if type(request["schema"]) is not int or request["schema"] != 1:
            raise SystemExit("unsupported request schema")
        if not isinstance(request["producer"], str) or not request["producer"].strip():
            raise ValueError("missing producer")
        if not DIGEST.fullmatch(request["snapshot"]):
            raise ValueError("missing snapshot")
        candidate = suggest(request["probe"], request["laws"])
    except (KeyError, TypeError, ValueError, RecursionError) as error:
        raise SystemExit("invalid suggestion request") from error
    print(json.dumps({
        "schema": 1,
        "requestHash": hashlib.sha256(raw).hexdigest(),
        "candidate": candidate,
        "candidateHash": hashlib.sha256(candidate.encode()).hexdigest() if candidate else None,
    }))


if __name__ == "__main__":
    main()
