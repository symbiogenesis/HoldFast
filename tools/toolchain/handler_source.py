# SPDX-License-Identifier: Apache-2.0
"""Bind a closed [snapshot choice](../../docs/extensions/graded-foundation.md#snapshot-choice-replay)
to its complete surface tree, graded use and reaction stream.
"""

from pathlib import Path
from typing import cast

from toolchain import handler_choice, handler_native, parser
from toolchain.ast import DECIMAL, HoldFastError, position, source_text
from toolchain.hashing import sha256_bytes

type Node = dict[str, parser.Json]


def _error(source: bytes, node: Node, message: str) -> HoldFastError:
    span = node.get("span")
    start = span[0] if isinstance(span, list) and span and type(span[0]) is int else 0
    point = position(source[:start].decode("utf-8"))
    return HoldFastError("type", point.line, point.column, message)


def node_at(source: bytes, node: Node, *path: str | int) -> Node:
    current: parser.Json = node
    for key in path:
        if isinstance(key, str) and isinstance(current, dict) and key in current:
            node = current
            current = current[key]
        elif isinstance(key, int) and isinstance(current, list) and key < len(current):
            current = current[key]
        else:
            raise _error(source, node, f"expected handler component {key}")
    if not isinstance(current, dict):
        raise _error(source, node, "expected a handler expression")
    return current


def match_tree(source: bytes, actual: parser.Json, expected: parser.Json, parent: Node, label: str) -> None:
    """Compare every semantic field, including unused contracts and optional arguments."""
    if isinstance(actual, dict) and isinstance(expected, dict):
        if actual.keys() != expected.keys():
            raise _error(source, actual, f"expected {label} {expected.get('kind', 'identifier')}")
        for key, value in expected.items():
            if key != "span":
                match_tree(source, actual[key], value, actual, label)
    elif isinstance(actual, list) and isinstance(expected, list):
        if len(actual) != len(expected):
            raise _error(source, parent, f"expected {len(expected)} entries in {parent.get('kind')}")
        for a, e in zip(actual, expected, strict=True):
            match_tree(source, a, e, parent, label)
    elif type(actual) is not type(expected) or actual != expected:
        raise _error(source, parent, f"{label} expects {expected!r}, found {actual!r}")


def literal(source: bytes, node: Node, maximum: int) -> int:
    text = node.get("value")
    if (node.get("kind") != "nat" or node.get("suffix") != "" or not isinstance(text, str)
            or not DECIMAL.fullmatch(text) or len(text) > 8 or int(text) > maximum):
        raise _error(source, node, f"expected a natural literal up to {maximum}")
    return int(text)


def _shape(arity: int, domain: str, allowance: int, x: int, y: int) -> bytes:
    params = ", ".join(["bool bit", *(f"bool bit{i}" for i in range(2, arity + 1))])
    args = ", ".join(["pick.Choose()"] * arity)
    return f"""module Snapshot;
public effect Choice {{ bool Choose() resumes(0..2); }}
public Nat Explore(Fn({params}) -> Nat callback @ {domain}({allowance}))
{{
    return handle (callback({args})) as pick
    {{
        Choose() with k => resume k(false) + resume k(true),
        return answer => answer,
    }};
}}
public Nat Trial() {{ return Explore(({params}) => {x} + {y}); }}
""".encode("ascii")


def project(compiled: parser.Build, source: bytes) -> tuple[dict[str, object], int, dict[str, object]]:
    source_text(source)
    tree = parser.parse_source(compiled, source, surface=True)["ast"]
    if not isinstance(tree, dict):
        raise _error(source, {}, "expected a snapshot choice module")
    explore = node_at(source, tree, "declarations", 1)
    grade = node_at(source, explore, "parameters", 0, "grade")
    domain = node_at(source, grade, "callee", "name").get("text")
    if not isinstance(domain, str) or domain not in ("NatExact", "NatBound"):
        raise _error(source, grade, "callback usage requires NatExact or NatBound")
    allowance = literal(source, node_at(source, grade, "arguments", 0, "value"), 1024)
    handler = node_at(source, explore, "body", "statements", 0, "value")
    args = node_at(source, handler, "value").get("arguments")
    if not isinstance(args, list) or not 1 <= len(args) <= 4:
        raise _error(source, handler, "expected one through four choice arguments")
    arity = len(args)
    body = node_at(source, tree, "declarations", 2, "body", "statements", 0, "value",
               "arguments", 0, "value", "body")
    x = literal(source, node_at(source, body, "left"), 255)
    y = literal(source, node_at(source, body, "right"), 255)
    canonical = _shape(arity, domain, allowance, x, y)
    expected = parser.parse_source(compiled, canonical, surface=True)["ast"]
    match_tree(source, tree, expected, tree, "snapshot choice")
    calls = 2 ** arity
    if calls > allowance or (domain == "NatExact" and calls != allowance):
        raise _error(source, grade, f"{domain} allowance {allowance} cannot justify {calls} callback uses")
    program: object = "call"
    for _ in range(arity):
        program = [program, program]
    spec: dict[str, object] = {
        "program": program, "snapshot": [x, y], "domain": domain, "allowance": allowance,
        "scope": [0], "outside": [],
        "capture": [{"kind": "handler", "resources": [["shared", 0]]}, {"kind": "closure", "resources": []}],
        "capacity": arity + 1, "first": 0, "last": 2 * calls - 2, "work": 3 * (2 * calls - 1) + 2 * calls,
    }
    origins: dict[str, object] = {
        "handler": handler["span"], "grade": grade["span"], "callback": body["span"],
        "operations": [node_at(source, handler, "value", "arguments", i, "value")["span"] for i in range(arity)],
        "resumptions": [node_at(source, handler, "clauses", 0, "body", side)["span"] for side in ("left", "right")],
    }
    return spec, arity, origins


def qualify(root: Path, compiled: parser.Build, source: bytes) -> dict[str, object]:
    spec, arity, origins = project(compiled, source)
    report = handler_choice.check(root, spec, sha256_bytes(source), arity=arity)
    report["native"] = handler_native.replay(
        root, arity, cast("list[int]", spec["snapshot"]), cast("list[int]", report["code"]),
    )
    return report | {"arity": arity, "origins": origins, "parser": compiled.receipt["scope"]}
