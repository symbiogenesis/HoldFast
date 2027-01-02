# SPDX-License-Identifier: Apache-2.0
"""Build and compare the [HoldFast pure grammar](parser/Pure.hf) at the host C11 endpoint."""

import re
import shutil
import subprocess
import tempfile
from collections.abc import Callable, Generator, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from itertools import chain, groupby
from pathlib import Path
from typing import NoReturn, cast

import toolchain
from toolchain import ast, migration, parser, sync_lowering
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import canonical_bytes, json_digest
from toolchain.surface_syntax import nodes

_GRAMMAR = "tools/toolchain/parser/Pure.hf"
_DRIVER = "tools/toolchain/parser/pure_driver.c"
_DECLARATIONS = "tools/toolchain/parser/Declarations.hf"
_DECL_DRIVER = "tools/toolchain/parser/declarations_driver.c"
_TYPES = "tools/toolchain/parser/Types.hf"
_TYPE_DRIVER = "tools/toolchain/parser/types_driver.c"
_EXPRESSIONS = "tools/toolchain/parser/Expressions.hf"
_EXPR_DRIVER = "tools/toolchain/parser/expressions_driver.c"
_INPUTS = (
    _GRAMMAR, _DRIVER, _DECLARATIONS, _DECL_DRIVER, _TYPES, _TYPE_DRIVER, _EXPRESSIONS, _EXPR_DRIVER,
    "tools/toolchain/native_parser.py", "tools/toolchain/sync_lowering.py",
    "tools/toolchain/ast.py", "tools/toolchain/__init__.py", "tools/toolchain/scalar.py", "tools/toolchain/migration.py",
    *parser.INPUT_PATHS, "tools/toolchain/surface_syntax.py",
)

# Shared action numbers in [the predictive grammar](parser/Pure.hf).
_SHIFT, _ACCEPT, _MARK = 32, 35, 192
# Check the emitted field names in source order, independently of their
# child positions, punctuation and list widths.
_SCHEMA = {
    "file": {"name declarations"},
    "function": {"result name parameters body", "const result name parameters body"},
    "constant": {"type name value"},
    "parameter": {"type name", "const type name"},
    "type": {"name"},
    "expression_body": {"value"},
    "block": {"bindings exit"},
    "let": {"name value", "type name value"},
    "constant_local": {"type name value"},
    "reassignment": {"name value"},
    "return": {"value"},
    "if": {"condition then else"},
    "argument": {"label value"},
    "nat": {"value"},
    "bool": {"value"},
    "name": {"name"},
    "call": {"callee arguments", "qualifier callee arguments"},
    "group": {"value"},
    "unary": {"operator value"},
    "binary": {"left operator right"},
}
_KINDS = tuple(_SCHEMA)
_BINARY = _MARK + len(_KINDS)
_FAILURES = {5: "unsupported", 6: "syntax", 7: "limit"}
_HEADER = {64: "module", 65: "import", 66: "path", 67: "alias", 68: "item", 69: "item_alias"}

type _Name = tuple[str, str, int, int]


@dataclass(frozen=True, slots=True)
class SurfaceIndex:
    pairs: dict[int, tuple[int, str]]
    layout: list[list[int]]
    names: list[_Name]
    declarations: list[dict[str, object]]
    types: list[dict[str, object]]
    templates: list[dict[str, object]]
    controls: list[dict[str, object]]
    statements: list[dict[str, object]]


def _join_paths(parts: list[_Name]) -> list[_Name]:
    """Join dotted paths once, preserving trivia inside their original spans."""
    names: list[_Name] = []
    for role, group in groupby(parts, key=lambda entry: entry[0]):
        if role in {"module", "path"}:
            path = list(group)
            names.append((role, ".".join(part[1] for part in path), path[0][2], path[-1][3]))
        else:
            names.extend(group)
    # The projection must have a module and one path for each import.
    # Aliases on selected items are attached to the preceding item.
    previous = ""
    for role, *_ in names:
        if previous == "":
            valid = role == "module"
        elif previous == "import":
            valid = role == "path"
        else:
            valid = (role == "import" or (role == "alias" and previous == "path")
                     or (role == "item_alias" and previous == "item")
                     or (role == "item" and previous in {"path", "item", "item_alias"}))
        if not valid:
            raise ValueError("misplaced surface name")
        previous = role
    if previous in {"", "import"}:
        raise ValueError("missing surface module or import path")
    return names


type _Node = dict[str, object]


# [Declaration events](parser/Declarations.hf#Describe). The declaration
# order is preorder. Parent indices distinguish equal spellings in siblings.
_DECL_KINDS = dict(enumerate((
    "import", "alias", "namespace", "machine", "interface", "hardware", "impl", "record", "distinct",
    "union", "inductive", "coinductive", "domain", "effect", "effect_set", "view", "associated_type",
    "universe", "definition", "theorem", "lemma", "state", "register", "transition", "rule", "schedule",
    "cycle", "function", "property", "field", "constant", "constructor", "effect_operation", "domain_entry",
    "schedule_entry",
), 70))
_CLAUSES = {115: "effects", 150: "requires", 151: "ensures", 152: "restores", 153: "decreases",
            154: "invariant", 155: "progress", 156: "where", 157: "always"}
_GENERICS = {109: "type", 121: "effect", 140: "ghost", 144: "captures", 145: "grade", 146: "region"}
_ANNOTATIONS = {123: "type", 124: "modified_type", 125: "function_type", 126: "computed_type",
                127: "parenthesized_type"}
_FIELDS = {107: "name", 108: "type", 113: "cancel", 114: "body", 117: "target", 118: "interface",
           120: "kind_annotation"}


def _check_binders(row: _Node) -> None:
    for part in cast("list[_Node]", row["parameters"]):
        if "type" not in part:
            raise ValueError("missing parameter type")
        start, stop = cast("list[int]", part["span"])
        left, right = cast("list[int]", part["type"])
        if bool(part.get("const")) != (start < left):
            raise ValueError("misplaced const parameter")
        for key in ("name", "grade"):
            if key in part:
                first, last = cast("list[int]", part[key])
                if first < right:
                    raise ValueError("overlapping parameter components")
                right = last
        if right != stop:
            raise ValueError("incomplete parameter")
    for part in cast("list[_Node]", row["generics"]):
        if "name" not in part:
            raise ValueError("missing generic name")
        mode = part["mode"]
        if "type" not in part:
            if mode in ("ghost", "grade"):
                raise ValueError("missing generic annotation")
            continue
        start, stop = cast("list[int]", part["name"])
        left, right = cast("list[int]", part["type"])
        if mode == "ghost" and right <= start:
            continue
        if mode not in ("grade", "type") or left < stop:
            raise ValueError("misplaced generic annotation")


def _outline(source: bytes, layout: list[list[int]], events: Iterator[tuple[int, int, int, list[int], bool]],
             failed: bool, *, typed: bool = False) -> list[_Node]:
    """Validate ownership, nesting and token alignment before publishing a declaration index."""
    tokens = {a: i for i, (a, b) in enumerate(layout) if not source[a:b].startswith((b"//", b"/*"))}
    ends = {b: i for i, (a, b) in enumerate(layout) if a in tokens}
    stack: list[int] = []
    rows: list[_Node] = []
    final = 0
    for code, start, stop, _, last in events:
        if code in _FAILURES and last and failed and not rows and 0 <= start == stop <= len(source):
            _refuse(source, _FAILURES[code], start)
        if code == _ACCEPT and last != typed and (typed or not failed) and start == stop == len(source) and not stack:
            return rows
        if code == 112 and stack and start == stop and stop in ends and stop >= final:
            row = rows[stack.pop()]
            span = cast("list[int]", row["span"])
            if source[stop - 1:stop] not in (b";", b"}") or span[1] > stop:
                raise ValueError("invalid declaration end")
            if "name" not in row and row["kind"] not in ("cycle", "impl", "domain_entry"):
                raise ValueError("missing declaration name")
            _check_binders(row)
            span[1] = stop
            final = stop
            continue
        if start not in tokens or stop not in ends or start >= stop or start < final:
            raise ValueError("misaligned declaration event")
        if code in _DECL_KINDS:
            if len(stack) >= 257 or (stack and start < cast("list[int]", rows[stack[-1]]["span"])[1]):
                raise ValueError("invalid declaration nesting")
            rows.append({"kind": _DECL_KINDS[code], "span": [start, stop], "parent": stack[-1] if stack else None,
                         "generics": [], "parameters": [], "contracts": [], "modifiers": []})
            stack.append(len(rows) - 1)
            continue
        if not stack:
            raise ValueError("unowned declaration event")
        row = rows[stack[-1]]
        extent = cast("list[int]", row["span"])
        if start < extent[0]:
            raise ValueError("declaration field outside parent")
        extent[1] = max(extent[1], stop)
        if code == 119:
            modifiers = [source[a:b].decode("ascii") for a, b in layout[tokens[start]:ends[stop] + 1] if a in tokens]
            if row["modifiers"] or any(m not in {"private", "internal", "public", "const", "async"} for m in modifiers):
                raise ValueError("invalid declaration modifiers")
            if row["kind"] == "constant" and modifiers[-1:] == ["const"]:
                modifiers.pop()
            row["modifiers"] = modifiers
        elif code in _FIELDS:
            field = _FIELDS[code]
            if field in row:
                raise ValueError(f"duplicate declaration {field}")
            if field == "name":
                parts = [source[a:b].decode("ascii") for a, b in layout[tokens[start]:ends[stop] + 1] if a in tokens]
                if (len(parts) % 2 != 1 or any(word != "." for word in parts[1::2])
                        or any(not ast.IDENTIFIER.fullmatch(word) for word in parts[::2])):
                    raise ValueError("invalid declaration name")
            row[field] = [start, stop]
        elif code in (110, 122) or code in _GENERICS or code in _CLAUSES:
            part: _Node = {"span": [start, stop]}
            if code in _CLAUSES:
                key = "contracts"
                part["role"] = _CLAUSES[code]
            elif code in _GENERICS:
                key = "generics"
                part["mode"] = _GENERICS[code]
            else:
                key = "parameters"
                if code == 122:
                    part["const"] = True
            cast("list[_Node]", row[key]).append(part)
        elif code in (111, 116, 128) or code in _ANNOTATIONS:
            key = "contracts" if code == 116 else "parameters" if row["parameters"] else "generics"
            items = cast("list[_Node]", row[key])
            field = "type" if code in _ANNOTATIONS else "grade" if code == 128 else "name"
            if not items or field in items[-1] or (field == "grade" and key != "parameters"):
                raise ValueError("unowned or duplicate binder component")
            lo, hi = cast("list[int]", items[-1]["span"])
            if not lo <= start < stop <= hi or (field == "name" and tokens[start] != ends[stop]):
                raise ValueError("binder outside declaration field")
            items[-1][field] = [start, stop]
            if code in _ANNOTATIONS:
                items[-1]["type_kind"] = _ANNOTATIONS[code]
        else:
            raise ValueError("invalid declaration event")
    raise ValueError("missing declaration verdict")


# [Type events](parser/Types.hf#Types) distinguish equal-span nodes by
# explicit pushes, including callable parameters without names or grades.
_TYPE_KINDS = dict(enumerate((
    "type", "modified_type", "computed_type", "tuple_type", "group_type", "type_argument",
    "lifetime", "function_type", "generic_parameter", "parameter", "capture", "type_constraint",
    "group", "operator", "bool", "nat", "string", "character", "hole",
    "let", "var", "constant_local",
), 11))
_TYPE_ROOTS = {"type", "modified_type", "computed_type", "tuple_type", "group_type", "function_type"}
_LOCAL_KEYWORDS = {"let": b"let", "var": b"var", "constant_local": b"const"}
_ITERATION_MODES = {"iteration_value": b"let", "iteration_in": b"in", "iteration_ref": b"ref"}
_TYPE_KINDS.update(enumerate(("iteration_binding", *_ITERATION_MODES, "iteration_name", "iteration_grade",
                              "iteration_index"), 36))


def _type_sites(declarations: list[_Node]) -> list[tuple[list[int], str]]:
    sites: list[tuple[list[int], str]] = []
    for row in declarations:
        sites.extend((cast("list[int]", row[key]), "body") for key in ("body", "cancel") if key in row)
        sites.extend((cast("list[int]", row[key]), "type" if key == "interface" else "")
                     for key in ("type", "target", "interface", "kind_annotation") if key in row)
        for key in ("generics", "parameters", "contracts"):
            for part in cast("list[_Node]", row[key]):
                if part.get("role") == "where":
                    sites.append((cast("list[int]", part["span"]), "type_constraint"))
                elif "type" in part:
                    sites.append((cast("list[int]", part["type"]), str(part["type_kind"])))
    return sorted(sites)


def _type_shape(kind: str, children: list[str]) -> bool:
    if kind == "iteration_binding":
        if not children or children[0] not in _ITERATION_MODES:
            return False
        i = 2 if len(children) > 1 and children[1] in _TYPE_ROOTS else 1
        return children[i:i + 1] == ["iteration_name"] and children[i + 1:] in (
            [], ["iteration_grade"], ["iteration_index"], ["iteration_grade", "iteration_index"],
        )
    if any(child.startswith("iteration_") for child in children):
        return False
    if kind == "type":
        return all(child not in {"parameter", "generic_parameter", "capture", "type_constraint"}
                   and child not in _LOCAL_KEYWORDS for child in children)
    if kind == "type_constraint":
        return bool(children) and all(child == "type" for child in children)
    if kind == "tuple_type":
        return len(children) >= 2 and all(child in _TYPE_ROOTS for child in children)
    if kind == "function_type":
        i = 0
        for role in ("generic_parameter", "parameter"):
            while i < len(children) and children[i] == role:
                i += 1
        if i == len(children) or children[i] not in _TYPE_ROOTS - {"function_type"}:
            return False
        i += 1
        if children[i:i + 1] == ["capture"]:
            i += 1
        return all(child in _TYPE_ROOTS for child in children[i:])
    if kind == "generic_parameter" and not children:
        return True
    if kind in _LOCAL_KEYWORDS or kind in {"group_type", "modified_type", "type_argument", "parameter", "generic_parameter"}:
        if kind == "modified_type" and children[:1] == ["lifetime"]:
            children = children[1:]
        return len(children) == 1 and children[0] in _TYPE_ROOTS
    return not children


_CONTROL = dict(enumerate(("if", "while", "match", "return", "break", "continue", "return_clause"), 173))
_KEYWORDS = {kind.encode() for kind in _CONTROL.values() if kind != "return_clause"}
_EXPR = dict(enumerate(("name", "bool", "nat", "string", "character", "hole", "pipe_placeholder", "unary",
                        "binary", "pipe", "range", "member", "propagate"), 50))
_EXPR.update(enumerate(("group", "index", "argument", "call", "unit", "comparison_chain"), 64))
_EXPR.update(enumerate(("tuple", "generic_application", "if_expression", "lambda",
                        "lambda_parameter", "operator", "out_variable"), 72))
_ATOMS = frozenset({"name", "bool", "nat", "string", "character", "hole", "pipe_placeholder", "unit"})
_INFIX = frozenset(b"==> <==> || && == != < <= > >= | ^ & + - * / %".split())
_PREFIX = frozenset(b"! - ~ * & move in ref out await spawn commit".split())
_SYMBOLIC = _INFIX | {b"!", b"~"}
_GENERIC_FOLLOWERS = frozenset(b"( ) ] } : ; , . ? == != | |> ^ && || & [ => ~> < <= >= is as".split())
_ARGUMENT_KINDS = {code + 80: _TYPE_KINDS[code] for code in (11, 12, 13, 16, 17, 18, 23, 24, 25, 26, 27, 28, 29)}
_SPECIAL_LEAVES = frozenset({"lambda_parameter", "out_variable", "operator", "generic_argument"})
_ATTACHED = {"call": "argument", "generic_application": "generic_argument", "lambda": "lambda_parameter"}


def _leaf(kind: str, word: bytes) -> bool:
    if kind == "name":
        return bool(ast.IDENTIFIER.fullmatch(word.decode()) and word not in {b"true", b"false"})
    if kind == "bool":
        return word in {b"true", b"false"}
    if kind == "nat":
        return word[:1].isdigit()
    if kind == "hole":
        return word.startswith(b"?") and bool(ast.IDENTIFIER.fullmatch(word[1:].decode()))
    if kind == "pipe_placeholder":
        return word == b"$"
    quote = b'"' if kind == "string" else b"'"
    return len(word) > 1 and word.startswith(quote) and word.endswith(quote)


def _generic_site(kind: str, parts: list[bytes]) -> bool:
    """Check the outer argument category without interpreting a computed type or grouped value."""
    first = parts[0]
    if kind in _ATOMS:
        return len(parts) == 1 and _leaf(kind, first)
    if kind == "lifetime":
        return len(parts) == 1 and first.startswith(b"'") and _leaf("name", first[1:])
    if kind == "operator":
        return len(parts) == 3 and first == b"(" and parts[1] in _SYMBOLIC and parts[2] == b")"
    if kind == "group":
        return (len(parts) >= 3 and first == b"(" and parts[-1] == b")"
                and not (len(parts) == 3 and parts[1] in _SYMBOLIC))
    if kind == "computed_type":
        return len(parts) >= 4 and parts[:2] == [b"type", b"["] and parts[-1] == b"]"
    if kind == "type_argument":
        return len(parts) >= 2 and first == b"type" and parts[1] != b"["
    if kind == "function_type":
        return first in {b"Fn", b"FnMut", b"FnOnce"} and b"->" in parts
    if kind == "modified_type":
        return len(parts) > 1 and (first in _PREFIX | {b"ghost", b"tracked", b"scoped", b"owned"}
                                   or parts[:2] == [b"shared", b"ref"])
    if kind != "type" or not _leaf("name", first):
        return False
    i = 1
    while i + 1 < len(parts) and parts[i] == b"." and _leaf("name", parts[i + 1]):
        i += 2
    return i == len(parts) or (i + 2 < len(parts) and parts[i] == b"<" and parts[-1] == b">")


def _expression(words: list[bytes], tokens: list[tuple[int, int]], starts: dict[int, int], ends: dict[int, int],
                events: Iterator[tuple[int, int, int, list[int], bool]], control: list[int],
                left: int, right: int) -> list[_Node] | str:
    """Rebuild [postorder reductions](parser/Expressions.hf#Expression) and check every token between children."""
    rows: list[_Node] = []
    stack: list[int] = []
    bounds: list[tuple[int, int]] = []

    def separated(i: int, j: int, children: list[int]) -> bool:
        for index, child in enumerate(children):
            a, b = bounds[child]
            if (index and (i >= j or words[i] != b",")) or a != i + int(bool(index)) or b > j:
                return False
            i = b
        return i == j or (bool(children) and i + 1 == j and words[i] == b",")

    def gaps(kind: str, i: int, j: int, children: list[int]) -> tuple[bool, int | None]:
        if kind == "unit":
            return words[i:j] == [b"(", b")"], None
        if kind in _ATOMS:
            return i + 1 == j and _leaf(kind, words[i]), None
        if kind == "operator":
            return _generic_site(kind, words[i:j]), i + 1
        if kind == "out_variable":
            return (i + 3 == j and words[i] == b"out" and words[i + 1] in {b"var", b"let"}
                    and _leaf("name", words[i + 2])), i + 2
        if kind == "lambda_parameter":
            return i + 1 == j and _leaf("name", words[i]), i
        a, b = bounds[children[0]]
        if kind == "lambda":
            body, end = bounds[children[-1]]
            if end != j or body <= i or words[body - 1] != b"=>":
                return False, None
            if i == a and len(children) == 2:
                return b + 1 == body, None
            return (body >= i + 3 and words[i] == b"(" and words[body - 2] == b")"
                    and separated(i + 1, body - 2, children[:-1])), None
        if kind == "tuple":
            return (len(children) >= 2 and words[i] == b"(" and words[j - 1] == b")"
                    and separated(i + 1, j - 1, children)), None
        if kind == "if_expression":
            c, d = bounds[children[1]]
            e, f = bounds[children[2]]
            return (i + 2 == a and words[i:a] == [b"if", b"("] and c == b + 1 and words[b] == b")"
                    and e == d + 1 and words[d] == b"else" and f == j), None
        if kind == "group":
            return (i + 1, j - 1) == (a, b) and words[i] == b"(" and words[b] == b")", None
        if kind == "unary":
            return j == b and ((a == i + 1 and words[i] in _PREFIX) or words[i:a] == [b"shared", b"ref"]), i
        if kind == "argument":
            if i == a:
                return j == b, None
            return (i + 2, j) == (a, b) and _leaf("name", words[i]) and words[i + 1] == b":", i
        if i != a or b >= j:
            return False, None
        if kind == "member":
            return b + 2 == j and words[b] == b"." and _leaf("name", words[b + 1]), b + 1
        if kind == "propagate":
            return b + 1 == j and words[b] == b"?", None
        if kind == "comparison_chain":
            direction = b""
            for child in children[1:]:
                c, d = bounds[child]
                if b >= j or b + 1 != c or words[b] not in {b"<", b"<=", b"==", b">=", b">"}:
                    return False, None
                if words[b] != b"==":
                    if direction and direction != words[b][:1]:
                        return False, None
                    direction = words[b][:1]
                b = d
            return len(children) >= 3 and b == j, None
        if kind == "call":
            return words[b] == b"(" and words[j - 1] == b")" and separated(b + 1, j - 1, children[1:]), None
        if kind == "generic_application":
            return (len(children) >= 2 and words[b] == b"<" and words[j - 1] == b">"
                    and j < len(words) and words[j] in _GENERIC_FOLLOWERS
                    and separated(b + 1, j - 1, children[1:])), None
        c, d = bounds[children[1]]
        if kind == "index":
            return (b + 1, j - 1) == (c, d) and words[b] == b"[" and words[d] == b"]", None
        operators = _INFIX if kind == "binary" else {b"|>" if kind == "pipe" else b".."}
        return (b + 1, j) == (c, d) and words[b] in operators, b if kind == "binary" else None

    for code, start, stop, _, last in events:
        if last:
            break
        if code == 71 and [start, stop] == control and not rows:
            return "unsupported"
        if code == 70 and [start, stop] == control and len(stack) == 1 and bounds[-1] == (left, right):
            if rows[-1]["kind"] in _ATTACHED.values() or rows[-1]["kind"] == "out_variable":
                break
            return rows
        category = _ARGUMENT_KINDS.get(code)
        kind = "generic_argument" if category is not None else _EXPR.get(code)
        if kind is None or start not in starts or stop not in ends:
            break
        i, j = starts[start], ends[stop] + 1
        if not left <= i < j <= right:
            break
        count = 0 if kind in _ATOMS | _SPECIAL_LEAVES else 2 if kind in {"binary", "range", "pipe", "index"} else 1
        if kind == "if_expression":
            count = 3
        if kind in {"comparison_chain", "tuple", "lambda", "generic_application", "call"}:
            count = 0
            while count < len(stack) and bounds[stack[-1 - count]][0] >= i:
                count += 1
        if count > len(stack) or (not count and kind not in _ATOMS | _SPECIAL_LEAVES):
            break
        children = stack[len(stack) - count:]
        roles = [rows[child]["kind"] for child in children]
        if kind in _ATTACHED:
            args, value = (roles[:-1], roles[-1:]) if kind == "lambda" else (roles[1:], roles[:1])
            if any(role != _ATTACHED[kind] for role in args):
                break
        else:
            value = roles
        if any(role in _ATTACHED.values() or (role == "out_variable" and kind != "argument") for role in value):
            break
        valid, token = (_generic_site(category, words[i:j]), None) if category is not None else gaps(kind, i, j, children)
        if not valid:
            break
        del stack[len(stack) - count:]
        stack.append(len(rows))
        bounds.append((i, j))
        row: _Node = {"kind": kind, "span": [start, stop], "children": children}
        if category is not None:
            row["category"] = category
        if kind == "comparison_chain":
            row["operators"] = [list(tokens[bounds[child][1]]) for child in children[:-1]]
        if token is not None:
            final = bounds[children[0]][0] - 1 if kind == "unary" else token
            row["token"] = [tokens[token][0], tokens[final][1]]
        rows.append(row)
    raise ValueError(f"invalid expression reduction, token gap or control boundary at {control}")


def _exit_end(words: list[bytes], first: int) -> int:
    depth = 0
    for i in range(first, len(words)):
        part = words[i]
        if part in (b"(", b"[", b"{"):
            depth += 1
        elif part in (b")", b"]", b"}") or (part.startswith(b":") and part.endswith(b"}")):
            depth -= 1
        if depth < 0 or (part == b";" and not depth):
            return i
    raise ValueError("unterminated exit or handler clause")


def _controls(source: bytes, layout: list[list[int]], pairs: dict[int, tuple[int, str]],
              events: Iterator[tuple[int, int, int, list[int], bool]], failed: bool) -> list[_Node]:
    """Bind every control to its keyword and its own terminator in the expanded stream."""
    tokens = [(a, b) for a, b in layout if not source[a:b].startswith((b"//", b"/*"))]
    words = [source[a:b] for a, b in tokens]
    starts = {a: i for i, (a, _) in enumerate(tokens)}
    ends = {b: i for i, (_, b) in enumerate(tokens)}
    rows: list[_Node] = []
    for i, word in enumerate(words):
        if word not in _KEYWORDS:
            continue
        event = next(events, None)
        if event is None:
            raise ValueError("missing control event")
        code, start, stop, _, last = event
        if code in _FAILURES and last and failed and not rows and 0 <= start == stop <= len(source):
            _refuse(source, _FAILURES[code], start)
        role = _CONTROL.get(code)
        if (role is None or start != tokens[i][0] or stop not in ends or start >= stop or last
                or word != (b"return" if role == "return_clause" else role.encode())):
            raise ValueError("mismatched control keyword")
        left, right = i + 1, ends[stop]
        if role in ("if", "while", "match"):
            if (left + 1 >= right or words[left] != b"(" or words[right] != b")"
                    or pairs.get(tokens[left][0], (0, ""))[0] != stop):
                raise ValueError("misplaced control parentheses")
            left += 1
        elif role == "return_clause":
            if (left != right or not ast.IDENTIFIER.fullmatch(words[left].decode("ascii"))
                    or words[right + 1:right + 2] != [b"=>"] or words[_exit_end(words, left)] != b"}"):
                raise ValueError("misplaced return clause binder")
            right += 1
        elif (left > right or words[right] != b";" or (role == "continue" and left != right)
              or _exit_end(words, left) != right):
            raise ValueError("misplaced exit terminator")
        operand = [tokens[left][0], tokens[right - 1][1]] if left < right else None
        row: _Node = {"kind": role, "span": [start, stop], "operand": operand}
        if operand is not None and role != "return_clause":
            row["expression"] = _expression(words, tokens, starts, ends, events, [start, stop], left, right)
        rows.append(row)
    if next(events, None) != (_ACCEPT, len(source), len(source), [], False):
        raise ValueError("missing control index verdict")
    return rows


_STATEMENTS = dict(enumerate((
    "while", "foreach", "match", "case", "proof", "scope", "using_block", "open_invariant", "effects_block",
    "assert", "let_else", "var_else", "let", "var", "constant_local", "return", "break", "continue", "using",
    "assignment", "expression_statement", "calc", "next",
), 113))
_STATEMENTS.update({110: "block", 111: "if"})
_BLOCK_OWNERS = {"while", "foreach", "proof", "scope", "using_block", "open_invariant", "effects_block",
                 "let_else", "var_else"}
_STATEMENT_HEADS = {"constant_local": b"const", "using_block": b"using", "open_invariant": b"open",
                    "effects_block": b"effect", "let_else": b"let", "var_else": b"var"}


def _statements(source: bytes, layout: list[list[int]], declarations: list[_Node], pairs: dict[int, tuple[int, str]],
                events: Iterator[tuple[int, int, int, list[int], bool]], failed: bool) -> list[_Node]:
    """Bind [postorder statements](parser/Expressions.hf#Statements) to block roots and check branch ownership."""
    tokens = [(a, b) for a, b in layout if not source[a:b].startswith((b"//", b"/*"))]
    words = [source[a:b] for a, b in tokens]
    starts = {a: i for i, (a, _) in enumerate(tokens)}
    ends = {b: i + 1 for i, (_, b) in enumerate(tokens)}
    expected = [span for decl in declarations for key in ("body", "cancel") if key in decl
                and source[(span := cast("list[int]", decl[key]))[0]:span[0] + 1] == b"{"]
    rows: list[_Node] = []
    bounds: list[tuple[int, int]] = []
    stack: list[int] = []
    dangling: list[bool] = []

    def check(kind: str, i: int, j: int, children: list[int]) -> bool:
        if kind != "match" and any(rows[k]["kind"] == "case" for k in children):
            return False
        if (kind not in {"case", "assignment", "expression_statement", "block"}
                and words[i] != _STATEMENT_HEADS.get(kind, kind.encode())):
            return False
        if kind in {"block", "match"}:
            if words[j - 1] != b"}":
                return False
            cursor = i + 1
            if kind == "match":
                if any(rows[k]["kind"] != "case" for k in children):
                    return False
                cursor = bounds[children[0]][0] if children else j - 1
            if cursor <= i or words[cursor - 1] != b"{":
                return False
            for k in children:
                a, b = bounds[k]
                if a != cursor or b >= j:
                    return False
                cursor = b + int(kind == "match" and words[b] == b",")
            return cursor == j - 1
        if kind == "if":
            if len(children) not in (1, 2) or i + 1 >= j or words[i + 1] != b"(":
                return False
            a, b = bounds[children[0]]
            if a <= i + 2 or pairs.get(tokens[i + 1][0], (0, ""))[0] != tokens[a - 1][1]:
                return False
            if len(children) == 1:
                return b == j
            return not dangling[children[0]] and b < j and words[b] == b"else" and bounds[children[1]] == (b + 1, j)
        if kind == "case":
            return (len(children) == 1 and bounds[children[0]][1] == j and bounds[children[0]][0] > i
                    and words[bounds[children[0]][0] - 1] == b"=>")
        if kind in _BLOCK_OWNERS or (kind == "assert" and children):
            if len(children) != 1 or rows[children[0]]["kind"] != "block":
                return False
            a, b = bounds[children[0]]
            return b == j and a > i and (kind not in {"let_else", "var_else", "assert"}
                                         or words[a - 1] == (b"by" if kind == "assert" else b"else"))
        if kind == "calc":
            return not children and i + 2 < j and words[i + 1] == b"{" and words[j - 1] == b"}"
        return not children and words[j - 1] == b";" and _exit_end(words, i) == j - 1

    for code, start, stop, _, last in events:
        if code in _FAILURES and last and failed and not rows and 0 <= start == stop <= len(source):
            _refuse(source, _FAILURES[code], start)
        if code == _ACCEPT and not last and start == stop == len(source):
            if [rows[k]["span"] for k in stack] != expected or any(rows[k]["kind"] != "block" for k in stack):
                raise ValueError("statement roots disagree with declaration bodies")
            return rows
        kind = _STATEMENTS.get(code)
        if last or kind is None or start not in starts or stop not in ends or start >= stop:
            break
        i, j = starts[start], ends[stop]
        children: list[int] = []
        while stack and bounds[stack[-1]][0] >= i:
            children.append(stack.pop())
        children.reverse()
        if (stack and bounds[stack[-1]][1] > i) or not check(kind, i, j, children):
            raise ValueError(f"misplaced {kind} statement at bytes {start}..{stop}")
        dangling.append(kind == "if" and (len(children) == 1 or dangling[children[1]]))
        stack.append(len(rows))
        bounds.append((i, j))
        rows.append({"kind": kind, "span": [start, stop], "children": children})
    raise ValueError("invalid statement event or missing verdict")


def _types(source: bytes, layout: list[list[int]], declarations: list[_Node],
           events: Iterator[tuple[int, int, int, list[int], bool]], failed: bool) -> list[_Node]:
    """Check every type root against its declaration and each child against the open frame."""
    tokens = [(a, b) for a, b in layout if not source[a:b].startswith((b"//", b"/*"))]
    starts = {a: i for i, (a, _) in enumerate(tokens)}
    ends = {b: i + 1 for i, (_, b) in enumerate(tokens)}
    sites = _type_sites(declarations)
    site = floor = 0
    rows: list[_Node] = []
    stack: list[tuple[int, list[int]]] = []

    def gap(first: int, end: int) -> bytes:
        return b"".join(source[a:b] for a, b in tokens[first:end])

    def iteration(first: int, end: int, children: list[int]) -> bool:
        if gap(first, first + 1) != b"foreach" or gap(first + 1, first + 2) != b"(":
            return False
        i = first + 2
        for child in children:
            left, right = cast("list[int]", rows[child]["span"])
            role = str(rows[child]["kind"])
            if role == "iteration_grade":
                if gap(i, i + 1) != b"@":
                    return False
                i += 1
            elif role == "iteration_index":
                if gap(i, i + 1) != b"," or gap(i + 1, i + 2) != b"let":
                    return False
                i += 2
            if i != starts[left]:
                return False
            i = ends[right]
            if role in _ITERATION_MODES and (i != starts[left] + 1 or source[left:right] != _ITERATION_MODES[role]):
                return False
            if role in ("iteration_name", "iteration_index") and (
                    i != starts[left] + 1 or not ast.IDENTIFIER.fullmatch(source[left:right].decode("ascii"))):
                return False
        return i == end and gap(i, i + 1) == b"in"

    def named(first: int, end: int, children: list[int]) -> bool:
        i = first
        while i < end:
            a, b = tokens[i]
            if not ast.IDENTIFIER.fullmatch(source[a:b].decode("ascii")):
                return False
            i += 1
            if i == end or gap(i, i + 1) != b".":
                break
            i += 1
        if not children:
            return i == end
        for index, child in enumerate(children):
            left, right = cast("list[int]", rows[child]["span"])
            if gap(i, starts[left]) != (b"<" if index == 0 else b","):
                return False
            i = ends[right]
        return gap(i, end) in (b">", b",>")
    for code, start, stop, _, last in events:
        if code in _FAILURES and last and failed and not rows and 0 <= start == stop <= len(source):
            _refuse(source, _FAILURES[code], start)
        while not stack and site < len(sites) and sites[site][1] == "body" and start >= sites[site][0][1]:
            site += 1
        if code == _ACCEPT and last and not failed and start == stop == len(source) and not stack and site == len(sites):
            return rows
        if site >= len(sites) or start not in starts:
            raise ValueError("unowned type event")
        (lo, hi), expected = sites[site]
        if code == 10 and start == stop:
            if (len(stack) > ast.MAX_SYNTAX_DEPTH or not max(floor, lo) <= start < hi
                    or (not stack and expected != "body" and start != lo)):
                raise ValueError("misplaced type opening")
            rows.append({"span": [start, start], "parent": stack[-1][0] if stack else None})
            stack.append((len(rows) - 1, []))
            floor = start
            continue
        if not stack or code not in _TYPE_KINDS or stop not in ends or not start < stop <= hi or stop < floor:
            raise ValueError("invalid type completion")
        index, children = stack.pop()
        kind = _TYPE_KINDS[code]
        kinds = [str(rows[child]["kind"]) for child in children]
        if (rows[index]["span"] != [start, start] or not _type_shape(kind, kinds)
                or (kind == "type" and not named(starts[start], ends[stop], children))):
            raise ValueError("invalid type children or opening")
        rows[index].update(kind=kind, span=[start, stop])
        if stack:
            stack[-1][1].append(index)
        elif expected == "body" and kind == "iteration_binding":
            if not iteration(starts[start], ends[stop], children):
                raise ValueError("misplaced iteration mode, binder or separator")
        elif expected == "body":
            if kind not in _LOCAL_KEYWORDS:
                raise ValueError("unbound type inside declaration body")
            left, right = cast("list[int]", rows[children[0]]["span"])
            if (starts[left] != starts[start] + 1 or ends[right] != ends[stop] - 1
                    or gap(starts[start], starts[left]) != _LOCAL_KEYWORDS[kind]
                    or not ast.IDENTIFIER.fullmatch(gap(ends[right], ends[stop]).decode("ascii"))):
                raise ValueError("misplaced local type or name")
        else:
            actual = "parenthesized_type" if kind in ("group_type", "tuple_type") else kind
            if stop != hi or (actual != expected if expected else kind not in _TYPE_ROOTS):
                raise ValueError("type root disagrees with declaration")
            site += 1
        floor = stop
    raise ValueError("missing type verdict")


@dataclass(frozen=True, slots=True)
class _Child:
    start: int
    stop: int
    syntax: _Node
    depth: int = 0


# [Field codes](parser/Pure.hf#Fields) consume children left to right.
# Variable lists end before the fixed suffix of the emitted layout.
_TERMINALS = {
    9: "=>", 16: "module", 17: "public", 18: "let", 19: "const", 20: "if", 21: "else", 22: "return",
    40: "(", 41: ")", 46: ".", 58: ":", 59: ";", 61: "=", 123: "{", 125: "}",
}
_LISTS = {129: "declarations", 132: "parameters", 137: "bindings", 148: "arguments"}
_TOKENS = {128: "name", 142: "label", 146: "qualifier", 147: "callee", 149: "operator"}
_NODES = {
    131: "result", 133: "body", 134: "type", 136: "value", 138: "exit", 139: "condition",
    140: "then", 141: "else", 143: "value", 150: "left", 151: "right",
}


def _field_list(key: str, items: list[_Child]) -> list[_Node]:
    separated = key in {"arguments", "parameters"}
    values: list[_Node] = []
    for index, child in enumerate(items):
        if separated and index % 2:
            if child.syntax.get("text") != ",":
                raise ValueError("missing native list separator")
        elif child.depth:
            values.append(child.syntax)
        else:
            raise ValueError("token in native node list")
    if key == "declarations" and not values:
        raise ValueError("empty native declaration list")
    return values


def _fields(layout: list[int], children: list[_Child]) -> _Node:
    """Interpret the grammar's layout without choosing a production on the host."""
    while layout and not layout[-1]:
        layout.pop()
    if not layout or 0 in layout or sum(role in _LISTS for role in layout) > 1:
        raise ValueError("invalid native reduction layout")
    fields: _Node = {}
    cursor = 0
    for index, role in enumerate(layout):
        if role in _LISTS:
            stop = len(children) - (len(layout) - index - 1)
            if stop < cursor:
                raise ValueError("missing native reduction suffix")
            key = _LISTS[role]
            fields[key] = _field_list(key, children[cursor:stop])
            cursor = stop
            continue
        if cursor >= len(children):
            raise ValueError("missing native reduction child")
        child = children[cursor]
        cursor += 1
        text = child.syntax.get("text")
        if role in _TERMINALS:
            if text != _TERMINALS[role]:
                raise ValueError("native terminal differs from source")
            continue
        value: object
        if role in _NODES and child.depth:
            key, value = _NODES[role], child.syntax
            if role == 143:
                if "label" in fields:
                    raise ValueError("conflicting native argument labels")
                fields["label"] = None
        elif role in _TOKENS and isinstance(text, str):
            key, value = _TOKENS[role], child.syntax
        elif role == 130 and text == "const":
            key, value = "const", True
        elif role == 135 and text in ("Nat", "bool"):
            key, value = "name", text
        elif role == 144 and isinstance(text, str) and ast.DECIMAL.fullmatch(text):
            key, value = "value", text
        elif role == 145 and text in ("true", "false"):
            key, value = "value", text == "true"
        else:
            raise ValueError("invalid native field role")
        if key in fields:
            raise ValueError("duplicate native field")
        fields[key] = value
    if cursor != len(children):
        raise ValueError("unassigned native reduction child")
    return fields


def _refuse(source: bytes, kind: str, start: int) -> NoReturn:
    site = ast.SourceSites(source).at(start)
    if kind == "unsupported" and (match := ast.IDENTIFIER.match(source[start:].decode())):
        message = ast.unsupported_message(match.group())
    elif kind == "limit":
        message = "pure parser resource bound exceeded"
    else:
        message = "unexpected token or incomplete input"
    raise toolchain.HoldFastError(kind, site.line, site.column, message)


def _events(events: bytes) -> Iterator[tuple[int, int, int, list[int], bool]]:
    """Decode [the bounded transcript](parser/Pure.hf#Append) without native ABI padding."""
    index = 0
    while index < len(events):
        code = events[index]
        end = index + (15 if code >= _MARK else 7)
        if end > len(events):
            raise ValueError("truncated native event")
        start = int.from_bytes(events[index + 1:index + 4], "little")
        stop = int.from_bytes(events[index + 4:index + 7], "little")
        yield code, start, stop, list(events[index + 7:end]), end == len(events)
        index = end


def _project(source: bytes, events: bytes, exit_code: int) -> dict[str, parser.Json]:
    """Consume the bounded postorder stream iteratively, including deep refusals."""
    stack: list[_Child] = []
    marks: list[int] = []
    cursor = 0
    for code, start, stop, layout, last in _events(events):
        if not 0 <= start <= len(source) or not 0 <= stop <= len(source):
            raise ValueError("event outside source")
        if code in _FAILURES:
            if exit_code != 1 or not last or start != stop:
                raise ValueError("misplaced native refusal")
            _refuse(source, _FAILURES[code], start)
        if code == _ACCEPT:
            if (exit_code or not last or marks or len(stack) != 1
                    or stop != start or start != len(source) or ast.trivia_end(source, cursor) != start):
                raise ValueError("native accept requires one complete file")
            return parser.decode_response(source, 0, canonical_bytes({"schema": 1, "ast": stack[0].syntax}))
        if code == _SHIFT:
            if start >= stop or ast.trivia_end(source, cursor) != start:
                raise ValueError("native shifts do not cover the source")
            stack.append(_Child(start, stop, {"text": source[start:stop].decode(), "span": [start, stop]}))
            cursor = stop
            continue
        if code == _MARK:
            if any(layout) or stop != cursor:
                raise ValueError("invalid native mark")
            marks.append(len(stack))
            continue
        if not marks or not _MARK < code <= _BINARY:
            raise ValueError("unknown or unbalanced native reduction")
        base = len(stack) - 3 if code == _BINARY else marks.pop()
        if base < (marks[-1] if marks else 0) or base >= len(stack) or stop != cursor:
            raise ValueError("invalid native reduction range")
        children = stack[base:]
        del stack[base:]
        kind = _KINDS[code - _MARK - 1]
        depth = max(item.depth for item in children) + 1
        first = children[0].start
        if depth > ast.MAX_SYNTAX_DEPTH or (kind == "block" and len(children) - 3 > 64):
            _refuse(source, "limit", first)
        fields = _fields(layout, children)
        if " ".join(fields) not in _SCHEMA[kind]:
            raise ValueError("native reduction fields differ from schema")
        stack.append(_Child(first, stop, {"kind": kind, "span": [first, stop], **fields}, depth))
    raise ValueError("native parse ended without a verdict")


@dataclass(slots=True)
class _Template:
    start: int
    holes: list[_Node]
    opening: int | None
    tokens: list[list[int]]


_TEMPLATE_TEXT = re.compile(rb'(?:[^{}"\\\r\n]|\\[^\r\n]|\{\{|\}\})*')
_FORMAT = re.compile(rb""":[^ \t\r\n"'(){}\[\]:]+}""")


def _templates(source: bytes, first: int, end: int, events: list[tuple[int, int, int]]) -> list[_Node]:
    """Check the nested interior stream against one original template token."""
    rows: list[_Node] = []
    stack: list[_Template] = []
    cursor = first
    for code, lo, hi in events:
        if not cursor <= lo < hi <= end:
            raise ValueError("out-of-order template event")
        text = source[lo:hi]
        text.decode()
        if not stack:
            if code != 10 or lo != first:
                raise ValueError("unowned template event")
        elif stack[-1].opening is None:
            if code not in (11, 12) or not _TEMPLATE_TEXT.fullmatch(source[cursor:lo]):
                raise ValueError("unmatched template text")
        elif code not in (10, 13, 14, 15) or source[cursor:lo].strip(b" \t"):
            raise ValueError("missing template token")
        cursor = hi
        if code == 10 and text == b'$"':
            if len(stack) > ast.MAX_SYNTAX_DEPTH:
                raise ValueError("excessive template depth")
            stack.append(_Template(lo, [], None, []))
        elif code == 11 and text == b'"':
            closed = stack.pop()
            rows.append({"span": [closed.start, hi], "holes": closed.holes})
            if stack:
                stack[-1].tokens.append([closed.start, hi])
        elif code == 12 and text == b"{":
            stack[-1].opening = lo
        elif code == 14 and text.strip(b" \t"):
            stack[-1].tokens.append([lo, hi])
        elif (code == 13 and text == b"}") or (code == 15 and _FORMAT.fullmatch(text)):
            frame = stack[-1]
            terms = [(a, b) for a, b in frame.tokens if not source[a:b].startswith((b"//", b"/*"))]
            if not terms:
                _refuse(source, "syntax", lo)
            frame.holes.append({"span": [frame.opening, hi], "expression": [terms[0][0], terms[-1][1]],
                                "specifier": [lo + 1, hi - 1] if code == 15 else None, "layout": frame.tokens})
            frame.opening = None
            frame.tokens = []
        else:
            raise ValueError("invalid template spelling")
    if cursor != end or stack or not rows:
        raise ValueError("unfinished template")
    return sorted(rows, key=lambda row: cast("list[int]", row["span"]))


@dataclass(frozen=True, slots=True)
class Build:
    executable: Path
    digest: str
    provenance: dict[str, object]

    def _run(self, source: bytes, *args: str) -> subprocess.CompletedProcess[bytes]:
        ast.source_text(source)
        if file_sha256(self.executable) != self.digest:
            raise ValueError("native parser executable changed")
        result = subprocess.run([str(self.executable), *args], input=source, capture_output=True,
                                timeout=parser.PARSE_TIMEOUT, check=False)
        if result.returncode == 3 and not result.stderr and not result.stdout:
            _refuse(source, "limit", 0)
        if (result.returncode not in {0, 1} or result.stderr
                or len(result.stdout) > parser.MAX_RESPONSE_BYTES):
            raise ValueError("native parser failed or exceeded the event budget")
        return result

    def parse(self, source: bytes, *, capacity: int | None = None, output: int | None = None) -> dict[str, parser.Json]:
        args: tuple[str, ...] = ()
        if capacity is not None:
            if not 0 <= capacity <= 2 * ast.MAX_SOURCE_BYTES or output is not None:
                raise ValueError("invalid native parser stack capacity")
            args = "capacity", str(capacity)
        elif output is not None:
            if not 0 <= output <= parser.MAX_RESPONSE_BYTES:
                raise ValueError("invalid native parser output capacity")
            args = "output", str(output)
        result = self._run(source, *args)
        return _project(source, result.stdout, result.returncode)

    def surface(self, source: bytes) -> SurfaceIndex:
        result = self._run(source, "surface")
        roles = {1: "ordinary", 3: "arrow", 4: "probe"}
        pairs: dict[int, tuple[int, str]] = {}
        layout: list[list[int]] = []
        expanded: list[list[int]] = []
        templates: list[_Node] = []
        interior: list[tuple[int, int, int]] = []
        names: list[_Name] = []
        cursor = 0
        events = _events(result.stdout)
        for code, start, stop, _, last in events:
            if (code == _ACCEPT and not last
                    and start == stop == len(source) and not interior and not source[cursor:].strip(b" \t\r\n")):
                declarations = _outline(source, layout, events, bool(result.returncode), typed=True)
                controls = _controls(source, expanded, pairs, events, bool(result.returncode))
                statements = _statements(source, expanded, declarations, pairs, events, bool(result.returncode))
                types = _types(source, expanded, declarations, events, bool(result.returncode))
                return SurfaceIndex(pairs, layout, _join_paths(names), declarations, types, templates, controls, statements)
            if (code in _FAILURES and result.returncode and last
                    and start == stop and 0 <= start <= len(source)):
                _refuse(source, _FAILURES[code], start)
            if 10 <= code <= 15:
                interior.append((code, start, stop))
                continue
            if code == _SHIFT or code in _HEADER:
                if not cursor <= start < stop <= len(source) or source[cursor:start].strip(b" \t\r\n"):
                    raise ValueError(f"invalid surface token range [{start}, {stop}) after byte {cursor}")
                text = source[start:stop].decode("utf-8")
                layout.append([start, stop])
                if text.startswith('$"'):
                    interior.append((11, stop - 1, stop))
                    templates.extend(_templates(source, start, stop, interior))
                    expanded.extend([a, b] for _, a, b in interior)
                    interior.clear()
                elif interior:
                    raise ValueError("template attached to another token")
                else:
                    expanded.append([start, stop])
                cursor = stop
                if code in _HEADER:
                    role = _HEADER[code]
                    if (role == "import" and text != "import") or not ast.IDENTIFIER.fullmatch(text):
                        raise ValueError(f"invalid surface {role} spelling")
                    names.append((role, text, start, stop))
                continue
            if (code not in roles or start in pairs or not 0 <= start < stop <= len(source)
                    or source[start] != ord("(") or source[stop - 1] != ord(")")):
                raise ValueError("invalid parenthesis index")
            pairs[start] = stop, roles[code]
        raise ValueError("missing parenthesis index verdict")

    def index(self, source: bytes) -> dict[str, object]:
        """Publish lexical facts and nested declaration headers without checking expression semantics."""
        scan = self.surface(source)
        return {
            "schema": 1, "scope": "holdfast-surface-index-host-c11", "source_sha256": sha256_bytes(source),
            "native": self.provenance, "layout": scan.layout, "declarations": scan.declarations, "types": scan.types,
            "templates": scan.templates, "controls": scan.controls,
            "statements": scan.statements,
            "names": [{"role": role, "text": text, "span": [start, stop]} for role, text, start, stop in scan.names],
            "pairs": [{"follower": role, "span": [start, stop]} for start, (stop, role) in sorted(scan.pairs.items())],
        }


@contextmanager
def builds(root: Path, *optimizations: str) -> Generator[list[Build]]:
    """Build the seed through checked synchronous lowering in a private directory."""
    compiler = shutil.which("cc")
    if compiler is None or not optimizations or set(optimizations) - {"-O0", "-O2"}:
        raise ValueError("the pure parser comparison needs a host C11 compiler at -O0 or -O2")
    with tempfile.TemporaryDirectory(prefix="holdfast-native-parser-") as temp:
        folder = Path(temp)
        units: list[str] = []

        def lower(name: str, source: str, driver: str) -> tuple[dict[str, object], bytes]:
            output = folder / name
            receipt = sync_lowering.lower_file(root, root / source, output_c=output)
            if (receipt["source_sha256"] != file_sha256(root / source)
                    or receipt["lowered_c_sha256"] != file_sha256(output)):
                raise ValueError(f"{source} lowering identity mismatch")
            adapter = (root / driver).read_bytes()
            output.write_bytes(output.read_bytes() + b"\n" + adapter)
            units.append(name)
            return receipt, adapter

        receipt, driver = lower("parser.c", _GRAMMAR, _DRIVER)
        declarations, link = lower("declarations.c", _DECLARATIONS, _DECL_DRIVER)
        types, adapter = lower("types.c", _TYPES, _TYPE_DRIVER)
        expressions, expression_driver = lower("expressions.c", _EXPRESSIONS, _EXPR_DRIVER)
        results: list[Build] = []
        for optimization in optimizations:
            name = "parser" + optimization
            flags = ["-std=c11", optimization, "-Wall", "-Wextra", "-Werror"]
            result = subprocess.run([compiler, *flags, *units, "-o", name], cwd=folder,
                                    capture_output=True, timeout=60, text=True, check=False)
            if result.returncode:
                raise RuntimeError(f"native parser failed to compile: {result.stderr}")
            executable = folder / name
            digest = file_sha256(executable)
            results.append(Build(executable, digest, {
                "source_sha256": receipt["source_sha256"], "syntax_sha256": receipt["syntax_sha256"],
                "lowered_c_sha256": receipt["lowered_c_sha256"], "lowering_sha256": json_digest(receipt),
                "driver_sha256": sha256_bytes(driver), "compiler_sha256": file_sha256(Path(compiler)),
                "declaration_source_sha256": declarations["source_sha256"],
                "declaration_lowering_sha256": json_digest(declarations), "link_sha256": sha256_bytes(link),
                "type_source_sha256": types["source_sha256"], "type_lowering_sha256": json_digest(types),
                "type_driver_sha256": sha256_bytes(adapter),
                "expression_source_sha256": expressions["source_sha256"],
                "expression_lowering_sha256": json_digest(expressions),
                "expression_driver_sha256": sha256_bytes(expression_driver),
                "flags": flags, "executable_sha256": digest,
            }))
        yield results


def _observe(parse: Callable[[bytes], dict[str, parser.Json]], source: bytes) -> dict[str, object]:
    result: dict[str, object] = {}
    try:
        tree = parse(source)
        result["tree_sha256"] = json_digest(tree)
        translated = toolchain.translate_ast(source, tree)
    except toolchain.HoldFastError as error:
        result.update(category=error.kind, line=error.line, column=error.column)
    else:
        result.update(category="accepted", gallina_sha256=sha256_bytes(translated.gallina.encode()))
    return result


def _pure_cases(root: Path) -> tuple[migration.Fixture, ...]:
    expr = b"module M; public Nat F() => "
    good = expr + b"1;"
    reserved = sorted(ast.UNSUPPORTED | {"canceled"})
    return (
        *migration.authored_cases(root),
        *(migration.Fixture(f"reserved-{word}", expr + word.encode() + b";", "unsupported")
          for word in reserved),
        *(migration.Fixture(f"longer-{word}", expr + b"Prefix__" + word.encode() + b";", "name")
          for word in reserved),
        migration.Fixture("bom", b"\xef\xbb\xbf" + good, "encoding"),
        migration.Fixture("embedded-zero", good + b"//\x00", "encoding"),
        migration.Fixture("trailing-hidden-mark", good + b"//\xe2\x80\x8d", "encoding"),
        migration.Fixture("exact-byte-limit", good.ljust(ast.MAX_SOURCE_BYTES), "accepted"),
        migration.Fixture("repeated-short-lines", b"//\n" * 20000 + good, "accepted"),
        migration.Fixture("complete-literal-limit", expr + b"9_" * 256 + b"1;", "limit"),
        migration.Fixture("non-ascii-identifier", expr + b"\xc3\xa9;", "syntax"),
        migration.Fixture("unsupported-type", b"module M; public Amount F() => 1;", "unsupported"),
        migration.Fixture("utf8-before-error", b"// \xcf\x80\r\n" + expr + b"true + ;", "syntax"),
        migration.Fixture("raw-comment", expr + b"/* annotated */ 0;", "syntax"),
        migration.Fixture("unsupported-arrow", expr + b"1 -> 2;", "syntax"),
        migration.Fixture("unsupported-implies", expr + b"1 ==> 2;", "syntax"),
        migration.Fixture("lexical-group-boundary", expr + b"(" * 257 + b"1" + b")" * 257 + b";", "limit"),
    )


def _stack_cases(baseline: parser.Build, candidates: list[Build]) -> list[dict[str, object]]:
    """Exercise the first expansion, declaration and final operand at exact capacities."""
    source = b"module M; public const Nat N = 07;"
    tree = parser.parse_source(baseline, source)
    rows: list[dict[str, object]] = []
    for capacity, offset in ((0, 0), (7, 0), (8, 10), (12, 31), (13, None)):
        for candidate in candidates:
            try:
                observed = candidate.parse(source, capacity=capacity)
            except toolchain.HoldFastError as error:
                if offset is None or (error.kind, error.line, error.column) != ("limit", 1, offset + 1):
                    raise ValueError(f"wrong refusal with {capacity} pending symbols") from error
            else:
                if offset is not None or observed != tree:
                    raise ValueError(f"wrong parse with {capacity} pending symbols")
        rows.append({"capacity": capacity, "source_sha256": sha256_bytes(source),
                     "limit_offset": offset, "tree_sha256": json_digest(tree) if offset is None else None})
    return rows


def _output_cases(baseline: parser.Build, candidates: list[Build]) -> dict[str, object]:
    """Count each shift, mark and reduction independently for one complete source."""
    source = b"module M; public const Nat N = 07;"
    tree = parser.parse_source(baseline, source)
    # Ten shifts and a verdict. Four marked reductions including the file.
    required = 11 * 7 + 8 * 15
    short = (0, 6, 14, 15, required - 1)
    for candidate in candidates:
        for capacity in short:
            try:
                candidate.parse(source, output=capacity)
            except toolchain.HoldFastError as error:
                if (error.kind, error.line, error.column) == ("limit", 1, 1):
                    continue
                raise
            raise ValueError(f"accepted a {capacity}-byte partial transcript")
        if candidate.parse(source, output=required) != tree:
            raise ValueError("wrong parse at the exact transcript boundary")
    return {"source_sha256": sha256_bytes(source), "limit_bytes": short, "required_bytes": required}


def _lookahead_cases() -> Iterator[tuple[str, bytes, str]]:
    yield "grade-angles", (
        b"module M; T F(T x @ Count /* \xc3\xa9 */ <Box<X, Y>, (a < b),>(n), T y @ a < b, "
        b"Fn(T arg @ Count<X, Y>(n), U) -> V callback) { "
        b"foreach (in T v @ Use<in X, Y>(x), let k in xs) {} "
        b"foreach (let v @ Bound<T, U>(x) < n in items) {} "
        b"return Wrap<Fn(T t @ Count<X, Y>(n)) -> T, U>(callback); }"
    ), "accepted"
    yield "statement-resources", (
        b"module M; Nat F() { using let file = Acquire(); using (let owner = Get()) { "
        b"scope (ref owner) { effect (Read(owner)) { Check(); } } } "
        b"open (ref item) lifts Valid { item.value = 1; } "
        b"let Some(x) = maybe else { return 0; } var Some(y) = other else { return x; } "
        b"proof { assert x == x by { assert true; } calc { x; == x; } } return y; } "
        b"on cancel { Close(); }"
    ), "accepted"
    yield "statement-branches", (
        b"module M; Nat F(bool a, bool b) { if (a) if (b) return 1; else return 2; "
        b"if (a) { if (b) return 3; } else if (b) return 4; else return 5; return 6; }"
    ), "accepted"
    yield "statement-cases", (
        b"module M; Nat F() { match (x) { Some(a) when a > 0 => if (ok) return a; else break;, "
        b"None => { while (Ready()) { match (x) { A => continue; B => break; } } }, } "
        b"var x = 1; x += f((n) => { return n; }); x = match (v) { A => 0, B => 1 }; return x; }"
    ), "accepted"
    yield "control-shared-ref", (
        b"module M; T F() { return shared /* view */ ref xs[0]; } T G() { return shared; }"
    ), "accepted"
    yield "control-precedence", (
        b"module M; bool F() { while (a || b && c != d | e ^ f & g + h * i) { break; } "
        b"if (!ok && ~n - 1 - k / 2 % 3 <= -limit) return false; "
        b"return a ==> b <==> c ==> d; }"
    ), "accepted"
    yield "control-postfix", (
        b"module M; Nat F() { if (data[lo + 1..hi].Get /* \xc3\xa9 */ (in x, field: ref y,)? == ?result) "
        b"return Get()(x).Next[3] |> Collect($, true, 0x10u8, 'c', \"txt\", ()); "
        b"return Pair((a + b) * c, out z, move Box(y),); }"
    ), "accepted"
    yield "control-chain-generic", (
        b"module M; Nat F() { if (0 <= n < size) return Outer(F < A, B > &value); "
        b"return Map(x => x * 2); }"
    ), "accepted"
    yield "control-angles", (
        b"module M; Nat F() { return Outer(F<A, B>(7), Outer(F < A, B > 7), "
        b"Outer((F < A), B > &value), (f < n) > x, Choose<(a < b)>(value), "
        b"Library.F<T>(value), factory()<T>(value), Foo<T>.Bar, Apply(Identity<Nat>, value), "
        b"(F<T>) > x, F<T>>=x, F<T> == x, F<T><U>(7), F<T>[0]?, F<T> |> Use($)); }"
    ), "accepted"
    yield "control-type-arguments", (
        b"module M; T F() { return G /* \xc3\xa9 */ <A.B<X<Y>, Z>, ref<'r> Vec<T, n>, type (X, Y), "
        b"type[Pick(n)], Fn(T, U) -> V, (x < y), (>=), 'r, 7u8, true, 'c', \"str\", ?n,>(x); }"
    ), "accepted"
    yield "control-chains", (
        b"module M; bool F() { if (0 <= f(x) == n + 1 < y && hi >= mid == v > lo) "
        b"return a == b == c == d; return (a < b) > c || x != y; }"
    ), "accepted"
    yield "control-functions", (
        b"module M; T F() { return (Map((x, y,) => if (x) y else if (y) x else 0, (a, b)), "
        b"Use((+) , () => (), (x) => y => x + y), Try(out let n, out var k),); }"
    ), "accepted"
    yield "control-unsupported", (
        b"module M; T F() { return Map((T x) => x, xs); "
        b"return value with { field = 7 }; return Map(x => { return x; }); }"
    ), "accepted"
    yield "control-depth", b"module M; Nat F() { return " + b"!" * 200 + b"x; }", "accepted"
    yield "nested-control", (
        b"module M; Nat F() { while /* guard */ (Keep((x))) { if (n == 0) break; else continue; } "
        b"return if (x) Map((n) => { if (n) return n; return 0; }) else match (v) { Yes => 1, No => 2 }; }"
    ), "accepted"
    yield "return-kinds", (
        b"module M; Nat F() { let n = handle (Get()) { return value => value }; "
        b"return value => { return value + n; }; }"
    ), "accepted"
    yield "iteration-binders", (
        b"module M; Nat F() { foreach /* mode */ (let x in (0..n)) { "
        b"foreach (in Box<Vec<T, n>> y @ Count(n, x), let i in items) { "
        b"foreach (ref /* element */ (Nat, bool) pair, let j in pairs) { var Nat tmp = i; } } } "
        b"foreach (let Fn(Nat) -> Nat f @ q in callbacks) {} "
        b"foreach (in value, let index in values) {} foreach (ref item @ q in items) {} return 0; }"
    ), "accepted"
    yield "local-types", (
        b"module M; Nat F() { const Nat n = 1; let Box<Vec<T, n>> xs = init; "
        b"var (T, Nat) pair @ q = (x, n); let (first, second) = pair; let Some(value) = opt; "
        b"using (let owned File file = Open()) { let data = Read(file); } "
        b"let callback = (x) => { var T copy = x; return copy; }; "
        b"return let type[Choose(n)] result = value in result; }"
    ), "accepted"
    yield "nested-type-arguments", (
        b"module T; alias Args = A.B<Box<C<D>,>, type (scoped shared ref<'r> X, (Y),), "
        b"type[Choose(x)], (a < b), (>=), 'r, 37u8, true, 'x', \"text\", ?size,>;"
    ), "accepted"
    yield "callable-types", (
        b"module T; alias Callback = FnMut<region 'a, T : Type<u>, grade q : Exact, ghost Nat n>("
        b"const Nat count, in<'a> Vec<T, n> xs @ q, FnOnce() -> Unit, (T, Nat)) -> "
        b"Result<type (Nat, T), Error> captures A.Env ~> (Read<T>, Write) "
        b"with { requires count > 0; ensures true; }; "
        b"impl<T> Box<T> : I<T> where T : Key<Box<T>>, Equal<T> {}"
    ), "accepted"
    yield "deep-type-arguments", b"module D; alias Nested = " + b"X<" * 200 + b"Nat" + b">" * 200 + b";", "accepted"
    yield "declaration-families", (
        b"module D; namespace Nested.Name { import A.Path as Module; "
        b"public distinct Count = u32; public effect Quiet = reads(a) canceled by stop; "
        b"view Bytes = raw, extra grows; coinductive Stream<T> { More(T head, Stream<T> tail); } "
        b"interface I { type X : Type<u>; } impl<T> Box<T> : I { type X : Type<u> = T; } } "
        b"hardware Control { register u32 value = 0; rule Tick() { next value = value + 1; } "
        b"schedule Main { Tick; } cycle 1; }"
    ), "accepted"
    yield "binder-types", (
        b"module Bind; public T Select<T : Type<u>, effect E, captures C, region 'a, ghost Nat n, grade q : Exact>("
        b"const Nat count, in<'a> Seq<T, n> values, Fn(T, T) -> T merge @ q, (T, Nat), type[Choice(n)] x);"
    ), "accepted"
    yield "nested-parameters", (
        b"module D; public record Bag<T, ghost Nat n, grade q : Grade, region 'r>("
        b"in<'r> Span<T, n> entries, Fn(T, Nat) -> T choose, T item @ q,) { "
        b"internal Nat Size => n; private T Get(Nat i) requires Bound: i < n => entries[i]; } "
        b"public theorem Same(Nat x) ensures x == x proof by Eq(x);"
    ), "accepted"
    for name, bad in (
        ("empty-type-arguments", b"alias Bad = Box<>;"),
        ("missing-nested-argument", b"alias Bad = Box<X<T,,U>>;"),
        ("singleton-type-comma", b"alias Bad = Box<type (Nat,)>;"),
        ("empty-computed-type", b"alias Bad = Box<type[]>;"),
        ("invalid-lifetime", b"alias Bad = Box<ref<T> X>;"),
        ("missing-callable-result", b"alias Bad = Box<Fn(Nat) -> >;"),
        ("missing-callable-grade", b"alias Bad = Fn(Nat x @) -> Nat;"),
        ("missing-callable-parameter", b"alias Bad = Fn(T,,U) -> T;"),
        ("missing-callable-effect", b"alias Bad = Fn() -> T ~> ();"),
        ("bad-local-constant", b"Nat F() { const Box<> x = y; return 1; }"),
        ("bad-iteration-mode", b"Nat F() { foreach (out x in xs) {} }"),
        ("bad-iteration-type", b"Nat F() { foreach (let Box<> x in xs) {} }"),
        ("missing-iteration-name", b"Nat F() { foreach (ref Box<T> in xs) {} }"),
        ("missing-iteration-grade", b"Nat F() { foreach (in x @ , let i in xs) {} }"),
        ("bad-iteration-index", b"Nat F() { foreach (in x, var i in xs) {} }"),
        ("missing-iteration-index", b"Nat F() { foreach (let x, let in xs) {} }"),
        ("bad-iteration-separator", b"Nat F() { foreach (let T x out xs) {} }"),
        ("missing-collection", b"Nat F() { foreach (let x in ) {} }"),
        ("empty-while", b"Nat F() { while () {} }"),
        ("empty-if", b"Nat F() { if () return; }"),
        ("empty-match", b"Nat F() { match () {} }"),
        ("missing-infix-operand", b"Nat F() { if (a + ) return 0; }"),
        ("missing-prefix-operand", b"Nat F() { return ! ; }"),
        ("mixed-chain", b"bool F() { return a < b == c > d; }"),
        ("unequal-chain", b"bool F() { return a != b <= c; }"),
        ("continue-value", b"Nat F() { continue x; }"),
        ("unterminated-return", b"Nat F() { return (n) }"),
        ("record-no-name", b"record (Nat x);"),
        ("record-no-body", b"record T;"),
        ("constructor-no-fields", b"union Choice { Missing(); }"),
        ("constructor-lowercase", b"union Choice { missing; }"),
        ("bad-parameter", b"Nat F(Nat x,, Nat y);"),
        ("bad-generic", b"record Box<T,,U>(T value);"),
        ("empty-generics", b"record Box<>(T value);"),
        ("no-grade-type", b"record Box<grade q>(T value);"),
        ("no-impl-bound", b"impl Thing {}"),
        ("no-callable-arrow", b"Fn(Nat) Nat Call();"),
        ("missing-value", b"const Nat N = ;"),
        ("missing-arrow-value", b"Nat F() => ;"),
        ("async-property", b"async Nat Count => 1;"),
        ("const-again", b"public const const Nat Count = 1;"),
        ("proof-no-ensures", b"lemma Identity(Nat x) proof {}"),
        ("proof-many-ensures", b"lemma Identity(Nat x) ensures x == x ensures x == x proof by Eq(x);"),
        ("nested-no-semicolon", b"record Bag { Nat size }"),
    ):
        yield name, b"module D; " + bad, "syntax"
    yield "imports", (b"module Test /* hi */ . Main; import A.B as Local; "
                      b"import X.Y { Name, Seen as Done, }; // tail"), "accepted"
    yield "comments-after-pair", b"module M; Nat F() => (42); // tail", "accepted"
    yield "empty-module", b"module M;", "accepted"
    for name, bad in (
        ("missing-module", b"import X;"),
        ("missing-path", b"module M; import ;"),
        ("unfinished-path", b"module M; import X."),
        ("missing-alias", b"module M; import X as ;"),
        ("empty-selection", b"module M; import X {};"),
        ("missing-item-alias", b"module M; import X { A as };"),
        ("duplicate-comma", b"module M; import X { A,, B };"),
        ("missing-import-semicolon", b"module M; import X { A }"),
    ):
        yield name, bad, "syntax"
    prefix = b"module M; Nat F() => "
    head = b"Call((x) /* /* => ) */ */ // )=>\r\n"
    valid = {
        "arrow": head + b"=> x, (x));",
        "edited": head + b"+  x, (x));",
        "types": b"Call((data[0]), ((Nat) x) => x, ((Nat, bool) pair) => pair);",
        "generic": b"Call(Apply<(x < y)>((x) => x), (y));",
        "quoted": b'Call((n) => { let raw = """ )=> /* ( """; let marker = ")\\"("; '
                  b"let ch = ')'; return n; });",
        "holes": b'Call((x), $"test {{(}} {F((x) => x)}");',
        "interior-bindings": (
            b'$"{{let Nat fake = 2}} { /* first */ let Box<T> box = New(x) in box.Value /* last */ :X2} '
            b'{Map((x) => { var Nat n = x; foreach (in Nat y, let i in ys) { n = n + y; } return n; })}" ;'
        ),
        "nested-templates": (b'$"before {Join($"nested {let Nat inner = 4 in (inner):D}", '
                             b'"{quoted}", /*(*/ $"{{}}") :D-2} after {42:let}";'),
        "empty-template": b'$"plain {{ and }} \\" only";',
        "bases": b"Call(0byte, 0xA_f, 0b10_01u8, 0B1, 0X1, 37_000u32);",
        "exact-digits": b"0x" + b"F_" * 255 + b"F;",
        "holes-and-comment": b'Call($"before {F((x), /* ) */ 2):X} after", 1);',
        "comments": b"Call((x)" + b"/*" * 256 + b"*/" * 256 + b"=> x);",
        "depth": b"(" * 220 + b"/*" + b"a" * 60_000 + b"*/42" + b")" * 220 + b";",
        "last-offset": b"(1);".rjust(ast.MAX_SOURCE_BYTES - len(prefix)),
    }
    for name, body in valid.items():
        yield name, prefix + body, "accepted"
    for name, body in (
        ("mismatched", b"Call((x)] => x);"),
        ("empty-hole", b'$"{}";'),
        ("trivia-hole", b'$"{ /* none */ }";'),
        ("empty-specifier", b'$"{x:}";'),
        ("space-in-specifier", b'$"{x:D 2}";'),
        ("colon-in-specifier", b'$"{x:D:X}";'),
        ("bad-hole-type", b'$"{let Box<> x = 0 in x}";'),
        ("unfinished", b"Call((x) => x"),
        ("unfinished-comment", b"Call((x) /* unfinished"),
        ("invalid-binary", b"0b102;"),
        ("missing-hex", b"0x;"),
        ("leading-separator", b"0x_1;"),
        ("double-separator", b"0b1__0;"),
        ("trailing-separator", b"1_000_u32;"),
        ("implicit-optional", b"x?.Field;"),
        ("wrong-generic-prefix", b"Call::<T>(x);"),
        ("unexpected-symbol", b"Call(#x);"),
        ("unicode-outside-literal", b"Call(\xc3\xa9);"),
        ("lone-apostrophe", b"Call(');"),
        ("mismatch-before-limit", b"Call((x];);" + b"/*" * 257),
    ):
        yield name, prefix + body, "syntax"
    yield "comment-limit", prefix + b"Call((x)" + b"/*" * 257, "limit"
    yield "nesting-limit", prefix + b"(" * 257 + b"1" + b")" * 257 + b";", "limit"
    yield "digit-limit", prefix + b"Call(0b" + b"1_" * 256 + b"0);", "limit"


def _reference_pairs(source: bytes, layout: Sequence[Sequence[int]]) -> dict[int, tuple[int, str]]:
    """Pair concrete Menhir tokens independently of the byte-state machine."""
    opened: list[int] = []
    pairs: dict[int, tuple[int, str]] = {}
    for start, stop in layout:
        text = source[start:stop]
        if text == b"(":
            opened.append(start)
        elif text == b")":
            after = ast.trivia_end(source, stop, block_comments=True)
            role = "ordinary"
            if source.startswith(b"=>", after):
                role = "arrow"
            elif re.match(rb"[A-Za-z_]", source[after:after + 1]):
                role = "probe"
            pairs[opened.pop()] = stop, role
    if opened:
        raise ValueError("Menhir layout omitted closing tokens")
    return pairs


def _reference_templates(baseline: parser.Build, source: bytes, tree: dict[str, parser.Json]) -> list[_Node]:
    """Recover each hole's tokenization with Menhir using its independently located expression."""
    templates: list[_Node] = []
    prefix = b"module Replay; Nat Value() => "
    for node in nodes(tree["ast"]):
        if node["kind"] != "interpolated_string":
            continue
        start, end = cast("Sequence[int]", node["span"])
        cursor = start + 2
        holes: list[_Node] = []
        for expression in cast("Sequence[_Node]", node["holes"]):
            lo, hi = cast("list[int]", expression["span"])
            tokens: list[list[int]] = []
            while cursor < lo and (source[cursor] != 123 or source.startswith(b"{{", cursor)):
                cursor += 2 if source[cursor] == 92 or source.startswith(b"{{", cursor) else 1
            opening = cursor
            if ast.trivia_end(source, opening + 1, block_comments=True,
                              comment=lambda a, b, spans=tokens: spans.append([a, b])) != lo:
                raise ValueError("missing opening brace before interpolation expression")
            replay = parser.parse_source(baseline, prefix + source[lo:hi] + b";", surface=True, layout=True)
            delta = lo - len(prefix)
            tokens.extend([a + delta, b + delta] for a, b in cast("Sequence[Sequence[int]]", replay["layout"])
                          if a >= len(prefix) and b + delta <= hi)
            cursor = ast.trivia_end(source, hi, block_comments=True,
                                    comment=lambda a, b, spans=tokens: spans.append([a, b]))
            specifier = None
            if source.startswith(b":", cursor):
                finish = source.index(b"}", cursor, end)
                specifier = [cursor + 1, finish]
                cursor = finish
            if not source.startswith(b"}", cursor):
                raise ValueError("missing closing brace after interpolation expression")
            cursor += 1
            holes.append({"span": [opening, cursor], "expression": [lo, hi], "specifier": specifier, "layout": tokens})
        templates.append({"span": [start, end], "holes": holes})
    return sorted(templates, key=lambda row: cast("list[int]", row["span"]))


def _reference_names(tree: dict[str, parser.Json]) -> list[_Name]:
    """Use the independent schema-2 grammar's located paths, aliases and selected items."""
    names: list[_Name] = []

    def add(role: str, node: object) -> None:
        part = cast("_Node", node)
        first, stop = cast("list[int]", part["span"])
        names.append((role, cast("str", part["text"]), first, stop))

    root = cast("dict[str, parser.Json]", tree["ast"])
    add("module", root["name"])
    for decl in cast("Sequence[dict[str, parser.Json]]", root["declarations"]):
        if decl["kind"] == "import":
            add("path", decl["name"])
            if "alias" in decl:
                add("alias", decl["alias"])
            for item in cast("Sequence[dict[str, parser.Json]]", decl.get("items", [])):
                add("item", item["name"])
                if item["alias"] is not None:
                    add("item_alias", item["alias"])
    return names


def _reference_declarations(tree: dict[str, parser.Json]) -> list[_Node]:
    """Project only schema-2 fields shared with the independent HoldFast declaration grammar."""
    rows: list[_Node] = []

    def span(value: object) -> list[int]:
        return cast("list[int]", cast("_Node", value)["span"])

    def visit(decl: _Node, parent: int | None) -> None:
        kind = decl["kind"]
        row: _Node = {"kind": kind, "parent": parent, "span": decl["span"], "modifiers": decl.get("modifiers", [])}
        index = len(rows)
        rows.append(row)
        for key in ("generics", "parameters", "contracts"):
            parts: list[_Node] = []
            for entry in cast("list[_Node]", decl.get(key, [])):
                part: _Node = {"span": span(entry)}
                if key == "contracts":
                    part["role"] = {"type_constraint": "where", "effects": "effects"}.get(
                        str(entry["kind"]), str(entry.get("role")))
                if key == "generics":
                    part["mode"] = entry["mode"]
                if entry.get("const"):
                    part["const"] = True
                if entry.get("type") is not None:
                    annotation = cast("_Node", entry["type"])
                    shape = annotation["kind"]
                    part["type_kind"] = "parenthesized_type" if shape in ("group_type", "tuple_type") else shape
                    part["type"] = span(annotation)
                if entry.get("grade") is not None:
                    part["grade"] = span(entry["grade"])
                name = entry.get("name", entry.get("parameter"))
                if name is not None:
                    part["name"] = span(name)
                parts.append(part)
            row[key] = parts
        for key in ("name", "target", "interface", "cancel", "kind_annotation"):
            if decl.get(key) is not None:
                row[key] = span(decl[key])
        for key in ("type", "result", "definition"):
            if decl.get(key) is not None:
                row["type"] = span(decl[key])
        if kind == "domain_entry" and decl["role"] == "carrier":
            row["type"] = span(decl["value"])
        body = decl.get("body", decl.get("value"))
        if body and kind not in {"cycle", "domain_entry"}:
            value = cast("_Node", body)
            if value.get("kind") in {"expression_body", "proof_by"}:
                body = value["value"]
            row["body"] = span(body)
            if decl.get("canceled_by"):
                row["body"] = [span(body)[0], span(decl["canceled_by"])[1]]
        if kind == "view":
            views = cast("list[_Node]", decl["parts"])
            row["body"] = [span(views[0])[0], span(views[-1])[1]]
        for key in ("declarations", "constructors", "operations", "entries", "rules"):
            for nested in cast("list[_Node]", decl.get(key, [])):
                visit(nested, index)

    root = cast("dict[str, parser.Json]", tree["ast"])
    for item in cast("Sequence[_Node]", root["declarations"]):
        visit(item, None)
    return rows


def _reference_types(source: bytes, tree: dict[str, parser.Json]) -> list[_Node]:
    """Flatten Menhir types in original source order, keeping expression interiors opaque."""
    roots: list[_Node] = []
    rows: list[_Node] = []

    def locals_in(value: object) -> None:
        if isinstance(value, list):
            for item in value:
                locals_in(item)
        elif isinstance(value, dict):
            kind = value.get("kind")
            if kind in ("foreach", "foreach_collection"):
                start, _ = cast("list[int]", value["span"])
                paren = ast.trivia_end(source, start + len(b"foreach"), block_comments=True)
                mode = ast.trivia_end(source, paren + 1, block_comments=True)
                role = "iteration_" + str(value.get("mode", "value"))
                children: list[_Node] = [{"kind": role, "span": [mode, mode + len(_ITERATION_MODES[role])]}]
                if value.get("type") is not None:
                    children.append(value["type"])
                children.extend({"kind": "iteration_" + key, "span": value[key]["span"]}
                                for key in ("name", "grade", "index") if key in value)
                end = cast("list[int]", children[-1]["span"])[1]
                roots.append({"kind": "iteration_binding", "span": [start, end], "arguments": children})
            if kind in _LOCAL_KEYWORDS and value.get("type") is not None:
                start, _ = cast("list[int]", value["span"])
                name = cast("_Node", value["name"])
                _, end = cast("list[int]", name["span"])
                roots.append({"kind": kind, "span": [start, end], "type": value["type"]})
            for key, nested in value.items():
                if key != "type" and not (kind in ("foreach", "foreach_collection") and key == "grade"):
                    locals_in(nested)

    def gather(decl: _Node) -> None:
        if decl["kind"] not in {"cycle", "domain_entry"}:
            for key in ("body", "value", "cancel", "canceled_by", "parts"):
                locals_in(decl.get(key))
        roots.extend(cast("_Node", decl[key])
                     for key in ("type", "result", "definition", "target", "interface", "kind_annotation")
                     if decl.get(key) is not None)
        if decl["kind"] == "domain_entry" and decl["role"] == "carrier":
            roots.append(cast("_Node", decl["value"]))
        for key in ("generics", "parameters", "contracts"):
            for item in cast("list[_Node]", decl.get(key, [])):
                if item.get("type") is not None:
                    roots.append(cast("_Node", item["type"]))
                elif item["kind"] == "type_constraint":
                    roots.append(item)
        for key in ("declarations", "constructors", "operations", "entries", "rules"):
            for nested in cast("list[_Node]", decl.get(key, [])):
                gather(nested)

    def visit(node: _Node, parent: int | None) -> None:
        here = len(rows)
        rows.append({"kind": node["kind"], "span": node["span"], "parent": parent})
        for key in ("arguments", "types", "bounds", "generics", "parameters"):
            for child in cast("list[_Node]", node.get(key, [])):
                visit(child, here)
        for key in ("lifetime", "type", "result", "captures"):
            if node.get(key) is not None:
                visit(cast("_Node", node[key]), here)
        for child in cast("list[_Node]", node.get("effects", [])):
            visit(child, here)

    root = cast("dict[str, parser.Json]", tree["ast"])
    for item in cast("Sequence[_Node]", root["declarations"]):
        gather(item)
    for annotation in sorted(roots, key=lambda node: cast("list[int]", node["span"])):
        visit(annotation, None)
    return rows


def _reference_expression(root: Mapping[str, object]) -> list[_Node] | str:
    """Project the independent Menhir operand tree, retaining order and every operator or label site."""
    rows: list[_Node] = []

    def visit(node: Mapping[str, object]) -> int:
        kind = str(node["kind"])
        if kind in {"binary", "pipe"}:
            parts = [node["left"], node["right"]]
        elif kind == "range":
            parts = [node["start"], node["end"]]
        elif kind == "call":
            parts = [node["callee"], *cast("list[object]", node["arguments"])]
        elif kind == "comparison_chain":
            parts = cast("list[object]", node["operands"])
        elif kind == "tuple":
            parts = cast("list[object]", node["values"])
        elif kind == "if_expression":
            parts = [node["condition"], node["then"], node["else"]]
        elif kind == "lambda":
            parts = [*cast("list[object]", node["parameters"]), node["body"]]
        elif kind == "lambda_parameter" and (node["type"] is not None or node["grade"] is not None):
            return -1
        elif kind == "generic_application":
            parts = [node["value"]]
        elif kind == "index":
            parts = [node["value"], node["index"]]
        elif kind in {"group", "argument", "member", "unary", "propagate"}:
            parts = [node["value"]]
        elif kind in _ATOMS | _SPECIAL_LEAVES:
            parts = []
        else:
            return -1
        children = [visit(cast("_Node", part)) for part in parts]
        if -1 in children:
            return -1
        if kind == "generic_application":
            for arg in cast("list[_Node]", node["arguments"]):
                children.append(len(rows))
                rows.append({"kind": "generic_argument", "span": arg["span"], "children": [], "category": arg["kind"]})
        row: _Node = {"kind": kind, "span": node["span"], "children": children}
        if kind == "comparison_chain":
            row["operators"] = [op["span"] for op in cast("list[_Node]", node["operators"])]
        if kind in {"member", "argument", "binary", "unary", "lambda_parameter", "operator", "out_variable"}:
            key = "operator" if kind in {"binary", "unary"} else "label" if kind == "argument" else "name"
            if (token := cast("_Node | None", node[key])) is not None:
                row["token"] = token["span"]
        rows.append(row)
        return len(rows) - 1

    if visit(root) < 0:
        return "unsupported"
    return rows


def _reference_controls(source: bytes, tree: dict[str, parser.Json]) -> list[_Node]:
    rows: list[_Node] = []
    for node in nodes(tree["ast"]):
        role = str(node["kind"]).removesuffix("_expression")
        if role == "value_break":
            role = "break"
        if role not in _CONTROL.values():
            continue
        start, stop = cast("Sequence[int]", node["span"])
        key = "condition" if role in ("if", "while") else "name" if role == "return_clause" else "value"
        value = node.get(key)
        if value is not None and not isinstance(value, dict):
            raise ValueError("expected a control operand node")
        operand = value["span"] if value is not None else None
        if role in ("if", "while", "match"):
            stop = ast.trivia_end(source, cast("Sequence[int]", operand)[1], block_comments=True) + 1
        elif role == "return_clause":
            stop = cast("Sequence[int]", operand)[1]
        row: _Node = {"kind": role, "span": [start, stop], "operand": operand}
        if value is not None and role != "return_clause":
            row["expression"] = _reference_expression(value)
        rows.append(row)
    return sorted(rows, key=lambda row: cast("list[int]", row["span"]))


def _reference_statements(tree: dict[str, parser.Json], declarations: list[_Node]) -> list[_Node]:
    """Retain direct statement children of each declaration block, leaving expression interiors to their pass."""
    rows: list[_Node] = []
    blocks = {tuple(cast("Sequence[int]", node["span"])): node
              for node in nodes(tree["ast"]) if node["kind"] == "block"}

    def visit(node: Mapping[str, object]) -> int:
        kind = str(node["kind"])
        kind = {"let_pattern": "let", "var_pattern": "var", "value_break": "break",
                "foreach_collection": "foreach"}.get(kind, kind)
        parts: list[_Node] = []
        if kind in {"block", "case", "match"}:
            parts = cast("list[_Node]", node["cases" if kind == "match" else "statements"])
        elif kind == "if":
            parts = [cast("_Node", node[key]) for key in ("then", "else") if node[key] is not None]
        elif kind in _BLOCK_OWNERS:
            parts = [cast("_Node", node["else" if kind in {"let_else", "var_else"} else "body"])]
        elif kind == "assert" and isinstance(node["by"], dict) and node["by"]["kind"] == "block":
            parts = [node["by"]]
        children = [visit(child) for child in parts]
        rows.append({"kind": kind, "span": node["span"], "children": children})
        return len(rows) - 1

    for decl in declarations:
        for field in ("body", "cancel"):
            if field in decl and (span := tuple(cast("list[int]", decl[field]))) in blocks:
                visit(blocks[span])
    return rows


def _check_lookahead(root: Path, baseline: parser.Build, candidates: list[Build],
                     corpus: tuple[str, ...]) -> list[dict[str, object]]:
    rows: list[dict[str, object]] = []
    kinds: set[str] = set()
    authored = ((name, parser.read_source(root / name), "accepted") for name in corpus)
    for name, source, expected in chain(_lookahead_cases(), authored):
        locations: dict[int, tuple[int, str]] = {}
        layout: list[list[int]] = []
        names: list[_Name] = []
        declarations: list[_Node] = []
        types: list[_Node] = []
        templates: list[_Node] = []
        controls: list[_Node] = []
        statements: list[_Node] = []
        try:
            tree = parser.parse_source(baseline, source, surface=True, layout=True)
        except toolchain.HoldFastError as error:
            reference = error.kind, error.line, error.column
        else:
            reference = "accepted", 0, 0
            layout = [list(span) for span in cast("Sequence[Sequence[int]]", tree["layout"])]
            names = _reference_names(tree)
            declarations = _reference_declarations(tree)
            types = _reference_types(source, tree)
            kinds.update(str(row["kind"]) for row in declarations)
            locations = _reference_pairs(source, layout)
            templates = _reference_templates(baseline, source, tree)
            controls = _reference_controls(source, tree)
            statements = _reference_statements(tree, declarations)
            for template in templates:
                for hole in cast("list[_Node]", template["holes"]):
                    locations.update(_reference_pairs(source, cast("list[list[int]]", hole["layout"])))
        if reference[0] != expected:
            raise ValueError(f"surface fixture expectation changed at {name}")
        observations: list[str] = []
        for candidate in candidates:
            try:
                scan = candidate.surface(source)
                pairs, spans = scan.pairs, scan.layout
                if scan.statements != statements:
                    diff = next((i for i, (a, b) in enumerate(zip(scan.statements, statements, strict=False)) if a != b),
                                min(len(scan.statements), len(statements)))
                    raise ValueError(f"statement {diff} at {name}: {scan.statements[diff:diff+1]}, "
                                     f"expected {statements[diff:diff+1]}")
                if scan.templates != templates:
                    raise ValueError(f"template at {name}: {scan.templates}, expected {templates}")
                if scan.controls != controls:
                    diff = next((i for i, (a, b) in enumerate(zip(scan.controls, controls, strict=False)) if a != b),
                                min(len(scan.controls), len(controls)))
                    raise ValueError(f"control {diff} at {name}: {scan.controls[diff:diff+1]}, "
                                     f"expected {controls[diff:diff+1]}")
                if scan.declarations != declarations:
                    diff = next((i for i, (a, b) in enumerate(zip(scan.declarations, declarations, strict=False))
                                 if a != b), min(len(scan.declarations), len(declarations)))
                    raise ValueError(f"declaration {diff} at {name}: {scan.declarations[diff:diff+1]}, "
                                     f"expected {declarations[diff:diff+1]}")
                if scan.types != types:
                    diff = next((i for i, (a, b) in enumerate(zip(scan.types, types, strict=False)) if a != b),
                                min(len(scan.types), len(types)))
                    raise ValueError(f"type {diff} at {name}: {scan.types[diff:diff+1]}, expected {types[diff:diff+1]}")
                if ([entry for entry in scan.names if entry[0] != "import"] != names
                        or sum(x[0] == "import" for x in scan.names) != sum(x[0] == "path" for x in names)):
                    raise ValueError(f"module or import mismatch at {name}: {scan.names}, expected {names}")
            except toolchain.HoldFastError as error:
                outcome = error.kind, error.line, error.column
                pairs, spans = {}, []
            else:
                outcome = "accepted", 0, 0
            if outcome != reference:
                raise ValueError(f"surface pair outcome at {name}: {outcome}, expected {reference}")
            if spans != layout:
                first = next((i for i, (a, b) in enumerate(zip(spans, layout, strict=False)) if a != b),
                             min(len(spans), len(layout)))
                raise ValueError(f"surface token {first} at {name}: {spans[first:first+2]}, expected {layout[first:first+2]}")
            if any(pairs.get(first) != pair for first, pair in locations.items()):
                raise ValueError(f"missing or changed surface pairs at {name}: {locations.items() - pairs.items()}")
            if pairs.keys() - locations.keys():
                raise ValueError(f"spurious parenthesis pair in {name}")
            observations.append(json_digest(pairs))
        if len(set(observations)) != 1:
            raise ValueError(f"surface pair builds disagree at {name}")
        expressions = [value for control in controls if isinstance(value := control.get("expression"), list)]
        rows.append({"name": name, "source_sha256": sha256_bytes(source), "outcome": reference,
                     "matched_pairs": len(locations), "pairs_sha256": observations[0],
                     "names": names, "declarations_sha256": json_digest(declarations),
                     "declarations": len(declarations),
                     "type_nodes": len(types), "types_sha256": json_digest(types),
                     "templates": len(templates), "templates_sha256": json_digest(templates),
                     "controls": len(controls), "controls_sha256": json_digest(controls),
                     "statements": len(statements), "statements_sha256": json_digest(statements),
                     "statement_kinds": sorted({str(node["kind"]) for node in statements}),
                     "expressions": len(expressions), "expression_nodes": sum(map(len, expressions)),
                     "expression_kinds": sorted({str(node["kind"]) for expr in expressions for node in expr}),
                     "generic_arguments": sorted({str(node["category"]) for expr in expressions for node in expr
                                                  if node["kind"] == "generic_argument"}),
                     "applications": sum(node["kind"] == "generic_application" for expr in expressions for node in expr),
                     "chains": sum(node["kind"] == "comparison_chain" for expr in expressions for node in expr),
                     "unsupported_expressions": sum(control.get("expression") == "unsupported" for control in controls),
                     "control_kinds": sorted({str(control["kind"]) for control in controls}),
                     "holes": sum(len(cast("list[_Node]", template["holes"])) for template in templates),
                     "type_roots": sum(node["parent"] is None for node in types),
                     "local_types": sum(str(node["kind"]) in _LOCAL_KEYWORDS for node in types),
                     "iterations": sum(node["kind"] == "iteration_binding" for node in types),
                     "iteration_grades": sum(node["kind"] == "iteration_grade" for node in types),
                     "iteration_indices": sum(node["kind"] == "iteration_index" for node in types),
                     "type_kinds": sorted({str(node["kind"]) for node in types}),
                     "parameters": sum(len(cast("list[object]", row["parameters"])) for row in declarations),
                     "graded_parameters": sum("grade" in item for row in declarations
                                              for item in cast("list[_Node]", row["parameters"])),
                     "generic_modes": sorted({str(item["mode"]) for row in declarations
                                              for item in cast("list[_Node]", row["generics"])}),
                     "parameter_shapes": sorted({str(item["type_kind"]) for row in declarations
                                                 for item in cast("list[_Node]", row["parameters"])}),
                     "contracts": sum(len(cast("list[object]", row["contracts"])) for row in declarations),
                     "generics": sum(len(cast("list[object]", row["generics"])) for row in declarations),
                     "matched_tokens": len(layout), "layout_sha256": json_digest(layout)})
    if missing := set(_DECL_KINDS.values()) - kinds:
        raise ValueError(f"missing surface declaration controls: {sorted(missing)}")
    observed = {kind for row in rows for kind in cast("list[str]", row["type_kinds"])}
    if missing := set(_TYPE_KINDS.values()) - observed:
        raise ValueError(f"missing surface type controls: {sorted(missing)}")
    expressions_seen = {kind for row in rows for kind in cast("list[str]", row["expression_kinds"])}
    if missing := set(_EXPR.values()) - expressions_seen:
        raise ValueError(f"missing control expression coverage: {sorted(missing)}")
    categories = {kind for row in rows for kind in cast("list[str]", row["generic_arguments"])}
    if missing := set(_ARGUMENT_KINDS.values()) - categories:
        raise ValueError(f"missing generic argument coverage: {sorted(missing)}")
    statements_seen = {kind for row in rows for kind in cast("list[str]", row["statement_kinds"])}
    if missing := set(_STATEMENTS.values()) - statements_seen:
        raise ValueError(f"missing statement coverage: {sorted(missing)}")
    return rows


def _type_stack(candidates: list[Build]) -> dict[str, object]:
    """Exercise the type stack independently of Menhir's whole-tree depth budget."""
    prefix = b"module D; alias Nested = "
    capacity = ast.MAX_SYNTAX_DEPTH
    full = prefix + b"X<" * capacity + b"Nat" + b">" * capacity + b";"
    overflow = prefix + b"X<" * (capacity + 1) + b"Nat" + b">" * (capacity + 1) + b";"
    offset = len(prefix) + 2 * (capacity + 1)
    for build in candidates:
        types = build.surface(full).types
        if len(types) != capacity + 1 or any(node["kind"] != "type" or node["parent"] != (i - 1 if i else None)
                                             for i, node in enumerate(types)):
            raise ValueError("native type stack lost a frame at capacity")
        try:
            build.surface(overflow)
        except toolchain.HoldFastError as error:
            if (error.kind, error.line, error.column) != ("limit", 1, offset + 1):
                raise ValueError("native type stack reported the wrong limit") from error
        else:
            raise ValueError("native type stack accepted overflow")
    return {"capacity": capacity, "limit_offset": offset, "accepted_sha256": sha256_bytes(full),
            "refused_sha256": sha256_bytes(overflow)}


def _expression_stack(candidates: list[Build]) -> dict[str, object]:
    """Distinguish operator stack exhaustion from unsupported grammar and delimiter depth."""
    capacity = ast.MAX_SYNTAX_DEPTH
    prefix = b"module D; bool F() { return "
    full = prefix + b"!" * capacity + b"x; }"
    overflow = prefix + b"!" * (capacity + 1) + b"x; }"
    offset = len(prefix) + capacity
    for build in candidates:
        [control] = build.surface(full).controls
        tree = cast("list[_Node]", control["expression"])
        if (len(tree) != capacity + 1 or tree[0]["kind"] != "name" or
                any(row["kind"] != "unary" or row["children"] != [i] or row["span"] != [offset - i - 1, offset + 1]
                    for i, row in enumerate(tree[1:]))):
            raise ValueError("native expression stack lost a prefix operator at capacity")
        try:
            build.surface(overflow)
        except toolchain.HoldFastError as error:
            if (error.kind, error.line, error.column) != ("limit", 1, offset + 1):
                raise ValueError("native expression stack reported the wrong limit") from error
        else:
            raise ValueError("native expression stack accepted overflow")
    return {"capacity": capacity, "limit_offset": offset, "accepted_sha256": sha256_bytes(full),
            "refused_sha256": sha256_bytes(overflow)}


def _statement_stack(candidates: list[Build]) -> dict[str, object]:
    """Each unbraced conditional needs a continuation even with only two live delimiter pairs."""
    capacity = ast.MAX_SYNTAX_DEPTH
    prefix = b"module M; T F() { "
    full = prefix + b"if(x)" * (capacity - 1) + b"return x; }"
    overflow = prefix + b"if(x)" * capacity + b"return x; }"
    offset = len(prefix) + 5 * (capacity - 1)
    for build in candidates:
        statements = build.surface(full).statements
        if (len(statements) != capacity + 1 or statements[0]["kind"] != "return"
                or statements[-1]["kind"] != "block"
                or any(row["kind"] != "if" or row["children"] != [i]
                       for i, row in enumerate(statements[1:-1]))):
            raise ValueError("lost an unmatched if at statement stack capacity")
        try:
            build.surface(overflow)
        except toolchain.HoldFastError as error:
            if (error.kind, error.line, error.column) != ("limit", 1, offset + 1):
                raise ValueError("native statement stack reported the wrong limit") from error
        else:
            raise ValueError("native statement stack accepted overflow")
    return {"capacity": capacity, "limit_offset": offset, "accepted_sha256": sha256_bytes(full),
            "refused_sha256": sha256_bytes(overflow)}


def _application_budget(candidates: list[Build]) -> dict[str, object]:
    """Check the aggregate limit independently of the type and expression stacks."""
    prefix = b"module M; T F() { return G("
    nested = b"X<" * 200 + b"T" + b">" * 200 + b","
    full = prefix + nested * 3 + b"); }"
    overflow = prefix + nested * 4 + b"); }"
    # Each opening with n levels remaining charges 3n tokens through its follower.
    charged = 3 * sum(3 * n for n in range(1, 201))
    # Right-to-left decisions let callable argument grades see their own inner applications.
    offset = len(prefix) + 399
    for n in range(1, 201):
        if charged + 3 * n > 200_000:
            break
        charged += 3 * n
        offset -= 2
    for build in candidates:
        [control] = build.surface(full).controls
        tree = cast("list[_Node]", control["expression"])
        if sum(row["kind"] == "generic_application" for row in tree) != 3:
            raise ValueError("lost a completed generic application below the probe budget")
        try:
            build.surface(overflow)
        except toolchain.HoldFastError as error:
            if (error.kind, error.line, error.column) != ("limit", 1, offset + 1):
                raise ValueError(f"native application probe refused at the wrong token: {error}") from error
        else:
            raise ValueError("native application probes used separate budgets")
    return {"budget": 200_000, "charged": charged, "limit_offset": offset, "accepted_sha256": sha256_bytes(full),
            "refused_sha256": sha256_bytes(overflow)}


def _surface_corpus(root: Path) -> tuple[str, ...]:
    sources = sorted(path.relative_to(root).as_posix() for folder in ("examples", "stdlib")
                     for path in (root / folder).rglob("*.hf"))
    fixtures = sorted(path.relative_to(root).as_posix() for path in (root / "tools/tests/fixtures").glob("*.hf"))
    return _GRAMMAR, _DECLARATIONS, _TYPES, _EXPRESSIONS, *fixtures, *sources


def qualify(root: Path) -> dict[str, object]:
    corpus = _surface_corpus(root)
    inputs = {name: file_sha256(root / name) for name in (*_INPUTS, *corpus)}
    cases = _pure_cases(root)
    rows: list[dict[str, object]] = []
    differences: list[str] = []
    with parser.cached_build(root) as baseline, builds(root, "-O0", "-O2") as native:
        for case in cases:
            expected = _observe(lambda data: parser.parse_source(baseline, data), case.source)
            observed = [_observe(candidate.parse, case.source) for candidate in native]
            if any(value != expected for value in observed) or expected["category"] != case.expected:
                differences.append(case.name)
            rows.append({"name": case.name, "source_sha256": sha256_bytes(case.source),
                         "expected": case.expected, "menhir": expected, "holdfast": observed})
        stack_cases = _stack_cases(baseline, native)
        output_cases = _output_cases(baseline, native)
        pairs = _check_lookahead(root, baseline, native, corpus)
        type_stack = _type_stack(native)
        expression_stack = _expression_stack(native)
        application_budget = _application_budget(native)
        statement_stack = _statement_stack(native)
        if corpus != _surface_corpus(root) or inputs != {name: file_sha256(root / name) for name in inputs}:
            raise ValueError("native parser comparison inputs changed")
        return {"schema": 1, "scope": "holdfast-pure-parser-host-c11", "accepted": not differences,
                "inputs": inputs, "native": [candidate.provenance for candidate in native],
                "menhir_sha256": file_sha256(baseline.executable), "surface_pairs": pairs,
                "pending_stack": stack_cases, "type_stack": type_stack, "transcript": output_cases, "cases": len(rows),
                "expression_stack": expression_stack, "application_budget": application_budget,
                "statement_stack": statement_stack,
                "differences": differences, "fixtures": rows}
