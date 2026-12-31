# SPDX-License-Identifier: Apache-2.0
"""Build and compare the [HoldFast pure grammar](parser/Pure.hf) at the host C11 endpoint."""

import re
import shutil
import subprocess
import tempfile
from collections.abc import Callable, Generator, Iterator, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from itertools import chain
from pathlib import Path
from typing import NoReturn, cast

import toolchain
from toolchain import ast, migration, parser, sync_lowering
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import canonical_bytes, json_digest
from toolchain.surface_syntax import nodes

_GRAMMAR = "tools/toolchain/parser/Pure.hf"
_DRIVER = "tools/toolchain/parser/pure_driver.c"
_INPUTS = (
    _GRAMMAR, _DRIVER, "tools/toolchain/native_parser.py", "tools/toolchain/sync_lowering.py",
    "tools/toolchain/ast.py", "tools/toolchain/__init__.py", "tools/toolchain/migration.py",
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

type _Node = dict[str, object]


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


def _project(source: bytes, events: bytes, exit_code: int) -> dict[str, parser.Json]:
    """Consume the bounded postorder stream iteratively, including deep refusals."""
    stack: list[_Child] = []
    marks: list[int] = []
    cursor = 0
    lines = events.splitlines()
    for index, line in enumerate(lines):
        code, start, stop, *layout = map(int, line.split())
        if len(layout) != (8 if code >= _MARK else 0):
            raise ValueError("unexpected native event width")
        if not 0 <= start <= len(source) or not 0 <= stop <= len(source):
            raise ValueError("event outside source")
        if code in _FAILURES:
            if exit_code != 1 or index + 1 != len(lines) or start != stop:
                raise ValueError("misplaced native refusal")
            _refuse(source, _FAILURES[code], start)
        if code == _ACCEPT:
            if (exit_code or index + 1 != len(lines) or marks or len(stack) != 1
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
        if (result.returncode not in {0, 1} or result.stderr
                or len(result.stdout) > parser.MAX_RESPONSE_BYTES):
            raise ValueError("native parser failed or exceeded the event budget")
        return result

    def parse(self, source: bytes, *, capacity: int | None = None) -> dict[str, parser.Json]:
        if capacity is not None and not 0 <= capacity <= 2 * ast.MAX_SOURCE_BYTES:
            raise ValueError("invalid native parser stack capacity")
        args = () if capacity is None else ("capacity", str(capacity))
        result = self._run(source, *args)
        return _project(source, result.stdout, result.returncode)

    def pairs(self, source: bytes) -> dict[int, tuple[int, str]]:
        result = self._run(source, "pairs")
        roles = {1: "ordinary", 3: "arrow", 4: "probe"}
        pairs: dict[int, tuple[int, str]] = {}
        lines = result.stdout.splitlines()
        for index, line in enumerate(lines):
            code, start, stop = map(int, line.split())
            if (code == _ACCEPT and not result.returncode and index + 1 == len(lines)
                    and start == stop == len(source)):
                return pairs
            if (code in _FAILURES and result.returncode and index + 1 == len(lines)
                    and start == stop and 0 <= start <= len(source)):
                _refuse(source, _FAILURES[code], start)
            if (code not in roles or start in pairs or not 0 <= start < stop <= len(source)
                    or source[start] != ord("(") or source[stop - 1] != ord(")")):
                raise ValueError("invalid parenthesis index")
            pairs[start] = stop, roles[code]
        raise ValueError("missing parenthesis index verdict")


@contextmanager
def builds(root: Path, *optimizations: str) -> Generator[list[Build]]:
    """Build the seed through checked synchronous lowering in a private directory."""
    compiler = shutil.which("cc")
    if compiler is None or not optimizations or set(optimizations) - {"-O0", "-O2"}:
        raise ValueError("the pure parser comparison needs a host C11 compiler at -O0 or -O2")
    with tempfile.TemporaryDirectory(prefix="holdfast-native-parser-") as temp:
        folder = Path(temp)
        output = folder / "parser.c"
        receipt = sync_lowering.lower_file(root, root / _GRAMMAR, output_c=output)
        if (receipt["source_sha256"] != file_sha256(root / _GRAMMAR)
                or receipt["lowered_c_sha256"] != file_sha256(output)):
            raise ValueError("native parser lowering identity mismatch")
        driver = (root / _DRIVER).read_bytes()
        output.write_bytes(output.read_bytes() + b"\n" + driver)
        results: list[Build] = []
        for optimization in optimizations:
            name = "parser" + optimization
            flags = ["-std=c11", optimization, "-Wall", "-Wextra", "-Werror"]
            result = subprocess.run([compiler, *flags, "parser.c", "-o", name], cwd=folder,
                                    capture_output=True, timeout=60, text=True, check=False)
            if result.returncode:
                raise RuntimeError(f"native parser failed to compile: {result.stderr}")
            executable = folder / name
            digest = file_sha256(executable)
            results.append(Build(executable, digest, {
                "source_sha256": receipt["source_sha256"], "syntax_sha256": receipt["syntax_sha256"],
                "lowered_c_sha256": receipt["lowered_c_sha256"], "lowering_sha256": json_digest(receipt),
                "driver_sha256": sha256_bytes(driver), "compiler_sha256": file_sha256(Path(compiler)),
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


def _lookahead_cases() -> Iterator[tuple[str, bytes, str]]:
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
        "comments": b"Call((x)" + b"/*" * 256 + b"*/" * 256 + b"=> x);",
        "depth": b"(" * 220 + b"/*" + b"a" * 60_000 + b"*/42" + b")" * 220 + b";",
        "last-offset": b"(1);".rjust(ast.MAX_SOURCE_BYTES - len(prefix)),
    }
    for name, body in valid.items():
        yield name, prefix + body, "accepted"
    for name, body in (
        ("mismatched", b"Call((x)] => x);"),
        ("unfinished", b"Call((x) => x"),
        ("unfinished-comment", b"Call((x) /* unfinished"),
        ("mismatch-before-limit", b"Call((x];);" + b"/*" * 257),
    ):
        yield name, prefix + body, "syntax"
    yield "comment-limit", prefix + b"Call((x)" + b"/*" * 257, "limit"
    yield "nesting-limit", prefix + b"(" * 257 + b"1" + b")" * 257 + b";", "limit"


def _reference_pairs(source: bytes, tree: dict[str, parser.Json]) -> dict[int, tuple[int, str]]:
    """Pair concrete Menhir tokens independently of the byte-state machine."""
    opened: list[int] = []
    pairs: dict[int, tuple[int, str]] = {}
    for start, stop in cast("Sequence[Sequence[int]]", tree["layout"]):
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


def _check_lookahead(root: Path, baseline: parser.Build, candidates: list[Build],
                     corpus: tuple[str, ...]) -> list[dict[str, object]]:
    rows: list[dict[str, object]] = []
    authored = ((name, parser.read_source(root / name), "accepted") for name in corpus)
    for name, source, expected in chain(_lookahead_cases(), authored):
        locations: dict[int, tuple[int, str]] = {}
        templates: list[tuple[int, int]] = []
        try:
            tree = parser.parse_source(baseline, source, surface=True, layout=True)
        except toolchain.HoldFastError as error:
            reference = error.kind, error.line, error.column
        else:
            reference = "accepted", 0, 0
            locations = _reference_pairs(source, tree)
            # A template occupies a single token. Its expression children
            # retain their original byte coordinates in the full syntax tree.
            for node in nodes(tree["ast"]):
                role = node["kind"]
                first, stop = cast("Sequence[int]", node["span"])
                if role == "interpolated_string":
                    templates.append((first, stop))
                elif role == "group" and first not in locations:
                    locations[first] = stop, "ordinary"
                elif role == "lambda" and source.startswith(b"(x)", first):
                    locations[first] = first + 3, "arrow"
            if name == "holes":
                opening = source.index(b"F((x)") + 1
                locations[opening] = source.index(b")}", opening) + 1, "ordinary"
                templates.clear()
        if reference[0] != expected:
            raise ValueError(f"surface fixture expectation changed at {name}")
        observations: list[str] = []
        for candidate in candidates:
            try:
                pairs = candidate.pairs(source)
            except toolchain.HoldFastError as error:
                outcome = error.kind, error.line, error.column
                pairs = {}
            else:
                outcome = "accepted", 0, 0
            if outcome != reference:
                raise ValueError(f"surface pair outcome at {name}: {outcome}, expected {reference}")
            if any(pairs.get(first) != pair for first, pair in locations.items()):
                raise ValueError(f"missing or changed surface pairs at {name}: {locations.items() - pairs.items()}")
            if any(not any(lo < first < hi for lo, hi in templates) for first in pairs.keys() - locations.keys()):
                raise ValueError(f"spurious parenthesis pair in {name}")
            observations.append(json_digest(pairs))
        if len(set(observations)) != 1:
            raise ValueError(f"surface pair builds disagree at {name}")
        rows.append({"name": name, "source_sha256": sha256_bytes(source), "outcome": reference,
                     "matched_pairs": len(locations), "pairs_sha256": observations[0]})
    return rows


def _surface_corpus(root: Path) -> tuple[str, ...]:
    examples = sorted(path.relative_to(root).as_posix() for path in (root / "examples").rglob("*.hf"))
    return _GRAMMAR, parser.SURFACE_FIXTURE, *examples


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
        pairs = _check_lookahead(root, baseline, native, corpus)
        if corpus != _surface_corpus(root) or inputs != {name: file_sha256(root / name) for name in inputs}:
            raise ValueError("native parser comparison inputs changed")
        return {"schema": 1, "scope": "holdfast-pure-parser-host-c11", "accepted": not differences,
                "inputs": inputs, "native": [candidate.provenance for candidate in native],
                "menhir_sha256": file_sha256(baseline.executable), "surface_pairs": pairs,
                "pending_stack": stack_cases, "cases": len(rows), "differences": differences, "fixtures": rows}
