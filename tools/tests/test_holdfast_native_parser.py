# SPDX-License-Identifier: Apache-2.0
"""Independent controls for [the HoldFast parser seed](../../docs/tooling/parser.md)."""

import subprocess
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import HoldFastError, native_parser
from toolchain.hashing import sha256_bytes


def _transcript(text: bytes) -> bytes:
    encoded = bytearray()
    for line in text.splitlines():
        code, start, stop, *fields = map(int, line.split())
        encoded.append(code)
        encoded.extend(start.to_bytes(3, "little"))
        encoded.extend(stop.to_bytes(3, "little"))
        encoded.extend(fields)
    return bytes(encoded)


def _stream() -> None:
    # Postorder grammar events for a complete constant declaration.
    source = b"module M; public const Nat N = 07;"
    events = b"""192 0 0 0 0 0 0 0 0 0 0
32 0 6
32 7 8
32 8 9
192 10 9 0 0 0 0 0 0 0 0
32 10 16
32 17 22
192 23 22 0 0 0 0 0 0 0 0
32 23 26
197 27 26 135 0 0 0 0 0 0 0
32 27 28
32 29 30
192 31 30 0 0 0 0 0 0 0 0
32 31 33
206 33 33 144 0 0 0 0 0 0 0
32 33 34
195 34 34 17 19 134 128 61 136 59 0
193 34 34 16 128 59 129 0 0 0 0
35 34 34
"""
    tree = native_parser._project(source, _transcript(events), 0)
    ensure(tree["source_sha256"] == sha256_bytes(source), "envelope lost source identity")
    root = cast("Mapping[str, object]", tree["ast"])
    [decl] = cast("Sequence[Mapping[str, object]]", root["declarations"])
    ensure(decl["value"] == {"kind": "nat", "value": "07", "span": [31, 33]}, "decimal spelling changed")
    for bad in (
        events.replace(b"32 7 8", b"32 7 99"),
        events.replace(b"32 7 8", b"32 8 9"),
        events.replace(b"32 31 33", b"32 31 32"),
        events.replace(b"206 33 33", b"206 33 31"),
        events.replace(b"206 33 33", b"208 33 33"),
        events.replace(b"206 33 33", b"212 33 33"),
        events.replace(b"206 33 33", b"255 33 33"),
        events.replace(b"192 23 22 0 0 0 0 0 0 0 0\n", b""),
        events.replace(b"192 23 22 0", b"192 23 22 128"),
        events.replace(b"144 0", b"145 0"),
        events.replace(b"135 0", b"135"),
        events.replace(b"17 19 134", b"17 18 134"),
        events.replace(b"17 19 134", b"17 0 134"),
        events.replace(b"134 128 61", b"128 134 61"),
        events.replace(b"134 128 61", b"136 128 61"),
        events.replace(b"61 136 59", b"61 150 59"),
        events.replace(b"16 128 59", b"129 128 59"),
        events.replace(b"35 34 34\n", b""),
        events + b"35 34 34\n",
    ):
        with raises(ValueError, msg=f"accepted corrupted event stream {bad!r}"):
            native_parser._project(source, _transcript(bad), 0)
    for cut in range(1, 22):
        with raises(ValueError, msg="truncated event accepted"):
            native_parser._project(source, _transcript(events)[:-cut], 0)
    with raises(ValueError, msg="accepted a stale source with trailing bytes"):
        native_parser._project(source + b"?", _transcript(events), 0)
    with raises(ValueError, msg="failure status accepted"):
        native_parser._project(source, _transcript(events), 1)


def _refusals() -> None:
    source = b"// caf\xc3\xa9\r\n  await"
    with raises(ValueError, msg="accepted nonempty refusal span"):
        native_parser._project(source, _transcript(b"5 12 13\n"), 1)
    with raises(HoldFastError) as caught:
        native_parser._project(source, _transcript(b"5 12 12\n"), 1)
    error = caught.exception
    ensure((error.kind, error.line, error.column) == ("unsupported", 2, 3), "byte and column mismatch")
    with temporary_directory() as temp:
        path = temp / "parser"
        path.write_bytes(b"changed")
        candidate = native_parser.Build(path, sha256_bytes(b"original"), {})
        with patch.object(native_parser.subprocess, "run") as run:
            with raises(ValueError, msg="changed executable used"):
                candidate.parse(source)
            run.assert_not_called()


def _index() -> None:
    source = b"module A.B; import X;"
    transcript = b"""32 0 6
64 7 8
32 8 9
64 9 10
32 10 11
65 12 18
66 19 20
32 20 21
35 21 21
70 12 18
107 19 20
112 21 21
35 21 21
35 21 21
35 21 21
35 21 21
"""
    build = native_parser.Build(Path("parser"), "unexecuted", {"flags": ["-O2"]})

    def read(events: bytes) -> dict[str, object]:
        observed = subprocess.CompletedProcess(["parser"], 0, stdout=_transcript(events), stderr=b"")
        with patch.object(native_parser.Build, "_run", return_value=observed):
            return build.index(source)

    index = read(transcript)
    ensure(index["source_sha256"] == sha256_bytes(source), "index lost input binding")
    ensure(index["declarations"] == [{"kind": "import", "name": [19, 20], "span": [12, 21], "parent": None,
                                      "parameters": [], "generics": [], "contracts": [], "modifiers": []}],
           "import declaration omitted or shifted")
    ensure(index["names"] == [
        {"role": "module", "text": "A.B", "span": [7, 10]},
        {"role": "import", "text": "import", "span": [12, 18]},
        {"role": "path", "text": "X", "span": [19, 20]},
    ], "module path assembly failed")
    for bad in (transcript.replace(b"64 7 8", b"65 7 8"), transcript.replace(b"32 8 9\n", b""),
                transcript.replace(b"65 12 18", b"32 12 18"), transcript.replace(b"66 19 20", b"69 19 20"),
                transcript.replace(b"66 19 20", b"32 19 20"), transcript.replace(b"32 20 21", b"66 20 21"),
                transcript.replace(b"35 21 21", b"35 20 20"), transcript + b"35 21 21\n",
                transcript.replace(b"107 19 20", b"111 19 20"), transcript.replace(b"107 19 20\n", b""),
                transcript.replace(b"112 21 21", b"112 20 20"), transcript.replace(b"112 21 21\n", b""),
                transcript.replace(b"70 12 18", b"70 13 18"), transcript.replace(b"107 19 20", b"107 7 8"),
                transcript.replace(b"107 19 20", b"107 20 21"),
                transcript.replace(b"107 19 20", b"107 19 20\n107 19 20"), transcript[:-9]):
        with raises(ValueError, msg="accepted malformed surface events"):
            read(bad)


def _parameter_sites() -> None:
    source = b"module M; T F(const Nat n, T x @ q);"
    layout = [[0, 6], [7, 8], [8, 9], [10, 11], [12, 13], [13, 14], [14, 19], [20, 23], [24, 25],
              [25, 26], [27, 28], [29, 30], [31, 32], [33, 34], [34, 35], [35, 36]]
    events = b"""97 10 11
108 10 11
107 12 13
122 14 25
111 24 25
123 20 23
110 27 34
111 29 30
123 27 28
128 33 34
112 36 36
35 36 36
"""

    def parse(data: bytes) -> list[dict[str, object]]:
        return native_parser._outline(source, layout, native_parser._events(_transcript(data)), False)

    ensure(parse(events)[0]["parameters"] == [
        {"const": True, "type": [20, 23], "type_kind": "type", "name": [24, 25], "span": [14, 25]},
        {"type": [27, 28], "type_kind": "type", "name": [29, 30], "span": [27, 34], "grade": [33, 34]},
    ], "constant mode, parameter type or grade lost")
    for bad in (events.replace(b"123 20 23\n", b""), events.replace(b"122 14 25", b"110 14 25"),
                events.replace(b"128 33 34\n", b""), events.replace(b"128 33 34", b"128 29 34"),
                events.replace(b"123 27 28", b"123 20 23"), events.replace(b"123 27 28", b"123 27 30")):
        with raises(ValueError, msg="accepted misplaced binder component"):
            parse(bad)


def _type_sites() -> None:
    source = b"module M; T F(Box<T> x);"
    layout = [[0, 6], [7, 8], [8, 9], [10, 11], [12, 13], [13, 14], [14, 17], [17, 18], [18, 19],
              [19, 20], [21, 22], [22, 23], [23, 24]]
    declarations: list[dict[str, object]] = [
        {"type": [10, 11], "parameters": [{"type": [14, 20], "type_kind": "type"}],
         "generics": [], "contracts": []},
    ]
    events = b"""10 10 10
11 10 11
10 14 14
10 18 18
11 18 19
11 14 20
35 24 24
"""

    def parse(data: bytes) -> list[dict[str, object]]:
        return native_parser._types(source, layout, declarations, native_parser._events(_transcript(data)), False)

    ensure(parse(events) == [
        {"kind": "type", "span": [10, 11], "parent": None},
        {"kind": "type", "span": [14, 20], "parent": None},
        {"kind": "type", "span": [18, 19], "parent": 1},
    ], "lost result, parameter or nested argument site")
    for bad in (events.replace(b"10 10 10\n11 10 11\n", b""), events.replace(b"10 18 18", b"10 15 15"),
                events.replace(b"11 18 19", b"11 18 22"), events.replace(b"11 14 20", b"11 14 19"),
                events.replace(b"11 14 20", b"12 14 20"), events.replace(b"11 18 19", b"20 18 19"),
                events.replace(b"11 18 19\n", b""), events.replace(b"10 18 18\n11 18 19\n", b""),
                events.replace(b"35 24 24", b"35 23 23"), events + b"35 24 24\n"):
        with raises(ValueError, msg="accepted a missing, detached or misplaced type argument"):
            parse(bad)


def _locals() -> None:
    source = b"{let T x = 0;}"
    layout = [[0, 1], [1, 4], [5, 6], [7, 8], [9, 10], [11, 12], [12, 13], [13, 14]]
    decls: list[dict[str, object]] = [{"cancel": [0, 14], "generics": [], "parameters": [], "contracts": []}]
    events = b"""10 1 1
10 5 5
11 5 6
30 1 8
35 14 14
"""

    def parse(data: bytes) -> list[dict[str, object]]:
        return native_parser._types(source, layout, decls, native_parser._events(_transcript(data)), False)

    ensure(parse(events) == [
        {"kind": "let", "span": [1, 8], "parent": None},
        {"kind": "type", "span": [5, 6], "parent": 0},
    ], "local name and type escaped cancellation block")
    for bad in (events.replace(b"30 1 8", b"31 1 8"), events.replace(b"30 1 8", b"30 1 10"),
                events.replace(b"30 1 8", b"30 1 6"), events.replace(b"10 5 5\n11 5 6\n", b"")):
        with raises(ValueError, msg="accepted wrong local keyword or extent"):
            parse(bad)


def _iteration() -> None:
    source = b"foreach(ref T x@q,let j in ys){}"
    layout = [[0, 7], [7, 8], [8, 11], [12, 13], [14, 15], [15, 16], [16, 17], [17, 18],
              [18, 21], [22, 23], [24, 26], [27, 29], [29, 30], [30, 31], [31, 32]]
    decls: list[dict[str, object]] = [{"body": [0, 32], "generics": [], "parameters": [], "contracts": []}]
    events = b"""10 0 0
10 8 8
39 8 11
10 12 12
11 12 13
10 14 14
40 14 15
10 16 16
41 16 17
10 22 22
42 22 23
36 0 23
35 32 32
"""

    def parse(data: bytes) -> list[dict[str, object]]:
        return native_parser._types(source, layout, decls, native_parser._events(_transcript(data)), False)

    rows = parse(events)
    ensure([(row["kind"], row["parent"]) for row in rows] == [
        ("iteration_binding", None), ("iteration_ref", 0), ("type", 0), ("iteration_name", 0),
        ("iteration_grade", 0), ("iteration_index", 0),
    ], "lost an iteration binder field")
    for bad in (events.replace(b"39 8 11", b"38 8 11"), events.replace(b"40 14 15", b"42 14 15"),
                events.replace(b"10 12 12\n11 12 13\n", b""), events.replace(b"10 16 16\n41 16 17\n", b""),
                events.replace(b"10 22 22\n42 22 23\n36 0 23", b"36 0 17"), events.replace(b"36 0 23", b"36 0 29")):
        with raises(ValueError, msg="accepted a misplaced or missing iteration field"):
            parse(bad)


def _template() -> None:
    source = b'$"x { F($"a{y}") :D} end"'
    events = [(10, 0, 2), (12, 4, 5), (14, 6, 7), (14, 7, 8), (10, 8, 10), (12, 11, 12),
              (14, 12, 13), (13, 13, 14), (11, 14, 15), (14, 15, 16), (15, 17, 20), (11, 24, 25)]
    rows = native_parser._templates(source, 0, len(source), events)
    ensure(rows == [
        {"span": [0, 25], "holes": [{"span": [4, 20], "expression": [6, 16], "specifier": [18, 19],
                                      "layout": [[6, 7], [7, 8], [8, 15], [15, 16]]}]},
        {"span": [8, 15], "holes": [{"span": [11, 14], "expression": [12, 13], "specifier": None,
                                      "layout": [[12, 13]]}]},
    ], "lost nested hole ownership or format range")
    for bad in (events[1:], events[:-1], events[:3] + events[4:], events[:4] + events[9:],
                events[:5] + events[8:], [*events[:10], (13, 17, 20), *events[11:]],
                [*events[:7], (13, 13, 20), *events[8:]]):
        with raises(ValueError, msg="accepted lost or misplaced template interior"):
            native_parser._templates(source, 0, len(source), bad)


def _control() -> None:
    source = b"if(a) return F(x=>{return x;}); break;"
    layout = [[0, 2], [2, 3], [3, 4], [4, 5], [6, 12], [13, 14], [14, 15], [15, 16], [16, 18],
              [18, 19], [19, 25], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [32, 37], [37, 38]]
    pairs = {2: (5, "probe"), 14: (30, "ordinary")}
    events = b"""173 0 5
50 3 4
70 0 5
176 6 31
71 6 31
176 19 28
50 26 27
70 19 28
177 32 38
35 38 38
35 38 38
"""

    def parse(data: bytes) -> list[dict[str, object]]:
        return native_parser._controls(source, layout, pairs, native_parser._events(_transcript(data)), False)

    ensure(parse(events) == [
        {"kind": "if", "span": [0, 5], "operand": [3, 4],
         "expression": [{"kind": "name", "span": [3, 4], "children": []}]},
        {"kind": "return", "span": [6, 31], "operand": [13, 30], "expression": "unsupported"},
        {"kind": "return", "span": [19, 28], "operand": [26, 27],
         "expression": [{"kind": "name", "span": [26, 27], "children": []}]},
        {"kind": "break", "span": [32, 38], "operand": None},
    ], "missing nested or empty control operand")
    for bad in (events.replace(b"173 0 5", b"173 0 30"), events.replace(b"176 6 31", b"176 6 28"),
                events.replace(b"176 6 31", b"176 6 38"), events.replace(b"176 19 28\n", b""),
                events.replace(b"177 32 38", b"178 32 38")):
        with raises(ValueError, msg="accepted an omitted or overlapping control boundary"):
            parse(bad)
    forged = native_parser._events(_transcript(b"179 0 8\n35 12 12\n35 12 12\n"))
    with raises(ValueError, msg="accepted a returned lambda as a handler clause"):
        native_parser._controls(b"return x=>x;", [[0, 6], [7, 8], [8, 10], [10, 11], [11, 12]], {}, forged, False)


def _expression() -> None:
    source = b"return F(i:x.y[0]+n)?;"
    layout = [[0, 6], *[[i, i + 1] for i in range(7, len(source))]]
    events = b"""176 0 22
50 7 8
50 11 12
61 11 14
52 15 16
65 11 17
50 18 19
58 11 19
66 9 19
67 7 20
62 7 21
70 0 22
35 22 22
35 22 22
"""

    def parse(data: bytes) -> list[dict[str, object]]:
        [control] = native_parser._controls(source, layout, {}, native_parser._events(_transcript(data)), False)
        return cast("list[dict[str, object]]", control["expression"])

    tree = parse(events)
    ensure(tree[2] == {"kind": "member", "span": [11, 14], "token": [13, 14], "children": [1]}
           and tree[6] == {"kind": "binary", "span": [11, 19], "token": [17, 18], "children": [4, 5]}
           and tree[7] == {"kind": "argument", "span": [9, 19], "token": [9, 10], "children": [6]}
           and tree[8]["children"] == [0, 7] and tree[9]["children"] == [8], "lost operand or token ownership")
    for old, new in (
        (b"50 7 8\n", b""), (b"61 11 14", b"61 11 13"), (b"52 15 16", b"50 15 16"),
        (b"65 11 17", b"58 11 17"), (b"58 11 19", b"59 11 19"), (b"50 18 19", b"50 11 12"),
        (b"66 9 19", b"66 11 19"), (b"66 9 19\n", b""), (b"67 7 20", b"67 7 21"),
        (b"62 7 21\n", b""), (b"70 0 22", b"71 0 22"), (b"70 0 22", b"70 7 21"),
    ):
        with raises(ValueError, msg="accepted partial expression or misplaced token"):
            parse(events.replace(old, new))


def _statements() -> None:
    source = b"{if(a)if(b)return;else break;}"
    layout = [[0, 1], [1, 3], [3, 4], [4, 5], [5, 6], [6, 8], [8, 9], [9, 10],
              [10, 11], [11, 17], [17, 18], [18, 22], [23, 28], [28, 29], [29, 30]]
    pairs = {3: (6, "probe"), 8: (11, "probe")}
    events = b"""128 11 18
129 23 29
111 6 29
111 1 29
110 0 30
35 30 30
35 30 30
"""

    def parse(data: bytes) -> list[dict[str, object]]:
        return native_parser._statements(source, layout, [{"cancel": [0, 30]}], pairs,
                                         native_parser._events(_transcript(data)), False)

    tree = parse(events)
    ensure([row["children"] for row in tree] == [[], [], [0, 1], [2], [3]],
           "misplaced else branch or cancellation block")
    for old, new in (
        (b"129 23 29\n111 6 29", b"111 6 18\n129 23 29"), (b"110 0 30\n", b""),
        (b"128 11 18", b"128 11 29"), (b"111 6 29\n", b""), (b"111 6 29", b"113 6 29"),
        (b"129 23 29", b"129 18 29"), (b"111 1 29", b"111 1 18"),
    ):
        with raises(ValueError, msg="accepted a detached, reparented or missing statement"):
            parse(events.replace(old, new))


def _angles() -> None:
    source = b"return F<T,2>(x)<y<z;"
    layout = [[0, 6], *[[i, i + 1] for i in range(7, len(source))]]
    events = b"""176 0 21
50 7 8
91 9 10
106 11 12
73 7 13
50 14 15
66 14 15
67 7 16
50 17 18
50 19 20
69 7 20
70 0 21
35 21 21
35 21 21
"""

    def parse(text: bytes, data: bytes) -> list[dict[str, object]]:
        [control] = native_parser._controls(text, layout, {}, native_parser._events(_transcript(data)), False)
        return cast("list[dict[str, object]]", control["expression"])

    tree = parse(source, events)
    ensure([tree[i]["category"] for i in (1, 2)] == ["type", "nat"]
           and tree[3] == {"kind": "generic_application", "span": [7, 13], "children": [0, 1, 2]}
           and tree[-1] == {"kind": "comparison_chain", "span": [7, 20], "children": [6, 7, 8],
                            "operators": [[16, 17], [18, 19]]}, "changed application or comparison operand identity")
    for old, new in (
        (b"91 9 10", b"106 9 10"), (b"91 9 10", b"50 9 10"), (b"91 9 10\n", b""),
        (b"106 11 12", b"106 11 13"), (b"73 7 13", b"73 7 12"), (b"73 7 13", b"67 7 13"),
        (b"69 7 20", b"58 7 20"), (b"50 17 18\n", b""), (b"69 7 20", b"69 7 18"),
    ):
        with raises(ValueError, msg="accepted a malformed argument list or chain"):
            parse(source, events.replace(old, new))
    for text in (source.replace(b",", b"+"), source.replace(b"<z", b">z"), source.replace(b">(", b">7")):
        with raises(ValueError, msg="ignored the application separator, comparison direction or follower"):
            parse(text, events)


def _shared_ref() -> None:
    source = b"return shared /* view */ ref x;"
    layout = [[0, 6], [7, 13], [14, 24], [25, 28], [29, 30], [30, 31]]
    events = b"176 0 31\n50 29 30\n57 7 30\n70 0 31\n35 31 31\n35 31 31\n"

    def parse(text: bytes) -> list[dict[str, object]]:
        [control] = native_parser._controls(text, layout, {}, native_parser._events(_transcript(events)), False)
        return cast("list[dict[str, object]]", control["expression"])

    ensure(parse(source)[1] == {"kind": "unary", "span": [7, 30], "token": [7, 28], "children": [0]},
           "the loan prefix lost its second word or the intervening comment")
    with raises(ValueError, msg="treated shared out as one loan prefix"):
        parse(source.replace(b"ref", b"out"))


def _comparison() -> str:
    report = native_parser.qualify(TOOLS.parent)
    ensure(report["accepted"] is True, f"native comparison failed: {report['differences']}")
    fixtures = cast("list[dict[str, object]]", report["fixtures"])
    pairs = cast("list[dict[str, object]]", report["surface_pairs"])
    builds = cast("list[dict[str, object]]", report["native"])
    ensure(len(builds) == 2 and builds[0]["flags"] != builds[1]["flags"], "missing optimization comparison")
    ensure(all(row["holdfast"] == [row["menhir"], row["menhir"]] for row in fixtures), "fixture replay drift")
    stack = cast("list[dict[str, object]]", report["pending_stack"])
    ensure([(row["capacity"], row["limit_offset"]) for row in stack] ==
           [(0, 0), (7, 0), (8, 10), (12, 31), (13, None)], "wrong stack boundary or refusal")
    ensure(bool(stack[-1]["tree_sha256"]) and not any(row["tree_sha256"] for row in stack[:-1]),
           "partial tree accepted at capacity")
    transcript = cast("dict[str, object]", report["transcript"])
    ensure(transcript["required_bytes"] == 197 and transcript["limit_bytes"] == (0, 6, 14, 15, 196),
           "changed transcript boundary")
    by_name = {row["name"]: row for row in pairs}
    grade = by_name["grade-angles"]
    ensure((grade["parameters"], grade["graded_parameters"], grade["iteration_grades"],
            grade["iteration_indices"], grade["applications"]) == (3, 2, 2, 1, 1),
           "generic grade commas or in modifiers escaped into enclosing binder lists")
    ensure({"let_else", "var_else", "proof", "calc", "scope", "using", "using_block", "assert",
            "open_invariant", "effects_block"} <= set(cast("list[str]", by_name["statement-resources"]["statement_kinds"])),
           "lost a guard, resource or proof statement")
    ensure(by_name["statement-branches"]["statements"] == 13, "lost a conditional arm")
    ensure(cast("dict[str, int]", report["statement_stack"])["capacity"] == 256, "statement stack limit changed")
    ensure(by_name["control-shared-ref"]["expression_nodes"] == 5, "shared name or loan operator lost")
    ensure(by_name["control-depth"]["expression_nodes"] == 201, "lost deep prefix operators")
    ensure(by_name["control-unsupported"]["unsupported_expressions"] == 3, "misread a wider operand")
    ensure(by_name["control-chain-generic"]["expressions"] == 3
           and by_name["control-chain-generic"]["applications"] == 1
           and by_name["control-chains"]["chains"] == 3, "lost a callback, chain or ambiguous bitwise application")
    ensure(by_name["control-angles"]["applications"] == 13, "wrong comparison versus application disambiguation")
    ensure(len(cast("list[str]", by_name["control-type-arguments"]["generic_arguments"])) == 13,
           "lost a generic argument kind")
    ensure({"lambda", "lambda_parameter", "tuple", "if_expression", "operator", "out_variable"}
           <= set(cast("list[str]", by_name["control-functions"]["expression_kinds"])),
           "lost nested parameter, tuple or conditional roles")
    ensure(cast("dict[str, int]", report["application_budget"])["budget"] == 200_000,
           "changed aggregate application budget")
    ensure(by_name["control-postfix"]["expressions"] == 3 and by_name["control-precedence"]["expressions"] == 4,
           "lost postfix or infix expressions")
    families = by_name["declaration-families"]
    control = by_name["nested-control"]
    ensure(control["controls"] == 10 and control["control_kinds"] == [
        "break", "continue", "if", "match", "return", "while",
    ], "lost a nested statement or expression control")
    ensure(by_name["return-kinds"]["control_kinds"] == ["return", "return_clause"]
           and by_name["return-kinds"]["controls"] == 3,
           "handler return binder conflated with statement return")
    ensure(by_name["local-types"]["local_types"] == 6, "typed local lost or inferred pattern counted as a type")
    loops = by_name["iteration-binders"]
    ensure((loops["iterations"], loops["iteration_grades"], loops["iteration_indices"], loops["local_types"])
           == (6, 3, 3, 1), "loop binders, grades, indices or body locals missing")
    deep = by_name["deep-type-arguments"]
    ensure((deep["type_roots"], deep["type_nodes"]) == (1, 201), "lost a nested argument")
    arguments = cast("list[str]", by_name["nested-type-arguments"]["type_kinds"])
    ensure({"type_argument", "tuple_type", "group_type", "computed_type", "lifetime", "operator", "group",
            "nat", "bool", "character", "string", "hole", "modified_type"} <= set(arguments),
           "nested type and value argument roles were conflated")
    callables = cast("list[str]", by_name["callable-types"]["type_kinds"])
    ensure({"generic_parameter", "parameter", "function_type", "capture", "type_constraint"} <= set(callables),
           "callable or constraint ownership lost")
    type_stack = cast("dict[str, object]", report["type_stack"])
    ensure(type_stack["capacity"] == 256, "type index stack boundary changed")
    expression_stack = cast("dict[str, object]", report["expression_stack"])
    ensure((expression_stack["capacity"], expression_stack["limit_offset"]) == (256, 284),
           "expression stack boundary or refusal offset changed")
    ensure(families["declarations"] == 17, "lost a nested declaration or hardware entry")
    sites = by_name["binder-types"]
    ensure(sites["generic_modes"] == ["captures", "effect", "ghost", "grade", "region", "type"],
           "generic mode coverage lost")
    ensure(sites["parameter_shapes"] == ["computed_type", "function_type", "modified_type",
                                         "parenthesized_type", "type"] and sites["graded_parameters"] == 1,
           "parameter annotation coverage lost")
    parameters = by_name["nested-parameters"]
    ensure((parameters["declarations"], parameters["generics"], parameters["parameters"],
            parameters["contracts"]) == (4, 4, 5, 2), "lost parameters, generic binders or contracts")
    ensure(by_name["constructor-no-fields"]["outcome"] == ("syntax", 1, 33),
           "constructor refusal moved away from the empty argument list")
    ensure(by_name["proof-many-ensures"]["outcome"] == ("syntax", 1, 63),
           "invalid proof justification was accepted or misplaced")
    ensure(by_name["last-offset"]["matched_pairs"] == 2, "truncated high byte in parenthesis index")
    ensure(by_name["depth"]["matched_pairs"] == 221, "missing nested surface pairs")
    ensure(by_name["holes"]["matched_pairs"] == 5, "lost interpolation hole or leaked into text")
    holes = by_name["interior-bindings"]
    ensure((holes["holes"], holes["local_types"], holes["iterations"]) == (2, 2, 1),
           "lost bindings in a template hole or treated text as code")
    nested = by_name["nested-templates"]
    ensure((nested["templates"], nested["holes"], nested["local_types"]) == (3, 3, 1),
           "nested template or format specifier lost")
    ensure(by_name["imports"]["names"] == [
        ("module", "Test.Main", 7, 27), ("path", "A.B", 36, 39), ("alias", "Local", 43, 48),
        ("path", "X.Y", 57, 60), ("item", "Name", 63, 67), ("item", "Seen", 69, 73),
        ("item_alias", "Done", 77, 81),
    ], "lost module, selection, alias or original byte position")
    ensure(by_name["imports"]["matched_tokens"] == 27, "lost nested or trailing comments")
    ensure(by_name["missing-alias"]["outcome"] == ("syntax", 1, 23), "wrong missing alias diagnosis")
    ensure(by_name["digit-limit"]["outcome"] == ("limit", 1, 27), "wrong nested literal limit")
    ensure(by_name["comment-limit"]["outcome"] == ("limit", 1, 26), "comment limit moved")
    ensure(by_name["mismatch-before-limit"]["outcome"] == ("syntax", 1, 29), "first syntax error changed")
    return f"{len(fixtures)} pure cases and {len(pairs)} surface indices at -O0 and -O2"


def cases() -> list[Case]:
    return [
        Case("native event source coverage, reduction balance and terminal verdicts", _stream),
        Case("native parser UTF-8 diagnostics and executable identity", _refusals),
        Case("native surface index source coverage and name ranges", _index),
        Case("native parameter type, grade and constant mode ownership", _parameter_sites),
        Case("native type argument nesting and root ownership", _type_sites),
        Case("native local annotation and binding ownership", _locals),
        Case("native iteration modes, annotations, grades and positions", _iteration),
        Case("native template hole spans, layouts and ownership", _template),
        Case("native control keywords and nested exit boundaries", _control),
        Case("native expression reductions, argument ownership and exact operator sites", _expression),
        Case("native generic argument categories, followers and comparison chains", _angles),
        Case("native statement ownership, dangling else and cancellation", _statements),
        Case("native shared loan prefix and contextual name", _shared_ref),
        Case("native parser migration corpus and bounded parenthesis indices", _comparison, lane="toolchain"),
    ]
