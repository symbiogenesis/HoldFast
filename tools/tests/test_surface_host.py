# SPDX-License-Identifier: Apache-2.0
"""Exercise the [hosted surface emitter](../toolchain/surface_host.py) with parsed modules."""

from runpy import run_path
from types import SimpleNamespace
from unittest.mock import ANY, Mock

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import parser, surface_host


def _round_trip() -> None:
    source = br"""module Trial;
import Host;

private Int Adjust(Int value) => if (value < 0) value / 2 else value ^ 3;

public bool BothMissing(Maybe<Host.Output> first) => first == None == Host.read();
public bool ReadMissing(Maybe<Host.Output> expected) => expected == Host.read() == None;

public (Int, Text) Collect(List<Int> values, Maybe<Host.Output> dest)
{
    var List<type (Int, Int)> pairs = list();
    var Map<Text, Int> counts = dict();
    counts["hits"] = 0;
    foreach (let i in 0..len(values))
    {
        let value = values[i];
        if (value == 0) { continue; }
        if (value > 0xff) { break; }
        pairs.append((i, Adjust(value)));
        counts["hits"] += 1;
    }
    var total = 0;
    foreach (let pair in pairs)
    {
        let (i, value) = pair;
        total += value + i;
    }
    if (dest != None && !(counts["hits"] == 0)) { dest.count = counts["hits"]; }
    let message = "a\n\\\"";
    return (total, Host.format(label: message));
}

public Unit Fill(Buffer output, Bytes data)
{
    var n = len(data);
    while (n > 0)
    {
        n -= 1;
        output[n] = data[n] | 0b0010;
    }
    return;
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    generated = surface_host.emit(parsed)
    ensure(generated == surface_host.emit(parsed), "host output changed on replay")
    ensure(generated.startswith("def Adjust") and generated.endswith("\n"), "unexpected module wrapper")
    with temporary_directory() as tmp:
        path = tmp / "bindings.py"
        path.write_bytes(generated.encode())
        host = SimpleNamespace(format=lambda label: f"got {label}", read=Mock(return_value=ANY))
        namespace = run_path(str(path), init_globals={"Host": host})
    ensure(namespace["BothMissing"](ANY) is False, "overloaded equality matched None on the right")
    host.read.assert_not_called()
    ensure(namespace["BothMissing"](None) is False, "overloaded equality matched None on the left")
    host.read.reset_mock()
    host.read.return_value = None
    ensure(namespace["ReadMissing"](ANY) is True, "ordinary equality was replaced by identity")
    host.read.assert_called_once_with()
    result = SimpleNamespace(count=0)
    expected = 'got a\n\\"'
    ensure(namespace["Collect"]([-5, 0, 4, 256, 7], result) == (6, expected), "loop or signed division")
    ensure(result.count == 2, "lost mutation")
    ensure(namespace["Collect"]([], None) == (0, expected), "empty input")
    buffer = bytearray(2)
    ensure(namespace["Fill"](buffer, b"\x01\x10") is None and buffer == b"\x03\x12", "buffer update")


def _refusals() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        for decl in (
            "import Host as Other; public Int F() => 0;",
            "public Int F() => Host.value;",
            "public Int F() => 0u64;",
            "public Int F(Int x) requires x > 0 { return x; }",
            "public Int F(Int x) { x = 0; return x; }",
            "public Int F() { let x = 1; x += 1; return x; }",
            "public Int F() { let x = 1; if (true) { let x = 2; } return x; }",
            "public Int F() { if (true) { let x = 1; } return x; }",
            "public Int F() { break; return 0; }",
            "public Int F() { let x = x; return x; }",
            "public Int F() { foreach (let i in 0..10) { i = 3; } return 1; }",
            "public Int F(Int len) => len;",
            "public Int F(Int class) => class;",
            "public Int F(Int x) => x.__class__;",
            "public Int F() => 0; public Int F() => 1;",
            "public List<Int, Text> F() => list();",
            "public Unknown F() => 0;",
        ):
            parsed = parser.parse_source(compiled, f"module Trial; {decl}".encode(), surface=True)
            with raises(ValueError, msg=decl):
                surface_host.emit(parsed)


def _malformed() -> None:
    for bad in ({}, {"ast": None}, {"ast": {"kind": "surface_file"}}, {"ast": {"kind": "file"}}):
        with raises(ValueError):
            surface_host.emit(bad)


def cases() -> list[Case]:
    return [
        Case("malformed surface host input", _malformed),
        Case("hosted collections, control flow and calls", _round_trip, lane="toolchain"),
        Case("unsupported surface syntax and bindings", _refusals, lane="toolchain"),
    ]
