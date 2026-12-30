# SPDX-License-Identifier: Apache-2.0
"""Compare retained lowering snapshots and refuse incomplete or stale inputs."""

import json
import tempfile
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import Case, ensure
from toolchain import parser
from toolchain.cli import holdfast_parser
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes, json_digest

type Record = dict[str, object]
type Bundle = tuple[Path, Path, Path]

_SOURCE = b"""module Change;
public record Buffer(byte Value);
private Unit Write(ref Buffer buf, byte value) { buf.Value = value; }
private Unit Assign(ref Buffer buf, byte value) { buf.Value = value; }
public byte Update(ref Buffer buf) {
    Write(ref buf, 1u8);
    Write(ref buf, 2u8);
    return buf.Value;
}
public u32 Identity(u32 x) { assert x == x; return x; }
"""


def _invoke(*args: str | Path, refusal: str = "") -> Record:
    with redirect_stderr(StringIO()) as stderr, redirect_stdout(StringIO()) as stdout:
        status = holdfast_parser.main([str(arg) for arg in args])
    if refusal:
        ensure(status == 1 and not stdout.getvalue() and refusal in stderr.getvalue(),
               f"expected {refusal}, got {status}: {stderr.getvalue()}")
        return {}
    ensure(status == 0 and not stderr.getvalue(), f"{args[0]} failed: {stderr.getvalue()}")
    return cast("Record", json.loads(stdout.getvalue()))


def _export(root: Path, name: str, data: bytes) -> Bundle:
    source, publication, c_file = (root / (name + extension) for extension in (".hf", ".json", ".c"))
    source.write_bytes(data)
    _invoke("lower-sync", source, "--output", c_file)
    _invoke("inspect-lowering", source, "--output", publication)
    return source, publication, c_file


def _diff(base: Bundle, head: Bundle, refusal: str = "") -> list[Record]:
    with patch.object(parser, "cached_build", side_effect=AssertionError("offline diff invoked the compiler")):
        report = _invoke("diff-lowering", "--base", *base, "--head", *head, refusal=refusal)
    if refusal:
        return []
    ensure(report["status"] == "checked" and report["equivalence"] == "not-assessed", str(report))
    for side, bundle in (("base", base), ("head", head)):
        binding = json.loads(bundle[1].read_bytes())["binding"]
        identity = cast("Record", report[side])
        for key in ("snapshot_sha256", "source_sha256", "lowered_c_sha256"):
            ensure(identity[key] == binding[key], f"wrong {side} {key}")
    return cast("list[Record]", report["changes"])


def _structural_changes() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        base = _export(root, "base", _SOURCE)
        moved = "// café\r\n".encode() + _SOURCE.replace(b"\n", b"\r\n")
        relocated = _export(root, "moved", moved)
        ensure(not _diff(base, relocated), "coordinates leaked into structural comparison")
        for name, replacement, element in (
            ("argument", b"Write(ref buf, 3u8)", "argument[1]"),
            ("callee", b"Assign(ref buf, 2u8)", "function"),
        ):
            call = b"Write(ref buf, 2u8)"
            updated = moved.replace(call, replacement)
            changes = _diff(base, _export(root, name, updated))
            path = cast("list[object]", changes[0]["path"])
            ensure(path[:3] == ["functions", "Update", "body"] and element in path, str(changes))
            for side, data, expected in (("base", _SOURCE, call), ("head", updated, replacement)):
                site = cast("Record", changes[0][side])
                start, end = cast("list[int]", site["source_span"])
                ensure(expected in data[start:end] and site["declaration"] == "Update", str(changes))
            if name == "callee":
                ensure(changes[1]["path"] == ["resolved_calls", 1, "callee"], str(changes))

        proof = _export(root, "proof", moved.replace(b"x == x", b"x <= x"))
        changes = _diff(base, proof)
        ensure(len(changes) == 1 and changes[0]["path"] == ["erased_proof_sites", 0, "erased_sha256"], str(changes))
        ensure(base[2].read_bytes() == proof[2].read_bytes(), "proof edit changed emitted C")
        signature = _export(root, "width", _SOURCE.replace(b"u32", b"u16"))
        changes = _diff(base, signature)
        ensure(any(row["path"] == ["executable_signatures", 3, "parameters"] for row in changes), str(changes))


def _refusals_and_assumptions() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        base = _export(root, "base", _SOURCE)
        head = _export(root, "head", _SOURCE)
        ensure(not _diff(base, head), "unchanged lowering diverged")
        for index in (0, 2):
            original = head[index].read_bytes()
            head[index].write_bytes(original + b"\n")
            _diff(base, head, "head lowering: stale-input")
            _diff(head, base, "base lowering: stale-input")
            head[index].write_bytes(original)

        exported = json.loads(head[1].read_bytes())
        head[1].write_bytes(b'{"schema":2,"schema":2}')
        _diff(base, head, "malformed-json")
        pending = exported["receipt"]["pending_external_producers"]
        pending["Q25ao"] = "changed requirement"
        head[1].write_bytes(canonical_bytes(exported))
        _diff(base, head, "tampered-snapshot")

        def rebind() -> None:
            del exported["binding"]["snapshot_sha256"]
            exported["binding"]["snapshot_sha256"] = json_digest(exported)
            head[1].write_bytes(canonical_bytes(exported))

        rebind()
        _diff(base, head, "disagrees with receipt")
        exported["lowering"]["pending_external_producers"] = pending
        exported["lowering"]["pending_external_producers_sha256"] = json_digest(pending)
        rebind()
        changes = _diff(base, head)
        ensure(len(changes) == 1 and changes[0]["path"] == ["pending_external_producers", "Q25ao"], str(changes))
        helper = head[2].read_bytes().replace(b"s.live_count = 0UL;", b"s.live_count = 1UL;", 1)
        head[2].write_bytes(helper)
        for section in (exported, exported["binding"], exported["receipt"]):
            section["lowered_c_sha256"] = sha256_bytes(helper)
        rebind()
        changes = _diff(base, head)
        path = cast("list[object]", changes[0]["path"])
        ensure(path[0] == "declarations" and "function_definition" in path, str(changes))
        ensure(cast("Record", changes[0]["head"])["source_span"] is None, "invented a source for a C helper")
        exported["binding"]["producer"]["version"] = "0" * 64
        rebind()
        _diff(base, head, "same producer")
        other = _export(root, "other", _SOURCE.replace(b"module Change;", b"module Other;"))
        _diff(base, other, "same module")


def cases() -> list[Case]:
    return [
        Case("retained-lowering-diff-operations-and-erasure", _structural_changes, lane="toolchain"),
        Case("retained-lowering-diff-assumptions-and-refusals", _refusals_and_assumptions, lane="toolchain"),
    ]
