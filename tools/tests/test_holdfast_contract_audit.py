# SPDX-License-Identifier: Apache-2.0
"""Refusal controls for the read-only standalone mathematical contract audit."""

import json
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import contract_audit, elaborate, obligations, parser, rocq_cache
from toolchain.cli import holdfast
from toolchain.commands import BY_NAME
from toolchain.hashing import sha256_bytes
from toolchain.source_file import read_source

_ORIGINAL = b"""module Audit;
public Nat Identity(Nat n)
    requires n >= 1
    ensures result == n
{
    foreach (let i in 0..n)
        invariant i <= n
        decreases n - i
    {}
    return n;
}
private lemma Equal(Nat n)
    ensures n == n
    proof { assert n == n; }
"""


def _invoke(path: Path, *arguments: str) -> tuple[int, str, str]:
    with redirect_stdout(out := StringIO()), redirect_stderr(err := StringIO()):
        code = holdfast.main(["audit", str(path), *arguments])
    return code, out.getvalue(), err.getvalue()


def _refuse(path: Path, source: bytes, reason: str, *arguments: str) -> None:
    path.write_bytes(source)
    code, out, err = _invoke(path, *arguments)
    ensure(code == 1 and not out and reason in err, f"expected {reason!r}, got {code}, {out}, {err}")
    ensure(path.read_bytes() == source, "audit modified a rejected source")


def _dispatch_and_ledger() -> None:
    compiler = BY_NAME["holdfast"]
    ensure(compiler.guest_only(["audit", "source.hf"]) and not compiler.guest_only(["check", "audit"]),
           "audit requires native tools, a file named audit must retain ordinary host dispatch")
    ledger = obligations.build_ledger("Audit", receipts=[("retained", {
        "items": [{"id": "Audit::Law", "tier": "proven"}],
    })])
    with TemporaryDirectory() as directory:
        path = Path(directory) / "retained.json"
        path.write_text(json.dumps(ledger), encoding="utf-8")
        ensure(contract_audit._read_ratchet(read_source(path)) == ledger, "failed to load obligations baseline")
        for invalid in [
            {**ledger, "items": cast("list[object]", ledger["items"]) * 2},
            {**ledger, "summary": {"unproven": 99}},
            {"schema": contract_audit.SCHEMA, "accepted": False, "ledger": ledger},
        ]:
            path.write_text(json.dumps(invalid), encoding="utf-8")
            with raises(ValueError, msg="accepted a malformed obligations baseline"):
                contract_audit._read_ratchet(read_source(path))


def _read_only_repair() -> None:
    repaired = (_ORIGINAL.replace(b"invariant i <= n", b"invariant i <= n\n        invariant n >= 1")
                .replace(b"return n;", b"let copy = n; return copy;")
                .replace(b"assert n == n;", b"assert n == n; assert n == n;")
                + b"public lemma Added(Nat x) ensures x == x proof { assert x == x; }\n")
    with TemporaryDirectory() as directory:
        root = Path(directory)
        old, new, retained = root / "old.hf", root / "new.hf", root / "audit.json"
        old.write_bytes(_ORIGINAL)
        code, out, err = _invoke(old)
        ensure(code == 0 and not err, f"initial audit failed: {err}")
        first = json.loads(out)
        ensure(first["ratchet"] == "initialized" and first["ledger"]["summary"]["tiers"]["proven"] == 2,
               f"unexpected initial ledger: {first}")
        retained.write_text(out, encoding="utf-8")
        new.write_bytes(repaired)
        code, result, err = _invoke(new, "--freeze-contracts", str(old), "--ratchet", str(retained))
        ensure(code == 0 and not err, f"a valid implementation or proof repair was refused: {err}")
        report = json.loads(result)
        ensure(report["accepted"] and report["ratchet"] == "passed" and report["kernel_replayed"]
               and report["source_sha256"] == sha256_bytes(repaired)
               and report["baselines"] == {"freeze_contracts": sha256_bytes(_ORIGINAL),
                                           "ratchet": sha256_bytes(retained.read_bytes())}
               and report["ledger"]["summary"]["tiers"]["proven"] == 3
               and report["solver_trusted"] == report["axioms"] == [] and report["open_holes"] == 0,
               f"unbound or incomplete audit: {report}")
        ensure(old.read_bytes() == _ORIGINAL and new.read_bytes() == repaired
               and retained.read_text(encoding="utf-8") == out and set(root.iterdir()) == {old, new, retained},
               "audit modified its inputs or wrote a sidecar")
        _refuse(new, _ORIGINAL.replace(b"ensures result == n", b""), "tier_regression", "--ratchet", str(retained))
        _refuse(new, _ORIGINAL.split(b"private lemma")[0], "missing_item", "--freeze-contracts", str(old))
        _refuse(new, _ORIGINAL + b"private Nat Extra(Nat n) => n;", "unproven_growth", "--freeze-contracts", str(old))


def _frozen_contracts() -> None:
    with TemporaryDirectory() as directory:
        old, new = Path(directory) / "old.hf", Path(directory) / "new.hf"
        for original, before, after, target in [
            (_ORIGINAL, b"n >= 1", b"n >= 2", "Identity"),
            (_ORIGINAL, b"result == n", b"result >= 0", "Identity"),
            (_ORIGINAL, b"public Nat", b"private Nat", "Identity removed"),
            (b"module A; public Nat Read(Nat n) ~> ReadOnly => n;", b"~> ReadOnly", b"~> ReadOnly, Write", "Read"),
            (b"module A; private effect Quiet = calls(Print); public Nat Read(Nat n) ~> Quiet => n;",
             b"calls(Print)", b"calls(Write)", "specification helper Quiet"),
            (b"module A; public Unit Close(ref Span<byte> s) restores s.CanRead {}", b"CanRead", b"CanWrite", "Close"),
            (b"module A; public record Handle(bool Open) invariant Open;", b"invariant Open", b"invariant true", "Handle"),
            (b"module A; const Nat Limit = 5; definition bool Allowed(Nat x) => x >= Limit; "
             b"public Nat Value(Nat n) requires Allowed(n) => n;", b"Limit = 5", b"Limit = 8", "specification helper Limit"),
        ]:
            old.write_bytes(original)
            _refuse(new, original.replace(before, after), f"frozen contract changed: {target}",
                    "--freeze-contracts", str(old))
            ensure(old.read_bytes() == original, "audit changed the frozen baseline")


def _method_and_lemma_repairs() -> None:
    original = b"""module Methods;
public record Visible(Nat Value) {
    public Nat Copy(Nat n) ensures result == n => n;
}
private record Hidden(Nat Value) ~> none {
    public Nat Copy(Nat x) ensures result == x => x;
}
private lemma Equal(Nat n) ensures n == n proof { assert n == n; }
"""
    edited = original.replace(b"=> n;", b"{ let copy = n; return copy; }")
    lemma = original.replace(b"assert n == n;", b"assert n == n; assert n == n;")
    with TemporaryDirectory() as directory:
        old, new = Path(directory) / "old.hf", Path(directory) / "new.hf"
        old.write_bytes(original)
        for candidate in (edited, lemma):
            new.write_bytes(candidate)
            code, out, err = _invoke(new, "--freeze-contracts", str(old))
            ensure(code == 0 and not err, f"method or lemma repair refused: {err}")
            tiers = {item["id"]: item["tier"] for item in json.loads(out)["ledger"]["items"]}
            ensure(tiers == dict.fromkeys(("Methods::Visible.Copy", "Methods::Hidden.Copy", "Methods::Equal"), "proven"),
                   f"method exports were not audited separately: {tiers}")
        for before, after in [(b"result == x", b"result >= 0"), (b"~> none", b"~> reads(this)")]:
            _refuse(new, original.replace(before, after), "frozen contract changed: Hidden",
                    "--freeze-contracts", str(old))
        _refuse(new, original.replace(b"ensures result == x", b"requires x > 2 requires x <= 2"),
                "HOLDFAST116: public caller domain is empty for 'Hidden.Copy'")


def _trust_boundary() -> None:
    closed = b"module A; public Nat Id(Nat n) ensures result == n => n;"
    private = b"private Nat Impossible(Nat n) requires n < 4 requires n >= 4 => n;"
    with TemporaryDirectory() as directory:
        path = Path(directory) / "demo.hf"
        _refuse(path, closed.replace(b"=> n;", b"=> ?missing;"), "?missing")
        _refuse(path, closed + private.replace(b"private", b"public"), "HOLDFAST116")
        _refuse(path, b"module A; public u32 Sum(u32 a, u32 b) requires a <= 10u32 requires b <= 10u32 "
                b"ensures result <= 20u32 => a + b;", "solver-trust")
        path.write_bytes(closed + private)
        code, out, err = _invoke(path)
        ensure(code == 0 and not err and json.loads(out)["accepted"], f"private vacuity escaped into public gate: {err}")
        with parser.cached_build(TOOLS.parent) as compiled:
            parsed = parser.parse_source(compiled, closed, surface=True)
        checked, resolved = elaborate._checked_elaboration(closed, parsed)
        injected = replace(checked, gallina=checked.gallina + "\nAxiom hidden : False.\n")
        with patch.object(elaborate, "_checked_elaboration", return_value=(injected, resolved)):
            _refuse(path, closed, "unledgered")
        dropped = replace(checked, gallina=checked.gallina.replace("_Id_ensures_0", "_Other_ensures_0"))
        with patch.object(elaborate, "_checked_elaboration", return_value=(dropped, resolved)):
            _refuse(path, closed, "missing declaration or proof exports for Id")
        with patch.object(rocq_cache, "replay_gallina", side_effect=AssertionError("kernel refused")):
            _refuse(path, closed, "kernel refused")
        with patch.object(rocq_cache, "replay_gallina", side_effect=lambda *_a, **_kw: path.write_bytes(closed + b" ")):
            code, out, err = _invoke(path)
            ensure(code == 1 and not out and "source changed" in err, "audit published after input changed")


def _statement_view() -> None:
    source = b"""module Review;
private definition Nat Helper(Nat n) => n;
private definition Nat Via(Nat n) => Helper(n);
private lemma Fact(Nat n) ensures n == n proof {}
public theorem Agree(Nat n) ensures Via(n) == Via(n) proof {}
"""
    with TemporaryDirectory() as directory:
        path = Path(directory) / "review.hf"

        def review(data: bytes) -> dict[str, object]:
            path.write_bytes(data)
            code, out, err = _invoke(path, "--show", "Agree")
            ensure(code == 0 and not err, f"review failed: {err}")
            return cast("dict[str, object]", json.loads(out)["statement_review"])

        view = review(source)
        rows = cast("dict[str, dict[str, object]]", view["declarations"])
        subjects = {row.get("subject") for row in rows.values()}
        ensure(subjects == {"Review.Agree", "Review.Helper", "Review.Via"}, f"wrong dependencies: {view}")
        root, = cast("list[str]", view["roots"])
        guarantee, = cast("list[dict[str, object]]", view["clauses"])
        ensure(guarantee["target"] == root and guarantee["role"] == "ensures", "unbound theorem guarantee")
        ensure("definition" not in rows[root] and "_Via" in str(rows[root]["type"]), "missing statement boundary")
        rewritten = review(source.replace(b"== Via(n) proof {}", b"== Via(n) proof { assert Via(n) == Via(n); }"))
        ensure(rewritten == view, "proof-only edit changed the checked statement")
        changed = review(source.replace(b"=> n;", b"=> 0;"))
        ensure(changed["statement_sha256"] != view["statement_sha256"], "lost transitive helper change")
        _refuse(path, source, "expected one public", "--show", "Fact")
        _refuse(path, source, "expected one public", "--show", "Unknown")
        with parser.cached_build(TOOLS.parent) as compiled:
            tree = parser.parse_source(compiled, source, surface=True)
        checked, resolved = elaborate._checked_elaboration(source, tree)
        symbols = {value: key for key, value in resolved.callable_source_names.items()}
        hidden = checked.gallina.replace(f"@{symbols['Helper']} ", f"@{symbols['Fact']} ")
        with patch.object(elaborate, "_checked_elaboration", return_value=(replace(checked, gallina=hidden), resolved)):
            _refuse(path, source, "depends on private proof Review.Fact")


def cases() -> list[Case]:
    return [
        Case("audit dispatch and retained obligations baseline validation", _dispatch_and_ledger),
        Case("review resolved statement definitions and refuse private proof dependencies",
             _statement_view, lane="toolchain"),
        Case("audit kernel replay, read-only repairs and per-declaration ratchet", _read_only_repair, lane="toolchain"),
        Case("freeze public clauses and transitive helper meanings", _frozen_contracts, lane="toolchain"),
        Case("audit separates method and private lemma repairs from contract revisions",
             _method_and_lemma_repairs, lane="toolchain"),
        Case("audit denies holes, public vacuity, assumptions and stale inputs", _trust_boundary, lane="toolchain"),
    ]
