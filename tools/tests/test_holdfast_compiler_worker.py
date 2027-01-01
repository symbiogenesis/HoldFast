# SPDX-License-Identifier: Apache-2.0
"""Observe incremental work through the actual framed compiler worker."""

import hashlib
import json
from io import BytesIO
from types import SimpleNamespace
from unittest.mock import Mock, patch

import toolchain as pure
from tests.harness import Case, ensure, raises
from toolchain import ast, compiler_worker, facts
from toolchain._isolated_worker import read_exact
from toolchain.pure_session import PureSession

_SOURCE = b"""module Session;
/// Original
public const Nat Base = 1;
public Nat Add(Nat x) => x + Base;
public Nat Call(Nat x) => Add(x);
"""


def _batch(requests: list[tuple[bytes, list[str]]]) -> tuple[list[str], list[object]]:
    frames = BytesIO(b"".join(f"{len(source)} {json.dumps(args)}\n".encode() + source
                              for source, args in requests))
    output = BytesIO()
    visited: list[str] = []
    check = pure._Elaborator.declaration

    def observe(checker: pure._Elaborator, declaration: ast.Function | ast.Constant) -> str:
        visited.append(declaration.name.text)
        return check(checker, declaration)

    with (patch.object(compiler_worker.sys, "stdin", SimpleNamespace(buffer=frames)),
          patch.object(compiler_worker.sys, "stdout", SimpleNamespace(buffer=output)),
          patch.object(pure, "parse_module", wraps=pure.parse_module) as parser,
          patch.object(pure._Elaborator, "declaration", observe)):
        ensure(compiler_worker.serve_batch() == 0, "batch stopped early")
        ensure([call.args[0] for call in parser.call_args_list] == [source for source, _ in requests],
               "reuse skipped a checked parse or parsed stale bytes")
    output.seek(0)
    results: list[object] = []
    for source, args in requests:
        code, size = map(int, output.readline().split())
        ensure(code == 0, "compiler query failed")
        result = json.loads(output.read(size))
        ensure(result["source_sha256"] == hashlib.sha256(source).hexdigest(), "incorrect worker binding")
        results.append(result if args else result["diagnostic"])
    ensure(not output.read(), "unexpected worker reply")
    return visited, results


def _payload_boundaries() -> None:
    stream = Mock()
    stream.read.side_effect = [b"ab", b"c", b"de", b"f", b"", b"gh"]
    ensure(read_exact(stream, 0) == b"", "empty payload consumed a read")
    ensure(read_exact(stream, 3) == b"abc", "fragmented payload lost bytes")
    ensure(read_exact(stream, 2) == b"de", "adjacent payload lost bytes")
    ensure(read_exact(stream, 2) is None, "accepted a truncated payload")
    ensure(read_exact(stream, 1) is None, "accepted a read past the payload boundary")


def _diagnostic_work() -> None:
    edited = _SOURCE.replace(b"Add(x)", b"Add(0)")
    broken = edited.replace(b"Add(0)", b"Bad(0)")
    dependency = edited.replace(b"x + Base", b"x * Base")
    visited, results = _batch([(source, []) for source in
                               (_SOURCE, edited, broken, edited, dependency, dependency)])
    ensure(visited == ["Base", "Add", "Call", "Call", "Call", "Add"],
           f"body-only edit invalidated a runtime caller or lost a check: {visited}")
    refusal = results[2]
    ensure(results == [None, None, refusal, None, None, None]
           and isinstance(refusal, dict) and refusal["kind"] == "name",
           "failed edit corrupted the worker or leaked a stale success")
    ensure(_batch([(edited, [])])[0] == ["Base", "Add", "Call"], "worker restart retained a revision")


def _static_reads() -> None:
    source = _SOURCE + b"""public const Nat Result = Call(1);
public Nat Divide(Nat x) => x / Result;
public Nat Independent() => 7;
"""
    # Add(1) still returns 2. Re-evaluate Result, then stop at its unchanged value.
    same = source.replace(b"x + Base", b"x * 2")
    changed = same.replace(b"x * 2", b"x * 3")
    broken = changed.replace(b"x * 3", b"x * 0")
    visited, results = _batch([(current, []) for current in (source, same, changed, broken, changed)])
    ensure(visited == ["Base", "Add", "Call", "Result", "Divide", "Independent",
                       "Add", "Result", "Add", "Result", "Divide", "Add", "Result", "Divide"],
           f"unexpected transitive work or failure recovery: {visited}")
    refusal = results[3]
    ensure(isinstance(refusal, dict) and refusal["kind"] == "type" and refusal["line"] == 7
           and results == [None, None, None, refusal, None], "stale divisor proof or worker state")


def _source_order() -> None:
    inserted = _SOURCE.replace(b"public Nat Add", b"public Nat Extra() => 0;\npublic Nat Add")
    forward = _SOURCE.replace(b"public Nat Add(Nat x) => x + Base;\n", b"") + b"public Nat Add(Nat x) => x + Base;"
    visited, results = _batch([(source, []) for source in (_SOURCE, inserted, forward, _SOURCE)])
    ensure(visited == ["Base", "Add", "Call", "Extra", "Call"],
           f"unexpected work after insert, forward reference and repair: {visited}")
    refusal = results[2]
    ensure(isinstance(refusal, dict) and refusal["kind"] == "name" and refusal["line"] == 4,
           "a later declaration supplied an earlier call")


def _resolver_work() -> None:
    new_doc = _SOURCE.replace(b"Original", "Revised 🚀".encode()).replace(b"\n", b"\r\n")
    new_tail = new_doc.replace(b"Add(x)", b"Add(2)")
    moved = new_tail.replace(b"public Nat Add", b"\npublic Nat Add").replace(b"Add(2)", b"Add(  2  )")
    body = moved.replace(b"x + Base", b"x * Base")
    sources = [_SOURCE, new_doc, new_tail, moved, body]
    visited, results = _batch([(source, ["--inspect-completion"]) for source in sources])
    ensure(visited == ["Base", "Add", "Call", "Call", "Add"], f"unexpected resolver work {visited}")
    for source, result in zip(sources, results, strict=True):
        expected = pure.inspect_source(source, completion_options=True)
        expected["source_sha256"] = hashlib.sha256(source).hexdigest()
        ensure(result == expected, "stale documentation, coordinates, completions or source identity")


def _completion_budget() -> None:
    prefix = b"module M; public Nat F(Nat x) { const Nat N = 0; return N; }"
    extra = prefix + b" public Nat G(Nat y) => y;"
    session = PureSession()
    with patch.object(facts, "MAX_COMPLETION_OPTIONS", 2):
        session.inspect(prefix, completion_options=True)
        for inspect in (pure.inspect_source, session.inspect):
            try:
                inspect(extra, completion_options=True)
            except pure.HoldFastError as error:
                ensure(error.kind == "inspection-limit", "unexpected completion refusal")
            else:
                raise AssertionError("static narrowing refunded the prefix's charged completion options")


def _resolver_budget_after_edit() -> None:
    source = b"module M;\npublic Nat A(Nat x) => x;\npublic Nat B(Nat y) => y;"
    more = source.replace(b"=> x;", b"=> x + x;")
    for limit, maximum in (("MAX_OCCURRENCES", 6), ("MAX_COMPLETION_OPTIONS", 2)):
        with patch.object(facts, limit, maximum):
            session = PureSession()
            session.inspect(source, completion_options=True)
            for inspect in (pure.inspect_source, session.inspect):
                with raises(pure.HoldFastError, msg=f"reuse bypassed {limit} after an earlier edit") as raised:
                    inspect(more, completion_options=True)
                error = raised.exception
                ensure(error.kind == "inspection-limit" and error.line == 3 and error.column == 24,
                       f"wrong refusal site for {limit}: {error.line}, {error.column}")


def cases() -> list[Case]:
    return [Case("fragmented-worker-payload-boundaries", _payload_boundaries),
            Case("diagnostics-recheck-changed-declarations", _diagnostic_work),
            Case("static-body-and-value-dependencies", _static_reads),
            Case("reordered-declarations-still-require-earlier-bindings", _source_order),
            Case("resolver-reuses-decisions-and-rebinds-source", _resolver_work),
            Case("reused-completions-retain-budget", _completion_budget),
            Case("recheck-cached-sites-at-resolver-limits", _resolver_budget_after_edit)]
