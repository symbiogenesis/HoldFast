# SPDX-License-Identifier: Apache-2.0
"""Observe incremental work through the actual framed compiler worker."""

import hashlib
import json
from io import BytesIO
from types import SimpleNamespace
from unittest.mock import patch

import toolchain as pure
from tests.harness import Case, ensure
from toolchain import ast, compiler_worker, facts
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


def _prefix_work() -> None:
    edited = _SOURCE.replace(b"Add(x)", b"Add(0)")
    broken = edited.replace(b"Add(0)", b"Bad(0)")
    dependency = edited.replace(b"x + Base", b"x * Base")
    visited, results = _batch([(source, []) for source in
                               (_SOURCE, edited, broken, edited, dependency, dependency)])
    ensure(visited == ["Base", "Add", "Call", "Call", "Call", "Add", "Call"],
           f"expected exactly the changed suffix and its dependents, got {visited}")
    refusal = results[2]
    ensure(results == [None, None, refusal, None, None, None]
           and isinstance(refusal, dict) and refusal["kind"] == "name",
           "failed edit corrupted the worker or leaked a stale success")
    ensure(_batch([(edited, [])])[0] == ["Base", "Add", "Call"], "worker restart retained a revision")


def _resolver_work() -> None:
    new_doc = _SOURCE.replace(b"Original", "Revised 🚀".encode()).replace(b"\n", b"\r\n")
    new_tail = new_doc.replace(b"Add(x)", b"Add(2)")
    sources = [_SOURCE, new_doc, new_tail]
    visited, results = _batch([(source, ["--inspect-completion"]) for source in sources])
    ensure(visited == ["Base", "Add", "Call", "Call"], f"unexpected resolver work {visited}")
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


def cases() -> list[Case]:
    return [Case("diagnostics-recheck-declaration-suffix", _prefix_work),
            Case("resolver-reuses-decisions-and-rebinds-source", _resolver_work),
            Case("reused-completions-retain-budget", _completion_budget)]
