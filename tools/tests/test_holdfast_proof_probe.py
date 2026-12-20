# SPDX-License-Identifier: Apache-2.0
"""Check read-only [proof probes](../../docs/tooling/agent-proof-playbook.md#trying-a-proof-expression) through MCP."""

import io
import json
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import HoldFastError, elaborate, parser, proof_harness
from toolchain.elaborate_holes import OpenGoalsError
from toolchain.hashing import sha256_bytes
from toolchain.proof_probe import probe, validate_probe

_SOURCE = """module Probe;
public lemma Identity(Nat n) ensures n == n proof {}
public lemma Four(Nat n) requires n == 4 ensures n == 4 proof {}
public Nat Test(Nat n) {
    /* \U0001f680 */ assert n == n by ?step;
    if (n == 4) { assert n == 4 by ?step; }
    return n;
}
"""
_ROOT = TOOLS.parent


def _probe() -> None:
    data = _SOURCE.encode("utf-8")
    offset = data.index(b"?step")
    arguments = {"source": _SOURCE, "offset": offset, "candidate": "Identity(n)"}
    inputs = (arguments, {**arguments, "candidate": "n"}, {**arguments, "offset": offset + 1})
    requests = [
        {"jsonrpc": "2.0", "id": number, "method": "tools/call",
         "params": {"name": "probe_proof", "arguments": params}}
        for number, params in enumerate(inputs, 1)
    ]
    output = io.StringIO()
    stream = io.StringIO("".join(json.dumps(request) + "\n" for request in requests))
    code = proof_harness.serve_mcp_stdio(stream, output, root=_ROOT)
    reply, nonproof, invalid = [json.loads(line) for line in output.getvalue().splitlines()]
    ensure(code == 0 and reply["result"]["isError"] is False, f"probe protocol failed: {reply}")
    ensure(nonproof["result"]["isError"] is False and nonproof["result"]["structuredContent"]["fits"] is False,
           f"mismatch should be an ordinary observation: {nonproof}")
    ensure(invalid["result"]["isError"] is True and invalid["result"]["structuredContent"]["ok"] is False,
           f"invalid hole offset must signal a tool error: {invalid}")
    first = cast("dict[str, object]", reply["result"]["structuredContent"])
    ensure(first["sourceHash"] == sha256_bytes(data) and first.get("ok") is True, f"wrong probe source: {first}")
    ensure(first["status"] == "unresolved" and first["kernelReplayed"] is False
           and first["offset"] == offset and first["hole"] == "?step", f"invalid observation: {first}")
    with raises(ValueError):
        validate_probe(first, {**arguments, "candidate": "Identity(0)"})
    ensure(first.get("fits") is True and first["expected"] == first["inferred"] == "Eq(Nat, n, n)",
           f"expected a direct proof: {first}")
    with parser.cached_build(_ROOT) as compiled:
        executable = compiled.executable
        mismatch = probe(data, offset, "n", executable)
        ensure(mismatch["fits"] is False and mismatch["inferred"] == "Nat", f"expected a mismatch: {mismatch}")
        second_offset = data.rindex(b"?step")
        second = probe(data, second_offset, "Four(n)", executable)
        ensure(second["fits"] is True and second["expected"] == "Eq(Nat, n, 4)"
               and "branch fact eq_nat(n, 4)" in str(second["context"]), f"wrong branch context: {second}")
        changed = probe(data.replace(b"if (n == 4)", b"if (n == 5)"), second_offset, "Four(n)", executable)
        ensure(changed["fits"] is False and changed["missingPremise"] is not None,
               f"missing precondition omitted: {changed}")
        mismatch = probe(data.replace(b"assert n == 4", b"assert n == 5"), second_offset, "Four(n)", executable)
        ensure(mismatch["fits"] is False and mismatch["missingPremise"] is None,
               f"a proved premise was reported as missing: {mismatch}")
        for candidate in ("?another", "Identity(n); assert true by Identity(n)", "Identity(", "x" * 4097):
            with raises(HoldFastError):
                probe(data, offset, candidate, executable)
        with raises(HoldFastError):
            probe(data, offset + 1, "Identity(n)", executable)
        for source in (b"module M; lemma Id(Nat n) ensures n == n proof by ?step;",
                       b"module M; lemma Id(Nat n) ensures n == n proof { calc { n; == n by ?step; } }"):
            tested = probe(source, source.index(b"?step"), "n", executable)
            ensure(tested["inferred"] == "Nat" and tested["fits"] is False, f"wrong site: {tested}")
        tree = parser.parse_source(compiled, data, surface=True)
        with raises(OpenGoalsError) as open_goals:
            elaborate.elaborate(data, tree)
        ensure([goal.expected for goal in open_goals.exception.goals] == ["Eq(Nat, n, n)", "Eq(Nat, n, 4)"],
               "batch checker lost one of the original holes")


def cases() -> list[Case]:
    return [Case("MCP probes exact proof occurrences without accepting open goals", _probe, lane="toolchain")]
