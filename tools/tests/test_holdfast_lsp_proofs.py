# SPDX-License-Identifier: Apache-2.0
"""Check source-bound mathematical proof observations through the LSP entry point."""

import subprocess
from io import BytesIO
from typing import cast

from tests.harness import Case, ensure
from tests.lsp_wire import frame, read_replies, server_command
from tests.test_holdfast_lsp_projection import _notice, _request
from toolchain.hashing import sha256_bytes
from toolchain.lsp import Server

_URI = "untitled:proof.hf"
_DOCUMENT = {"uri": _URI}
_OPEN = ("module Open;\r\npublic Nat Bound(Nat n) { if (n == 4) {\r\n"
         "    /* \U0001f680 */ assert n == 4 by ?bound;\r\n} return n; }\r\n")


def _hover(identity: int, character: int) -> dict[str, object]:
    return _request("textDocument/hover", {"textDocument": _DOCUMENT,
                                            "position": {"line": 2, "character": character}}, identity)


def _change(version: int, source: str) -> dict[str, object]:
    return _notice("textDocument/didChange", {"textDocument": {**_DOCUMENT, "version": version},
                                             "contentChanges": [{"text": source}]})


def _proof_overlay() -> None:
    changed = _OPEN.replace("4", "5")
    repaired = changed.replace(" by ?bound", "")
    weakened = repaired.replace("if (n == 5)", "if (n == 6)")
    calculation = ("module Steps;\r\npublic Nat Bound(Nat n) { proof { calc { n;\r\n"
                   "    /* \U0001f680 */ == n; < n + 1; } } return n; }\r\n")
    messages = [
        _request("initialize"), _notice("initialized"),
        _notice("textDocument/didOpen", {"textDocument": {**_DOCUMENT, "version": 1,
                                                       "languageId": "holdfast", "text": _OPEN}}),
        _hover(2, 32), _change(2, changed), _hover(3, 32),
        _change(3, repaired), _hover(4, 14), _hover(5, 29), _hover(6, 7),
        _change(4, weakened), _hover(7, 14),
        _change(5, calculation), _hover(8, 19), _hover(9, 20),
        _change(6, calculation.replace("== n", "== 0")), _hover(10, 14),
        _notice("textDocument/didClose", {"textDocument": _DOCUMENT}), _hover(11, 14),
        _request("shutdown", identity=12), _notice("exit"),
    ]
    process = subprocess.run([*server_command(), "--proof-hover"], input=b"".join(map(frame, messages)),
                             capture_output=True, timeout=180, check=False)
    ensure(process.returncode == 0 and not process.stderr, f"proof hover server failed: {process.stderr!r}")
    replies = {reply["id"]: reply for reply in read_replies(BytesIO(process.stdout)) if "id" in reply}
    for identity, bound in ((2, 4), (3, 5)):
        goal = cast("dict[str, object]", replies[identity]["result"])
        ensure(goal.get("range") == {"start": {"line": 2, "character": 30},
                                     "end": {"line": 2, "character": 36}},
               f"hole hover uses the wrong UTF-16 range: {goal}")
        content = cast("dict[str, str]", goal["contents"])
        ensure(content["kind"] == "plaintext" and "?bound (unresolved)" in content["value"]
               and f"Expected Eq(Nat, n, {bound})\n" in content["value"] and "n: Nat" in content["value"],
               f"hole lost the current proposition or context: {goal}")
    checked = cast("dict[str, object]", replies[4]["result"])
    ensure(isinstance(checked, dict), f"repaired assertion returned no hover: {replies[4]}")
    contents = cast("dict[str, str]", checked["contents"])
    ensure(checked.get("range") == {"start": {"line": 2, "character": 13}, "end": {"line": 2, "character": 19}}
           and contents["value"].startswith("Assertion reconstructed by elaboration\nProposition Eq(Nat, n, 5)")
           and "Branch fact eq_nat(n, 5)" in contents["value"],
           f"a repaired assertion is missing or still pending: {checked}")
    ensure(replies[5]["result"] is None and replies[6]["result"] is None,
           "proof hover exposed a removed hole or a comment")
    pending = cast("dict[str, object]", replies[7]["result"])
    ensure(isinstance(pending, dict), f"changed guard returned no assertion hover: {replies[7]}")
    contents = cast("dict[str, str]", pending["contents"])
    ensure(contents["value"].startswith("Assertion unresolved\nExpected Eq(Nat, n, 5)\n")
           and "branch fact eq_nat(n, 6)" in contents["value"] and "6 == 5 is false" in contents["value"]
           and "n == 6 gives 6 == 6 (true)" in contents["value"], f"stale branch fact or witness: {pending}")
    for identity, start, width, status in ((8, 19, 1, "reconstructed"), (10, 13, 2, "unresolved")):
        step = cast("dict[str, object]", replies[identity]["result"])
        ensure(isinstance(step, dict) and step.get("range") == {
            "start": {"line": 2, "character": start}, "end": {"line": 2, "character": start + width},
        } and cast("dict[str, str]", step["contents"])["value"].startswith(f"Assertion {status}"),
               f"calculation hover lost its operator or status: {step}")
    ensure(replies[9]["result"] is None, "calculation hover extended beyond its operator")
    ensure(cast("dict[str, object]", replies[11]["error"])["code"] == -32602, "closed buffer retained a proof result")


def _probe_overlay() -> None:
    source = _OPEN.replace("public Nat", "public lemma Four(Nat n) requires n == 4 ensures n == 4 proof {}\r\npublic Nat")
    changed = source.replace("if (n == 4)", "if (n == 5)")

    def probe(identity: int, version: int, **options: object) -> dict[str, object]:
        return _request("holdfast/probeProof", {"textDocument": {**_DOCUMENT, "version": version},
                                                 "position": {"line": 3, "character": 30},
                                                 "candidate": "Four(n)", **options}, identity)

    def batch(identity: int, version: int) -> dict[str, object]:
        return _request("holdfast/probeProof", {"textDocument": {**_DOCUMENT, "version": version},
                                                 "position": {"line": 3, "character": 30},
                                                 "candidates": ["Four(n)", "n", "Four(n)"]}, identity)

    messages = [
        _request("initialize"), _notice("initialized"),
        _notice("textDocument/didOpen", {"textDocument": {**_DOCUMENT, "version": 1,
                                                         "languageId": "holdfast", "text": source}}),
        probe(2, 1), batch(7, 1), probe(10, 1, premises=[]),
        _change(2, changed), probe(3, 1), probe(4, 2), batch(8, 1), batch(9, 2),
        _request("textDocument/hover", {"textDocument": _DOCUMENT,
                                        "position": {"line": 3, "character": 30}}, 5),
        _request("shutdown", identity=6), _notice("exit"),
    ]
    process = subprocess.run([*server_command(), "--proof-hover"], input=b"".join(map(frame, messages)),
                             capture_output=True, timeout=180, check=False)
    ensure(process.returncode == 0 and not process.stderr, f"proof probe server failed: {process.stderr!r}")
    replies = {reply["id"]: reply for reply in read_replies(BytesIO(process.stdout)) if "id" in reply}
    first = cast("dict[str, object]", replies[2].get("result"))
    ensure(isinstance(first, dict) and first["fits"] is True and first["status"] == "unresolved",
           f"probe failed: {replies[2]}")
    restricted = cast("dict[str, object]", replies[10].get("result"))
    ensure(restricted["fits"] is False and restricted["missingPremise"] is not None
           and restricted["premiseFilter"] == [], f"unfiltered editor observation: {restricted}")
    ensure(cast("dict[str, object]", replies[3]["error"])["code"] == -32801, "accepted stale document")
    second = cast("dict[str, object]", replies[4]["result"])
    ensure(second["fits"] is False and second["version"] == 2 and first["sourceHash"] != second["sourceHash"],
           f"returned stale observation: {second}")
    ensure(cast("dict[str, object]", replies[8]["error"])["code"] == -32801, "accepted stale batch")
    for identity, cold in ((7, first), (9, second)):
        response = cast("dict[str, object]", replies[identity]["result"])
        results = cast("list[dict[str, object]]", response.pop("results"))
        ensure(len(results) == 3 and results[1]["fits"] is False
               and results[0] == results[2] and {**response, **results[0]} == cold,
               "candidate probes diverged from the corresponding versioned cold request")
    ensure("?bound (unresolved)" in str(replies[5]["result"]), "probe replaced the open hole")


def _stale_probe() -> None:
    def edit_during_probe(_request_data: dict[str, object]) -> dict[str, object]:
        server.handle(_change(2, _OPEN.replace("4", "7")))
        return {"ok": True, "sourceHash": sha256_bytes(_OPEN.encode())}

    server = Server(checker=lambda _: None, proof_compiler=edit_during_probe)
    initialized = server.handle(_request("initialize"))
    ensure("probeProofMaxCandidates" in str(initialized) and "probeProofPremises" in str(initialized),
           "proof options missing from server capabilities")
    server.handle(_notice("initialized"))
    server.handle(_notice("textDocument/didOpen", {"textDocument": {
        **_DOCUMENT, "version": 1, "languageId": "holdfast", "text": _OPEN}}))
    params = {"textDocument": {**_DOCUMENT, "version": 1}, "position": {"line": 2, "character": 30}}
    for invalid in ({"candidates": []}, {"candidate": "n", "candidates": ["n"]}, {"candidates": [False]},
                    {"candidate": "n", "premises": None}, {"candidate": "n", "premises": [False]}):
        [reply] = server.handle(_request("holdfast/probeProof", {**params, **invalid}))
        ensure(cast("dict[str, object]", reply["error"])["code"] == -32602, "invalid batch reached the producer")
    [reply] = server.handle(_request("holdfast/probeProof", {**params, "candidates": ["n"]}))
    ensure(cast("dict[str, object]", reply["error"])["code"] == -32801, "probe published after an edit")


def cases() -> list[Case]:
    return [
        Case("LSP proof batches reject mixed inputs and in-flight edits", _stale_probe),
        Case("LSP mathematical proof hover tracks exact open buffer", _proof_overlay, lane="toolchain"),
        Case("LSP mathematical proof probe is read-only and versioned", _probe_overlay, lane="toolchain"),
    ]
