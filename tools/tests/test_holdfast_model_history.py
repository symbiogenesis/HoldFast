# SPDX-License-Identifier: Apache-2.0
"""Compare overlapping histories with permutation enumeration and a SQLite append provider."""

import json
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from itertools import count, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Event
from typing import cast
from unittest.mock import patch

from tests.fixtures.hosted_recovery import Committed, Indeterminate, Interruption, open_provider
from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_elaborate import _binary, _boolean, _natural, _variable
from tests.test_holdfast_hosted_recovery import _effects
from tests.test_holdfast_model_check import _invoke, _swap
from toolchain import model_check, model_history
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes
from toolchain.parser import Json


def _history(source: bytes, calls: object, machine: str = "Demo") -> bytes:
    return canonical_bytes({"machine": machine, "source_sha256": sha256_bytes(source), "calls": calls})


def _orders() -> None:
    source, parsed = _swap(_boolean(True))
    # Compare all subsets and permutations independently of the checker's predecessor masks.
    for clients, ends in ((("a", "b", "a"), (4, 4, 4)), (("a", "b", "c"), (1, 3, 4))):
        for actions, replies in product(product(("Swap", "Idle"), repeat=3), product((None, 1, 2), repeat=3)):
            calls = [
                {"client": clients[i], "start": i, "end": ends[i], "action": actions[i],
                 "result": None if replies[i] is None else {"left": replies[i]}}
                for i in range(3)
            ]
            legal = set()
            for length in range(4):
                for order in permutations(range(3), length):
                    if any(reply is not None and i not in order for i, reply in enumerate(replies)):
                        continue
                    if any(ends[j] <= i or (clients[i] == clients[j] and j < i)
                           for k, i in enumerate(order) for j in order[k + 1:]):
                        continue
                    left = 1
                    for i in order:
                        if actions[i] == "Swap":
                            if left != 1:
                                break
                            left = 2
                        if replies[i] is not None and replies[i] != left:
                            break
                    else:
                        legal.add(order)
            raw = _history(source, calls)
            result = model_history.linearize(source, parsed, "Demo", raw)
            ensure(result["history_sha256"] == sha256_bytes(raw), "detached recording")
            if legal:
                witness = tuple(cast("Sequence[int]", result["order"]))
                ensure(result["status"] == "history-checked" and witness in legal
                       and result["omitted"] == sorted(set(range(3)) - set(witness)),
                       f"bad witness among {legal}: {result}")
            else:
                ensure(result["status"] == "mismatch" and bool(result["example_conflict"]),
                       f"impossible history passed: {calls} {result}")


def _controls() -> None:
    source, tree = _swap(_binary("==", _variable("left"), _natural(1)))
    call = {"client": "writer", "action": "Swap", "start": 0, "end": 1, "result": {"left": 2}}
    raw = _history(source, [call])
    failed = model_history.linearize(source, tree, "Demo", raw)
    ensure(failed["status"] == "mismatch" and cast("dict[str, Json]", failed["example_conflict"])["invariant"] == "Safe",
           "a matching observation concealed a failed invariant")
    for bad in ([], [call, call], [{**call, "result": {}}], [{**call, "end": None}],
                [{**call, "end": 0}], [{**call, "start": False}], [{**call, "action": "Mystery"}],
                [{**call, "extra": 1}], [{**call, "result": {"left": True}}],
                [{**call, "result": {"kept": 1}}], [{**call, "result": {"left": 256}}],
                [{**call, "result": {"unknown": 0}}]):
        with raises(ValueError, msg=f"malformed calls accepted: {bad}"):
            model_history.linearize(source, tree, "Demo", _history(source, bad))
    with raises(ValueError):
        model_history.linearize(source + b" ", tree, "Demo", raw)
    with raises(ValueError):
        model_history.linearize(source, tree, "Other", raw)
    for owner, name, limit, reason in (
        (model_check, "MAX_WORK", 0, "work-limit"),
        (model_check, "MAX_WORK", 4, "work-limit"),
        (model_history, "MAX_CALLS", 0, "call-limit"),
        (model_history, "MAX_CONFIGURATIONS", 0, "configuration-limit"),
    ):
        with patch.object(owner, name, limit):
            report = model_history.linearize(source, tree, "Demo", raw)
            ensure(report["status"] == "incomplete" and report["reason"] == reason
                   and "order" not in report and "example_conflict" not in report, str(report))

    source, tree = _swap(_boolean(True))
    calls = [{**call, "end": None, "result": None},
             {**call, "client": "reader", "action": "Idle", "start": 1, "end": 2}]
    raw = _history(source, calls)
    ensure(model_history.linearize(source, tree, "Demo", raw)["order"] == [0, 1],
           "a pending operation could not take effect")
    with patch.object(model_check, "MAX_TRACE_BYTES", len(raw)):
        report = model_history.linearize(source, tree, "Demo", raw)
        ensure(report["status"] == "incomplete" and report["reason"] == "trace-limit", str(report))


def _sqlite() -> None:
    model = TOOLS / "tests/fixtures/append_history.hf"
    with TemporaryDirectory() as temporary:
        db = Path(temporary) / "events.db"
        path = Path(temporary) / "calls.json"
        ticks = count()
        started, resume = Event(), Event()
        with open_provider(db) as initial:
            ensure(initial.append("first", b"one") == Committed(1), "wrong confirmed prefix")

        def append() -> dict[str, object]:
            with open_provider(db) as writer:
                start = next(ticks)
                started.set()
                ensure(resume.wait(10), "append did not resume")
                lost = writer.append("second", b"two", Interruption.AFTER_COMMIT)
                ensure(lost == Indeterminate("second"), "expected a lost reply")
                return {"client": "writer", "start": start, "end": next(ticks), "action": "Append", "result": None}

        def recover() -> dict[str, object]:
            with open_provider(db) as reader:
                start = next(ticks)
                value = reader.recover("second", b"two")
                if value is not None and not isinstance(value, Committed):
                    raise AssertionError("unexpected conflicting key")
                return {"client": "reader", "start": start, "end": next(ticks), "action": "Recover",
                        "result": {"reply": value.event if value else 0}}

        with ThreadPoolExecutor(max_workers=1) as pool:
            pending = pool.submit(append)
            try:
                ensure(started.wait(10), "append did not start")
                first = recover()
            finally:
                resume.set()
            calls = [pending.result(timeout=10), first, recover()]
        with open_provider(db) as provider:
            start = next(ticks)
            replay = provider.append("second", b"two")
            if not isinstance(replay, Committed):
                raise TypeError("retry lost the committed result")
            calls.append({"client": "writer", "start": start, "end": next(ticks), "action": "Append",
                          "result": {"reply": replay.event, "count": len(_effects(db))}})

        def run() -> tuple[int, dict[str, object]]:
            path.write_bytes(_history(model.read_bytes(), calls, "AppendHistory"))
            code, output, err = _invoke(model, "AppendHistory", "--history", str(path))
            ensure(not err, err)
            return code, cast("dict[str, object]", json.loads(output))

        code, result = run()
        ensure(code == 0 and result["order"] == [1, 0, 2, 3] and result["omitted"] == [],
               f"recovery failed to resolve the overlapping append: {result}")
        path.write_bytes(canonical_bytes(result["recording"]))
        ensure(_invoke(model, "AppendHistory", "--trace", str(path))[0] == 0, "could not replay witness")
        with patch.object(model_history, "MAX_CONFIGURATIONS", 1):
            ensure(run()[0] == 2, "configuration exhaustion did not stop the CLI")
        calls[-1]["result"] = {"reply": 3, "count": 3}
        code, result = run()
        ensure(code == 1 and result["reason"] == "no-linearization", "duplicate effect escaped detection")


def cases() -> list[Case]:
    return [
        Case("overlapping histories agree with exhaustive permutations and subsets", _orders),
        Case("indeterminate calls, malformed observations and search limits", _controls),
        Case("overlapping SQLite append, lost reply, recovery and retry", _sqlite, lane="toolchain"),
    ]
