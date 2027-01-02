# SPDX-License-Identifier: Apache-2.0
"""Bounded [event contracts](../../docs/assurance/arena-lifetimes.md) and independent replay."""

import io
import json
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import arena_lifetimes as contracts
from toolchain.commands import BY_NAME
from toolchain.hashing import sha256_bytes

_EXAMPLE = TOOLS.parent / "examples/memory/ArenaLifetimes.hf"


def _traces() -> None:
    ensure(BY_NAME["arena-lifetimes"].guest_only([]), "proof replay requires the guest")
    paths = ((0, 0, 1, 0, 0, 0), (0, 2, 3, 0, 4, 0))
    actual = contracts._lifetime(lambda p, t: paths[p][t], 2, 6)
    ensure(actual == (1, 5), "cancellation covers even the idle tick preceding release")
    for trace in ((0,), (2,), (3,), (4,), (2, 3), (2, 2), (2, 3, 3), (2, 1), (2, 3, 1), (5,)):
        with raises(ValueError, msg=f"accepted malformed trace {trace}"):
            contracts._lifetime(lambda _p, t, trace=trace: trace[t], 1, len(trace))


def _example() -> None:
    output = io.StringIO()
    with redirect_stdout(output):
        status = contracts.main([str(_EXAMPLE)])
    ensure(status == 0, "example must pass replay")
    instance = json.loads(output.getvalue())
    ensure(instance["pools"] == [{"id": "arena", "capacity": 12}], "capacity drift")
    ensure(instance["buffers"] == [
        {"id": "b0", "size": 4, "alignment": 4, "allowed_pools": ["arena"], "intervals": [[0, 5]]},
        {"id": "b1", "size": 3, "alignment": 1, "allowed_pools": ["arena"], "intervals": [[2, 4]]},
        {"id": "b2", "size": 4, "alignment": 4, "allowed_pools": ["arena"], "intervals": [[5, 6]]},
    ], f"unexpected rows {instance!r}")
    ensure(sha256_bytes(_EXAMPLE.read_bytes()) in instance["assumptions"][0], "source identity drift")


def _source_controls() -> None:
    original = _EXAMPLE.read_bytes()
    for before, after, expected in (
        (b"Scenarios = 2", b"Scenarios = 0", "Scenarios"),
        (b"Ticks = 6", b"Ticks = 257", "Ticks"),
        (b"Capacity = 12", b"Capacity = 2", "Size"),
        (b"Cancel = 3", b"Cancel = 4", "Cancel"),
        (b"return Release;", b"return Idle;", "outstanding"),
        (b"return Cancel;", b"return Access;", "invalid event"),
        (b"return Cancel;", b"return 99;", "invalid event"),
        (b"Nat Size(", b"Nat Unused(", "missing Size"),
        (b"Nat Event(Nat slot,", b"Nat Event(Nat extra, Nat slot,", "Event must take"),
        (b"return 1;", b"return 0;", "Alignment"),
    ):
        changed = original.replace(before, after)
        with raises(ValueError, msg=f"accepted {after!r}") as failure:
            contracts.extract(changed)
        ensure(expected in str(failure.exception), f"wrong refusal: {failure.exception}")

    with patch.object(contracts.rocq_cache, "verify_gallina_units", return_value=(["bad"], 0, 0)):
        output, error = io.StringIO(), io.StringIO()
        with redirect_stdout(output), redirect_stderr(error):
            status = contracts.main([str(_EXAMPLE)])
        ensure(status != 0 and "assumptions" in error.getvalue() and not output.getvalue(),
               "a kernel failure published an instance")


def _witness_controls() -> None:
    translation, capacity, rows = contracts._project(_EXAMPLE.read_bytes())
    for corrupted in (rows[:-1], (replace(rows[0], stop=4), *rows[1:]),
                      (replace(rows[0], size=3), *rows[1:])):
        with raises(RuntimeError, msg=f"Rocq accepted altered rows {corrupted!r}") as failure:
            contracts._verify(translation, capacity, corrupted)
        ensure("Unable to unify" in str(failure.exception),
               f"expected a rejected coverage witness, got {failure.exception}")


def cases() -> list[Case]:
    return [
        Case("Lifetimes include outstanding grants and require drain", _traces),
        Case("Checked HoldFast event contract exports ordinary planner input", _example, lane="toolchain"),
        Case("Malformed contracts and unclosed proofs publish no instance", _source_controls, lane="toolchain"),
        Case("Rocq rejects dropped rows, early reuse and size drift", _witness_controls, lane="toolchain"),
    ]
