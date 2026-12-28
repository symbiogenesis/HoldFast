# SPDX-License-Identifier: Apache-2.0
"""Checkpoint-free segments, cancellation points and elapsed-time bounds."""

import json
from itertools import product

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import handler_progress

_FIXTURE = TOOLS / "tests" / "fixtures" / "handler-progress.json"


def _progress() -> None:
    spec = json.loads(_FIXTURE.read_bytes())
    report, _ = handler_progress.derive(spec)
    ensure(report == {
        "checkpoint": 7, "decision": 10, "tail": 12, "terminal_min": 32,
        "distances": [6, 4, 2, 1, 1, 7, 1, 2], "ranks": [3, 2, 1, 0, 0, 1, 0, 0],
        "worst_path": [5, 6],
    }, f"wrong cancellation bound {report}")
    for key, value, diagnostic in (
        ("next", [5, 6], "[5, 5]"),
        ("next", [6, 2], "[2, 3, 5, 2]"),
        ("next", [8], "edge"),
        ("cost", None, "lacks a finite"),
        ("cost", True, "natural"),
        ("cost", 7, "below 33"),
    ):
        mutated = json.loads(_FIXTURE.read_bytes())
        if value == [6, 2]:
            mutated["graph"][3]["op"] = "Work"
        mutated["graph"][5][key] = value
        with raises(ValueError) as rejected:
            handler_progress.derive(mutated)
        ensure(diagnostic in str(rejected.exception), f"wrong refusal {rejected.exception}")
    spec["graph"][6]["op"] = "Masked"
    spec["graph"][6]["cost"] = spec["graph"][5]["cost"] = 0
    with raises(ValueError) as rejected:
        handler_progress.derive(spec)
    ensure("[5, 6, 5]" in str(rejected.exception), "zero-cost masked loop bypassed cancellation")


def _small_graphs() -> None:
    # Enumerate every segment until a decision or the fourth site.
    # Four visits without a decision repeat a PC in a three-site graph.
    base = json.loads(_FIXTURE.read_bytes())
    base["bounds"]["terminal"] = 100
    for ops in product(("Work", "Checkpoint"), repeat=3):
        for extra in product(range(3), repeat=3):
            edges = [list(dict.fromkeys(((pc + 1) % 3, extra[pc]))) for pc in range(3)]
            base["graph"] = [{"op": op, "cost": i, "next": edges[i]} for i, op in enumerate(ops)]
            active = [(i, i, 0) for i in range(3)]
            maxima = [0, 0, 0]
            for _ in range(3):
                pending = []
                for start, pc, cost in active:
                    if ops[pc] == "Checkpoint":
                        maxima[start] = max(maxima[start], cost + pc)
                    else:
                        pending.extend((start, target, cost + pc) for target in edges[pc])
                active = pending
            if active:
                with raises(ValueError) as rejected:
                    handler_progress.derive(base)
                ensure("cycle" in str(rejected.exception), f"wrong refusal {rejected.exception}")
            else:
                report, _ = handler_progress.derive(base)
                ensure(report["distances"] == maxima, f"wrong longest paths {ops} {edges}")


def _replay() -> None:
    report = handler_progress.qualify(TOOLS.parent, _FIXTURE)
    ensure(report["rocqchk_axioms"] == [] and report["terminal_min"] == 32, f"wrong proof {report}")


def cases() -> list[Case]:
    return [
        Case("checkpoint progress charges ready, pending, masked and blocking paths", _progress),
        Case("all decision segments on small branching loops match explicit traversal", _small_graphs),
        Case("Rocq replays graph progress and committed cancellation delay", _replay, lane="toolchain"),
    ]
