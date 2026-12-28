# SPDX-License-Identifier: Apache-2.0
"""Regression controls for the [atomic counter](../rocq/counter_word.v#exact_add)."""

from __future__ import annotations

import shutil
from typing import cast

from tests.harness import Case, ensure
from toolchain import counter_probe
from toolchain.mutation_laws import MutationCellChecker, MutationScenario, MutationStep


def _exact_lowering() -> None:
    checker = MutationCellChecker()
    for args, expected in (
        ({"instruction": "AMOADD.d"}, True),
        ({"instruction": "AMOADD.d", "aq": False, "rl": False}, True),
        ({}, False),
        ({"instruction": "AMOADD.w"}, False),
        ({"instruction": "AMOADD.d", "aq": True}, False),
        ({"instruction": "AMOADD.d", "rl": True}, False),
        ({"instruction": "AMOADD.d", "aq": "false"}, False),
    ):
        scenario = MutationScenario("Lowering", (MutationStep("lower_atomic", args),))
        result = checker.verify(scenario)
        ensure(result.accepted == expected, f"wrong doubleword lowering verdict for {args}")
        if not expected:
            ensure(result.diagnostics[0].code == "atomic-unsupported-lowering", "wrong counter refusal")


def _counter_replay() -> None:
    report = counter_probe.qualify(replay_rocq=True)
    ensure(report["rocq_verified"] is True, "missing counter audit")
    refs = cast("list[str]", report["theorems"])
    ensure({"CounterWord.commit_refines", "CounterWord.access_required"} <= set(refs), "missing memory laws")
    if shutil.which("clang") is not None:
        probe = cast("dict[str, object]", report["rv64_object"])
        ensure("counter_object.object_words" in refs, "missing object binding")
        ensure(probe["word"] == int.from_bytes(bytes.fromhex("2f35b500"), "little"), "wrong commit opcode")
        ensure(probe["controls"] == {
            "acquire": 0x04B5352F, "release": 0x02B5352F, "swap": 0x08B5352F, "word_width": 0x00B5252F,
        }, "missing compiled counter controls")


def cases() -> list[Case]:
    return [
        Case("counter only accepts the exact doubleword operation", _exact_lowering),
        Case("counter representation, frame and RV64 object replay", _counter_replay, lane="toolchain"),
    ]
