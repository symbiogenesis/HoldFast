# SPDX-License-Identifier: Apache-2.0
"""Exercise [native property campaigns](../../docs/tooling/property-testing.md), including refusals and shrinking."""

from __future__ import annotations

import subprocess
from pathlib import Path
from time import monotonic
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import package_cases, parser
from toolchain import suite_properties as props

ROOT = TOOLS.parent
SOURCE = b"""module PredicateChecks;
public bool Dispatch(bool online, bool ready) => online && ready;
public bool OnlineAndReady() => Dispatch(true, true);
public bool Matches(bool online, bool ready) => Dispatch(online, ready) == (online && ready);
public bool MissingReady(bool online, bool ready) => Dispatch(online, ready) == online;
public bool Small(u32 count) => count < 17u32;
public bool Signs(i64 x, u64 y) => x < 0i64 && y > 0u64;
public bool OnlyWhen(bool flag) requires flag => flag;
public u8 Identity(u8 value) => value;
public u64 MaxValue(u64 value) => value;
public i64 MinValue(i64 value) => value;
private bool Hidden() => true;
"""


def _syntax() -> None:
    for kind, row in (
        ("unit", {"function": "OnlineAndReady()", "args": []}),
        ("unit", {"function": "X", "args": [1.0]}),
        ("unit", {"function": "X", "args": [0] * 17}),
        ("unit", {"function": "X", "seed": 3}),
        ("unit", {"function": "X", "domains": {}}),
        ("unit", {"function": "X", "expected": "1"}),
        ("property", {"function": "X", "expected": True}),
        ("property", {"function": "X", "args": [2]}),
        ("property", {"function": "X", "examples": True}),
        ("property", {"function": "X", "examples": 0}),
        ("property", {"function": "X", "examples": 65537}),
        ("property", {"function": "X", "seed": -1}),
        ("property", {"function": "X", "seed": 2**64}),
        ("property", {"function": "X", "domains": {"x": [False, 1]}}),
        ("property", {"function": "X", "domains": {"x": [1, -1]}}),
        ("property", {"function": "X", "domains": {"x": [-1]}}),
    ):
        with raises(ValueError):
            props.parse(kind, row)


def _batches() -> None:
    domains = (props._Domain("flag", "bool", 0, 1), props._Domain("x", "i64", -(2**63), 2**63 - 1))
    batch = props._sample(domains, 2**65, 100, 763)
    ensure(batch == props._sample(domains, 2**65, 100, 763), "campaign did not reproduce")
    ensure(batch != props._sample(domains, 2**65, 100, 764), "seed had no effect")
    ensure(len(set(batch)) == 100 and (True, 2**63 - 1) in batch and (False, -(2**63)) in batch, str(batch))
    narrow = (props._Domain("byte", "u8", 0, 255),)
    ensure(len(set(props._sample(narrow, 256, 255, 4))) == 255, "sampling repeated a vector")
    bounds = (props._Domain("x", "i16", -128, -2), props._Domain("y", "u16", 8, 91))
    for probe in props._reductions((-61, 55), bounds):
        ensure(-61 <= probe[0] <= -2 and 8 <= probe[1] <= 55, str(probe))


def _inconclusive() -> None:
    binaries = {"-O0": Path("debug"), "-O2": Path("optimized")}
    output = props._Domain.scalar("output", "bool")
    for bad in (("1", 0), ("", 0), ("2", 0), ("00", 0), ("X", 0), ("0", 1)):
        runs = [subprocess.CompletedProcess(["check"], 0, "0", ""),
                subprocess.CompletedProcess(["check"], bad[1], bad[0], "")]
        with patch.object(subprocess, "run", side_effect=runs), raises(RuntimeError):
            props._observe(binaries, [(True,)], monotonic() + 1, output)
    with patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired("check", 1)), raises(subprocess.TimeoutExpired):
        props._observe(binaries, [(True,)], monotonic() + 1, output)


def _checked() -> package_cases.CheckedCase:
    case = package_cases.Case("sample", "native", Path("sample.hf"), None, None, None, None)
    with parser.cached_build(ROOT) as compiled:
        return package_cases.CheckedCase.check(ROOT, compiled, case, SOURCE)


def _invalid_calls() -> None:
    build = _checked()
    for kind, row in (
        ("unit", {"function": "Missing"}),
        ("unit", {"function": "Hidden"}),
        ("unit", {"function": "Identity", "args": [1]}),
        ("unit", {"function": "Identity", "args": [1], "expected": True}),
        ("unit", {"function": "Identity", "args": [1], "expected": 256}),
        ("unit", {"function": "OnlineAndReady", "expected": 1}),
        ("property", {"function": "Identity"}),
        ("unit", {"function": "OnlyWhen", "args": [True]}),
        ("unit", {"function": "OnlineAndReady", "args": [1]}),
        ("unit", {"function": "Dispatch", "args": [True, 1]}),
        ("unit", {"function": "Signs", "args": [2**63, 1]}),
        ("property", {"function": "OnlineAndReady"}),
        ("property", {"function": "Small", "domains": {"count": [-1, 10]}}),
        ("property", {"function": "Small", "domains": {"wrong": [0, 50]}}),
        ("property", {"function": "Dispatch", "domains": {"ready": [0, 1]}}),
    ):
        with raises(ValueError):
            props.run(props.parse(kind, row), build)
    spec = props.parse("property", {"function": "Small", "domains": {"count": [1, 10]}})
    for replay in ([True], [0], [11], [], [5, 7]):
        with raises(ValueError):
            props.run(spec, build, replay=replay)


def _execution() -> None:
    build = _checked()
    for row in ({"function": "OnlineAndReady"}, {"function": "Signs", "args": [-(2**63), 2**64 - 1]},
                {"function": "Dispatch", "args": [True, False], "expected": False},
                {"function": "MaxValue", "args": [2**64 - 1], "expected": 2**64 - 1},
                {"function": "MinValue", "args": [-(2**63)], "expected": -(2**63)}):
        unit = props.run(props.parse("unit", row), build)
        ensure(unit["passed"] is True and unit["examples"] == 1 and unit["actual"] == unit["expected"], str(unit))
    unit = props.run(props.parse("unit", {"function": "Identity", "args": [9], "expected": 10}), build)
    ensure(unit["passed"] is False and unit["actual"] == 9 and unit["expected"] == 10, str(unit))
    unit = props.run(props.parse("unit", {"function": "Dispatch", "args": [True, False]}), build)
    ensure(unit["passed"] is False and unit["counterexample"] == [True, False], str(unit))
    success = props.run(props.parse("property", {"function": "Matches"}), build)
    ensure(success["passed"] is True and success["strategy"] == "exhaustive" and success["examples"] == 4, str(success))
    missing = props.run(props.parse("property", {"function": "MissingReady"}), build)
    ensure(missing["passed"] is False and missing["counterexample"] == [True, False] and missing["failures"] == 1,
           str(missing))
    bounded = props.parse("property", {"function": "Small", "domains": {"count": [3, 16]}})
    full = props.run(bounded, build)
    ensure(full["passed"] is True and full["examples"] == full["domain_size"] == 14, str(full))
    spec = props.parse("property", {"function": "Small", "examples": 32, "seed": 7})
    sampled = props.run(spec, build, seed=46)
    ensure(sampled["passed"] is False and sampled["examples"] == 32 and sampled["strategy"] == "sampled"
           and sampled["seed"] == 46 and sampled["first_failure"] == [2**32 - 1]
           and sampled["counterexample"] == [17] and not sampled["shrink_limit_reached"], str(sampled))
    replay = props.run(spec, build, replay=cast("list[int | bool]", sampled["counterexample"]))
    ensure(replay["passed"] is False and replay["strategy"] == "replay" and replay["examples"] == 1
           and replay["counterexample"] == [17], str(replay))
    with patch.object(props, "_observe", side_effect=[(False,), (True,)]), raises(RuntimeError):
        props.run(spec, build, replay=[17])


def cases() -> list[Case]:
    return [
        Case("reject invalid unit inputs, property schemas, domains, seeds and budgets", _syntax),
        Case("sample unique reproducible boundary vectors above host index limits", _batches),
        Case("optimization disagreement, bad process responses and timeouts are inconclusive", _inconclusive),
        Case("reject mismatched predicate signatures, arguments and replays", _invalid_calls, lane="toolchain"),
        Case("run native examples and properties, minimize a false result and replay it", _execution, lane="toolchain"),
    ]
