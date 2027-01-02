# SPDX-License-Identifier: Apache-2.0
"""Replay progress on the compiled machine, including mixed scheduling assumptions."""

from typing import cast
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from tests.test_holdfast_elaborate import _binary, _boolean, _variable
from tests.test_holdfast_model_check import _machine, _observe_swap, _swap
from toolchain import model_check, rocq_cache
from toolchain.parser import Json


def _toggle() -> tuple[bytes, dict[str, Json]]:
    return _machine(
        _boolean(True), (("ready", "bool", _boolean(True)), ("done", "bool", _boolean(False))),
        (("Toggle", None, (("ready", _binary("==", _variable("ready"), _boolean(False))),)),
         ("Finish", _variable("ready"), (("done", _boolean(True)),))),
    )


def _bounds() -> None:
    source, tree = _toggle()
    weak = model_check.Progress("ready=true", "done=true", ("Finish",), ("Toggle",))
    strong = model_check.Progress("ready=true", "done=true", (), ("Finish",))
    with patch.object(rocq_cache, "verify_gallina_units", return_value=([], 0, 0)) as replay:
        with raises(ValueError, msg="applied progress replay to plain exploration"):
            model_check.check(source, tree, "Demo", replay_rocq=True)
        partial = model_check.check(source, tree, "Demo", progress=weak, max_states=2, replay_rocq=True)
        ensure(partial.get("reason") == "state-limit" and "rocq" not in partial and replay.call_count == 0,
               "a truncated graph went to the kernel")
        with patch.object(model_check, "MAX_PROGRESS_REPLAY_WORK", 1), patch.object(model_check, "time") as clock:
            clock.perf_counter_ns.side_effect = (10, 20, 50, 1000)
            limited = model_check.check(source, tree, "Demo", progress=weak, replay_rocq=True, profile_frontier=True)
        frontier = cast("dict[str, Json]", limited["frontier"])
        ensure(frontier["setup_ns"] == 10 and frontier["search_ns"] == 30,
               f"replay limit charged progress analysis to reachability: {frontier}")
        ensure(limited.get("reason") == "progress-replay-limit" and "rocq" not in limited and replay.call_count == 0,
               "Rocq resource limit produced a verdict")
        first = model_check.check(source, tree, "Demo", progress=weak, replay_rocq=True)
        negative = replay.call_args.args[0][-1][1]
        ensure(first["status"] == "counterexample" and b"Definition supplied := witness" in negative
               and b"Definition weak : list nat := [1]" in negative and b"Definition strong : list nat := [0]" in negative
               and b"response_test weak strong false" in negative, "the recorded cycle or fairness assumptions changed")
        second = model_check.check(source, tree, "Demo", progress=strong, replay_rocq=True)
        positive = replay.call_args.args[0][-1][1]
        ensure(second["status"] == "progress-checked" and b"Definition supplied" not in positive
               and b"Definition strong : list nat := [1]" in positive and b"response_test weak strong true" in positive
               and negative != positive, "the progress answer did not bind the strong assumption")
        replay.return_value = (["unreviewed"], 0, 0)
        with raises(ValueError, msg="accepted unexpected assumptions"):
            model_check.check(source, tree, "Demo", progress=strong, replay_rocq=True)


def _observations() -> None:
    source, tree = _swap(_boolean(True))
    with patch.object(rocq_cache, "verify_gallina_units", return_value=([], 0, 0)) as replay:
        for bound in ("MAX_PROGRESS_REPLAY_WORK", "MAX_OBSERVER_REPLAY_ROWS", "MAX_OBSERVER_REPLAY_WORK",
                      "MAX_OBSERVER_REPLAY_FIELDS"):
            with patch.object(model_check, bound, 1):
                result = model_check.check(source, tree, "Demo", observer=_observe_swap, replay_rocq=True)
                ensure(result.get("reason") == "observer-replay-limit" and "rocq" not in result,
                       "kernel replay exceeded its bound")
        bad = model_check.check(source, tree, "Demo", observer=lambda *_: b"", replay_rocq=True)
        ensure(bad["status"] == "mismatch" and replay.call_count == 0, "certified missing reset")
        report = model_check.check(source, tree, "Demo", observer=_observe_swap, replay_rocq=True)
        first = replay.call_args.args[0][-1][1]
        ensure(report["status"] == "edges-checked" and first.count(b"sample [") == 4,
               "lost an observed path")
        deep = model_check.check(source, tree, "Demo", observer=_observe_swap, observer_depth=2, replay_rocq=True)
        second = replay.call_args.args[0][-1][1]
        ensure(second != first and second.count(b"sample [") == deep["runs"],
               "different sets of observations used the same proof")


def _counterexample() -> None:
    from musil import LivenessResult

    source, tree = _toggle()
    query = model_check.Progress("ready=true", "done=true", ("Finish",), ("Toggle",))
    result = model_check.check(source, tree, "Demo", progress=query, replay_rocq=True)
    checked = cast("dict[str, Json]", result["rocq"])
    ensure(result["status"] == "counterexample" and checked["rocqchk"] is True and checked["assumptions"] == []
           and checked["statements"] == ["Decision.answer", "Decision.recorded"], "missing negative replay")
    with (patch("musil.liveness.check_liveness_of", return_value=LivenessResult[int](ok=True, states_explored=4)),
          patch.object(model_check, "_small_progress_holds", return_value=None),
          raises(RuntimeError, msg="a false success survived the independent decision") as refusal):
        model_check.check(source, tree, "Demo", progress=query, replay_rocq=True)
    ensure("MachineInstance.v" in str(refusal.exception), f"unexpected replay error: {refusal.exception}")


def cases() -> list[Case]:
    return [
        Case("progress replay binds mixed fairness, answers, trace and completeness", _bounds),
        Case("bind all observer runs and withhold proof on interruption or exhaustion", _observations),
        Case("recheck the reported cycle and reject false progress in Rocq", _counterexample, lane="toolchain"),
    ]
