# SPDX-License-Identifier: Apache-2.0
"""Check mapped steps, hidden cycles, fairness obligations and kernel replay."""

import json
from contextlib import redirect_stdout
from dataclasses import replace
from io import StringIO
from itertools import product
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_elaborate import _binary, _boolean, _natural, _variable
from tests.test_holdfast_model_check import _machine
from toolchain import HoldFastError, model_check, model_refinement, rocq_cache
from toolchain.cli import holdfast_parser
from toolchain.jsonutil import canonical_bytes
from toolchain.model_refinement import Binding, Input, Projection, check

_SHAPE = Projection(("done=visible",), ("Finish=Complete",), ("Prepare",), True)


def _abstract() -> Input:
    return (*_machine(_boolean(True), (("done", "bool", _boolean(False)),),
                      (("Complete", _binary("==", _variable("done"), _boolean(False)),
                        (("done", _boolean(True)),)),)), "Demo")


def _concrete(*, blocked: bool = False, cycle: bool = False, early: bool = False) -> Input:
    ready, visible = _variable("ready"), _variable("visible")
    pending = _binary("==", visible, _boolean(False))
    guard = _binary("&&", pending, ready) if blocked else pending
    prepare = _binary("==", ready, _boolean(False))
    return (*_machine(_boolean(True), (("ready", "bool", _boolean(False)), ("visible", "bool", _boolean(False))),
                      (("Prepare", prepare, (("ready", _boolean(not cycle)), ("visible", _boolean(True) if early else visible))),
                       ("Finish", guard, (("visible", _boolean(True)),)))), "Demo")


def _mappings() -> None:
    left, right = _concrete(), _abstract()
    for mapping in (
        replace(_SHAPE, fields=()), replace(_SHAPE, fields=("done=ready", "done=visible")),
        replace(_SHAPE, fields=("done=missing",)), replace(_SHAPE, actions=("Finish=Unknown",)),
        replace(_SHAPE, stutter=("Finish",)), replace(_SHAPE, stutter=()),
        replace(_SHAPE, actions=("Finish=Complete", "Extra=Complete")),
        replace(_SHAPE, strong=("Prepare",)), replace(_SHAPE, weak=("Finish",), strong=("Finish",)),
        replace(_SHAPE, progress=False, weak=("Finish",)),
    ):
        with raises(ValueError, msg=str(mapping)):
            check(left, right, mapping)
    fields = (("visible", "u8", _natural(0)),)
    wrong = _machine(_boolean(True), fields, (("Prepare", None, ()), ("Finish", None, ())))
    with raises(ValueError, msg="accepted bool as a byte"):
        check((*wrong, "Demo"), right, _SHAPE)
    stale: Input = (right[0] + b" ", right[1], right[2])
    with raises(HoldFastError, msg="accepted an unrelated abstract tree"):
        check(left, stale, _SHAPE)
    result = check(left, right, _SHAPE)
    ensure(result["status"] == "refinement-checked" and result["max_consecutive_stutters"] == 1,
           "missed a hidden step after the visible commit")
    for mapping in (replace(_SHAPE, weak=("Finish",)), replace(_SHAPE, strong=("Finish",))):
        fair = check(left, right, mapping)
        ensure(fair["status"] == "refinement-checked" and fair["comparison_sha256"] != result["comparison_sha256"],
               "lost a fairness premise")


def _witnesses() -> None:
    right = _abstract()
    reset = _machine(_boolean(True), (("done", "bool", _boolean(True)),), (("Complete", None, ()),))
    wrong = _machine(_boolean(True), (("done", "bool", _boolean(False)),), (("Complete", None, ()),))
    for left, abstract, mapping, reason in (
        (_concrete(), (*reset, "Demo"), _SHAPE, "reset"),
        (_concrete(), (*wrong, "Demo"), _SHAPE, "successor"),
        (_concrete(early=True), right, _SHAPE, "stutter-changed-state"),
        (_concrete(cycle=True), right, _SHAPE, "stutter-cycle"),
        (_concrete(blocked=True), right, replace(_SHAPE, weak=("Finish",)), "fair-action-disabled"),
        (_concrete(blocked=True), right, replace(_SHAPE, strong=("Finish",)), "fair-action-disabled"),
    ):
        result = check(left, abstract, mapping)
        ensure(result["status"] == "refused" and result["reason"] == reason, str(result))
        replay = model_check.replay(*left, canonical_bytes(result["recording"]))
        ensure(replay["status"] == "prefix-checked", "witness failed independent replay")
        if reason == "stutter-cycle":
            ensure(result["cycle_length"] == 1, "lost hidden self-loop")
            safety = check(left, abstract, replace(mapping, progress=False))
            ensure(safety["status"] == "refinement-checked", "safety depends on hidden termination")

    stop = _machine(_boolean(True), (("visible", "bool", _boolean(False)),),
                    (("Prepare", None, ()), ("Finish", None, (("visible", _boolean(True)),))))
    ensure(check((*stop, "Demo"), right, _SHAPE)["reason"] == "disabled-action",
           "missed an illegal transition to an already-seen state")
    permanent = _machine(_boolean(True), (("done", "bool", _boolean(False)),),
                         (("Complete", None, (("done", _boolean(True)),)),))
    ensure(check(_concrete(), (*permanent, "Demo"), _SHAPE)["reason"] == "premature-stop",
           "a terminal state projected to an active state")


def _ranks() -> None:
    # Three hidden states, two choices each. Independently enumerate
    # walks of length three. Any such walk must repeat a state.
    mapping = Binding({}, {"X": None, "Y": None, "Visible": "Poll"}, (), ())
    for cells in product(range(4), repeat=6):
        edges: model_check._Graph = {
            i: (("Visible", i), *(("XY"[k], cells[2 * i + k]) for k in range(2) if cells[2 * i + k] != 3))
            for i in range(3)
        }
        heights, bad = model_refinement._rank(edges, mapping)
        for state in edges:
            current = {state}
            longest = 0
            for depth in range(1, 4):
                current = {t for s in current for n, t in edges[s] if n != "Visible"}
                if current:
                    longest = depth
            ensure((state not in heights if longest == 3 else heights[state] == longest),
                   f"incorrect hidden depth at {state} for {edges}")
        ensure((bad is None) == (len(heights) == 3), "accepted a hidden cycle")


def _response() -> None:
    optional = _machine(_boolean(True), (("done", "bool", _boolean(False)),), (
        ("Complete", _binary("==", _variable("done"), _boolean(False)), (("done", _boolean(True)),)),
        ("Wait", _binary("==", _variable("done"), _boolean(False)), ()),
    ))
    query = replace(_SHAPE, leads_to=("done=false", "done=true"))
    left = _concrete()
    right = (*optional, "Demo")
    result = check(left, right, query)
    ensure(result["reason"] == "abstract-response" and "recording" not in result, str(result))
    valid = check(left, right, replace(query, weak=("Finish",)))
    ensure(valid["status"] == "refinement-checked" and valid["concrete_trigger_states"] == 2, str(valid))
    frozen = _machine(_boolean(True), (("visible", "bool", _boolean(False)),), ())
    unreachable = check((*frozen, "Demo"), right,
                        replace(query, actions=(), stutter=(), leads_to=("done=true", "done=true")))
    ensure(unreachable["reason"] == "premature-stop", "ignored the terminal condition")
    idle = _machine(_boolean(True), (("visible", "bool", _boolean(False)),), (("Idle", None, ()),))
    unreachable = check((*idle, "Demo"), right,
                        replace(query, actions=("Idle=Wait",), stutter=(), leads_to=("done=true", "done=true")))
    ensure(unreachable["reason"] == "unreachable-concrete-trigger", "accepted a vacuous transfer")
    with raises(ValueError, msg="tried to transfer a response without checking hidden steps"):
        check(left, right, replace(query, progress=False))


def _limits() -> None:
    left, right = _concrete(), _abstract()
    with patch.object(rocq_cache, "verify_gallina_units") as kernel:
        limited = check(left, right, _SHAPE, max_states=1, replay_rocq=True)
        ensure(limited["status"] == "incomplete" and limited["reason"] == "concrete-exploration", str(limited))
        with patch.object(model_check, "MAX_PROGRESS_EDGES", 1):
            limited = check(left, right, _SHAPE)
        ensure(limited["status"] == "incomplete" and "rocq" not in limited, str(limited))
        with patch.object(model_check, "MAX_TRACE_BYTES", 1):
            limited = check(_concrete(cycle=True), right, _SHAPE)
        ensure(limited["reason"] == "trace-limit" and limited["status"] == "incomplete", str(limited))
        with patch.object(model_check, "MAX_PROGRESS_REPLAY_WORK", 1):
            limited = check(left, right, _SHAPE, replay_rocq=True)
        ensure(limited["reason"] == "refinement-replay-limit" and not kernel.called, str(limited))


def _replay() -> None:
    path = str(TOOLS.parent / "examples/model-checking/RetryRefinement.hf")
    args = ["model-refine", path, "DurableRequest", path, "Request", "--field", "committed=stored",
            "--field", "answered=received", "--action", "Commit=Apply", "--action", "Deliver=Reply",
            "--action", "Observe=Poll", "--stutter", "Retry", "--stutter", "Restart", "--preserve-progress",
            "--weak-fair", "Deliver", "--strong-fair", "Commit",
            "--leads-to", "committed=true", "answered=true", "--replay-rocq"]
    with redirect_stdout(out := StringIO()):
        status = holdfast_parser.main(args)
    result = json.loads(out.getvalue())
    ensure(status == 0 and result["status"] == "refinement-checked" and result["max_consecutive_stutters"] == 2,
           "the retry and restart model was not accepted")
    proof = result["rocq"]
    ensure(proof["rocqchk"] and proof["assumptions"] == [] and "Comparison.transferred" in proof["audited"],
           "progress passed without a checked instance")
    with (patch.object(model_refinement, "_rank", return_value=(dict.fromkeys(range(4), 0), None)),
          raises(RuntimeError, msg="trusted a false stuttering rank") as error):
        check(_concrete(), _abstract(), _SHAPE, replay_rocq=True)
    ensure("MachineComparison.v" in str(error.exception), str(error.exception))


def cases() -> list[Case]:
    return [
        Case("refinement binds typed observations and total explicit action maps", _mappings),
        Case("replay failures at reset, hidden and visible steps, stops and fairness", _witnesses),
        Case("compare all 4096 hidden graphs to bounded walk enumeration", _ranks),
        Case("require a real trigger and a response under the declared fairness", _response),
        Case("refinement refuses incomplete explorations, traces and kernel budgets", _limits),
        Case("audit retry and restart refinement and reject a fabricated rank", _replay, lane="toolchain"),
    ]
