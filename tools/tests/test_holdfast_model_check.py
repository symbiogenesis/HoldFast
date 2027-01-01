# SPDX-License-Identifier: Apache-2.0
"""Explore checked finite machines through the model checker and parser command."""

import json
import os
import subprocess
import sys
import tempfile
from contextlib import nullcontext, redirect_stderr, redirect_stdout
from io import StringIO
from itertools import product
from math import comb
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_elaborate import (
    Form,
    Node,
    _binary,
    _boolean,
    _Fixture,
    _natural,
    _type,
    _unary_op,
    _variable,
)
from toolchain import HoldFastError, model_check, parser
from toolchain.cli import holdfast_parser
from toolchain.hashing import file_sha256
from toolchain.parser import Json

type Field = tuple[str, str, Form]
type Update = tuple[str, Form]
type Transition = tuple[str, Form | None, tuple[Update, ...]]


def _machine(invariant: Form, fields: tuple[Field, ...],
             transitions: tuple[Transition, ...]) -> tuple[bytes, dict[str, Json]]:
    fixture = _Fixture("Exploration")
    fixture.write("\n")
    start = fixture.offset
    fixture.write("machine ")
    name = fixture.name("Demo")
    fixture.write(" ")
    contract_start = fixture.offset
    fixture.write("invariant ")
    property_name = fixture.name("Safe")
    fixture.write(": ")
    contract = fixture.node("contract", contract_start, role="invariant", name=property_name,
                            value=invariant(fixture))
    fixture.write(" {\n")
    members: list[Node] = []
    for field_name, field_type, initial in fields:
        fixture.write("    ")
        field_start = fixture.offset
        fixture.write("state ")
        annotation = _type(field_type)(fixture)
        fixture.write(" ")
        binding = fixture.name(field_name)
        fixture.write(" = ")
        value = initial(fixture)
        fixture.write(";")
        members.append(fixture.node("state", field_start, name=binding, type=annotation, value=value,
                                    modifiers=[]))
        fixture.write("\n")
    for transition_name, condition, updates in transitions:
        fixture.write("    ")
        transition_start = fixture.offset
        fixture.write("transition ")
        binding = fixture.name(transition_name)
        fixture.write("() ")
        guard = None
        if condition is not None:
            fixture.write("when (")
            guard = condition(fixture)
            fixture.write(") ")
        body_start = fixture.offset
        fixture.write("{")
        statements: list[Node] = []
        for target, expression in updates:
            fixture.write(" ")
            update_start = fixture.offset
            fixture.write("next ")
            place = _variable(target)(fixture)
            fixture.write(" = ")
            value = expression(fixture)
            fixture.write(";")
            statements.append(fixture.node("next", update_start, target=place, value=value))
        fixture.write(" }" if statements else "}")
        members.append(fixture.node("transition", transition_start, name=binding, parameters=[],
                                    guard=guard, body=fixture.node("block", body_start, statements=statements),
                                    modifiers=[]))
        fixture.write("\n")
    fixture.write("}")
    fixture.declarations.append(fixture.node("machine", start, name=name, generics=[],
                                            contracts=[contract], declarations=members, modifiers=[]))
    source, parsed = fixture.response()
    return source, cast("dict[str, Json]", json.loads(json.dumps(parsed)))


def _swap(invariant: Form, extra: tuple[Transition, ...] = ()) -> tuple[bytes, dict[str, Json]]:
    x, y = _variable("left"), _variable("right")
    fields = (("left", "u8", _natural(1)), ("right", "u8", _natural(2)), ("kept", "bool", _boolean(True)))
    guard = _binary("<", x, y)
    writes = (("left", y), ("right", x))
    return _machine(invariant, fields, (("Swap", guard, writes), ("Alternate", guard, writes),
                                        ("Idle", None, ()), *extra))


def _reachable_states() -> None:
    source, parsed = _swap(_binary("!=", _variable("left"), _variable("right")))
    result = model_check.check(source, parsed, "Demo", max_states=2)
    ensure(result["status"] == "safe" and result["states"] == 2 and result["transitions"] == 4,
           f"simultaneous writes, stuttering or state deduplication changed: {result}")
    ensure(result["source_sha256"] == parsed["source_sha256"] and result["scope"] == "finite-source-model",
           "the result lost its source or scope")
    capped = model_check.check(source, parsed, "Demo", max_states=1)
    ensure(capped["status"] == "incomplete" and capped["reason"] == "state-limit"
           and capped["states"] == 1 and capped["counterexample"] is None,
           f"exhausting the state budget produced a verdict: {capped}")
    with raises(HoldFastError, msg="the model checker accepted a stale parse tree"):
        model_check.check(source + b"\n", parsed, "Demo")


def _transition_coverage() -> None:
    left = _variable("left")
    trap = _binary("==", _binary("-", _natural(0), _natural(1)), left)
    disabled = _binary("&&", _boolean(False), trap)
    source, parsed = _swap(_boolean(True), (("NeverThree", _binary("==", left, _natural(3)), ()),
                                           ("Disabled", disabled, ())))
    result = model_check.check(source, parsed, "Demo", max_states=2)
    ensure(result["status"] == "unreachable-transitions" and result["counterexample"] is None
           and (result["states"], result["transitions"]) == (2, 4),
           f"unreachable transitions did not decline the complete safe verdict: {result}")
    ensure(result["unreachable_transitions"] == [{"name": "NeverThree", "line": 10, "column": 16},
                                                 {"name": "Disabled", "line": 11, "column": 16}],
           f"coverage missed a disabled guard or blamed a self-loop or repeated target: {result}")
    capped = model_check.check(source, parsed, "Demo", max_states=1)
    ensure(capped["status"] == "incomplete" and "unreachable_transitions" not in capped,
           f"incomplete coverage asserted unreachable transitions: {capped}")


def _frontiers() -> None:
    fields = (("x", "bool", _boolean(False)), ("y", "bool", _boolean(False)))
    actions = (("SetX", None, (("x", _boolean(True)),)), ("SetY", None, (("y", _boolean(True)),)),
               ("Idle", None, ()))
    source, tree = _machine(_boolean(True), fields, actions)
    plain = model_check.check(source, tree, "Demo")
    profiled = model_check.check(source, tree, "Demo", profile_frontier=True)
    profile = cast("dict[str, Json]", profiled.pop("frontier"))
    ensure(plain == profiled and plain["status"] == "safe" and plain["transitions"] == 12,
           f"profiling changed the diamond search: {profiled}")
    ensure(profile["peak_width"] == 2 and profile["completed_layers"] == 3 and profile["expanded_states"] == 4
           and profile["work_requested"] == 24 and profile["membership"] == "direct",
           f"duplicate or stuttering edges changed the layer counts: {profile}")
    capped = model_check.check(source, tree, "Demo", max_states=3, profile_frontier=True)
    partial = cast("dict[str, Json]", capped["frontier"])
    ensure(capped["reason"] == "state-limit" and capped["transitions"] == 5
           and partial["completed_layers"] == 1 and partial["expanded_states"] == 1,
           f"partially explored frontiers counted as complete: {capped}")
    for budget in range(26):
        with patch.object(model_check, "MAX_WORK", budget):
            direct = model_check.check(source, tree, "Demo")
            with patch.object(model_check, "MAX_DIRECT_STATES", 0):
                sparse = model_check.check(source, tree, "Demo")
            ensure(direct == sparse and direct["status"] == ("safe" if budget >= 24 else "incomplete"),
                   f"membership or work accounting diverged at {budget}: {direct}, {sparse}")

    # Both parents can reach the failed state. Replay must choose the first by discovery order.
    safe = _binary("||", _binary("==", _variable("x"), _boolean(False)),
                   _binary("==", _variable("y"), _boolean(False)))
    source, tree = _machine(safe, fields, actions)
    failed = model_check.check(source, tree, "Demo")
    ensure(failed["counterexample"] == {"invariant": "Safe", "trace": [
        {"action": None, "state": {"x": False, "y": False}},
        {"action": "SetX", "state": {"x": True, "y": False}},
        {"action": "SetY", "state": {"x": True, "y": True}},
    ]}, f"the wrong predecessor won the tie: {failed}")
    for width in (4, 32):
        fields = tuple((f"b{i}", "u8", _natural(255)) for i in range(width))
        high = f"b{width - 1}"
        source, tree = _machine(_binary("==", _variable(high), _natural(255)), fields,
                                (("ChangeHigh", None, ((high, _natural(127)),)),))
        failed = model_check.check(source, tree, "Demo")
        ensure(failed["status"] == "counterexample" and failed["states"] == 2,
               f"lost high bit of {width}-byte state: {failed}")


def _frontier_widths() -> str:
    counters = ("x", "y")
    grid = _machine(
        _boolean(True), tuple((name, "u8", _natural(0)) for name in counters),
        tuple((f"Increment{name}", _binary("<", _variable(name), _natural(255)),
               ((name, _binary("+", _variable(name), _natural(1))),)) for name in counters),
    )
    flags = tuple(f"bit{i}" for i in range(16))
    cube = _machine(
        _boolean(True), tuple((name, "bool", _boolean(False)) for name in flags),
        tuple((f"Set{i}", _unary_op("!", _variable(name)), ((name, _boolean(True)),))
              for i, name in enumerate(flags)),
    )
    size = 1 << 16
    timings: list[str] = []
    # Charge one invariant per state and every guard and update, even for disabled actions.
    for label, (source, tree), layers, peak, edges, work in (
        ("counters", grid, 511, 256, 2 * 255 * 256, 1 + 2 * 6),
        ("flags", cube, 17, comb(16, 8), 16 * (size // 2), 1 + 16 * 3),
    ):
        result = model_check.check(source, tree, "Demo", max_states=size, profile_frontier=True)
        profile = cast("dict[str, Json]", result["frontier"])
        ensure(result["status"] == "safe" and result["states"] == profile["expanded_states"] == size
               and result["transitions"] == edges and profile["state_bits"] == 16 and profile["membership"] == "direct"
               and profile["completed_layers"] == layers and profile["peak_width"] == peak
               and profile["work_requested"] == size * work, f"wrong {label} coverage or cost: {result}")
        timings.append(f"{label} peak {peak}, {edges} edges, {size * work} work, {profile['search_ns']} ns")

    # Stop one state short of the widest layer. The last subset (bits 8 through 15)
    # has the final eight parents in declaration order. The first takes its last
    # action to reach that subset, leaving seven parents with nine edges each.
    before_peak = sum(comb(16, i) for i in range(8))
    edges_to_peak = sum(comb(16, i) * (16 - i) for i in range(8))
    cap = before_peak + comb(16, 8) - 1
    cut = model_check.check(*cube, "Demo", max_states=cap, profile_frontier=True)
    partial = cast("dict[str, Json]", cut["frontier"])
    ensure(cut["status"] == "incomplete" and cut["reason"] == "state-limit" and cut["states"] == cap
           and partial["completed_layers"] == 7 and partial["peak_width"] == comb(16, 7)
           and partial["expanded_states"] == before_peak - 8 and cut["transitions"] == edges_to_peak - 7 * 9
           and partial["work_requested"] == cap + (before_peak - 7) * 16 * 3, f"wrong peak cutoff: {cut}")
    return "CPU frontier search " + " / ".join(timings)


def _witnesses() -> None:
    for expected, trace in (
        (1, [{"action": None, "state": {"left": 1, "right": 2, "kept": True}},
             {"action": "Swap", "state": {"left": 2, "right": 1, "kept": True}}]),
        (2, [{"action": None, "state": {"left": 1, "right": 2, "kept": True}}]),
    ):
        source, parsed = _swap(_binary("==", _variable("left"), _natural(expected)),
                               (("Disabled", _boolean(False), ()),))
        result = model_check.check(source, parsed, "Demo")
        ensure(result["status"] == "counterexample" and result["counterexample"] == {"invariant": "Safe", "trace": trace},
               f"shortest declared-order witness changed: {result}")
        ensure("unreachable_transitions" not in result, f"a safety failure asserted unreachable transitions: {result}")
        raw = model_check.trace_bytes(source, parsed, "Demo", result)
        ensure(raw is not None and json.loads(raw)["trace"] == trace, "lost the failing prefix")
        with patch.object(model_check, "MAX_TRACE_BYTES", 1), raises(ValueError):
            model_check.trace_bytes(source, parsed, "Demo", result)
        cast("dict[str, Json]", result["counterexample"])["invariant"] = "Another"
        with raises(ValueError, msg="exported a trace for a different property"):
            model_check.trace_bytes(source, parsed, "Demo", result)


def _search_limits() -> None:
    source, parsed = _swap(_binary("==", _variable("left"), _natural(1)))
    for bound, reason in (("MAX_WORK", "work-limit"), ("MAX_TRACE_BYTES", "trace-limit")):
        with patch.object(model_check, bound, 1):
            result = model_check.check(source, parsed, "Demo")
        ensure(result["status"] == "incomplete" and result["reason"] == reason and result["counterexample"] is None,
               f"{bound} exhaustion returned a verdict: {result}")


def _static_refusals() -> None:
    x = (("x", "u8", _natural(0)),)
    for fields, updates, detail in (
        (x, (("x", _boolean(True)),), "u8"),
        (x, (("missing", _natural(0)),), "missing"),
        (x, (("x", _natural(1)), ("x", _natural(2))), "x"),
        (x + x, (), "x"),
        ((("x", "Nat", _natural(0)),), (), "bool or u8"),
        ((("x", "u8", _variable("x")),), (), "x"),
    ):
        source, parsed = _machine(_boolean(True), fields, (("Disabled", _boolean(False), updates),))
        with raises(HoldFastError, msg=f"accepted bad declaration or disabled update: {source!r}") as raised:
            model_check.check(source, parsed, "Demo")
        error = raised.exception
        ensure(error.line > 1 and detail in error.message, f"lost source location or detail: {error}")


def _arithmetic_refusal() -> None:
    for initial, operator, operand in ((255, "+", 1), (0, "-", 1), (128, "*", 2)):
        fields = (("x", "u8", _natural(initial)),)
        expression = _binary(operator, _variable("x"), _natural(operand))
        source, parsed = _machine(_boolean(True), fields, (("OutOfRange", None, (("x", expression),)),))
        with raises(HoldFastError, msg=f"out-of-range {operator} was accepted"):
            model_check.check(source, parsed, "Demo")


def _invoke(source: Path, machine: str, *options: str) -> tuple[int, str, str]:
    with redirect_stdout(out := StringIO()), redirect_stderr(err := StringIO()):
        code = holdfast_parser.main(["model-check", str(source), machine, *options])
    return code, out.getvalue(), err.getvalue()


def _command() -> None:
    source, parsed = _swap(_binary("!=", _variable("left"), _variable("right")))
    with tempfile.TemporaryDirectory(prefix="holdfast-model-check-") as directory:
        path = Path(directory) / "model.hf"
        path.write_bytes(source)
        with (patch.object(holdfast_parser.holdfast_parser, "cached_build", return_value=nullcontext(object())),
              patch.object(holdfast_parser.holdfast_parser, "parse_source", return_value=parsed) as parse):
            code, output, diagnostics = _invoke(path, "Demo")
            ensure(code == 0 and not diagnostics and json.loads(output)["status"] == "safe", "successful CLI verdict lost")
            ensure(parse.call_args.args[1] == source and parse.call_args.kwargs == {"surface": True},
                   "command must parse exact source in the native surface grammar")
            code, output, diagnostics = _invoke(path, "Demo", "--profile-frontier")
            report = json.loads(output)
            ensure(code == 0 and not diagnostics and report["parse_ns"] >= 0 and report["frontier"]["setup_ns"] >= 0
                   and report["frontier"]["search_ns"] >= 0 and report["frontier"]["membership"] == "set",
                   f"missing search profile: {report}")
            for mode in ("--trace", "--observer"):
                with raises(SystemExit, msg=f"accepted a search profile with {mode}"):
                    _invoke(path, "Demo", "--profile-frontier", mode, "adapter")
            code, output, diagnostics = _invoke(path, "Demo", "--max-states", "1")
            ensure(code == 2 and not diagnostics and json.loads(output)["status"] == "incomplete",
                   "exhausted CLI search lost its distinct result")
            target = path.with_suffix(".json")
            target.write_bytes(b"preserve me")
            for opts, expected_code in (((), 0), (("--max-states", "1"), 2)):
                code, output, diagnostics = _invoke(path, "Demo", "--save-trace", str(target), *opts)
                ensure(code == expected_code and not diagnostics and json.loads(output)["saved_trace_sha256"] is None
                       and target.read_bytes() == b"preserve me", "witness-free search published a trace")
            with raises(SystemExit):
                _invoke(path, "Demo", "--save-trace", str(target), "--trace", str(target))
            code, output, diagnostics = _invoke(path, "Demo", "--reach", "left=2", "--save-trace", str(path))
            ensure(code == 1 and "aliases" in diagnostics and path.read_bytes() == source, "overwrote machine source")
            code, output, diagnostics = _invoke(path, "Demo", "--reach", "left=2", "--save-trace", str(target))
            ensure(code == 0 and not diagnostics and json.loads(output)["reach"]["recording"] == json.loads(target.read_bytes()),
                   "saved a different reachability witness")
            with patch.object(model_check, "conform", return_value={"status": "edges-checked"}) as conform:
                code, output, diagnostics = _invoke(path, "Demo", "--observer", "adapter", "--max-states", "2")
                ensure(code == 0 and not diagnostics and json.loads(output)["status"] == "edges-checked",
                       f"observer CLI failed: {output} {diagnostics}")
                conform.assert_called_once_with(source, parsed, "Demo", Path("adapter"), max_states=2,
                                                observer_depth=1, replay_rocq=False)
                code, _, _ = _invoke(path, "Demo", "--observer", "adapter", "--observer-depth", "3", "--replay-rocq")
                ensure(code == 0 and conform.call_args.kwargs["observer_depth"] == 3
                       and conform.call_args.kwargs["replay_rocq"], "lost observer depth or replay")
                with raises(SystemExit, msg="accepted a depth without an observer"):
                    _invoke(path, "Demo", "--observer-depth", "1")
                with raises(SystemExit, msg="accepted simultaneous trace replay and observation"):
                    _invoke(path, "Demo", "--observer", "adapter", "--trace", "trace.json")
            code, output, diagnostics = _invoke(path, "Other")
            ensure(code == 1 and not output and "Other" in diagnostics, "missing machine lacks a diagnostic")
            source, parsed = _swap(_boolean(True), (("Disabled", _boolean(False), ()),))
            parse.return_value = parsed
            path.write_bytes(source)
            code, output, diagnostics = _invoke(path, "Demo")
            ensure(code == 1 and not diagnostics and json.loads(output)["status"] == "unreachable-transitions",
                   f"unreachable transition lacked a failing verdict: {output} {diagnostics}")


def _state_queries() -> None:
    source, tree = _swap(_boolean(True))
    target = ("left=2", "right=1", "kept=true")
    result = model_check.check(source, tree, "Demo", reach=target, deadlock_free=("left=2", "kept=true"))
    reach = cast("dict[str, Json]", result["reach"])
    ensure(result["status"] == "queries-checked" and reach["matching_states"] == 1
           and reach["changes"] == [{"action": "Swap", "fields": {
               "left": {"before": 1, "after": 2}, "right": {"before": 2, "after": 1},
           }}], f"declaration order, simultaneous edits or enabled self-loop lost: {result}")
    record = json.dumps(reach["recording"]).encode()
    ensure(model_check.replay(source, tree, "Demo", record)["status"] == "prefix-checked", str(result))
    for bound, limit, reason in (("MAX_TRACE_BYTES", 1, "trace-limit"), ("MAX_WORK", 1, "work-limit")):
        with patch.object(model_check, bound, limit):
            capped = model_check.check(source, tree, "Demo", reach=target)
        ensure(capped["status"] == "incomplete" and capped["reason"] == reason and "reach" not in capped,
               f"{bound} yielded an unsupported verdict: {capped}")
    with patch.object(model_check, "replay", return_value={"status": "mismatch"}), raises(
            RuntimeError, msg="unreplayed state witness published"):
        model_check.check(source, tree, "Demo", reach=target)
    source, tree = _machine(_boolean(True), (("done", "bool", _boolean(False)),), ())
    result = model_check.check(source, tree, "Demo", reach=("done=false",), deadlock_free=("done=false",))
    failure = cast("dict[str, Json]", result["deadlock_free"])
    ensure(result["status"] == "deadlock" and failure["changes"] == []
           and cast("dict[str, Json]", failure["recording"])["trace"] == [{"action": None, "state": {"done": False}}],
           f"missing initial deadlock: {result}")
    unsafe, tree = _swap(_binary("==", _variable("left"), _natural(1)))
    result = model_check.check(unsafe, tree, "Demo", reach=("left=1",))
    ensure(result["status"] == "counterexample" and "reach" not in result, f"query hid an invariant failure: {result}")
    unused, tree = _swap(_boolean(True), (("Disabled", _boolean(False), ()),))
    result = model_check.check(unused, tree, "Demo", deadlock_free=("kept=true",))
    ensure(result["status"] == "unreachable-transitions" and "deadlock_free" not in result,
           f"query hid an unreachable transition: {result}")


def _query_command() -> None:
    source, tree = _swap(_boolean(True))
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "model.hf"
        path.write_bytes(source)
        with (patch.object(parser, "cached_build", return_value=nullcontext(object())),
              patch.object(parser, "parse_source", return_value=tree)):
            for options, code, status in (
                (("--reach", "left=2", "--reach", "right=2"), 1, "unreachable-state"),
                (("--deadlock-free", "left=2", "--deadlock-free", "right=2"), 1, "unreachable-condition"),
                (("--reach", "left=1", "--max-states", "1"), 2, "incomplete"),
                (("--deadlock-free", "kept=true", "--max-states", "1"), 2, "incomplete"),
                (("--reach", "left=2", "--profile-frontier"), 0, "queries-checked"),
            ):
                actual, out, errors = _invoke(path, "Demo", *options)
                ensure(actual == code and not errors and json.loads(out)["status"] == status,
                       f"wrong state query verdict for {options}: {out} {errors}")
            for option in ("--reach", "--deadlock-free"):
                for invalid in (("kept=1",), ("left=true",), ("left=256",), ("other=1",),
                                ("left=1", option, "left=2")):
                    code, out, errors = _invoke(path, "Demo", option, *invalid)
                    ensure(code == 1 and not out and bool(errors), f"invalid condition accepted: {invalid}")
                for other in (("--trace", "file"), ("--observer", "exe"), ("--leads-to", "left=1", "left=2")):
                    with raises(SystemExit, msg=f"accepted {option} and {other}"):
                        _invoke(path, "Demo", option, "left=1", *other)


def _arena_queries() -> None:
    example = TOOLS.parent / "examples" / "arena_lifecycle.hf"
    options = ("--reach", "resetRefused=true", "--reach", "staleCompletion=true",
               "--deadlock-free", "staleCompletion=false")
    code, out, errors = _invoke(example, "ArenaLifecycle", *options)
    result = json.loads(out)
    ensure(code == 0 and not errors and result["status"] == "queries-checked"
           and result["reach"]["matching_states"] == 1 and result["deadlock_free"]["matching_states"] == 12
           and result["deadlock_free"]["status"] == "deadlock-free", f"arena query failed: {out} {errors}")
    actions = ["RequestCancel", "AttemptResetWhileLive", "ObserveTerminal", "Release",
               "ResetAndReissue", "ObserveLateCompletion"]
    with tempfile.TemporaryDirectory() as directory:
        path, events = Path(directory) / "mutant.hf", Path(directory) / "trace.json"
        source = example.read_bytes()
        path.write_bytes(source.replace(b"when (!reissued && deviceGrant)", b"when (!reissued && deviceGrant && !cancelled)"))
        code, out, errors = _invoke(path, "ArenaLifecycle")
        ensure(code == 0 and not errors and json.loads(out)["status"] == "safe", "mutant should pass ordinary safety")
        code, out, errors = _invoke(path, "ArenaLifecycle", *options)
        mutant = json.loads(out)
        ensure(code == 1 and not errors and mutant["reach"]["status"] == "unreachable-state"
               and mutant["status"] == mutant["deadlock_free"]["status"] == "deadlock",
               f"missed the stranded device grant: {out} {errors}")
        for model, query, expected in ((example, result["reach"], actions), (path, mutant["deadlock_free"], actions[:2])):
            ensure([step["action"] for step in query["recording"]["trace"]] == [None, *expected]
                   and [step["action"] for step in query["changes"]] == expected, f"wrong arena witness: {query}")
            events.write_bytes(json.dumps(query["recording"]).encode())
            code, out, errors = _invoke(model, "ArenaLifecycle", "--trace", str(events))
            ensure(code == 0 and not errors and json.loads(out)["status"] == "prefix-checked",
                   f"could not replay the arena witness: {out} {errors}")


def _native_command() -> None:
    example = TOOLS.parent / "examples" / "arena_lifecycle.hf"
    code, output, diagnostics = _invoke(example, "ArenaLifecycle")
    ensure(code == 0 and not diagnostics, f"arena example did not close: {diagnostics}")
    result = json.loads(output)
    ensure(result["status"] == "safe" and (result["states"], result["transitions"]) == (15, 14),
           f"arena example reached a different graph: {result}")
    source = example.read_bytes()
    mutated = source.replace(b"next staleCompletion = true;", b"next staleCompletion = true; next deviceGrant = false;")
    ensure(mutated != source, "arena example lost the late-completion fault control")
    with tempfile.TemporaryDirectory(prefix="holdfast-model-check-native-") as directory:
        path = Path(directory) / "arena.hf"
        path.write_bytes(mutated)
        recording = path.with_suffix(".json")
        code, output, diagnostics = _invoke(path, "ArenaLifecycle", "--save-trace", str(recording))
        ensure(json.loads(output)["saved_trace_sha256"] == file_sha256(recording), "trace digest is stale")
        replay_code, replay_output, errors = _invoke(path, "ArenaLifecycle", "--trace", str(recording))
        replayed = json.loads(replay_output)
        ensure(replay_code == 1 and not errors and replayed["status"] == "counterexample"
               and replayed["index"] == 4 and replayed["invariant"] == "StaleCompletionPreservesGrant"
               and replayed["trace_sha256"] == file_sha256(recording), str(replayed))
        unreachable = source.replace(b"when (reissued && deviceGrant && !staleCompletion)",
                                     b"when (reissued && !releasePassed && deviceGrant && !staleCompletion)")
        ensure(unreachable != source, "arena example lost the late-completion coverage control")
        path.write_bytes(unreachable)
        coverage_code, coverage_output, coverage_diagnostics = _invoke(path, "ArenaLifecycle")
    ensure(code == 1 and not diagnostics, f"late-completion fault did not produce a witness: {diagnostics}")
    result = json.loads(output)
    ensure(result["status"] == "counterexample"
           and result["counterexample"]["invariant"] == "StaleCompletionPreservesGrant",
           f"late-completion failure lost its invariant: {result}")
    actions = [step["action"] for step in result["counterexample"]["trace"]]
    ensure(actions == [None, "ObserveTerminal", "Release", "ResetAndReissue", "ObserveLateCompletion"],
           f"late-completion failure lost its shortest trace: {result}")
    ensure(coverage_code == 1 and not coverage_diagnostics, "disabled late completion did not fail the command")
    coverage = json.loads(coverage_output)
    ensure(coverage["status"] == "unreachable-transitions"
           and [item["name"] for item in coverage["unreachable_transitions"]] == ["ObserveLateCompletion"],
           f"coverage failed to identify the disabled late completion: {coverage}")


def _native_arithmetic() -> None:
    source = b"""module NativeModel;
machine Counter
    invariant Endpoints: (false && 255u8 + 1u8 == 0u8) || value == 0u8 || value == 255u8
{
    state u8 value = 0u8;

    transition Flip() {
        next value = if (value == 0u8) 255u8 - value else value - 255u8;
    }
}
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-model-check-native-") as directory:
        path = Path(directory) / "counter.hf"
        path.write_bytes(source)
        code, output, diagnostics = _invoke(path, "Counter")
    ensure(code == 0 and not diagnostics, f"native condition evaluated an inactive expression: {diagnostics}")
    result = json.loads(output)
    ensure(result["status"] == "safe" and result["states"] == result["transitions"] == 2,
           f"native conditional or u8 endpoint changed: {result}")


def _event_history() -> None:
    source = (TOOLS.parent / "examples/copy_history.hf").read_bytes()
    machine = "CopyHistory"
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        safe = model_check.check(source, parsed, machine)
        ensure(safe["status"] == "safe", f"unsafe model: {safe}")
        for original, change, expected in (
            (b"published < initialized", b"published < 2u8", "PublishedDataReady"),
            (b"reclaimed < terminal && readers == 0u8", b"reclaimed < terminal", "ReclaimAfterReaders"),
            (b"lastDelivered = terminal + 1u8", b"lastDelivered = 2u8", "DeliveryOrder"),
            (b"firstOutcomes + 1u8", b"firstOutcomes + 2u8", "UniqueOutcome"),
        ):
            mutant = source.replace(original, change)
            ast = parser.parse_source(compiled, mutant, surface=True)
            failure = model_check.check(mutant, ast, machine)
            witness = cast("dict[str, Json]", failure["counterexample"])
            ensure(failure["status"] == "counterexample" and witness["always"] == expected, str(failure))
            raw = model_check.trace_bytes(mutant, ast, machine, failure)
            if raw is None:
                raise AssertionError("missing event counterexample")
            replayed = model_check.replay(mutant, ast, machine, raw)
            ensure(replayed["status"] == "counterexample" and replayed["always"] == expected, str(replayed))
            with raises(ValueError, msg="accepted another source revision's recording"):
                model_check.replay(source, parsed, machine, raw)

        cycle = b"""module Edges;
machine Edge always Sticky: !old(live) || live
{
    state bool live = false;
    transition Flip() { next live = !live; }
}
"""
        cycle_tree = parser.parse_source(compiled, cycle, surface=True)
        failure = model_check.check(cycle, cycle_tree, "Edge")
        witness = cast("dict[str, Json]", failure["counterexample"])
        ensure(witness["always"] == "Sticky" and len(cast("list[Json]", witness["trace"])) == 3,
               f"edge back to initial state was skipped: {failure}")
        bad = cycle.replace(b"always", b"invariant")
        with raises(HoldFastError, msg="ordinary invariant read a previous state"):
            model_check.check(bad, parser.parse_source(compiled, bad, surface=True), "Edge")


def _event_recording() -> None:
    source, parsed = _swap(_binary("!=", _variable("left"), _variable("right")))
    initial = {"left": 1, "right": 2, "kept": True}
    after = {"left": 2, "right": 1, "kept": True}

    def recording(action: str, state: dict[str, int]) -> bytes:
        return json.dumps({"machine": "Demo", "source_sha256": parsed["source_sha256"], "trace": [
            {"action": None, "state": initial}, {"action": action, "state": state},
        ]}).encode()

    with tempfile.TemporaryDirectory() as directory:
        path, events = Path(directory) / "source.hf", Path(directory) / "trace.json"
        path.write_bytes(source)
        with (patch.object(parser, "cached_build", return_value=nullcontext(object())),
              patch.object(parser, "parse_source", return_value=parsed)):
            for state, expected in ((after, "prefix-checked"), (initial, "mismatch"),
                                    ({**after, "kept": 1}, "mismatch")):
                raw = recording("Swap", state)
                events.write_bytes(raw)
                code, output, errors = _invoke(path, "Demo", "--trace", str(events))
                ensure(not errors and code == int(expected == "mismatch") and json.loads(output)["status"] == expected,
                       f"replay failed: {output} {errors}")
                ensure(events.read_bytes() == raw, "replay modified the recording")
            with raises(ValueError, msg="replayed unknown action"):
                model_check.replay(source, parsed, "Demo", recording("Unknown", after))
            repeated = json.loads(recording("Swap", after))
            repeated["trace"].append(repeated["trace"][-1])
            result = model_check.replay(source, parsed, "Demo", json.dumps(repeated).encode())
            ensure(result["status"] == "mismatch" and result["reason"] == "disabled-action"
                   and result["index"] == 2, f"disabled action escaped replay: {result}")
            with patch.object(model_check, "MAX_TRACE_BYTES", 1), raises(ValueError, msg="unbounded recording"):
                model_check.replay(source, parsed, "Demo", recording("Swap", after))
            with patch.object(model_check, "MAX_WORK", 0):
                result = model_check.replay(source, parsed, "Demo", recording("Swap", after))
            ensure(result["status"] == "incomplete", f"budget failure issued a verdict: {result}")


def _progress_exhaustive() -> None:
    from musil import Graph
    from musil.liveness import check_liveness_of

    def goal(state: int) -> bool:
        return state == 2

    names = ("A", "B")
    assumptions = [
        model_check.Progress("pending=true", "done=true",
                             weak_fair=tuple(name for name, mode in zip(names, modes, strict=True) if mode == "weak"),
                             strong_fair=tuple(name for name, mode in zip(names, modes, strict=True) if mode == "strong"))
        for modes in product(("none", "weak", "strong"), repeat=2)
    ]
    # Reset reaches both pending states and the terminal goal. Each action can be disabled
    # or lead to any of those three states, independently in each pending state.
    for targets in product((None, 0, 1, 2), repeat=4):
        edges: model_check._Graph = {3: (("A", 0), ("B", 1), ("Finish", 2)), 2: ()}
        for state in (0, 1):
            edges[state] = tuple((name, target) for i, name in enumerate(names)
                                 if (target := targets[2 * state + i]) is not None)
        graph = Graph((3,), tuple(edges), edges)
        for triggers in ({0}, {1}, {0, 1}):
            for query in assumptions:
                expected = model_check._small_progress_holds(edges, query, triggers.__contains__, goal)
                result = check_liveness_of(graph, goal=goal, leadsto_from=triggers.__contains__,
                                           fair=query.weak_fair, fair_strong=query.strong_fair)
                ensure(not result.truncated and result.ok is expected,
                       f"progress disagreement on {edges}, {triggers}, {query}: expected {expected}, got {result}")


def _progress_repeated_state() -> None:
    from musil import LivenessResult

    source, tree = _machine(
        _boolean(True), (("done", "bool", _boolean(False)),),
        (("A", None, ()), ("B", None, ()), ("Finish", None, (("done", _boolean(True)),))),
    )
    # Neither self-loop alone is fair. Alternating them forever is a fair pending execution.
    query = model_check.Progress("done=false", "done=true", weak_fair=("A",), strong_fair=("B",))
    result = model_check.check(source, tree, "Demo", progress=query)
    failure = cast("dict[str, Json]", result["counterexample"])
    trace = cast("list[Json]", failure["trace"])
    ensure(result["status"] == "counterexample" and failure["cycle_start"] == 0
           and {step["action"] for step in trace[1:] if isinstance(step, dict)} == {"A", "B"},
           f"missed a fair walk requiring both self-loops: {result}")
    raw = model_check.trace_bytes(source, tree, "Demo", result)
    ensure(raw is not None and json.loads(raw)["trace"] == trace, "dropped the cycle from the saved prefix")
    with patch("musil.liveness.check_liveness_of", return_value=LivenessResult[int](ok=True, states_explored=2)):
        result = model_check.check(source, tree, "Demo", progress=query)
    ensure(result["status"] == "incomplete" and result["reason"] == "progress-disagreement",
           f"accepted false success for a fair infinite execution: {result}")


def _progress_fairness() -> None:
    from musil import LivenessResult, Step

    source, tree = _machine(
        _boolean(True), (("ready", "bool", _boolean(True)), ("done", "bool", _boolean(False))),
        (("Toggle", None, (("ready", _binary("==", _variable("ready"), _boolean(False))),)),
         ("Finish", _variable("ready"), (("done", _boolean(True)),))),
    )
    weak = model_check.Progress("ready=true", "done=true", weak_fair=("Finish",))
    outcome = model_check.check(source, tree, "Demo", progress=weak)
    failure = cast("dict[str, Json]", outcome["counterexample"])
    ensure(outcome["status"] == "counterexample" and failure["cycle_start"] == failure["trigger_index"] == 0
           and failure["fairness"] == {"Finish": {"enabled_steps": 1, "taken_steps": 0}},
           f"weak fairness forced a transition enabled only intermittently: {outcome}")
    strong = model_check.Progress("ready=true", "done=true", strong_fair=("Finish",))
    result = model_check.check(source, tree, "Demo", progress=strong)
    ensure(result["status"] == "progress-checked" and result["states"] == 4
           and cast("dict[str, Json]", result["progress"])["independent_check"] is True,
           f"strong fairness missed an intermittent action: {result}")
    for bound in ("MAX_CROSSCHECK_STATES", "MAX_CROSSCHECK_EDGES"):
        with patch.object(model_check, bound, 1):
            result = model_check.check(source, tree, "Demo", progress=strong)
        ensure(result["status"] == "progress-checked"
               and cast("dict[str, Json]", result["progress"])["independent_check"] is None,
               f"reported an independent verdict beyond {bound}: {result}")
    unfair = LivenessResult(ok=False, states_explored=4, kind="fair-cycle", stem=(Step("<init>", 1),),
                            cycle=(Step("Toggle", 0), Step("Toggle", 1)))
    with patch("musil.liveness.check_liveness_of", return_value=unfair), raises(
            RuntimeError, msg="accepted an unfair cycle as a progress counterexample"):
        model_check.check(source, tree, "Demo", progress=strong)
    truncated = LivenessResult[int](ok=True, states_explored=4, truncated=True)
    with patch("musil.liveness.check_liveness_of", return_value=truncated):
        result = model_check.check(source, tree, "Demo", progress=strong)
    ensure(result["status"] == "incomplete", f"truncated analysis gave a progress verdict: {result}")
    with patch.object(model_check, "replay", return_value={"status": "mismatch"}), raises(
            RuntimeError, msg="reported an unconfirmed progress failure"):
        model_check.check(source, tree, "Demo", progress=weak)
    for bound, reason in (("MAX_TRACE_BYTES", "trace-limit"), ("MAX_PROGRESS_EDGES", "progress-edge-limit")):
        with patch.object(model_check, bound, 1):
            capped = model_check.check(source, tree, "Demo", progress=weak)
        ensure(capped["status"] == "incomplete" and capped["reason"] == reason,
               f"progress verdict survived {bound}: {capped}")


def _progress_traps() -> None:
    from musil import LivenessResult

    source, tree = _machine(
        _boolean(True), (("x", "u8", _natural(0)),),
        (("Stop", _binary("==", _variable("x"), _natural(0)), (("x", _natural(1)),)),),
    )
    query = model_check.Progress("x=0", "x=2", weak_fair=("Stop",))
    result = model_check.check(source, tree, "Demo", progress=query)
    ensure(result["status"] == "counterexample" and result["counterexample"] == {
        "trigger_index": 0, "cycle_start": None, "fairness": {},
        "trace": [{"action": None, "state": {"x": 0}}, {"action": "Stop", "state": {"x": 1}}],
    }, f"missing maximal finite counterexample: {result}")
    with patch("musil.liveness.check_liveness_of", return_value=LivenessResult[int](ok=True, states_explored=2)):
        result = model_check.check(source, tree, "Demo", progress=query)
    ensure(result["status"] == "incomplete" and result["reason"] == "progress-disagreement",
           f"accepted false success for a terminal pending state: {result}")
    for trigger, goal, expected in (("x=2", "x=0", "unreachable-trigger"), ("x=1", "x=1", "progress-checked")):
        result = model_check.check(source, tree, "Demo", progress=model_check.Progress(trigger, goal))
        ensure(result["status"] == expected, f"vacuous or immediate response misclassified: {result}")

    source, tree = _swap(_boolean(True))
    query = model_check.Progress("left=1", "left=3", weak_fair=("Swap", "Idle"))
    result = model_check.check(source, tree, "Demo", progress=query)
    failure = cast("dict[str, Json]", result["counterexample"])
    ensure(result["status"] == "counterexample" and failure["trigger_index"] == 0
           and failure["cycle_start"] == 1 and failure["fairness"] == {
               "Swap": {"enabled_steps": 0, "taken_steps": 0}, "Idle": {"enabled_steps": 1, "taken_steps": 1},
           }, f"closed trap did not yield a fair, replayed cycle: {result}")


def _progress_command() -> None:
    source, tree = _swap(_boolean(True))
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "model.hf"
        path.write_bytes(source)
        options = ("--leads-to", "left=1", "left=2")
        with (patch.object(parser, "cached_build", return_value=nullcontext(object())),
              patch.object(parser, "parse_source", return_value=tree)):
            for extra, code, status in (((), 1, "counterexample"), (("--max-states", "1"), 2, "incomplete"),
                                        (("--strong-fair", "Swap"), 0, "progress-checked")):
                actual, out, errors = _invoke(path, "Demo", *options, *extra)
                ensure(actual == code and not errors and json.loads(out)["status"] == status,
                       f"wrong progress status: {out} {errors}")
            for wrong in (("--leads-to", "left=256", "left=2"), ("--leads-to", "kept=1", "left=2"),
                          ("--leads-to", "other=1", "left=2"), (*options, "--weak-fair", "Missing"),
                          (*options, "--weak-fair", "Swap", "--strong-fair", "Swap")):
                code, out, errors = _invoke(path, "Demo", *wrong)
                ensure(code == 1 and not out and bool(errors), f"invalid progress query accepted: {wrong}")
            for wrong in (("--weak-fair", "Swap"), (*options, "--observer", "exe"), (*options, "--trace", "record")):
                with raises(SystemExit, msg=f"incompatible progress options accepted: {wrong}"):
                    _invoke(path, "Demo", *wrong)


def _copy_progress() -> None:
    path = TOOLS.parent / "examples/copy_history.hf"
    request = ("--leads-to", "published=1", "firstOutcomes=1")
    code, out, errors = _invoke(path, "CopyHistory", *request)
    ensure(code == 1 and not errors, f"copy starvation not reported: {out} {errors}")
    result = json.loads(out)
    witness = result["counterexample"]
    trace = witness["trace"]
    cycle = witness["cycle_start"]
    ensure(result["status"] == "counterexample" and trace[witness["trigger_index"]]["state"]["published"] == 1
           and {step["action"] for step in trace[cycle + 1:]} == {"Borrow", "Release"}
           and trace[cycle]["state"] == trace[-1]["state"] and trace[-1]["state"]["firstOutcomes"] == 0,
           f"unexpected starvation witness: {result}")
    code, out, errors = _invoke(path, "CopyHistory", *request, "--weak-fair", "Deliver")
    ensure(code == 0 and not errors, f"weak delivery fairness failed: {out} {errors}")
    result = json.loads(out)
    ensure(result["status"] == "progress-checked" and (result["states"], result["transitions"]) == (49, 86)
           and result["progress"]["trigger_states"] == 16 and result["progress"]["weak_fair"] == ["Deliver"],
           f"copy progress report lost the graph or assumption: {result}")


def _observe_swap(actions: tuple[str, ...], _limit: int = model_check.MAX_TRACE_BYTES) -> bytes:
    left, right = 1, 2
    rows: list[bytes] = []
    for label in (None, *actions):
        if label in ("Swap", "Alternate"):
            left, right = right, left
        state = {"left": left, "right": right, "kept": True}
        rows.append(json.dumps({"action": label, "state": state}).encode())
    return b"\n".join(rows) + b"\n"


def _edge_coverage() -> None:
    source, parsed = _swap(_boolean(True))
    paths: list[tuple[str, ...]] = []

    def observe(actions: tuple[str, ...], limit: int) -> bytes:
        paths.append(actions)
        return _observe_swap(actions, limit)

    report = model_check.check(source, parsed, "Demo", observer=observe)
    ensure(report["status"] == "edges-checked" and report["checked_edges"] == report["transitions"] == 4
           and report["events"] == 5 and report["runs"] == 4, f"inexact observation coverage: {report}")
    ensure(paths == [("Swap",), ("Alternate",), ("Idle",), ("Swap", "Idle")],
           f"lost a label, loop or first shortest prefix: {paths}")
    repeat = model_check.check(source, parsed, "Demo", observer=_observe_swap)
    ensure(repeat == report, "edge traversal or observation binding changed between runs")
    paths.clear()
    for limit, reason in (("MAX_WORK", "work-limit"), ("MAX_RUNS", "run-limit"),
                          ("MAX_OBSERVATIONS", "observation-limit"), ("MAX_TRACE_BYTES", "trace-limit")):
        with patch.object(model_check, limit, 1):
            result = model_check.check(source, parsed, "Demo", observer=observe)
        ensure(result["status"] == "incomplete" and result["reason"] == reason, str(result))
    capped = model_check.check(source, parsed, "Demo", max_states=1, observer=observe)
    ensure(capped["status"] == "incomplete", "ran the observer despite state exhaustion")
    for (data, tree), status in (
        (_swap(_boolean(False)), "counterexample"),
        (_swap(_boolean(True), (("Never", _boolean(False), ()),)), "unreachable-transitions"),
    ):
        result = model_check.check(data, tree, "Demo", observer=observe)
        ensure(result["status"] == status, f"observer hid a source failure: {result}")
    ensure(not paths, f"ran the observer before checking the model and limits: {paths}")
    with patch.object(model_check, "MAX_OBSERVATIONS", 8):
        partial = model_check.check(source, parsed, "Demo", observer=observe)
    ensure(partial["status"] == "incomplete" and partial["checked_edges"] == 3 and len(paths) == 3,
           f"partial observation produced a verdict: {partial}")
    empty, tree = _machine(_boolean(True), (), ())
    reset = model_check.check(empty, tree, "Demo", observer=lambda actions, _limit: b'{"action":null,"state":{}}'
                              if not actions else b"")
    ensure(reset["status"] == "edges-checked" and reset["runs"] == 1 and reset["events"] == 0,
           f"edgeless machine lost its initial check: {reset}")


def _observer_histories() -> None:
    source, parsed = _swap(_boolean(True))
    paths: list[tuple[str, ...]] = []

    def observe(actions: tuple[str, ...], limit: int) -> bytes:
        paths.append(actions)
        return _observe_swap(actions, limit)

    for depth in (2, 3, 8):
        # From reset, swap at most once. From the other state only Idle remains enabled.
        paths.clear()
        report = model_check.check(source, parsed, "Demo", observer=observe, observer_depth=depth)
        idle = ("Idle",) * depth
        expected = {idle, ("Swap", *idle)}
        expected.update((*idle[:index], name, *idle[index + 1:])
                        for index in range(depth) for name in ("Swap", "Alternate"))
        ensure(set(paths) == expected and len(paths) == len(expected),
               f"missed or duplicated an enabled history at depth {depth}: {paths}")
        ensure(report["status"] == "edges-checked" and report["observer_depth"] == depth
               and report["runs"] == report["checked_sequences"] == len(paths)
               and report["events"] == depth * len(paths) + 1
               and report["checked_edges"] == 4, f"lost observation coverage: {report}")
        repeat = model_check.check(source, parsed, "Demo", observer=_observe_swap, observer_depth=depth)
        ensure(repeat == report, "alternate histories were unstable between runs")

    for invalid in (False, 0, -1, model_check.MAX_OBSERVATIONS + 1):
        with raises(ValueError, msg="accepted invalid observer depth"):
            model_check.check(source, parsed, "Demo", observer=observe, observer_depth=invalid)
    with raises(ValueError, msg="ignored depth without observer"):
        model_check.check(source, parsed, "Demo", observer_depth=2)
    for budget, value, reason in (("MAX_RUNS", 5, "run-limit"), ("MAX_OBSERVATIONS", 18, "observation-limit"),
                                  ("MAX_TRACE_BYTES", 600, "trace-limit")):
        paths.clear()
        with patch.object(model_check, budget, value):
            partial = model_check.check(source, parsed, "Demo", observer=observe, observer_depth=2)
        ensure(partial["status"] == "incomplete" and partial["reason"] == reason
               and partial["runs"] == len(paths) < 6, f"published partial history coverage: {partial}")

    # All paths terminate before the requested depth. Both labels for the
    # same intermediate state must still exercise the last transition.
    value = _variable("count")
    terminal, tree = _machine(_boolean(True), (("count", "u8", _natural(0)),), (
        ("Begin", _binary("==", value, _natural(0)), (("count", _natural(1)),)),
        ("Other", _binary("==", value, _natural(0)), (("count", _natural(1)),)),
        ("End", _binary("<", value, _natural(2)), (("count", _natural(2)),)),
    ))
    paths.clear()

    def finish(actions: tuple[str, ...], _limit: int) -> bytes:
        paths.append(actions)
        values = {None: 0, "Begin": 1, "Other": 1, "End": 2}
        return b"\n".join(json.dumps({"action": name, "state": {"count": values[name]}}).encode()
                          for name in (None, *actions))

    result = model_check.check(terminal, tree, "Demo", observer=finish, observer_depth=4)
    ensure(result["status"] == "edges-checked" and result["checked_edges"] == 4
           and result["checked_sequences"] == 0 and len(paths) == 3
           and set(paths) == {("Begin", "End"), ("Other", "End"), ("End",)},
           f"terminal run omitted or duplicated: {paths}")


def _edge_failures() -> None:
    source, parsed = _swap(_boolean(True))
    first = _observe_swap(("Swap",))
    for raw, reason, index in (
        (b"", "missing-step", 0), (_observe_swap(()), "missing-step", 1),
        (_observe_swap(("Swap", "Idle")), "extra-step", 2),
        (_observe_swap(("Alternate",)), "action", 1), (first.replace(b"true", b"1", 1), "state", 0),
    ):
        result = model_check.check(source, parsed, "Demo", observer=lambda _actions, _limit, data=raw: data)
        ensure(result["status"] == "mismatch" and result["reason"] == reason and result["index"] == index,
               f"accepted an incomplete or substituted observation: {result}")

    def corrupt_prefix(actions: tuple[str, ...], limit: int) -> bytes:
        rows = _observe_swap(actions, limit).splitlines()
        if len(actions) == 2:
            rows[1] = rows[1].replace(b"true", b"false")
        return b"\n".join(rows)

    failure = model_check.check(source, parsed, "Demo", observer=corrupt_prefix)
    ensure(failure["status"] == "mismatch" and failure["index"] == 1 and failure["actions"] == ["Swap", "Idle"],
           f"missed a transient prefix failure: {failure}")
    recording = cast("dict[str, Json]", failure["recording"])
    raw = model_check.trace_bytes(source, parsed, "Demo", failure)
    if raw is None:
        raise AssertionError("missing observer mismatch")
    result = model_check.replay(source, parsed, "Demo", raw)
    ensure(len(cast("list[Json]", recording["trace"])) == 2 and result["status"] == "mismatch"
           and result["index"] == 1 and result["expected"] == failure["expected"], str(result))
    with raises(ValueError, msg="accepted a duplicate field in the observer's output"):
        model_check.check(source, parsed, "Demo", observer=lambda *_: b'{"action":null,"state":{},"state":{}}')
    with patch.object(model_check, "MAX_OBSERVER_BYTES", len(first)):
        result = model_check.check(source, parsed, "Demo", observer=_observe_swap)
    ensure(result["status"] == "incomplete" and result["checked_edges"] == 1, str(result))

    def timeout(_actions: tuple[str, ...], _limit: int) -> bytes:
        raise subprocess.TimeoutExpired("test", 1)

    result = model_check.check(source, parsed, "Demo", observer=timeout)
    ensure(result["status"] == "incomplete" and result["reason"] == "observer-timeout", str(result))


def _observer_process_limits() -> None:
    if sys.platform == "win32":
        raise RuntimeError("observer executables run in the guest")
    source, parsed = _swap(_boolean(True))
    first = _observe_swap(("Swap",)).decode()
    with tempfile.TemporaryDirectory() as tmp:
        observer = Path(tmp) / "observer"
        for body, expected, checked in (
            ("printf '%1025s' x", "trace-limit", 0),
            (f"read action\nif [ \"$action\" = Swap ]; then printf '%s' '{first}'; exit 0; fi\n"
             "printf '%1024s' x", "trace-limit", 1),
            ("exec 1>&-", "observer-timeout", 0),
        ):
            observer.write_text(f'#!/bin/sh\necho $$ > "$0.pid"\n{body}\nexec sleep 10\n', encoding="utf-8")
            observer.chmod(0o700)
            with (patch.object(model_check, "MAX_TRACE_BYTES", 1024),
                  patch.object(model_check, "MAX_OBSERVER_BYTES", 1024),
                  patch.object(model_check, "OBSERVER_TIMEOUT", 1)):
                result = model_check.conform(source, parsed, "Demo", observer)
            ensure(result["status"] == "incomplete" and result["reason"] == expected
                   and result["checked_edges"] == checked, f"observer ran past its budget: {result}")
            pid = int(observer.with_suffix(".pid").read_text(encoding="utf-8"))
            with raises(ChildProcessError, msg="observer was left running or unreaped"):
                os.waitpid(pid, os.WNOHANG)


def cases() -> list[Case]:
    return [Case("simultaneous transition writes, closure and exact search limit", _reachable_states),
            Case("exact frontier profiles, work limits and dense and wide predecessors", _frontiers),
            Case("frontier width and search work at equal state counts", _frontier_widths, slow=True),
            Case("complete reachability refuses never-enabled transitions", _transition_coverage),
            Case("shortest deterministic and initial-state witnesses", _witnesses),
            Case("work and witness output budgets report incomplete search", _search_limits),
            Case("declaration and disabled-transition refusals", _static_refusals),
            Case("out-of-range arithmetic refusal", _arithmetic_refusal),
            Case("finite model command dispatch and verdicts", _command),
            Case("state queries, shortest witnesses, self-loops and bounded replay", _state_queries),
            Case("state query CLI verdicts, mode and predicate checks", _query_command),
            Case("arena cancellation, reset refusal and stranded grant", _arena_queries, lane="toolchain"),
            Case("strict event snapshot replay and command status", _event_recording),
            Case("exhaustive progress verdicts on small labeled graphs", _progress_exhaustive),
            Case("fair recurring walk requiring two self-loops", _progress_repeated_state),
            Case("progress under weak and strong fairness and replay limits", _progress_fairness),
            Case("terminal and recurring progress failures and trigger coverage", _progress_traps),
            Case("progress command modes and typed predicate refusals", _progress_command),
            Case("copy history starvation and weak delivery fairness", _copy_progress, lane="toolchain"),
            Case("observe every reachable labeled edge from a fresh reset", _edge_coverage),
            Case("cover alternate histories, cycles and terminal prefixes within observer limits", _observer_histories),
            Case("reject incomplete observations and replay the first bad snapshot", _edge_failures),
            Case("stop and reap observers on run, campaign and time limits", _observer_process_limits, lane="guest"),
            Case("always clauses on every edge and copy history mutations", _event_history, lane="toolchain"),
            Case("native finite arena model and late-completion control", _native_command, lane="toolchain"),
            Case("native explicit u8 and conditional evaluation", _native_arithmetic, lane="toolchain")]
