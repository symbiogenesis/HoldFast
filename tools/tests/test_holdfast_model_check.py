# SPDX-License-Identifier: Apache-2.0
"""Explore checked finite machines through the model checker and parser command."""

import json
import tempfile
from contextlib import nullcontext, redirect_stderr, redirect_stdout
from io import StringIO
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
    _variable,
)
from toolchain import HoldFastError, model_check, parser
from toolchain.cli import holdfast_parser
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
            code, output, diagnostics = _invoke(path, "Demo", "--max-states", "1")
            ensure(code == 2 and not diagnostics and json.loads(output)["status"] == "incomplete",
                   "exhausted CLI search lost its distinct result")
            code, output, diagnostics = _invoke(path, "Other")
            ensure(code == 1 and not output and "Other" in diagnostics, "missing machine lacks a diagnostic")
            source, parsed = _swap(_boolean(True), (("Disabled", _boolean(False), ()),))
            parse.return_value = parsed
            path.write_bytes(source)
            code, output, diagnostics = _invoke(path, "Demo")
            ensure(code == 1 and not diagnostics and json.loads(output)["status"] == "unreachable-transitions",
                   f"unreachable transition lacked a failing verdict: {output} {diagnostics}")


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
        code, output, diagnostics = _invoke(path, "ArenaLifecycle")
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
            raw = json.dumps({"machine": machine, "source_sha256": failure["source_sha256"],
                              "trace": witness["trace"]}).encode()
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


def cases() -> list[Case]:
    return [Case("simultaneous transition writes, closure and exact search limit", _reachable_states),
            Case("complete reachability refuses never-enabled transitions", _transition_coverage),
            Case("shortest deterministic and initial-state witnesses", _witnesses),
            Case("work and witness output budgets report incomplete search", _search_limits),
            Case("declaration and disabled-transition refusals", _static_refusals),
            Case("out-of-range arithmetic refusal", _arithmetic_refusal),
            Case("finite model command dispatch and verdicts", _command),
            Case("strict event snapshot replay and command status", _event_recording),
            Case("always clauses on every edge and copy history mutations", _event_history, lane="toolchain"),
            Case("native finite arena model and late-completion control", _native_command, lane="toolchain"),
            Case("native explicit u8 and conditional evaluation", _native_arithmetic, lane="toolchain")]
