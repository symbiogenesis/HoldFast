# SPDX-License-Identifier: Apache-2.0
"""Independent graded choice outcomes and single-premise refusal controls."""

import json

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import handler_certificate, handler_choice

_FIXTURE = TOOLS / "tests" / "fixtures" / "handler-choice.json"


def _snapshots() -> None:
    spec = json.loads(_FIXTURE.read_bytes())
    simple, source = handler_choice.derive(spec)
    ensure(simple == {
        "calls": 2, "responses": [([False], 3), ([True], 3)],
        "handles": [(0, 4), (1, 5), (1, 6)], "peak": 2, "work": 13,
        "code": [0, 3, 1, 4, 6, 2, 4, 6, 6],
    }, f"wrong packet callback projection {simple}")
    spec.update(domain="NatBound", allowance=4)
    widened, weaker = handler_choice.derive(spec)
    ensure(widened == simple and weaker != source, "changing erased use must recheck and preserve execution")
    spec.update(program=[["call", "dispose"], ["call", "call"]], work=27, last=10, capacity=3)
    nested, _ = handler_choice.derive(spec)
    ensure(nested == {
        "calls": 3, "responses": [([False, False], 3), ([True, False], 3), ([True, True], 3)],
        "handles": [(0, 4), (1, 5), (2, 6), (2, 7), (1, 8), (2, 9), (2, 10)],
        "peak": 3, "work": 27,
        "code": [0, 3, 1, 3, 1, 4, 6, 2, 5, 6, 6, 2, 3, 1, 4, 6, 2, 4, 6, 6, 6],
    }, f"nested choices lost an arm or clone identity {nested}")
    spec.update(program="dispose", domain="NatExact", allowance=0, work=3, capacity=1, last=4)
    dropped, _ = handler_choice.derive(spec)
    ensure(dropped["calls"] == 0 and dropped["work"] == 3, "disposal did not consume its own work")


def _refusals() -> None:
    spec = json.loads(_FIXTURE.read_bytes())
    for key, value, expected in (
        ("allowance", 1, "2 calls"), ("allowance", 3, "2 calls"),
        ("domain", "Presence", "NatExact or NatBound"),
        ("work", 12, "work 13"), ("capacity", 1, "depth 1"),
        ("last", 5, "invocation 6"), ("scope", [], "outside lexical"),
        ("first", 2, "overlaps"), ("outside", [["token", 1], ["packet", 1]], "overlaps"),
        ("snapshot", [1, 256], "snapshot byte"), ("allowance", True, "natural"),
    ):
        with raises(ValueError) as rejected:
            handler_choice.derive(spec | {key: value})
        ensure(expected in str(rejected.exception), f"wrong refusal {rejected.exception}")
    for kind in ("token", "packet", "verdict", "loan"):
        hidden = {"kind": "cell", "resources": [[kind, 1]]}
        with raises(ValueError) as rejected:
            handler_choice.derive(spec | {"capture": [*spec["capture"], hidden]})
        ensure(f"Dup refuses transitive {kind}" in str(rejected.exception), "hidden owner escaped Dup")


def _replay() -> None:
    report = handler_choice.qualify(TOOLS.parent, _FIXTURE)
    ensure(report["rocqchk_axioms"] == [] and report["calls"] == 2, f"wrong replay {report}")
    raw, digest = handler_certificate.read(_FIXTURE)
    _, witness = handler_choice.derive(raw)
    changed = witness.replace("0; 3; 1; 4", "0; 3; 2; 4")
    ensure(changed != witness, "missing false-arm instruction")
    with raises(RuntimeError) as rejected:
        handler_certificate.audit(TOOLS.parent, handler_choice.UNITS, ("HandlerWitness.compiled",), changed, digest)
    ensure("HandlerWitness.v failed" in str(rejected.exception), f"unexpected control failure {rejected.exception}")


def cases() -> list[Case]:
    return [
        Case("nested choices account for both callbacks, disposal and slot reuse", _snapshots),
        Case("choice rejects hidden owners, exhausted incarnations and stale work", _refusals),
        Case("Rocq proves graded callback execution and fresh frame separation", _replay, lane="toolchain"),
    ]
