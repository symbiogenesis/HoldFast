# SPDX-License-Identifier: Apache-2.0
"""Exercise projected endpoints independently of application behavior."""

import json
import subprocess
from dataclasses import replace

from tests.fixtures.append_relay import APPEND
from tests.harness import TOOLS, Case, ensure, raises
from toolchain import rocq_cache, session_relay, solver_ledger
from toolchain.session_types import GlobalChoice, GlobalComm, GlobalEnd


def _instructions() -> None:
    table = session_relay.compile_relay(APPEND)
    ensure(tuple(table) == ("Client", "Coordinator", "Worker"), str(table))
    forged = replace(table["Client"][0], send=json.loads("1"))
    with raises(ValueError):
        session_relay.certificate(APPEND, {**table, "Client": (forged, *table["Client"][1:])})
    for role, program in table.items():
        ep = session_relay.Endpoint(program, 1)
        for op in program:
            ensure((op.hop.sender if op.send else op.hop.receiver) == role, str(op))
            for bad in (replace(op, send=not op.send), replace(op, hop=replace(op.hop, payload="Wrong")),
                        replace(op, hop=replace(op.hop, priority=True))):
                with raises(ValueError):
                    ep.step(1, bad)
            with raises(ValueError):
                ep.step(0, op)
            ep.step(1, op)
        with raises(ValueError):
            ep.step(1, program[-1])
        ensure(ep.next_op() is None, "unconsumed instructions")

    for bad in (replace(APPEND, sender="Coordinator"), replace(APPEND, receiver="Worker"),
                replace(APPEND, prio=2), replace(APPEND, prio=-1),
                replace(APPEND, cont=GlobalChoice("Client", "Worker", 2, {})),
                GlobalComm("Client", "Worker", "", 1, GlobalEnd()), GlobalEnd()):
        with raises(ValueError):
            session_relay.compile_relay(bad)


def _proof() -> None:
    path = TOOLS / "rocq/session_relay.v"
    law = path.read_bytes()
    ensure(not solver_ledger.ledger(law.decode()), "unexpected assumption in relay")
    programs = session_relay.compile_relay(APPEND)

    def audit() -> None:
        instance = session_relay.certificate(APPEND, programs)
        solver_ledger.check_kernel_profile(instance)
        axioms, _, _ = rocq_cache.verify_gallina_units(
            [(path.name, law), ("projected.v", instance.encode())],
            audit_imports=("session_relay", "projected"),
            theorem_refs=("Relay.unique_sender", "Relay.ready", "Relay.pending", "Relay.complete",
                          "Relay.prefixes", "Relay.exact_length", "Projected.exact_projection", "Projected.recovery"),
            module_name="Relay", prefix="holdfast-relay-",
        )
        ensure(not axioms, str(axioms))

    try:
        audit()
    except subprocess.CalledProcessError as exc:
        raise AssertionError(str(exc.stderr or exc.stdout)) from exc
    programs["Coordinator"] = programs["Coordinator"][:-1]
    with raises(RuntimeError) as rejected:
        audit()
    ensure("unify" in str(rejected.exception), str(rejected.exception))


def cases() -> list[Case]:
    return [
        Case("refuse stale attempts, forged operations and non-forwarding sessions", _instructions),
        Case("audit every prefix and reject an omitted coordinator reply", _proof, lane="toolchain"),
    ]
