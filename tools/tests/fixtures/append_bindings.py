# SPDX-License-Identifier: Apache-2.0
"""Host adapters for the [frozen recovery trial](../../../docs/language/application-profile.md#testing-recovery-across-providers)."""

import json
import sqlite3
import sys
from collections.abc import Callable, Sequence
from contextlib import closing
from dataclasses import dataclass
from pathlib import Path
from typing import cast

from tests.fixtures import append_trial as trial
from tests.fixtures import hosted_recovery
from tests.fixtures.hosted_recovery import (
    Cancelled,
    Committed,
    Indeterminate,
    KeyConflict,
    open_provider,
)
from toolchain import assurance_presets, packages
from toolchain import static_services as services
from toolchain.hashing import file_sha256
from toolchain.jsonutil import canonical_bytes

ROOT = Path(__file__).resolve().parents[3]
FIXTURES = Path(__file__).parent
type Result = Committed | Indeterminate | KeyConflict | Cancelled | None
type Operation = Callable[[str, bytes], Result]
type Rows = tuple[tuple[int, str, bytes], ...]


def _schedule(provider: services.Provider) -> services.Schedule:
    methods = {"Append": provider.append, "Recover": provider.recover}
    return tuple((methods[operation], request) for operation, request in trial.CALLS)


def compose(candidates: Sequence[services.Provider]) -> services.Composition:
    provider = services.select(candidates)
    if provider.faults != trial.FAULTS[provider.name] or provider.exits != trial.EXITS:
        raise ValueError("provider does not implement the frozen recovery contract")
    types = FIXTURES / "append_types.hf"
    caller = FIXTURES / "append_caller.hf"
    host = FIXTURES / "append_host.hf"
    inputs = canonical_bytes({
        "requests": [(key, body.hex()) for key, body in trial.REQUESTS],
        "calls": trial.CALLS,
        "sources": {path.name: file_sha256(path) for path in (types, caller, host)},
        "adapters": {
            path.name: file_sha256(path)
            for path in (Path(__file__), Path(trial.__file__), Path(hosted_recovery.__file__))
        },
        "sqlite": None if provider == services.MEMORY else {
            "version": sqlite3.sqlite_version,
            "extension": file_sha256(Path(sys.modules["_sqlite3"].__file__ or sys.executable)),
            "wrapper": file_sha256(Path(sqlite3.__file__)),
        },
    })
    return services.Composition(provider, types, caller, host, inputs, _schedule(provider))


class MemoryStore:
    def __init__(self) -> None:
        self.rows: dict[str, tuple[int, bytes]] = {}

    def recover(self, key: str, body: bytes) -> Committed | KeyConflict | None:
        if key not in self.rows:
            return None
        event, original = self.rows[key]
        return Committed(event) if body == original else KeyConflict()

    def append(self, key: str, body: bytes) -> Committed | KeyConflict:
        previous = self.recover(key, body)
        if previous is not None:
            return previous
        event = len(self.rows) + 1
        self.rows[key] = (event, body)
        return Committed(event)


def _drop_first_ack(append: Operation) -> Operation:
    dropped = False

    def submit(key: str, body: bytes) -> Result:
        nonlocal dropped
        reply = append(key, body)
        if isinstance(reply, Committed) and not dropped:
            dropped = True
            return Indeterminate(key)
        return reply

    return submit


def records(database: Path) -> Rows:
    with closing(sqlite3.connect(database)) as db:
        return cast("Rows", tuple(db.execute(
            "SELECT e.id, r.key, e.contents FROM effects e "
            "LEFT JOIN requests r ON e.id = r.effect ORDER BY e.id",
        )))


@dataclass(frozen=True)
class Observation:
    prefix: Rows
    results: tuple[Result, ...]
    final: Rows


def _exercise(
    provider: services.Provider, commands: services.Schedule, append: Operation, recover: Operation,
) -> tuple[Result, ...]:
    operations = {provider.append: append, provider.recover: recover}
    return tuple(operations[code](*trial.REQUESTS[request]) for code, request in commands)


def execute(provider: services.Provider, commands: services.Schedule, database: Path | None) -> Observation:
    provider = services.select([provider])
    if commands != _schedule(provider):
        raise ValueError("host composition differs from the frozen input")
    if provider == services.MEMORY:
        if database is not None:
            raise ValueError("memory provider cannot hold database authority")
        memory = MemoryStore()
        memory.append(*trial.REQUESTS[0])

        def snapshot() -> Rows:
            return tuple((event, key, body) for key, (event, body) in memory.rows.items())

        prefix = snapshot()
        results = _exercise(provider, commands, memory.append, memory.recover)
        return Observation(prefix, results, snapshot())

    if database is None:
        raise ValueError("no database authority")
    with open_provider(database) as store:
        store.append(*trial.REQUESTS[0])
        prefix = records(database)
        append = _drop_first_ack(store.append) if provider == services.LOST_REPLY else store.append
        results = _exercise(provider, commands, append, store.recover)
    return Observation(prefix, results, records(database))


@dataclass(frozen=True)
class Replay:
    evidence: services.CheckedSchedule
    observation: Observation


def trial_policy(expected: bytes, provider: services.Provider) -> assurance_presets.AssurancePolicy:
    """Use the frozen caller's approved lock and independent list of permitted operations."""
    instance = json.loads(expected)["packages"]["host"]["instance"]
    grants = [("callback", "Append"), ("callback", "Recover")]
    if provider in (services.SQLITE, services.LOST_REPLY):
        grants.append(("native", "OpenStore"))
    if provider == services.LOST_REPLY:
        grants.append(("callback", "DropReply"))
    return assurance_presets.parse_policy({
        "preset": "safe",
        "foreign_grants": [
            {"path": ["binding", "host"], "kind": kind, "name": name, "instance": instance}
            for kind, name in grants
        ],
    })


def replay(
    workspace: Path, expected: bytes, provider: services.Provider, database: Path | None,
    *, policy: assurance_presets.AssurancePolicy | None = None,
) -> Replay:
    composition = compose([provider])
    evidence = services.check(ROOT, workspace, expected, composition, policy=policy or trial_policy(expected, provider))
    if compose([provider]) != composition:
        raise ValueError("host inputs changed during static checking")
    observation = execute(provider, evidence.commands, database)
    packages.recheck_locked_inputs(ROOT, workspace, workspace / "lock.json", expected)
    if compose([provider]) != composition:
        raise ValueError("host inputs changed during execution")
    return Replay(evidence, observation)
