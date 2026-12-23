# SPDX-License-Identifier: Apache-2.0
"""Exercise [static append bindings](../../docs/language/application-profile.md#testing-recovery-across-providers)."""

import json
import subprocess
import sys
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tests.fixtures import append_bindings as host
from tests.fixtures import append_trial as trial
from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_hosted_recovery import _RESTART
from toolchain import packages
from toolchain import static_services as services
from toolchain.ast import HoldFastError
from toolchain.hashing import sha256_bytes

INDEPENDENT_CASES = True


def _observations(provider: services.Provider, result: host.Observation, database: Path | None) -> None:
    ensure(result.prefix == trial.PREFIX, f"{provider.name} changed the starting prefix")
    ensure(result.results == trial.EXPECTED[provider.name], f"{provider.name} returned {result.results}")
    ensure(result.final == trial.FINAL, f"{provider.name} duplicated or changed a record")
    if database is not None:
        restart = subprocess.run(
            [sys.executable, "-c", _RESTART, str(database)],
            cwd=TOOLS, capture_output=True, text=True, check=False, timeout=15,
        )
        ensure(restart.returncode == 0, f"restart recovery failed: {restart.stderr}")
        ensure(host.records(database) == trial.FINAL, "restart recovery changed durable records")


def _host_sqlite() -> None:
    for provider in (services.SQLITE, services.LOST_REPLY):
        with TemporaryDirectory() as tmp:
            database = Path(tmp) / "events.db"
            program = host.compose([provider])
            result = host.execute(provider, program.commands, database)
            _observations(provider, result, database)


def _locked_providers() -> None:
    locks: set[str] = set()
    callers: set[str] = set()
    for provider in (services.MEMORY, services.SQLITE, services.LOST_REPLY):
        with TemporaryDirectory() as tmp:
            workspace = Path(tmp)
            locked = services.lock(host.ROOT, workspace, host.compose([provider]))
            database = None if provider == services.MEMORY else workspace / "events.db"
            replay = host.replay(workspace, locked, provider, database)
            ensure(replay.evidence.lock_sha256 == sha256_bytes(locked), "unbound trial result")
            locks.add(replay.evidence.lock_sha256)
            callers.add(json.loads(locked)["packages"]["caller"]["instance"])
            _observations(provider, replay.observation, database)
    ensure(len(locks) == 3 and len(callers) == 1, "compositions reused a lock or changed the caller")


def _provider_refusals() -> None:
    for choices, reason in (
        ([], "missing provider"),
        ([services.MEMORY, services.SQLITE], "ambiguous providers"),
        ([replace(services.MEMORY, recover=services.SQLITE.recover)], "mixed operation bindings"),
        ([replace(services.SQLITE, exits=trial.EXITS - {"store-returned"})], "weaker resource"),
        ([replace(services.MEMORY, max_attempts=2)], "single attempt"),
    ):
        with raises(ValueError) as refusal:
            host.compose(choices)
        ensure(reason in str(refusal.exception), str(refusal.exception))
    memory = host.compose([services.MEMORY])
    sqlite = host.compose([services.SQLITE])
    for provider, commands, database, reason in (
        (services.MEMORY, sqlite.commands, None, "frozen input"),
        (services.MEMORY, memory.commands, Path("unused.db"), "memory provider"),
        (services.SQLITE, sqlite.commands, None, "no database authority"),
    ):
        with raises(ValueError) as refusal:
            host.execute(provider, commands, database)
        ensure(reason in str(refusal.exception), str(refusal.exception))


def _source_changes() -> None:
    original = host.compose([services.MEMORY])
    with TemporaryDirectory() as tmp, patch.object(host, "FIXTURES", Path(tmp)):
        for source in (original.types, original.caller, original.host):
            (Path(tmp) / source.name).write_bytes(source.read_bytes())
        baseline = host.compose([services.MEMORY])
        ensure(baseline.inputs == original.inputs, "moving unchanged sources changed their identity")
        for source in (baseline.types, baseline.caller, baseline.host):
            before = source.read_bytes()
            source.write_bytes(before + b"\n")
            ensure(host.compose([services.MEMORY]) != baseline, f"missed a change to {source.name}")
            source.write_bytes(before)


def _memory_only() -> None:
    memory = host.compose([services.MEMORY])
    denied = AssertionError("the in-memory caller used a live service")
    with (
        patch("sqlite3.connect", side_effect=denied), patch("builtins.open", side_effect=denied),
        patch("io.open", side_effect=denied), patch("time.time", side_effect=denied),
        patch("socket.socket", side_effect=denied),
    ):
        result = host.execute(services.MEMORY, memory.commands, None)
    _observations(services.MEMORY, result, None)


def _stale_lock_and_helpers() -> None:
    with TemporaryDirectory() as tmp:
        workspace = Path(tmp)
        memory = host.compose([services.MEMORY])
        locked = services.lock(host.ROOT, workspace, memory)
        with raises(ValueError) as rejected:
            services.check(host.ROOT, workspace, locked, replace(memory, inputs=b"other requests"),
                           policy=host.trial_policy(locked, services.MEMORY))
        ensure("stale provider configuration" in str(rejected.exception), str(rejected.exception))
        with raises(ValueError) as wrong:
            host.replay(workspace, locked, services.SQLITE, workspace / "events.db")
        ensure("stale provider lock" in str(wrong.exception), str(wrong.exception))
        ensure(not (workspace / "events.db").exists(), "stale binding reached a live provider")
        source = workspace / "binding" / "memory" / "module.hf"
        source.write_bytes(source.read_bytes().replace(
            b"private Command Append(Nat request) => Host.MemoryAppend(request);",
            b"private Command Hidden(Nat x) => Host.SQLiteAppend(x);\n"
            b"private Command Append(Nat request) {\n"
            b"    let ignored = Hidden(request);\n"
            b"    return Host.MemoryAppend(request);\n}",
        ))
        with raises(ValueError) as stale:
            host.replay(workspace, locked, services.MEMORY, None)
        ensure("stale package lock" in str(stale.exception), str(stale.exception))
        path = workspace / "lock.json"
        packages.lock_package(host.ROOT, workspace, "binding", "memory", path)
        with raises(ValueError) as swapped:
            host.replay(workspace, locked, services.MEMORY, None)
        ensure("stale provider lock" in str(swapped.exception), str(swapped.exception))
        with raises(HoldFastError) as hidden:
            host.replay(workspace, path.read_bytes(), services.MEMORY, None)
        ensure("transitively invokes 'SQLiteAppend'" in hidden.exception.message, hidden.exception.message)

        source.write_bytes(memory.source().replace(
            b"Recover(Nat request) => Host.MemoryRecover(request);",
            b"Recover(bool request) => Host.MemoryRecover(0);",
        ))
        packages.lock_package(host.ROOT, workspace, "binding", "memory", path)
        with raises(HoldFastError) as signature:
            host.replay(workspace, path.read_bytes(), services.MEMORY, None)
        ensure(signature.exception.kind == "type" and "not definitionally equal" in signature.exception.message,
               signature.exception.message)


def _schedule_mismatch() -> None:
    with TemporaryDirectory() as tmp:
        workspace = Path(tmp)
        memory = host.compose([services.MEMORY])
        wrong = replace(memory, commands=(*memory.commands[:-1], (services.MEMORY.append, 1)))
        locked = services.lock(host.ROOT, workspace, wrong)
        with raises(AssertionError) as refused:
            services.check(host.ROOT, workspace, locked, wrong, policy=host.trial_policy(locked, services.MEMORY))
        ensure("eq_refl" in str(refused.exception), str(refused.exception))
        policy = workspace / "binding" / "memory" / packages.MANIFEST
        policy.write_bytes(policy.read_bytes().split(b"[policy]")[0])
        path = workspace / "lock.json"
        packages.lock_package(host.ROOT, workspace, "binding", "memory", path)
        with raises(ValueError) as missing:
            services.check(host.ROOT, workspace, path.read_bytes(), wrong,
                           policy=host.trial_policy(locked, services.MEMORY))
        ensure("missing live service prohibition" in str(missing.exception), str(missing.exception))


def _missing_authority() -> None:
    with TemporaryDirectory() as tmp:
        workspace = Path(tmp)
        provider = services.LOST_REPLY
        locked = services.lock(host.ROOT, workspace, host.compose([provider]))
        database = workspace / "events.db"
        policy = host.trial_policy(locked, provider)
        ensure({g.name for g in policy.foreign_grants} == {"OpenStore", "Append", "Recover", "DropReply"},
               str(policy.foreign_grants))
        for missing in policy.foreign_grants:
            partial = replace(policy, foreign_grants=tuple(g for g in policy.foreign_grants if g != missing))
            with raises(ValueError) as failure:
                host.replay(workspace, locked, provider, database, policy=partial)
            ensure(missing.describe() in str(failure.exception), str(failure.exception))
            ensure(not database.exists(), "partial authority opened the database")
        path = workspace / "host/v1/assumptions.json"
        path.write_bytes(path.read_bytes().replace(b"sqlite3.connect", b"other.connect"))
        lock = workspace / "lock.json"
        packages.lock_package(host.ROOT, workspace, "binding", provider.name, lock)
        with raises(ValueError) as changed:
            host.replay(workspace, lock.read_bytes(), provider, database)
        ensure("host authority declarations differ" in str(changed.exception) and not database.exists(),
               str(changed.exception))


def cases() -> list[Case]:
    return [
        Case("static service provider selection and authority", _provider_refusals),
        Case("native and callback grants precede host execution", _missing_authority, lane="toolchain"),
        Case("recheck original HoldFast provider sources by content", _source_changes),
        Case("deterministic recovery without live host operations", _memory_only),
        Case("SQLite replay with and without acknowledgement loss", _host_sqlite, lane="host"),
        Case("missing policy and wrong request in a relocked schedule", _schedule_mismatch, lane="toolchain"),
        Case("locked service schedule and recovery across three providers", _locked_providers, lane="toolchain"),
        Case("stale lock and hidden SQLite callback refusal", _stale_lock_and_helpers, lane="toolchain"),
    ]
