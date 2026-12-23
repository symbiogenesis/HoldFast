# SPDX-License-Identifier: Apache-2.0
"""Compose [static append providers](../../docs/language/application-profile.md#static-service-providers).

A locked caller invokes two callbacks to construct an ordered command schedule.
Before the host receives it, check the package effects and replay equality to
the concrete commands, including their request handles, in the kernel.
"""

import json
import re
from collections.abc import Sequence
from dataclasses import dataclass
from enum import IntEnum
from pathlib import Path
from typing import cast

from toolchain import assurance_presets, packages, release_effects, rocq_cache
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import canonical_bytes


class Action(IntEnum):
    MEMORY_APPEND = 0
    MEMORY_RECOVER = 1
    SQLITE_APPEND = 2
    SQLITE_RECOVER = 3
    DROP_FIRST_REPLY = 4


type Schedule = tuple[tuple[Action, int], ...]
EXITS = frozenset({"store-returned", "replay-key-retained", "conflict-preserves-event"})


@dataclass(frozen=True)
class Provider:
    name: str
    append: Action
    recover: Action
    faults: tuple[str, ...] = ()
    exits: frozenset[str] = EXITS
    max_attempts: int = 1


MEMORY = Provider("memory", Action.MEMORY_APPEND, Action.MEMORY_RECOVER)
SQLITE = Provider("sqlite", Action.SQLITE_APPEND, Action.SQLITE_RECOVER)
LOST_REPLY = Provider("lost-reply", Action.DROP_FIRST_REPLY, Action.SQLITE_RECOVER, ("drop-first-ack-after-commit",))


def select(candidates: Sequence[Provider]) -> Provider:
    if len(candidates) != 1:
        raise ValueError("missing provider" if not candidates else "ambiguous providers")
    provider = candidates[0]
    if not provider.exits.issuperset(EXITS):
        raise ValueError("weaker resource guarantees")
    if provider.max_attempts != 1:
        raise ValueError("provider does not guarantee a single attempt")
    for known in (MEMORY, SQLITE, LOST_REPLY):
        if provider == known:
            return known
    raise ValueError("unknown provider or mixed operation bindings")


@dataclass(frozen=True)
class Composition:
    provider: Provider
    types: Path
    caller: Path
    host: Path
    inputs: bytes
    commands: Schedule

    def configuration(self) -> bytes:
        provider = select([self.provider])
        if any(code not in (provider.append, provider.recover) for code, _ in self.commands):
            raise ValueError("schedule mixes operation bindings")
        if any(type(index) is not int or index < 0 for _, index in self.commands):
            raise ValueError("invalid request handle")
        return canonical_bytes({
            "name": provider.name,
            "operations": [provider.append.name, provider.recover.name],
            "exits": sorted(provider.exits),
            "max_attempts": provider.max_attempts,
            "faults": provider.faults,
            "inputs_sha256": sha256_bytes(self.inputs),
            "commands": self.commands,
            "binder_sha256": file_sha256(Path(__file__)),
            "effects_sha256": file_sha256(Path(release_effects.__file__)),
            "assurance_sha256": file_sha256(Path(assurance_presets.__file__)),
        })

    def assumptions(self) -> bytes:
        """Declare only the host operations selected for this composition."""
        memory = self.provider == MEMORY
        store = "Memory" if memory else "SQLite"
        adapter = "MemoryStore" if memory else "SQLiteAppendProvider"
        entries: list[dict[str, object]] = []

        def require(kind: str, name: str, operation: str, symbol: str, abi: str, clause: str) -> None:
            entries.append({
                "kind": kind, "name": name, "symbol": symbol, "abi": abi, "clause": clause,
                "owner": "append trial", "provenance": "static service binding",
                "declarations": [f"Trial.Host.{operation}"], "implementation": "adapters.json",
            })

        signature = "Python (str, bytes) -> Result"
        require("callback", "Append", store + "Append", adapter + ".append", signature, "one append attempt")
        require("callback", "Recover", store + "Recover", adapter + ".recover", signature, "look up by replay key")
        if not memory:
            require("native", "OpenStore", "SQLiteAppend", "sqlite3.connect", "Python (Path) -> Connection",
                    "open the trial database for append and recovery")
        if self.provider == LOST_REPLY:
            require("callback", "DropReply", "DropFirstReply", "_drop_first_ack.submit", signature,
                    "drop only the first committed reply")
        return canonical_bytes({"assumptions": entries})

    def source(self) -> bytes:
        store = "Memory" if self.provider == MEMORY else "SQLite"
        append = f"Host.{store}Append(request)"
        if self.provider == LOST_REPLY:
            append = f"Host.DropFirstReply({append})"
        return f"""module Trial.Binding;
import Trial.Types {{ Command }};
import Trial.Caller as Client;
import Trial.Host as Host;
private Command Append(Nat request) => {append};
private Command Recover(Nat request) => Host.{store}Recover(request);
public Client.Schedule Exercise() ~> calls(Append, Recover) => Client.Run(Append, Recover);
""".encode()


_LIVE = ("Trial.Host.DropFirstReply", "Trial.Host.SQLiteAppend", "Trial.Host.SQLiteRecover")


def lock(root: Path, workspace: Path, composition: Composition) -> bytes:
    configuration = composition.configuration()
    provider = composition.provider
    release_effects._write_package(
        workspace, "types", "v1", {}, {"Trial.Types": ("module.hf", composition.types.read_bytes())},
    )
    release_effects._write_package(
        workspace, "host", "v1", {"types": "v1"}, {"Trial.Host": ("module.hf", composition.host.read_bytes())},
        extra_inputs={"adapters.json": composition.inputs, "assumptions.json": composition.assumptions()},
    )
    release_effects._write_package(
        workspace, "caller", "v1", {"types": "v1"},
        {"Trial.Caller": ("module.hf", composition.caller.read_bytes())},
    )
    binding = release_effects._write_package(
        workspace, "binding", provider.name, {"caller": "v1", "host": "v1", "types": "v1"},
        {"Trial.Binding": ("module.hf", composition.source())},
    )
    (binding / "target.cfg").write_bytes(configuration)
    if provider == MEMORY:
        with (binding / packages.MANIFEST).open("a", encoding="utf-8") as manifest:
            manifest.write(f"[policy]\nforbid_calls = {json.dumps(_LIVE)}\n")
    path = workspace / "lock.json"
    packages.lock_package(root, workspace, "binding", provider.name, path)
    return path.read_bytes()


def _replay_schedule(gallina: str, commands: Schedule) -> None:
    """Reduce private implementations only for this fully linked composition."""
    [module] = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
    [exercise] = re.findall(r"^Definition (\w+_Exercise) :", gallina, re.MULTILINE)
    [schedule] = set(re.findall(r"\b(\w+_Schedule_ctor)\b", gallina))
    [command] = set(re.findall(r"\b(\w+_Command_ctor)\b", gallina))
    imports = " ".join(re.findall(r"^Opaque (\w+)\.", gallina, re.MULTILINE))
    expected = " ".join(f"({command} {int(code)} {index})" for code, index in commands)
    rocq_cache.replay_gallina(
        "AppendSchedule", gallina,
        f"Import {module}.\nTransparent {imports}.\n"
        f"Example host_schedule : {exercise} tt = {schedule} {expected} := eq_refl.\n"
        "Print Assumptions host_schedule.\n",
        expected_reports=1,
    )


@dataclass(frozen=True)
class CheckedSchedule:
    lock_sha256: str
    correspondence_sha256: str
    commands: Schedule
    grants: tuple[assurance_presets.ForeignGrant, ...]


def check(
    root: Path, workspace: Path, expected: bytes, composition: Composition, *, policy: assurance_presets.AssurancePolicy,
) -> CheckedSchedule:
    configuration = composition.configuration()
    path = workspace / "lock.json"
    raw, locked, name, revision = packages.read_lock(path)
    if raw != expected or (name, revision) != ("binding", composition.provider.name):
        raise ValueError("stale provider lock")
    table = cast("dict[str, dict[str, object]]", locked["packages"])
    if table["caller"]["dependencies"] != {"types": "v1"}:
        raise ValueError("caller has direct access to a host implementation")
    if composition.provider == MEMORY:
        restrictions = cast("dict[str, object]", table["binding"].get("policy", {}))
        if restrictions.get("forbid_calls") != list(_LIVE):
            raise ValueError("missing live service prohibition")
    files = cast("dict[str, str]", table["binding"]["files"])
    if files.get("target.cfg") != sha256_bytes(configuration):
        raise ValueError("stale provider configuration")
    host = cast("dict[str, str]", table["host"]["files"])
    if (host.get("adapters.json") != sha256_bytes(composition.inputs)
            or host.get("assumptions.json") != sha256_bytes(composition.assumptions())):
        raise ValueError("host authority declarations differ from provider configuration")
    bundle = workspace / "bundle.json"
    receipt = release_effects.check_locked_release_effects(
        root, workspace, path, lower_modules=False, bundle_path=bundle,
    )
    provider = composition.provider
    if (receipt["lock_sha256"] != sha256_bytes(expected) or receipt["rocq_replayed"] is not True
            or receipt["root"] != ["binding", provider.name]):
        raise ValueError("unverified provider lock")
    correspondence = cast("dict[str, object]", receipt["effect_correspondence"])
    modules = cast("dict[str, dict[str, object]]", correspondence["modules"])
    sources = {
        "Trial.Types": file_sha256(composition.types),
        "Trial.Host": file_sha256(composition.host),
        "Trial.Caller": file_sha256(composition.caller),
        "Trial.Binding": sha256_bytes(composition.source()),
    }
    if {name: row["source_sha256"] for name, row in modules.items()} != sources:
        raise ValueError("service sources differ from composition")
    gallina = cast("str", json.loads(bundle.read_bytes())["modules"]["Trial.Binding"])
    if sha256_bytes(gallina.encode("utf-8")) != modules["Trial.Binding"]["gallina_sha256"]:
        raise ValueError("stale provider proof")
    _replay_schedule(gallina, composition.commands)
    report = assurance_presets.evaluate_package_assurance(root, workspace, path, policy)
    if report.lock_sha256 != sha256_bytes(expected) or report.status != "accepted":
        raise ValueError("provider authority refused: " + "; ".join(report.violations))
    exercise = [claim for claim in report.claims
                if claim.module == "Trial.Binding" and claim.declaration == "Exercise"]
    if (len(exercise) != 1 or exercise[0].status != "conditional"
            or set(exercise[0].assumptions) != {grant.name for grant in policy.foreign_grants}):
        raise ValueError("incomplete authority closure for service schedule")
    packages.recheck_locked_inputs(root, workspace, path, expected)
    return CheckedSchedule(sha256_bytes(expected), str(receipt["correspondence_sha256"]), composition.commands,
                           policy.foreign_grants)
