# SPDX-License-Identifier: Apache-2.0
"""Exercise the [arena lifecycle](../../docs/tooling/model-checking.md#checking-every-edge) on the C11 trial."""

import json
import subprocess

from tests.harness import TOOLS, Case, ensure, temporary_directory
from toolchain import arena_systems_trial, model_check, parser
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes


def _observed_grants() -> None:
    source = (TOOLS.parent / "examples/model-checking/ArenaLifecycle.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        tree = parser.parse_source(compiled, source, surface=True)
    machine = "ArenaLifecycle"
    observer = TOOLS / "tests/fixtures/arena_lifecycle.c"
    with temporary_directory() as directory:
        (directory / "arena_trial.h").write_text(arena_systems_trial._ARENA_ORACLE_C, encoding="utf-8")
        exe = directory / "observer"
        for fault, field, actions in (
            ("HF_FAULT_NONE", None, []),
            ("HF_FAULT_RESET_WITH_LIVE_GRANT", "resetRefused", ["RequestCancel", "AttemptResetWhileLive"]),
            ("HF_FAULT_LATE_COMPLETION_RELEASES_NEW_GRANT", "deviceGrant",
             ["ObserveTerminal", "Release", "ResetAndReissue", "ObserveLateCompletion"]),
        ):
            observations: set[str] = set()
            for opt in ("-O0", "-O2"):
                subprocess.run(["cc", "-std=c11", opt, "-Wall", "-Wextra", "-Werror", f"-DFAULT={fault}",
                                "-I", str(directory), str(observer), "-o", str(exe)],
                               cwd=directory, timeout=60, check=True)
                check_kernel = field is None and opt == "-O2"
                result = model_check.conform(source, tree, machine, exe, replay_rocq=check_kernel)
                ensure(result["observer_sha256"] == sha256_bytes(exe.read_bytes())
                       and result["source_sha256"] == sha256_bytes(source), "lost observer or model identity")
                observations.add(str(result["observations_sha256"]))
                if field is None:
                    ensure(result["status"] == "edges-checked" and result["states"] == 15
                           and result["runs"] == result["checked_edges"] == result["transitions"] == 14
                           and result["events"] == 45, f"arena coverage at {opt}: {result}")
                    if check_kernel:
                        proof = result["rocq"]
                        ensure(isinstance(proof, dict) and proof["rocqchk"] is True and proof["assumptions"] == []
                               and proof["statements"] == ["Decision.observations"], f"arena replay failed: {proof}")
                    continue
                ensure(result["status"] == "mismatch" and result["reason"] == "state"
                       and result["index"] == len(actions) and result["actions"] == actions,
                       f"missed first divergence of {fault} at {opt}: {result}")
                raw = canonical_bytes(result["recording"])
                replay = model_check.replay(source, tree, machine, raw)
                observed = json.loads(raw)["trace"][-1]["state"]
                ensure(replay["status"] == "mismatch" and replay["index"] == len(actions)
                       and observed[field] is False and replay["expected"] == {**observed, field: True},
                       f"failed to reproduce {fault} at {opt}: {replay}")
            ensure(len(observations) == 1, f"optimization changed the observations for {fault}")


def cases() -> list[Case]:
    return [Case("check all C11 arena lifecycle edges and replay early reset and stale completion faults",
                 _observed_grants, lane="toolchain")]
