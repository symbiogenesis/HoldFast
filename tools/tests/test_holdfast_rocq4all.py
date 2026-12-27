# SPDX-License-Identifier: Apache-2.0
"""Offline controls for the optional [Rocq4All trial](../../docs/extensions/proof-automation-kernel-diversity.md#rocq4all-trial)."""

import json
from collections.abc import Mapping
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import minicic_checker as mc
from toolchain import rocq4all as trial
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes


def _map_export() -> None:
    env = mc.MiniCicEnv()
    source = (TOOLS / "toolchain/MapKernel.v").read_text(encoding="utf-8")
    mc._GallinaKernelModuleParser(source, env, unit="MapKernel").parse_module()
    name = "MapKernel.meqb_refl"
    job = trial._export(env, name, env.defs[name].ty, mc.Const(name))
    rows = [json.loads(line) for line in job.data.splitlines()]
    ensure(rows[0]["meta"]["format"]["dialect"] == {"name": "rocq4all", "version": "2"}, "wrong export dialect")
    ensure(all(row["rconst"]["body"] is not None for row in rows if "rconst" in row), "body dropped")
    ensure(rows[-1]["rconst"]["body"] is not None and "MapKernel.meqb" in job.declarations,
           "equality proof lost its recursive dependency")
    ensure(all(r["case"]["pred"]["invert"] == [] for r in rows if "case" in r), "lost match indices")
    ensure(any(r["fix"]["defs"][0]["rarg"] == 0 for r in rows if "fix" in r), "lost recursion position")
    ensure(b'"rconst"' not in job.expected_type and b'"forallE"' in job.expected_type,
           "expected a standalone type")
    ensure(job == trial._export(env, name, env.defs[name].ty, mc.Const(name)), "unstable export bytes")
    broken = trial._wrong_dependency(env)
    records = [json.loads(line) for line in broken.data.splitlines()]
    dependency, reference = [row["rconst"] for row in records if "rconst" in row]
    expressions = {row["ie"]: row for row in records if "ie" in row}
    ensure(broken.expected == "type-error" and dependency["type"] == reference["type"]
           and "construct" in expressions[dependency["body"]]
           and expressions[reference["body"]]["const"]["name"] == dependency["name"],
           "wrong-body control must preserve the final reference and declared type")
    with raises(ValueError):
        trial._trials(env, ["missing"])
    with raises(ValueError):
        trial.Export(env).definition(replace(env.defs[name], opaque=True))
    with raises(ValueError):
        trial.Export(env).term(mc.TypeSort(1))


def _readback() -> None:
    job = trial.Trial("identity", b"subject", b"original", ("Example.id",))
    row = {"kind": "checked", "accepted": True, "checkedType": "original",
           "elapsedMs": 0.5, "memory": {"usedBytes": 100}}

    def evaluate(changes: Mapping[str, object]) -> dict[str, object]:
        return trial._evaluate(job, canonical_bytes({"id": 1, "result": {**row, **changes}}))

    ensure(evaluate({})["input_sha256"] == sha256_bytes(job.data), "wrong export identity")
    for change in ({"accepted": 1}, {"checkedType": "replacement"}, {"kind": "type-error"},
                   {"memory": {}}, {"elapsedMs": -1}, {"kind": "parse-error", "accepted": False}):
        with raises(ValueError):
            evaluate(change)
    with raises(ValueError):
        trial._evaluate(job, b'{"id":1,"error":"resource exhausted"}')
    with raises(ValueError):
        trial._evaluate(job, b'{"id":1,"id":1,"result":{}}')
    with raises(ValueError):
        trial._evaluate(replace(job, expected="type-error"), canonical_bytes({"id": 1, "result": row}))
    with TemporaryDirectory() as temp:
        path = Path(temp)
        (path / "checker.wasm").write_bytes(b"unrecognized binary")
        with raises(ValueError):
            trial._stage(path, path)
        ensure(not (path / "worker.mjs").exists(), "staged an unpinned runtime")
        sidecar = path / "dual-kernel.json"
        original = canonical_bytes({"accepted": True})
        evidence: dict[str, object] = {"dual_kernel_sha256": sha256_bytes(original), "dual_kernel": {"accepted": True}}
        sidecar.write_bytes(original + b"\n")
        with raises(ValueError):
            trial._environment(path, evidence)
        sidecar.write_bytes(original)
        with raises(ValueError):
            trial._environment(path, {**evidence, "dual_kernel": {"accepted": 1}})


def _node_identity() -> None:
    with TemporaryDirectory() as temp:
        node = Path(temp).resolve() / "node"
        node.write_bytes(b"trial executable")
        digest = sha256_bytes(node.read_bytes())
        with patch.object(trial.subprocess, "check_output", return_value="v99.0.1\n") as version:
            ensure(trial._node_identity(node, digest) == {"node_version": "v99.0.1", "node_sha256": digest}
                   and version.call_args.args[0] == [str(node), "--version"], "trial misidentified the Node executable")
            node.write_bytes(b"other executable")
            with raises(ValueError, msg="a changed runtime retained its original digest"):
                trial._node_identity(node, digest)


def _guard() -> None:
    job = trial._guard()
    ensure(job.expected == "guard" and b'"fix"' in job.data and b'"rarg":0' in job.data,
           "expected both reference compilers to reject the exported recursive call")


def cases() -> list[Case]:
    return [
        Case("Rocq4All closed export, dependencies and unsupported inputs", _map_export),
        Case("Rocq4All checker pin and exact result type readback", _readback),
        Case("Rocq4All reports the measured Node executable and refuses drift", _node_identity),
        Case("Rocq4All guard probe rejected by both reference checkers", _guard, lane="toolchain"),
    ]
