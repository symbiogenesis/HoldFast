# SPDX-License-Identifier: Apache-2.0
"""Check every observed call in the [copy history](../../docs/tooling/model-checking.md#checking-every-event)."""

import json
import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import copy_service_trial, elaborate, model_check, parser, sync_lowering
from toolchain.hashing import sha256_bytes


def _observed_calls() -> None:
    root = TOOLS.parent
    model = (root / "examples/copy_history.hf").read_bytes()
    source = (root / copy_service_trial.COPY_SERVICE_EXAMPLE).read_bytes()
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        tree = parser.parse_source(compiled, model, surface=True)
    lowered = sync_lowering.lower_module(source, parsed, checked=elaborate.elaborate(source, parsed))
    machine = "CopyCalls"
    observer = TOOLS / "tests/fixtures/copy_history.c"
    retained = ["Submit", "Submit", "Duplicate", "ShortTake", "Take", "Take"]
    observations: set[tuple[str, str]] = set()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for fault, index, witness in (
            (None, None, None),
            ("mutate_staging_on_refused_submit", 3, ["WrongGeneration"]),
            ("mutated_refusal_output", 4, ["EmptyTake"]),
            ("mutated_staged_prefix", 5, ["Submit", "Take"]),
            ("write_dest_on_refused_take", None, ["EmptyTake"]),
            ("corrupted_untouched_suffix", None, ["Submit", "TakeWithSpace"]),
            ("scan_only_oldest_live_id", 3, ["Submit", "Submit", "Duplicate"]),
            ("delayed_refusal", None, ["Submit", "WrongGeneration", "Take"]),
        ):
            delayed = fault == "delayed_refusal"
            flags = ["-DHOLDFAST_DELAYED_REFUSAL"] if delayed else []
            header = copy_service_trial._render_vos_copy_service_header(
                lowered.c_source, mutate_fault=None if delayed else fault)
            (directory / "vos_copy_service.h").write_text(header, encoding="utf-8")
            for opt in ("-O0", "-O2"):
                exe = directory / "observer"
                subprocess.run(["cc", "-std=c11", opt, "-Wall", "-Wextra", "-Werror",
                                "-DHOLDFAST_COPY_TRIAL_HOST", *flags, "-I", str(directory), str(observer), "-o", str(exe)],
                               cwd=directory, timeout=60, check=True)
                result = model_check.conform(model, tree, machine, exe)
                ensure(result["observer_sha256"] == sha256_bytes(exe.read_bytes())
                       and result["source_sha256"] == sha256_bytes(model), "observer or model identity lost")
                single_digest = str(result["observations_sha256"])
                if witness is None or delayed:
                    ensure(result["status"] == "edges-checked" and result["states"] == 11
                           and result["runs"] == result["transitions"] == result["checked_edges"] == 45
                           and result["events"] == 156, f"edge replay at {opt} diverged: {result}")
                    result = model_check.conform(model, tree, machine, exe, observer_depth=2)
                if witness is None:
                    ensure(result["status"] == "edges-checked" and result["observer_depth"] == 2
                           and result["checked_edges"] == 45 and result["events"] == 812
                           and result["runs"] == result["checked_sequences"] == 188,
                           f"pair replay at {opt} diverged: {result}")
                    observations.add((single_digest, str(result["observations_sha256"])))
                    with raises(ValueError, msg="observer accepted an unsupported action"):
                        model_check.conform(model, tree, "CopyHistory", exe)
                else:
                    ensure(result["status"] == "mismatch" and result["reason"] == "state"
                           and result["index"] == len(witness) and result["actions"] == witness,
                           f"missed first edge divergence of {fault} at {opt}: {result}")
                    failure = model_check.replay(model, tree, machine, json.dumps(result["recording"]).encode())
                    ensure(failure["status"] == "mismatch" and failure["index"] == len(witness),
                           f"could not replay {fault} at {opt}: {failure}")

                run = subprocess.run([str(exe)], cwd=directory, input=("\n".join(retained) + "\n").encode(),
                                     capture_output=True, timeout=60, check=True)
                trace = [json.loads(line) for line in run.stdout.splitlines()]
                ensure([step["action"] for step in trace] == [None, *retained], "incomplete call observation")
                recording = json.dumps({"machine": machine, "source_sha256": sha256_bytes(model),
                                        "trace": trace}).encode()
                result = model_check.replay(model, tree, machine, recording)
                if index is None:
                    ensure(result["status"] == "prefix-checked" and result["events"] == 6,
                           f"adapter at {opt} diverged: {result}")
                else:
                    ensure(result["status"] == "mismatch" and result["index"] == index,
                           f"missed first divergence of {fault} at {opt}: {result}")
    ensure(len(observations) == 1, "optimization changed the copy call observations")


def cases() -> list[Case]:
    return [Case("replay every copy service C11 call edge and pair, the six-call history and seven mutations",
                 _observed_calls, lane="toolchain")]
