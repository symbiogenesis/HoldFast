# SPDX-License-Identifier: Apache-2.0
"""Check every observed call in the [copy history](../../docs/tooling/model-checking.md#checking-every-event)."""

import json
import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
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
    search = model_check.check(model, tree, machine)
    ensure(search["status"] == "safe", f"unsafe call model: {search}")
    observer = TOOLS / "tests/fixtures/copy_history.c"
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for fault, index in ((None, None), ("mutate_staging_on_refused_submit", 3),
                             ("mutated_refusal_output", 4), ("mutated_staged_prefix", 5)):
            header = copy_service_trial._render_vos_copy_service_header(lowered.c_source, mutate_fault=fault)
            (directory / "vos_copy_service.h").write_text(header, encoding="utf-8")
            for opt in ("-O0", "-O2"):
                exe = directory / "observer"
                subprocess.run(["cc", "-std=c11", opt, "-Wall", "-Wextra", "-Werror",
                                "-DHOLDFAST_COPY_TRIAL_HOST", "-I", str(directory), str(observer), "-o", str(exe)],
                               cwd=directory, timeout=60, check=True)
                run = subprocess.run([str(exe)], cwd=directory, capture_output=True, timeout=60, check=True)
                trace = [json.loads(line) for line in run.stdout.splitlines()]
                ensure([step["action"] for step in trace] == [
                    None, "Submit", "Submit", "Duplicate", "ShortTake", "Take", "Take",
                ], "incomplete call observation")
                recording = json.dumps({"machine": machine, "source_sha256": sha256_bytes(model),
                                        "trace": trace}).encode()
                result = model_check.replay(model, tree, machine, recording)
                if index is None:
                    ensure(result["status"] == "prefix-checked" and result["events"] == 6,
                           f"adapter at {opt} diverged: {result}")
                else:
                    ensure(result["status"] == "mismatch" and result["index"] == index,
                           f"missed first divergence of {fault} at {opt}: {result}")


def cases() -> list[Case]:
    return [Case("replay copy service C11 call histories and three prefix mutations",
                 _observed_calls, lane="toolchain")]
