# SPDX-License-Identifier: Apache-2.0
"""Stage 0 service execution and independent consumer controls."""

import copy
import io
import json
from contextlib import redirect_stdout
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import native_service_replay as service
from toolchain import native_stage0_ir
from toolchain.cli import holdfast_parser
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

ROOT = TOOLS.parent


def _service_case() -> None:
    output = io.StringIO()
    with redirect_stdout(output):
        status = holdfast_parser.main(["check-native-ir", "--service"])
    ensure(status == 0, "service replay failed")
    report = json.loads(output.getvalue())
    source = ROOT / "examples/copy_service.hf"
    lowered = native_stage0_ir.lower_source_to_stage0_ir(ROOT, source, schema=2)
    ir = cast("service.Row", lowered["erased_ir"])
    projected = service.project(ir)
    ensure(
        report["accepted"] and report["axioms"] == [] and not report["production_admission"]
        and report["source_sha256"] == sha256_bytes(source.read_bytes())
        and report["erased_ir_sha256"] == sha256_bytes(canonical_bytes(ir))
        and report["projection_sha256"] == sha256_bytes(projected)
        and {"Submit", "Take", "CanSubmit", "CanTake", "HasLiveRequestId", "ReadU32"} <= set(report["functions"])
        and report["theorems"] == [
            "scan_execution", "scan_membership", "scan_wrapped", "service_round_trip", "service_refusals",
            "generation_execution", "generation_exits", "service_counter_wrap",
        ], f"incomplete replay report: {report}",
    )
    for control in ("mode", "stale", "wide", "slice", "skip first", "signal", "wrong id"):
        changed = copy.deepcopy(ir)
        frames = {fn["name"]: fn["frame"]["body"]["stmts"] for fn in changed["functions"]}
        scan = frames["HasLiveRequestId"][3]
        body = scan["body"]["stmts"]
        if control == "mode":
            call = body[3]["then"]["stmts"][3]["then"]["stmts"][0]["expr"]
            call["args"][0]["mode"] = "ref"
        elif control == "stale":
            body[2]["expr"]["right"]["literal"] = "8"
        elif control == "wide":
            body[3]["then"]["stmts"][2]["expr"]["args"][0]["index"]["literal"] = "16"
        elif control == "slice":
            body[3]["then"]["stmts"][0]["expr"]["args"][1] = {"op": "const_nat", "literal": "17", "rule_family": "value"}
        elif control == "skip first":
            scan["start"]["literal"] = "1"
        elif control == "signal":
            frames["Submit"][-2]["value"]["literal"] = "1"
        else:
            frames["Take"][-2]["value"]["name"] = "readers"
        if control in ("mode", "stale", "wide", "slice"):
            with raises(ValueError) as refusal:
                service.project(changed)
            ensure("Stage 0 service projection" in str(refusal.exception), f"wrong refusal for {control}")
            continue
        mutant = service.project(changed)
        ensure(mutant != projected, f"service projection dropped {control}")
        with raises(RuntimeError, msg=f"proof accepted {control}") as refused:
            service.verify_projection(ROOT, mutant)
        ensure("native_service.v" in str(refused.exception), f"missed consumer proof for {control}: {refused.exception}")


def cases() -> list[Case]:
    return [Case("Q25dd Stage 0 live ID membership and service paths", _service_case, lane="toolchain")]
