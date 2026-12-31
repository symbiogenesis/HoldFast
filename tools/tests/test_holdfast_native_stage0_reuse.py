# SPDX-License-Identifier: Apache-2.0
"""Compare calls to both projected providers without building the full optimizer."""

from pathlib import Path
from typing import Any, cast

from tests.harness import TOOLS, Case, ensure
from toolchain import (
    native_service_replay,
    native_stage0_ir,
    native_stage0_opt,
    native_stage0_opt_replay,
    native_stage0_pipeline,
    rocq_cache,
    solver_ledger,
)


def _resolved_providers() -> None:
    modules = (
        "native_stage0_ir", "native_stage0_opt", "native_stage0_trace", "native_stage0_frames",
        "native_stage0_projection", "native_stage0_export", "native_stage0_guard", "native_stage0_control",
        "packet_span_layout", "packet_entry_exclusion", "packet_entry_bridge", "native_stage0_authority",
        "native_stage0_entry", "native_stage0_depth", "native_stage0_erasure", "native_stage0_loops",
        "native_stage0_specialize", "native_stage0_inline", "native_stage0_pipeline", "native_stage0_reuse",
    )
    units = [(f"{name}.v", (TOOLS / "rocq" / f"{name}.v").read_bytes()) for name in modules]
    path = Path("examples/copy_service.hf")
    source = native_stage0_ir.lower_source_to_stage0_ir(TOOLS.parent, path, schema=2)
    neighbor = native_stage0_opt_replay._probe(TOOLS.parent, path, {"SlotIndex": ("index & 63u32", "index & 127u32")})
    units.append(("narrow.v", native_service_replay.project(cast("dict[str, Any]", source["erased_ir"]))))
    units.append(("wide.v", native_service_replay.project(neighbor)))
    checks, report = native_stage0_pipeline._package_reuse("narrow.service_calls", "wide.service_calls")
    ensure(report["argument"] == 65 and [row["reuse"] for row in report["policies"]] == [False, True]
           and [row["id"] for row in report["copied_providers"]] == [8, 5],
           "only the opaque caller should survive a provider edit")
    proof = (
        "From Stdlib Require Import Strings.String Lists.List NArith.NArith.\n"
        "Require Import native_stage0_ir native_stage0_reuse.\n"
        "Require narrow wide.\n"
        "Import NativeStage0IR ListNotations.\n"
        "Local Open Scope string_scope.\n"
        "Local Open Scope nat_scope.\n"
        "Theorem providers :\n" + " /\\\n".join(checks) + ".\nProof. vm_compute. repeat split. Qed.\n"
    )
    units.append(("projected_providers.v", proof.encode()))
    for name, unit in units:
        ensure(not solver_ledger.ledger(unit.decode()), f"unexpected solver premises in {name}")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        units, audit_imports=("native_stage0_reuse", "projected_providers"),
        theorem_refs=(*native_stage0_opt.PROVIDER_THEOREMS, "providers"),
        module_name="StageProviders", prefix="holdfast-stage0-reuse-",
    )
    ensure(axioms == [], f"unexpected provider assumptions {axioms}")


def cases() -> list[Case]:
    return [Case("replay copied and opaque callers through package re-exports", _resolved_providers, lane="toolchain")]
