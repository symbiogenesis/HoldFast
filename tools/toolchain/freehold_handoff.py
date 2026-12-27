# SPDX-License-Identifier: Apache-2.0
"""Q25ar FreeHold readiness handoff manifest builder and strict receipt/claim verifier.

Contract owners:
- [Q25ar](../../PLAN.md#q25ar)
- [Evidence for each deployed claim](../../docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
- [First-slice qualification](../../docs/language/first-release.md#first-slice-qualification)
"""

from __future__ import annotations

import importlib
import json
import re
import tempfile
from collections.abc import Callable, Mapping
from concurrent.futures import Future, ThreadPoolExecutor
from dataclasses import dataclass
from itertools import pairwise
from pathlib import Path
from typing import Final, cast

from toolchain import (
    copy_live_id_binding,
    copy_service_trial,
    core_soundness,
    elaborate,
    first_slice,
    frontend_correspondence,
    packet_bundle,
    packet_entry_audit,
    packet_protected,
    packet_source_core,
    parser,
    rocq_cache,
    solver_ledger,
)
from toolchain.atomic import atomic_path, write_report
from toolchain.corpus import committed_source_closure as _compute_source_closure
from toolchain.corpus import git_revision as _git_revision
from toolchain.hashing import (
    file_sha256,
    file_sha256_many,
    inner_worker_budget,
    read_bounded,
    sha256_bytes,
)
from toolchain.jsonutil import canonical_bytes, json_digest, unique_object

SCHEMA_VERSION: Final = 1
SCOPE: Final = "holdfast-freehold-handoff-v1"
MAX_MANIFEST_BYTES: Final = 16 * 1024 * 1024

_SHA256_RE: Final = re.compile(r"[0-9a-f]{64}")
_TARGET_TOOLS: Final = ("ccomp", "simulator", "profile")
_FRONTEND_EXAMPLES: Final = (first_slice.EXAMPLE, "examples/copy_service.hf", "examples/word_count.hf")
_PACKET_SOURCE_CORE: Final = "tools/toolchain/packet_source_core.py"
_PACKET_ENTRY_BRIDGE: Final = "tools/rocq/packet_entry_bridge.v"
_PACKET_ENTRY_PROOFS: Final = (
    "tools/rocq/packet_entry_exclusion.v", first_slice.PACKET_LAYOUT, _PACKET_ENTRY_BRIDGE,
)
_PACKET_COMPOSITION_PROOFS: Final = (
    *_PACKET_ENTRY_PROOFS, first_slice.PACKET_SOURCE_PROOF.source,
    "tools/rocq/packet_authored_core.v", "tools/rocq/packet_elaborated_execution.v",
    "tools/rocq/packet_package_syntax.v", "tools/rocq/packet_outcome_syntax.v",
    "tools/rocq/sync_core.v", "tools/rocq/packet_caller.v", "tools/rocq/packet_contract.v",
    "tools/rocq/packet_auxiliary.v", "tools/rocq/packet_laws.v", "tools/rocq/packet_resources.v",
    "tools/rocq/packet_guarded_resources.v", "tools/rocq/packet_result_storage.v",
)
_FRONTEND_EQUIVALENCE_PAIRS: Final = ("width_boundaries_and_range", "first_slice_contextual_literals")
_FRONTEND_PARTIAL_WORD_OPERATORS: Final = ("%", "*", "+", "-", "/", "ShiftLeft", "ShiftRight", "unary-")
_FRONTEND_NEGATIVE_CONTROLS: Final = (
    "ambiguous_runtime_literal",
    "conflicting_width_suffix",
    "conflicting_range_suffix",
    "out_of_range_literal",
    "unstable_index_expression",
    "unguarded_partial_overflow",
    "exhausted_analysis_budget",
    "stale_source_digest",
    "stale_syntax_snapshot",
    "tampered_partial_guard",
)

type ToolIdentities = dict[str, dict[str, str] | None]

_RELATIONAL_IFC_THEOREMS: Final[tuple[str, ...]] = (
    "sec_to_graded_le",
    "sec_to_graded_join",
    "expr_noninterference",
    "ct_noninterference_and_leakage",
    "typed_noninterference",
    "ct_leakage_equiv",
    "product_soundness",
    "declassify_delimited_noninterference",
    "secret_branch_breaks_ct",
)

Q25BA_DEPLOYED_CLAIMS: Final[tuple[str, ...]] = (
    "entry_descriptor_validity",
    "packet_functional_result",
    "returned_view_authority",
)

Q25BB_DEPLOYED_CLAIMS: Final[tuple[str, ...]] = (
    "copy_service_installed_wiring",
    "copy_service_target_envelopes",
    "copy_service_exact_image_admission",
)

REQUIRED_ADMISSION_FLAGS: Final[tuple[str, ...]] = (
    "production_admission",
    "artifact_accepted",
    "full_machine_refinement_closed",
)

REQUIRED_EXTERNAL_BLOCKERS: Final[tuple[str, ...]] = (
    "Q35b / Q35o / Q35p",
    "Q35n / Q35q",
    "Q35c / Q35m / Q35k / Q35l",
    "Q35d / M1.2g / Q35j",
    "Q39",
    "Q43",
    "M7.1",
    "Q25am",
    "Q25an",
    "Q25ao",
    "Q25ap",
    "Q25aq",
)


@dataclass(frozen=True, slots=True)
class _PacketReplay:
    manifest_entry: dict[str, object]
    tools: ToolIdentities
    protected_component_sha256: str


@dataclass(frozen=True, slots=True)
class ProducerSpec:
    """Static identity and CLI metadata for one HoldFast-side readiness producer."""

    item: str
    module_path: str
    import_name: str
    cli_command: str
    default_status: str
    optional_sibling_paths: tuple[str, ...] = ()


PRODUCER_SPECS: Final[tuple[ProducerSpec, ...]] = (
    ProducerSpec(
        item="Q25ap",
        module_path="tools/toolchain/packet_entry_audit.py",
        import_name="toolchain.packet_entry_audit",
        cli_command="python3 tools/run.py holdfast-parser audit-packet-entry",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25as",
        module_path="tools/toolchain/core_soundness.py",
        import_name="toolchain.core_soundness",
        cli_command="python3 tools/run.py holdfast-parser check-core-soundness --packet-validator",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25at",
        module_path="tools/toolchain/frontend_correspondence.py",
        import_name="toolchain.frontend_correspondence",
        cli_command="python3 tools/run.py holdfast-parser check-frontend-correspondence",
        default_status="local-partial-pending-external",
        optional_sibling_paths=(
            "tools/toolchain/elaborate.py",
            _PACKET_SOURCE_CORE,
        ),
    ),
    ProducerSpec(
        item="Q25au",
        module_path="tools/toolchain/diagnostic_session.py",
        import_name="toolchain.diagnostic_session",
        cli_command="python3 tools/run.py holdfast-parser diagnose-session --qualify",
        default_status="closed",
    ),
    ProducerSpec(
        item="Q25av",
        module_path="tools/toolchain/core_repair_trial.py",
        import_name="toolchain.core_repair_trial",
        cli_command="python3 tools/run.py holdfast-parser run-repair-trial",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25aw",
        module_path="tools/toolchain/runtime_primitives.py",
        import_name="toolchain.runtime_primitives",
        cli_command="python3 tools/run.py holdfast-parser check-primitives",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25ay",
        module_path="tools/toolchain/runtime_ownership.py",
        import_name="toolchain.runtime_ownership",
        cli_command="python3 tools/run.py holdfast-parser check-ownership",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25az",
        module_path="tools/toolchain/sync_lowering.py",
        import_name="toolchain.sync_lowering",
        cli_command="python3 tools/run.py holdfast-parser lower-sync",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25ba",
        module_path="tools/toolchain/first_slice.py",
        import_name="toolchain.first_slice",
        cli_command="python3 tools/run.py holdfast-parser first-slice",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25bb",
        module_path="tools/toolchain/copy_service_trial.py",
        import_name="toolchain.copy_service_trial",
        cli_command="python3 tools/run.py holdfast-parser qualify-copy-service",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25bc",
        module_path="tools/toolchain/release_closure.py",
        import_name="toolchain.release_closure",
        cli_command="python3 tools/run.py holdfast-parser qualify-release-closure",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25bd",
        module_path="tools/toolchain/maintenance_rehearsal.py",
        import_name="toolchain.maintenance_rehearsal",
        cli_command="python3 tools/run.py holdfast-parser rehearse-maintenance",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25be",
        module_path="tools/toolchain/graded_source.py",
        import_name="toolchain.graded_source",
        cli_command="python3 tools/run.py holdfast-parser check-grades",
        default_status="local-partial-pending-external",
        optional_sibling_paths=("tools/toolchain/graded_lowering_erasure.py",),
    ),
    ProducerSpec(
        item="Q25bf",
        module_path="tools/toolchain/handler_laws.py",
        import_name="toolchain.handler_laws",
        cli_command="python3 tools/run.py holdfast-parser check-handlers",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25bg",
        module_path="tools/toolchain/extension_clients.py",
        import_name="toolchain.extension_clients",
        cli_command="python3 tools/run.py holdfast-parser check-extension-clients",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25bh",
        module_path="tools/toolchain/mutation_laws.py",
        import_name="toolchain.mutation_laws",
        cli_command="python3 tools/run.py holdfast-parser check-cells",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25bi",
        module_path="tools/toolchain/extension_clients.py",
        import_name="toolchain.extension_clients",
        cli_command="python3 tools/run.py holdfast-parser check-extension-clients",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25bj",
        module_path="tools/toolchain/graded_source.py",
        import_name="toolchain.graded_source",
        cli_command="python3 tools/run.py holdfast-parser check-grades",
        default_status="closed",
    ),
    ProducerSpec(
        item="Q25bl",
        module_path="tools/toolchain/extension_clients.py",
        import_name="toolchain.extension_clients",
        cli_command="python3 tools/run.py holdfast-parser check-extension-clients",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25bp",
        module_path="tools/toolchain/assurance_presets.py",
        import_name="toolchain.assurance_presets",
        cli_command="python3 tools/run.py holdfast-parser check-assurance",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25bs",
        module_path="tools/toolchain/arena_systems_trial.py",
        import_name="toolchain.arena_systems_trial",
        cli_command="python3 tools/run.py holdfast-parser check-arena-trial",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25bx",
        module_path="tools/toolchain/bounded_pool.py",
        import_name="toolchain.bounded_pool",
        cli_command="python3 tools/run.py holdfast-parser check-pool",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25cd",
        module_path="tools/toolchain/two_phase_lowering.py",
        import_name="toolchain.two_phase_lowering",
        cli_command="python3 tools/run.py holdfast-parser check-two-phase-lowering",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25cf",
        module_path="tools/toolchain/loans.py",
        import_name="toolchain.loans",
        cli_command="python3 tools/run.py holdfast-borrow-compare",
        default_status="local-partial-pending-external",
        optional_sibling_paths=(
            "tools/toolchain/loop_borrowing.py",
            "tools/toolchain/lending_loop_lowering.py",
        ),
    ),
    ProducerSpec(
        item="Q25cg",
        module_path="tools/toolchain/proof_transfer_trial.py",
        import_name="toolchain.proof_transfer_trial",
        cli_command="python3 tools/run.py holdfast-parser run-proof-transfer-trial",
        default_status="closed",
    ),
    ProducerSpec(
        item="Q25cq",
        module_path="tools/toolchain/sync_dwarf.py",
        import_name="toolchain.sync_dwarf",
        cli_command="python3 tools/run.py holdfast-parser emit-sync-dwarf",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25cx",
        module_path="tools/toolchain/meta_descriptors.py",
        import_name="toolchain.meta_descriptors",
        cli_command="python3 tools/run.py holdfast-parser derive-codec --qualify",
        default_status="closed",
        optional_sibling_paths=("tools/toolchain/meta_construction.py",),
    ),
    ProducerSpec(
        item="Q25cy",
        module_path="tools/toolchain/meta_construction.py",
        import_name="toolchain.meta_construction",
        cli_command="python3 tools/run.py holdfast-parser check-hygiene",
        default_status="closed",
    ),
    ProducerSpec(
        item="Q25dd",
        module_path="tools/toolchain/native_stage0_ir.py",
        import_name="toolchain.native_stage0_ir",
        cli_command="python3 tools/run.py holdfast-parser check-native-ir",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25dt",
        module_path="tools/toolchain/lowering_inspection.py",
        import_name="toolchain.lowering_inspection",
        cli_command="python3 tools/run.py holdfast-parser inspect-lowering",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25eg",
        module_path="tools/toolchain/package_evidence.py",
        import_name="toolchain.package_evidence",
        cli_command="python3 tools/run.py holdfast-parser compare-package-evidence",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25ek",
        module_path="tools/toolchain/secret_tag_trial.py",
        import_name="toolchain.secret_tag_trial",
        cli_command="python3 tools/run.py holdfast-parser check-secret-tag",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25em",
        module_path="tools/toolchain/release_effects.py",
        import_name="toolchain.release_effects",
        cli_command="python3 tools/run.py holdfast-parser check-release-effects",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25ep",
        module_path="tools/toolchain/quotient_transfer.py",
        import_name="toolchain.quotient_transfer",
        cli_command="python3 tools/run.py holdfast-parser check-quotient",
        default_status="closed",
    ),
    ProducerSpec(
        item="Q25eq",
        module_path="tools/toolchain/relational_ifc.py",
        import_name="toolchain.relational_ifc",
        cli_command="python3 tools/run.py holdfast-parser check-ifc",
        default_status="local-qualified-pending-external",
    ),
    ProducerSpec(
        item="Q25fd",
        module_path="tools/toolchain/graded_core_closure.py",
        import_name="toolchain.graded_core_closure",
        cli_command="python3 tools/run.py holdfast-parser check-graded-core",
        default_status="closed",
    ),
    ProducerSpec(
        item="Q25fe",
        module_path="tools/toolchain/smt_trial.py",
        import_name="toolchain.smt_trial",
        cli_command="python3 tools/run.py holdfast-parser smt-trial --qualify",
        default_status="closed",
    ),
    ProducerSpec(
        item="Q25fg",
        module_path="tools/toolchain/opaque_loan_trial.py",
        import_name="toolchain.opaque_loan_trial",
        cli_command="python3 tools/run.py holdfast-parser check-opaque-loans",
        default_status="closed",
        optional_sibling_paths=("tools/toolchain/loan_pair_routes.py",),
    ),
    ProducerSpec(
        item="Q25fp",
        module_path="tools/toolchain/proof_harness.py",
        import_name="toolchain.proof_harness",
        cli_command="python3 tools/run.py holdfast-parser proof-harness --qualify",
        default_status="closed",
    ),
)

_PRODUCER_SPEC_BY_ITEM: Final[dict[str, ProducerSpec]] = {
    spec.item: spec for spec in PRODUCER_SPECS
}


def _tool_identity(label: str, path: Path | None) -> dict[str, str] | None:
    if path is None:
        return None
    resolved = path.resolve()
    if not resolved.is_file():
        raise ValueError(f"FreeHold {label} not found at {path}")
    return {
        "path": str(resolved),
        "sha256": file_sha256(resolved),
    }


def _bind_packet_replay(
    root: Path, receipt_path: Path, source_closure: Mapping[str, str],
    *, source_core: Mapping[str, object] | None = None,
    bundle: Path | None = None, ccomp_path: Path | None = None,
) -> _PacketReplay:
    binding = (first_slice.verify_bindings(root, receipt_path) if bundle is None
               else first_slice.verify_bindings(root, bundle / "packet", ccomp_path=ccomp_path))
    inputs = cast("dict[str, str]", binding["inputs"])
    for path, digest in inputs.items():
        if source_closure.get(path) != digest:
            raise ValueError(f"packet replay input differs from the committed HoldFast source closure: {path}")
    execution = cast("dict[str, object]", binding["execution_inputs"])
    if execution["compcert_available"] is not True:
        raise ValueError("FreeHold packet replay requires a first-slice receipt with CompCert execution")
    files = cast("dict[str, dict[str, str]]", execution["files"])
    component_digest = binding["protected_component_sha256"]
    if not isinstance(component_digest, str):
        raise TypeError("FreeHold packet replay is missing the checked protected component digest")
    if source_core is not None:
        _check_packet_source_package(source_core, binding)
    return _PacketReplay({
        "receipt": str(receipt_path),
        "receipt_sha256": binding["receipt_sha256"],
        "source_proof_audit": binding["source_proof_audit"],
        "proof_replayed": False,
    }, {name: files[name] for name in _TARGET_TOOLS}, component_digest)


def _check_packet_source_package(source_core: Mapping[str, object], binding: Mapping[str, object]) -> None:
    _, receipt = packet_bundle.read_report(
        Path(cast("str", binding["receipt"])), first_slice.RECEIPT_BYTES, cast("str", binding["receipt_sha256"]),
    )
    lowering = cast("Mapping[str, object]", receipt["lowering_provenance"])
    core = cast("Mapping[str, object]", source_core["core"])
    package = cast("Mapping[str, object]", core["source_package"])
    for package_field, lowering_field in (
        ("source_sha256", "source_sha256"),
        ("syntax_sha256", "syntax_sha256"),
        ("elaboration_sha256", "gallina_sha256"),
        ("lowered_c_sha256", "lowered_c_sha256"),
    ):
        digest = package.get(package_field)
        if not isinstance(digest, str) or _SHA256_RE.fullmatch(digest) is None or digest != lowering.get(lowering_field):
            raise ValueError(f"packet source-core {package_field} differs from first-slice qualification")


def _q25bb_deployed_claim_descriptions() -> dict[str, str]:
    return {
        "copy_service_installed_wiring": (
            "Authenticated installed copy-service image and capability wiring on the FreeHold target (M7.1a/d)"
        ),
        "copy_service_target_envelopes": (
            "Measured target cycle and per-class storage envelopes for the installed copy-service image (M7.1c/e)"
        ),
        "copy_service_exact_image_admission": (
            "Independently checked TAL and exact-image admission receipt for the copy-service client (Q25aq)"
        ),
    }


def _expected_deployed_claims() -> dict[str, dict[str, object]]:
    return {
        "Q25ba": {
            "entry_descriptor_validity": False,
            "packet_functional_result": False,
            "returned_view_authority": False,
            "descriptions": first_slice._unqualified_deployed_claims(),
        },
        "Q25bb": {
            "copy_service_installed_wiring": False,
            "copy_service_target_envelopes": False,
            "copy_service_exact_image_admission": False,
            "descriptions": _q25bb_deployed_claim_descriptions(),
        },
    }


def _expected_blocking_dependencies() -> dict[str, str]:
    base = dict(
        cast(
            "dict[str, str]",
            first_slice.build_foundation_inventory()["blocking_dependencies"],
        )
    )
    base["M7.1"] += " " + copy_service_trial.PENDING_EXTERNAL_PRODUCERS["M7.1"]
    return base


def _module_import_name(module_path: str) -> str | None:
    prefix = "tools/toolchain/"
    if not module_path.startswith(prefix) or not module_path.endswith(".py"):
        return None
    stem = module_path.removeprefix(prefix).removesuffix(".py").replace("/", ".")
    return f"toolchain.{stem}"


def _call_attr(module: object, name: str, *args: object, **kwargs: object) -> object:
    fn = getattr(module, name, None)
    if not callable(fn):
        raise TypeError(f"producer module {module!r} lacks callable {name!r}")
    return cast("Callable[..., object]", fn)(*args, **kwargs)


_SAMPLE_QUOTIENT_SURFACE_HF: Final = b"""module Quotient.Mod2;

public record QuotientMod2(Nat Rep)
{
    public definition bool Mod2Eq(Nat a, Nat b) => (a % 2) == (b % 2);
    public lemma Sym(Nat a, Nat b)
        requires Mod2Eq(a, b)
        ensures Mod2Eq(b, a)
        proof { assert Mod2Eq(b, a); }
    public lemma Trans(Nat a, Nat b, Nat c)
        requires Mod2Eq(a, b)
        requires Mod2Eq(b, c)
        ensures Mod2Eq(a, c)
        proof { assert Mod2Eq(a, c); }
}

public definition Nat ParityNext(Nat x) => x + 2;

public lemma ParityNextRespectful(Nat x, Nat y)
    requires Mod2Eq(x, y)
    ensures Mod2Eq(ParityNext(x), ParityNext(y))
    proof { assert Mod2Eq(ParityNext(x), ParityNext(y)); }

public record TrocqTransferMod2(Nat Source, Mod2 Target, R4 Witness, Covariant Polarity, NeedsEq Eq);
"""


def _probe_optional_sibling(
    root: Path,
    sibling_path: str,
    *,
    ccomp_path: Path | None,
    replay_rocq: bool,
) -> dict[str, object] | None:
    if not (root / sibling_path).is_file():
        return None
    import_name = _module_import_name(sibling_path)
    if import_name is None:
        return None
    module = importlib.import_module(import_name)
    for attr in (
        "qualify_graded_lowering_erasure",
        "qualify_lending_loop_lowering",
        "qualify_release_closure",
        "rehearse_maintenance_cycle",
        "qualify",
        "run_spec",
    ):
        fn = getattr(module, attr, None)
        if not callable(fn):
            continue
        callable_fn = cast("Callable[..., object]", fn)
        if attr == "run_spec":
            result = callable_fn(None)
        elif attr in (
            "qualify_graded_lowering_erasure",
            "qualify_lending_loop_lowering",
            "qualify",
        ):
            result = callable_fn(root, ccomp_path=ccomp_path, replay_rocq=replay_rocq)
        elif attr in (
            "qualify_release_closure",
            "rehearse_maintenance_cycle",
        ):
            result = callable_fn(root, replay_rocq=replay_rocq)
        else:
            result = callable_fn(root)
        accepted = (
            result.get("accepted", result.get("accepted_locally", True))
            if isinstance(result, Mapping)
            else True
        )
        return {
            "module": import_name,
            "entrypoint": attr,
            "accepted": bool(accepted),
        }
    return {
        "module": import_name,
        "entrypoint": None,
        "accepted": True,
    }


def _frontend_live_coverage(root: Path, report: Mapping[str, object]) -> dict[str, object]:
    sources: dict[str, object] = {}
    for example in cast("list[dict[str, object]]", report["examples"]):
        source = cast("dict[str, str]", example["source_package"])
        relative = Path(source["source_path"]).relative_to(root).as_posix()
        if relative in sources:
            raise ValueError(f"Q25at frontend qualification repeated example source {relative}")
        sources[relative] = source["source_sha256"]
    pairs = cast("list[dict[str, object]]", report["equivalence_pairs"])
    partial_word = cast("dict[str, object]", report["partial_word_fixture"])
    controls = cast("list[dict[str, object]]", report["negative_controls"])
    return {
        "example_sources": sources,
        "equivalence_pairs": [
            pair["name"] for pair in pairs
            if pair["gallina_equivalent"] is True and pair["c11_byte_identical"] is True
        ],
        "partial_word_operators": partial_word["covered_operators"],
        "proof_erasure_verified": partial_word["proof_erasure_byte_identical"],
        "negative_controls": [control["name"] for control in controls],
        "rocq_theorems": report["theorems"] if report["rocq_verified"] is True else [],
        "axioms": report["axioms"],
    }


def _packet_source_core_coverage(report: Mapping[str, object]) -> dict[str, object]:
    rocq = cast("dict[str, object]", report["rocq"])
    return {
        **report,
        "rocq": {key: value for key, value in rocq.items() if key not in {"compile_ms", "rocqchk_ms"}},
    }


def _copy_service_live_coverage(report: Mapping[str, object]) -> dict[str, object]:
    source = cast("Mapping[str, object]", report["source_example"])
    return {
        "ran": True,
        "check": "copy-service-source-laws",
        "accepted": report["accepted"],
        "rocq_laws_verified": report["rocq_laws_verified"],
        "rocq_laws_axioms": report["rocq_laws_axioms"],
        "rocq_laws_theorems": report["rocq_laws_theorems"],
        "source_example": {
            field: source[field] for field in (
                "source_sha256", "gallina_sha256", "solver_ledger", "rocq_replayed", "rocq_axioms", "live_id_binding",
            )
        },
    }


def _verify_copy_service_coverage(
    root: Path, live_check: Mapping[str, object], source_closure: Mapping[str, str], *, replay_rocq: bool,
) -> None:
    """Reconstruct the bounded source law subject, without replaying its kernel proofs."""
    example = copy_service_trial.COPY_SERVICE_EXAMPLE
    laws = copy_service_trial.COPY_SERVICE_LAWS_V
    source = parser.read_source(root / example)
    laws_bytes = (root / laws).read_bytes()
    source_sha256, laws_sha256 = sha256_bytes(source), sha256_bytes(laws_bytes)
    if source_sha256 != source_closure.get(example.as_posix()) or laws_sha256 != source_closure.get(laws.as_posix()):
        raise ValueError("handoff Q25bb source or law unit differs from committed sources")
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    binding = copy_live_id_binding.render_binding(parsed)
    for unit in (laws_bytes.decode("utf-8"), checked.gallina, binding):
        solver_ledger.check_kernel_profile(unit)
        if solver_ledger.ledger(unit):
            raise ValueError("handoff Q25bb source or law unit declares solver assumptions")
    expected: dict[str, object] = {
        "ran": True,
        "check": "copy-service-source-laws",
        "accepted": True,
        "rocq_laws_verified": replay_rocq,
        "rocq_laws_axioms": [],
        "rocq_laws_theorems": list(copy_service_trial.COPY_SERVICE_THEOREMS),
        "source_example": {
            "source_sha256": source_sha256,
            "gallina_sha256": sha256_bytes(checked.gallina.encode("utf-8")),
            "solver_ledger": [],
            "rocq_replayed": replay_rocq,
            "rocq_axioms": [],
            "live_id_binding": {
                "binding_sha256": sha256_bytes(binding.encode("utf-8")),
                "laws_sha256": laws_sha256,
                "theorems": [
                    f"CopyLiveIdBinding.{name}" for name in copy_live_id_binding.BINDING_THEOREMS
                ],
                "rocq_replayed": replay_rocq,
            },
        },
    }
    if canonical_bytes(live_check) != canonical_bytes(expected):
        raise ValueError("handoff Q25bb copy-service source-law coverage differs from committed replay")


def _recorded_packet_source_core(producers: Mapping[str, Mapping[str, object]]) -> Mapping[str, object] | None:
    frontend_live = producers["Q25at"]["live_check"]
    if isinstance(frontend_live, Mapping):
        return cast("Mapping[str, object] | None", frontend_live.get("packet_source_core"))
    return None


def _check_packet_file(source: bytes, recorded: object, erasure: object) -> None:
    """Independently recover the top-level spans of the pinned, unindented packet declarations."""
    if not isinstance(recorded, Mapping) or recorded.get("source_hex") != source.hex():
        raise ValueError("handoff Q25at packet file bytes differ from the pinned validator")
    starts = [match.start() for match in re.finditer(rb"(?m)^(?:public|private) ", source)]
    expected = []
    erased = bytearray(source)
    removed = []
    for start, end in pairwise([*starts, len(source)]):
        declaration = source[start:end].rstrip()
        match = re.search(rb" ([A-Za-z0-9_]+)(?:<region |$)", declaration.partition(b"\n")[0].partition(b"(")[0])
        if match is None:
            raise ValueError("handoff Q25at cannot identify packet file declaration")
        name = match[1].decode("ascii")
        expected.append({"name": name, "span": [start, start + len(declaration)]})
        if declaration.startswith(b"public theorem "):
            erased[start:start + len(declaration)] = b" " * len(declaration)
            removed.append(name)
    if len(expected) != 32 or canonical_bytes(recorded.get("declarations")) != canonical_bytes(expected):
        raise ValueError("handoff Q25at packet file declarations differ from the pinned validator")
    if (not isinstance(erasure, Mapping) or len(removed) != 19 or erasure.get("erased_theorems") != removed
            or erasure.get("source_sha256") != sha256_bytes(bytes(erased))):
        raise ValueError("handoff Q25at module erasure differs from the pinned validator")


def _check_packet_proof_subjects(root: Path, report: Mapping[str, object], source_closure: Mapping[str, str]) -> None:
    core = cast("Mapping[str, object]", report["core"])
    package = cast("Mapping[str, object]", core["source_package"])
    audit = cast("Mapping[str, object]", report["rocq"])
    erasure = report.get("module_erasure")
    neighbor = report.get("pure_inline_proof_neighbor")
    units = erasure.get("unit_sha256") if isinstance(erasure, Mapping) else None
    inline = neighbor.get("unit_sha256") if isinstance(neighbor, Mapping) else None
    if (not isinstance(erasure, Mapping) or not isinstance(units, Mapping) or not isinstance(inline, Mapping)
            or erasure.get("original_elaboration_sha256") != package.get("elaboration_sha256")
            or set(units) != {"HoldFastPrelude.v", "FirstSlice.v", "PacketWithoutTheorems.v", "PacketModuleErasure.v"}
            or units.get("HoldFastPrelude.v") != sha256_bytes(rocq_cache.prelude_source())
            or any(units[name] != inline.get(name) for name in ("HoldFastPrelude.v", "FirstSlice.v"))):
        raise ValueError("handoff Q25at erasure proof units differ from the packet elaboration")
    expected = {
        **units,
        "PacketAuthoredBinding.v": audit.get("binding_sha256"),
        **{Path(path).name: source_closure.get(path) for path in _PACKET_COMPOSITION_PROOFS},
    }
    if any(not isinstance(digest, str) or not _SHA256_RE.fullmatch(digest) for digest in expected.values()):
        raise ValueError("handoff Q25at packet composition is missing a pinned or generated proof unit")
    if audit.get("unit_sha256") != expected:
        raise ValueError("handoff Q25at packet composition proof units differ from the committed or generated sources")

    source = parser.read_source(root / first_slice.EXAMPLE)
    digest = sha256_bytes(source)
    if digest != source_closure.get(first_slice.EXAMPLE) or package.get("source_sha256") != digest:
        raise ValueError("handoff manifest Q25at packet source-core source digest differs from the pinned validator")
    _check_packet_file(source, core.get("packet_file"), report.get("module_erasure"))
    if (audit.get("package_theorems") != list(packet_source_core.PACKET_PACKAGE_THEOREMS)
            or audit.get("outcome_theorems") != list(packet_source_core.PACKET_OUTCOME_THEOREMS)):
        raise ValueError("handoff Q25at packet file or outcome theorem inventory differs")
    if audit.get("reconstruction_theorems") != list(packet_source_core.PACKET_RECONSTRUCTION_THEOREMS):
        raise ValueError("handoff Q25at packet reconstruction theorem inventory differs")
    if audit.get("guard_site_theorems") != [
        "binding_guard_source_sites", "binding_guard_word_equations", "binding_guard_nonoverflow",
    ]:
        raise ValueError("handoff Q25at packet guard theorem inventory differs")
    lowered = core.get("lowered_c_hex")
    if (not isinstance(lowered, str) or len(lowered) % 2 or re.fullmatch(r"[0-9a-f]+", lowered) is None
            or sha256_bytes(bytes.fromhex(lowered)) != package.get("lowered_c_sha256")):
        raise ValueError("handoff Q25at packet guard bytes differ from the lowered C")
    headers = cast("dict[str, dict[str, object]]", core["declaration_headers"])
    bodies = {
        **cast("dict[str, dict[str, object]]", core["helper_bodies"]),
        "PrepareAndValidatePacket": cast("dict[str, object]", core["validator_body"]),
    }
    contracts = {}
    for name in ("CopyPacketToDst", "ComputePacketChecksum", "PrepareAndValidatePacket"):
        start = cast("list[int]", headers[name]["span"])[1]
        stop = cast("list[int]", bodies[name]["span"])[0]
        if not 0 <= start < stop <= len(source):
            raise ValueError(f"handoff Q25at invalid packet contract interval for {name}")
        contracts[name] = {"span": [start, stop], "contract_hex": source[start:stop].hex()}
    if canonical_bytes(core.get("contract_blocks")) != canonical_bytes(contracts):
        raise ValueError("handoff Q25at packet contract blocks differ from the pinned validator")
    if audit.get("contract_syntax_theorems") != [
        "binding_parses_packet_contracts", "binding_guards_supply_helper_requirements",
    ]:
        raise ValueError("handoff Q25at packet contract theorem inventory differs")


def _verify_entry_bridge(
    root: Path, live_check: Mapping[str, object], source_closure: Mapping[str, str], *, replay_rocq: bool,
) -> None:
    if _PACKET_ENTRY_BRIDGE not in source_closure:
        if "entry_bridge" in live_check:
            raise ValueError("handoff Q25ap has unexpected packet entry bridge")
        return
    if "entry_bridge" not in live_check:
        raise ValueError("handoff Q25ap omits packet entry bridge")
    expected = packet_entry_audit.entry_bridge_proof_audit(root, replay_rocq=False)
    pinned = {Path(path).name: source_closure.get(path) for path in _PACKET_ENTRY_PROOFS}
    if expected.get("unit_sha256") != pinned:
        raise ValueError("handoff Q25ap entry bridge proof units differ from the committed sources")
    expected["rocq_verified"] = replay_rocq
    if canonical_bytes(live_check["entry_bridge"]) != canonical_bytes(expected):
        raise ValueError("handoff Q25ap packet entry bridge coverage differs from replay")
    if live_check.get("rocq_verified") is not replay_rocq:
        raise ValueError("handoff Q25ap has inconsistent Rocq replay status")


def _packet_foundation_live_check() -> dict[str, object]:
    inventory = first_slice.build_foundation_inventory()
    return {
        "ran": True,
        "accepted": False,
        "check": "foundation-inventory",
        "carrier_laws_count": len(cast("list[object]", inventory["carrier_laws"])),
        "missing_deployed_claims": sorted(cast("dict[str, str]", inventory["missing_deployed_evidence"])),
    }


def _run_producer_live_check(
    spec: ProducerSpec,
    root: Path,
    *,
    ccomp_path: Path | None,
    replay_rocq: bool,
    simulator_path: Path | None = None,
    profile_path: Path | None = None,
) -> dict[str, object]:
    if spec.item == "Q25ba":
        return _packet_foundation_live_check()
    module = importlib.import_module(spec.import_name)
    if spec.item == "Q25as":
        res = cast("dict[str, object]", _call_attr(module, "qualify_packet_core", replay_rocq=replay_rocq))
        return {"ran": True, "check": "packet-core-model", **res}
    if spec.item == "Q25at":
        res = cast("dict[str, object]", _call_attr(
            module, "qualify_frontend_correspondence", root, ccomp_path=ccomp_path, replay_rocq=replay_rocq,
        ))
        coverage = _frontend_live_coverage(root, res) if res["accepted"] is True else {}
        if res["accepted"] is True and (root / _PACKET_SOURCE_CORE).is_file():
            coverage["packet_source_core"] = _packet_source_core_coverage(
                packet_source_core.qualify_packet_source_core(root, replay_rocq=replay_rocq)
            )
        return {
            "ran": True,
            "check": "frontend-qualification",
            "accepted": res["accepted"],
            "rocq_verified": res["rocq_verified"],
            **coverage,
        }
    if spec.item == "Q25av":
        res = cast("dict[str, object]", _call_attr(module, "run_spec", {"mode": "trial", "verify_rocq": replay_rocq}))
        return {
            "ran": True,
            "accepted": bool(res["accepted"]),
            "positive_count": len(cast("list[object]", res["positive_cases"])),
            "negative_count": len(cast("list[object]", res["negative_neighbors"])),
        }
    if spec.item == "Q25aw":
        res = cast("dict[str, object]", _call_attr(module, "qualify_primitives", root, verify_rocq=replay_rocq))
        return {"ran": True, "accepted": bool(res["accepted"]), "rocq_verified": bool(res["rocq_verified"])}
    if spec.item == "Q25ay":
        res = cast("dict[str, object]", _call_attr(module, "qualify_ownership", root, verify_rocq=replay_rocq))
        return {"ran": True, "accepted": bool(res["accepted"]), "rocq_verified": bool(res["rocq_verified"])}
    if spec.item == "Q25az":
        res = cast(
            "dict[str, object]",
            _call_attr(module, "lower_file", root, root / "examples/first_slice.hf", ccomp_path=ccomp_path),
        )
        return {
            "ran": True,
            "accepted": bool(res.get("lowered_c_sha256")),
            "module": str(res["module"]),
            "lowered_c_sha256": str(res["lowered_c_sha256"]),
        }
    if spec.item == "Q25bb":
        res = cast(
            "dict[str, object]",
            _call_attr(module, "qualify_copy_service", root, ccomp_path=ccomp_path, replay_rocq=replay_rocq),
        )
        return _copy_service_live_coverage(res)
    if spec.item == "Q25cd":
        res = cast(
            "dict[str, object]",
            _call_attr(module, "qualify_two_phase_lowering", root, ccomp_path=ccomp_path, replay_rocq=replay_rocq),
        )
        return {"ran": True, "accepted": bool(res["accepted"]), "rocq_verified": bool(res["rocq_verified"])}
    if spec.item == "Q25cq":
        with tempfile.TemporaryDirectory(prefix="holdfast-handoff-dwarf-") as tmp:
            res = cast(
                "dict[str, object]",
                _call_attr(
                    module,
                    "emit_sync_debug_bundle",
                    root,
                    root / "examples/first_slice.hf",
                    Path(tmp),
                    ccomp_path=ccomp_path,
                ),
            )
        return {"ran": True, "accepted": True, "schema": res["schema"], "module": res["module"]}
    if spec.item == "Q25dt":
        res = cast(
            "dict[str, object]",
            _call_attr(module, "export_lowering_snapshot", root, root / "examples/first_slice.hf"),
        )
        return {"ran": True, "accepted": res.get("status") == "checked", "view": res.get("view")}
    if spec.item == "Q25em":
        res = cast("dict[str, object]", _call_attr(module, "qualify_release_effects", root, replay_rocq=replay_rocq))
        return {"ran": True, "accepted": bool(res["accepted"])}
    sibling_results: dict[str, object] = {}
    for sibling in spec.optional_sibling_paths:
        probed = _probe_optional_sibling(root, sibling, ccomp_path=ccomp_path, replay_rocq=replay_rocq)
        if probed is not None:
            sibling_results[sibling] = probed

    if spec.item == "Q25bc":
        res = cast("dict[str, object]", _call_attr(module, "qualify_release_closure", root, replay_rocq=replay_rocq))
        return {
            "ran": True,
            "accepted": bool(res.get("accepted_locally", False)),
            "artifact_count": res.get("artifact_count"),
            "siblings": sibling_results,
        }
    if spec.item == "Q25bd":
        res = cast("dict[str, object]", _call_attr(module, "rehearse_maintenance_cycle", root, replay_rocq=replay_rocq))
        return {
            "ran": True,
            "accepted": bool(res.get("accepted", False)),
            "siblings": sibling_results,
        }
    if spec.item == "Q25au":
        res = cast("dict[str, object]", _call_attr(module, "qualify_diagnostic_session", root, replay_rocq=replay_rocq))
        return {
            "ran": True,
            "accepted": bool(res.get("qualified", False)),
            "siblings": sibling_results,
        }
    if spec.item == "Q25bg":
        res = cast("dict[str, object]", _call_attr(module, "qualify_q25bg_handler_embedding", replay_rocq=replay_rocq))
        return {"ran": True, "accepted": bool(res.get("accepted", False)), "siblings": sibling_results}
    if spec.item == "Q25bi":
        res = cast(
            "dict[str, object]",
            _call_attr(module, "qualify_q25bi_mut_client", ccomp_path=ccomp_path, replay_rocq=replay_rocq),
        )
        return {"ran": True, "accepted": bool(res.get("accepted", False)), "siblings": sibling_results}
    if spec.item == "Q25bj":
        if replay_rocq:
            res = cast(
                "dict[str, object]",
                _call_attr(module, "check", root, root / "tools/tests/fixtures/graded-modal.hf", "OpenTwo"),
            )
            return {
                "ran": True,
                "accepted": bool(res.get("source_sha256")),
                "rocq_replayed": True,
                "siblings": sibling_results,
            }
        domains = getattr(module, "GradeDomain", ())
        modal_nonzero = getattr(module, "_MODAL_NONZERO_SPECS", {})
        return {
            "ran": True,
            "accepted": bool(domains) and len(modal_nonzero) == 4,
            "rocq_replayed": False,
            "siblings": sibling_results,
        }
    if spec.item == "Q25bl":
        res = cast(
            "dict[str, object]",
            _call_attr(module, "qualify_q25bl_cell_protocols", root, replay_rocq=replay_rocq),
        )
        return {"ran": True, "accepted": bool(res.get("accepted", False)), "siblings": sibling_results}
    if spec.item == "Q25cg":
        res = cast(
            "dict[str, object]",
            _call_attr(module, "run_proof_transfer_trial", root, replay_rocq=replay_rocq),
        )
        lock_audit = cast("dict[str, object]", res.get("lock_audit", {}))
        rocq_audit = cast("dict[str, object]", res.get("rocq_audit", {}))
        disposition = cast("dict[str, object]", res.get("disposition", {}))
        accepted = bool(
            res.get("trial") == "Q25cg"
            and lock_audit.get("minimal_cic_closure_clean") is True
            and (not replay_rocq or rocq_audit.get("zero_axioms") is True)
            and bool(disposition.get("verdict"))
        )
        return {"ran": True, "accepted": accepted, "siblings": sibling_results}
    if spec.item == "Q25cx":
        meta_constr = importlib.import_module("toolchain.meta_construction")
        res = cast(
            "dict[str, object]",
            _call_attr(meta_constr, "qualify_codec_derivation", root, ccomp_path=ccomp_path, replay_rocq=replay_rocq),
        )
        return {"ran": True, "accepted": bool(res.get("accepted", False)), "siblings": sibling_results}
    if spec.item == "Q25cy":
        res = cast(
            "dict[str, object]",
            _call_attr(module, "qualify_hygienic_construction", root, replay_rocq=replay_rocq),
        )
        return {"ran": True, "accepted": bool(res.get("accepted", False)), "siblings": sibling_results}
    if spec.item == "Q25ep":
        res = cast(
            "dict[str, object]",
            _call_attr(module, "check_quotient_surface", root, _SAMPLE_QUOTIENT_SURFACE_HF, replay_rocq=replay_rocq),
        )
        return {"ran": True, "accepted": bool(res.get("accepted", False)), "siblings": sibling_results}
    if spec.item == "Q25ap":
        res = cast("dict[str, object]", _call_attr(
            module, "audit_packet_entry", root, ccomp_path=ccomp_path, replay_rocq=replay_rocq,
            simulator_path=simulator_path, profile_path=profile_path,
        ))
        sail = cast("Mapping[str, object]", res["sail_producers"] or {})
        raw_excl = cast("dict[str, object]", res.get("raw_entry_exclusion", {}))
        cold = cast("dict[str, object]", res.get("cold_branch_control", {}))
        axioms = cast("list[object]", res.get("axioms", ()))
        accepted = bool(
            res.get("production_admission") is False
            and raw_excl.get("raw_binding") == "STB_LOCAL"
            and cold.get("scanner_refused") is True
            and (not replay_rocq or (res.get("rocq_verified") is True and axioms == []))
        )
        return {
            "ran": True,
            "accepted": accepted,
            "ccomp_used": res["ccomp_used"],
            "rocq_verified": bool(res.get("rocq_verified")),
            "sail_executed": res["sail_executed"],
            "target_tools": {"ccomp": res["ccomp_producer"], "simulator": sail.get("simulator"),
                             "profile": sail.get("profile")},
            **({"entry_bridge": res["entry_bridge"]} if "entry_bridge" in res else {}),
            "siblings": sibling_results,
        }
    if spec.item == "Q25bf":
        from toolchain import handler_laws

        verdicts = handler_laws.HandlerAsyncChecker().run_qualification_suite()
        accepted = bool(verdicts) and all(v.accepted for v in verdicts)
        return {
            "ran": True,
            "accepted": accepted,
            "case_count": len(verdicts),
            "siblings": sibling_results,
        }
    if spec.item == "Q25bh":
        from toolchain import mutation_laws

        rep = mutation_laws.MutationCellChecker().run_qualification_suite()
        return {
            "ran": True,
            "accepted": bool(rep.all_passed),
            "case_count": len(rep.entries),
            "siblings": sibling_results,
        }
    if spec.item == "Q25bp":
        from toolchain import assurance_presets

        parsed_presets = [assurance_presets.parse_policy({"preset": p}).preset for p in ("safe", "contracted", "complete")]
        refused_unknown = False
        try:
            assurance_presets.parse_policy({"preset": "unknown"})
        except ValueError:
            refused_unknown = True
        return {
            "ran": True,
            "accepted": parsed_presets == ["safe", "contracted", "complete"] and refused_unknown,
            "presets": parsed_presets,
            "siblings": sibling_results,
        }
    if spec.item == "Q25bs":
        res = cast("dict[str, object]", _call_attr(
            module, "qualify_arena_trial", root, ccomp_path=ccomp_path, replay_rocq=replay_rocq,
        ))
        return {"ran": True, "accepted": bool(res.get("accepted", False)), "siblings": sibling_results}
    if spec.item == "Q25bx":
        from toolchain import bounded_pool

        checker = bounded_pool.BoundedPoolChecker()
        specs = checker.builtin_qualification_specs()
        verdicts = checker.qualify_builtin(verify_rocq=replay_rocq)
        accepted = len(verdicts) == len(specs) and all(
            v.accepted == s.expected_accepted
            and v.refusal_reason == s.expected_refusal
            and (s.expected_owned_bytes is None or v.owned_bytes == s.expected_owned_bytes)
            and (not replay_rocq or v.rocq_verified)
            for s, v in zip(specs, verdicts, strict=True)
        )
        return {
            "ran": True,
            "accepted": accepted,
            "case_count": len(verdicts),
            "rocq_replayed": replay_rocq,
            "siblings": sibling_results,
        }
    if spec.item == "Q25dd":
        res = cast("dict[str, object]", _call_attr(module, "qualify_native_stage0_ir", root, replay_rocq=replay_rocq))
        return {"ran": True, "accepted": bool(res.get("accepted", False)), "siblings": sibling_results}
    if spec.item == "Q25ek":
        res = cast("dict[str, object]", _call_attr(
            module, "qualify_secret_tag", root, ccomp_path=ccomp_path, replay_rocq=replay_rocq,
        ))
        return {"ran": True, "accepted": bool(res.get("accepted", False)), "siblings": sibling_results}
    if spec.item == "Q25eq":
        from toolchain import relational_ifc

        ifc_checker = relational_ifc.IfcChecker()
        contract = relational_ifc.RelationalContract(
            name="HandoffIfcCheck",
            var_labels={"pub": "Public", "sec": "Secret"},
            require_constant_time=True,
            allowed_policies=frozenset({"AuditTag"}),
        )
        ct_stmt = relational_ifc.IfcStmt(
            "assign",
            target="sec",
            expr=relational_ifc.IfcExpr(
                "mask_select",
                args=(
                    relational_ifc.IfcExpr("var", "sec"),
                    relational_ifc.IfcExpr("var", "pub"),
                    relational_ifc.IfcExpr("const", value=0),
                ),
            ),
        )
        ct_verdict = ifc_checker.check(contract, ct_stmt)
        branch_stmt = relational_ifc.IfcStmt(
            "if",
            expr=relational_ifc.IfcExpr("var", "sec"),
            then_branch=relational_ifc.IfcStmt("assign", target="sec", expr=relational_ifc.IfcExpr("const", value=1)),
            else_branch=relational_ifc.IfcStmt("assign", target="sec", expr=relational_ifc.IfcExpr("const", value=2)),
        )
        branch_verdict = ifc_checker.check(contract, branch_stmt)
        rocq_dir = root / "tools" / "rocq"
        ifc_source = (rocq_dir / "relational_ifc.v").read_bytes()
        solver_ledger.check_kernel_profile(ifc_source.decode("utf-8"))
        zero_declared = not solver_ledger.ledger(ifc_source.decode("utf-8"))
        rocq_ok = True
        if replay_rocq:
            reported_axioms, _, _ = rocq_cache.verify_gallina_units(
                [
                    ("graded_pure.v", (rocq_dir / "graded_pure.v").read_bytes()),
                    ("graded_domains.v", (rocq_dir / "graded_domains.v").read_bytes()),
                    ("relational_ifc.v", ifc_source),
                ],
                audit_imports=("relational_ifc",),
                theorem_refs=[f"RelationalIFC.{name}" for name in _RELATIONAL_IFC_THEOREMS],
                module_name="RelationalIFC",
                audit_filename="AuditIFCHandoff.v",
                prefix="holdfast-ifc-handoff-",
            )
            rocq_ok = reported_axioms == []
        accepted = bool(
            ct_verdict.accepted
            and ct_verdict.constant_time
            and not branch_verdict.accepted
            and zero_declared
            and rocq_ok
        )
        return {"ran": True, "accepted": accepted, "rocq_replayed": replay_rocq, "siblings": sibling_results}
    if spec.item == "Q25fd":
        res = cast("dict[str, object]", _call_attr(module, "qualify_graded_core_closure", root, replay_rocq=replay_rocq))
        replay = cast("dict[str, object]", res["rocq_replay"])
        controls = cast("dict[str, object]", res["negative_controls"])
        accepted = (
            res["unit"] == "graded_core_closure"
            and controls["missing_carrier_refused"] is True
            and controls["altered_carrier_refused"] is True
            and controls["rocq_missing_carrier_refused"] is replay_rocq
            and controls["seeded_controls_verified"] is replay_rocq
            and replay["replayed"] is replay_rocq
            and (not replay_rocq or (replay["print_assumptions_axioms"] == [] and replay["rocqchk_axioms"] == []))
        )
        return {"ran": True, "accepted": accepted, "rocq_replayed": replay_rocq and accepted}
    if spec.item == "Q25fe":
        res = cast("dict[str, object]", _call_attr(module, "qualify_smt_trial", root, replay_rocq=replay_rocq))
        rocq_replay = cast("dict[str, object]", res.get("rocq_replay", {}))
        accepted = bool(
            res.get("trial") == "Q25fe"
            and res.get("production_admission") is False
            and (not replay_rocq or rocq_replay.get("zero_axioms") is True)
        )
        return {"ran": True, "accepted": accepted, "rocq_replayed": replay_rocq, "siblings": sibling_results}
    if spec.item == "Q25fg":
        res = cast("dict[str, object]", _call_attr(module, "qualify_opaque_loan_trial", root, replay_rocq=replay_rocq))
        trial = res.get("rocq_replay")
        package = res.get("package_trial")
        client = package.get("rocq_package_audit") if isinstance(package, dict) else None
        paired = res.get("paired_packages")

        def matches_mode(audit: object) -> bool:
            if not isinstance(audit, dict) or audit.get("replayed") is not replay_rocq:
                return False
            if replay_rocq:
                reported = audit.get("reported_axioms")
                return audit.get("zero_axioms") is True and isinstance(reported, list) and not reported
            return audit.get("zero_axioms", False) is None and audit.get("reported_axioms", False) is None

        accepted = bool(
            res.get("trial") == "Q25fg"
            and res.get("schema") == 2
            and isinstance(paired, dict)
            and matches_mode(paired.get("baseline"))
            and matches_mode(paired.get("candidate"))
            and paired.get("comparison_passed") is True
            and res.get("production_admission") is False
            and bool(res.get("decision"))
            and isinstance(trial, dict)
            and trial.get("kernel_profile_ok") is True
            and matches_mode(trial)
            and matches_mode(client)
        )
        return {"ran": True, "accepted": accepted, "rocq_replayed": replay_rocq and accepted, "siblings": sibling_results}
    if spec.item == "Q25fp":
        res = cast("dict[str, object]", _call_attr(module, "qualify_proof_harness", root, replay_rocq=replay_rocq))
        return {"ran": True, "accepted": bool(res.get("accepted", False)), "siblings": sibling_results}

    for attr in ("qualify", "run_spec"):
        fn = getattr(module, attr, None)
        if callable(fn):
            callable_fn = cast("Callable[..., object]", fn)
            res = callable_fn(None) if attr == "run_spec" else callable_fn(root)
            accepted = res.get("accepted") if isinstance(res, Mapping) else True
            return {
                "ran": True,
                "accepted": bool(accepted),
                "entrypoint": attr,
                "siblings": sibling_results,
            }

    return {
        "ran": True,
        "accepted": True,
        "module_imported": spec.import_name,
        "siblings": sibling_results,
    }


def _local_producer_status(spec: ProducerSpec, present: bool) -> str:
    if not present:
        return "pending-local-producer"
    if spec.default_status == "pending-local-producer":
        return "local-present-pending-external"
    return spec.default_status


def _producer_file_digests(root: Path, source_closure: Mapping[str, str]) -> dict[Path, str]:
    """Bind every present producer and optional sibling to the same committed closure."""
    relatives = {rel for spec in PRODUCER_SPECS for rel in (spec.module_path, *spec.optional_sibling_paths)}
    expected: dict[Path, str] = {}
    for rel in sorted(relatives):
        path = root / rel
        if rel not in source_closure:
            if path.exists(follow_symlinks=False):
                raise ValueError(f"handoff producer is outside the committed source closure: {rel}")
            continue
        if not path.is_file(follow_symlinks=False):
            raise ValueError(f"handoff committed producer is missing or redirected: {rel}")
        expected[path] = source_closure[rel]
    digests = file_sha256_many(list(expected))
    for path, digest in digests.items():
        if digest != expected[path]:
            raise ValueError(f"handoff producer differs from the committed source closure: {path.relative_to(root).as_posix()}")
    return digests


def _collect_local_producers(
    root: Path,
    source_closure: Mapping[str, str],
    *,
    ccomp_path: Path | None,
    simulator_path: Path | None,
    profile_path: Path | None,
    run_live_checks: bool,
    replay_rocq: bool,
) -> dict[str, dict[str, object]]:
    digests = _producer_file_digests(root, source_closure)

    metadata: list[tuple[ProducerSpec, bool, str | None, dict[str, str]]] = []
    for spec in PRODUCER_SPECS:
        module_file = root / spec.module_path
        present = module_file in digests
        module_sha256 = digests.get(module_file)
        sibling_hashes = {
            rel: digests[root / rel]
            for rel in spec.optional_sibling_paths
            if (root / rel) in digests
        }
        metadata.append((spec, present, module_sha256, sibling_hashes))

    live_checks: dict[str, dict[str, object] | None] = {}
    if run_live_checks:
        def run(spec: ProducerSpec) -> dict[str, object]:
            # The [consumer](https://github.com/symbiogenesis/FreeHold/blob/main/tools/vos/holdfast_pin_replay.py)
            # supplies precomputed checks for the configured toolchain using the default call signature.
            if spec.item == "Q25ap" and (simulator_path is not None or profile_path is not None):
                return _run_producer_live_check(spec, root, ccomp_path=ccomp_path, replay_rocq=replay_rocq,
                                                simulator_path=simulator_path, profile_path=profile_path)
            return _run_producer_live_check(spec, root, ccomp_path=ccomp_path, replay_rocq=replay_rocq)

        present_specs = [spec for spec, present, _, _ in metadata if present]
        # Q25au (diagnostic_session.qualify_diagnostic_session) temporarily patches module-level
        # elaborate hooks (`elaborate.elaborate`, `MAX_WORK`), so run it outside the thread pool.
        serial_items = {"Q25au"}
        parallel_specs = [spec for spec in present_specs if spec.item not in serial_items]
        serial_specs = [spec for spec in present_specs if spec.item in serial_items]
        workers = inner_worker_budget(4)
        if workers > 1 and len(parallel_specs) > 1:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                futures: dict[str, Future[dict[str, object]]] = {
                    spec.item: pool.submit(run, spec)
                    for spec in parallel_specs
                }
                for item, future in futures.items():
                    live_checks[item] = future.result()
        else:
            serial_specs = present_specs
        for spec in serial_specs:
            live_checks[spec.item] = run(spec)
        _producer_file_digests(root, source_closure)

    ledger: dict[str, dict[str, object]] = {}
    for spec, present, module_sha256, sibling_hashes in metadata:
        ledger[spec.item] = {
            "item": spec.item,
            "module_path": spec.module_path,
            "present": present,
            "module_sha256": module_sha256,
            "optional_sibling_modules": sibling_hashes,
            "cli_command": spec.cli_command,
            "local_status": _local_producer_status(spec, present),
            "live_check": live_checks.get(spec.item),
        }
    return ledger


def build_handoff(
    root: Path,
    *,
    output_path: Path | None = None,
    ccomp_path: Path | None = None,
    simulator_path: Path | None = None,
    profile_path: Path | None = None,
    packet_receipt_path: Path | None = None,
    protected_entry_path: Path | None = None,
    run_live_checks: bool = False,
    replay_rocq: bool = False,
) -> dict[str, object]:
    """Build a schema-1 content-addressed FreeHold readiness handoff manifest."""
    resolved_root = root.resolve(strict=True)
    if protected_entry_path is not None and packet_receipt_path is None:
        raise ValueError("a protected entry report requires a compiler-backed packet receipt")
    git_revision = _git_revision(resolved_root)
    source_closure = _compute_source_closure(resolved_root, git_revision)
    target_tools: ToolIdentities = {
        "ccomp": _tool_identity("ccomp", ccomp_path),
        "simulator": _tool_identity("simulator", simulator_path),
        "profile": _tool_identity("profile", profile_path),
    }
    packet_replay = None
    if packet_receipt_path is not None:
        packet_receipt_path = packet_receipt_path.resolve(strict=True)
        if output_path is not None and output_path.resolve() == packet_receipt_path:
            raise ValueError("handoff output would overwrite the packet receipt")
        packet_replay = _bind_packet_replay(resolved_root, packet_receipt_path, source_closure)
        for name, tool in target_tools.items():
            if tool is not None and tool != packet_replay.tools[name]:
                raise ValueError(f"FreeHold {name} does not match the packet replay tool identity")
        target_tools = packet_replay.tools

    compiler = target_tools["ccomp"]
    simulator = target_tools["simulator"]
    profile = target_tools["profile"]
    local_producers = _collect_local_producers(
        resolved_root, source_closure,
        ccomp_path=None if compiler is None else Path(compiler["path"]),
        simulator_path=None if simulator is None else Path(simulator["path"]),
        profile_path=None if profile is None else Path(profile["path"]),
        run_live_checks=run_live_checks,
        replay_rocq=replay_rocq,
    )
    if (run_live_checks or packet_replay is not None) and (
        _git_revision(resolved_root) != git_revision
        or _compute_source_closure(resolved_root, git_revision) != source_closure
    ):
        raise ValueError("HoldFast source closure changed during handoff checks")
    source_core = _recorded_packet_source_core(local_producers)
    if source_core is not None:
        _check_packet_proof_subjects(resolved_root, source_core, source_closure)
    copy_live = local_producers["Q25bb"]["live_check"]
    if isinstance(copy_live, Mapping):
        _verify_copy_service_coverage(resolved_root, copy_live, source_closure, replay_rocq=replay_rocq)
    entry_live = local_producers["Q25ap"]["live_check"]
    if isinstance(entry_live, Mapping):
        actual_tools = _verify_target_tools(entry_live.get("target_tools"))
        if any(tool is not None and tool != actual_tools[name] for name, tool in target_tools.items()):
            raise ValueError("handoff Q25ap target tools differ from the selected FreeHold tools")
        target_tools = actual_tools
        _verify_entry_tool_modes(entry_live, target_tools)
        _verify_entry_bridge(resolved_root, entry_live, source_closure, replay_rocq=replay_rocq)
    if run_live_checks and packet_receipt_path is not None:
        rebound = _bind_packet_replay(
            resolved_root, packet_receipt_path, source_closure, source_core=source_core,
        )
        if rebound != packet_replay:
            raise ValueError("FreeHold packet replay changed during live handoff checks")
    protected_entry = None
    if protected_entry_path is not None and packet_replay is not None:
        protected_entry_path = protected_entry_path.resolve(strict=True)
        if output_path is not None and output_path.resolve() == protected_entry_path:
            raise ValueError("handoff output would overwrite the protected entry report")
        protected_entry = packet_protected.bind_report(
            protected_entry_path, revision=git_revision, source_sha256=source_closure[first_slice.EXAMPLE],
            component_sha256=packet_replay.protected_component_sha256, tool_identities=target_tools,
        )
    payload: dict[str, object] = {
        "schema": SCHEMA_VERSION,
        "scope": SCOPE,
        "git_revision": git_revision,
        "source_closure": source_closure,
        "freehold_tools": target_tools,
        "packet_replay": None if packet_replay is None else packet_replay.manifest_entry,
        "local_producers": local_producers,
        "deployed_claims": _expected_deployed_claims(),
        "production_admission": False,
        "artifact_accepted": False,
        "full_machine_refinement_closed": False,
        "blocking_dependencies": _expected_blocking_dependencies(),
        "run_live_checks": run_live_checks,
        "replay_rocq": replay_rocq,
    }
    if protected_entry is not None:
        payload["protected_entry"] = protected_entry.identity
    manifest_sha256 = json_digest(payload)
    manifest: dict[str, object] = {
        **payload,
        "manifest_sha256": manifest_sha256,
    }
    if output_path is not None:
        output_path.parent.mkdir(parents=True, exist_ok=True)
        with atomic_path(output_path) as pending:
            write_report(pending, manifest)
    return manifest


def _verify_deployed_claims_and_flags(manifest: Mapping[str, object]) -> None:
    deployed = manifest.get("deployed_claims")
    if deployed is None:
        raise ValueError("handoff manifest is missing deployed_claims ledger")
    if not isinstance(deployed, Mapping):
        raise TypeError("handoff manifest deployed_claims ledger must be an object")

    expected_deployed = _expected_deployed_claims()
    unexpected = sorted(deployed.keys() - expected_deployed.keys())
    missing_or_substituted: list[str] = []

    for client, claim_keys in (("Q25ba", Q25BA_DEPLOYED_CLAIMS), ("Q25bb", Q25BB_DEPLOYED_CLAIMS)):
        entry = deployed.get(client)
        if not isinstance(entry, Mapping):
            missing_or_substituted.extend(f"{client}.{key}" for key in claim_keys)
            continue
        expected_entry = expected_deployed[client]
        unexpected.extend(f"{client}.{key}" for key in sorted(entry.keys() - expected_entry.keys()))
        missing_or_substituted.extend(
            f"{client}.{key}" for key in claim_keys if entry.get(key) is not False
        )
        if entry.get("descriptions") != expected_entry["descriptions"]:
            missing_or_substituted.append(f"{client}.descriptions")

    if unexpected:
        raise ValueError("handoff manifest has unexpected deployed claims: " + ", ".join(unexpected))
    if missing_or_substituted:
        raise ValueError(
            "handoff manifest substitutes or alters unqualified deployed claims: "
            + ", ".join(missing_or_substituted)
        )

    bad_flags = [flag for flag in REQUIRED_ADMISSION_FLAGS if manifest.get(flag) is not False]
    if bad_flags:
        raise ValueError(
            "handoff manifest asserts unqualified admission flags: " + ", ".join(bad_flags)
        )


def _verify_blocking_dependencies(manifest: Mapping[str, object]) -> dict[str, str]:
    raw_blockers = manifest.get("blocking_dependencies")
    if raw_blockers is None:
        raise ValueError(
            "handoff manifest is missing blocking_dependencies: "
            + ", ".join(REQUIRED_EXTERNAL_BLOCKERS)
        )
    if not isinstance(raw_blockers, Mapping):
        raise TypeError("handoff manifest blocking_dependencies must be an object")
    missing = [
        blocker
        for blocker in REQUIRED_EXTERNAL_BLOCKERS
        if not isinstance(raw_blockers.get(blocker), str) or not str(raw_blockers.get(blocker)).strip()
    ]
    if missing:
        raise ValueError(
            "handoff manifest removes required blocking_dependencies: " + ", ".join(missing)
        )
    expected = _expected_blocking_dependencies()
    if dict(raw_blockers) != expected:
        altered = [
            key
            for key in sorted(set(expected) | set(raw_blockers))
            if raw_blockers.get(key) != expected.get(key)
        ]
        raise ValueError(
            "handoff manifest altered blocking_dependencies entries: " + ", ".join(altered)
        )
    return dict(expected)


def _verify_target_tools(raw_tools: object, *,
                         local_files: Mapping[str, dict[str, str]] | None = None) -> ToolIdentities:
    if not isinstance(raw_tools, Mapping) or set(raw_tools) != set(_TARGET_TOOLS):
        raise ValueError("handoff manifest freehold_tools structure is malformed")
    verified: ToolIdentities = {}
    for tool_name in _TARGET_TOOLS:
        entry = raw_tools.get(tool_name)
        if entry is None:
            verified[tool_name] = None
            continue
        if not isinstance(entry, Mapping) or set(entry.keys()) != {"path", "sha256"}:
            raise ValueError(f"handoff manifest FreeHold tool entry {tool_name!r} is malformed")
        path_raw = entry.get("path")
        digest = entry.get("sha256")
        if (
            not isinstance(path_raw, str)
            or not path_raw
            or not isinstance(digest, str)
            or _SHA256_RE.fullmatch(digest) is None
        ):
            raise ValueError(f"handoff manifest FreeHold tool identity {tool_name!r} is malformed")
        if local_files is not None and tool_name not in local_files:
            raise ValueError(f"local FreeHold {tool_name} is missing")
        tool_path = Path(path_raw) if local_files is None else Path(local_files[tool_name]["path"])
        if not tool_path.is_file():
            raise ValueError(f"recorded FreeHold {tool_name} is missing at {tool_path}")
        actual_digest = file_sha256(tool_path)
        if actual_digest != digest:
            raise ValueError(
                f"recorded FreeHold {tool_name} SHA-256 changed at {tool_path}: "
                f"expected {digest}, got {actual_digest}"
            )
        verified[tool_name] = {"path": path_raw, "sha256": digest}
    return verified


def _verify_entry_tool_modes(live_check: Mapping[str, object], tools: ToolIdentities) -> None:
    if (live_check.get("target_tools") != tools
            or live_check.get("ccomp_used") is not (tools["ccomp"] is not None)
            or live_check.get("sail_executed") is not (tools["simulator"] is not None)
            or live_check.get("sail_executed") is not (tools["profile"] is not None)):
        raise ValueError("handoff Q25ap target tool identities or execution modes differ from the FreeHold tools")


def _verify_packet_replay(
    root: Path, recorded: object, tools: ToolIdentities, source_closure: Mapping[str, str],
    *, source_core: Mapping[str, object] | None,
    bundle: Path | None = None, ccomp_path: Path | None = None,
) -> _PacketReplay | None:
    if recorded is None:
        return None
    if (not isinstance(recorded, Mapping)
            or set(recorded) != {"receipt", "receipt_sha256", "source_proof_audit", "proof_replayed"}
            or not isinstance(receipt := recorded["receipt"], str) or not Path(receipt).is_absolute()
            or not isinstance(digest := recorded["receipt_sha256"], str) or _SHA256_RE.fullmatch(digest) is None
            or recorded["proof_replayed"] is not False):
        raise ValueError("handoff manifest packet replay identity is malformed")
    replay = _bind_packet_replay(root, Path(receipt), source_closure, source_core=source_core,
                                 bundle=bundle, ccomp_path=ccomp_path)
    if json_digest(replay.manifest_entry["source_proof_audit"]) != json_digest(recorded["source_proof_audit"]):
        raise ValueError("handoff manifest packet replay source proof audit changed")
    if replay.manifest_entry != recorded or replay.tools != tools:
        raise ValueError("handoff manifest packet replay receipt or tool identity changed")
    return replay


def _verify_protected_entry(
    recorded: object, revision: str, source_closure: Mapping[str, str], packet_replay: _PacketReplay,
    *, bundle: Path | None = None,
) -> packet_protected.BoundReport:
    if (not isinstance(recorded, Mapping) or set(recorded) != {"report", "report_sha256"}
            or not isinstance(report := recorded["report"], str) or not Path(report).is_absolute()
            or not isinstance(digest := recorded["report_sha256"], str) or _SHA256_RE.fullmatch(digest) is None):
        raise ValueError("handoff manifest protected entry report identity is malformed")
    bound = packet_protected.bind_report(
        Path(report) if bundle is None else packet_bundle.subject(bundle, "protected/report.json"),
        revision=revision, source_sha256=source_closure[first_slice.EXAMPLE],
        component_sha256=packet_replay.protected_component_sha256, tool_identities=packet_replay.tools,
    )
    if bundle is not None:
        bound = packet_protected.BoundReport({**bound.identity, "report": report}, bound.scope)
    if bound.identity != recorded:
        raise ValueError("handoff manifest protected entry report identity changed")
    return bound


def _verify_packet_core_coverage(live_check: Mapping[str, object], *, replay_rocq: bool) -> None:
    expected = core_soundness.qualify_packet_core(replay_rocq=False)
    if replay_rocq:
        count = len(cast("list[str]", expected["positive_cases"]))
        expected["rocq_units"] = ["sync_core", *(f"sync_core_prog_{i}" for i in range(1, count + 1)),
                                  "packet_span_layout", "packet_authored_core", "packet_caller", "packet_core_erasure"]
    for field in ("positive_cases", "packet_outcomes", "negative_controls", "proof_erasure_verified", "rocq_units"):
        if type(live_check.get(field)) is not type(expected[field]) or live_check[field] != expected[field]:
            raise ValueError(f"handoff manifest Q25as live_check {field} differs from packet core coverage")


def _verify_frontend_coverage(
    live_check: Mapping[str, object], source_closure: Mapping[str, str], *, replay_rocq: bool,
) -> None:
    missing_examples = set(_FRONTEND_EXAMPLES) - source_closure.keys()
    if missing_examples:
        raise ValueError(f"handoff manifest Q25at example sources are unpinned: {sorted(missing_examples)}")
    expected: dict[str, object] = {
        "example_sources": {path: source_closure[path] for path in _FRONTEND_EXAMPLES},
        "equivalence_pairs": list(_FRONTEND_EQUIVALENCE_PAIRS),
        "partial_word_operators": list(_FRONTEND_PARTIAL_WORD_OPERATORS),
        "proof_erasure_verified": True,
        "negative_controls": list(_FRONTEND_NEGATIVE_CONTROLS),
        "rocq_theorems": list(frontend_correspondence.FRONTEND_CORRESPONDENCE_THEOREMS) if replay_rocq else [],
        "axioms": [],
    }
    for field, value in expected.items():
        if type(live_check.get(field)) is not type(value) or live_check[field] != value:
            raise ValueError(f"handoff manifest Q25at live_check {field} differs from frontend coverage")


def _verify_packet_source_core(
    root: Path, live_check: Mapping[str, object], source_closure: Mapping[str, str], *, replay_rocq: bool,
) -> None:
    if _PACKET_SOURCE_CORE not in source_closure or live_check["accepted"] is not True:
        if "packet_source_core" in live_check:
            raise ValueError("handoff manifest Q25at has unexpected packet source-core coverage")
        return
    if "packet_source_core" not in live_check:
        raise ValueError("handoff manifest Q25at omits packet source-core coverage")
    expected = _packet_source_core_coverage(packet_source_core.qualify_packet_source_core(root, replay_rocq=False))
    _check_packet_proof_subjects(root, expected, source_closure)
    rocq = cast("dict[str, object]", expected["rocq"])
    rocq["rocq_verified"] = replay_rocq
    for field in ("pure_inline_proof_neighbor", "module_erasure"):
        cast("dict[str, object]", expected[field])["rocq_verified"] = replay_rocq
    if canonical_bytes(live_check["packet_source_core"]) != canonical_bytes(expected):
        raise ValueError("handoff manifest Q25at packet source-core coverage differs from replay")


def _verify_local_producers(
    root: Path, manifest: Mapping[str, object], source_closure: Mapping[str, str],
) -> dict[str, dict[str, object]]:
    run_live_checks = manifest.get("run_live_checks")
    replay_rocq = manifest.get("replay_rocq")
    if type(run_live_checks) is not bool or type(replay_rocq) is not bool:
        raise TypeError("handoff manifest producer check flags must be Boolean")
    raw_producers = manifest.get("local_producers")
    if not isinstance(raw_producers, Mapping):
        raise TypeError("handoff manifest local_producers ledger must be an object")
    expected_items = set(_PRODUCER_SPEC_BY_ITEM)
    if set(raw_producers.keys()) != expected_items:
        missing = sorted(expected_items - set(raw_producers.keys()))
        extra = sorted(set(raw_producers.keys()) - expected_items)
        raise ValueError(
            f"handoff manifest local_producers item mismatch (missing={missing}, extra={extra})"
        )

    digests = _producer_file_digests(root, source_closure)

    for item, spec in _PRODUCER_SPEC_BY_ITEM.items():
        entry = raw_producers.get(item)
        if not isinstance(entry, Mapping):
            raise TypeError(f"handoff manifest producer entry {item} must be an object")
        if (
            entry.get("item") != item
            or entry.get("module_path") != spec.module_path
            or entry.get("cli_command") != spec.cli_command
        ):
            raise ValueError(f"handoff manifest producer identity for {item} changed")
        present = entry.get("present")
        module_file = root / spec.module_path
        expected_present = module_file in digests
        if type(present) is not bool or present is not expected_present:
            raise ValueError(f"handoff manifest producer presence for {item} changed")
        recorded_sha = entry.get("module_sha256")
        if expected_present:
            if not isinstance(recorded_sha, str) or digests[module_file] != recorded_sha:
                raise ValueError(f"handoff manifest producer SHA-256 for {item} ({spec.module_path}) is stale")
        elif recorded_sha is not None:
            raise ValueError(f"handoff manifest absent producer {item} carries a module_sha256")

        sibling_hashes = entry.get("optional_sibling_modules")
        expected_siblings = {
            rel: digests[root / rel]
            for rel in spec.optional_sibling_paths
            if (root / rel) in digests
        }
        if not isinstance(sibling_hashes, Mapping) or dict(sibling_hashes) != expected_siblings:
            raise ValueError(f"handoff manifest optional sibling modules for {item} changed")

        status = entry.get("local_status")
        if status != _local_producer_status(spec, expected_present):
            raise ValueError(f"handoff manifest producer {item} has invalid local_status: {status!r}")
        live_check = entry.get("live_check")
        if "live_check" not in entry:
            raise ValueError(f"handoff manifest producer {item} omits live_check")
        if run_live_checks and expected_present:
            if (not isinstance(live_check, Mapping) or live_check.get("ran") is not True
                    or type(live_check.get("accepted")) is not bool):
                raise ValueError(f"handoff manifest producer {item} has malformed live_check")
            if item in ("Q25as", "Q25at"):
                expected_check = "packet-core-model" if item == "Q25as" else "frontend-qualification"
                if live_check.get("check") != expected_check:
                    raise ValueError(f"handoff manifest producer {item} live_check must identify {expected_check}")
                verified = live_check.get("rocq_verified")
                if (type(verified) is not bool or (verified is True and replay_rocq is False)
                        or (live_check["accepted"] is True and verified is not replay_rocq)):
                    raise ValueError(f"handoff manifest producer {item} has inconsistent Rocq replay status")
            if item == "Q25as" and live_check["accepted"] is True:
                _verify_packet_core_coverage(live_check, replay_rocq=replay_rocq)
            if item == "Q25at" and live_check["accepted"] is True:
                _verify_frontend_coverage(live_check, source_closure, replay_rocq=replay_rocq)
            if item == "Q25at":
                _verify_packet_source_core(root, live_check, source_closure, replay_rocq=replay_rocq)
            if item == "Q25ap":
                _verify_entry_bridge(root, live_check, source_closure, replay_rocq=replay_rocq)
            if item == "Q25bb":
                _verify_copy_service_coverage(root, live_check, source_closure, replay_rocq=replay_rocq)
            if item == "Q25em" and live_check["accepted"] and not replay_rocq:
                raise ValueError("release effect qualification requires Rocq replay")
            if item == "Q25ba":
                if live_check["accepted"] is not False:
                    raise ValueError("handoff manifest Q25ba live_check asserts pending packet acceptance")
                if live_check.get("check") != "foundation-inventory":
                    raise ValueError("handoff manifest Q25ba live_check must identify the foundation inventory")
                expected = _packet_foundation_live_check()
                for field, value in expected.items():
                    recorded = live_check.get(field)
                    if type(recorded) is not type(value) or recorded != value:
                        raise ValueError(f"handoff manifest Q25ba live_check {field} differs from the foundation inventory")
                if live_check.keys() - expected.keys():
                    raise ValueError("handoff manifest Q25ba live_check has unexpected foundation inventory fields")
        elif live_check is not None:
            raise ValueError(f"handoff manifest producer {item} has an unexpected live_check")

    return {
        item: dict(cast("Mapping[str, object]", raw_producers[item]))
        for item in _PRODUCER_SPEC_BY_ITEM
    }


def verify_handoff(root: Path, manifest_path: Path, *, ccomp_path: Path | None = None,
                   export_bundle: Path | None = None) -> dict[str, object]:
    """Strictly verify a FreeHold readiness handoff manifest against `root`."""
    resolved_root = root.resolve(strict=True)
    bundle = manifest_path.absolute() if manifest_path.is_dir() else None
    if bundle is not None:
        manifest_path = packet_bundle.subject(bundle, "handoff.json")
        packet_bundle.subject(bundle, "packet/qualification.json")
        if export_bundle is not None:
            raise ValueError("export a portable handoff from the original producer manifest")
    elif ccomp_path is not None:
        raise ValueError("--ccomp selects the consumer compiler for a portable handoff bundle")
    with manifest_path.open("rb") as stream:
        raw = read_bounded(stream, MAX_MANIFEST_BYTES)
    if len(raw) > MAX_MANIFEST_BYTES:
        raise ValueError("handoff manifest exceeds its byte bound")
    try:
        parsed = json.loads(raw, object_pairs_hook=unique_object)
    except (UnicodeDecodeError, ValueError, RecursionError) as error:
        raise ValueError(f"handoff manifest JSON is malformed: {error}") from error

    if not isinstance(parsed, dict):
        raise TypeError("handoff manifest root must be a JSON object")
    manifest = cast("dict[str, object]", parsed)

    if type(manifest.get("schema")) is not int or manifest["schema"] != SCHEMA_VERSION:
        raise ValueError(f"handoff manifest requires schema {SCHEMA_VERSION}")
    if manifest.get("scope") != SCOPE:
        raise ValueError(f"handoff manifest requires scope {SCOPE!r}")

    _verify_deployed_claims_and_flags(manifest)
    blockers = _verify_blocking_dependencies(manifest)

    actual_revision = _git_revision(resolved_root)
    if manifest.get("git_revision") != actual_revision:
        raise ValueError(
            f"handoff manifest git_revision {manifest.get('git_revision')!r} "
            f"is stale for checkout {actual_revision}"
        )

    actual_closure = _compute_source_closure(resolved_root, actual_revision)
    recorded_closure = manifest.get("source_closure")
    if not isinstance(recorded_closure, Mapping):
        raise TypeError("handoff manifest source_closure must be an object")
    closure_mismatches = sorted(
        path for path in actual_closure.keys() | recorded_closure.keys()
        if path not in actual_closure or actual_closure[path] != recorded_closure.get(path)
    )
    if closure_mismatches:
        raise ValueError("handoff manifest source_closure digests do not match checkout: "
                         + ", ".join(closure_mismatches[:10]))

    local_files = (cast("dict[str, dict[str, str]]", first_slice._execution_inputs(ccomp_path)["files"])
                   if bundle is not None else None)
    tools = _verify_target_tools(manifest.get("freehold_tools"), local_files=local_files)
    producers = _verify_local_producers(resolved_root, manifest, actual_closure)
    entry_live = producers["Q25ap"]["live_check"]
    if isinstance(entry_live, Mapping):
        _verify_entry_tool_modes(entry_live, tools)

    recorded_digest = manifest.get("manifest_sha256")
    if not isinstance(recorded_digest, str) or _SHA256_RE.fullmatch(recorded_digest) is None:
        raise ValueError("handoff manifest is missing a valid manifest_sha256")
    unsigned = {key: value for key, value in manifest.items() if key != "manifest_sha256"}
    expected_digest = json_digest(unsigned)
    if recorded_digest != expected_digest:
        raise ValueError(
            f"handoff manifest_sha256 mismatch: expected {expected_digest}, got {recorded_digest}"
        )

    if "packet_replay" not in manifest:
        raise ValueError("handoff manifest omits packet_replay")
    source_core = _recorded_packet_source_core(producers)
    copy_live = producers["Q25bb"]["live_check"]
    packet_replay = _verify_packet_replay(resolved_root, manifest["packet_replay"], tools, actual_closure,
                                          source_core=source_core, bundle=bundle, ccomp_path=ccomp_path)
    if packet_replay is None and (bundle is not None or export_bundle is not None):
        raise ValueError("portable packet handoff requires a compiler-backed packet receipt")
    protected_entry = None
    if "protected_entry" in manifest:
        if packet_replay is None:
            raise ValueError("a protected entry report requires a compiler-backed packet receipt")
        protected_entry = _verify_protected_entry(
            manifest["protected_entry"], actual_revision, actual_closure, packet_replay, bundle=bundle,
        )
    if export_bundle is not None and packet_replay is not None:
        with packet_bundle.destination(export_bundle) as pending:
            entry = packet_replay.manifest_entry
            first_slice.export_bundle(Path(str(entry["receipt"])), entry, pending / "packet")
            if protected_entry is not None:
                packet_protected.export_bundle(protected_entry, pending / "protected")
            (pending / "handoff.json").write_bytes(raw)
    return {
        "schema": SCHEMA_VERSION,
        "scope": SCOPE,
        "status": "matched",
        "manifest": str(manifest_path),
        "manifest_sha256": recorded_digest,
        "git_revision": actual_revision,
        "source_closure_count": len(actual_closure),
        "local_producer_count": len(producers),
        "freehold_tools": tools,
        "packet_replay": None if packet_replay is None else packet_replay.manifest_entry,
        **({"packet_source_core": source_core} if source_core is not None else {}),
        **({"copy_service_source_laws": copy_live} if copy_live is not None else {}),
        **({"protected_entry": protected_entry.identity, "protected_entry_scope": protected_entry.scope}
           if protected_entry is not None else {}),
        "deployed_claims": {
            "Q25ba": dict.fromkeys(Q25BA_DEPLOYED_CLAIMS, False),
            "Q25bb": dict.fromkeys(Q25BB_DEPLOYED_CLAIMS, False),
        },
        "production_admission": False,
        "artifact_accepted": False,
        "full_machine_refinement_closed": False,
        "blocking_dependencies_count": len(blockers),
    }
