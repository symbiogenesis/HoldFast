# SPDX-License-Identifier: Apache-2.0
"""Recheck the [source metatheory](../../PLAN.md#type-system-and-verifier-metatheory) in one fresh Rocq directory."""

import json
import subprocess
from pathlib import Path

from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import unique_object

type Group = tuple[tuple[str, ...], tuple[str, ...]]
_CORE = ("sync_core", "source_contracts", "source_contracts_review", "source_contracts_core")
_CONTRACTS: Group = (
    (*_CORE, "source_contracts_manifest", "source_contracts_locals", "source_contracts_tables",
     "source_contracts_finite_review", "source_contracts_rank", "source_contracts_language",
     "source_contracts_rank_review"),
    (
        *(f"ContractReview.{name}" for name in (
            "execution", "derivation", "vc", "ordered", "snapshot", "weakest", "exact",
            "decorate", "width", "answer", "witness", "protected", "nested",
        )),
        "Contracts.Nested.saved_outer", "Contracts.Nested.not_enough",
        "Contracts.Nested.no_decrease", "Contracts.Nested.insufficient",
        "Contracts.Guarded.both", "Contracts.Guarded.missing_cleanup",
        "Contracts.Guarded.swapped", "Contracts.Guarded.stale", "Contracts.Guarded.unavailable",
        "ContractCore.simulation", "ContractCore.weakest", "ContractCore.exact", "ContractCore.derivable",
        "ContractCore.error_prefix", "ContractCore.unreachable_write", "ContractCore.missing",
        *(f"FiniteReview.{name}" for name in (
            "public_calls", "execution", "inventory", "omission", "encoding", "locals", "express", "saved",
            "lookup", "executable", "completeness", "supplied", "complete", "missing_error", "cleanup",
            "order", "stale", "framing", "histories",
        )),
        "Manifest.sufficient", "Tables.correspondence", "Rank.correspondence", "LocalSource.simulation",
        *(f"RankReview.{name}" for name in (
            "minimum", "sufficient", "decreasing", "expressions", "case_split", "frame", "summary",
            "call", "requires_entry", "erasure", "check_final_head", "completeness", "checked", "saved",
            "nested_valid", "back_edge", "inadequate", "both_exits", "partial",
        )),
    ),
)
_SAFETY: Group = (
    (*_CORE, "source_safety_resources", "source_safety", "source_safety_steps",
     "source_safety_review", "source_contracts_safety", "source_safety_calls", "source_safety_execution",
     "source_safety_chain", "source_safety_calls_review", "source_safety_vc", "source_safety_vc_review",
     "source_safety_ranges", "source_safety_protected", "source_safety_range_call", "source_safety_ranges_review",
     "source_safety_exclusive", "source_safety_exclusive_review"),
    ("SourceResources.acquire", "SourceResources.close", "SourceResources.finish", "SourceResources.handoff",
     "SourceSafety.progress", "SourceSafety.safety", "SourceSafety.substitution", "SourceSafety.instantiate",
     "SourceSteps.preservation", "SourceSteps.prefixes", "SourceSteps.termination",
     "SourceReview.every_prefix", "SourceReview.read", "SourceReview.missing", "SourceReview.accepted",
     "SourceSafety.blocked", "SourceReview.reborrow", "SourceReview.malformed", "SourceReview.completion",
     "CoreReview.exact", "CoreReview.rules", "CoreReview.all_exits", "CoreReview.read_view", "CoreReview.writer_blocked",
     *(f"CallReview.{name}" for name in (
         "termination", "stable_expansion", "every_prefix", "correspondence", "erasure", "duties",
         "last_reader", "recursive_service", "opaque", "history", "short", "stalled", "undercharged", "strict",
     )),
     "ClientReview.independent", "ClientReview.public_only", "ClientReview.no_summary", "ClientReview.required_error",
     "ExclusiveReview.decision", "ExclusiveReview.writeback", "ExclusiveReview.controls",
     *(f"RangeReview.{name}" for name in (
         "decision", "separation", "typing", "restoration", "every_prefix", "cleanup", "provider", "privacy",
         "exact_check", "certified", "checked_invocation", "opaque", "reuse", "inhabited", "reject", "temporary", "exits",
     ))),
)
_LOANS: Group = (
    ("loan_semantics", "loan_saturation", "loan_soundness", "loan_saturation_audit", "loan_saturation_exit",
     "loan_region_review",
     "release_effects", "helper_saturation", "graded_pure", "graded_reconstruction",
     "graded_domains", "graded_modal", "graded_modal_reconstruction", "graded_core",
     "graded_core_meta_base", "graded_core_source", "graded_core_reconstruction", "graded_core_review"),
    (
        *(f"LoanSaturationAudit.{name}" for name in (
            "exact", "terminates", "answers", "decision", "validates_iff", "least",
            "all_paths", "certificate_exact", "scoped_exact",
        )),
        "LoanExitAudit.correspondence", "LoanExitAudit.validation", "LoanExitAudit.decision",
        "RegionClosure.check", "Region.live_iff", "Region.subset_iff", "Region.forward_iff",
        "Region.active_iff", "Region.validation", "RegionDiagnostics.solution_iff",
        "RegionDiagnostics.outlives_iff", "RegionDiagnostics.escape_iff", "RegionDiagnostics.validation",
        "RegionQueries.queries",
        "HelperAudit.terminates", "HelperAudit.exact", "HelperAudit.least", "HelperAudit.restored",
        "HelperAudit.decision", "HelperAudit.controls",
        "GradeAudit.telescope", "GradeAudit.reconstruction", "GradeAudit.exact", "GradeAudit.bounded",
        "GradeAudit.rejection", "GradeAudit.later_type_only",
        "ModalAudit.exact", "ModalAudit.bounded", "ModalAudit.rejection", "ModalAudit.least",
        "ModalAudit.unique_rows", "ModalAudit.controls", "ModalAudit.indexed_slack",
        *(f"CoreReconstruction.{name}" for name in (
            "alpha", "indices", "types", "levels", "telescope", "subtype", "infer",
            "reconstruction", "rejection", "unique", "open_reconstruction", "batch",
        )),
        "GradedReplayAudit.exact", "GradedReplayAudit.subgraded", "GradedReplayAudit.open_binders",
        "GradedReplayAudit.telescope_columns", "GradedReplayAudit.later_type_only", "GradedReplayAudit.controls",
    ),
)
_ARITHMETIC: Group = (
    ("source_width", "source_width_decide", "source_width_scope", "source_width_review"),
    tuple(f"WidthReview.{name}" for name in (
        "range_sound", "expressions", "direct_semantics", "lowered_semantics", "rounding", "signed_edge",
        "normalize_affine", "linear_semantics", "coverage", "witness_checked", "arbitrary_replay", "preprocessed",
        "exact_cover", "evidence", "complete", "refutation", "linear_complete", "linear_replay", "fuel_sound",
        "enough_fuel", "changed_width", "changed_sign", "rounding_example", "min_overflow", "zero_divisor",
        "invalid_premise", "guarded_division", "natural_cast", "nonlinear_guard", "static_alignment",
        "affine_failure", "clipped_bounds", "truncated", "invalid_row", "forged_claim", "exhausted",
        "scoped", "checked_cover", "checked_witness", "rejects", "outside", "full_word", "unjustified",
        "checked_scope", "undefined_is_not_false", "natural_subtraction",
    )),
)
_MACHINES: Group = (
    ("source_machine", "source_machine_progress", "source_machine_search", "source_machine_fair",
     "source_machine_decision", "source_machine_model", "source_machine_review",
     "source_machine_refinement", "source_machine_refinement_review", "source_machine_observation_review"),
    (
        "SourceMachine.simultaneous", "SourceMachine.termination", "SourceMachine.exact_states",
        "SourceMachine.exact_edges", "SourceMachine.safety", "SourceMachine.coverage", "SourceMachine.deadlocks",
        "MachineProgress.replay", "MachineProgress.fairness", "MachineProgress.counterexample",
        "MachineProgress.certificate", "MachineProgress.progress", "MachineProgress.excludes", "MachineProgress.periodic",
        "MachineSearch.circle_iff", "MachineSearch.search_iff", "MachineFair.realize", "MachineFair.extract",
        "MachineFair.complete_run", "MachineFair.exact_search", "MachineFair.equivalence",
        "MachineDecision.continuation", "MachineDecision.decision", "MachineDecision.budget",
        "MachineDecision.refusal", "MachineDecision.settled", "MachineModel.correspondence",
        "MachineReview.arbitrary", "MachineReview.positive", "MachineReview.nonvacuous", "MachineReview.checked",
        "MachineReview.sufficient", "MachineReview.resolved", "MachineReview.decisions", "MachineReview.production_controls",
        "MachineReview.complete", "MachineReview.graph", "MachineReview.witness", "MachineReview.controls",
        "MachineReview.guarantee", "MachineReview.scheduler", "MachineReview.sample_finite", "MachineReview.sample_progress",
        "MachineRefinement.exact", "MachineRefinement.traces", "MachineRefinement.obligations_checked",
        "MachineRefinement.endings", "MachineRefinement.transfer", "MachineRefinement.refinement",
        "MachineRefinement.transport", "RefinementReview.preservation", "RefinementReview.progress", "RefinementReview.controls",
        "Observation.recorded", "Observation.actual", "Observation.agreement", "Observation.controls",
    ),
)


def _groups(section: str | None) -> dict[str, Group]:
    groups: dict[str, Group] = {
        "contracts": _CONTRACTS, "safety": _SAFETY, "loans": _LOANS,
        "arithmetic": _ARITHMETIC, "machines": _MACHINES,
    }
    if section in (None, "typing"):
        from toolchain import source_typing

        groups["typing"] = (source_typing.MODULES, source_typing.THEOREMS)
    if section is None:
        return groups
    if section not in groups:
        raise ValueError(f"unknown source theory section {section}")
    return {section: groups[section]}


# Bind the exported names, unit order and independent statement files.
# A change to a reviewed interface requires comparing it to the rule again.
_REVIEW = {
    "contracts": "d5c659cc0bc15133a9cd5b881c35a340d8266cfb09c618546a5fccf366a0cac5",
    "safety": "906a56b4cb390340eb438148532e58bb868dea1fe439a4d7c1cc0ec659b37842",
    "loans": "b6e3ac6e24847b0229846af3a741aa940234ac22c2fa84ef701a6692acb31e07",
    "arithmetic": "be934922116938456d3e0017efed8c0f62d6856d10c5c604f55038dbdf3cf43e",
    "machines": "c6c7c6e589b58fd175b9857e737bb9b1cdff8aeef48290fa8a66b05b40125d87",
    "typing": "a5563fcb74cadd6df27c4a497a75a3c0d259bda58eac48c1c56369a0c622e68b",
}


def _review(groups: dict[str, Group], hashes: dict[str, str]) -> None:
    for key, (units, refs) in groups.items():
        reviewed = {
            name: hashes[f"{name}.v"] for name in units
            if name.endswith(("_review", "_audit", "_exit", "_reconstruction"))
            or name in ("source_contracts_safety", "helper_saturation")
        }
        identity = json.dumps([units, refs, reviewed], sort_keys=True).encode()
        if sha256_bytes(identity) != _REVIEW[key]:
            raise ValueError(f"changed {key} source theory statement inventory")


def _executable(command: list[str]) -> str:
    digest = rocq_cache.compiler_sha256(command)
    if digest is None:
        raise ValueError(f"cannot bind proof tool {command[0]}")
    return digest


def qualify(root: Path, *, section: str | None = None, check: Path | None = None) -> dict[str, object]:
    """An earlier report can constrain a new run, never replace kernel replay."""
    groups = _groups(section)
    stems = tuple(dict.fromkeys(unit for units, _ in groups.values() for unit in units))
    statements = [name for _, refs in groups.values() for name in refs]
    if not statements or len(set(statements)) != len(statements):
        raise ValueError("empty or duplicate source theory inventory")
    base = root / "tools" / "rocq"
    sources = [(f"{unit}.v", (base / f"{unit}.v").read_bytes()) for unit in stems]
    for name, data in sources:
        if solver_ledger.ledger(data.decode("utf-8")):
            raise ValueError(f"source theory requires an empty assumption ledger in {name}")
    hashes = {name: sha256_bytes(data) for name, data in sources}
    _review(groups, hashes)
    compiler = proofenv.rocq_command()
    kernel = proofenv.rocqchk_command()
    report: dict[str, object] = {
        "schema": "holdfast-source-theory/1",
        "producer_sha256": file_sha256(Path(__file__)),
        "units": hashes,
        "subjects": {key: {"modules": list(units), "statements": list(refs)}
                     for key, (units, refs) in groups.items()},
        "rocq_sha256": _executable(compiler), "rocqchk_sha256": _executable(kernel),
        "assumptions": [], "accepted": True,
    }
    if check is not None:
        earlier = json.loads(check.read_bytes(), object_pairs_hook=unique_object)
        if json.dumps(earlier, sort_keys=True) != json.dumps(report, sort_keys=True):
            raise ValueError("source theory inputs, expected statements or verdict changed")
    try:
        assumptions, _, _ = rocq_cache.verify_gallina_units(
            sources, audit_imports=stems, theorem_refs=statements, module_name="SourceTheory",
            audit_filename="AuditSourceTheory.v", prefix="holdfast-source-theory-", use_cache=False,
        )
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"source theory statement audit failed: {exc.stderr}") from exc
    if assumptions:
        raise ValueError(f"source theory introduced assumptions: {assumptions}")
    if (any((base / name).read_bytes() != data for name, data in sources)
            or _executable(compiler) != report["rocq_sha256"] or _executable(kernel) != report["rocqchk_sha256"]):
        raise ValueError("source theory inputs changed during replay")
    return report


def replay_units(root: Path, section: str, extra: list[tuple[str, bytes]], refs: list[str],
                 report: dict[str, object], check: Path | None) -> dict[str, object]:
    """Replay the reviewed rules and their per-input instances in a single kernel run."""
    groups = _groups(section)
    stems, statements = groups[section]
    base = root / "tools/rocq"
    rules = [(f"{stem}.v", (base / f"{stem}.v").read_bytes()) for stem in stems]
    units = rules + extra
    digests = {name: sha256_bytes(data) for name, data in units}
    subjects = [*statements, *refs]
    if len(digests) != len(units) or len(set(subjects)) != len(subjects):
        raise ValueError("duplicate source theory unit or statement")
    if report.get("accepted") and not refs:
        raise ValueError("missing source theory instance proof")
    _review(groups, digests)
    for name, data in units:
        if solver_ledger.ledger(data.decode()):
            raise ValueError(f"unexpected trust in {name}")
    report.update(units=digests, rocq_sha256=_executable(proofenv.rocq_command()),
                  rocqchk_sha256=_executable(proofenv.rocqchk_command()), audited=subjects if refs else [])
    if check is not None:
        previous = json.loads(check.read_bytes(), object_pairs_hook=unique_object)
        if json.dumps(report, sort_keys=True) != json.dumps(previous, sort_keys=True):
            raise ValueError(f"changed {section} inputs, budget, or evidence")
    if refs:
        try:
            assumptions, _, _ = rocq_cache.verify_gallina_units(
                units, audit_imports=[Path(name).stem for name, _ in units], theorem_refs=subjects,
                module_name="SourceInstance", prefix=f"holdfast-{section}-", use_cache=False,
            )
        except subprocess.CalledProcessError as exc:
            raise ValueError(f"{section} audit failed: {exc.stderr}") from exc
        if assumptions:
            raise ValueError(f"unexpected {section} assumptions: {assumptions}")
    if (any((base / name).read_bytes() != data for name, data in rules)
            or report["rocq_sha256"] != _executable(proofenv.rocq_command())
            or report["rocqchk_sha256"] != _executable(proofenv.rocqchk_command())):
        raise ValueError(f"{section} inputs changed during replay")
    return report
