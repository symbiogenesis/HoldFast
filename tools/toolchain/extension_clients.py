# SPDX-License-Identifier: Apache-2.0
"""Q25bg, Q25bi, and Q25bl extension-client local qualification against Rocq, C11, and CompCert.

Contract owners:
- [Combined handler embedding](../../PLAN.md#q25bg)
- [Combined mutation client](../../PLAN.md#q25bi)
- [Cell protocols and snapshot invalidation](../../docs/assurance/completion-log.md#q25bl-check-selected-cell-protocols-and-snapshot-invalidation)
- [Extension client Rocq proofs](../rocq/extension_clients.v)
- [Handler and async contract](../../docs/extensions/handlers-async.md#proof-and-admission-obligations)
- [Interior mutability contract](../../docs/extensions/interior-mutability.md#qualification-cases-and-rejection-neighbors)
"""

from __future__ import annotations

import argparse
import json
import subprocess
import tempfile
from collections.abc import Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final, Literal, cast

from toolchain import (
    HoldFastError,
    borrow_cell,
    compiler_diff,
    counter_probe,
    elaborate,
    first_slice,
    gallina_module_name,
    handler_laws,
    mutation_laws,
    parser,
    rocq_cache,
    solver_ledger,
)
from toolchain.elaborate_types import CheckedElaboration
from toolchain.hashing import sha256_bytes

TOOLS_DIR: Final = Path(__file__).resolve().parents[1]
ROCQ_DIR: Final = TOOLS_DIR / "rocq"
EXTENSION_CLIENTS_V: Final = ROCQ_DIR / "extension_clients.v"
HANDLER_ASYNC_LAWS_V: Final = ROCQ_DIR / "handler_async_laws.v"
MUTATION_CELL_LAWS_V: Final = ROCQ_DIR / "mutation_cell_laws.v"
FREEHOLD_CCOMP_PATH: Final = first_slice.default_freehold_ccomp() or first_slice.QUALIFIED_Q39_CCOMP

EXTENSION_CLIENT_THEOREMS: Final[tuple[str, ...]] = (
    "combined_handler_embedding_sound",
    "combined_handler_preserves_returned_resources",
    "adapter_only_capture_refused",
    "unsupported_substitute_refused",
    "mut_client_linearization_sound",
    "mut_client_double_add_refused",
    "mut_client_pre_join_reuse_refused",
    "mut_client_allowance_at_u64_limit",
    "mut_generation_successor_increases_without_wrap",
    "mut_generation_exhaustion_refused",
    "mut_client_cross_cell_handle_refused",
    "mut_client_duplicate_req_id_refused",
    "mut_client_precommit_join_and_postcancel_commit_refused",
    "snapshot_valid_before_write",
    "snapshot_invalidated_by_write",
    "reentrant_open_invariant_refused",
    "escaped_guard_refused",
)

PENDING_EXTERNAL_PRODUCERS: Final[dict[str, str]] = {
    "Q25bt": "FreeHold machine-connected GF-resource, MUT-ATOMIC, and MUT-PUBLISH concrete CHERI/Ztso laws",
    "Q25bu": "FreeHold CHERI/Ztso target transport for graded, handler, async, and cell constructs",
    "Q25bv": "FreeHold external target admission and hardware/simulator evidence",
}

type CombinedFeature = Literal[
    "sync_core",
    "one_shot_handler",
    "sequential_helper",
    "structured_child",
    "multi_shot_clone",
    "shallow_rehandle",
    "unbounded_loop",
]
type HandlerDisposition = Literal["no_suspend", "resume_once", "dispose_zero_shot"]

_SUPPORTED_FEATURES: Final[frozenset[CombinedFeature]] = frozenset({
    "sync_core",
    "one_shot_handler",
    "sequential_helper",
    "structured_child",
})


@dataclass(frozen=True)
class CombinedEmbeddingSpec:
    """Q25bg combined handler embedding site checked over concrete resources."""

    name: str
    uses_actual_carrier: bool
    features: tuple[CombinedFeature, ...]
    disposition: HandlerDisposition
    delta_in: tuple[handler_laws.ResourceSpec, ...]
    delta_run: tuple[handler_laws.ResourceSpec, ...]
    delta_k: tuple[handler_laws.ResourceSpec, ...]
    delta_frame: tuple[handler_laws.ResourceSpec, ...]
    reply_resources: tuple[handler_laws.ResourceSpec, ...] = ()
    arg_loans_active: bool = False
    handler_spec: handler_laws.HandlerAsyncSpec | None = None


@dataclass(frozen=True)
class EmbeddingVerdict:
    """Result of checking one combined handler embedding site."""

    name: str
    accepted: bool
    sync_core_equivalent: bool
    returned_resources: tuple[handler_laws.ResourceSpec, ...]
    error_code: str | None = None
    error_message: str | None = None


def _exclusive_ids(resources: Sequence[handler_laws.ResourceSpec]) -> list[int]:
    return [res.res_id for res in resources if res.kind != "shared_cap"]


def _has_unique_exclusive_ids(resources: Sequence[handler_laws.ResourceSpec]) -> bool:
    ids = _exclusive_ids(resources)
    return len(ids) == len(set(ids))


def _dispose_resources(
    resources: Sequence[handler_laws.ResourceSpec],
) -> tuple[handler_laws.ResourceSpec, ...]:
    disposed: list[handler_laws.ResourceSpec] = []
    for res in resources:
        if res.kind == "owned_packet":
            disposed.append(handler_laws.ResourceSpec("owned_packet", res.res_id, must_erase=False))
        elif res.kind in ("mandatory_verdict", "pinned_loan"):
            continue
        else:
            disposed.append(res)
    return tuple(disposed)


def _embedding_trace_error(spec: CombinedEmbeddingSpec, trace: handler_laws.HandlerAsyncSpec) -> str | None:
    declared_features = set(spec.features)
    scope_actions = {ev.kind for ev in trace.scope_events}
    if (
        ("sequential_helper" in declared_features) != ("direct_await" in scope_actions)
        or ("structured_child" in declared_features) != ("spawn" in scope_actions)
    ):
        return "service trace must exercise the declared helper and child features"
    if spec.disposition == "no_suspend":
        if trace.cont_events or spec.reply_resources or any(
            ev.kind != "direct_await" or not ev.ready
            for ev in trace.scope_events
        ):
            return "synchronous restriction admits only ready helpers without continuation resources"
        return None

    finish = "resume" if spec.disposition == "resume_once" else "dispose"
    kinds = tuple(ev.kind for ev in trace.cont_events)
    if kinds not in (("capture", finish), ("capture", "end_arg_loans", finish)):
        return f"service must capture and {finish} one continuation"
    capture, *actions = trace.cont_events
    if capture.resources != spec.delta_k:
        return "service must capture exactly the claimed continuation resources"
    if any(ev.cont_id != capture.cont_id for ev in actions):
        return f"service must {finish} the captured continuation exactly once"
    if actions[-1].resources != spec.reply_resources or (finish == "dispose" and spec.reply_resources):
        return "service exit must transfer exactly the claimed reply resources"
    return None


def check_combined_handler_embedding(spec: CombinedEmbeddingSpec) -> EmbeddingVerdict:
    """Check HA-combined-embedding over the concrete carrier and returned resources."""
    if not spec.uses_actual_carrier:
        return EmbeddingVerdict(
            name=spec.name,
            accepted=False,
            sync_core_equivalent=False,
            returned_resources=(),
            error_code="embedding-adapter-only-capture",
            error_message=(
                f"{spec.name}: adapter-only capture check rejected; embedding must check "
                "the actual resource carrier and returned resources"
            ),
        )

    unsupported = [feat for feat in spec.features if feat not in _SUPPORTED_FEATURES]
    if unsupported:
        return EmbeddingVerdict(
            name=spec.name,
            accepted=False,
            sync_core_equivalent=False,
            returned_resources=(),
            error_code="embedding-unsupported-feature-substitute",
            error_message=(
                f"{spec.name}: unsupported feature substitute(s) {unsupported} "
                "cannot stand in for the commissioned embedding"
            ),
        )

    expected_split = spec.delta_run + spec.delta_k + spec.delta_frame
    if spec.delta_in != expected_split or not _has_unique_exclusive_ids(spec.delta_in):
        return EmbeddingVerdict(
            name=spec.name,
            accepted=False,
            sync_core_equivalent=False,
            returned_resources=(),
            error_code="embedding-carrier-separation",
            error_message=(
                f"{spec.name}: carrier split Delta_in = Delta_run * Delta_k * Delta_frame "
                "failed separation or exact decomposition"
            ),
        )

    if spec.arg_loans_active:
        return EmbeddingVerdict(
            name=spec.name,
            accepted=False,
            sync_core_equivalent=False,
            returned_resources=(),
            error_code="embedding-active-arg-loans",
            error_message=f"{spec.name}: clause argument loans remain active at embedding boundary",
        )

    trace = spec.handler_spec
    trace_error = "service trace required"
    if trace is None or (trace_error := _embedding_trace_error(spec, trace)) is not None:
        return EmbeddingVerdict(
            name=spec.name,
            accepted=False,
            sync_core_equivalent=False,
            returned_resources=(),
            error_code="embedding-trace-mismatch",
            error_message=f"{spec.name}: {trace_error}",
        )

    h_verdict = handler_laws.HandlerAsyncChecker().run_spec(trace)
    if not h_verdict.accepted:
        return EmbeddingVerdict(
            name=spec.name,
            accepted=False,
            sync_core_equivalent=False,
            returned_resources=(),
            error_code="embedding-handler-law-failed",
            error_message="; ".join(h_verdict.errors),
        )

    if spec.disposition == "no_suspend":
        if spec.delta_k:
            return EmbeddingVerdict(
                name=spec.name,
                accepted=False,
                sync_core_equivalent=False,
                returned_resources=(),
                error_code="embedding-nosuspend-captured-k",
                error_message=f"{spec.name}: non-suspending embedding cannot retain non-empty Delta_k",
            )
        returned = spec.delta_run + spec.delta_frame
        return EmbeddingVerdict(
            name=spec.name,
            accepted=True,
            sync_core_equivalent=True,
            returned_resources=returned,
        )

    if spec.disposition == "resume_once":
        if not _has_unique_exclusive_ids(spec.reply_resources):
            return EmbeddingVerdict(
                name=spec.name,
                accepted=False,
                sync_core_equivalent=False,
                returned_resources=(),
                error_code="embedding-carrier-separation",
                error_message=f"{spec.name}: reply resources duplicate an exclusive identifier",
            )
        in_ids = set(_exclusive_ids(spec.delta_in))
        reply_ids = set(_exclusive_ids(spec.reply_resources))
        if in_ids & reply_ids:
            return EmbeddingVerdict(
                name=spec.name,
                accepted=False,
                sync_core_equivalent=False,
                returned_resources=(),
                error_code="embedding-carrier-separation",
                error_message=f"{spec.name}: reply resources alias captured or frame owners",
            )
        returned = spec.delta_run + spec.delta_k + spec.reply_resources + spec.delta_frame
        return EmbeddingVerdict(
            name=spec.name,
            accepted=True,
            sync_core_equivalent=False,
            returned_resources=returned,
        )

    disposed = _dispose_resources(spec.delta_k)
    returned = spec.delta_run + disposed + spec.delta_frame
    return EmbeddingVerdict(
        name=spec.name,
        accepted=True,
        sync_core_equivalent=False,
        returned_resources=returned,
    )


def build_q25bg_embedding_fixtures() -> tuple[tuple[CombinedEmbeddingSpec, ...], tuple[tuple[CombinedEmbeddingSpec, str], ...]]:
    """Build positive and negative Q25bg combined handler embedding fixtures."""
    r_reply = (handler_laws.ResourceSpec("owned_packet", 40, must_erase=False),)
    sync_service_spec = handler_laws.HandlerAsyncSpec(
        name="SyncNoSuspendService",
        handler_stack=(handler_laws.HandlerFrameSpec(cap_id=1, slot_id=0, incarnation=0),),
        lexical_ops=(
            handler_laws.LexicalOpSpec(
                kind="perform",
                label="sync_op",
                target_cap=1,
                in_scope_caps=(1,),
            ),
        ),
        scope_events=(
            handler_laws.ScopeEventSpec("direct_await", task_id="helper_sync", ready=True, body_events=1),
        ),
        bounds=handler_laws.BoundSpec(b_deliver=1, b_checkpoint=1, b_normal_from_start=2, b_terminal_declared=2),
    )

    oneshot_service_spec = handler_laws.HandlerAsyncSpec(
        name="OneShotCombinedService",
        handler_stack=(
            handler_laws.HandlerFrameSpec(cap_id=2, slot_id=0, incarnation=0, effect_param=1),
            handler_laws.HandlerFrameSpec(cap_id=1, slot_id=1, incarnation=0),
        ),
        lexical_ops=(
            handler_laws.LexicalOpSpec(
                kind="perform",
                label="outer_op",
                target_cap=1,
                in_scope_caps=(1, 2),
                via_effect_param=True,
            ),
            handler_laws.LexicalOpSpec(kind="spawn_capture", label="child_spawn", captured_caps=()),
        ),
        cont_events=(
            handler_laws.ContEventSpec(
                kind="capture",
                cont_id="k_service",
                resources=(
                    handler_laws.ResourceSpec("pinned_loan", 20),
                    handler_laws.ResourceSpec("unique_token", 30),
                ),
                arg_loans_active=True,
            ),
            handler_laws.ContEventSpec(kind="end_arg_loans", cont_id="k_service"),
            handler_laws.ContEventSpec(kind="resume", cont_id="k_service", resources=r_reply),
        ),
        scope_events=(
            handler_laws.ScopeEventSpec("direct_await", task_id="helper_ready", ready=True, body_events=2),
            handler_laws.ScopeEventSpec("spawn", task_id="worker", body_events=3),
            handler_laws.ScopeEventSpec("commit", task_id="worker"),
            handler_laws.ScopeEventSpec("cancel_request", task_id="worker"),
            handler_laws.ScopeEventSpec("complete", task_id="worker", outcome="ok"),
        ),
        bounds=handler_laws.BoundSpec(
            b_deliver=2,
            b_checkpoint=1,
            b_children_terminal=(4,),
            b_collect=1,
            b_cleanup=1,
            b_normal_remaining=3,
            b_normal_from_start=8,
            b_terminal_declared=12,
        ),
    )

    dispose_service_spec = handler_laws.HandlerAsyncSpec(
        name="ZeroShotDisposeService",
        handler_stack=(handler_laws.HandlerFrameSpec(cap_id=1, slot_id=0, incarnation=0),),
        cont_events=(
            handler_laws.ContEventSpec(
                kind="capture",
                cont_id="k_abort",
                resources=(
                    handler_laws.ResourceSpec("owned_packet", 11, must_erase=True),
                    handler_laws.ResourceSpec("mandatory_verdict", 21),
                    handler_laws.ResourceSpec("pinned_loan", 31),
                ),
            ),
            handler_laws.ContEventSpec(
                kind="dispose",
                cont_id="k_abort",
                erased_packet_ids=(11,),
                eliminated_verdict_ids=(21,),
                closed_loan_ids=(31,),
            ),
        ),
        scope_events=(
            handler_laws.ScopeEventSpec("spawn", task_id="worker"),
            handler_laws.ScopeEventSpec("cancel_request", task_id="worker"),
            handler_laws.ScopeEventSpec("enter_cleanup", task_id="worker"),
            handler_laws.ScopeEventSpec("complete", task_id="worker", outcome="cancelled", cleanup_events=2),
        ),
        bounds=handler_laws.BoundSpec(b_deliver=1, b_checkpoint=1, b_cleanup=2, b_terminal_declared=4),
    )

    r_run = (handler_laws.ResourceSpec("owned_packet", 10, must_erase=False),)
    r_k = (
        handler_laws.ResourceSpec("pinned_loan", 20),
        handler_laws.ResourceSpec("unique_token", 30),
    )
    r_frame = (handler_laws.ResourceSpec("shared_cap", 1),)
    positives = (
        CombinedEmbeddingSpec(
            name="SyncNoSuspendEmbedding",
            uses_actual_carrier=True,
            features=("sync_core", "sequential_helper"),
            disposition="no_suspend",
            delta_in=r_run + r_frame,
            delta_run=r_run,
            delta_k=(),
            delta_frame=r_frame,
            handler_spec=sync_service_spec,
        ),
        CombinedEmbeddingSpec(
            name="OneShotResumeServiceEmbedding",
            uses_actual_carrier=True,
            features=("sync_core", "one_shot_handler", "sequential_helper", "structured_child"),
            disposition="resume_once",
            delta_in=r_run + r_k + r_frame,
            delta_run=r_run,
            delta_k=r_k,
            delta_frame=r_frame,
            reply_resources=r_reply,
            handler_spec=oneshot_service_spec,
        ),
        CombinedEmbeddingSpec(
            name="ZeroShotDisposeServiceEmbedding",
            uses_actual_carrier=True,
            features=("sync_core", "one_shot_handler", "structured_child"),
            disposition="dispose_zero_shot",
            delta_in=(
                handler_laws.ResourceSpec("owned_packet", 10, must_erase=False),
                handler_laws.ResourceSpec("owned_packet", 11, must_erase=True),
                handler_laws.ResourceSpec("mandatory_verdict", 21),
                handler_laws.ResourceSpec("pinned_loan", 31),
                handler_laws.ResourceSpec("shared_cap", 1),
            ),
            delta_run=(handler_laws.ResourceSpec("owned_packet", 10, must_erase=False),),
            delta_k=(
                handler_laws.ResourceSpec("owned_packet", 11, must_erase=True),
                handler_laws.ResourceSpec("mandatory_verdict", 21),
                handler_laws.ResourceSpec("pinned_loan", 31),
            ),
            delta_frame=(handler_laws.ResourceSpec("shared_cap", 1),),
            handler_spec=dispose_service_spec,
        ),
    )

    oneshot = positives[1]
    capture, end_loans, resume = oneshot_service_spec.cont_events
    worker_complete = oneshot_service_spec.scope_events[-1]
    dispose = positives[2]
    dispose_capture, dispose_exit = dispose_service_spec.cont_events
    negatives: tuple[tuple[CombinedEmbeddingSpec, str], ...] = (
        (
            CombinedEmbeddingSpec(
                name="AdapterOnlyCaptureRejected",
                uses_actual_carrier=False,
                features=("sync_core", "one_shot_handler"),
                disposition="no_suspend",
                delta_in=r_run + r_frame,
                delta_run=r_run,
                delta_k=(),
                delta_frame=r_frame,
            ),
            "embedding-adapter-only-capture",
        ),
        (
            CombinedEmbeddingSpec(
                name="UnsupportedMultiShotSubstituteRejected",
                uses_actual_carrier=True,
                features=("sync_core", "multi_shot_clone"),
                disposition="no_suspend",
                delta_in=r_run + r_frame,
                delta_run=r_run,
                delta_k=(),
                delta_frame=r_frame,
            ),
            "embedding-unsupported-feature-substitute",
        ),
        (
            CombinedEmbeddingSpec(
                name="UnsupportedShallowSubstituteRejected",
                uses_actual_carrier=True,
                features=("one_shot_handler", "shallow_rehandle"),
                disposition="no_suspend",
                delta_in=r_run + r_frame,
                delta_run=r_run,
                delta_k=(),
                delta_frame=r_frame,
            ),
            "embedding-unsupported-feature-substitute",
        ),
        (
            CombinedEmbeddingSpec(
                name="UnsupportedUnboundedLoopRejected",
                uses_actual_carrier=True,
                features=("structured_child", "unbounded_loop"),
                disposition="no_suspend",
                delta_in=r_run + r_frame,
                delta_run=r_run,
                delta_k=(),
                delta_frame=r_frame,
            ),
            "embedding-unsupported-feature-substitute",
        ),
        (
            CombinedEmbeddingSpec(
                name="CarrierAliasingRejected",
                uses_actual_carrier=True,
                features=("sync_core", "one_shot_handler"),
                disposition="resume_once",
                delta_in=(
                    handler_laws.ResourceSpec("owned_packet", 10),
                    handler_laws.ResourceSpec("owned_packet", 10),
                ),
                delta_run=(handler_laws.ResourceSpec("owned_packet", 10),),
                delta_k=(handler_laws.ResourceSpec("owned_packet", 10),),
                delta_frame=(),
            ),
            "embedding-carrier-separation",
        ),
        (
            replace(oneshot, name="MissingTraceRejected", handler_spec=None),
            "embedding-trace-mismatch",
        ),
        (
            replace(
                oneshot,
                name="DifferentCaptureRejected",
                handler_spec=replace(oneshot_service_spec, cont_events=(
                    replace(capture, resources=(handler_laws.ResourceSpec("owned_packet", 91),)), end_loans, resume,
                )),
            ),
            "embedding-trace-mismatch",
        ),
        (
            replace(
                oneshot,
                name="MissingResumeRejected",
                handler_spec=replace(oneshot_service_spec, cont_events=(capture, end_loans)),
            ),
            "embedding-trace-mismatch",
        ),
        (
            replace(
                oneshot,
                name="DifferentReplyRejected",
                handler_spec=replace(oneshot_service_spec, cont_events=(capture, end_loans, replace(resume, resources=()))),
            ),
            "embedding-trace-mismatch",
        ),
        (
            replace(
                oneshot,
                name="MissingStructuredChildRejected",
                handler_spec=replace(oneshot_service_spec, scope_events=oneshot_service_spec.scope_events[:1]),
            ),
            "embedding-trace-mismatch",
        ),
        (
            replace(
                positives[0],
                name="PendingHelperCannotUseSynchronousRestriction",
                handler_spec=replace(sync_service_spec, scope_events=(
                    replace(sync_service_spec.scope_events[0], ready=False),
                )),
            ),
            "embedding-trace-mismatch",
        ),
        (
            replace(
                oneshot,
                name="CommittedChildCancelledRejected",
                handler_spec=replace(oneshot_service_spec, scope_events=(
                    *oneshot_service_spec.scope_events[:-1], replace(worker_complete, outcome="cancelled"),
                )),
            ),
            "embedding-handler-law-failed",
        ),
        (
            replace(
                dispose,
                name="MissingZeroShotVerdictEliminationRejected",
                handler_spec=replace(dispose_service_spec, cont_events=(
                    dispose_capture, replace(dispose_exit, eliminated_verdict_ids=()),
                )),
            ),
            "embedding-handler-law-failed",
        ),
    )
    return positives, negatives


def qualify_q25bg_handler_embedding(*, replay_rocq: bool = True) -> dict[str, object]:
    """Qualify Q25bg combined handler embedding over concrete carriers and returned resources."""
    positives, negatives = build_q25bg_embedding_fixtures()
    pos_reports: list[dict[str, object]] = []
    handler_gallina_units: list[tuple[str, str, tuple[str, ...]]] = []

    for spec in positives:
        verdict = check_combined_handler_embedding(spec)
        if not verdict.accepted:
            raise ValueError(f"Q25bg positive case {spec.name} failed: {verdict.error_message}")
        if spec.disposition == "no_suspend" and not verdict.sync_core_equivalent:
            raise ValueError(f"Q25bg {spec.name} failed synchronous-core equivalence check")
        if spec.disposition == "dispose_zero_shot":
            for item in verdict.returned_resources:
                if item.kind == "owned_packet" and item.must_erase:
                    raise ValueError(f"Q25bg {spec.name} retained un-erased owned_packet")
                if item.kind in ("mandatory_verdict", "pinned_loan"):
                    raise ValueError(f"Q25bg {spec.name} retained undisposed {item.kind}")
        pos_reports.append({
            "name": spec.name,
            "accepted": True,
            "sync_core_equivalent": verdict.sync_core_equivalent,
            "returned_count": len(verdict.returned_resources),
        })
        trace = spec.handler_spec
        if trace is None:
            raise ValueError(f"Q25bg positive case {spec.name} lacks a service trace")
        hv = handler_laws.HandlerAsyncChecker().run_spec(trace)
        if not hv.accepted or not hv.emitted_gallina:
            raise ValueError(f"Q25bg handler spec {trace.name} failed")
        solver_ledger.check_kernel_profile(hv.emitted_gallina)
        if solver_ledger.ledger(hv.emitted_gallina):
            raise ValueError(f"Q25bg emitted Gallina for {spec.name} declared axioms")
        theorem_names = ("spec_computed_matches", "spec_bound_sound")
        if spec.disposition == "resume_once":
            theorem_names += ("spec_cont_linear",)
        elif spec.disposition == "dispose_zero_shot":
            theorem_names += ("spec_cont_disposed",)
        handler_gallina_units.append((trace.name, hv.emitted_gallina, theorem_names))

    neg_reports: list[dict[str, object]] = []
    for spec, expected_code in negatives:
        verdict = check_combined_handler_embedding(spec)
        if verdict.accepted or verdict.error_code != expected_code:
            raise ValueError(
                f"Q25bg negative control {spec.name}: expected {expected_code}, "
                f"got accepted={verdict.accepted}, code={verdict.error_code}"
            )
        neg_reports.append({
            "name": spec.name,
            "rejected": True,
            "error_code": verdict.error_code,
            "message": verdict.error_message,
        })

    rocq_emitted_axioms: list[str] = []
    if replay_rocq and handler_gallina_units:
        units: list[tuple[str, bytes]] = [
            ("handler_async_laws.v", HANDLER_ASYNC_LAWS_V.read_bytes()),
        ]
        audit_imports: list[str] = []
        theorem_refs: list[str] = []
        for idx, (spec_name, gallina, theorem_names) in enumerate(handler_gallina_units, start=1):
            stem = f"q25bg_handler_{idx}"
            units.append((f"{stem}.v", gallina.encode("utf-8")))
            audit_imports.append(stem)
            mod_name = f"HandlerAsyncSpec_{spec_name}"
            theorem_refs.extend(f"{stem}.{mod_name}.{name}" for name in theorem_names)
        reported, _, _ = rocq_cache.verify_gallina_units(
            units,
            audit_imports=audit_imports,
            theorem_refs=theorem_refs,
            module_name="Q25bgHandlerEmbedding",
            audit_filename="AuditQ25bg.v",
            prefix="holdfast-q25bg-",
        )
        rocq_emitted_axioms = list(reported)
        if rocq_emitted_axioms:
            raise ValueError(f"rocqchk reported axioms in Q25bg replay: {rocq_emitted_axioms}")

    return {
        "item": "Q25bg",
        "accepted": True,
        "positives": pos_reports,
        "negatives": neg_reports,
        "rocq_emitted_verified": replay_rocq,
        "rocq_emitted_axioms": rocq_emitted_axioms,
    }


_MUT_CLIENT_ORACLE_C: Final[str] = """\
/* SPDX-License-Identifier: Apache-2.0 */
typedef unsigned long long hf_u64;
typedef unsigned int hf_u32;

#define HF_U64_MAX 18446744073709551615ULL
#define HF_U32_MAX 4294967295U
#define HF_MAX_SLOTS 8

#define HF_OK 0
#define HF_ERR_OVERFLOW 2
#define HF_ERR_STALE_GEN 3
#define HF_ERR_DOUBLE_COMMIT 4
#define HF_ERR_NO_ALLOWANCE 5
#define HF_ERR_PRE_JOIN_REUSE 6
#define HF_ERR_INVALID_ARG 7
#define HF_ERR_GENERATION_EXHAUSTED 8

#define HF_PHASE_PRECOMMIT 0
#define HF_PHASE_COMMITTED 1
#define HF_PHASE_TERMINAL 2

#define HF_CTRL_CANCELLED 1
#define HF_CTRL_TOO_LATE 2
#define HF_CTRL_NOT_LIVE 3

typedef struct hf_add_once {
    hf_u32 cell_id;
    hf_u32 gen;
    hf_u32 req_id;
    hf_u64 amount;
    int live;
} hf_add_once_t;

typedef struct hf_count_handle {
    hf_u32 cell_id;
    hf_u32 gen;
    hf_u32 index;
} hf_count_handle_t;

typedef struct hf_client_child {
    int active;
    hf_u32 child_id;
    hf_u32 req_id;
    hf_u64 amount;
    int phase;
    int cancelled;
    int joined;
    int has_token;
} hf_client_child_t;

typedef struct hf_count_cell {
    hf_u32 cell_id;
    hf_u32 gen;
    int active;
    hf_u64 committed;
    hf_u64 outstanding_total;
    int req_known[HF_MAX_SLOTS];
    hf_u32 req_ids[HF_MAX_SLOTS];
    int req_committed[HF_MAX_SLOTS];
    hf_client_child_t children[HF_MAX_SLOTS];
    hf_u32 child_count;
} hf_count_cell_t;

void hf_cell_init(hf_count_cell_t *cc, hf_u32 cell_id, hf_u32 gen, hf_u64 initial_committed) {
    hf_u32 i;
    cc->cell_id = cell_id;
    cc->gen = gen;
    cc->active = 1;
    cc->committed = initial_committed;
    cc->outstanding_total = 0ULL;
    cc->child_count = 0U;
    for (i = 0U; i < HF_MAX_SLOTS; i++) {
        cc->req_known[i] = 0;
        cc->req_ids[i] = 0U;
        cc->req_committed[i] = 0;
        cc->children[i].active = 0;
        cc->children[i].child_id = 0U;
        cc->children[i].req_id = 0U;
        cc->children[i].amount = 0ULL;
        cc->children[i].phase = HF_PHASE_PRECOMMIT;
        cc->children[i].cancelled = 0;
        cc->children[i].joined = 0;
        cc->children[i].has_token = 0;
    }
}

void hf_issue_handle(const hf_count_cell_t *cc, hf_u32 index, hf_count_handle_t *out_h) {
    out_h->cell_id = cc->cell_id;
    out_h->gen = cc->gen;
    out_h->index = index;
}

int hf_find_req_slot(const hf_count_cell_t *cc, hf_u32 req_id) {
    hf_u32 i;
    for (i = 0U; i < HF_MAX_SLOTS; i++) {
        if (cc->req_known[i] && cc->req_ids[i] == req_id) {
            return (int)i;
        }
    }
    return -1;
}

int hf_find_free_req_slot(const hf_count_cell_t *cc) {
    hf_u32 i;
    for (i = 0U; i < HF_MAX_SLOTS; i++) {
        if (!cc->req_known[i]) {
            return (int)i;
        }
    }
    return -1;
}

int hf_issue_allowance(
    hf_count_cell_t *cc,
    hf_u32 child_id,
    hf_u32 req_id,
    hf_u64 amount,
    hf_add_once_t *out_tok
) {
    hf_u64 used;
    int slot;
    if (!cc->active || cc->child_count >= HF_MAX_SLOTS) return HF_ERR_INVALID_ARG;
    if (hf_find_req_slot(cc, req_id) >= 0) return HF_ERR_DOUBLE_COMMIT;
    if (cc->committed > HF_U64_MAX - cc->outstanding_total) return HF_ERR_OVERFLOW;
    used = cc->committed + cc->outstanding_total;
    if (amount > HF_U64_MAX - used) return HF_ERR_OVERFLOW;
    slot = hf_find_free_req_slot(cc);
    if (slot < 0) return HF_ERR_INVALID_ARG;
    cc->req_known[slot] = 1;
    cc->req_ids[slot] = req_id;
    cc->req_committed[slot] = 0;
    cc->outstanding_total += amount;

    cc->children[cc->child_count].active = 1;
    cc->children[cc->child_count].child_id = child_id;
    cc->children[cc->child_count].req_id = req_id;
    cc->children[cc->child_count].amount = amount;
    cc->children[cc->child_count].phase = HF_PHASE_PRECOMMIT;
    cc->children[cc->child_count].cancelled = 0;
    cc->children[cc->child_count].joined = 0;
    cc->children[cc->child_count].has_token = 1;
    cc->child_count += 1U;

    out_tok->cell_id = cc->cell_id;
    out_tok->gen = cc->gen;
    out_tok->req_id = req_id;
    out_tok->amount = amount;
    out_tok->live = 1;
    return HF_OK;
}

int hf_handle_live(const hf_count_cell_t *cc, const hf_count_handle_t *h) {
    return cc->active && h != (const hf_count_handle_t *)0 &&
           h->cell_id == cc->cell_id && h->gen == cc->gen;
}

hf_client_child_t *hf_find_child(hf_count_cell_t *cc, hf_u32 req_id) {
    hf_u32 i;
    for (i = 0U; i < cc->child_count; i++) {
        if (cc->children[i].active && cc->children[i].req_id == req_id) {
            return &cc->children[i];
        }
    }
    return (hf_client_child_t *)0;
}

int hf_commit_add(
    hf_count_cell_t *cc,
    const hf_count_handle_t *h,
    hf_add_once_t *tok,
    hf_u64 *out_old
) {
    int slot;
    hf_client_child_t *ch;
    if (!hf_handle_live(cc, h)) return HF_ERR_STALE_GEN;
    if (tok == (hf_add_once_t *)0) return HF_ERR_NO_ALLOWANCE;
    if (tok->cell_id != cc->cell_id || tok->gen != cc->gen) return HF_ERR_STALE_GEN;
    slot = hf_find_req_slot(cc, tok->req_id);
    if (slot < 0) return HF_ERR_NO_ALLOWANCE;
    if (!tok->live || cc->req_committed[slot]) return HF_ERR_DOUBLE_COMMIT;
    ch = hf_find_child(cc, tok->req_id);
    if (ch == (hf_client_child_t *)0 || ch->cancelled || !ch->has_token || ch->phase != HF_PHASE_PRECOMMIT) {
        return HF_ERR_NO_ALLOWANCE;
    }
    if (tok->amount != ch->amount) return HF_ERR_NO_ALLOWANCE;
    if (tok->amount > cc->outstanding_total || cc->committed > HF_U64_MAX - tok->amount) {
        return HF_ERR_OVERFLOW;
    }
    if (out_old != (hf_u64 *)0) *out_old = cc->committed;
    cc->committed += tok->amount;
    cc->outstanding_total -= tok->amount;
    cc->req_committed[slot] = 1;
    tok->live = 0;
    ch->has_token = 0;
    ch->phase = HF_PHASE_COMMITTED;
    return HF_OK;
}

int hf_cancel_child(hf_count_cell_t *cc, const hf_count_handle_t *h, hf_u32 req_id, hf_add_once_t *tok) {
    hf_client_child_t *ch;
    if (!hf_handle_live(cc, h)) return HF_CTRL_NOT_LIVE;
    ch = hf_find_child(cc, req_id);
    if (ch == (hf_client_child_t *)0) return HF_CTRL_NOT_LIVE;
    if (ch->phase == HF_PHASE_PRECOMMIT && ch->has_token) {
        if (tok == (hf_add_once_t *)0 || !tok->live || tok->cell_id != cc->cell_id ||
            tok->gen != cc->gen || tok->req_id != req_id || tok->amount != ch->amount ||
            ch->amount > cc->outstanding_total) {
            return HF_CTRL_NOT_LIVE;
        }
        cc->outstanding_total -= ch->amount;
        tok->live = 0;
        ch->has_token = 0;
        ch->cancelled = 1;
        ch->phase = HF_PHASE_TERMINAL;
        return HF_CTRL_CANCELLED;
    }
    if (ch->phase == HF_PHASE_COMMITTED) {
        return HF_CTRL_TOO_LATE;
    }
    return HF_CTRL_NOT_LIVE;
}

int hf_join_child(hf_count_cell_t *cc, hf_u32 req_id) {
    hf_client_child_t *ch = hf_find_child(cc, req_id);
    if (ch == (hf_client_child_t *)0) return HF_ERR_INVALID_ARG;
    if (ch->phase == HF_PHASE_PRECOMMIT) return HF_ERR_PRE_JOIN_REUSE;
    ch->joined = 1;
    ch->phase = HF_PHASE_TERMINAL;
    return HF_OK;
}

int hf_reuse_parent_buffer(const hf_count_cell_t *cc) {
    hf_u32 i;
    if (cc->outstanding_total != 0ULL) return HF_ERR_PRE_JOIN_REUSE;
    for (i = 0U; i < cc->child_count; i++) {
        if (cc->children[i].active && !cc->children[i].joined) {
            return HF_ERR_PRE_JOIN_REUSE;
        }
    }
    return HF_OK;
}

int hf_retire_generation(hf_count_cell_t *cc) {
    int rc = hf_reuse_parent_buffer(cc);
    if (rc != HF_OK) return rc;
    if (cc->gen == HF_U32_MAX) return HF_ERR_GENERATION_EXHAUSTED;
    hf_cell_init(cc, cc->cell_id, cc->gen + 1U, 0ULL);
    return HF_OK;
}

int hf_run_positive_oracle(
    hf_u64 *out_order_ab_mid,
    hf_u64 *out_order_ab_end,
    hf_u64 *out_order_ba_mid,
    hf_u64 *out_order_ba_end,
    hf_u64 *out_precommit_after,
    hf_u64 *out_postcommit_after,
    int *out_precommit_reply,
    int *out_postcommit_reply,
    int *out_stale_reply,
    hf_u32 *out_retired_gen
) {
    hf_count_cell_t cc_ab, cc_ba, cc_cancel;
    hf_count_handle_t h1, h2, h_old;
    hf_add_once_t t1, t2, t_over, t_pre, t_post;
    hf_u64 old1 = 0ULL, old2 = 0ULL;
    int rc;

    /* Order A -> B: 3 + 2 = 5 */
    hf_cell_init(&cc_ab, 1U, 1U, 0ULL);
    hf_issue_handle(&cc_ab, 0U, &h1);
    hf_issue_handle(&cc_ab, 1U, &h2);
    if (hf_issue_allowance(&cc_ab, 1U, 101U, 3ULL, &t1) != HF_OK) return 10;
    if (hf_issue_allowance(&cc_ab, 2U, 102U, 2ULL, &t2) != HF_OK) return 11;
    if (cc_ab.committed + cc_ab.outstanding_total != 5ULL) return 12;
    if (hf_issue_allowance(&cc_ab, 3U, 103U, HF_U64_MAX - 4ULL, &t_over) != HF_ERR_OVERFLOW) return 13;
    if (hf_commit_add(&cc_ab, &h1, &t1, &old1) != HF_OK || old1 != 0ULL) return 14;
    *out_order_ab_mid = cc_ab.committed;
    if (cc_ab.committed + cc_ab.outstanding_total != 5ULL) return 15;
    if (hf_commit_add(&cc_ab, &h2, &t2, &old2) != HF_OK || old2 != 3ULL) return 16;
    *out_order_ab_end = cc_ab.committed;
    if (cc_ab.outstanding_total != 0ULL) return 17;
    if (hf_reuse_parent_buffer(&cc_ab) != HF_ERR_PRE_JOIN_REUSE) return 18;
    if (hf_join_child(&cc_ab, 101U) != HF_OK) return 19;
    if (hf_join_child(&cc_ab, 102U) != HF_OK) return 20;
    if (hf_reuse_parent_buffer(&cc_ab) != HF_OK) return 21;

    /* Order B -> A: 2 + 3 = 5 */
    hf_cell_init(&cc_ba, 1U, 1U, 0ULL);
    hf_issue_handle(&cc_ba, 0U, &h1);
    hf_issue_handle(&cc_ba, 1U, &h2);
    if (hf_issue_allowance(&cc_ba, 1U, 201U, 3ULL, &t1) != HF_OK) return 30;
    if (hf_issue_allowance(&cc_ba, 2U, 202U, 2ULL, &t2) != HF_OK) return 31;
    if (hf_commit_add(&cc_ba, &h2, &t2, &old1) != HF_OK || old1 != 0ULL) return 32;
    *out_order_ba_mid = cc_ba.committed;
    if (cc_ba.committed + cc_ba.outstanding_total != 5ULL) return 33;
    if (hf_commit_add(&cc_ba, &h1, &t1, &old2) != HF_OK || old2 != 2ULL) return 34;
    *out_order_ba_end = cc_ba.committed;
    if (cc_ba.committed != cc_ab.committed) return 35;
    if (hf_join_child(&cc_ba, 201U) != HF_OK || hf_join_child(&cc_ba, 202U) != HF_OK) return 36;
    if (hf_reuse_parent_buffer(&cc_ba) != HF_OK) return 37;

    /* Precommit cancel vs postcommit cancel + stale generation retirement */
    hf_cell_init(&cc_cancel, 7U, 1U, 10ULL);
    hf_issue_handle(&cc_cancel, 0U, &h_old);
    if (hf_issue_allowance(&cc_cancel, 1U, 301U, 4ULL, &t_pre) != HF_OK) return 40;
    if (hf_issue_allowance(&cc_cancel, 2U, 302U, 6ULL, &t_post) != HF_OK) return 41;
    *out_precommit_reply = hf_cancel_child(&cc_cancel, &h_old, 301U, &t_pre);
    if (*out_precommit_reply != HF_CTRL_CANCELLED) return 42;
    *out_precommit_after = cc_cancel.committed;
    if (*out_precommit_after != 10ULL || cc_cancel.outstanding_total != 6ULL) return 43;

    if (hf_commit_add(&cc_cancel, &h_old, &t_post, &old1) != HF_OK || old1 != 10ULL) return 44;
    *out_postcommit_reply = hf_cancel_child(&cc_cancel, &h_old, 302U, &t_post);
    if (*out_postcommit_reply != HF_CTRL_TOO_LATE) return 45;
    *out_postcommit_after = cc_cancel.committed;
    if (*out_postcommit_after != 16ULL || cc_cancel.outstanding_total != 0ULL) return 46;

    if (hf_join_child(&cc_cancel, 301U) != HF_OK || hf_join_child(&cc_cancel, 302U) != HF_OK) return 47;
    if (hf_retire_generation(&cc_cancel) != HF_OK) return 48;
    *out_retired_gen = cc_cancel.gen;
    if (cc_cancel.gen != 2U || cc_cancel.committed != 0ULL) return 49;
    *out_stale_reply = hf_cancel_child(&cc_cancel, &h_old, 302U, (hf_add_once_t *)0);
    if (*out_stale_reply != HF_CTRL_NOT_LIVE) return 50;
    rc = hf_commit_add(&cc_cancel, &h_old, &t_post, &old2);
    if (rc != HF_ERR_STALE_GEN || cc_cancel.committed != 0ULL) return 51;

    /* The final representable generation is reachable but cannot be retired. */
    hf_cell_init(&cc_cancel, 7U, HF_U32_MAX - 1U, 10ULL);
    hf_issue_handle(&cc_cancel, 0U, &h_old);
    if (hf_retire_generation(&cc_cancel) != HF_OK) return 52;
    if (cc_cancel.gen != HF_U32_MAX || cc_cancel.committed != 0ULL) return 53;
    if (hf_handle_live(&cc_cancel, &h_old)) return 54;
    if (hf_retire_generation(&cc_cancel) != HF_ERR_GENERATION_EXHAUSTED) return 55;
    if (cc_cancel.gen != HF_U32_MAX) return 56;

    return HF_OK;
}
"""

_MUT_CLIENT_POS_DRIVER_C: Final[str] = """\
#include <stdio.h>
int main(void) {
    hf_u64 ab_mid = 0ULL, ab_end = 0ULL, ba_mid = 0ULL, ba_end = 0ULL;
    hf_u64 pre_after = 0ULL, post_after = 0ULL;
    int pre_reply = 0, post_reply = 0, stale_reply = 0;
    hf_u32 retired_gen = 0U;
    int rc = hf_run_positive_oracle(
        &ab_mid, &ab_end, &ba_mid, &ba_end,
        &pre_after, &post_after,
        &pre_reply, &post_reply, &stale_reply, &retired_gen
    );
    if (rc != 0) return rc;
    printf(
        "ab=%llu,%llu ba=%llu,%llu pre=%d:%llu post=%d:%llu stale=%d gen=%u\\n",
        ab_mid, ab_end, ba_mid, ba_end,
        pre_reply, pre_after, post_reply, post_after, stale_reply, retired_gen
    );
    return 0;
}
"""

_MUT_CLIENT_CCOMP_DRIVER_C: Final[str] = """\
int main(void) {
    hf_u64 ab_mid = 0ULL, ab_end = 0ULL, ba_mid = 0ULL, ba_end = 0ULL;
    hf_u64 pre_after = 0ULL, post_after = 0ULL;
    int pre_reply = 0, post_reply = 0, stale_reply = 0;
    hf_u32 retired_gen = 0U;
    int rc = hf_run_positive_oracle(
        &ab_mid, &ab_end, &ba_mid, &ba_end,
        &pre_after, &post_after,
        &pre_reply, &post_reply, &stale_reply, &retired_gen
    );
    if (rc != 0) return rc;
    if (ab_mid != 3ULL || ab_end != 5ULL) return 101;
    if (ba_mid != 2ULL || ba_end != 5ULL) return 102;
    if (pre_reply != HF_CTRL_CANCELLED || pre_after != 10ULL) return 103;
    if (post_reply != HF_CTRL_TOO_LATE || post_after != 16ULL) return 104;
    if (stale_reply != HF_CTRL_NOT_LIVE || retired_gen != 2U) return 105;
    return 0;
}
"""

_MUT_CLIENT_EXPECTED_STDOUT: Final[str] = (
    "ab=3,5 ba=2,5 pre=1:10 post=2:16 stale=3 gen=2\n"
)

_MUT_CLIENT_FAULT_DRIVERS: Final[tuple[tuple[str, str, int], ...]] = (
    (
        "double_commit_replay",
        """\
int main(void) {
    hf_count_cell_t cc;
    hf_count_handle_t h;
    hf_add_once_t tok;
    hf_u64 old = 0ULL;
    hf_cell_init(&cc, 1U, 1U, 0ULL);
    hf_issue_handle(&cc, 0U, &h);
    if (hf_issue_allowance(&cc, 1U, 11U, 3ULL, &tok) != HF_OK) return 99;
    if (hf_commit_add(&cc, &h, &tok, &old) != HF_OK) return 98;
    return hf_commit_add(&cc, &h, &tok, &old);
}
""",
        4,  # HF_ERR_DOUBLE_COMMIT
    ),
    (
        "unallowed_increment",
        """\
int main(void) {
    hf_count_cell_t cc;
    hf_count_handle_t h;
    hf_add_once_t forged;
    hf_u64 old = 0ULL;
    hf_cell_init(&cc, 1U, 1U, 0ULL);
    hf_issue_handle(&cc, 0U, &h);
    forged.cell_id = 1U;
    forged.gen = 1U;
    forged.req_id = 777U;
    forged.amount = 5ULL;
    forged.live = 1;
    return hf_commit_add(&cc, &h, &forged, &old);
}
""",
        5,  # HF_ERR_NO_ALLOWANCE
    ),
    (
        "pre_join_reuse",
        """\
int main(void) {
    hf_count_cell_t cc;
    hf_count_handle_t h;
    hf_add_once_t tok;
    hf_u64 old = 0ULL;
    hf_cell_init(&cc, 1U, 1U, 0ULL);
    hf_issue_handle(&cc, 0U, &h);
    if (hf_issue_allowance(&cc, 1U, 11U, 3ULL, &tok) != HF_OK) return 99;
    if (hf_commit_add(&cc, &h, &tok, &old) != HF_OK) return 98;
    return hf_reuse_parent_buffer(&cc);
}
""",
        6,  # HF_ERR_PRE_JOIN_REUSE
    ),
    (
        "wrong_commit_amount",
        """\
#include <string.h>
int main(void) {
    hf_count_cell_t cc;
    hf_count_handle_t h;
    hf_add_once_t first, second;
    unsigned char cell_before[sizeof cc];
    unsigned char token_before[sizeof first];
    hf_u64 old = 99ULL;
    int refusal;

    hf_cell_init(&cc, 1U, 1U, 0ULL);
    hf_issue_handle(&cc, 0U, &h);
    if (hf_issue_allowance(&cc, 1U, 11U, 3ULL, &first) != HF_OK) return 90;
    if (hf_issue_allowance(&cc, 2U, 12U, 2ULL, &second) != HF_OK) return 91;
    first.amount = 4ULL;
    memcpy(cell_before, &cc, sizeof cc);
    memcpy(token_before, &first, sizeof first);

    refusal = hf_commit_add(&cc, &h, &first, &old);
    if (refusal != HF_ERR_NO_ALLOWANCE || old != 99ULL ||
        memcmp(cell_before, &cc, sizeof cc) || memcmp(token_before, &first, sizeof first)) return 92;

    first.amount = 3ULL;
    if (hf_commit_add(&cc, &h, &first, &old) != HF_OK || old != 0ULL) return 93;
    if (hf_commit_add(&cc, &h, &second, &old) != HF_OK || old != 3ULL) return 94;
    if (cc.committed != 5ULL || cc.outstanding_total != 0ULL) return 95;
    return refusal;
}
""",
        5,  # HF_ERR_NO_ALLOWANCE
    ),
    (
        "wrong_cancel_allowance",
        """\
#include <string.h>
int main(void) {
    hf_count_cell_t cc;
    hf_count_handle_t h;
    hf_add_once_t first, second;
    hf_add_once_t wrong_amount, wrong_cell, stale_generation, spent;
    hf_add_once_t *attempts[] = {
        &second, &wrong_amount, &wrong_cell, &stale_generation, &spent, (hf_add_once_t *)0
    };
    unsigned char cell_before[sizeof cc];
    unsigned char token_before[sizeof first];
    hf_u32 i;
    hf_u64 old = 99ULL;
    int refusal = 0;

    hf_cell_init(&cc, 1U, 1U, 0ULL);
    hf_issue_handle(&cc, 0U, &h);
    if (hf_issue_allowance(&cc, 1U, 11U, 3ULL, &first) != HF_OK) return 90;
    if (hf_issue_allowance(&cc, 2U, 12U, 2ULL, &second) != HF_OK) return 91;
    wrong_amount = first;
    wrong_amount.amount = 4ULL;
    wrong_cell = first;
    wrong_cell.cell_id = 2U;
    stale_generation = first;
    stale_generation.gen = 0U;
    spent = first;
    spent.live = 0;
    memcpy(cell_before, &cc, sizeof cc);

    for (i = 0U; i < sizeof attempts / sizeof attempts[0]; ++i) {
        hf_add_once_t *token = attempts[i];
        if (token != (hf_add_once_t *)0) memcpy(token_before, token, sizeof *token);
        refusal = hf_cancel_child(&cc, &h, 11U, token);
        if (refusal != HF_CTRL_NOT_LIVE || memcmp(cell_before, &cc, sizeof cc)) return 92;
        if (token != (hf_add_once_t *)0 && memcmp(token_before, token, sizeof *token)) return 93;
    }

    if (hf_cancel_child(&cc, &h, 11U, &first) != HF_CTRL_CANCELLED) return 94;
    if (hf_commit_add(&cc, &h, &second, &old) != HF_OK || old != 0ULL) return 95;
    if (first.live || second.live || cc.committed != 2ULL || cc.outstanding_total != 0ULL) return 96;
    if (hf_join_child(&cc, 11U) != HF_OK || hf_join_child(&cc, 12U) != HF_OK) return 97;
    if (hf_reuse_parent_buffer(&cc) != HF_OK) return 98;
    return refusal;
}
""",
        3,  # HF_CTRL_NOT_LIVE
    ),
    (
        "generation_exhaustion",
        """\
#include <string.h>
int main(void) {
    hf_count_cell_t cc;
    hf_count_handle_t h;
    hf_add_once_t token;
    unsigned char before[sizeof cc];
    int refusal;

    hf_cell_init(&cc, 7U, HF_U32_MAX, 10ULL);
    hf_issue_handle(&cc, 0U, &h);
    if (hf_issue_allowance(&cc, 1U, 11U, 3ULL, &token) != HF_OK) return 90;
    if (hf_commit_add(&cc, &h, &token, (hf_u64 *)0) != HF_OK) return 91;
    memcpy(before, &cc, sizeof cc);
    if (hf_retire_generation(&cc) != HF_ERR_PRE_JOIN_REUSE ||
        memcmp(before, &cc, sizeof cc)) return 92;

    if (hf_join_child(&cc, 11U) != HF_OK) return 93;
    memcpy(before, &cc, sizeof cc);
    refusal = hf_retire_generation(&cc);
    if (refusal != HF_ERR_GENERATION_EXHAUSTED ||
        memcmp(before, &cc, sizeof cc)) return 94;
    return refusal;
}
""",
        8,  # HF_ERR_GENERATION_EXHAUSTED
    ),
    (
        "allowance_overflow",
        """\
#include <string.h>
int main(void) {
    hf_count_cell_t cc = {0};
    hf_count_handle_t h;
    hf_add_once_t first, cancelled, replacement;
    hf_add_once_t refused = {9U, 4U, 50U, 12ULL, 1};
    unsigned char cell_before[sizeof cc];
    unsigned char token_before[sizeof refused];
    hf_u64 old = 0ULL;
    int refusal;

    hf_cell_init(&cc, 1U, 1U, HF_U64_MAX - 5ULL);
    hf_issue_handle(&cc, 0U, &h);
    if (hf_issue_allowance(&cc, 1U, 11U, 3ULL, &first) != HF_OK ||
        hf_issue_allowance(&cc, 2U, 12U, 2ULL, &cancelled) != HF_OK) return 90;
    memcpy(cell_before, &cc, sizeof cc);
    memcpy(token_before, &refused, sizeof refused);
    if (hf_issue_allowance(&cc, 3U, 13U, 1ULL, &refused) != HF_ERR_OVERFLOW ||
        memcmp(cell_before, &cc, sizeof cc) || memcmp(token_before, &refused, sizeof refused)) return 91;

    if (hf_cancel_child(&cc, &h, 12U, &cancelled) != HF_CTRL_CANCELLED ||
        cancelled.live || cc.committed != HF_U64_MAX - 5ULL || cc.outstanding_total != 3ULL) return 92;
    memcpy(cell_before, &cc, sizeof cc);
    if (hf_issue_allowance(&cc, 3U, 13U, 3ULL, &refused) != HF_ERR_OVERFLOW ||
        memcmp(cell_before, &cc, sizeof cc) || memcmp(token_before, &refused, sizeof refused)) return 93;
    if (hf_issue_allowance(&cc, 3U, 13U, 2ULL, &replacement) != HF_OK) return 94;
    if (hf_commit_add(&cc, &h, &first, &old) != HF_OK || old != HF_U64_MAX - 5ULL ||
        hf_commit_add(&cc, &h, &replacement, &old) != HF_OK || old != HF_U64_MAX - 2ULL ||
        first.live || replacement.live || cc.committed != HF_U64_MAX || cc.outstanding_total != 0ULL) return 95;

    memcpy(cell_before, &cc, sizeof cc);
    refusal = hf_issue_allowance(&cc, 4U, 14U, 1ULL, &refused);
    if (refusal != HF_ERR_OVERFLOW || memcmp(cell_before, &cc, sizeof cc) ||
        memcmp(token_before, &refused, sizeof refused)) return 96;
    return refusal;
}
""",
        2,  # HF_ERR_OVERFLOW
    ),
    (
        "request_ledger_capacity",
        """\
#include <string.h>
int main(void) {
    hf_count_cell_t cc = {0};
    hf_count_handle_t old_handle, new_handle;
    hf_add_once_t tokens[8];
    hf_add_once_t next = {9U, 4U, 50U, 12ULL, 1};
    unsigned char cell_before[sizeof cc];
    unsigned char token_before[sizeof next];
    hf_u32 i;
    hf_u64 old = 0ULL;
    int refusal;

    hf_cell_init(&cc, 1U, 1U, 0ULL);
    hf_issue_handle(&cc, 0U, &old_handle);
    for (i = 0U; i < 8U; i++) {
        if (hf_issue_allowance(&cc, i, 11U + i, i % 2U, &tokens[i]) != HF_OK) return 90;
    }
    if (cc.child_count != 8U || cc.outstanding_total != 4ULL) return 91;

    memcpy(cell_before, &cc, sizeof cc);
    memcpy(token_before, &next, sizeof next);
    if (hf_issue_allowance(&cc, 8U, 19U, 0ULL, &next) != HF_ERR_INVALID_ARG ||
        memcmp(cell_before, &cc, sizeof cc) || memcmp(token_before, &next, sizeof next)) return 92;

    for (i = 0U; i < 8U; i++) {
        if (i % 2U == 0U) {
            if (hf_cancel_child(&cc, &old_handle, 11U + i, &tokens[i]) != HF_CTRL_CANCELLED) return 93;
        } else if (hf_commit_add(&cc, &old_handle, &tokens[i], &old) != HF_OK || old != i / 2U) {
            return 94;
        }
        if (tokens[i].live) return 95;
    }
    if (cc.committed != 4ULL || cc.outstanding_total != 0ULL) return 96;
    memcpy(cell_before, &cc, sizeof cc);
    if (hf_retire_generation(&cc) != HF_ERR_PRE_JOIN_REUSE ||
        memcmp(cell_before, &cc, sizeof cc)) return 97;
    for (i = 0U; i < 8U; i++) {
        if (hf_join_child(&cc, 11U + i) != HF_OK) return 98;
    }

    memcpy(cell_before, &cc, sizeof cc);
    refusal = hf_issue_allowance(&cc, 8U, 19U, 0ULL, &next);
    if (refusal != HF_ERR_INVALID_ARG || memcmp(cell_before, &cc, sizeof cc) ||
        memcmp(token_before, &next, sizeof next)) return 99;
    if (hf_retire_generation(&cc) != HF_OK || cc.gen != 2U || cc.child_count != 0U ||
        cc.committed != 0ULL || cc.outstanding_total != 0ULL) return 100;

    hf_issue_handle(&cc, 0U, &new_handle);
    if (hf_issue_allowance(&cc, 0U, 11U, 1ULL, &next) != HF_OK) return 101;
    memcpy(cell_before, &cc, sizeof cc);
    memcpy(token_before, &next, sizeof next);
    if (hf_commit_add(&cc, &old_handle, &next, &old) != HF_ERR_STALE_GEN || old != 3ULL ||
        memcmp(cell_before, &cc, sizeof cc) || memcmp(token_before, &next, sizeof next)) return 102;
    if (hf_commit_add(&cc, &new_handle, &next, &old) != HF_OK || old != 0ULL || next.live ||
        cc.committed != 1ULL || cc.outstanding_total != 0ULL) return 103;
    return refusal;
}
""",
        7,  # HF_ERR_INVALID_ARG
    ),
    (
        "cross_cell_isolation",
        """\
#include <string.h>
int main(void) {
    hf_count_cell_t cc1 = {0}, cc2 = {0};
    hf_count_handle_t h1 = {0}, h2 = {0};
    hf_add_once_t t1 = {0}, t2 = {0};
    unsigned char cc1_before[sizeof cc1];
    unsigned char cc2_before[sizeof cc2];
    unsigned char t1_before[sizeof t1];
    unsigned char t2_before[sizeof t2];
    hf_u64 old = 99ULL;
    int refusal;

    hf_cell_init(&cc1, 1U, 1U, 0ULL);
    hf_cell_init(&cc2, 2U, 1U, 0ULL);
    hf_issue_handle(&cc1, 0U, &h1);
    hf_issue_handle(&cc2, 0U, &h2);
    if (hf_issue_allowance(&cc1, 1U, 11U, 3ULL, &t1) != HF_OK) return 90;
    if (hf_issue_allowance(&cc2, 1U, 11U, 5ULL, &t2) != HF_OK) return 91;

    memcpy(cc1_before, &cc1, sizeof cc1);
    memcpy(cc2_before, &cc2, sizeof cc2);
    memcpy(t1_before, &t1, sizeof t1);
    memcpy(t2_before, &t2, sizeof t2);

    refusal = hf_commit_add(&cc1, &h2, &t1, &old);
    if (refusal != HF_ERR_STALE_GEN || old != 99ULL ||
        memcmp(cc1_before, &cc1, sizeof cc1) || memcmp(cc2_before, &cc2, sizeof cc2) ||
        memcmp(t1_before, &t1, sizeof t1) || memcmp(t2_before, &t2, sizeof t2)) return 92;

    if (hf_commit_add(&cc1, &h1, &t2, &old) != HF_ERR_STALE_GEN || old != 99ULL ||
        memcmp(cc1_before, &cc1, sizeof cc1) || memcmp(cc2_before, &cc2, sizeof cc2) ||
        memcmp(t1_before, &t1, sizeof t1) || memcmp(t2_before, &t2, sizeof t2)) return 93;

    if (hf_cancel_child(&cc1, &h2, 11U, &t1) != HF_CTRL_NOT_LIVE ||
        memcmp(cc1_before, &cc1, sizeof cc1) || memcmp(cc2_before, &cc2, sizeof cc2) ||
        memcmp(t1_before, &t1, sizeof t1) || memcmp(t2_before, &t2, sizeof t2)) return 94;

    if (hf_cancel_child(&cc1, &h1, 11U, &t2) != HF_CTRL_NOT_LIVE ||
        memcmp(cc1_before, &cc1, sizeof cc1) || memcmp(cc2_before, &cc2, sizeof cc2) ||
        memcmp(t1_before, &t1, sizeof t1) || memcmp(t2_before, &t2, sizeof t2)) return 95;

    if (hf_commit_add(&cc1, &h1, &t1, &old) != HF_OK || old != 0ULL) return 96;
    if (hf_commit_add(&cc2, &h2, &t2, &old) != HF_OK || old != 0ULL) return 97;
    if (t1.live || t2.live || cc1.committed != 3ULL || cc1.outstanding_total != 0ULL ||
        cc2.committed != 5ULL || cc2.outstanding_total != 0ULL) return 98;
    return refusal;
}
""",
        3,  # HF_ERR_STALE_GEN
    ),
    (
        "duplicate_req_id",
        """\
#include <string.h>
int main(void) {
    hf_count_cell_t cc = {0};
    hf_count_handle_t h = {0};
    hf_add_once_t first = {0}, second = {0};
    hf_add_once_t dup = {9U, 4U, 50U, 12ULL, 1};
    unsigned char cell_before[sizeof cc];
    unsigned char dup_before[sizeof dup];
    hf_u64 old = 99ULL;
    int refusal;

    hf_cell_init(&cc, 1U, 1U, 0ULL);
    hf_issue_handle(&cc, 0U, &h);
    if (hf_issue_allowance(&cc, 1U, 11U, 3ULL, &first) != HF_OK) return 90;
    if (hf_issue_allowance(&cc, 2U, 12U, 2ULL, &second) != HF_OK) return 91;

    memcpy(cell_before, &cc, sizeof cc);
    memcpy(dup_before, &dup, sizeof dup);
    refusal = hf_issue_allowance(&cc, 3U, 11U, 1ULL, &dup);
    if (refusal != HF_ERR_DOUBLE_COMMIT ||
        memcmp(cell_before, &cc, sizeof cc) || memcmp(dup_before, &dup, sizeof dup)) return 92;

    if (hf_commit_add(&cc, &h, &first, &old) != HF_OK || old != 0ULL) return 93;
    memcpy(cell_before, &cc, sizeof cc);
    if (hf_issue_allowance(&cc, 3U, 11U, 1ULL, &dup) != HF_ERR_DOUBLE_COMMIT ||
        memcmp(cell_before, &cc, sizeof cc) || memcmp(dup_before, &dup, sizeof dup)) return 94;

    if (hf_cancel_child(&cc, &h, 12U, &second) != HF_CTRL_CANCELLED) return 95;
    memcpy(cell_before, &cc, sizeof cc);
    if (hf_issue_allowance(&cc, 3U, 12U, 1ULL, &dup) != HF_ERR_DOUBLE_COMMIT ||
        memcmp(cell_before, &cc, sizeof cc) || memcmp(dup_before, &dup, sizeof dup)) return 96;

    if (first.live || second.live || cc.committed != 3ULL || cc.outstanding_total != 0ULL) return 97;
    return refusal;
}
""",
        4,  # HF_ERR_DOUBLE_COMMIT
    ),
    (
        "precommit_join_and_postcancel_guards",
        """\
#include <string.h>
int main(void) {
    hf_count_cell_t cc = {0};
    hf_count_handle_t h = {0};
    hf_add_once_t tok = {0};
    unsigned char cell_before[sizeof cc];
    unsigned char token_before[sizeof tok];
    hf_u64 old = 99ULL;
    int refusal;

    hf_cell_init(&cc, 1U, 1U, 0ULL);
    hf_issue_handle(&cc, 0U, &h);
    if (hf_issue_allowance(&cc, 1U, 11U, 3ULL, &tok) != HF_OK) return 90;

    memcpy(cell_before, &cc, sizeof cc);
    refusal = hf_join_child(&cc, 11U);
    if (refusal != HF_ERR_PRE_JOIN_REUSE || memcmp(cell_before, &cc, sizeof cc)) return 91;

    if (hf_cancel_child(&cc, &h, 11U, &tok) != HF_CTRL_CANCELLED) return 92;

    memcpy(cell_before, &cc, sizeof cc);
    memcpy(token_before, &tok, sizeof tok);
    if (hf_commit_add(&cc, &h, &tok, &old) != HF_ERR_DOUBLE_COMMIT || old != 99ULL ||
        memcmp(cell_before, &cc, sizeof cc) || memcmp(token_before, &tok, sizeof tok)) return 93;

    if (hf_cancel_child(&cc, &h, 11U, &tok) != HF_CTRL_NOT_LIVE ||
        memcmp(cell_before, &cc, sizeof cc) || memcmp(token_before, &tok, sizeof tok)) return 94;

    if (hf_join_child(&cc, 11U) != HF_OK) return 95;
    if (hf_reuse_parent_buffer(&cc) != HF_OK) return 96;
    if (tok.live || cc.committed != 0ULL || cc.outstanding_total != 0ULL) return 97;
    return refusal;
}
""",
        6,  # HF_ERR_PRE_JOIN_REUSE
    ),
)


def _resolve_optional_ccomp(ccomp_path: Path | None) -> Path | None:
    resolved = first_slice._resolve_ccomp(ccomp_path)
    if resolved is not None:
        return resolved
    if ccomp_path is None and FREEHOLD_CCOMP_PATH.is_file():
        return FREEHOLD_CCOMP_PATH.resolve()
    return None


def _run_c_mut_client_oracle(*, ccomp_path: Path | None = None) -> dict[str, object]:
    resolved_ccomp = _resolve_optional_ccomp(ccomp_path)
    opt_results: dict[str, dict[str, object]] = {}
    first_stdout: str | None = None

    with tempfile.TemporaryDirectory(prefix="holdfast-q25bi-c-") as tmp:
        tmp_dir = Path(tmp)
        pos_c = tmp_dir / "mut_client_pos.c"
        pos_c.write_text(
            f"{_MUT_CLIENT_ORACLE_C}\n{_MUT_CLIENT_POS_DRIVER_C}\n",
            encoding="utf-8",
            newline="\n",
        )
        for opt in ("-O0", "-O2"):
            exe = tmp_dir / f"mut_client_pos_{opt[1:]}"
            comp = subprocess.run(
                ["cc", "-std=c11", opt, "-Wall", "-Wextra", "-Werror", str(pos_c), "-o", str(exe)],
                capture_output=True,
                text=True,
                check=False,
                timeout=60,
            )
            if comp.returncode != 0:
                raise RuntimeError(f"Q25bi C11 compilation failed at {opt}:\n{comp.stderr.strip()}")
            run = subprocess.run([str(exe)], cwd=exe.parent, capture_output=True, text=True, check=False, timeout=60)
            if run.returncode != 0:
                raise RuntimeError(f"Q25bi C11 oracle exited {run.returncode} at {opt}: {run.stderr.strip()}")
            if run.stdout != _MUT_CLIENT_EXPECTED_STDOUT:
                raise ValueError(
                    f"Q25bi C11 stdout mismatch at {opt}: "
                    f"expected {_MUT_CLIENT_EXPECTED_STDOUT!r}, got {run.stdout!r}"
                )
            if first_stdout is None:
                first_stdout = run.stdout
            opt_results[opt] = {
                "returncode": run.returncode,
                "stdout": run.stdout,
                "stdout_sha256": sha256_bytes(run.stdout.encode("utf-8")),
            }

        fault_reports: list[dict[str, object]] = []
        for fault_name, driver_c, expected_exit in _MUT_CLIENT_FAULT_DRIVERS:
            fault_c = tmp_dir / f"mut_client_{fault_name}.c"
            fault_exe = tmp_dir / f"mut_client_{fault_name}"
            fault_c.write_text(
                f"{_MUT_CLIENT_ORACLE_C}\n{driver_c}\n",
                encoding="utf-8",
                newline="\n",
            )
            comp = subprocess.run(
                ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(fault_c), "-o", str(fault_exe)],
                capture_output=True,
                text=True,
                check=False,
                timeout=60,
            )
            if comp.returncode != 0:
                raise RuntimeError(f"Q25bi fault control {fault_name} compile failed:\n{comp.stderr.strip()}")
            run = subprocess.run([str(fault_exe)], cwd=fault_exe.parent, capture_output=True, text=True, check=False, timeout=60)
            if run.returncode != expected_exit:
                raise ValueError(
                    f"Q25bi fault control {fault_name}: expected exit {expected_exit}, got {run.returncode}"
                )
            fault_reports.append({
                "name": fault_name,
                "caught": True,
                "exit_code": run.returncode,
                "expected_exit": expected_exit,
            })

        if resolved_ccomp is not None:
            ccomp_c = tmp_dir / "mut_client_ccomp.c"
            ccomp_c.write_text(
                f"{_MUT_CLIENT_ORACLE_C}\n{_MUT_CLIENT_CCOMP_DRIVER_C}\n",
                encoding="utf-8",
                newline="\n",
            )
            comp_res = compiler_diff.compile_c([str(resolved_ccomp)], ccomp_c, tmp_dir / "ccomp_out")
            if comp_res.exit_code != 0:
                raise RuntimeError(f"FreeHold CompCert failed on Q25bi oracle: {comp_res.output}")
            compcert_sail: dict[str, object] = {
                "available": True,
                "ccomp": str(resolved_ccomp),
                "exit_code": comp_res.exit_code,
                "assembly_sha256": comp_res.stream_sha256,
                "assembly_line_count": comp_res.assembly_line_count,
            }
        else:
            compcert_sail = {"available": False, "reason": "FreeHold ccomp executable not available"}

    return {
        "stdout": first_stdout or "",
        "optimizations": opt_results,
        "fault_controls": fault_reports,
        "compcert_sail": compcert_sail,
    }


def qualify_q25bi_mut_client(
    *,
    ccomp_path: Path | None = None,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Qualify Q25bi combined scalar-counter MUT-CLIENT across protocol, C11, and optional CompCert."""
    checker = mutation_laws.MutationCellChecker()
    scenario_a = mutation_laws.MutationScenario(
        name="MutClientOrderAB",
        steps=(
            mutation_laws.MutationStep("init_count_cell", {"cell": "cc1", "cell_id": 1, "generation": 1}),
            mutation_laws.MutationStep("issue_handle", {"cell": "cc1", "handle": "h1", "index": 0}),
            mutation_laws.MutationStep("issue_handle", {"cell": "cc1", "handle": "h2", "index": 1}),
            mutation_laws.MutationStep("issue_allowance", {"cell": "cc1", "req": 1, "amount": 3}),
            mutation_laws.MutationStep("issue_allowance", {"cell": "cc1", "req": 2, "amount": 2}),
            mutation_laws.MutationStep("commit_add", {"cell": "cc1", "handle": "h1", "req": 1}),
            mutation_laws.MutationStep("commit_add", {"cell": "cc1", "handle": "h2", "req": 2}),
            mutation_laws.MutationStep("retire_generation", {"cell": "cc1"}),
            mutation_laws.MutationStep("lower_atomic", {"instruction": "AMOADD.d"}),
            mutation_laws.MutationStep("check_exit", {"kind": "return"}),
        ),
    )
    scenario_b = mutation_laws.MutationScenario(
        name="MutClientOrderBA",
        steps=(
            mutation_laws.MutationStep("init_count_cell", {"cell": "cc1", "cell_id": 1, "generation": 1}),
            mutation_laws.MutationStep("issue_handle", {"cell": "cc1", "handle": "h1", "index": 0}),
            mutation_laws.MutationStep("issue_handle", {"cell": "cc1", "handle": "h2", "index": 1}),
            mutation_laws.MutationStep("issue_allowance", {"cell": "cc1", "req": 1, "amount": 3}),
            mutation_laws.MutationStep("issue_allowance", {"cell": "cc1", "req": 2, "amount": 2}),
            mutation_laws.MutationStep("commit_add", {"cell": "cc1", "handle": "h2", "req": 2}),
            mutation_laws.MutationStep("commit_add", {"cell": "cc1", "handle": "h1", "req": 1}),
            mutation_laws.MutationStep("retire_generation", {"cell": "cc1"}),
            mutation_laws.MutationStep("check_exit", {"kind": "return"}),
        ),
    )
    scenario_post_cancel = mutation_laws.MutationScenario(
        name="MutClientPostCommitCancel",
        steps=(
            mutation_laws.MutationStep("init_count_cell", {"cell": "cc1", "cell_id": 2, "generation": 1, "committed": 10}),
            mutation_laws.MutationStep("issue_handle", {"cell": "cc1", "handle": "h1", "index": 0}),
            mutation_laws.MutationStep("issue_allowance", {"cell": "cc1", "req": 1, "amount": 6}),
            mutation_laws.MutationStep("commit_add", {"cell": "cc1", "handle": "h1", "req": 1}),
            mutation_laws.MutationStep("cancel_precommit", {"cell": "cc1", "req": 1, "expect_cancelled": False}),
            mutation_laws.MutationStep("check_exit", {"kind": "return"}),
        ),
    )

    verdicts: list[mutation_laws.MutationVerdict] = []
    for sc in (scenario_a, scenario_b, scenario_post_cancel):
        v = checker.verify(sc)
        if not v.accepted or not v.emitted_gallina:
            raise ValueError(f"Q25bi positive scenario {sc.name} failed: {v.diagnostics}")
        solver_ledger.check_kernel_profile(v.emitted_gallina)
        if solver_ledger.ledger(v.emitted_gallina):
            raise ValueError(f"Q25bi scenario {sc.name} emitted axioms")
        verdicts.append(v)

    rocq_emitted_axioms: list[str] = []
    if replay_rocq:
        reported, _, _ = rocq_cache.verify_gallina_units(
            [
                ("mutation_cell_laws.v", MUTATION_CELL_LAWS_V.read_bytes()),
                ("q25bi_ab.v", verdicts[0].emitted_gallina.encode("utf-8")),
                ("q25bi_ba.v", verdicts[1].emitted_gallina.encode("utf-8")),
                ("q25bi_post.v", verdicts[2].emitted_gallina.encode("utf-8")),
            ],
            audit_imports=("q25bi_ab", "q25bi_ba", "q25bi_post"),
            theorem_refs=(
                "q25bi_ab.MutationProtocol_MutClientOrderAB.protocol_sound",
                "q25bi_ba.MutationProtocol_MutClientOrderBA.protocol_sound",
                "q25bi_post.MutationProtocol_MutClientPostCommitCancel.protocol_sound",
            ),
            module_name="Q25biMutClient",
            audit_filename="AuditQ25bi.v",
            prefix="holdfast-q25bi-rocq-",
        )
        rocq_emitted_axioms = list(reported)
        if rocq_emitted_axioms:
            raise ValueError(f"rocqchk reported axioms in Q25bi replay: {rocq_emitted_axioms}")

    c_exec = _run_c_mut_client_oracle(ccomp_path=ccomp_path)
    return {
        "item": "Q25bi",
        "accepted": True,
        "protocol_scenarios": [v.name for v in verdicts],
        "counter": counter_probe.qualify(replay_rocq=replay_rocq),
        "c11_oracle": c_exec,
        "rocq_emitted_verified": replay_rocq,
        "rocq_emitted_axioms": rocq_emitted_axioms,
    }


_Q25BL_POSITIVE_SOURCE: Final[bytes] = b"""// SPDX-License-Identifier: Apache-2.0
module CellFrontendPositive;

public record Pair(byte First, byte Second);
public record SnapshotObservation(byte Historical, byte Current, byte Frame);
public record Wrapped<T>(T Value);

public record RangeWindow(u32 Low, u32 High)
    invariant Ordered: Low <= High;

public SnapshotObservation SnapshotReadBeforeWrite(owned Pair p)
    requires p.First == 5u8
    requires p.Second == 4u8
{
    var cur = p;
    let a = shared ref cur;
    let b = shared ref cur;
    assert a.First == 5u8;
    let snap = a.First;
    b.First = 9u8;
    assert cur.Second == 4u8;
    return SnapshotObservation(snap, a.First, cur.Second);
}

public RangeWindow OpenCellInvariantUpdate()
    ensures result.Low == 4 && result.High == 9
{
    var window = RangeWindow(2, 5);
    open (ref window) lifts Ordered {
        window.Low = 4;
        window.High = 9;
    }
    return window;
}

public Pair LocalCellAliasUpdate() {
    var cell = LocalCell.New(5u8);
    let c1 = shared ref cell;
    let c2 = shared ref cell;
    let before = c1.Get();
    c2.Set(12u8);
    return Pair(before, c1.Get());
}

private byte ReadWrappedCell(in LocalCell<Wrapped<Wrapped<byte>>> cell) {
    return cell.Get().Value.Value;
}

public Pair ImmutableCellPayloads() {
    var local = LocalCell.New(Wrapped(Wrapped(5u8)));
    var borrow = BorrowCell.New(Wrapped(Wrapped(4u8)));
    borrow.Write(Wrapped(Wrapped(9u8)));
    return Pair(ReadWrappedCell(in local), borrow.Read().Value.Value);
}
"""

_Q25BL_OBSERVATION_THEOREMS: Final = (
    "q25bl_snapshot_observations",
    "q25bl_window_restored",
    "q25bl_alias_observations",
    "q25bl_immutable_payload_observations",
)

_Q25BL_NEGATIVE_SOURCES: Final[tuple[tuple[str, bytes, str, str], ...]] = (
    (
        "stale_snapshot_read_after_write",
        b"""// SPDX-License-Identifier: Apache-2.0
module CellStaleSnapshot;

public record Pair(byte First, byte Second);

public byte StaleSnapshotAfterWrite(owned Pair p)
    requires p.First == 5u8
{
    var cur = p;
    let a = shared ref cur;
    let b = shared ref cur;
    b.First = 9u8;
    assert a.First == 5u8;
    return a.First;
}
""",
        "type",
        "assertion could not be established: a.First == 5u8",
    ),
    (
        "reentrant_mutation_during_open_invariant",
        b"""// SPDX-License-Identifier: Apache-2.0
module CellReentrantOpenInvariant;

public record RangeWindow(u32 Low, u32 High)
    invariant Ordered: Low <= High;

private Unit MutateWhole(ref RangeWindow w) {
    w = RangeWindow(1, 2);
    return ();
}

public RangeWindow ReenterWhileOpen() {
    var window = RangeWindow(2, 5);
    open (ref window) lifts Ordered {
        window.Low = 4;
        window.High = 9;
        MutateWhole(ref window);
    }
    return window;
}
""",
        "type",
        "while invariant 'Ordered' is lifted",
    ),
    (
        "escaping_cell_guard_loan",
        b"""// SPDX-License-Identifier: Apache-2.0
module CellEscapingGuard;

public record GuardCell(byte Value);

public ref byte EscapeCellGuard() {
    var cell = GuardCell(5u8);
    let ref byte guard = ref cell.Value;
    return guard;
}
""",
        "type",
        "local-loan-escape",
    ),
    (
        "escaping_open_invariant_return",
        b"""// SPDX-License-Identifier: Apache-2.0
module CellEscapingOpenReturn;

public record RangeWindow(u32 Low, u32 High)
    invariant Ordered: Low <= High;

public RangeWindow EscapeDuringOpen() {
    var window = RangeWindow(2, 5);
    open (ref window) lifts Ordered {
        return window;
    }
    return window;
}
""",
        "type",
        "while a record invariant is lifted in an enclosing scope",
    ),
    (
        "write_through_readonly_cell",
        b"""// SPDX-License-Identifier: Apache-2.0
module CellReadonlyWrite;

public Unit WriteReadonly(in LocalCell<byte> cell) {
    cell.Set(9u8);
    return ();
}
""",
        "type",
        "cannot mutate a cell through read-only 'in' binding 'cell'",
    ),
    (
        "write_through_readonly_cell_field",
        b"""// SPDX-License-Identifier: Apache-2.0
module CellReadonlyFieldWrite;

public record Wrapper(in BorrowCell<byte> Cell);
public Unit WriteReadonlyField(ref Wrapper wrapped) {
    wrapped.Cell.Write(9u8);
    return ();
}
""",
        "type",
        "cannot mutate a cell through read-only 'in' field 'Cell'",
    ),
    (
        "write_with_live_readonly_cell_loan",
        b"""// SPDX-License-Identifier: Apache-2.0
module CellWriteWithLiveLoan;

public byte WriteWithLiveLoan(ref LocalCell<byte> cell) {
    let in LocalCell<byte> borrowed = in cell;
    cell.Set(9u8);
    return borrowed.Get();
}
""",
        "type",
        "access conflicts with a live shared loan of 'cell'",
    ),
    (
        "cell_get_copies_wrapped_span",
        b"""// SPDX-License-Identifier: Apache-2.0
module CellAuthorityCopy;

public record Wrapped<T>(T Value);
public Wrapped<Wrapped<Span<byte>>> Copy(in LocalCell<Wrapped<Wrapped<Span<byte>>>> cell) {
    return cell.Get();
}
""",
        "type",
        "cell value operation requires a deeply immutable, authority-free payload",
    ),
    (
        "cell_new_copies_wrapped_span",
        b"""// SPDX-License-Identifier: Apache-2.0
module CellAuthorityStore;

public record Wrapped<T>(T Value);
public LocalCell<Wrapped<Span<byte>>> Store(Wrapped<Span<byte>> wrapped) {
    return LocalCell.New(wrapped);
}
""",
        "type",
        "cell value operation requires a deeply immutable, authority-free payload",
    ),
    (
        "cell_set_discards_wrapped_span",
        b"""// SPDX-License-Identifier: Apache-2.0
module CellAuthorityOverwrite;

public record Wrapped<T>(T Value);
public Unit Overwrite(ref LocalCell<Wrapped<Span<byte>>> cell, Wrapped<Span<byte>> wrapped) {
    cell.Set(wrapped);
    return ();
}
""",
        "type",
        "cell value operation requires a deeply immutable, authority-free payload",
    ),
    (
        "borrow_cell_read_copies_nested_cell",
        b"""// SPDX-License-Identifier: Apache-2.0
module BorrowCellAuthorityCopy;

public union Wrapped<T> { Item(T Value); Empty; }
public Wrapped<LocalCell<byte>> Copy(in BorrowCell<Wrapped<LocalCell<byte>>> cell) {
    return cell.Read();
}
""",
        "type",
        "cell value operation requires a deeply immutable, authority-free payload",
    ),
    (
        "cell_raw_primitive_bypasses_copy_check",
        b"""// SPDX-License-Identifier: Apache-2.0
module CellRawCopy;

public Span<byte> Copy(in LocalCell<Span<byte>> cell) {
    return holdfast_LocalCell_Get(cell);
}
""",
        "name",
        "unknown or forward name 'holdfast_LocalCell_Get'",
    ),
)


def check_q25bl_protocol_suite() -> dict[str, object]:
    """Run portable Q25bl cell-protocol & snapshot-invalidation checks via MutationCellChecker."""
    checker = mutation_laws.MutationCellChecker()
    clauses = [
        {"cid": 0, "name": "ValPos", "kind": "val_min", "bound": 1},
        {"cid": 1, "name": "AuxFixed", "kind": "aux_eq", "bound": 7},
    ]

    pos_snap = mutation_laws.MutationScenario(
        name="CellFrontendSnapshotBeforeWrite",
        steps=(
            mutation_laws.MutationStep("init_packet", {"packet": "pkt", "cell_id": 1, "event_id": 1, "payload": [10, 20, 30]}),
            mutation_laws.MutationStep("take_snapshot", {"packet": "pkt", "snapshot": "snap0"}),
            mutation_laws.MutationStep("read_snapshot", {"snapshot": "snap0", "index": 2}),
            mutation_laws.MutationStep("replace_packet", {"packet": "pkt", "payload": [99]}),
            mutation_laws.MutationStep("read_snapshot", {"snapshot": "snap0", "index": 2}),
            mutation_laws.MutationStep("record_snapshot_comparison", {"snapshot": "snap0", "packet": "pkt", "index": 2}),
            mutation_laws.MutationStep("check_exit", {"kind": "return"}),
        ),
    )
    v_pos = checker.verify(pos_snap)
    if not v_pos.accepted:
        raise ValueError(f"Q25bl portable snapshot check failed: {v_pos.diagnostics}")

    neg_specs: tuple[tuple[str, mutation_laws.MutationScenario, str], ...] = (
        (
            "stale_snapshot_current_read",
            mutation_laws.MutationScenario(
                name="CellFrontendStaleSnapshot",
                steps=(
                    mutation_laws.MutationStep("init_packet", {"packet": "pkt", "cell_id": 1, "event_id": 1, "payload": [10, 20, 30]}),
                    mutation_laws.MutationStep("take_snapshot", {"packet": "pkt", "snapshot": "snap0"}),
                    mutation_laws.MutationStep("replace_packet", {"packet": "pkt", "payload": [99]}),
                    mutation_laws.MutationStep("read_current", {"packet": "pkt", "snapshot": "snap0", "index": 2}),
                ),
                compile_gallina=False,
            ),
            "snapshot-current-bound-invalidated",
        ),
        (
            "reentrant_open_invariant",
            mutation_laws.MutationScenario(
                name="CellFrontendReentrantOpen",
                steps=(
                    mutation_laws.MutationStep("init_local_cell", {"cell": "c1", "cell_id": 2, "val": 5, "aux": 7, "clauses": clauses}),
                    mutation_laws.MutationStep("cell_open", {"cell": "c1", "scope": 1, "lifted": [0]}),
                    mutation_laws.MutationStep("cell_reenter", {"cell": "c1", "via": "callback_getter"}),
                ),
                compile_gallina=False,
            ),
            "cell-reentrant-access-under-open-invariant",
        ),
        (
            "escaped_cell_guard",
            mutation_laws.MutationScenario(
                name="CellFrontendEscapedGuard",
                steps=(
                    mutation_laws.MutationStep("init_borrow_cell", {"cell": "b1", "cell_id": 3, "max_readers": 2, "val": 5, "aux": 7, "clauses": clauses}),
                    mutation_laws.MutationStep("try_write", {"cell": "b1", "guard": "w1"}),
                    mutation_laws.MutationStep("check_exit", {"kind": "return"}),
                ),
                compile_gallina=False,
            ),
            "exit-open-borrow-guard",
        ),
    )

    neg_results: list[dict[str, object]] = []
    for name, sc, expected_code in neg_specs:
        v = checker.verify(sc)
        codes = [d.code for d in v.diagnostics]
        if v.accepted or expected_code not in codes:
            raise ValueError(
                f"Q25bl portable negative {name}: expected {expected_code}, got accepted={v.accepted}, codes={codes}"
            )
        neg_results.append({"name": name, "error_code": expected_code})

    return {
        "positive": v_pos.name,
        "negatives": neg_results,
    }


def _replay_q25bl_source_observations(checked: CheckedElaboration, *, changed_snapshot: bool = False) -> None:
    exports = solver_ledger.math_exports(checked.gallina)

    def emitted(suffix: str) -> str:
        matches = [name for name in exports if name.endswith(f"_{suffix}")]
        if len(matches) != 1:
            raise ValueError(f"Q25bl source fixture must emit exactly one {suffix} declaration")
        return matches[0]

    snapshot_ctor = emitted("SnapshotObservation_ctor")
    snapshot_claim = f"""Definition q25bl_snapshot_observations :
  q25bl_observed_snapshot = {snapshot_ctor} (q25bl_byte 5) (q25bl_byte 9) (q25bl_byte 4) := eq_refl."""
    observations = list(_Q25BL_OBSERVATION_THEOREMS)
    if changed_snapshot:
        snapshot_claim = f"""Fail {snapshot_claim}
Definition q25bl_changed_snapshot_observations :
  q25bl_observed_snapshot = {snapshot_ctor} (q25bl_byte 5) (q25bl_byte 8) (q25bl_byte 4) := eq_refl."""
        observations[0] = "q25bl_changed_snapshot_observations"

    module = gallina_module_name(checked.module)
    window_low = emitted("RangeWindow_Low")
    window_high = emitted("RangeWindow_High")
    body = rf"""
Import {module}.
Local Definition q25bl_byte (n : nat) : holdfast_int 0 :=
  holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition q25bl_u32 (n : nat) : holdfast_int 2 :=
  holdfast_mk_int 2 (holdfast_nat_to_bits 32 n).
Local Definition q25bl_observed_snapshot :=
  {emitted("SnapshotReadBeforeWrite")} ({emitted("Pair_ctor")} (q25bl_byte 5) (q25bl_byte 4)).
{snapshot_claim}
Local Definition q25bl_observed_window := {emitted("OpenCellInvariantUpdate")} tt.
Theorem q25bl_window_restored :
  {window_low} q25bl_observed_window = q25bl_u32 4 /\
  {window_high} q25bl_observed_window = q25bl_u32 9 /\
  holdfast_int_le 2 ({window_low} q25bl_observed_window) ({window_high} q25bl_observed_window) = true.
Proof. repeat split; reflexivity. Qed.
Definition q25bl_alias_observations :
  {emitted("LocalCellAliasUpdate")} tt = {emitted("Pair_ctor")} (q25bl_byte 5) (q25bl_byte 12) := eq_refl.
Definition q25bl_immutable_payload_observations :
  {emitted("ImmutableCellPayloads")} tt = {emitted("Pair_ctor")} (q25bl_byte 5) (q25bl_byte 9) := eq_refl.
"""
    audited = [*exports, *observations]
    audit = "".join(f"Print Assumptions {name}.\n" for name in audited)
    rocq_cache.replay_gallina(
        "q25bl_cell_control" if changed_snapshot else "q25bl_cell_positive",
        checked.gallina,
        body + audit,
        expected_reports=len(audited),
        audit_module=module,
        prefix="holdfast-q25bl-src-",
    )


def _qualify_scoped_borrow(compiled: parser.Build, source: bytes, *, replay_rocq: bool) -> dict[str, object]:
    controls = (
        ("capacity_as_conflict", b"third is CapacityExhausted", b"third is BorrowConflict", "borrow-wrong-verdict"),
        ("conflict_as_capacity", b"attempt is BorrowConflict", b"attempt is CapacityExhausted", "borrow-wrong-verdict"),
        ("writer_under_readers", b"conflict is BorrowConflict", b"conflict is Updated(())", "borrow-conflict-active-borrow"),
        ("reader_under_writer", b"attempt is BorrowConflict", b"attempt is Updated(())", "borrow-conflict-writer-active"),
        ("unchecked_outcome", b"assert second is Updated(());", b"", "immediate outcome assertion"),
        ("stale_after_release", b"selected = 9u8;", b"selected = 8u8;", "borrow-observation-mismatch"),
        ("write_via_reader", b"assert inner == 5u8;", b"inner = 1u8;", "current scoped write view"),
        ("write_via_skipped_reader", b"assert extra == 0u8;", b"extra = 1u8;", "current scoped write view"),
        ("wrong_mode", b"scoped ref byte selected", b"scoped in byte selected", "matching parameter mode"),
        ("nested_view_capture", b"assert inner == 5u8;", b"assert outer == 5u8;", "current scoped read view"),
        ("escaping_result", b"return ();", b"return extra;", "view cannot escape"),
        ("ready_await", b"selected = 9u8;", b"await Ready();", "excludes suspension"),
        ("guard_release_forgery", b"selected = 9u8;", b"cell.ReleaseWrite(move selected);", "unsealed calls"),
    )
    return _scoped_controls(compiled, source, controls, replay_rocq=replay_rocq)


def _qualify_nested_borrow(compiled: parser.Build, source: bytes, *, replay_rocq: bool) -> dict[str, object]:
    controls = (
        ("stale_first_write", b"current.Left.Value == 255u8", b"current.Left.Value == 1u8", "borrow-observation-mismatch"),
        ("sibling_clobber", b"writeView.Left.Value = 255u8", b"writeView.Right.Value = 255u8", "borrow-observation-mismatch"),
        ("skipped_store", b"second.Right.Value == 11u8", b"second.Right.Value == 0u8", "borrow-observation-mismatch"),
        ("wrong_bit", b"writeView.Right.Ready = false", b"writeView.Right.Ready = true", "borrow-observation-mismatch"),
        ("wrong_constructor", b"Reading(5u8, false)", b"Samples(5u8, false)", "expected Reading constructed"),
        ("duplicate_field", b"Reading Right", b"Reading Left", "duplicate scoped cell field"),
        ("stored_authority", b"byte Value", b"Span<byte> Value", "named, ungraded"),
        ("skipped_type_error", b"skipped.Right.Value = 0u8", b"skipped.Right.Value = false", "expected a byte literal"),
        ("skipped_capture", b"skipped.Right.Value", b"writeView.Right.Value", "current scoped write view"),
        ("wrong_bit_type", b"writeView.Left.Ready = true", b"writeView.Left.Ready = 1u8", "expected a Boolean literal"),
        ("byte_overflow", b"255u8", b"256u8", "expected a byte literal"),
        ("aggregate_write", b"writeView.Left.Value = 1u8", b"writeView.Left = 1u8", "current scoped write view"),
        ("foreign_reader", b"second.Right.Ready", b"current.Right.Ready", "current scoped read view"),
    )
    return _scoped_controls(compiled, source, controls, replay_rocq=replay_rocq)


def _qualify_cell_captures(compiled: parser.Build, source: bytes, *, replay_rocq: bool) -> dict[str, object]:
    controls = (
        ("duplicate_hidden_cell", b"Dispose(forward)", b"Dup(forward)", "Dup fails for the transitive captures"),
        ("read_under_writer", b"hidden is BorrowConflict", b"hidden is Updated(())", "borrow-conflict-writer-active"),
        ("write_under_readers", b"denied is BorrowConflict", b"denied is Updated(())", "borrow-conflict-active-borrow"),
        ("overlapping_copy", b"shared ref sink", b"shared ref origin", "borrow-conflict-active-borrow"),
        ("wrong_snapshot", b"saved = input.Value", b"saved = input.Tag", "borrow-observation-mismatch"),
        ("stale_snapshot", b"current.Value == nextValue", b"current.Value == 5u8", "borrow-observation-mismatch"),
        ("frame_overwrite", b"output.Value = saved", b"output.Tag = saved", "borrow-observation-mismatch"),
        ("capture_guard", b"output.Value = saved", b"output.Value = input", "expected a copied byte"),
        ("alias_guard", b"let saved = input.Value", b"let saved = shared ref input", "only a known cell"),
        ("wrong_capture_type", b"output.Ready = ready", b"output.Ready = saved", "expected a copied bool"),
        ("skipped_capture", b"assert blocked.Value == 0u8", b"assert blocked.Value == writable", "expected a copied byte"),
        ("skipped_getter", b"assert blocked.Value == 0u8", b"let read = source.Get()", "sealed cell operation"),
        ("unsealed_getter", b"advance(ref writable);", b"let read = source.Get();", "sealed cell operation"),
        ("hidden_await", b"advance(ref writable);", b"await Ready();", "excludes suspension"),
        ("read_as_writer", b"WithTryWrite(save)", b"WithTryWrite(copySample)", "matching parameter mode"),
        ("expired_delegate", b"advance(ref writable);", b"save(ref writable);", "excludes unsealed calls"),
        ("delegate_parent", b"advance(ref writable);", b"advance(ref source);", "requires the current scoped view"),
        ("delegate_mode", b"copySample(in observed);", b"advance(ref observed);", "requires the current scoped view"),
        ("delegate_reentry", b"copySample(in observed);", b"forward(in observed);", "excludes unsealed calls"),
        ("escaped_snapshot", b"current.Value == nextValue", b"current.Value == saved", "expected a copied byte"),
    )
    return _scoped_controls(compiled, source, controls, replay_rocq=replay_rocq)


def _qualify_cell_task(compiled: parser.Build, source: bytes, *, replay_rocq: bool) -> dict[str, object]:
    controls = (
        ("await_writer", b"target = saved;", b"await Ready();", "excludes suspension"),
        ("await_reader", b"assert current == 7u8;", b"await Ready();", "excludes suspension"),
        ("unknown_helper", b"await Ready();", b"await Other();", "checked direct helper"),
        ("recursive_helper", b"return ();", b"await Ready(); return ();", "require exactly a unit return"),
        ("effectful_cleanup", b"on cancel {\n    return ();", b"on cancel {\n    await Ready(); return ();",
         "require exactly a unit return"),
        ("stale_after_await", b"finalValue == saved", b"finalValue == 7u8", "borrow-observation-mismatch"),
        ("double_write", b"target = saved;", b"target = saved; target = 2u8;", "one replacement"),
        ("duplicate_delegate", b"let examine =", b"let both = (scoped ref byte x) => { replace(ref x); replace(ref x); return (); }; let examine =", "one replacement"),
    )
    return _scoped_controls(compiled, source, controls, replay_rocq=replay_rocq)


def _scoped_controls(
    compiled: parser.Build, source: bytes, controls: tuple[tuple[str, bytes, bytes, str], ...], *, replay_rocq: bool,
) -> dict[str, object]:
    receipt = borrow_cell.check_source(compiled, source, capacity=2, replay_rocq=replay_rocq)
    negatives: list[dict[str, object]] = []
    for name, old, new, reason in controls:
        changed = source.replace(old, new, 1)
        if changed == source:
            raise ValueError(f"missing source control for {name}")
        try:
            borrow_cell.check_source(compiled, changed, capacity=2, replay_rocq=False)
        except HoldFastError as error:
            if error.kind != "type" or reason not in error.message:
                raise ValueError(f"wrong refusal for {name}: {error}") from error
            negatives.append({
                "name": name,
                "source_sha256": sha256_bytes(changed),
                "line": error.line,
                "column": error.column,
                "message": error.message,
            })
        else:
            raise ValueError(f"{name} unexpectedly passed scoped borrow checking")
    return {**receipt, "negatives": negatives}


def qualify_q25bl_cell_protocols(
    root: Path,
    *,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Qualify Q25bl source-bound cell protocols and snapshot invalidation."""
    portable = check_q25bl_protocol_suite()
    source_negatives: list[dict[str, object]] = []
    control_receipt: dict[str, object] | None = None

    with parser.cached_build(root) as compiled:
        scoped_borrow = _qualify_scoped_borrow(
            compiled, (root / "tools/tests/fixtures/borrow_cell.hf").read_bytes(), replay_rocq=replay_rocq,
        )
        scoped_records = _qualify_nested_borrow(
            compiled, (root / "tools/tests/fixtures/borrow_cell_nested.hf").read_bytes(), replay_rocq=replay_rocq,
        )
        scoped_captures = _qualify_cell_captures(
            compiled, (root / "tools/tests/fixtures/borrow_cell_captures.hf").read_bytes(), replay_rocq=replay_rocq,
        )
        scoped_task = _qualify_cell_task(
            compiled, (root / "tools/tests/fixtures/borrow_cell_task.hf").read_bytes(), replay_rocq=replay_rocq,
        )
        pos_parsed = parser.parse_source(compiled, _Q25BL_POSITIVE_SOURCE, surface=True)
        pos_checked = elaborate.elaborate(_Q25BL_POSITIVE_SOURCE, pos_parsed)
        solver_ledger.check_kernel_profile(pos_checked.gallina)
        if pos_ledger := solver_ledger.ledger(pos_checked.gallina):
            raise ValueError(f"Q25bl positive module relies on solver axioms: {pos_ledger}")

        if replay_rocq:
            _replay_q25bl_source_observations(pos_checked)
            control_source = _Q25BL_POSITIVE_SOURCE.replace(b"b.First = 9u8;", b"b.First = 8u8;", 1)
            control_parsed = parser.parse_source(compiled, control_source, surface=True)
            control = elaborate.elaborate(control_source, control_parsed)
            _replay_q25bl_source_observations(control, changed_snapshot=True)
            control_receipt = {
                "source_sha256": control.source_sha256,
                "refused_theorem": "q25bl_snapshot_observations",
                "checked_theorem": "q25bl_changed_snapshot_observations",
            }

        for name, bad_src, expected_kind, expected_substr in _Q25BL_NEGATIVE_SOURCES:
            bad_parsed = parser.parse_source(compiled, bad_src, surface=True)
            try:
                elaborate.elaborate(bad_src, bad_parsed)
            except HoldFastError as err:
                if err.kind != expected_kind or expected_substr not in err.message:
                    raise ValueError(
                        f"Q25bl source negative {name}: expected {expected_kind!r} containing "
                        f"{expected_substr!r}, got {err.kind!r}: {err.message!r}"
                    ) from err
                source_negatives.append({
                    "name": name,
                    "kind": err.kind,
                    "line": err.line,
                    "column": err.column,
                    "message": err.message,
                })
            else:
                raise AssertionError(f"Q25bl source negative {name} unexpectedly passed elaboration")

    return {
        "item": "Q25bl",
        "accepted": True,
        "source_positive_module": pos_checked.module,
        "source_positive_sha256": sha256_bytes(_Q25BL_POSITIVE_SOURCE),
        "source_negatives": source_negatives,
        "protocol_suite": portable,
        "scoped_borrow": scoped_borrow,
        "scoped_records": scoped_records,
        "scoped_captures": scoped_captures,
        "scoped_task": scoped_task,
        "rocq_source_replayed": replay_rocq,
        "source_observations": list(_Q25BL_OBSERVATION_THEOREMS) if replay_rocq else [],
        "source_observation_control": control_receipt,
    }


def qualify_extension_clients(
    root: Path,
    *,
    ccomp_path: Path | None = None,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Qualify Q25bg, Q25bi, and Q25bl extension clients against Rocq, C11, and CompCert."""
    ext_text = EXTENSION_CLIENTS_V.read_text(encoding="utf-8")
    if "graded_cbv_span_carrier" in ext_text:
        raise ValueError("extension_clients.v must not import graded_cbv_span_carrier")
    solver_ledger.check_kernel_profile(ext_text)
    if ledger := solver_ledger.ledger(ext_text):
        raise ValueError(f"extension_clients.v must declare zero axioms, found {ledger}")

    axioms: list[str] = []
    rocq_verified = False
    if replay_rocq:
        reported, _, _ = rocq_cache.verify_gallina_units(
            [
                ("handler_async_laws.v", HANDLER_ASYNC_LAWS_V.read_bytes()),
                ("mutation_cell_laws.v", MUTATION_CELL_LAWS_V.read_bytes()),
                ("extension_clients.v", ext_text.encode("utf-8")),
            ],
            audit_imports=("extension_clients",),
            theorem_refs=[f"ExtensionClients.{name}" for name in EXTENSION_CLIENT_THEOREMS],
            module_name="ExtensionClients",
            audit_filename="AuditExtensionClients.v",
            prefix="holdfast-extension-clients-",
        )
        axioms = list(reported)
        if axioms:
            raise ValueError(f"rocqchk reported unexpected axioms in ExtensionClients: {axioms}")
        rocq_verified = True

    q25bg = qualify_q25bg_handler_embedding(replay_rocq=replay_rocq)
    q25bi = qualify_q25bi_mut_client(ccomp_path=ccomp_path, replay_rocq=replay_rocq)
    q25bl = qualify_q25bl_cell_protocols(root, replay_rocq=replay_rocq)

    accepted = bool(
        q25bg.get("accepted")
        and q25bi.get("accepted")
        and q25bl.get("accepted")
        and not axioms
    )
    return {
        "schema": 1,
        "items": ["Q25bg", "Q25bi", "Q25bl"],
        "accepted": accepted,
        "rocq_verified": rocq_verified,
        "axioms": axioms,
        "theorems": list(EXTENSION_CLIENT_THEOREMS),
        "q25bg_handler_embedding": q25bg,
        "q25bi_mut_client": q25bi,
        "q25bl_cell_frontend": q25bl,
        "pending_external_producers": dict(PENDING_EXTERNAL_PRODUCERS),
    }


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entrypoint to run local Q25bg/Q25bi/Q25bl extension-client qualification."""
    parser_cli = argparse.ArgumentParser(description="Qualify HoldFast Q25bg/Q25bi/Q25bl extension clients.")
    parser_cli.add_argument("--ccomp", type=Path, default=None, help="Optional FreeHold ccomp path.")
    parser_cli.add_argument("--no-rocq", dest="replay_rocq", action="store_false", help="Skip Rocq kernel replay.")
    parsed = parser_cli.parse_args(list(argv) if argv is not None else None)
    root = Path(__file__).resolve().parents[2]
    report = qualify_extension_clients(root, ccomp_path=parsed.ccomp, replay_rocq=parsed.replay_rocq)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if cast("bool", report["accepted"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())
