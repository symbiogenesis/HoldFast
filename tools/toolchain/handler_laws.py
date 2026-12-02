# SPDX-License-Identifier: Apache-2.0
"""Check handler capture, resumption, suspension and cancellation (Q25bf).
Emit [Gallina replay](../rocq/handler_async_laws.v) for the
[handler contract](../../docs/extensions/handlers-async.md#proof-and-admission-obligations).
"""

from __future__ import annotations

import argparse
import json
import sys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Literal

type ResKind = Literal[
    "shared_cap",
    "pinned_loan",
    "owned_packet",
    "unique_token",
    "mandatory_verdict",
]
type CommitPhase = Literal["pre_commit", "committed", "terminal"]
type CancelReply = Literal["cancel_cancelled", "too_late", "not_live"]
type OutcomeKind = Literal["ok", "completed_err", "cancelled", "failed"]


@dataclass(frozen=True)
class HandlerFrameSpec:
    """One preassigned lexical handler frame in a stack."""

    cap_id: int
    slot_id: int
    incarnation: int
    effect_param: int | None = None


@dataclass(frozen=True)
class LexicalOpSpec:
    """One lexical capability operation, spawn capture, or clause argument check."""

    kind: Literal["perform", "spawn_capture", "clause_arg"]
    label: str
    target_cap: int = 0
    in_scope_caps: tuple[int, ...] = ()
    captured_caps: tuple[int, ...] = ()
    handler_cap: int | None = None
    via_effect_param: bool = False


@dataclass(frozen=True)
class ResourceSpec:
    """One linear/shared resource item tracked in Delta."""

    kind: ResKind
    res_id: int
    must_erase: bool = False


@dataclass(frozen=True)
class ContEventSpec:
    """One continuation capture, loan-end, resume, dispose, or Dup event."""

    kind: Literal["capture", "end_arg_loans", "resume", "dispose", "dup"]
    cont_id: str
    resources: tuple[ResourceSpec, ...] = ()
    inv_slot: int = 0
    inv_incarnation: int = 0
    arg_loans_active: bool = False
    erased_packet_ids: tuple[int, ...] = ()
    eliminated_verdict_ids: tuple[int, ...] = ()
    closed_loan_ids: tuple[int, ...] = ()


@dataclass(frozen=True)
class SlotEventSpec:
    """One preassigned frame-slot allocation, release, observation, or stale reuse."""

    kind: Literal["alloc", "release", "observe", "reuse_stale"]
    dormant_id: int = 0
    incarnation: int = 0
    expect_exhausted: bool = False


@dataclass(frozen=True)
class ScopeEventSpec:
    """One structured scope, async task, direct await, or cancellation event."""

    kind: Literal[
        "spawn",
        "direct_await",
        "commit",
        "reset_commit",
        "cancel_request",
        "clear_cancel_latch",
        "complete",
        "enter_cleanup",
    ]
    task_id: str
    body_events: int = 0
    cleanup_events: int = 0
    ready: bool = False
    skipped_checkpoint: bool = False
    outcome: OutcomeKind = "ok"
    promote_err_to_failed: bool = False


@dataclass(frozen=True)
class BoundSpec:
    """Exact terminal bound components from handlers-async."""

    b_deliver: int = 0
    b_checkpoint: int = 0
    b_children_terminal: tuple[int, ...] = ()
    b_collect: int = 0
    b_cleanup: int = 0
    b_quiesce: int = 0
    b_publish: int = 0
    b_normal_remaining: int = 0
    b_unstarted_suffix: int = 0
    b_normal_from_start: int = 0
    b_terminal_declared: int = 0


@dataclass(frozen=True)
class HandlerAsyncSpec:
    """Complete handler + structured async trace and bound specification."""

    name: str
    handler_stack: tuple[HandlerFrameSpec, ...] = ()
    lexical_ops: tuple[LexicalOpSpec, ...] = ()
    cont_events: tuple[ContEventSpec, ...] = ()
    slot_id: int = 0
    slot_max_incarnation: int = 3
    slot_events: tuple[SlotEventSpec, ...] = ()
    scope_events: tuple[ScopeEventSpec, ...] = ()
    bounds: BoundSpec = field(default_factory=BoundSpec)


@dataclass(frozen=True)
class ComputedBounds:
    """Computed exact terminal bound values."""

    b_decide: int
    b_tail: int
    b_cancel_suffix: int
    b_commit_suffix: int
    b_cancel_request: int
    b_terminal_min: int


@dataclass(frozen=True)
class HandlerAsyncVerdict:
    """Verification verdict with computed bounds, cancel replies, and Gallina module."""

    name: str
    accepted: bool
    computed_bounds: ComputedBounds
    cancel_replies: tuple[tuple[str, CancelReply], ...]
    incarnation_exhausted_count: int
    unstarted_cancelled_tasks: tuple[str, ...]
    sibling_latch_triggered: bool
    emitted_gallina: str
    errors: tuple[str, ...]

    def as_dict(self) -> dict[str, object]:
        return {
            "name": self.name,
            "accepted": self.accepted,
            "computed_bounds": {
                "b_decide": self.computed_bounds.b_decide,
                "b_tail": self.computed_bounds.b_tail,
                "b_cancel_suffix": self.computed_bounds.b_cancel_suffix,
                "b_commit_suffix": self.computed_bounds.b_commit_suffix,
                "b_cancel_request": self.computed_bounds.b_cancel_request,
                "b_terminal_min": self.computed_bounds.b_terminal_min,
            },
            "cancel_replies": [[task_id, reply] for task_id, reply in self.cancel_replies],
            "incarnation_exhausted_count": self.incarnation_exhausted_count,
            "unstarted_cancelled_tasks": list(self.unstarted_cancelled_tasks),
            "sibling_latch_triggered": self.sibling_latch_triggered,
            "errors": list(self.errors),
        }


@dataclass
class _RuntimeCont:
    consumed: bool
    resources: tuple[ResourceSpec, ...]
    inv_slot: int
    inv_incarnation: int
    arg_loans_active: bool


@dataclass
class _RuntimeTask:
    live: bool
    started: bool
    phase: CommitPhase
    cancel_latched: bool
    body_events: int
    cleanup_events: int
    outcome: OutcomeKind | None


def compute_bounds(spec: BoundSpec) -> ComputedBounds:
    """Compute exact terminal bound equations."""
    b_decide = spec.b_deliver + spec.b_checkpoint
    b_tail = (
        sum(spec.b_children_terminal)
        + spec.b_collect
        + spec.b_cleanup
        + spec.b_quiesce
        + spec.b_publish
    )
    b_cancel_suffix = b_tail
    b_commit_suffix = spec.b_normal_remaining + b_tail
    b_cancel_request = b_decide + max(b_cancel_suffix, b_commit_suffix, spec.b_unstarted_suffix)
    b_terminal_min = max(spec.b_normal_from_start, b_cancel_request)
    return ComputedBounds(
        b_decide=b_decide,
        b_tail=b_tail,
        b_cancel_suffix=b_cancel_suffix,
        b_commit_suffix=b_commit_suffix,
        b_cancel_request=b_cancel_request,
        b_terminal_min=b_terminal_min,
    )


def _sanitize_gallina_identifier(raw: str) -> str:
    cleaned = "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in raw)
    if not cleaned or cleaned[0].isdigit():
        return f"Spec_{cleaned}"
    return cleaned


def _parse_int(val: object, default: int = 0) -> int:
    if isinstance(val, bool):
        return int(val)
    if isinstance(val, int):
        return val
    if isinstance(val, str):
        return int(val)
    return default


def _parse_int_tuple(val: object) -> tuple[int, ...]:
    if not isinstance(val, list):
        return ()
    return tuple(_parse_int(item) for item in val)


def _parse_resource(raw: object) -> ResourceSpec:
    if not isinstance(raw, Mapping):
        raise TypeError("resource entry must be a JSON object")
    kind_raw = str(raw.get("kind", "shared_cap"))
    if kind_raw not in (
        "shared_cap",
        "pinned_loan",
        "owned_packet",
        "unique_token",
        "mandatory_verdict",
    ):
        raise ValueError(f"unsupported resource kind: {kind_raw!r}")
    kind: ResKind = kind_raw
    return ResourceSpec(
        kind=kind,
        res_id=_parse_int(raw.get("res_id", 0)),
        must_erase=bool(raw.get("must_erase", False)),
    )


def spec_from_mapping(raw: Mapping[str, object]) -> HandlerAsyncSpec:
    """Parse a JSON mapping into a `HandlerAsyncSpec`."""
    name = str(raw.get("name", "JsonSpec"))

    stack_list: list[HandlerFrameSpec] = []
    raw_stack = raw.get("handler_stack")
    if isinstance(raw_stack, list):
        for item in raw_stack:
            if not isinstance(item, Mapping):
                raise TypeError("handler_stack entries must be JSON objects")
            ep_raw = item.get("effect_param")
            ep = _parse_int(ep_raw) if ep_raw is not None else None
            stack_list.append(
                HandlerFrameSpec(
                    cap_id=_parse_int(item.get("cap_id", 0)),
                    slot_id=_parse_int(item.get("slot_id", 0)),
                    incarnation=_parse_int(item.get("incarnation", 0)),
                    effect_param=ep,
                )
            )

    lex_list: list[LexicalOpSpec] = []
    raw_lex = raw.get("lexical_ops")
    if isinstance(raw_lex, list):
        for item in raw_lex:
            if not isinstance(item, Mapping):
                raise TypeError("lexical_ops entries must be JSON objects")
            kind_raw = str(item.get("kind", "perform"))
            if kind_raw not in ("perform", "spawn_capture", "clause_arg"):
                raise ValueError(f"unsupported lexical op kind: {kind_raw!r}")
            hc_raw = item.get("handler_cap")
            lex_list.append(
                LexicalOpSpec(
                    kind=kind_raw,
                    label=str(item.get("label", "lex_op")),
                    target_cap=_parse_int(item.get("target_cap", 0)),
                    in_scope_caps=_parse_int_tuple(item.get("in_scope_caps")),
                    captured_caps=_parse_int_tuple(item.get("captured_caps")),
                    handler_cap=_parse_int(hc_raw) if hc_raw is not None else None,
                    via_effect_param=bool(item.get("via_effect_param", False)),
                )
            )

    cont_list: list[ContEventSpec] = []
    raw_cont = raw.get("cont_events")
    if isinstance(raw_cont, list):
        for item in raw_cont:
            if not isinstance(item, Mapping):
                raise TypeError("cont_events entries must be JSON objects")
            kind_raw = str(item.get("kind", "capture"))
            if kind_raw not in ("capture", "end_arg_loans", "resume", "dispose", "dup"):
                raise ValueError(f"unsupported cont event kind: {kind_raw!r}")
            raw_res = item.get("resources")
            resources = tuple(_parse_resource(r) for r in raw_res) if isinstance(raw_res, list) else ()
            cont_list.append(
                ContEventSpec(
                    kind=kind_raw,
                    cont_id=str(item.get("cont_id", "k")),
                    resources=resources,
                    inv_slot=_parse_int(item.get("inv_slot", 0)),
                    inv_incarnation=_parse_int(item.get("inv_incarnation", 0)),
                    arg_loans_active=bool(item.get("arg_loans_active", False)),
                    erased_packet_ids=_parse_int_tuple(item.get("erased_packet_ids")),
                    eliminated_verdict_ids=_parse_int_tuple(item.get("eliminated_verdict_ids")),
                    closed_loan_ids=_parse_int_tuple(item.get("closed_loan_ids")),
                )
            )

    slot_list: list[SlotEventSpec] = []
    raw_slot = raw.get("slot_events")
    if isinstance(raw_slot, list):
        for item in raw_slot:
            if not isinstance(item, Mapping):
                raise TypeError("slot_events entries must be JSON objects")
            kind_raw = str(item.get("kind", "alloc"))
            if kind_raw not in ("alloc", "release", "observe", "reuse_stale"):
                raise ValueError(f"unsupported slot event kind: {kind_raw!r}")
            slot_list.append(
                SlotEventSpec(
                    kind=kind_raw,
                    dormant_id=_parse_int(item.get("dormant_id", 0)),
                    incarnation=_parse_int(item.get("incarnation", 0)),
                    expect_exhausted=bool(item.get("expect_exhausted", False)),
                )
            )

    scope_list: list[ScopeEventSpec] = []
    raw_scope = raw.get("scope_events")
    if isinstance(raw_scope, list):
        for item in raw_scope:
            if not isinstance(item, Mapping):
                raise TypeError("scope_events entries must be JSON objects")
            kind_raw = str(item.get("kind", "spawn"))
            if kind_raw not in (
                "spawn",
                "direct_await",
                "commit",
                "reset_commit",
                "cancel_request",
                "clear_cancel_latch",
                "complete",
                "enter_cleanup",
            ):
                raise ValueError(f"unsupported scope event kind: {kind_raw!r}")
            out_raw = str(item.get("outcome", "ok"))
            if out_raw not in ("ok", "completed_err", "cancelled", "failed"):
                raise ValueError(f"unsupported outcome kind: {out_raw!r}")
            scope_list.append(
                ScopeEventSpec(
                    kind=kind_raw,
                    task_id=str(item.get("task_id", "task")),
                    body_events=_parse_int(item.get("body_events", 0)),
                    cleanup_events=_parse_int(item.get("cleanup_events", 0)),
                    ready=bool(item.get("ready", False)),
                    skipped_checkpoint=bool(item.get("skipped_checkpoint", False)),
                    outcome=out_raw,
                    promote_err_to_failed=bool(item.get("promote_err_to_failed", False)),
                )
            )

    raw_bounds = raw.get("bounds")
    if isinstance(raw_bounds, Mapping):
        bounds = BoundSpec(
            b_deliver=_parse_int(raw_bounds.get("b_deliver", 0)),
            b_checkpoint=_parse_int(raw_bounds.get("b_checkpoint", 0)),
            b_children_terminal=_parse_int_tuple(raw_bounds.get("b_children_terminal")),
            b_collect=_parse_int(raw_bounds.get("b_collect", 0)),
            b_cleanup=_parse_int(raw_bounds.get("b_cleanup", 0)),
            b_quiesce=_parse_int(raw_bounds.get("b_quiesce", 0)),
            b_publish=_parse_int(raw_bounds.get("b_publish", 0)),
            b_normal_remaining=_parse_int(raw_bounds.get("b_normal_remaining", 0)),
            b_unstarted_suffix=_parse_int(raw_bounds.get("b_unstarted_suffix", 0)),
            b_normal_from_start=_parse_int(raw_bounds.get("b_normal_from_start", 0)),
            b_terminal_declared=_parse_int(raw_bounds.get("b_terminal_declared", 0)),
        )
    else:
        bounds = BoundSpec()

    return HandlerAsyncSpec(
        name=name,
        handler_stack=tuple(stack_list),
        lexical_ops=tuple(lex_list),
        cont_events=tuple(cont_list),
        slot_id=_parse_int(raw.get("slot_id", 0)),
        slot_max_incarnation=_parse_int(raw.get("slot_max_incarnation", 3)),
        slot_events=tuple(slot_list),
        scope_events=tuple(scope_list),
        bounds=bounds,
    )


class HandlerAsyncChecker:
    """Verifies handler capture/resumption, slot incarnation, scope cancellation, and bounds."""

    def load_spec(self, path: Path | str) -> HandlerAsyncSpec:
        """Load and parse a JSON specification file."""
        raw = json.loads(Path(path).read_text(encoding="utf-8"))
        if not isinstance(raw, Mapping):
            raise TypeError("handler/async spec JSON root must be an object")
        return spec_from_mapping(raw)

    def run_spec(self, spec: HandlerAsyncSpec | Mapping[str, object]) -> HandlerAsyncVerdict:
        """Verify a parsed or mapping handler/async specification and emit Gallina evidence."""
        parsed = spec if isinstance(spec, HandlerAsyncSpec) else spec_from_mapping(spec)
        errors: list[str] = []

        self._check_lexical(parsed, errors)
        self._check_continuations(parsed, errors)
        exhausted_count = self._check_slots(parsed, errors)
        cancel_replies, unstarted_cancelled, sibling_latch = self._check_scope(parsed, errors)
        computed = self._check_bounds(parsed, errors)

        if errors:
            return HandlerAsyncVerdict(
                name=parsed.name,
                accepted=False,
                computed_bounds=computed,
                cancel_replies=tuple(cancel_replies),
                incarnation_exhausted_count=exhausted_count,
                unstarted_cancelled_tasks=tuple(unstarted_cancelled),
                sibling_latch_triggered=sibling_latch,
                emitted_gallina="",
                errors=tuple(errors),
            )

        gallina = self._emit_gallina(
            parsed,
            computed=computed,
            cancel_replies=tuple(cancel_replies),
            exhausted_count=exhausted_count,
            unstarted_cancelled=tuple(unstarted_cancelled),
        )
        return HandlerAsyncVerdict(
            name=parsed.name,
            accepted=True,
            computed_bounds=computed,
            cancel_replies=tuple(cancel_replies),
            incarnation_exhausted_count=exhausted_count,
            unstarted_cancelled_tasks=tuple(unstarted_cancelled),
            sibling_latch_triggered=sibling_latch,
            emitted_gallina=gallina,
            errors=(),
        )

    def _check_lexical(self, spec: HandlerAsyncSpec, errors: list[str]) -> None:
        stack_caps = [frame.cap_id for frame in spec.handler_stack]
        for op in spec.lexical_ops:
            if op.kind == "perform":
                if op.target_cap not in op.in_scope_caps:
                    errors.append(
                        f"{op.label}: lexical-scope violation: handler capability {op.target_cap} "
                        f"escaped lexical scope {list(op.in_scope_caps)}"
                    )
                    continue
                if op.target_cap not in stack_caps:
                    errors.append(
                        f"{op.label}: unresolved handler capability {op.target_cap} on lexical stack"
                    )
                    continue
                if op.via_effect_param:
                    for frame in spec.handler_stack:
                        if frame.cap_id == op.target_cap:
                            if frame.effect_param == op.target_cap:
                                errors.append(
                                    f"{op.label}: effect-polymorphic handler at slot {frame.slot_id} "
                                    f"attempted to intercept parameter capability {op.target_cap}"
                                )
                            break
            elif op.kind == "spawn_capture":
                if op.captured_caps:
                    errors.append(
                        f"{op.label}: lexical-scope violation: spawned dormant value cannot "
                        f"capture outer handler capabilities {list(op.captured_caps)}"
                    )
            # op.kind == "clause_arg"
            elif op.handler_cap is not None and op.handler_cap in op.captured_caps:
                errors.append(
                    f"{op.label}: lexical-scope violation: operation argument cannot retain "
                    f"body-bound handler capability {op.handler_cap}"
                )

    def _check_continuations(self, spec: HandlerAsyncSpec, errors: list[str]) -> None:
        conts: dict[str, _RuntimeCont] = {}
        seen_exclusive_ids: set[int] = set()

        for ev in spec.cont_events:
            if ev.kind == "capture":
                if ev.cont_id in conts:
                    errors.append(f"{ev.cont_id}: duplicate continuation capture identifier")
                    continue
                for res in ev.resources:
                    if res.kind != "shared_cap":
                        if res.res_id in seen_exclusive_ids:
                            errors.append(
                                f"{ev.cont_id}: separation violation: duplicate exclusive resource id {res.res_id}"
                            )
                        seen_exclusive_ids.add(res.res_id)
                conts[ev.cont_id] = _RuntimeCont(
                    consumed=False,
                    resources=ev.resources,
                    inv_slot=ev.inv_slot,
                    inv_incarnation=ev.inv_incarnation,
                    arg_loans_active=ev.arg_loans_active,
                )
            elif ev.kind == "end_arg_loans":
                rt = conts.get(ev.cont_id)
                if rt is None:
                    errors.append(f"{ev.cont_id}: unknown continuation for end_arg_loans")
                    continue
                rt.arg_loans_active = False
            elif ev.kind == "resume":
                rt = conts.get(ev.cont_id)
                if rt is None:
                    errors.append(f"{ev.cont_id}: unknown continuation for resume")
                    continue
                if rt.consumed:
                    errors.append(
                        f"{ev.cont_id}: one-shot violation: double resume of already consumed continuation"
                    )
                    continue
                if rt.arg_loans_active:
                    errors.append(
                        f"{ev.cont_id}: argument-loan violation: cannot resume while clause arg loan is active"
                    )
                    continue
                rt.consumed = True
            elif ev.kind == "dispose":
                rt = conts.get(ev.cont_id)
                if rt is None:
                    errors.append(f"{ev.cont_id}: unknown continuation for dispose")
                    continue
                if rt.consumed:
                    errors.append(
                        f"{ev.cont_id}: one-shot violation: cannot dispose already consumed continuation"
                    )
                    continue
                if rt.arg_loans_active:
                    errors.append(
                        f"{ev.cont_id}: argument-loan violation: cannot dispose while clause arg loan is active"
                    )
                    continue
                missing_erase = [
                    res.res_id
                    for res in rt.resources
                    if res.kind == "owned_packet" and res.must_erase and res.res_id not in ev.erased_packet_ids
                ]
                if missing_erase:
                    errors.append(
                        f"{ev.cont_id}: Dispose erasure obligation failed for packet(s) {missing_erase}"
                    )
                missing_verdicts = [
                    res.res_id
                    for res in rt.resources
                    if res.kind == "mandatory_verdict" and res.res_id not in ev.eliminated_verdict_ids
                ]
                if missing_verdicts:
                    errors.append(
                        f"{ev.cont_id}: Dispose mandatory-verdict elimination failed for verdict(s) {missing_verdicts}"
                    )
                missing_loans = [
                    res.res_id
                    for res in rt.resources
                    if res.kind == "pinned_loan" and res.res_id not in ev.closed_loan_ids
                ]
                if missing_loans:
                    errors.append(
                        f"{ev.cont_id}: Dispose loan-closure failed for pinned loan(s) {missing_loans}"
                    )
                rt.consumed = True
            else:
                # ev.kind == "dup"
                rt = conts.get(ev.cont_id)
                all_res = list(ev.resources)
                if rt is not None:
                    all_res.extend(rt.resources)
                non_dup = [res for res in all_res if res.kind != "shared_cap"]
                if non_dup:
                    kinds = [f"{r.kind}({r.res_id})" for r in non_dup]
                    errors.append(
                        f"{ev.cont_id}: Dup violation: cannot clone non-duplicable resource(s) {kinds}"
                    )

    def _check_slots(self, spec: HandlerAsyncSpec, errors: list[str]) -> int:
        if spec.slot_max_incarnation < 0:
            errors.append("slot_max_incarnation must be nonnegative")
            return 0
        next_inc = 0
        cur_inc: int | None = None
        active = False
        exhausted_count = 0

        for idx, ev in enumerate(spec.slot_events):
            if ev.kind == "alloc":
                if active:
                    errors.append(
                        f"slot_event[{idx}]: CapacityExhausted on slot {spec.slot_id} while active"
                    )
                    continue
                if next_inc > spec.slot_max_incarnation:
                    exhausted_count += 1
                    if not ev.expect_exhausted:
                        errors.append(
                            f"slot_event[{idx}]: IncarnationExhausted on slot {spec.slot_id} "
                            f"(next={next_inc} > max={spec.slot_max_incarnation}); dormant {ev.dormant_id} unchanged"
                        )
                    continue
                if ev.expect_exhausted:
                    errors.append(
                        f"slot_event[{idx}]: expected IncarnationExhausted but slot {spec.slot_id} "
                        f"still had incarnation {next_inc}"
                    )
                    continue
                cur_inc = next_inc
                next_inc += 1
                active = True
            elif ev.kind == "release":
                if not active:
                    errors.append(f"slot_event[{idx}]: release on inactive slot {spec.slot_id}")
                    continue
                active = False
                cur_inc = None
            elif ev.kind == "observe":
                # Observing with a stale incarnation yields not_live (no mutation/leak)
                _ = active and cur_inc == ev.incarnation
            # ev.kind == "reuse_stale"
            elif not active or cur_inc != ev.incarnation:
                errors.append(
                    f"slot_event[{idx}]: stale-incarnation reuse rejected "
                    f"(handle inc={ev.incarnation}, live={cur_inc}, active={active})"
                )
        return exhausted_count

    def _check_scope(
        self,
        spec: HandlerAsyncSpec,
        errors: list[str],
    ) -> tuple[list[tuple[str, CancelReply]], list[str], bool]:
        cancel_latched = False
        in_cleanup = False
        sibling_latch = False
        tasks: dict[str, _RuntimeTask] = {}
        replies: list[tuple[str, CancelReply]] = []
        unstarted_cancelled: list[str] = []

        for ev in spec.scope_events:
            if ev.kind == "enter_cleanup":
                in_cleanup = True
            elif ev.kind == "clear_cancel_latch":
                if cancel_latched:
                    errors.append(
                        f"{ev.task_id}: sticky cancellation invariant violated: cannot clear latched cancel bit"
                    )
            elif ev.kind == "spawn":
                if in_cleanup:
                    errors.append(
                        f"{ev.task_id}: cleanup-only graph violation: cannot spawn child inside cleanup"
                    )
                    continue
                if ev.task_id in tasks:
                    errors.append(f"{ev.task_id}: duplicate task registration")
                    continue
                if cancel_latched:
                    if ev.body_events > 0 or ev.outcome == "ok":
                        errors.append(
                            f"{ev.task_id}: spawn-after-latch violation: marked child must take "
                            f"UnstartedCancelled path with 0 body events (got body_events={ev.body_events}, outcome={ev.outcome})"
                        )
                        continue
                    tasks[ev.task_id] = _RuntimeTask(
                        live=False,
                        started=False,
                        phase="terminal",
                        cancel_latched=True,
                        body_events=0,
                        cleanup_events=ev.cleanup_events,
                        outcome="cancelled",
                    )
                    unstarted_cancelled.append(ev.task_id)
                else:
                    tasks[ev.task_id] = _RuntimeTask(
                        live=True,
                        started=ev.body_events > 0,
                        phase="pre_commit",
                        cancel_latched=False,
                        body_events=ev.body_events,
                        cleanup_events=ev.cleanup_events,
                        outcome=None,
                    )
            elif ev.kind == "direct_await":
                if ev.skipped_checkpoint and cancel_latched:
                    errors.append(
                        f"{ev.task_id}: ready-await checkpoint violation: cannot skip checkpoint when cancel bit is latched"
                    )
                    continue
                if cancel_latched and ev.body_events > 0:
                    errors.append(
                        f"{ev.task_id}: ready-await cancellation violation: latched cancel must dispose helper with 0 body events"
                    )
            elif ev.kind == "commit":
                task = tasks.get(ev.task_id)
                if task is None:
                    errors.append(f"{ev.task_id}: unknown task for commit")
                    continue
                if task.phase != "pre_commit":
                    errors.append(
                        f"{ev.task_id}: cannot commit task in phase {task.phase!r}"
                    )
                    continue
                if task.cancel_latched:
                    errors.append(
                        f"{ev.task_id}: cannot linearize commit after pre-commit cancellation was observed"
                    )
                    continue
                task.phase = "committed"
                task.started = True
            elif ev.kind == "reset_commit":
                task = tasks.get(ev.task_id)
                if task is None:
                    errors.append(f"{ev.task_id}: unknown task for reset_commit")
                    continue
                if task.phase == "committed":
                    errors.append(
                        f"{ev.task_id}: commit-phase violation: cannot reset linearized commit back to pre_commit"
                    )
            elif ev.kind == "cancel_request":
                cancel_latched = True
                task = tasks.get(ev.task_id)
                if task is None or not task.live or task.phase == "terminal":
                    replies.append((ev.task_id, "not_live"))
                    continue
                if task.phase == "committed":
                    task.cancel_latched = True
                    replies.append((ev.task_id, "too_late"))
                    continue
                task.cancel_latched = True
                replies.append((ev.task_id, "cancel_cancelled"))
            else:
                # ev.kind == "complete"
                task = tasks.get(ev.task_id)
                if task is None:
                    errors.append(f"{ev.task_id}: unknown task for completion")
                    continue
                if ev.outcome == "completed_err" and ev.promote_err_to_failed:
                    errors.append(
                        f"{ev.task_id}: scope-policy violation: Completed(Err) is ordinary completion "
                        f"and must not be implicitly promoted to Failed"
                    )
                    continue
                if task.phase == "committed" and ev.outcome == "cancelled":
                    errors.append(
                        f"{ev.task_id}: committed task must finish committed protocol, not roll back to cancelled"
                    )
                    continue
                task.live = False
                task.phase = "terminal"
                task.outcome = ev.outcome
                if ev.outcome == "failed":
                    cancel_latched = True
                    sibling_latch = True
                    for sib_id, sib in tasks.items():
                        if sib_id != ev.task_id and sib.live:
                            sib.cancel_latched = True
        return replies, unstarted_cancelled, sibling_latch

    def _check_bounds(self, spec: HandlerAsyncSpec, errors: list[str]) -> ComputedBounds:
        b = spec.bounds
        values = (
            b.b_deliver,
            b.b_checkpoint,
            *b.b_children_terminal,
            b.b_collect,
            b.b_cleanup,
            b.b_quiesce,
            b.b_publish,
            b.b_normal_remaining,
            b.b_unstarted_suffix,
            b.b_normal_from_start,
            b.b_terminal_declared,
        )
        if any(v < 0 for v in values):
            errors.append("all terminal bound components must be nonnegative")
        computed = compute_bounds(b)
        if b.b_terminal_declared < computed.b_terminal_min:
            errors.append(
                f"{spec.name}: declared B_terminal ({b.b_terminal_declared}) is below required "
                f"minimum ({computed.b_terminal_min})"
            )
        return computed

    def _emit_gallina(
        self,
        spec: HandlerAsyncSpec,
        *,
        computed: ComputedBounds,
        cancel_replies: tuple[tuple[str, CancelReply], ...],
        exhausted_count: int,
        unstarted_cancelled: tuple[str, ...],
    ) -> str:
        mod_name = f"HandlerAsyncSpec_{_sanitize_gallina_identifier(spec.name)}"
        b = spec.bounds
        children_lit = "; ".join(str(x) for x in b.b_children_terminal)
        stack_items = [
            f"(HandlerAsyncLaws.mkHandlerFrame {f.cap_id} {f.slot_id} {f.incarnation} "
            f"{'None' if f.effect_param is None else f'(Some {f.effect_param})'})"
            for f in spec.handler_stack
        ]
        stack_lit = "; ".join(stack_items)

        res_items: list[str] = []
        for ev in spec.cont_events:
            for r in ev.resources:
                if r.kind == "shared_cap":
                    res_items.append(f"(HandlerAsyncLaws.RKSharedCap {r.res_id})")
                elif r.kind == "pinned_loan":
                    res_items.append(f"(HandlerAsyncLaws.RKPinnedLoan {r.res_id})")
                elif r.kind == "owned_packet":
                    erase_str = "true" if r.must_erase else "false"
                    res_items.append(f"(HandlerAsyncLaws.RKOwnedPacket {r.res_id} {erase_str})")
                elif r.kind == "unique_token":
                    res_items.append(f"(HandlerAsyncLaws.RKUniqueToken {r.res_id})")
                else:
                    res_items.append(f"(HandlerAsyncLaws.RKMandatoryVerdict {r.res_id})")
        res_lit = "; ".join(res_items)

        extra_theorems: list[str] = []

        # Emit continuation linearity / disposal theorem if present
        first_cont_cap = next((ev for ev in spec.cont_events if ev.kind == "capture"), None)
        first_cont_act = next(
            (ev for ev in spec.cont_events if ev.kind in ("resume", "dispose")),
            None,
        )
        if first_cont_cap is not None and first_cont_act is not None:
            cap_res_lit = "; ".join(
                self._render_resource(r) for r in first_cont_cap.resources
            )
            inv_lit = f"(HandlerAsyncLaws.mkHandle {first_cont_cap.inv_slot} {first_cont_cap.inv_incarnation})"
            if first_cont_act.kind == "resume":
                reply_lit = "; ".join(self._render_resource(r) for r in first_cont_act.resources)
                extra_theorems.append(
                    "Definition spec_cont : HandlerAsyncLaws.ContState :=\n"
                    f"  HandlerAsyncLaws.capture_cont [{cap_res_lit}] {inv_lit} false.\n"
                    "Definition spec_reply : list HandlerAsyncLaws.ResItem :=\n"
                    f"  [{reply_lit}].\n"
                    "Theorem spec_cont_linear :\n"
                    "  exists k' out,\n"
                    "    HandlerAsyncLaws.resume_cont spec_cont spec_reply = Some (k', out) /\\\n"
                    "    out = HandlerAsyncLaws.k_delta spec_cont ++ spec_reply /\\\n"
                    "    HandlerAsyncLaws.k_consumed k' = true /\\\n"
                    "    HandlerAsyncLaws.resume_cont k' [] = None.\n"
                    "Proof.\n"
                    "  destruct (HandlerAsyncLaws.resume_cont spec_cont spec_reply) as [[k' out] |] eqn:Hres; [| discriminate].\n"
                    "  exists k', out. split; [reflexivity |].\n"
                    "  destruct (HandlerAsyncLaws.ha_oneshot_consumes_once spec_cont spec_reply k' out [] Hres) as [_ [_ [Hc [Hout [Hr _]]]]].\n"
                    "  split; [exact Hout |]. split; [exact Hc | exact Hr].\n"
                    "Qed."
                )
            else:
                extra_theorems.append(
                    "Definition spec_cont : HandlerAsyncLaws.ContState :=\n"
                    f"  HandlerAsyncLaws.capture_cont [{cap_res_lit}] {inv_lit} false.\n"
                    "Theorem spec_cont_disposed :\n"
                    "  exists k' disp,\n"
                    "    HandlerAsyncLaws.dispose_cont spec_cont = Some (k', disp) /\\\n"
                    "    HandlerAsyncLaws.has_pending_erasure disp = false /\\\n"
                    "    HandlerAsyncLaws.has_pending_verdicts disp = false.\n"
                    "Proof.\n"
                    "  destruct (HandlerAsyncLaws.dispose_cont spec_cont) as [[k' disp] |] eqn:Hdisp; [| discriminate].\n"
                    "  exists k', disp. split; [reflexivity |].\n"
                    "  destruct (HandlerAsyncLaws.ha_zero_shot_dispose_clears_duties spec_cont k' disp [] Hdisp) as [_ [He [Hv _]]].\n"
                    "  split; [exact He | exact Hv].\n"
                    "Qed."
                )

        if exhausted_count > 0:
            extra_theorems.append(
                "Definition spec_retired_slot : HandlerAsyncLaws.FrameSlotState :=\n"
                f"  HandlerAsyncLaws.mkSlot {spec.slot_id} {spec.slot_max_incarnation + 1} None (Some {spec.slot_max_incarnation}) {spec.slot_max_incarnation} false.\n"
                "Theorem spec_incarnation_retired :\n"
                "  forall d,\n"
                "    HandlerAsyncLaws.try_spawn_slot spec_retired_slot d =\n"
                f"    (spec_retired_slot, None, d, HandlerAsyncLaws.SpawnIncarnationExhausted {spec.slot_id}).\n"
                "Proof.\n"
                "  intro d.\n"
                "  assert (Hlt : HandlerAsyncLaws.fs_max_inc spec_retired_slot < HandlerAsyncLaws.fs_next_inc spec_retired_slot) by (apply Nat.ltb_lt; reflexivity).\n"
                "  exact (proj1 HandlerAsyncLaws.ha_incarnation_exhaustion_preserves_inputs spec_retired_slot d eq_refl Hlt).\n"
                "Qed."
            )

        if unstarted_cancelled:
            extra_theorems.append(
                "Theorem spec_spawn_after_latch :\n"
                "  forall ready cleanup_cost normal_val sc' child,\n"
                "    HandlerAsyncLaws.spawn_in_scope (HandlerAsyncLaws.mkScope true false []) = Some (sc', child) ->\n"
                "    HandlerAsyncLaws.tr_body_events (HandlerAsyncLaws.run_task_checkpoint child ready cleanup_cost normal_val) = 0 /\\\n"
                "    HandlerAsyncLaws.tr_outcome (HandlerAsyncLaws.run_task_checkpoint child ready cleanup_cost normal_val) = Some HandlerAsyncLaws.OutCancelled.\n"
                "Proof.\n"
                "  intros ready cleanup_cost normal_val sc' child Hsp.\n"
                "  destruct (HandlerAsyncLaws.ha_spawn_after_latch_zero_effects\n"
                "    (HandlerAsyncLaws.mkScope true false []) sc' child ready cleanup_cost normal_val eq_refl eq_refl Hsp)\n"
                "    as [_ [_ [_ [Hb Ho]]]].\n"
                "  split; [exact Hb | exact Ho].\n"
                "Qed."
            )

        replies_count = len(cancel_replies)
        extra_block = "\n".join(extra_theorems)
        if extra_block:
            extra_block += "\n"

        return (
            "(* SPDX-License-Identifier: Apache-2.0 *)\n"
            "From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.\n"
            "Import ListNotations.\n"
            "Require Import handler_async_laws.\n"
            f"Module {mod_name}.\n"
            "Definition spec_bounds : HandlerAsyncLaws.TaskBoundSpec :=\n"
            f"  HandlerAsyncLaws.mkBoundSpec {b.b_deliver} {b.b_checkpoint} [{children_lit}] "
            f"{b.b_collect} {b.b_cleanup} {b.b_quiesce} {b.b_publish} "
            f"{b.b_normal_remaining} {b.b_unstarted_suffix} {b.b_normal_from_start}.\n"
            f"Definition spec_b_terminal_declared : nat := {b.b_terminal_declared}.\n"
            f"Definition spec_stack : list HandlerAsyncLaws.HandlerFrame := [{stack_lit}].\n"
            f"Definition spec_resources : list HandlerAsyncLaws.ResItem := [{res_lit}].\n"
            f"Definition spec_slot_max_inc : nat := {spec.slot_max_incarnation}.\n"
            f"Definition spec_cancel_reply_count : nat := {replies_count}.\n"
            "Theorem spec_computed_matches :\n"
            f"  HandlerAsyncLaws.b_decide spec_bounds = {computed.b_decide} /\\\n"
            f"  HandlerAsyncLaws.b_tail spec_bounds = {computed.b_tail} /\\\n"
            f"  HandlerAsyncLaws.b_cancel_request spec_bounds = {computed.b_cancel_request} /\\\n"
            f"  HandlerAsyncLaws.b_terminal_min spec_bounds = {computed.b_terminal_min}.\n"
            "Proof.\n"
            "  unfold spec_bounds, HandlerAsyncLaws.b_decide, HandlerAsyncLaws.b_tail,\n"
            "    HandlerAsyncLaws.b_cancel_request, HandlerAsyncLaws.b_cancel_suffix,\n"
            "    HandlerAsyncLaws.b_commit_suffix, HandlerAsyncLaws.b_terminal_min,\n"
            "    HandlerAsyncLaws.sum_nat.\n"
            "  cbn. repeat split; apply Nat.eqb_eq; reflexivity.\n"
            "Qed.\n"
            "Theorem spec_bound_sound :\n"
            "  forall c, HandlerAsyncLaws.ExecPathCost spec_bounds c -> c <= spec_b_terminal_declared.\n"
            "Proof.\n"
            "  intros c Hc.\n"
            "  eapply (proj1 HandlerAsyncLaws.ha_terminal_bound_sound spec_bounds spec_b_terminal_declared c).\n"
            "  - unfold spec_b_terminal_declared. destruct spec_computed_matches as [_ [_ [_ ->]]]. apply Nat.leb_le; reflexivity.\n"
            "  - exact Hc.\n"
            "Qed.\n"
            f"{extra_block}"
            f"End {mod_name}.\n"
        )

    def _render_resource(self, res: ResourceSpec) -> str:
        if res.kind == "shared_cap":
            return f"(HandlerAsyncLaws.RKSharedCap {res.res_id})"
        if res.kind == "pinned_loan":
            return f"(HandlerAsyncLaws.RKPinnedLoan {res.res_id})"
        if res.kind == "owned_packet":
            erase_str = "true" if res.must_erase else "false"
            return f"(HandlerAsyncLaws.RKOwnedPacket {res.res_id} {erase_str})"
        if res.kind == "unique_token":
            return f"(HandlerAsyncLaws.RKUniqueToken {res.res_id})"
        return f"(HandlerAsyncLaws.RKMandatoryVerdict {res.res_id})"

    def run_qualification_suite(self) -> tuple[HandlerAsyncVerdict, ...]:
        """Run the built-in positive qualification suite covering Q25bf laws."""
        specs = (
            HandlerAsyncSpec(
                name="ZeroShotDispose",
                handler_stack=(HandlerFrameSpec(cap_id=1, slot_id=0, incarnation=0),),
                lexical_ops=(
                    LexicalOpSpec(kind="perform", label="op1", target_cap=1, in_scope_caps=(1,)),
                ),
                cont_events=(
                    ContEventSpec(
                        kind="capture",
                        cont_id="k_disp",
                        resources=(
                            ResourceSpec("owned_packet", 10, must_erase=True),
                            ResourceSpec("mandatory_verdict", 20),
                            ResourceSpec("pinned_loan", 30),
                        ),
                    ),
                    ContEventSpec(
                        kind="dispose",
                        cont_id="k_disp",
                        erased_packet_ids=(10,),
                        eliminated_verdict_ids=(20,),
                        closed_loan_ids=(30,),
                    ),
                ),
                bounds=BoundSpec(b_deliver=1, b_checkpoint=1, b_cleanup=2, b_terminal_declared=4),
            ),
            HandlerAsyncSpec(
                name="OneShotLoanAndDelayWitness",
                handler_stack=(
                    HandlerFrameSpec(cap_id=2, slot_id=0, incarnation=0, effect_param=1),
                    HandlerFrameSpec(cap_id=1, slot_id=1, incarnation=0),
                ),
                lexical_ops=(
                    LexicalOpSpec(
                        kind="perform",
                        label="poly_outer",
                        target_cap=1,
                        in_scope_caps=(1, 2),
                        via_effect_param=True,
                    ),
                ),
                cont_events=(
                    ContEventSpec(
                        kind="capture",
                        cont_id="k_loan",
                        resources=(ResourceSpec("pinned_loan", 42),),
                        arg_loans_active=True,
                    ),
                    ContEventSpec(kind="end_arg_loans", cont_id="k_loan"),
                    ContEventSpec(kind="resume", cont_id="k_loan"),
                ),
                bounds=BoundSpec(
                    b_deliver=3,
                    b_checkpoint=2,
                    b_cleanup=1,
                    b_normal_remaining=10,
                    b_normal_from_start=11,
                    b_terminal_declared=16,
                ),
            ),
            HandlerAsyncSpec(
                name="IncarnationAndCancelArbitration",
                slot_id=0,
                slot_max_incarnation=3,
                slot_events=(
                    SlotEventSpec("alloc", dormant_id=100),
                    SlotEventSpec("release"),
                    SlotEventSpec("alloc", dormant_id=101),
                    SlotEventSpec("release"),
                    SlotEventSpec("alloc", dormant_id=102),
                    SlotEventSpec("release"),
                    SlotEventSpec("alloc", dormant_id=103),
                    SlotEventSpec("observe", incarnation=0),
                    SlotEventSpec("release"),
                    SlotEventSpec("alloc", dormant_id=104, expect_exhausted=True),
                ),
                scope_events=(
                    ScopeEventSpec("spawn", task_id="c_pre"),
                    ScopeEventSpec("spawn", task_id="c_committed"),
                    ScopeEventSpec("commit", task_id="c_committed"),
                    ScopeEventSpec("cancel_request", task_id="c_pre"),
                    ScopeEventSpec("cancel_request", task_id="c_committed"),
                    ScopeEventSpec("spawn", task_id="c_after_latch", body_events=0, outcome="cancelled"),
                    ScopeEventSpec("complete", task_id="c_pre", outcome="cancelled"),
                    ScopeEventSpec("complete", task_id="c_committed", outcome="ok"),
                    ScopeEventSpec("cancel_request", task_id="c_committed"),
                ),
                bounds=BoundSpec(
                    b_deliver=2,
                    b_checkpoint=1,
                    b_children_terminal=(4, 5),
                    b_collect=1,
                    b_cleanup=2,
                    b_terminal_declared=15,
                ),
            ),
        )
        return tuple(self.run_spec(s) for s in specs)


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entrypoint for `handler_laws` supporting `--spec FILE` JSON input."""
    parser = argparse.ArgumentParser(description="Check HoldFast handler and async laws (Q25bf).")
    parser.add_argument("--spec", type=Path, default=None, help="Optional JSON specification file.")
    args = parser.parse_args(list(argv) if argv is not None else None)

    checker = HandlerAsyncChecker()
    if args.spec is not None:
        verdict = checker.run_spec(checker.load_spec(args.spec))
        sys.stdout.write(json.dumps(verdict.as_dict(), indent=2) + "\n")
        return 0 if verdict.accepted else 1

    verdicts = checker.run_qualification_suite()
    payload = {
        "accepted": all(v.accepted for v in verdicts),
        "results": [v.as_dict() for v in verdicts],
    }
    sys.stdout.write(json.dumps(payload, indent=2) + "\n")
    return 0 if all(v.accepted for v in verdicts) else 1


if __name__ == "__main__":
    raise SystemExit(main())
