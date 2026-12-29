# SPDX-License-Identifier: Apache-2.0
"""Check cell, dynamic borrow, snapshot, sharing, atomic counter and exit protocols (Q25bh).
Emit Gallina for accepted cases for [kernel replay](../rocq/mutation_cell_laws.v).
[Interior-mutability cases](../../docs/extensions/interior-mutability.md#qualification-cases-and-rejection-neighbors)
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Final, Literal, TypeGuard, cast

U64_MAX = (1 << 64) - 1

type ClauseKind = Literal["val_min", "val_max", "aux_eq", "aux_min", "owner_preserved"]
type ExitKind = Literal[
    "return",
    "break",
    "continue",
    "propagate_err",
    "await",
    "cancel",
    "suspend",
    "discard",
]
type ResourceKind = Literal[
    "scalar",
    "capability",
    "exclusive_loan",
    "open_debt",
    "guard",
    "local_cell",
    "borrow_cell",
    "frame",
    "closure",
    "continuation",
]


@dataclass(frozen=True)
class ClauseDecl:
    """One named invariant conjunct on a cell's payload."""

    cid: int
    name: str
    kind: ClauseKind
    bound: int = 0


@dataclass(frozen=True)
class CellRecordData:
    """Concrete record stored inside a local or borrow cell."""

    val: int = 0
    aux: int = 0
    owner_id: int = 0
    has_owner: bool = False
    fields: tuple[int | bool, ...] = ()


def _cell_field(value: object) -> TypeGuard[int | bool]:
    return type(value) is bool or (type(value) is int and 0 <= value <= 255)


@dataclass(frozen=True)
class ResourceNode:
    """Transitive resource tree for Capture/Dup/Dispose/Suspend/Transfer/Share checks."""

    kind: ResourceKind
    value: int = 0
    mutable: bool = False
    cell_id: int = 0
    scope: int = 0
    guard_id: int = 0
    is_write: bool = False
    children: tuple[ResourceNode, ...] = ()


@dataclass(frozen=True)
class GrantDecl:
    """Component footprint grant declaration for manifest join checks."""

    component: str
    footprint: str
    access: Literal["non_atomic", "atomic"] = "non_atomic"


@dataclass(frozen=True)
class MutationDiagnostic:
    """One structured premise refusal or qualification diagnostic."""

    code: str
    message: str
    premise: str
    step_index: int


@dataclass(frozen=True)
class MutationStep:
    """One concrete step in a cell/borrow/snapshot/sharing/counter/exit protocol."""

    op: str
    args: Mapping[str, object] = field(default_factory=dict)


@dataclass(frozen=True)
class MutationScenario:
    """A full concrete protocol trace to verify and optionally compile to Gallina."""

    name: str
    steps: tuple[MutationStep, ...]
    expected_accepted: bool = True
    expected_error_code: str | None = None
    compile_gallina: bool = True


@dataclass(frozen=True)
class MutationVerdict:
    """Verification outcome and compiled Gallina replay module (when accepted)."""

    name: str
    accepted: bool
    diagnostics: tuple[MutationDiagnostic, ...]
    emitted_gallina: str
    summary: dict[str, object]


@dataclass(frozen=True)
class QualificationEntry:
    """One qualification case outcome compared against its expected decision."""

    case_id: str
    expected_accepted: bool
    expected_error_code: str | None
    verdict: MutationVerdict
    matched_expectation: bool


@dataclass(frozen=True)
class QualificationReport:
    """Aggregate report across all built-in qualification cases and neighbors."""

    all_passed: bool
    entries: tuple[QualificationEntry, ...]


def _clause_holds(clause: ClauseDecl, rec: CellRecordData) -> bool:
    if clause.kind == "val_min":
        return rec.val >= clause.bound
    if clause.kind == "val_max":
        return rec.val <= clause.bound
    if clause.kind == "aux_eq":
        return rec.aux == clause.bound
    if clause.kind == "aux_min":
        return rec.aux >= clause.bound
    return rec.has_owner and rec.owner_id == clause.bound


def _all_clauses_hold(clauses: Sequence[ClauseDecl], rec: CellRecordData) -> bool:
    return all(_clause_holds(c, rec) for c in clauses)


def _unlifted_clauses_hold(
    clauses: Sequence[ClauseDecl],
    lifted: Sequence[int],
    rec: CellRecordData,
) -> bool:
    lifted_set = set(lifted)
    return all(_clause_holds(c, rec) for c in clauses if c.cid not in lifted_set)


def _lifted_clauses_hold(
    clauses: Sequence[ClauseDecl],
    lifted: Sequence[int],
    rec: CellRecordData,
) -> bool:
    lifted_set = set(lifted)
    return all(_clause_holds(c, rec) for c in clauses if c.cid in lifted_set)


def _resource_has_cell(node: ResourceNode) -> bool:
    if node.kind in ("local_cell", "borrow_cell"):
        return True
    return any(_resource_has_cell(ch) for ch in node.children)


def _resource_has_cap_or_frame_or_loan(node: ResourceNode) -> bool:
    if node.kind in ("capability", "frame", "exclusive_loan", "local_cell", "borrow_cell"):
        return True
    return any(_resource_has_cap_or_frame_or_loan(ch) for ch in node.children)


def _resource_dup(node: ResourceNode) -> bool:
    if node.kind == "scalar":
        return True
    if node.kind in ("frame", "closure", "continuation"):
        return all(_resource_dup(ch) for ch in node.children)
    return False


def _resource_dispose(node: ResourceNode) -> bool:
    if node.kind in ("open_debt", "guard"):
        return False
    if node.kind in ("scalar", "capability", "exclusive_loan"):
        return True
    return all(_resource_dispose(ch) for ch in node.children)


def _resource_suspend(node: ResourceNode) -> bool:
    if node.kind in ("exclusive_loan", "open_debt", "guard"):
        return False
    if node.kind in ("scalar", "capability"):
        return True
    return all(_resource_suspend(ch) for ch in node.children)


def _resource_transfer(node: ResourceNode) -> bool:
    if node.kind in ("capability", "local_cell", "borrow_cell", "exclusive_loan", "open_debt", "guard"):
        return False
    return all(_resource_transfer(child) for child in node.children)


def _resource_share(node: ResourceNode) -> bool:
    if node.kind == "scalar":
        return True
    if node.kind in ("closure", "continuation"):
        return all(_resource_share(ch) for ch in node.children)
    return False


def capture_profile(node: ResourceNode) -> dict[str, bool]:
    """Structural predicates for a retained environment, independently replayed by Rocq."""
    return {
        "dup": _resource_dup(node),
        "dispose": _resource_dispose(node),
        "suspend": _resource_suspend(node),
        "transfer": _resource_transfer(node),
        "share": _resource_share(node),
    }


def retained_frames(resources: tuple[ResourceNode, ...]) -> dict[str, ResourceNode]:
    """Place the same captured resources in a task frame and its saved continuation."""
    frame = ResourceNode("frame", children=resources)
    return {"task_frame": frame, "continuation": ResourceNode("continuation", children=(frame,))}


@dataclass
class _LocalCellState:
    name: str
    cell_id: int
    supports_empty: bool
    clauses: tuple[ClauseDecl, ...]
    mask: Literal["Closed", "Open"]
    open_scope: int | None
    lifted: tuple[int, ...]
    content: CellRecordData | None
    reentry_active: bool = False
    open_close_trace: list[tuple[CellRecordData, int, tuple[int, ...], CellRecordData]] = field(
        default_factory=list
    )
    replace_trace: list[tuple[CellRecordData, CellRecordData]] = field(default_factory=list)
    open_entry_content: CellRecordData | None = None


@dataclass(frozen=True)
class _BorrowEvent:
    op: str
    state: str
    guard: int | None
    next_id: int
    record: CellRecordData
    readers: tuple[int, ...]
    writer: int | None
    index: int | None


@dataclass
class _BorrowCellState:
    name: str
    cell_id: int
    state: Literal["Idle", "Readers", "Writer"]
    val: CellRecordData
    max_readers: int
    next_id: int
    clauses: tuple[ClauseDecl, ...]
    readers: list[int] = field(default_factory=list)
    writer: int | None = None
    initial_val: CellRecordData = field(default_factory=CellRecordData)
    trace: list[_BorrowEvent] = field(default_factory=list)

    def record_step(self, op: str, guard: int | None, index: int | None = None) -> None:
        self.trace.append(_BorrowEvent(
            op, self.state, guard, self.next_id, self.val, tuple(self.readers), self.writer, index,
        ))


@dataclass(frozen=True)
class _PublicationAction:
    kind: Literal["StorePayload", "PublishPayload", "AcquirePayload", "ReleasePayload", "ReclaimPayload", "InspectPayload"]
    ticket: int | None = None
    event: int = 0
    payload: tuple[int, ...] = ()


@dataclass(frozen=True)
class _PacketSlot:
    event: int
    length: int
    backing: tuple[int, ...]
    published: bool
    writer_live: bool
    active: tuple[int, ...]
    retired: tuple[int, ...]


@dataclass
class _PacketState:
    name: str
    cell_id: int
    event_id: int
    length: int
    backing: tuple[int, ...]
    published: bool
    writer_live: bool
    active: dict[tuple[bool, str], int] = field(default_factory=dict)
    retired: dict[tuple[bool, str], int] = field(default_factory=dict)
    trace: list[_PublicationAction] = field(default_factory=list)
    initial: _PacketSlot = field(init=False)

    def __post_init__(self) -> None:
        self.initial = self.slot()

    def slot(self) -> _PacketSlot:
        return _PacketSlot(self.event_id, self.length, self.backing, self.published, self.writer_live,
                           tuple(reversed(self.active.values())), tuple(reversed(self.retired.values())))

    @property
    def payload(self) -> tuple[int, ...]:
        return self.backing[:self.length]

    def inspect(self, args: Mapping[str, object]) -> None:
        ticket = self.active[False, str(args["reader"])] if self.published else None
        self.trace.append(_PublicationAction("InspectPayload", ticket, self.event_id, self.payload))


@dataclass(frozen=True)
class _SnapshotState:
    packet: str
    cell_id: int
    event_id: int
    payload: tuple[int, ...]
    position: int


@dataclass(frozen=True)
class _SnapshotCheck:
    saved: _SnapshotState
    current: _SnapshotState
    index: int
    operation: str
    destination: tuple[int, ...] | None = None


def _packet_bytes(raw: object) -> TypeGuard[list[int] | tuple[int, ...]]:
    return isinstance(raw, (list, tuple)) and all(type(b) is int and 0 <= b <= 255 for b in raw)


@dataclass
class _CountCellState:
    name: str
    cell_id: int
    generation: int
    committed: int
    allowances: dict[int, int] = field(default_factory=dict)
    committed_reqs: set[int] = field(default_factory=set)
    cancelled_reqs: set[int] = field(default_factory=set)
    retired_gens: set[int] = field(default_factory=set)
    initial_generation: int = 0
    commit_order: list[tuple[int, int, int]] = field(default_factory=list)
    stale_check: tuple[int, int] | None = None


@dataclass
class _CountHandleState:
    name: str
    cell_id: int
    generation: int
    index: int


@dataclass
class _ChildState:
    name: str
    status: Literal["pending", "running", "committed", "cancelled", "err", "failed"]
    joined: bool = False
    verdict_checked: bool = False


def _sanitize_gallina_identifier(raw: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", raw)
    if not cleaned or not cleaned[0].isalpha():
        return f"P_{cleaned}"
    return cleaned


def _as_int(val: object, default: int = 0) -> int:
    if isinstance(val, bool):
        return int(val)
    if isinstance(val, int):
        return val
    if isinstance(val, str):
        return int(val)
    return default


def _as_bool(val: object, default: bool = False) -> bool:
    if isinstance(val, bool):
        return val
    if isinstance(val, int):
        return val != 0
    if isinstance(val, str):
        return val.lower() in {"1", "true", "yes"}
    return default


def _as_int_tuple(val: object) -> tuple[int, ...]:
    if not isinstance(val, (list, tuple)):
        return ()
    return tuple(_as_int(x) for x in val)


def _parse_clauses(raw: object) -> tuple[ClauseDecl, ...]:
    if not isinstance(raw, (list, tuple)):
        return ()
    out: list[ClauseDecl] = []
    for idx, item in enumerate(raw):
        if isinstance(item, ClauseDecl):
            out.append(item)
            continue
        if not isinstance(item, Mapping):
            continue
        raw_kind = str(item.get("kind", "val_min"))
        kind: ClauseKind = (
            raw_kind
            if raw_kind in ("val_min", "val_max", "aux_eq", "aux_min", "owner_preserved")
            else "val_min"
        )
        out.append(
            ClauseDecl(
                cid=_as_int(item.get("cid"), idx),
                name=str(item.get("name", f"clause_{idx}")),
                kind=kind,
                bound=_as_int(item.get("bound"), 0),
            )
        )
    return tuple(out)


def _parse_record(args: Mapping[str, object], prefix: str = "") -> CellRecordData:
    raw_rec = args.get(f"{prefix}record") if prefix else args.get("record")
    if isinstance(raw_rec, CellRecordData):
        return raw_rec
    if isinstance(raw_rec, Mapping):
        return CellRecordData(
            val=_as_int(raw_rec.get("val"), 0),
            aux=_as_int(raw_rec.get("aux"), 0),
            owner_id=_as_int(raw_rec.get("owner_id"), 0),
            has_owner=_as_bool(raw_rec.get("has_owner"), False),
        )
    return CellRecordData(
        val=_as_int(args.get(f"{prefix}val"), 0),
        aux=_as_int(args.get(f"{prefix}aux"), 0),
        owner_id=_as_int(args.get(f"{prefix}owner_id"), 0),
        has_owner=_as_bool(args.get(f"{prefix}has_owner"), False),
    )


_RESOURCE_FIELDS: Final[dict[ResourceKind, tuple[str, ...]]] = {
    "scalar": ("value",),
    "capability": ("value", "mutable"),
    "exclusive_loan": ("cell_id",),
    "open_debt": ("cell_id", "scope"),
    "guard": ("cell_id", "guard_id", "is_write"),
    "local_cell": ("cell_id",),
    "borrow_cell": ("cell_id",),
    "frame": (),
    "closure": (),
    "continuation": (),
}


def _parse_resource(raw: object, depth: int = 0) -> ResourceNode:
    """Require every child in the input to survive projection to the Rocq constructor."""
    if depth > 64:
        raise ValueError("resource nesting exceeds 64 levels")
    if isinstance(raw, ResourceNode):
        kind = raw.kind
        raw_children = raw.children
        attrs = {key: val for key, val in vars(raw).items()
                 if key not in {"kind", "children"} and (val or key in _RESOURCE_FIELDS.get(kind, ()))}
    elif isinstance(raw, Mapping):
        kind = cast("ResourceKind", raw.get("kind"))
        raw_children = raw.get("children", ())
        attrs = {key: val for key, val in raw.items() if key not in {"kind", "children"}}
    else:
        raise TypeError("expected a resource with a declared kind")
    if not isinstance(kind, str) or kind not in _RESOURCE_FIELDS:
        raise ValueError(f"unknown resource kind {kind!r}")
    if not isinstance(raw_children, (list, tuple)):
        raise TypeError(f"{kind} children must be a list")
    if kind in ("local_cell", "borrow_cell", "continuation"):
        if len(raw_children) != 1:
            raise ValueError(f"{kind} requires one stored resource")
    elif kind not in ("frame", "closure") and raw_children:
        raise ValueError(f"{kind} cannot contain resources")
    for key, val in attrs.items():
        if key not in _RESOURCE_FIELDS[kind]:
            raise ValueError(f"unexpected field {key!r} on {kind}")
        if key in ("mutable", "is_write"):
            if type(val) is not bool:
                raise ValueError(f"{key} must be Boolean")
        elif type(val) is not int or val < 0:
            raise ValueError(f"{key} must be a natural number")
    return ResourceNode(kind=kind, children=tuple(_parse_resource(ch, depth + 1) for ch in raw_children), **attrs)


def _render_nat_list(vals: Sequence[int]) -> str:
    if not vals:
        return "[]"
    return "[" + "; ".join(str(v) for v in vals) + "]"


def _render_packet_slot(slot: _PacketSlot) -> str:
    data = f"(MutationCellLaws.mkPacketStorage {slot.event} {slot.length} {_render_nat_list(slot.backing)})"
    mode = (f"PublishedPacket {_render_nat_list(slot.active)}" if slot.published
            else f"PrivatePacket {str(slot.writer_live).lower()}")
    return f"MutationCellLaws.mkPacketSlot {data} (MutationCellLaws.{mode}) {_render_nat_list(slot.retired)}"


def _render_publication_action(action: _PublicationAction) -> str:
    term = f"MutationCellLaws.{action.kind}"
    if action.kind == "InspectPayload":
        reader = "None" if action.ticket is None else f"(Some {action.ticket})"
        return f"{term} {reader} {action.event} {_render_nat_list(action.payload)}"
    if action.kind == "StorePayload":
        return f"{term} {_render_nat_list(action.payload)}"
    return term if action.ticket is None else f"{term} {action.ticket}"


def _render_field(value: int | bool) -> str:
    if isinstance(value, bool):
        return f"(MutationCellLaws.BoolField {str(value).lower()})"
    return f"(MutationCellLaws.ByteField {value})"


def _render_cell_record(rec: CellRecordData) -> str:
    b = "true" if rec.has_owner else "false"
    fields = "; ".join(_render_field(value) for value in rec.fields)
    return f"(MutationCellLaws.mkCellRecord {rec.val} {rec.aux} {rec.owner_id} {b} [{fields}])"


def _render_clauses(clauses: Sequence[ClauseDecl]) -> str:
    parts: list[str] = []
    for cl in clauses:
        if cl.kind == "val_min":
            pred = f"(fun r => Nat.leb {cl.bound} (MutationCellLaws.cr_val r))"
        elif cl.kind == "val_max":
            pred = f"(fun r => Nat.leb (MutationCellLaws.cr_val r) {cl.bound})"
        elif cl.kind == "aux_eq":
            pred = f"(fun r => Nat.eqb (MutationCellLaws.cr_aux r) {cl.bound})"
        elif cl.kind == "aux_min":
            pred = f"(fun r => Nat.leb {cl.bound} (MutationCellLaws.cr_aux r))"
        else:
            pred = (
                f"(fun r => MutationCellLaws.cr_has_owner r && "
                f"Nat.eqb (MutationCellLaws.cr_owner_id r) {cl.bound})"
            )
        parts.append(f"({cl.cid}, {pred})")
    return "[" + "; ".join(parts) + "]"


def _render_resource(node: ResourceNode, *, symbolic: bool = False) -> str:
    if node.kind == "scalar":
        value = f"(values {node.value})" if symbolic else str(node.value)
        return f"(MutationCellLaws.RScalar {value})"
    if node.kind == "capability":
        m = "true" if node.mutable else "false"
        return f"(MutationCellLaws.RCapability {node.value} {m})"
    if node.kind == "exclusive_loan":
        return f"(MutationCellLaws.RExclusiveLoan {node.cell_id})"
    if node.kind == "open_debt":
        return f"(MutationCellLaws.ROpenDebt {node.cell_id} {node.scope})"
    if node.kind == "guard":
        w = "true" if node.is_write else "false"
        return f"(MutationCellLaws.RGuard {node.cell_id} {node.guard_id} {w})"
    if node.kind == "local_cell":
        inner = _render_resource(node.children[0], symbolic=symbolic)
        return f"(MutationCellLaws.RLocalCell {node.cell_id} {inner})"
    if node.kind == "borrow_cell":
        inner = _render_resource(node.children[0], symbolic=symbolic)
        return f"(MutationCellLaws.RBorrowCell {node.cell_id} {inner})"
    if node.kind == "frame":
        inner_list = "; ".join(_render_resource(c, symbolic=symbolic) for c in node.children)
        return f"(MutationCellLaws.RFrame [{inner_list}])"
    if node.kind == "closure":
        inner_list = "; ".join(_render_resource(c, symbolic=symbolic) for c in node.children)
        return f"(MutationCellLaws.RClosure [{inner_list}])"
    inner = _render_resource(node.children[0], symbolic=symbolic)
    return f"(MutationCellLaws.RContinuation {inner})"


class MutationCellChecker:
    """Checks the five cell/interference law packages and compiles accepted protocols to Gallina."""

    def load_spec(self, source: Path | str | Mapping[str, object]) -> MutationScenario:
        """Load a JSON spec file, JSON string, or mapping into a ``MutationScenario``."""
        raw: object
        if isinstance(source, Path):
            raw = json.loads(source.read_text(encoding="utf-8"))
        elif isinstance(source, str):
            candidate = Path(source)
            if candidate.is_file():
                raw = json.loads(candidate.read_text(encoding="utf-8"))
            else:
                raw = json.loads(source)
        else:
            raw = source
        if not isinstance(raw, Mapping):
            raise TypeError("mutation law spec must be a JSON object")
        name = str(raw.get("name", "SpecProtocol"))
        raw_steps = raw.get("steps")
        if not isinstance(raw_steps, list):
            raise TypeError(f"spec {name!r} must provide a list of 'steps'")
        steps: list[MutationStep] = []
        for idx, item in enumerate(raw_steps):
            if not isinstance(item, Mapping):
                raise TypeError(f"step {idx} in {name!r} must be a JSON object")
            op = str(item.get("op", ""))
            if not op:
                raise ValueError(f"step {idx} in {name!r} is missing 'op'")
            args = {k: v for k, v in item.items() if k != "op"}
            steps.append(MutationStep(op=op, args=args))
        raw_err = raw.get("expected_error_code")
        return MutationScenario(
            name=name,
            steps=tuple(steps),
            expected_accepted=_as_bool(raw.get("expected_accepted"), True),
            expected_error_code=str(raw_err) if raw_err is not None else None,
            compile_gallina=_as_bool(raw.get("compile_gallina"), True),
        )

    def run_spec(self, spec: Path | str | Mapping[str, object] | MutationScenario) -> MutationVerdict:
        """Load (if needed) and verify a protocol specification."""
        scenario = spec if isinstance(spec, MutationScenario) else self.load_spec(spec)
        return self.verify(scenario)

    def verify(self, scenario: MutationScenario) -> MutationVerdict:
        """Check every step in ``scenario`` and compile accepted protocols into Gallina."""
        diags: list[MutationDiagnostic] = []
        local_cells: dict[str, _LocalCellState] = {}
        borrow_cells: dict[str, _BorrowCellState] = {}
        packets: dict[str, _PacketState] = {}
        snapshots: dict[str, _SnapshotState] = {}
        count_cells: dict[str, _CountCellState] = {}
        handles: dict[str, _CountHandleState] = {}
        children: dict[str, _ChildState] = {}
        move_tokens: dict[str, tuple[str, CellRecordData, int]] = {}
        guard_owners: dict[str, tuple[str, Literal["read", "write"], int]] = {}
        environments: dict[str, ResourceNode] = {}
        guarded_profiles: list[dict[str, object]] = []
        pending_verdicts: set[str] = set()
        historical_loads: dict[str, int] = {}
        snap_checks: list[_SnapshotCheck] = []
        packet_edits: list[tuple[int, tuple[int, ...]]] = []
        packet_copies: list[list[int]] = []
        resource_checks: list[tuple[str, ResourceNode]] = []
        checked_exits: list[ExitKind] = []
        verified_ops: list[str] = []

        def fail(code: str, msg: str, premise: str) -> None:
            diags.append(MutationDiagnostic(code, msg, premise, len(verified_ops) - 1))

        def observe(pkt: _PacketState) -> _SnapshotState:
            return _SnapshotState(pkt.name, pkt.cell_id, pkt.event_id, pkt.payload, len(packet_edits))

        for step in scenario.steps:
            op = step.op
            args = step.args
            verified_ops.append(op)

            if op in ("init_packet", "replace_packet") and not _packet_bytes(args.get("payload", ())):
                fail("snapshot-invalid-payload", "expected initialized bytes", "MUT-SNAPSHOT representation")
                continue
            if op in ("read_current", "read_snapshot", "record_snapshot_comparison") and type(args.get("index", 0)) is not int:
                fail("snapshot-invalid-index", "expected an integer index", "MUT-SNAPSHOT bound")
                continue
            if op in ("spsc_acquire_reader", "spsc_release_reader", "spsc_acquire_dma", "spsc_release_dma",
                      "read_current", "take_snapshot", "copy_nonatomic_payload", "record_snapshot_comparison"):
                dma = op in ("spsc_acquire_dma", "spsc_release_dma")
                name = args.get("holder" if dma else "reader", "d0" if dma else "r0")
                if not isinstance(name, str) or not name or ("reader" if dma else "holder") in args:
                    fail("publish-invalid-holder", "expected one named ticket of the correct kind", "MUT-PUBLISH identity")
                    continue
            if op in ("read_current", "take_snapshot", "copy_nonatomic_payload", "record_snapshot_comparison"):
                subject = packets.get(str(args.get("packet", "pkt0")))
                if (subject is not None and subject.published
                        and ("reader" not in args or (False, str(args["reader"])) not in subject.active)):
                    fail("snapshot-reader-required", f"{subject.name}: publication needs a live reader", "MUT-SNAPSHOT permission")
                    continue
                if subject is not None and not subject.published and "reader" in args:
                    fail("publish-not-published", f"{subject.name}: private access cannot use reader tickets", "MUT-PUBLISH")
                    continue

            if op == "init_local_cell":
                cname = str(args.get("cell", "cell0"))
                rec = _parse_record(args)
                clauses = _parse_clauses(args.get("clauses"))
                if not _all_clauses_hold(clauses, rec):
                    fail(
                        "cell-initial-invariant-invalid",
                        f"{cname}: initial value fails declared cell invariant",
                        "MUT-CELL initial invariant",
                    )
                    continue
                local_cells[cname] = _LocalCellState(
                    name=cname,
                    cell_id=_as_int(args.get("cell_id"), len(local_cells) + 1),
                    supports_empty=_as_bool(args.get("supports_empty"), False),
                    clauses=clauses,
                    mask="Closed",
                    open_scope=None,
                    lifted=(),
                    content=rec,
                )

            elif op == "cell_open":
                cname = str(args.get("cell", "cell0"))
                lc = local_cells.get(cname)
                if lc is None:
                    fail("cell-unknown", f"unknown local cell {cname!r}", "MUT-CELL lookup")
                    continue
                if lc.mask == "Open":
                    fail(
                        "cell-reopen-refused",
                        f"{cname}: cannot reopen cell while scope {lc.open_scope} is active",
                        "MUT-CELL open mask exclusion",
                    )
                    continue
                if lc.content is None:
                    fail(
                        "cell-empty-cannot-open",
                        f"{cname}: cannot open Empty cell",
                        "MUT-CELL Full state required",
                    )
                    continue
                lc.mask = "Open"
                lc.open_scope = _as_int(args.get("scope"), 1)
                lc.lifted = _as_int_tuple(args.get("lifted"))
                lc.open_entry_content = lc.content

            elif op == "cell_write_open":
                cname = str(args.get("cell", "cell0"))
                lc = local_cells.get(cname)
                if lc is None or lc.mask != "Open" or lc.content is None:
                    fail(
                        "cell-not-open",
                        f"{cname}: write requires an active open invariant",
                        "MUT-CELL open state",
                    )
                    continue
                rec = _parse_record(args)
                if not _unlifted_clauses_hold(lc.clauses, lc.lifted, rec):
                    fail(
                        "cell-unlifted-invariant-violated",
                        f"{cname}: open write invalidated an unlifted conjunct without re-establishing it",
                        "MUT-CELL selective conjunct preservation",
                    )
                    continue
                lc.content = rec

            elif op == "cell_close":
                cname = str(args.get("cell", "cell0"))
                lc = local_cells.get(cname)
                if lc is None or lc.mask != "Open" or lc.content is None or lc.open_scope is None:
                    fail(
                        "cell-missing-close-debt",
                        f"{cname}: no live CloseDebt to consume",
                        "MUT-CELL close debt linearity",
                    )
                    continue
                if not _lifted_clauses_hold(lc.clauses, lc.lifted, lc.content):
                    fail(
                        "cell-lifted-invariant-violated",
                        f"{cname}: lifted conjunct does not hold at close",
                        "MUT-CELL close invariant proof",
                    )
                    continue
                if not _unlifted_clauses_hold(lc.clauses, lc.lifted, lc.content):
                    fail(
                        "cell-unlifted-invariant-violated",
                        f"{cname}: unlifted conjunct failed before close",
                        "MUT-CELL unlifted invariant",
                    )
                    continue
                if lc.open_entry_content is not None:
                    lc.open_close_trace.append(
                        (lc.open_entry_content, lc.open_scope, lc.lifted, lc.content)
                    )
                lc.mask = "Closed"
                lc.open_scope = None
                lc.lifted = ()
                lc.open_entry_content = None

            elif op == "cell_replace":
                cname = str(args.get("cell", "cell0"))
                lc = local_cells.get(cname)
                if lc is None or lc.mask != "Closed" or lc.content is None:
                    fail(
                        "cell-replace-invalid-state",
                        f"{cname}: replace requires a Closed Full cell",
                        "MUT-CELL replace",
                    )
                    continue
                rec_new = _parse_record(args)
                if not _all_clauses_hold(lc.clauses, rec_new):
                    fail(
                        "cell-replace-invariant-violated",
                        f"{cname}: replacement value fails cell invariant",
                        "MUT-CELL replace invariant",
                    )
                    continue
                old_rec = lc.content
                lc.content = rec_new
                lc.replace_trace.append((old_rec, rec_new))
                tok = str(args.get("move_token", f"{cname}_old"))
                move_tokens[tok] = (cname, old_rec, 1)

            elif op == "cell_return_displaced":
                tok = str(args.get("move_token", "cell0_old"))
                copies = _as_int(args.get("copies"), 1)
                entry = move_tokens.get(tok)
                if entry is None:
                    fail(
                        "cell-missing-move-token",
                        f"displaced value {tok!r} is missing or already moved",
                        "MUT-CELL linear move",
                    )
                    continue
                cname, old_rec, remaining = entry
                if copies <= 0 or copies > remaining:
                    fail(
                        "cell-double-move-split",
                        f"{cname}: returning {copies} copies of displaced value fails linear move split ({remaining} available)",
                        "MUT-CELL replace single-move linearity",
                    )
                    continue
                move_tokens[tok] = (cname, old_rec, remaining - copies)

            elif op == "cell_take":
                cname = str(args.get("cell", "cell0"))
                lc = local_cells.get(cname)
                if lc is None or lc.mask != "Closed":
                    fail("cell-take-invalid", f"{cname}: take requires Closed cell", "MUT-CELL take")
                    continue
                if not lc.supports_empty:
                    fail(
                        "cell-take-unsupported",
                        f"{cname}: take requires invariant supporting Empty",
                        "MUT-CELL take eligibility",
                    )
                    continue
                if lc.content is None:
                    fail("cell-take-empty", f"{cname}: cell is already Empty", "MUT-CELL take Full")
                    continue
                tok = str(args.get("move_token", f"{cname}_taken"))
                move_tokens[tok] = (cname, lc.content, 1)
                lc.content = None

            elif op == "cell_put":
                cname = str(args.get("cell", "cell0"))
                lc = local_cells.get(cname)
                if lc is None or lc.mask != "Closed" or not lc.supports_empty:
                    fail("cell-put-invalid", f"{cname}: put requires Closed Empty-capable cell", "MUT-CELL put")
                    continue
                rec_new = _parse_record(args)
                if lc.content is not None:
                    if _as_bool(args.get("expect_installed"), False):
                        fail(
                            "cell-put-occupied",
                            f"{cname}: put on occupied cell returned unconsumed replacement",
                            "MUT-CELL put occupancy",
                        )
                    continue
                if not _all_clauses_hold(lc.clauses, rec_new):
                    fail("cell-put-invariant-violated", f"{cname}: put value fails invariant", "MUT-CELL put")
                    continue
                lc.content = rec_new

            elif op == "cell_reenter":
                cname = str(args.get("cell", "cell0"))
                lc = local_cells.get(cname)
                if lc is not None and lc.mask == "Open":
                    via = str(args.get("via", "pure-looking getter"))
                    fail(
                        "cell-reentrant-access-under-open-invariant",
                        f"{cname}: reentrant access via {via} conflicts with open invariant",
                        "MUT-CELL open-invariant callback non-reentry",
                    )

            elif op == "escape_view":
                cname = str(args.get("cell", "cell0"))
                carrier = str(args.get("carrier", "wrapper"))
                fail(
                    "cell-view-escape-scope-closure",
                    f"{cname}: returned scoped view retained in {carrier} fails scope closure",
                    "MUT-CELL / MUT-SHARE result capture exclusion",
                )

            elif op == "init_borrow_cell":
                cname = str(args.get("cell", "bcell0"))
                cell_id = _as_int(args.get("cell_id"), len(borrow_cells) + 1)
                if cname in borrow_cells or any(b.cell_id == cell_id for b in borrow_cells.values()):
                    fail("borrow-duplicate-cell", f"{cname}: cell identity already in use", "MUT-BORROW sealed state")
                    continue
                max_readers = args.get("max_readers", 4)
                if not isinstance(max_readers, int) or isinstance(max_readers, bool) or max_readers < 0:
                    fail("borrow-invalid-capacity", f"{cname}: expected a natural capacity", "MUT-BORROW bounded reader capacity")
                    continue
                rec = _parse_record(args)
                if "fields" in args:
                    raw_fields = args["fields"]
                    if (not isinstance(raw_fields, list) or not 1 <= len(raw_fields) <= 32
                            or not all(_cell_field(v) for v in raw_fields)
                            or {"val", "aux", "record", "owner_id", "has_owner", "clauses"} & args.keys()):
                        fail("borrow-invalid-fields", f"{cname}: expected 1 to 32 byte or Boolean fields", "MUT-BORROW payload")
                        continue
                    rec = CellRecordData(fields=tuple(raw_fields))
                clauses = _parse_clauses(args.get("clauses"))
                if not _all_clauses_hold(clauses, rec):
                    fail(
                        "borrow-initial-invariant-invalid",
                        f"{cname}: initial borrow cell value fails invariant",
                        "MUT-BORROW initial invariant",
                    )
                    continue
                borrow_cells[cname] = _BorrowCellState(
                    name=cname,
                    cell_id=cell_id,
                    state="Idle",
                    val=rec,
                    max_readers=max_readers,
                    next_id=1,
                    clauses=clauses,
                    initial_val=rec,
                )

            elif op in ("try_read", "try_write"):
                cname = str(args.get("cell", "bcell0"))
                bc = borrow_cells.get(cname)
                if bc is None:
                    fail("borrow-unknown", f"unknown borrow cell {cname!r}", "MUT-BORROW lookup")
                    continue
                reading = op == "try_read"
                gname = str(args.get("guard", f"{cname}_{'r' if reading else 'w'}{bc.next_id}"))
                expect_outcome = str(args.get("expect", "ok"))
                conflict = bc.state == "Writer" or (not reading and bc.state == "Readers")
                exhausted = reading and len(bc.readers) >= bc.max_readers
                if conflict or exhausted:
                    outcome = "conflict" if conflict else "capacity"
                    if expect_outcome == "ok":
                        fail(
                            ("borrow-conflict-writer-active" if reading else "borrow-conflict-active-borrow")
                            if conflict else "borrow-reader-capacity-exhausted",
                            f"{cname}: {op} returned {outcome} in state {bc.state}",
                            "MUT-BORROW reader/writer exclusion" if conflict else "MUT-BORROW bounded reader capacity",
                        )
                        continue
                    if expect_outcome != outcome:
                        fail(
                            "borrow-wrong-verdict", f"{cname}: {op} returned {outcome}, expected {expect_outcome}",
                            "MUT-BORROW outcome",
                        )
                        continue
                    vname = str(args.get("verdict", gname))
                    if vname in pending_verdicts or vname in guard_owners:
                        fail("borrow-duplicate-verdict", f"{vname}: live binding already exists", "MUT-EXIT verdict identity")
                        continue
                    pending_verdicts.add(vname)
                    bc.record_step(f"{op}_{outcome}", None)
                    continue
                if expect_outcome != "ok":
                    fail(
                        "borrow-unexpected-success",
                        f"{cname}: expected {expect_outcome} but {op} succeeded",
                        "MUT-BORROW outcome",
                    )
                    continue
                if gname in guard_owners or gname in pending_verdicts:
                    fail("borrow-duplicate-guard", f"{gname}: live binding already exists", "MUT-BORROW guard identity")
                    continue
                gid = bc.next_id
                bc.next_id += 1
                if reading:
                    bc.state = "Readers"
                    bc.readers.insert(0, gid)
                    guard_owners[gname] = (cname, "read", gid)
                else:
                    bc.state = "Writer"
                    bc.writer = gid
                    guard_owners[gname] = (cname, "write", gid)
                bc.record_step(op, gid)

            elif op == "check_guarded_capture":
                gname = str(args.get("guard", ""))
                if (not guard_owners or gname != next(reversed(guard_owners)) or gname in environments
                        or set(guard_owners) != {*environments, gname}):
                    fail("borrow-capture-guard", "expected the newly acquired guard and every enclosing callback",
                         "MUT-BORROW retained guard stack")
                    continue
                try:
                    environment = _parse_resource(args.get("resource"))
                except (TypeError, ValueError) as error:
                    fail("share-invalid-resource", str(error), "MUT-SHARE complete resource shape")
                    continue
                if environment.kind != "closure":
                    fail("share-invalid-resource", "expected a callback closure", "MUT-SHARE complete resource shape")
                    continue
                environments[gname] = environment
                # Derive the loan and debt identities from the live protocol,
                # separately from the closure's environment before invocation.
                retained: list[ResourceNode] = []
                active: list[dict[str, object]] = []
                for guard, (parent, mode, gid) in guard_owners.items():
                    cid = borrow_cells[parent].cell_id
                    retained.extend((environments[guard],
                                     ResourceNode("guard", cell_id=cid, guard_id=gid, is_write=mode == "write")))
                    if mode == "write":
                        retained.append(ResourceNode("open_debt", cell_id=cid, scope=gid))
                    active.append({"guard": guard, "cell_id": cid, "guard_id": gid, "mode": mode})
                frames = retained_frames(tuple(retained))
                resource_checks.extend(("capture", frame) for frame in frames.values())
                guarded_profiles.append({"active": active, **{k: capture_profile(v) for k, v in frames.items()}})

            elif op in ("observe_field", "write_field"):
                cname = str(args.get("cell", "bcell0"))
                bc = borrow_cells.get(cname)
                owner = guard_owners.get(str(args.get("guard", "")))
                writing = op == "write_field"
                if (bc is None or owner is None or owner[:2] != (cname, "write" if writing else "read")
                        or (owner[2] != bc.writer if writing else owner[2] not in bc.readers)):
                    fail("borrow-invalid-field-guard", f"{cname}: missing matching live guard", "MUT-BORROW field access")
                    continue
                index, value = args.get("index"), args.get("value")
                fields = bc.val.fields
                if (type(index) is not int or not 0 <= index < len(fields) or not _cell_field(value)
                        or type(value) is not type(fields[index])):
                    fail("borrow-invalid-field", f"{cname}: expected an in-bounds field and its declared type", "MUT-BORROW field access")
                    continue
                if writing:
                    bc.val = replace(bc.val, fields=(*fields[:index], value, *fields[index + 1:]))
                elif value != fields[index]:
                    fail("borrow-observation-mismatch", f"{cname}: guarded field {index} is {fields[index]}", "MUT-BORROW immutable read")
                    continue
                bc.record_step(op, owner[2], index)

            elif op == "observe_read":
                cname = str(args.get("cell", "bcell0"))
                bc = borrow_cells.get(cname)
                owner = guard_owners.get(str(args.get("guard", "")))
                if bc is None or bc.val.fields or owner is None or owner[:2] != (cname, "read") or owner[2] not in bc.readers:
                    fail("borrow-invalid-observation", f"{cname}: missing live read guard", "MUT-BORROW guard identity")
                    continue
                observation = "observe_read_aux" if "aux" in args and "val" not in args else "observe_read"
                field_value = bc.val.aux if observation == "observe_read_aux" else bc.val.val
                if field_value != args.get("aux" if observation == "observe_read_aux" else "val"):
                    fail("borrow-observation-mismatch", f"{cname}: guarded value is {field_value}", "MUT-BORROW immutable read")
                    continue
                bc.record_step(observation, owner[2])

            elif op == "release_read":
                cname = str(args.get("cell", "bcell0"))
                gname = str(args.get("guard", ""))
                bc = borrow_cells.get(cname)
                gentry = guard_owners.get(gname)
                if bc is None or gentry is None or gentry[0] != cname or gentry[1] != "read":
                    fail(
                        "borrow-forged-or-duplicate-guard-release",
                        f"{cname}: forged, mismatched, or duplicate release of read guard {gname!r}",
                        "MUT-BORROW sealed guard linearity",
                    )
                    continue
                gid = gentry[2]
                if bc.state != "Readers" or gid not in bc.readers:
                    fail(
                        "borrow-forged-or-duplicate-guard-release",
                        f"{cname}: read guard {gname!r} (id={gid}) is not active",
                        "MUT-BORROW exact guard decrement",
                    )
                    continue
                bc.readers.remove(gid)
                del guard_owners[gname]
                environments.pop(gname, None)
                if not bc.readers:
                    bc.state = "Idle"
                bc.record_step("release_read", gid)

            elif op == "release_write":
                cname = str(args.get("cell", "bcell0"))
                gname = str(args.get("guard", ""))
                bc = borrow_cells.get(cname)
                gentry = guard_owners.get(gname)
                if bc is None or gentry is None or gentry[0] != cname or gentry[1] != "write":
                    fail(
                        "borrow-forged-or-duplicate-guard-release",
                        f"{cname}: forged or duplicate release of write guard {gname!r}",
                        "MUT-BORROW write guard linearity",
                    )
                    continue
                gid = gentry[2]
                if bc.state != "Writer" or bc.writer != gid:
                    fail(
                        "borrow-forged-or-duplicate-guard-release",
                        f"{cname}: write guard {gname!r} does not match active writer",
                        "MUT-BORROW write guard identity",
                    )
                    continue
                release = op
                if bc.val.fields:
                    if args.keys() - {"cell", "guard"}:
                        fail("borrow-invalid-field-write", f"{cname}: field writes require a live writer before release",
                             "MUT-BORROW scoped field update")
                        continue
                    new_rec = bc.val
                    release = "close_writer"
                elif "field" in args:
                    field_name = args["field"]
                    replacement = args.get("value")
                    if (field_name not in ("val", "aux") or type(replacement) is not int
                            or not 0 <= replacement <= 255 or {"val", "aux", "record"} & args.keys()):
                        fail("borrow-invalid-field-write", f"{cname}: expected one byte field replacement",
                             "MUT-BORROW scoped field update")
                        continue
                    if field_name == "val":
                        new_rec = replace(bc.val, val=replacement)
                        release = "release_write_val"
                    else:
                        new_rec = replace(bc.val, aux=replacement)
                        release = "release_write_aux"
                else:
                    new_rec = _parse_record(args) if ("val" in args or "record" in args) else bc.val
                if not _all_clauses_hold(bc.clauses, new_rec):
                    fail(
                        "borrow-write-invariant-violated",
                        f"{cname}: updated value at write guard release violates cell invariant",
                        "MUT-BORROW release_write invariant",
                    )
                    continue
                bc.val = new_rec
                bc.writer = None
                bc.state = "Idle"
                del guard_owners[gname]
                environments.pop(gname, None)
                bc.record_step(release, gid)

            elif op == "consume_verdict":
                vname = str(args.get("verdict", ""))
                if vname not in pending_verdicts:
                    fail("borrow-invalid-verdict", f"{vname}: no pending verdict", "MUT-EXIT verdict identity")
                    continue
                pending_verdicts.remove(vname)

            elif op == "silent_promote_failed":
                vname = str(args.get("verdict", "borrow_or_capacity_err"))
                fail(
                    "exit-silent-failed-promotion",
                    f"{vname}: silent promotion of BorrowConflict/CapacityExhausted to Failed violates outcome policy",
                    "MUT-EXIT task outcome policy",
                )

            elif op == "init_packet":
                pname = str(args.get("packet", "pkt0"))
                identity = args.get("cell_id", len(packets) + 1)
                event = args.get("event_id", 1)
                if type(identity) is not int or identity < 0 or type(event) is not int or event < 0:
                    fail("snapshot-invalid-identity", "expected natural cell and event identities", "MUT-SNAPSHOT")
                    continue
                if pname in packets or any(other.cell_id == identity for other in packets.values()):
                    fail("snapshot-duplicate-packet", f"{pname}: packet name or identity reused", "MUT-SNAPSHOT fresh packet")
                    continue
                payload = _as_int_tuple(args.get("payload"))
                backing = args.get("backing", payload)
                if not _packet_bytes(backing) or tuple(backing[:len(payload)]) != payload:
                    fail("snapshot-invalid-backing", f"{pname}: backing must begin with the initialized payload", "MUT-SNAPSHOT")
                    continue
                if any(type(args.get(k, False)) is not bool for k in ("published", "writer_live")):
                    fail("publish-invalid-mode", f"{pname}: expected Boolean publication flags", "MUT-PUBLISH")
                    continue
                if _as_bool(args.get("writer_live")) and _as_bool(args.get("published")):
                    fail("publish-writer-live", f"{pname}: writer cannot coexist with publication", "MUT-PUBLISH")
                    continue
                packets[pname] = _PacketState(
                    name=pname,
                    cell_id=identity,
                    event_id=event,
                    length=len(payload),
                    backing=tuple(backing),
                    published=_as_bool(args.get("published"), False),
                    writer_live=_as_bool(args.get("writer_live"), False),
                )

            elif op == "take_snapshot":
                pname = str(args.get("packet", "pkt0"))
                sname = str(args.get("snapshot", "snap0"))
                pkt = packets.get(pname)
                if pkt is None:
                    fail("snapshot-unknown-packet", f"unknown packet {pname!r}", "MUT-SNAPSHOT")
                    continue
                if pkt.writer_live:
                    fail("snapshot-current-under-writer", f"{pname}: snapshot lacks exclusion", "MUT-SNAPSHOT exclusion")
                    continue
                if sname in snapshots:
                    fail("snapshot-duplicate", f"{sname}: historical binding already exists", "MUT-SNAPSHOT immutable history")
                    continue
                pkt.inspect(args)
                snapshots[sname] = observe(pkt)

            elif op == "replace_packet":
                pname = str(args.get("packet", "pkt0"))
                pkt = packets.get(pname)
                if pkt is None:
                    fail("snapshot-unknown-packet", f"unknown packet {pname!r}", "MUT-SNAPSHOT")
                    continue
                if pkt.published or pkt.active:
                    fail("snapshot-replace-published", f"{pname}: replacement requires quiescent reclaim", "MUT-PUBLISH")
                    continue
                payload = _as_int_tuple(args.get("payload"))
                if len(payload) > len(pkt.backing):
                    fail("snapshot-backing-capacity", f"{pname}: replacement exceeds fixed backing", "MUT-SNAPSHOT representation")
                    continue
                pkt.event_id += 1
                pkt.length = len(payload)
                pkt.backing = payload + pkt.backing[pkt.length:]
                pkt.trace.append(_PublicationAction("StorePayload", payload=payload))
                packet_edits.append((pkt.cell_id, pkt.payload))

            elif op == "read_snapshot":
                sname = str(args.get("snapshot", "snap0"))
                idx = _as_int(args.get("index"), 0)
                snap = snapshots.get(sname)
                if snap is None or idx < 0 or idx >= len(snap.payload):
                    fail(
                        "snapshot-index-out-of-bounds",
                        f"{sname}: snapshot index {idx} out of bounds",
                        "MUT-SNAPSHOT bound",
                    )
                    continue
                snap_checks.append(_SnapshotCheck(snap, observe(packets[snap.packet]), idx, op))

            elif op in ("read_current", "copy_nonatomic_payload"):
                pname = str(args.get("packet", "pkt0"))
                idx = _as_int(args.get("index"), 0) if op == "read_current" else 0
                pkt = packets.get(pname)
                if pkt is None:
                    fail("snapshot-unknown-packet", f"unknown packet {pname!r}", "MUT-SNAPSHOT")
                    continue
                if pkt.writer_live:
                    fail(
                        "snapshot-current-under-writer" if op == "read_current" else "snapshot-nonatomic-copy-under-writer",
                        f"{pname}: current read under live writer lacks exclusion",
                        "MUT-SNAPSHOT exclusion",
                    )
                    continue
                if op == "read_current" and (idx < 0 or idx >= len(pkt.payload)):
                    fail(
                        "snapshot-current-bound-invalidated",
                        f"{pname}: current index {idx} invalidated after length change to {len(pkt.payload)}",
                        "MUT-SNAPSHOT fresh bound and resource predicate",
                    )
                    continue
                current = observe(pkt)
                snap = snapshots.get(str(args["snapshot"])) if "snapshot" in args else current
                if snap is None or snap.cell_id != current.cell_id:
                    fail("snapshot-wrong-packet", f"{pname}: missing snapshot for this packet", "MUT-SNAPSHOT identity")
                    continue
                if snap.event_id != current.event_id:
                    fail("snapshot-current-stale", f"{pname}: packet was replaced since the observation", "MUT-SNAPSHOT agreement")
                    continue
                destination: tuple[int, ...] | None = None
                if op == "copy_nonatomic_payload":
                    supplied = args.get("destination")
                    if not _packet_bytes(supplied):
                        fail("snapshot-invalid-destination", f"{pname}: expected initialized destination bytes", "MUT-SNAPSHOT copy")
                        continue
                    destination = tuple(supplied)
                    if len(destination) < len(pkt.payload):
                        fail("snapshot-copy-capacity", f"{pname}: destination too short for packet", "MUT-SNAPSHOT copy")
                        continue
                    packet_copies.append([*pkt.payload, *destination[len(pkt.payload):]])
                pkt.inspect(args)
                snap_checks.append(_SnapshotCheck(snap, current, idx, op, destination))

            elif op == "record_snapshot_comparison":
                sname = str(args.get("snapshot", "snap0"))
                pname = str(args.get("packet", "pkt0"))
                idx = _as_int(args.get("index"), 0)
                snap = snapshots.get(sname)
                pkt = packets.get(pname)
                if snap is None or pkt is None:
                    fail("snapshot-unknown", "missing snapshot or packet", "MUT-SNAPSHOT")
                    continue
                if pkt.cell_id != snap.cell_id:
                    fail("snapshot-wrong-packet", f"{pname}: snapshot belongs to another packet", "MUT-SNAPSHOT identity")
                    continue
                if pkt.writer_live:
                    fail("snapshot-current-under-writer", f"{pname}: comparison lacks exclusion", "MUT-SNAPSHOT exclusion")
                    continue
                if idx < 0 or idx >= len(snap.payload):
                    fail("snapshot-index-out-of-bounds", f"{sname}: invalid snapshot index {idx}", "MUT-SNAPSHOT")
                    continue
                if idx < len(pkt.payload):
                    fail("snapshot-expected-current-invalidation", f"{pname}: expected index {idx} to be invalidated", "MUT-SNAPSHOT")
                    continue
                pkt.inspect(args)
                snap_checks.append(_SnapshotCheck(snap, observe(pkt), idx, op))

            elif op == "publish_spsc":
                pname = str(args.get("packet", "pkt0"))
                pkt = packets.get(pname)
                if pkt is None:
                    fail("publish-unknown-packet", f"unknown packet {pname!r}", "MUT-PUBLISH")
                    continue
                if pkt.published:
                    fail("publish-already-published", f"{pname}: publication already consumed writing", "MUT-PUBLISH")
                    continue
                pkt.writer_live = False
                pkt.published = True
                pkt.trace.append(_PublicationAction("PublishPayload"))

            elif op in ("spsc_acquire_reader", "spsc_acquire_dma", "spsc_release_reader", "spsc_release_dma"):
                pname = str(args.get("packet", "pkt0"))
                dma = op in ("spsc_acquire_dma", "spsc_release_dma")
                ticket_name = str(args.get("holder" if dma else "reader", "d0" if dma else "r0"))
                key = (dma, ticket_name)
                kind = "dma" if dma else "reader"
                pkt = packets.get(pname)
                if pkt is None or not pkt.published:
                    fail("publish-not-published", f"{pname}: {kind} access before publication", "MUT-PUBLISH")
                    continue
                if op in ("spsc_acquire_reader", "spsc_acquire_dma"):
                    if key in pkt.active or key in pkt.retired:
                        fail(f"publish-duplicate-{kind}", f"{pname}: reused {kind} ticket {ticket_name!r}", "MUT-PUBLISH")
                        continue
                    ticket = 2 * (len(pkt.active) + len(pkt.retired)) + int(dma)
                    pkt.active[key] = ticket
                    pkt.trace.append(_PublicationAction("AcquirePayload", ticket))
                else:
                    if key not in pkt.active:
                        fail(f"publish-unknown-{kind}", f"{pname}: unknown {kind} ticket {ticket_name!r}", "MUT-PUBLISH")
                        continue
                    ticket = pkt.active.pop(key)
                    pkt.retired[key] = ticket
                    pkt.trace.append(_PublicationAction("ReleasePayload", ticket))

            elif op == "spsc_reclaim_write":
                pname = str(args.get("packet", "pkt0"))
                pkt = packets.get(pname)
                if pkt is None:
                    fail("publish-unknown-packet", f"unknown packet {pname!r}", "MUT-PUBLISH")
                    continue
                if not pkt.published:
                    fail("publish-not-published", f"{pname}: no publication to reclaim", "MUT-PUBLISH")
                    continue
                if pkt.active:
                    fail(
                        "publish-early-reclaim-active-holders",
                        f"{pname}: cannot reclaim write while readers/DMA holders remain active",
                        "MUT-PUBLISH reader/DMA quiescence",
                    )
                    continue
                pkt.published = False
                pkt.writer_live = True
                pkt.trace.append(_PublicationAction("ReclaimPayload"))

            elif op in ("check_dup", "check_share", "check_dispose", "check_suspend", "check_transfer", "check_capture"):
                try:
                    node = _parse_resource(args.get("resource"))
                except (TypeError, ValueError) as error:
                    fail("share-invalid-resource", str(error), "MUT-SHARE complete resource shape")
                    continue
                if op == "check_dup" and not _resource_dup(node):
                    if _resource_has_cell(node):
                        fail(
                            "share-dup-rejects-captured-owner",
                            "callback/closure transitively captures cell/owner and fails Dup regardless of grade",
                            "MUT-SHARE transitive Dup",
                        )
                    else:
                        fail(
                            "share-dup-rejected",
                            "resource is not transitively duplicable",
                            "MUT-SHARE transitive Dup",
                        )
                elif op == "check_share" and not _resource_share(node):
                    if _resource_has_cap_or_frame_or_loan(node):
                        fail(
                            "share-rejects-capability-or-frame",
                            "Share rejects capabilities, mutable capabilities, frames, exclusive loans, and local/borrow cells",
                            "MUT-SHARE transitive Share",
                        )
                    else:
                        fail("share-rejected", "resource is not Share-eligible", "MUT-SHARE")
                elif op == "check_dispose" and not _resource_dispose(node):
                    fail(
                        "share-dispose-forbids-open-obligation",
                        "Dispose rejects open debts or live guards",
                        "MUT-SHARE transitive Dispose",
                    )
                elif op == "check_suspend" and not _resource_suspend(node):
                    fail(
                        "share-suspend-rejected",
                        "Suspend rejects open debts, live guards, or exclusive loans",
                        "MUT-SHARE transitive Suspend",
                    )
                elif op == "check_transfer" and not _resource_transfer(node):
                    fail(
                        "share-transfer-rejected",
                        "Transfer requires closed state without guards, loans, local cells or capabilities",
                        "MUT-SHARE transitive Transfer",
                    )
                else:
                    resource_checks.append((op.removeprefix("check_"), node))

            elif op == "init_count_cell":
                cname = str(args.get("cell", "cc0"))
                gen = _as_int(args.get("generation"), 1)
                cid = _as_int(args.get("cell_id"), len(count_cells) + 1)
                amount = _as_int(args.get("committed"), 0)
                if cname in count_cells or any(c.cell_id == cid for c in count_cells.values()):
                    fail("count-duplicate-cell", "a live counter cannot be reinitialized", "MUT-ATOMIC")
                    continue
                if not (0 <= gen < 1 << 32 and 0 <= cid < 1 << 32 and 0 <= amount <= U64_MAX):
                    fail("count-invalid-representation", "expected u32 identity and generation with u64 total", "MUT-ATOMIC")
                    continue
                count_cells[cname] = _CountCellState(
                    name=cname,
                    cell_id=cid,
                    generation=gen,
                    committed=amount,
                    initial_generation=gen,
                )

            elif op == "issue_handle":
                cname = str(args.get("cell", "cc0"))
                hname = str(args.get("handle", "h0"))
                cc = count_cells.get(cname)
                if cc is None:
                    fail("count-unknown-cell", f"unknown count cell {cname!r}", "MUT-ATOMIC")
                    continue
                handles[hname] = _CountHandleState(
                    name=hname,
                    cell_id=cc.cell_id,
                    generation=cc.generation,
                    index=_as_int(args.get("index"), 0),
                )

            elif op == "issue_allowance":
                cname = str(args.get("cell", "cc0"))
                req = _as_int(args.get("req"), 1)
                amount = _as_int(args.get("amount"), 0)
                cc = count_cells.get(cname)
                if cc is None:
                    fail("count-unknown-cell", f"unknown count cell {cname!r}", "MUT-ATOMIC")
                    continue
                if amount < 0:
                    fail("count-negative-allowance", "allowance must be nonnegative", "MUT-ATOMIC")
                    continue
                if not 0 <= req < 1 << 32:
                    fail("count-invalid-request", "expected u32 request identity", "MUT-ATOMIC")
                    continue
                if req in cc.allowances or req in cc.committed_reqs or req in cc.cancelled_reqs:
                    fail("count-duplicate-request", f"duplicate request id {req}", "MUT-ATOMIC")
                    continue
                if len(cc.allowances) + len(cc.committed_reqs) + len(cc.cancelled_reqs) >= 8:
                    fail("count-request-capacity", "all eight request slots are reserved", "MUT-ATOMIC")
                    continue
                outstanding = sum(cc.allowances.values())
                if cc.committed + outstanding + amount > U64_MAX:
                    fail(
                        "count-u64-overflow",
                        f"{cname}: committed ({cc.committed}) + outstanding ({outstanding}) + {amount} exceeds U64_MAX",
                        "MUT-ATOMIC U64_MAX conservation",
                    )
                    continue
                cc.allowances[req] = amount

            elif op == "check_below_limit":
                cname = str(args.get("cell", "cc0"))
                cc = count_cells.get(cname)
                if cc is not None:
                    historical_loads[cname] = cc.committed

            elif op == "commit_add":
                cname = str(args.get("cell", "cc0"))
                hname = str(args.get("handle", "h0"))
                req = _as_int(args.get("req"), 1)
                cc = count_cells.get(cname)
                h = handles.get(hname)
                if cc is None:
                    fail("count-unknown-cell", f"unknown count cell {cname!r}", "MUT-ATOMIC")
                    continue
                if h is None or h.cell_id != cc.cell_id or h.generation != cc.generation:
                    fail(
                        "count-stale-generation-handle",
                        f"{cname}: handle {hname!r} fails generation/rights retirement premise (even with matching scalar index)",
                        "MUT-PUBLISH / R-12-099 generation retirement",
                    )
                    continue
                if req in cc.committed_reqs:
                    fail(
                        "count-double-consume-addonce",
                        f"{cname}: AddOnce token for req={req} already consumed",
                        "MUT-ATOMIC linear AddOnce consumption",
                    )
                    continue
                if req not in cc.allowances:
                    fail(
                        "count-unbudgeted-add",
                        f"{cname}: commit_add without AddOnce allowance (historical load cannot exclude concurrent overflow)",
                        "MUT-ATOMIC AddOnce conservation",
                    )
                    continue
                amt = cc.allowances.pop(req)
                cc.committed += amt
                cc.committed_reqs.add(req)
                cc.commit_order.append((req, amt, h.index))

            elif op == "cancel_precommit":
                cname = str(args.get("cell", "cc0"))
                req = _as_int(args.get("req"), 1)
                cc = count_cells.get(cname)
                if cc is None:
                    fail("count-unknown-cell", f"unknown count cell {cname!r}", "MUT-EXIT")
                    continue
                if req in cc.committed_reqs:
                    if _as_bool(args.get("expect_cancelled"), False):
                        fail(
                            "exit-postcommit-too-late",
                            f"{cname}: req={req} already committed; postcommit cancel must return too_late without decrement",
                            "MUT-EXIT / R-12-097 postcommit too_late",
                        )
                    continue
                if req in cc.allowances:
                    del cc.allowances[req]
                    cc.cancelled_reqs.add(req)
                elif _as_bool(args.get("expect_cancelled"), False):
                    fail("count-request-not-live", "no pending allowance to cancel", "MUT-EXIT")

            elif op == "retire_generation":
                cname = str(args.get("cell", "cc0"))
                cc = count_cells.get(cname)
                if cc is None:
                    fail("count-unknown-cell", f"unknown count cell {cname!r}", "MUT-PUBLISH")
                    continue
                if cc.allowances:
                    fail(
                        "count-retire-with-live-allowances",
                        f"{cname}: cannot retire generation with outstanding allowances",
                        "MUT-PUBLISH generation quiescence",
                    )
                    continue
                if cc.generation == (1 << 32) - 1:
                    fail("count-generation-exhausted", "counter generation cannot wrap", "MUT-PUBLISH")
                    continue
                cc.retired_gens.add(cc.generation)
                cc.generation += 1
                cc.committed = 0
                cc.committed_reqs.clear()
                cc.cancelled_reqs.clear()

            elif op == "lower_atomic":
                inst = args.get("instruction")
                if inst != "AMOADD.d" or args.get("aq", False) is not False or args.get("rl", False) is not False:
                    fail(
                        "atomic-unsupported-lowering",
                        f"unsupported counter lowering {inst!r}, requires AMOADD.d with aq and rl clear",
                        "MUT-ATOMIC exact-op lowering",
                    )

            elif op == "check_manifest_join":
                raw_grants = args.get("grants", ())
                grants: list[GrantDecl] = []
                if isinstance(raw_grants, (list, tuple)):
                    for g in raw_grants:
                        if isinstance(g, Mapping):
                            acc_raw = str(g.get("access", "non_atomic"))
                            acc: Literal["non_atomic", "atomic"] = (
                                "atomic" if acc_raw == "atomic" else "non_atomic"
                            )
                            grants.append(
                                GrantDecl(
                                    component=str(g.get("component", "c")),
                                    footprint=str(g.get("footprint", "fp")),
                                    access=acc,
                                )
                            )
                by_fp: dict[str, list[GrantDecl]] = {}
                for g in grants:
                    by_fp.setdefault(g.footprint, []).append(g)
                for fp, group in by_fp.items():
                    non_atomic_comps = {g.component for g in group if g.access == "non_atomic"}
                    if len(non_atomic_comps) > 1:
                        fail(
                            "manifest-overlapping-nonatomic-grants",
                            f"footprint {fp!r} has overlapping non-atomic grants across {sorted(non_atomic_comps)}",
                            "R-05-096b manifest join",
                        )

            elif op == "register_child":
                ch_name = str(args.get("child", "child0"))
                raw_st = str(args.get("status", "running"))
                status: Literal["pending", "running", "committed", "cancelled", "err", "failed"] = (
                    raw_st
                    if raw_st in ("pending", "running", "committed", "cancelled", "err", "failed")
                    else "running"
                )
                children[ch_name] = _ChildState(name=ch_name, status=status)

            elif op == "join_child":
                ch_name = str(args.get("child", "child0"))
                ch = children.get(ch_name)
                if ch is not None:
                    ch.joined = True

            elif op == "parent_reuse_buffer":
                ch_name = str(args.get("child", "child0"))
                ch = children.get(ch_name)
                if ch is not None and not ch.joined:
                    fail(
                        "exit-pre-join-parent-reuse",
                        f"parent cannot reuse buffer before joining child {ch_name!r}",
                        "MUT-EXIT terminal join before reuse",
                    )

            elif op == "check_exit":
                raw_k = str(args.get("kind", "return"))
                ekind: ExitKind = (
                    raw_k
                    if raw_k
                    in (
                        "return",
                        "break",
                        "continue",
                        "propagate_err",
                        "await",
                        "cancel",
                        "suspend",
                        "discard",
                    )
                    else "return"
                )
                open_cells = [c.name for c in local_cells.values() if c.mask == "Open"]
                if open_cells:
                    fail(
                        "exit-open-invariant-debt",
                        f"cannot perform {ekind} while CloseDebt is open on {open_cells}",
                        "MUT-EXIT closed-invariant requirement",
                    )
                    continue
                if guard_owners:
                    fail(
                        "exit-open-borrow-guard",
                        f"cannot perform {ekind} while borrow guards {sorted(guard_owners)} remain open",
                        "MUT-EXIT guard closure",
                    )
                    continue
                if ekind in ("await", "cancel", "suspend", "discard"):
                    unretired = [
                        (c.name, sorted(c.allowances))
                        for c in count_cells.values()
                        if c.allowances
                    ]
                    if unretired:
                        fail(
                            "exit-unretired-allowance",
                            f"cannot perform {ekind} with unretired AddOnce allowances {unretired}",
                            "MUT-EXIT allowance retirement",
                        )
                        continue
                unjoined = [c.name for c in children.values() if not c.joined]
                if ekind in ("return", "propagate_err", "cancel") and unjoined:
                    fail(
                        "exit-unjoined-child",
                        f"cannot perform {ekind} with unjoined children {unjoined}",
                        "MUT-EXIT child terminal join",
                    )
                    continue
                if pending_verdicts:
                    fail(
                        "exit-unconsumed-verdict",
                        f"missing mandatory verdict elimination for {sorted(pending_verdicts)}",
                        "MUT-EXIT mandatory verdict elimination",
                    )
                    continue
                checked_exits.append(ekind)

            else:
                fail("unknown-op", f"unsupported mutation protocol op {op!r}", "protocol schema")

        if not diags and guard_owners:
            fail("exit-open-borrow-guard", f"unreleased guards {sorted(guard_owners)}", "MUT-EXIT guard closure")
        if not diags and pending_verdicts:
            fail("exit-unconsumed-verdict", f"unconsumed verdicts {sorted(pending_verdicts)}", "MUT-EXIT verdict elimination")
        accepted = not diags
        gallina = ""
        if accepted and scenario.compile_gallina:
            gallina = self._emit_gallina(
                scenario_name=scenario.name,
                local_cells=local_cells,
                borrow_cells=borrow_cells,
                snap_checks=snap_checks,
                packets=packets,
                packet_edits=packet_edits,
                count_cells=count_cells,
                handles=handles,
                resource_checks=resource_checks,
                checked_exits=checked_exits,
                verified_ops=verified_ops,
            )

        return MutationVerdict(
            name=scenario.name,
            accepted=accepted,
            diagnostics=tuple(diags),
            emitted_gallina=gallina,
            summary={
                "ops_count": len(verified_ops),
                "local_cells": sorted(local_cells),
                "borrow_cells": sorted(borrow_cells),
                "guarded_profiles": guarded_profiles,
                "packet_copies": packet_copies,
                "packet_slots": {
                    name: {"backing": list(pkt.backing), "length": pkt.length, "event": pkt.event_id,
                           "published": pkt.published, "writer_live": pkt.writer_live,
                           "active": sorted(pkt.active.values()), "retired": sorted(pkt.retired.values())}
                    for name, pkt in packets.items()
                },
                "count_cells": {k: v.committed for k, v in count_cells.items()},
                "checked_exits": checked_exits,
            },
        )

    def _emit_gallina(
        self,
        *,
        scenario_name: str,
        local_cells: Mapping[str, _LocalCellState],
        borrow_cells: Mapping[str, _BorrowCellState],
        snap_checks: Sequence[_SnapshotCheck],
        packets: Mapping[str, _PacketState],
        packet_edits: Sequence[tuple[int, tuple[int, ...]]],
        count_cells: Mapping[str, _CountCellState],
        handles: Mapping[str, _CountHandleState],
        resource_checks: Sequence[tuple[str, ResourceNode]],
        checked_exits: Sequence[ExitKind],
        verified_ops: Sequence[str],
    ) -> str:
        mod_name = _sanitize_gallina_identifier(scenario_name)
        lines: list[str] = [
            # REUSE-IgnoreStart
            "(* SPDX-License-Identifier: Apache-2.0 *)",
            # REUSE-IgnoreEnd
            "From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.BinNat Lia.",
            "Import ListNotations.",
            "Require Import mutation_cell_laws.",
            f"Module MutationProtocol_{mod_name}.",
            f"Definition protocol_step_count : nat := {len(verified_ops)}.",
        ]
        proved_targets: list[tuple[str, str]] = []

        def emit_thm(thm_name: str, prop_expr: str, body: Sequence[str]) -> None:
            lines.append(f"Theorem {thm_name} :")
            lines.append(f"  {prop_expr}.")
            lines.extend(body)
            lines.append("Qed.")
            proved_targets.append((thm_name, f"({prop_expr})"))

        for cname, lc in local_cells.items():
            cid_ident = _sanitize_gallina_identifier(cname)
            clauses_term = _render_clauses(lc.clauses)
            lines.append(f"Definition clauses_{cid_ident} : list MutationCellLaws.Clause := {clauses_term}.")
            se = "true" if lc.supports_empty else "false"
            for idx, (r0, scope, lifted, r1) in enumerate(lc.open_close_trace):
                c0 = (
                    f"(MutationCellLaws.mkLocalCell {lc.cell_id} {se} "
                    f"MutationCellLaws.MaskClosed (MutationCellLaws.CellFull {_render_cell_record(r0)}))"
                )
                lifted_term = _render_nat_list(lifted)
                c_open = (
                    f"(MutationCellLaws.mkLocalCell {lc.cell_id} {se} "
                    f"(MutationCellLaws.MaskOpen {scope} {lifted_term}) (MutationCellLaws.CellFull {_render_cell_record(r0)}))"
                )
                debt = f"(MutationCellLaws.mkCloseDebt {lc.cell_id} {scope} {lifted_term})"
                c_mid = (
                    f"(MutationCellLaws.mkLocalCell {lc.cell_id} {se} "
                    f"(MutationCellLaws.MaskOpen {scope} {lifted_term}) (MutationCellLaws.CellFull {_render_cell_record(r1)}))"
                )
                c_closed = (
                    f"(MutationCellLaws.mkLocalCell {lc.cell_id} {se} "
                    f"MutationCellLaws.MaskClosed (MutationCellLaws.CellFull {_render_cell_record(r1)}))"
                )
                emit_thm(
                    f"cell_{cid_ident}_open_close_{idx}",
                    (
                        f"MutationCellLaws.lc_mask {c_closed} = MutationCellLaws.MaskClosed /\\ "
                        f"MutationCellLaws.lc_content {c_closed} = MutationCellLaws.CellFull {_render_cell_record(r1)} /\\ "
                        f"MutationCellLaws.all_clauses_hold_b clauses_{cid_ident} {_render_cell_record(r1)} = true"
                    ),
                    [
                        "Proof.",
                        "  exact (MutationCellLaws.mut_cell_open_close_preserves_inv",
                        f"    clauses_{cid_ident} {c0} {scope} {lifted_term} {_render_cell_record(r0)}",
                        f"    {c_open} {debt} {c_mid} {_render_cell_record(r1)} {c_closed}",
                        "    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).",
                    ],
                )
            for idx, (r_old, r_new) in enumerate(lc.replace_trace):
                c_before = (
                    f"(MutationCellLaws.mkLocalCell {lc.cell_id} {se} "
                    f"MutationCellLaws.MaskClosed (MutationCellLaws.CellFull {_render_cell_record(r_old)}))"
                )
                c_after = (
                    f"(MutationCellLaws.mkLocalCell {lc.cell_id} {se} "
                    f"MutationCellLaws.MaskClosed (MutationCellLaws.CellFull {_render_cell_record(r_new)}))"
                )
                mres = f"(MutationCellLaws.mkMoveResult {c_after} {_render_cell_record(r_old)} 0 1 1 0)"
                emit_thm(
                    f"cell_{cid_ident}_replace_{idx}",
                    (
                        f"MutationCellLaws.mr_displaced {mres} = {_render_cell_record(r_old)} /\\ "
                        f"MutationCellLaws.lc_content (MutationCellLaws.mr_cell {mres}) = MutationCellLaws.CellFull {_render_cell_record(r_new)} /\\ "
                        f"MutationCellLaws.all_clauses_hold_b clauses_{cid_ident} {_render_cell_record(r_new)} = true /\\ "
                        f"MutationCellLaws.mr_copies_in_cell_old {mres} + MutationCellLaws.mr_copies_returned_old {mres} = 1 /\\ "
                        f"MutationCellLaws.mr_copies_in_cell_new {mres} + MutationCellLaws.mr_copies_returned_new {mres} = 1 /\\ "
                        f"MutationCellLaws.mr_copies_in_cell_old {mres} = 0 /\\ "
                        f"MutationCellLaws.mr_copies_returned_old {mres} = 1 /\\ "
                        f"MutationCellLaws.mr_copies_in_cell_old {mres} + MutationCellLaws.mr_copies_returned_old {mres} <> 2"
                    ),
                    [
                        "Proof.",
                        "  exact (MutationCellLaws.mut_cell_replace_moves_once",
                        f"    clauses_{cid_ident} {c_before} {_render_cell_record(r_old)} {_render_cell_record(r_new)} {mres}",
                        "    eq_refl eq_refl).",
                    ],
                )

        for cname, bc in borrow_cells.items():
            b_ident = _sanitize_gallina_identifier(cname)
            lines.append(
                f"Definition borrow_init_{b_ident} : MutationCellLaws.BorrowCell := "
                f"MutationCellLaws.mkBorrowCell (MutationCellLaws.BIdle {_render_cell_record(bc.initial_val)}) "
                f"{bc.max_readers} 1."
            )
            cur_st_expr = f"(MutationCellLaws.BIdle {_render_cell_record(bc.initial_val)})"
            cur_nid = 1
            max_r = bc.max_readers
            for idx, event in enumerate(bc.trace):
                kind, st_name, gid, nid = event.op, event.state, event.guard, event.next_id
                rec, readers, writer = event.record, event.readers, event.writer
                prev_cell = f"(MutationCellLaws.mkBorrowCell {cur_st_expr} {max_r} {cur_nid})"
                if st_name == "Idle":
                    next_st_expr = f"(MutationCellLaws.BIdle {_render_cell_record(rec)})"
                elif st_name == "Readers":
                    next_st_expr = f"(MutationCellLaws.BReaders {_render_cell_record(rec)} {_render_nat_list(readers)})"
                else:
                    w_val = writer if writer is not None else 0
                    next_st_expr = f"(MutationCellLaws.BWriter {_render_cell_record(rec)} {w_val})"
                if kind == "observe_field" and event.index is not None:
                    emit_thm(
                        f"borrow_{b_ident}_step_{idx}_observe_field",
                        f"MutationCellLaws.borrow_observe_field {prev_cell} {gid} {event.index} = Some {_render_field(rec.fields[event.index])}",
                        ["Proof. reflexivity."],
                    )
                    continue
                if kind in ("observe_read", "observe_read_aux"):
                    projection, observed = ("cr_val", rec.val) if kind == "observe_read" else ("cr_aux", rec.aux)
                    emit_thm(
                        f"borrow_{b_ident}_step_{idx}_observation",
                        f"match MutationCellLaws.bc_state {prev_cell} with "
                        f"| MutationCellLaws.BReaders r gs => if MutationCellLaws.mem_nat {gid} gs "
                        f"then Some (MutationCellLaws.{projection} r) else None | _ => None end = Some {observed}",
                        ["Proof. reflexivity."],
                    )
                    continue
                if kind in ("try_read", "try_write", "release_read", "release_write", "release_write_val", "release_write_aux", "write_field", "close_writer"):
                    next_cell = f"(MutationCellLaws.mkBorrowCell {next_st_expr} {max_r} {nid})"
                    guard = f"(Some {gid})" if kind.startswith("try_") else "None"
                    if kind == "write_field" and event.index is not None:
                        invocation = f"borrow_write_field {prev_cell} {gid} {event.index} {_render_field(rec.fields[event.index])}"
                    elif kind == "close_writer":
                        invocation = f"borrow_close_writer {_render_clauses(bc.clauses)} {prev_cell} {gid}"
                    elif kind == "release_write":
                        invocation = f"borrow_release_write {_render_clauses(bc.clauses)} {prev_cell} {gid} {_render_cell_record(rec)}"
                    elif kind in ("release_write_val", "release_write_aux"):
                        aux, written = ("true", rec.aux) if kind == "release_write_aux" else ("false", rec.val)
                        invocation = f"borrow_release_write_field {_render_clauses(bc.clauses)} {prev_cell} {gid} {aux} {written}"
                    elif kind == "release_read":
                        invocation = f"borrow_release_read {prev_cell} {gid}"
                    else:
                        invocation = f"borrow_{kind} {prev_cell}"
                    emit_thm(
                        f"borrow_{b_ident}_step_{idx}_{kind}",
                        f"MutationCellLaws.{invocation} = MutationCellLaws.BOk {next_cell} {guard}",
                        ["Proof. reflexivity."],
                    )
                if kind == "try_write_conflict":
                    thm = f"borrow_{b_ident}_step_{idx}_write_conflict"
                    if st_name == "Readers":
                        emit_thm(
                            thm,
                            f"MutationCellLaws.borrow_try_write {prev_cell} = MutationCellLaws.BBorrowConflict",
                            [
                                "Proof.",
                                f"  exact (proj1 (MutationCellLaws.mut_borrow_readers_exclude_writer {prev_cell} {_render_cell_record(rec)} {_render_nat_list(readers)} eq_refl)).",
                            ],
                        )
                    else:
                        w_id = writer if writer is not None else 0
                        emit_thm(
                            thm,
                            f"MutationCellLaws.borrow_try_write {prev_cell} = MutationCellLaws.BBorrowConflict",
                            [
                                "Proof.",
                                f"  exact (proj1 (proj2 (MutationCellLaws.mut_borrow_writer_excludes_all {prev_cell} {_render_cell_record(rec)} {w_id} 0 eq_refl))).",
                            ],
                        )
                elif kind == "try_read_conflict":
                    w_id = writer if writer is not None else 0
                    emit_thm(
                        f"borrow_{b_ident}_step_{idx}_read_conflict",
                        f"MutationCellLaws.borrow_try_read {prev_cell} = MutationCellLaws.BBorrowConflict",
                        [
                            "Proof.",
                            f"  exact (proj1 (MutationCellLaws.mut_borrow_writer_excludes_all {prev_cell} {_render_cell_record(rec)} {w_id} 0 eq_refl)).",
                        ],
                    )
                elif kind == "try_read_capacity":
                    emit_thm(
                        f"borrow_{b_ident}_step_{idx}_capacity",
                        f"MutationCellLaws.borrow_try_read {prev_cell} = MutationCellLaws.BCapacityExhausted",
                        ["Proof. reflexivity."],
                    )
                elif kind == "release_read" and st_name == "Idle" and len(readers) == 0:
                    emit_thm(
                        f"borrow_{b_ident}_step_{idx}_idle",
                        f"MutationCellLaws.bc_state (MutationCellLaws.mkBorrowCell {next_st_expr} {max_r} {nid}) = MutationCellLaws.BIdle {_render_cell_record(rec)}",
                        ["Proof. reflexivity."],
                    )
                elif st_name == "Idle":
                    emit_thm(
                        f"borrow_{b_ident}_step_{idx}_wf",
                        f"MutationCellLaws.borrow_wf (MutationCellLaws.mkBorrowCell {next_st_expr} {max_r} {nid})",
                        ["Proof. exact I."],
                    )
                elif st_name == "Writer":
                    emit_thm(
                        f"borrow_{b_ident}_step_{idx}_wf",
                        f"MutationCellLaws.borrow_wf (MutationCellLaws.mkBorrowCell {next_st_expr} {max_r} {nid})",
                        ["Proof. unfold MutationCellLaws.borrow_wf; cbn; lia."],
                    )
                else:
                    emit_thm(
                        f"borrow_{b_ident}_step_{idx}_wf",
                        f"MutationCellLaws.borrow_wf (MutationCellLaws.mkBorrowCell {next_st_expr} {max_r} {nid})",
                        [
                            "Proof.",
                            "  unfold MutationCellLaws.borrow_wf; cbn.",
                            "  repeat split.",
                            "  - discriminate.",
                            "  - lia.",
                            "  - repeat constructor; intro Hin; cbn in Hin; intuition lia.",
                            "  - intros g Hg; cbn in Hg; intuition lia.",
                        ],
                    )
                cur_st_expr = next_st_expr
                cur_nid = nid

        if packets:
            edits = "; ".join(f"({cell}, {_render_nat_list(xs)})" for cell, xs in packet_edits)
            lines.append(f"Definition packet_edits : list MutationCellLaws.PacketEdit := [{edits}].")
        for packet in packets.values():
            cid = packet.cell_id
            final = packet.slot()
            actions = "; ".join(map(_render_publication_action, packet.trace))
            lines.extend([
                f"Definition start_{cid} := {_render_packet_slot(packet.initial)}.",
                f"Definition steps_{cid} : list MutationCellLaws.PublicationAction := [{actions}].",
                f"Definition end_{cid} := {_render_packet_slot(final)}.",
            ])
            emit_thm(
                f"publication_run_{cid}",
                f"MutationCellLaws.publication_run start_{cid} steps_{cid} = Some end_{cid}",
                ["Proof. reflexivity."],
            )
            emit_thm(
                f"publication_edits_{cid}",
                f"MutationCellLaws.publication_edits {cid} steps_{cid} = "
                f"filter (fun e => Nat.eqb {cid} (fst e)) packet_edits",
                ["Proof. reflexivity."],
            )
            before = f"(MutationCellLaws.slot_data start_{cid})"
            after = f"(MutationCellLaws.slot_data end_{cid})"
            emit_thm(
                f"publication_frame_{cid}",
                f"MutationCellLaws.storage_valid {after} /\\ "
                f"length (MutationCellLaws.storage_bytes {after}) = length (MutationCellLaws.storage_bytes {before}) /\\ "
                f"MutationCellLaws.stored_packet {cid} {after} = "
                f"MutationCellLaws.packet_after (MutationCellLaws.stored_packet {cid} {before}) "
                f"packet_edits /\\ (MutationCellLaws.snapshot_matches_current "
                f"(MutationCellLaws.observe_packet (MutationCellLaws.stored_packet {cid} {before})) "
                f"(MutationCellLaws.stored_packet {cid} {after}) <-> MutationCellLaws.packet_touched {cid} packet_edits = false)",
                [f"Proof. apply (MutationCellLaws.mut_storage_history {cid} packet_edits _ _ _ publication_run_{cid}).",
                 "  - split; [cbn; lia | reflexivity].",
                 f"  - exact publication_edits_{cid}."],
            )
            if all(t < 8 for t in (*final.active, *final.retired)):
                live_mask = sum(1 << t for t in final.active)
                retired_mask = sum(1 << t for t in final.retired)
                emit_thm(
                    f"publication_masks_{cid}",
                    f"let live := match MutationCellLaws.slot_mode end_{cid} with "
                    "MutationCellLaws.PublishedPacket hs => hs | _ => [] end in "
                    f"MutationCellLaws.ticket_mask live = {live_mask}%N /\\ "
                    f"MutationCellLaws.ticket_mask (MutationCellLaws.slot_retired end_{cid}) = {retired_mask}%N",
                    ["Proof. split; reflexivity."],
                )
        for idx, check in enumerate(snap_checks):
            snap, pkt, qidx = check.saved, check.current, check.index
            xs0 = _render_nat_list(snap.payload)
            xs1 = _render_nat_list(pkt.payload)
            initial = f"(MutationCellLaws.mkCurrentPacket {snap.cell_id} {snap.event_id} {xs0})"
            history = f"(skipn {snap.position} (firstn {pkt.position} packet_edits))"
            replayed = f"(MutationCellLaws.packet_after {initial} {history})"
            saved = f"(MutationCellLaws.observe_packet {initial})"
            emit_thm(
                f"snapshot_replay_{idx}",
                f"{replayed} = MutationCellLaws.mkCurrentPacket {pkt.cell_id} {pkt.event_id} {xs1}",
                ["Proof. reflexivity."],
            )
            agrees = f"MutationCellLaws.snapshot_matches_current {saved} {replayed}"
            if pkt.event_id == snap.event_id:
                emit_thm(
                    f"snapshot_fresh_{idx}", agrees,
                    [f"Proof. apply (proj2 (MutationCellLaws.mut_snapshot_exact_frame {initial} {history})). reflexivity."],
                )
            else:
                emit_thm(
                    f"snapshot_stale_{idx}", f"~ {agrees}",
                    ["Proof. intro H. apply MutationCellLaws.mut_snapshot_exact_frame in H. discriminate."],
                )
            if check.destination is not None:
                dst = f"({_render_nat_list(check.destination)} : list nat)"
                copied = _render_nat_list((*pkt.payload, *check.destination[len(pkt.payload):]))
                emit_thm(
                    f"snapshot_copy_{idx}",
                    f"MutationCellLaws.copy_packet {replayed} {dst} = Some {copied}",
                    ["Proof. reflexivity."],
                )
                emit_thm(
                    f"snapshot_frame_{idx}",
                    f"exists out, MutationCellLaws.copy_packet {replayed} {dst} = Some out /\\ "
                    f"length out = length {dst} /\\ firstn {len(snap.payload)} out = {xs0} /\\ "
                    f"skipn {len(snap.payload)} out = skipn {len(snap.payload)} {dst}",
                    [f"Proof. apply (proj1 (MutationCellLaws.mut_snapshot_copy {initial} {history} {dst} eq_refl)). cbn. lia."],
                )
                continue
            emit_thm(
                f"snapshot_byte_{idx}",
                f"nth_error (MutationCellLaws.snap_payload {saved}) {qidx} = Some {snap.payload[qidx]}",
                ["Proof. reflexivity."],
            )
            if check.operation == "read_current":
                emit_thm(
                    f"current_read_{idx}",
                    f"MutationCellLaws.current_index_valid {replayed} {qidx} /\\ "
                    f"nth_error (MutationCellLaws.cur_payload {replayed}) {qidx} = "
                    f"nth_error (MutationCellLaws.snap_payload {saved}) {qidx}",
                    ["Proof. apply MutationCellLaws.mut_snapshot_transport; [reflexivity |].",
                     "  unfold MutationCellLaws.snap_index_valid. cbn. lia."],
                )
            if check.operation != "record_snapshot_comparison":
                continue
            emit_thm(
                f"snapshot_check_{idx}",
                (
                    f"let s := MutationCellLaws.mkSnapshot {snap.cell_id} {snap.event_id} {xs0} in "
                    f"let cur' := MutationCellLaws.mkCurrentPacket {pkt.cell_id} {pkt.event_id} {xs1} in "
                    f"MutationCellLaws.snap_index_valid s {qidx} /\\ "
                    f"nth_error (MutationCellLaws.snap_payload s) {qidx} <> None /\\ "
                    f"~ MutationCellLaws.current_index_valid cur' {qidx} /\\ "
                    f"nth_error (MutationCellLaws.cur_payload cur') {qidx} = None /\\ "
                    "~ MutationCellLaws.snapshot_matches_current s cur'"
                ),
                [
                    "Proof.",
                    f"  apply (MutationCellLaws.mut_snapshot_stable_but_current_invalidated {snap.cell_id} {snap.event_id} {pkt.event_id} {xs0} {xs1} {qidx}); cbn; lia.",
                ],
            )

        for cname, cc in count_cells.items():
            cc_ident = _sanitize_gallina_identifier(cname)
            total_committed = cc.committed
            emit_thm(
                f"count_{cc_ident}_conservation",
                f"({total_committed}%N <= MutationCellLaws.U64_MAX)%N",
                ["Proof. unfold MutationCellLaws.U64_MAX. lia."],
            )
            if len(cc.commit_order) == 2:
                (r1, a1, i1), (r2, a2, i2) = cc.commit_order
                if r1 != r2 and a1 + a2 <= U64_MAX:
                    emit_thm(
                        f"count_{cc_ident}_two_add_commutes",
                        (
                            f"let cc0 := MutationCellLaws.mkCountCellState {cc.cell_id} {cc.initial_generation} 0%N [] true in "
                            f"let h1 := MutationCellLaws.mkCountHandle {cc.cell_id} {cc.initial_generation} {i1} in "
                            f"let h2 := MutationCellLaws.mkCountHandle {cc.cell_id} {cc.initial_generation} {i2} in "
                            "exists cc_i1 cc_i2 cc_a1 cc_a2 cc_b1 cc_b2, "
                            f"MutationCellLaws.cc_issue_allowance cc0 {r1} {a1}%N = Some cc_i1 /\\ "
                            f"MutationCellLaws.cc_issue_allowance cc_i1 {r2} {a2}%N = Some cc_i2 /\\ "
                            f"MutationCellLaws.cc_commit_add cc_i2 h1 {r1} = Some cc_a1 /\\ "
                            f"MutationCellLaws.cc_commit_add cc_a1 h2 {r2} = Some cc_a2 /\\ "
                            f"MutationCellLaws.cc_commit_add cc_i2 h2 {r2} = Some cc_b1 /\\ "
                            f"MutationCellLaws.cc_commit_add cc_b1 h1 {r1} = Some cc_b2 /\\ "
                            f"MutationCellLaws.cc_committed cc_a2 = ({a1} + {a2})%N /\\ "
                            "MutationCellLaws.cc_committed cc_a2 = MutationCellLaws.cc_committed cc_b2"
                        ),
                        [
                            "Proof.",
                            f"  destruct (MutationCellLaws.mut_count_cell_two_add_commutes {cc.initial_generation} {cc.cell_id} {r1} {r2} {i1} {i2} {a1}%N {a2}%N)",
                            "    as [cc_i1 [cc_i2 [cc_a1 [cc_a2 [cc_b1 [cc_b2 H]]]]]].",
                            "  - lia.",
                            "  - unfold MutationCellLaws.U64_MAX. lia.",
                            "  - exists cc_i1, cc_i2, cc_a1, cc_a2, cc_b1, cc_b2. tauto.",
                        ],
                    )
            if cc.retired_gens:
                old_gen = min(cc.retired_gens)
                matching_handles = [h for h in handles.values() if h.cell_id == cc.cell_id]
                idx_val = matching_handles[0].index if matching_handles else 0
                emit_thm(
                    f"count_{cc_ident}_generation_retired",
                    (
                        f"let cc_new := MutationCellLaws.mkCountCellState {cc.cell_id} {old_gen + 1} 0%N [] true in "
                        f"let h_old := MutationCellLaws.mkCountHandle {cc.cell_id} {old_gen} {idx_val} in "
                        "MutationCellLaws.handle_valid cc_new h_old = false /\\ "
                        "MutationCellLaws.cc_commit_add cc_new h_old 1 = None"
                    ),
                    [
                        "Proof.",
                        "  exact (MutationCellLaws.mut_generation_retirement_rejects_stale",
                        f"    (MutationCellLaws.mkCountCellState {cc.cell_id} {old_gen} 0%N [] true)",
                        f"    (MutationCellLaws.mkCountCellState {cc.cell_id} {old_gen + 1} 0%N [] true)",
                        f"    (MutationCellLaws.mkCountHandle {cc.cell_id} {old_gen} {idx_val})",
                        f"    (MutationCellLaws.mkCountHandle {cc.cell_id} {old_gen + 1} {idx_val})",
                        "    1 eq_refl eq_refl eq_refl eq_refl).",
                    ],
                )

        for idx, (predicate, node) in enumerate(resource_checks):
            if predicate == "capture":
                # Scalar leaves identify slots. Quantifying over their contents
                # also covers closures constructed inside an unexecuted branch.
                profile = capture_profile(node)
                checks = ", ".join(f"MutationCellLaws.val_{key} env" for key in profile)
                results = ", ".join(str(value).lower() for value in profile.values())
                emit_thm(
                    f"capture_profile_{idx}",
                    f"forall values : nat -> nat, let env := {_render_resource(node, symbolic=True)} in "
                    f"({checks}) = ({results})",
                    ["Proof. intros; reflexivity."],
                )
                continue
            emit_thm(
                f"{predicate}_eligible_{idx}",
                f"MutationCellLaws.val_{predicate} {_render_resource(node)} = true",
                ["Proof. reflexivity."],
            )

        exit_constructors: dict[ExitKind, str] = {
            "return": "MutationCellLaws.ExitReturn",
            "break": "MutationCellLaws.ExitBreak",
            "continue": "MutationCellLaws.ExitContinue",
            "propagate_err": "MutationCellLaws.ExitPropagateErr",
            "await": "MutationCellLaws.ExitAwait",
            "cancel": "MutationCellLaws.ExitCancel",
            "suspend": "MutationCellLaws.ExitSuspend",
            "discard": "MutationCellLaws.ExitDiscard",
        }
        for idx, ek in enumerate(checked_exits):
            emit_thm(
                f"exit_closed_{idx}",
                f"MutationCellLaws.exit_allowed {exit_constructors[ek]} (MutationCellLaws.mkExitEnv [] [] [] []) = true",
                ["Proof. reflexivity."],
            )

        if proved_targets:
            conj = " /\\ ".join(prop for _, prop in proved_targets)
            lines.extend([
                f"Theorem protocol_sound : {conj}.",
                "Proof.",
            ])
            nested = proved_targets[-1][0]
            for thm_name, _ in reversed(proved_targets[:-1]):
                nested = f"(conj {thm_name} {nested})"
            lines.append(f"  exact {nested}.")
            lines.append("Qed.")
        else:
            lines.extend([
                "Theorem protocol_sound : protocol_step_count = protocol_step_count.",
                "Proof. reflexivity. Qed.",
            ])

        lines.append(f"End MutationProtocol_{mod_name}.")
        return "\n".join(lines) + "\n"

    def build_qualification_scenarios(self) -> tuple[MutationScenario, ...]:
        """Return all positive and negative neighbor scenarios from interior-mutability.md."""
        scalar = ResourceNode(kind="scalar", value=7)

        def continuation(payload: ResourceNode) -> ResourceNode:
            closure = ResourceNode(kind="closure", children=(scalar, payload))
            frame = ResourceNode(kind="frame", children=(scalar, closure))
            return ResourceNode(kind="continuation", children=(frame,))

        saved_cell = continuation(ResourceNode(kind="local_cell", cell_id=20, children=(scalar,)))
        clauses_pos = [
            {"cid": 0, "name": "ValPos", "kind": "val_min", "bound": 1},
            {"cid": 1, "name": "AuxFixed", "kind": "aux_eq", "bound": 7},
        ]
        return (
            # 1a. Local replace returns owner by move (positive)
            MutationScenario(
                name="LocalReplaceMoveOnce",
                steps=(
                    MutationStep("init_local_cell", {"cell": "c1", "cell_id": 1, "val": 10, "aux": 7, "clauses": clauses_pos}),
                    MutationStep("cell_replace", {"cell": "c1", "val": 20, "aux": 7, "move_token": "old1"}),
                    MutationStep("cell_return_displaced", {"move_token": "old1", "copies": 1}),
                    MutationStep("check_exit", {"kind": "return"}),
                ),
                expected_accepted=True,
            ),
            # 1b. Local replace returning a second copy fails split (negative)
            MutationScenario(
                name="LocalReplaceDoubleReturn",
                steps=(
                    MutationStep("init_local_cell", {"cell": "c1", "cell_id": 1, "val": 10, "aux": 7, "clauses": clauses_pos}),
                    MutationStep("cell_replace", {"cell": "c1", "val": 20, "aux": 7, "move_token": "old1"}),
                    MutationStep("cell_return_displaced", {"move_token": "old1", "copies": 2}),
                ),
                expected_accepted=False,
                expected_error_code="cell-double-move-split",
                compile_gallina=False,
            ),
            # 1c. Selective open/write/close preserves unlifted clause (positive)
            MutationScenario(
                name="LocalCellSelectiveOpenClose",
                steps=(
                    MutationStep("init_local_cell", {"cell": "c1", "cell_id": 1, "val": 10, "aux": 7, "clauses": clauses_pos}),
                    MutationStep("cell_open", {"cell": "c1", "scope": 1, "lifted": [0]}),
                    MutationStep("cell_write_open", {"cell": "c1", "val": 25, "aux": 7}),
                    MutationStep("cell_close", {"cell": "c1"}),
                    MutationStep("check_exit", {"kind": "return"}),
                ),
                expected_accepted=True,
            ),
            # 2. Two readers then writer -> BorrowConflict, releasing both restores Idle (positive)
            MutationScenario(
                name="BorrowTwoReadersWriterConflictRestoreIdle",
                steps=(
                    MutationStep("init_borrow_cell", {"cell": "b1", "cell_id": 2, "max_readers": 2, "val": 5, "aux": 7, "clauses": clauses_pos}),
                    MutationStep("try_read", {"cell": "b1", "guard": "r1"}),
                    MutationStep("try_read", {"cell": "b1", "guard": "r2"}),
                    MutationStep("try_write", {"cell": "b1", "guard": "w_fail", "expect": "conflict", "verdict": "v_conflict"}),
                    MutationStep("consume_verdict", {"verdict": "v_conflict"}),
                    MutationStep("release_read", {"cell": "b1", "guard": "r1"}),
                    MutationStep("release_read", {"cell": "b1", "guard": "r2"}),
                    MutationStep("check_exit", {"kind": "return"}),
                ),
                expected_accepted=True,
            ),
            # 3. Writer updates then returns Err (valid updated state, guard released before propagation)
            MutationScenario(
                name="BorrowWriterUpdateThenErr",
                steps=(
                    MutationStep("init_borrow_cell", {"cell": "b1", "cell_id": 3, "max_readers": 2, "val": 5, "aux": 7, "clauses": clauses_pos}),
                    MutationStep("try_write", {"cell": "b1", "guard": "w1"}),
                    MutationStep("release_write", {"cell": "b1", "guard": "w1", "val": 42, "aux": 7}),
                    MutationStep("check_exit", {"kind": "propagate_err"}),
                ),
                expected_accepted=True,
            ),
            # 4a. Child returns borrow/capacity error locally handled (positive)
            MutationScenario(
                name="ChildBorrowErrorLocalHandling",
                steps=(
                    MutationStep("init_borrow_cell", {"cell": "b1", "cell_id": 4, "max_readers": 1, "val": 5, "aux": 7, "clauses": clauses_pos}),
                    MutationStep("try_read", {"cell": "b1", "guard": "r1"}),
                    MutationStep("try_read", {"cell": "b1", "expect": "capacity", "verdict": "v_cap"}),
                    MutationStep("consume_verdict", {"verdict": "v_cap"}),
                    MutationStep("release_read", {"cell": "b1", "guard": "r1"}),
                    MutationStep("check_exit", {"kind": "return"}),
                ),
                expected_accepted=True,
            ),
            # 4b. Silent Failed promotion violates outcome policy (negative)
            MutationScenario(
                name="ChildBorrowErrorSilentFailedPromotion",
                steps=(
                    MutationStep("silent_promote_failed", {"verdict": "CapacityExhausted"}),
                ),
                expected_accepted=False,
                expected_error_code="exit-silent-failed-promotion",
                compile_gallina=False,
            ),
            # 5a. Snapshot length 3, replace length 1 -> snapshot index 2 valid (positive)
            MutationScenario(
                name="SnapshotHistoryLen3ReplaceLen1",
                steps=(
                    MutationStep("init_packet", {"packet": "p1", "cell_id": 5, "event_id": 1, "payload": [10, 20, 30]}),
                    MutationStep("take_snapshot", {"packet": "p1", "snapshot": "s1"}),
                    MutationStep("replace_packet", {"packet": "p1", "payload": [99]}),
                    MutationStep("read_snapshot", {"snapshot": "s1", "index": 2}),
                    MutationStep("record_snapshot_comparison", {"snapshot": "s1", "packet": "p1", "index": 2}),
                    MutationStep("check_exit", {"kind": "return"}),
                ),
                expected_accepted=True,
            ),
            # 5b. Snapshot length 3, replace length 1, access current index 2 (negative)
            MutationScenario(
                name="SnapshotCurrentIndexInvalidated",
                steps=(
                    MutationStep("init_packet", {"packet": "p1", "cell_id": 5, "event_id": 1, "payload": [10, 20, 30]}),
                    MutationStep("take_snapshot", {"packet": "p1", "snapshot": "s1"}),
                    MutationStep("replace_packet", {"packet": "p1", "payload": [99]}),
                    MutationStep("read_snapshot", {"snapshot": "s1", "index": 2}),
                    MutationStep("read_current", {"packet": "p1", "snapshot": "s1", "index": 2}),
                ),
                expected_accepted=False,
                expected_error_code="snapshot-current-bound-invalidated",
                compile_gallina=False,
            ),
            # 6. Hide owner in cell inside unrestricted callback fails Dup (negative)
            MutationScenario(
                name="HideOwnerInCellInsideCallback",
                steps=(
                    MutationStep(
                        "check_dup",
                        {
                            "grade": "unrestricted",
                            "resource": {
                                "kind": "closure",
                                "children": [
                                    {
                                        "kind": "local_cell",
                                        "cell_id": 6,
                                        "children": [{"kind": "capability", "value": 1, "mutable": True}],
                                    }
                                ],
                            },
                        },
                    ),
                ),
                expected_accepted=False,
                expected_error_code="share-dup-rejects-captured-owner",
                compile_gallina=False,
            ),
            # 7. Return view in nested wrapper or continuation fails scope closure (negative)
            MutationScenario(
                name="ReturnViewInNestedWrapper",
                steps=(
                    MutationStep("escape_view", {"cell": "c1", "carrier": "nested continuation"}),
                ),
                expected_accepted=False,
                expected_error_code="cell-view-escape-scope-closure",
                compile_gallina=False,
            ),
            # 8. Reenter same cell via pure-looking getter under open invariant (negative)
            MutationScenario(
                name="ReenterCellViaPureGetter",
                steps=(
                    MutationStep("init_local_cell", {"cell": "c1", "cell_id": 8, "val": 10, "aux": 7, "clauses": clauses_pos}),
                    MutationStep("cell_open", {"cell": "c1", "scope": 1, "lifted": [0]}),
                    MutationStep("cell_reenter", {"cell": "c1", "via": "pure_getter"}),
                ),
                expected_accepted=False,
                expected_error_code="cell-reentrant-access-under-open-invariant",
                compile_gallina=False,
            ),
            # 9. Cancel or await with open write invariant / guard (negative)
            MutationScenario(
                name="AwaitWithOpenWriteInvariant",
                steps=(
                    MutationStep("init_local_cell", {"cell": "c1", "cell_id": 9, "val": 10, "aux": 7, "clauses": clauses_pos}),
                    MutationStep("cell_open", {"cell": "c1", "scope": 1, "lifted": [0]}),
                    MutationStep("check_exit", {"kind": "await"}),
                ),
                expected_accepted=False,
                expected_error_code="exit-open-invariant-debt",
                compile_gallina=False,
            ),
            # 10a. Read immutable published packet, reclaim after holders end (positive)
            MutationScenario(
                name="SpscPublishAndQuiescentReclaim",
                steps=(
                    MutationStep("init_packet", {"packet": "spsc", "cell_id": 10, "payload": [1, 2], "writer_live": True}),
                    MutationStep("publish_spsc", {"packet": "spsc"}),
                    MutationStep("spsc_acquire_reader", {"packet": "spsc", "reader": "rx1"}),
                    MutationStep("spsc_release_reader", {"packet": "spsc", "reader": "rx1"}),
                    MutationStep("spsc_reclaim_write", {"packet": "spsc"}),
                    MutationStep("check_exit", {"kind": "return"}),
                ),
                expected_accepted=True,
            ),
            # 10b. Early reclaim while reader active fails (negative)
            MutationScenario(
                name="SpscEarlyReclaimFails",
                steps=(
                    MutationStep("init_packet", {"packet": "spsc", "cell_id": 10, "payload": [1, 2], "writer_live": True}),
                    MutationStep("publish_spsc", {"packet": "spsc"}),
                    MutationStep("spsc_acquire_reader", {"packet": "spsc", "reader": "rx1"}),
                    MutationStep("spsc_reclaim_write", {"packet": "spsc"}),
                ),
                expected_accepted=False,
                expected_error_code="publish-early-reclaim-active-holders",
                compile_gallina=False,
            ),
            # 11. Copy non-atomic payload under live writer (negative)
            MutationScenario(
                name="CopyNonAtomicPayloadUnderWriter",
                steps=(
                    MutationStep("init_packet", {"packet": "p1", "cell_id": 11, "payload": [1, 2], "writer_live": True}),
                    MutationStep("copy_nonatomic_payload", {"packet": "p1", "use_seq_counter": True}),
                ),
                expected_accepted=False,
                expected_error_code="snapshot-nonatomic-copy-under-writer",
                compile_gallina=False,
            ),
            # 12a. Two additions with conserved allowances 3 and 2 -> 5 (positive)
            MutationScenario(
                name="CountCellTwoAdditionsConserved",
                steps=(
                    MutationStep("init_count_cell", {"cell": "cc1", "cell_id": 12, "generation": 1}),
                    MutationStep("issue_handle", {"cell": "cc1", "handle": "h1", "index": 0}),
                    MutationStep("issue_handle", {"cell": "cc1", "handle": "h2", "index": 1}),
                    MutationStep("issue_allowance", {"cell": "cc1", "req": 1, "amount": 3}),
                    MutationStep("issue_allowance", {"cell": "cc1", "req": 2, "amount": 2}),
                    MutationStep("commit_add", {"cell": "cc1", "handle": "h1", "req": 1}),
                    MutationStep("commit_add", {"cell": "cc1", "handle": "h2", "req": 2}),
                    MutationStep("lower_atomic", {"instruction": "AMOADD.d"}),
                    MutationStep("check_exit", {"kind": "return"}),
                ),
                expected_accepted=True,
            ),
            # 12b. Second commit_add with same allowance fails linear consumption (negative)
            MutationScenario(
                name="CountCellDoubleConsumeAddOnce",
                steps=(
                    MutationStep("init_count_cell", {"cell": "cc1", "cell_id": 12, "generation": 1}),
                    MutationStep("issue_handle", {"cell": "cc1", "handle": "h1", "index": 0}),
                    MutationStep("issue_allowance", {"cell": "cc1", "req": 1, "amount": 3}),
                    MutationStep("commit_add", {"cell": "cc1", "handle": "h1", "req": 1}),
                    MutationStep("commit_add", {"cell": "cc1", "handle": "h1", "req": 1}),
                ),
                expected_accepted=False,
                expected_error_code="count-double-consume-addonce",
                compile_gallina=False,
            ),
            # 13. Check counter below limit, add without allowance (negative)
            MutationScenario(
                name="CountCellUnbudgetedAddAfterLoad",
                steps=(
                    MutationStep("init_count_cell", {"cell": "cc1", "cell_id": 13, "generation": 1}),
                    MutationStep("issue_handle", {"cell": "cc1", "handle": "h1", "index": 0}),
                    MutationStep("check_below_limit", {"cell": "cc1"}),
                    MutationStep("commit_add", {"cell": "cc1", "handle": "h1", "req": 99}),
                ),
                expected_accepted=False,
                expected_error_code="count-unbudgeted-add",
                compile_gallina=False,
            ),
            # 14a. Precommit vs postcommit cancel (positive)
            MutationScenario(
                name="CountCellPrecommitCancel",
                steps=(
                    MutationStep("init_count_cell", {"cell": "cc1", "cell_id": 14, "generation": 1}),
                    MutationStep("issue_allowance", {"cell": "cc1", "req": 1, "amount": 4}),
                    MutationStep("cancel_precommit", {"cell": "cc1", "req": 1}),
                    MutationStep("check_exit", {"kind": "cancel"}),
                ),
                expected_accepted=True,
            ),
            # 14b. Pre-join parent reuse fails ownership (negative)
            MutationScenario(
                name="ParentPreJoinBufferReuse",
                steps=(
                    MutationStep("register_child", {"child": "worker1", "status": "running"}),
                    MutationStep("parent_reuse_buffer", {"child": "worker1"}),
                ),
                expected_accepted=False,
                expected_error_code="exit-pre-join-parent-reuse",
                compile_gallina=False,
            ),
            # 15. Capability-bearing frame in shared cell fails Share (negative)
            MutationScenario(
                name="ShareRejectsCapabilityFrame",
                steps=(
                    MutationStep(
                        "check_share",
                        {
                            "resource": {
                                "kind": "closure",
                                "children": [
                                    {
                                        "kind": "frame",
                                        "children": [{"kind": "capability", "value": 7, "mutable": True}],
                                    }
                                ],
                            }
                        },
                    ),
                ),
                expected_accepted=False,
                expected_error_code="share-rejects-capability-or-frame",
                compile_gallina=False,
            ),
            # 16. Generic CAS, LR/SC loop, or widened sub-word AMO rejected (negative)
            MutationScenario(
                name="UnsupportedGenericCasLowering",
                steps=(
                    MutationStep("lower_atomic", {"instruction": "CAS"}),
                ),
                expected_accepted=False,
                expected_error_code="atomic-unsupported-lowering",
                compile_gallina=False,
            ),
            # 17. Both components accept with overlapping non-atomic grants (negative)
            MutationScenario(
                name="OverlappingNonAtomicManifestJoin",
                steps=(
                    MutationStep(
                        "check_manifest_join",
                        {
                            "grants": [
                                {"component": "producer", "footprint": "pkt_buf", "access": "non_atomic"},
                                {"component": "consumer", "footprint": "pkt_buf", "access": "non_atomic"},
                            ]
                        },
                    ),
                ),
                expected_accepted=False,
                expected_error_code="manifest-overlapping-nonatomic-grants",
                compile_gallina=False,
            ),
            # 18. Observe completion and reuse old generation handle with matching scalar index (negative)
            MutationScenario(
                name="StaleGenerationHandleReuse",
                steps=(
                    MutationStep("init_count_cell", {"cell": "cc1", "cell_id": 18, "generation": 1}),
                    MutationStep("issue_handle", {"cell": "cc1", "handle": "h_old", "index": 0}),
                    MutationStep("issue_allowance", {"cell": "cc1", "req": 1, "amount": 2}),
                    MutationStep("commit_add", {"cell": "cc1", "handle": "h_old", "req": 1}),
                    MutationStep("retire_generation", {"cell": "cc1"}),
                    MutationStep("issue_handle", {"cell": "cc1", "handle": "h_new", "index": 0}),
                    MutationStep("issue_allowance", {"cell": "cc1", "req": 2, "amount": 2}),
                    MutationStep("commit_add", {"cell": "cc1", "handle": "h_old", "req": 2}),
                ),
                expected_accepted=False,
                expected_error_code="count-stale-generation-handle",
                compile_gallina=False,
            ),
            # 19. Ignore child failure or borrow/capacity result (negative)
            MutationScenario(
                name="IgnoreBorrowVerdictAtExit",
                steps=(
                    MutationStep("init_borrow_cell", {"cell": "b1", "cell_id": 19, "max_readers": 1, "val": 5, "aux": 7, "clauses": clauses_pos}),
                    MutationStep("try_read", {"cell": "b1", "guard": "r1"}),
                    MutationStep("try_write", {"cell": "b1", "expect": "conflict", "verdict": "ignored_conflict"}),
                    MutationStep("release_read", {"cell": "b1", "guard": "r1"}),
                    MutationStep("check_exit", {"kind": "return"}),
                ),
                expected_accepted=False,
                expected_error_code="exit-unconsumed-verdict",
                compile_gallina=False,
            ),
            MutationScenario("RetainScalarFrame", (
                MutationStep("check_transfer", {"resource": continuation(scalar)}),
                MutationStep("check_suspend", {"resource": saved_cell}),
            )),
            MutationScenario("TransferLocalCellInContinuation", (
                MutationStep("check_transfer", {"resource": saved_cell}),
            ), expected_accepted=False, expected_error_code="share-transfer-rejected"),
            MutationScenario("SuspendRetainedGuard", (
                MutationStep("check_suspend", {"resource": continuation(ResourceNode(kind="guard", cell_id=20, guard_id=1))}),
            ), expected_accepted=False, expected_error_code="share-suspend-rejected"),
            MutationScenario("UnknownStoredResource", (
                MutationStep("check_share", {"resource": {"kind": "closure", "children": [{"kind": "unknown"}]}}),
            ), expected_accepted=False, expected_error_code="share-invalid-resource"),
        )

    def run_qualification_suite(self) -> QualificationReport:
        """Run all built-in qualification scenarios and compare against expected verdicts."""
        entries: list[QualificationEntry] = []
        all_ok = True
        for scenario in self.build_qualification_scenarios():
            verdict = self.verify(scenario)
            codes = {d.code for d in verdict.diagnostics}
            if scenario.expected_accepted:
                matched = verdict.accepted and not verdict.diagnostics
            else:
                matched = (not verdict.accepted) and (
                    scenario.expected_error_code is None or scenario.expected_error_code in codes
                )
            if not matched:
                all_ok = False
            entries.append(
                QualificationEntry(
                    case_id=scenario.name,
                    expected_accepted=scenario.expected_accepted,
                    expected_error_code=scenario.expected_error_code,
                    verdict=verdict,
                    matched_expectation=matched,
                )
            )
        return QualificationReport(all_passed=all_ok, entries=tuple(entries))


_MUTATION_ORACLE_EXPECTED_STDOUT: Final[str] = (
    "lc_unlifted_rc=2 lc_reopen_rc=1 lc_wrong_debt_rc=3 lc_broken_lift_rc=2 "
    "lc_closed_val=25 lc_closed_aux=7 lc_rep_old=25 lc_rep_new=50 lc_move_sum=1 "
    "lc_double_take_rc=1 lc_put_occ_rc=4 "
    "bc_wr_conflict_rc=5 bc_cap_rc=6 bc_forged_rc=7 bc_double_rel_rc=7 "
    "bc_w_rd_conflict_rc=5 bc_wrong_w_rel_rc=7 bc_final_val=6 bc_final_state=0 "
    "cc_ovf_rc=8 cc_cancel_out=0 cc_comm_a=5 cc_comm_b=5 "
    "cc_retire_pending_rc=10 cc_retired_gen=2 cc_stale_rc=9 "
    "ex_closed_debt_denied=8 ex_ret_tok_ok=1 ex_await_tok_denied=4 "
    "packet_event=2 packet_retired=89 packet_copies=01020308,09060708 packet_backing=09020304\n"
)

_MUTATION_ORACLE_C: Final[str] = """\
#define HF_MUT_OK 0
#define HF_MUT_ERR_STATE 1
#define HF_MUT_ERR_INVARIANT 2
#define HF_MUT_ERR_DEBT 3
#define HF_MUT_ERR_OCCUPIED 4
#define HF_MUT_ERR_CONFLICT 5
#define HF_MUT_ERR_CAPACITY 6
#define HF_MUT_ERR_GUARD 7
#define HF_MUT_ERR_OVERFLOW 8
#define HF_MUT_ERR_STALE_HANDLE 9
#define HF_MUT_ERR_PENDING 10
#define HF_MUT_ERR_EXIT_DENIED 20

#define HF_MUT_FAULT_NONE 0
#define HF_MUT_FAULT_UNLIFTED_WRITE 11
#define HF_MUT_FAULT_WRONG_DEBT_CLOSE 12
#define HF_MUT_FAULT_READER_WRAP 13
#define HF_MUT_FAULT_FORGED_GUARD 14
#define HF_MUT_FAULT_RETIRE_PENDING 15
#define HF_MUT_FAULT_AWAIT_WITH_TOKEN 16
#define HF_MUT_FAULT_RECLAIM_DMA 17
#define HF_MUT_FAULT_READ_DMA 18
#define HF_MUT_FAULT_REVIVE_TICKET 19
#define HF_MUT_FAULT_STALE_SNAPSHOT 21
#define HF_MUT_FAULT_COPY_TAIL 22

#define HF_MUT_U64_MAX 18446744073709551615ULL
#define HF_MUT_MAX_READERS 4U
#define HF_MUT_MAX_TOKENS 4U

#define HF_CLAUSE_VAL_MIN 1U
#define HF_CLAUSE_AUX_EQ 2U
#define HF_CLAUSES_ALL 3U

#define HF_BC_IDLE 0
#define HF_BC_READERS 1
#define HF_BC_WRITER 2

#define HF_EXIT_RETURN 0
#define HF_EXIT_BREAK 1
#define HF_EXIT_CONTINUE 2
#define HF_EXIT_PROPAGATE_ERR 3
#define HF_EXIT_AWAIT 4
#define HF_EXIT_CANCEL 5
#define HF_EXIT_SUSPEND 6
#define HF_EXIT_DISCARD 7

typedef struct {
    unsigned int val;
    unsigned int aux;
} hf_cell_rec_t;

typedef struct {
    unsigned int id;
    int supports_empty;
    int is_open;
    unsigned int open_scope;
    unsigned int lifted_mask;
    int is_empty;
    hf_cell_rec_t rec;
} hf_local_cell_t;

typedef struct {
    unsigned int cell_id;
    unsigned int scope;
    unsigned int lifted_mask;
} hf_close_debt_t;

typedef struct {
    hf_cell_rec_t displaced;
    unsigned int copies_in_cell_old;
    unsigned int copies_returned_old;
    unsigned int copies_in_cell_new;
    unsigned int copies_returned_new;
} hf_move_result_t;

typedef struct {
    int state;
    hf_cell_rec_t val;
    unsigned int max_readers;
    unsigned int next_id;
    unsigned int reader_count;
    unsigned int readers[HF_MUT_MAX_READERS];
    unsigned int writer_id;
} hf_borrow_cell_t;

typedef struct {
    int in_use;
    unsigned int cell_id;
    unsigned int gen;
    unsigned int req;
    unsigned long long amount;
} hf_add_once_t;

typedef struct {
    unsigned int cell_id;
    unsigned int gen;
    unsigned int index;
} hf_count_handle_t;

typedef struct {
    unsigned int id;
    unsigned int gen;
    unsigned long long committed;
    int active;
    hf_add_once_t tokens[HF_MUT_MAX_TOKENS];
} hf_count_cell_t;

typedef struct {
    unsigned int open_debts;
    unsigned int read_guards;
    unsigned int write_guards;
    unsigned int unconsumed_tokens;
} hf_exit_env_t;

typedef struct {
    int lc_unlifted_rc;
    int lc_reopen_rc;
    int lc_wrong_debt_rc;
    int lc_broken_lift_rc;
    unsigned int lc_closed_val;
    unsigned int lc_closed_aux;
    unsigned int lc_rep_old;
    unsigned int lc_rep_new;
    unsigned int lc_move_sum;
    int lc_double_take_rc;
    int lc_put_occ_rc;
    int bc_wr_conflict_rc;
    int bc_cap_rc;
    int bc_forged_rc;
    int bc_double_rel_rc;
    int bc_w_rd_conflict_rc;
    int bc_wrong_w_rel_rc;
    unsigned int bc_final_val;
    int bc_final_state;
    int cc_ovf_rc;
    unsigned long long cc_cancel_out;
    unsigned long long cc_comm_a;
    unsigned long long cc_comm_b;
    int cc_retire_pending_rc;
    unsigned int cc_retired_gen;
    int cc_stale_rc;
    int ex_closed_debt_denied;
    int ex_ret_tok_ok;
    int ex_await_tok_denied;
    unsigned int packet_event;
    unsigned int packet_retired;
    unsigned long packet_first;
    unsigned long packet_second;
    unsigned long packet_backing;
} hf_mut_obs_t;

static int hf_clause_mask_holds(unsigned int mask, const hf_cell_rec_t *rec) {
    if ((mask & HF_CLAUSE_VAL_MIN) != 0U && rec->val < 1U) {
        return 0;
    }
    if ((mask & HF_CLAUSE_AUX_EQ) != 0U && rec->aux != 7U) {
        return 0;
    }
    return 1;
}

static int hf_lc_open(hf_local_cell_t *c, unsigned int scope, unsigned int lifted_mask, hf_close_debt_t *debt) {
    if (c->is_open || c->is_empty) {
        return HF_MUT_ERR_STATE;
    }
    c->is_open = 1;
    c->open_scope = scope;
    c->lifted_mask = lifted_mask;
    debt->cell_id = c->id;
    debt->scope = scope;
    debt->lifted_mask = lifted_mask;
    return HF_MUT_OK;
}

static int hf_lc_write_open(hf_local_cell_t *c, const hf_cell_rec_t *rec, int fault_mode) {
    unsigned int unlifted = HF_CLAUSES_ALL & ~c->lifted_mask;
    if (!c->is_open || c->is_empty) {
        return HF_MUT_ERR_STATE;
    }
    if (!hf_clause_mask_holds(unlifted, rec) && fault_mode != HF_MUT_FAULT_UNLIFTED_WRITE) {
        return HF_MUT_ERR_INVARIANT;
    }
    c->rec = *rec;
    return HF_MUT_OK;
}

static int hf_lc_close(hf_local_cell_t *c, const hf_close_debt_t *debt, int fault_mode) {
    if (!c->is_open || c->is_empty) {
        return HF_MUT_ERR_STATE;
    }
    if ((debt->cell_id != c->id || debt->scope != c->open_scope || debt->lifted_mask != c->lifted_mask) &&
        fault_mode != HF_MUT_FAULT_WRONG_DEBT_CLOSE) {
        return HF_MUT_ERR_DEBT;
    }
    if (!hf_clause_mask_holds(HF_CLAUSES_ALL, &c->rec)) {
        return HF_MUT_ERR_INVARIANT;
    }
    c->is_open = 0;
    c->open_scope = 0U;
    c->lifted_mask = 0U;
    return HF_MUT_OK;
}

static int hf_lc_replace(hf_local_cell_t *c, const hf_cell_rec_t *r_new, hf_move_result_t *res) {
    if (c->is_open || c->is_empty) {
        return HF_MUT_ERR_STATE;
    }
    if (!hf_clause_mask_holds(HF_CLAUSES_ALL, r_new)) {
        return HF_MUT_ERR_INVARIANT;
    }
    res->displaced = c->rec;
    res->copies_in_cell_old = 0U;
    res->copies_returned_old = 1U;
    res->copies_in_cell_new = 1U;
    res->copies_returned_new = 0U;
    c->rec = *r_new;
    return HF_MUT_OK;
}

static int hf_lc_take(hf_local_cell_t *c, hf_cell_rec_t *out) {
    if (c->is_open || !c->supports_empty || c->is_empty) {
        return HF_MUT_ERR_STATE;
    }
    *out = c->rec;
    c->is_empty = 1;
    return HF_MUT_OK;
}

static int hf_lc_put(hf_local_cell_t *c, const hf_cell_rec_t *r_new) {
    if (c->is_open || !c->supports_empty) {
        return HF_MUT_ERR_STATE;
    }
    if (!c->is_empty) {
        return HF_MUT_ERR_OCCUPIED;
    }
    if (!hf_clause_mask_holds(HF_CLAUSES_ALL, r_new)) {
        return HF_MUT_ERR_INVARIANT;
    }
    c->rec = *r_new;
    c->is_empty = 0;
    return HF_MUT_OK;
}

static void hf_bc_init(hf_borrow_cell_t *bc, unsigned int max_readers, const hf_cell_rec_t *init_val) {
    unsigned int i;
    bc->state = HF_BC_IDLE;
    bc->val = *init_val;
    bc->max_readers = max_readers > HF_MUT_MAX_READERS ? HF_MUT_MAX_READERS : max_readers;
    bc->next_id = 1U;
    bc->reader_count = 0U;
    bc->writer_id = 0U;
    for (i = 0U; i < HF_MUT_MAX_READERS; i++) {
        bc->readers[i] = 0U;
    }
}

static int hf_bc_try_read(hf_borrow_cell_t *bc, int fault_mode, unsigned int *out_guard) {
    unsigned int gid;
    if (bc->state == HF_BC_WRITER) {
        return HF_MUT_ERR_CONFLICT;
    }
    if (bc->max_readers == 0U) {
        return HF_MUT_ERR_CAPACITY;
    }
    if (bc->reader_count >= bc->max_readers) {
        if (fault_mode == HF_MUT_FAULT_READER_WRAP) {
            gid = bc->next_id++;
            bc->readers[0] = gid;
            *out_guard = gid;
            return HF_MUT_OK;
        }
        return HF_MUT_ERR_CAPACITY;
    }
    gid = bc->next_id++;
    bc->readers[bc->reader_count++] = gid;
    bc->state = HF_BC_READERS;
    *out_guard = gid;
    return HF_MUT_OK;
}

static int hf_bc_try_write(hf_borrow_cell_t *bc, unsigned int *out_guard) {
    unsigned int gid;
    if (bc->state != HF_BC_IDLE) {
        return HF_MUT_ERR_CONFLICT;
    }
    gid = bc->next_id++;
    bc->state = HF_BC_WRITER;
    bc->writer_id = gid;
    *out_guard = gid;
    return HF_MUT_OK;
}

static int hf_bc_release_read(hf_borrow_cell_t *bc, unsigned int guard_id, int fault_mode) {
    unsigned int i;
    if (bc->state != HF_BC_READERS) {
        return HF_MUT_ERR_GUARD;
    }
    for (i = 0U; i < bc->reader_count; i++) {
        if (bc->readers[i] == guard_id) {
            bc->readers[i] = bc->readers[bc->reader_count - 1U];
            bc->readers[bc->reader_count - 1U] = 0U;
            bc->reader_count -= 1U;
            if (bc->reader_count == 0U) {
                bc->state = HF_BC_IDLE;
            }
            return HF_MUT_OK;
        }
    }
    if (fault_mode == HF_MUT_FAULT_FORGED_GUARD) {
        return HF_MUT_OK;
    }
    return HF_MUT_ERR_GUARD;
}

static int hf_bc_release_write(hf_borrow_cell_t *bc, unsigned int guard_id, const hf_cell_rec_t *next_val) {
    if (bc->state != HF_BC_WRITER || bc->writer_id != guard_id) {
        return HF_MUT_ERR_GUARD;
    }
    if (!hf_clause_mask_holds(HF_CLAUSES_ALL, next_val)) {
        return HF_MUT_ERR_INVARIANT;
    }
    bc->val = *next_val;
    bc->writer_id = 0U;
    bc->state = HF_BC_IDLE;
    return HF_MUT_OK;
}

static void hf_cc_init(hf_count_cell_t *cc, unsigned int id, unsigned int gen) {
    unsigned int i;
    cc->id = id;
    cc->gen = gen;
    cc->committed = 0ULL;
    cc->active = 1;
    for (i = 0U; i < HF_MUT_MAX_TOKENS; i++) {
        cc->tokens[i].in_use = 0;
        cc->tokens[i].cell_id = 0U;
        cc->tokens[i].gen = 0U;
        cc->tokens[i].req = 0U;
        cc->tokens[i].amount = 0ULL;
    }
}

static unsigned long long hf_cc_outstanding(const hf_count_cell_t *cc) {
    unsigned int i;
    unsigned long long sum = 0ULL;
    for (i = 0U; i < HF_MUT_MAX_TOKENS; i++) {
        if (cc->tokens[i].in_use) {
            sum += cc->tokens[i].amount;
        }
    }
    return sum;
}

static unsigned int hf_cc_pending_count(const hf_count_cell_t *cc) {
    unsigned int i;
    unsigned int n = 0U;
    for (i = 0U; i < HF_MUT_MAX_TOKENS; i++) {
        if (cc->tokens[i].in_use) {
            n += 1U;
        }
    }
    return n;
}

static int hf_cc_issue_allowance(hf_count_cell_t *cc, unsigned int req, unsigned long long amount) {
    unsigned int i;
    int free_slot = -1;
    unsigned long long out;
    if (!cc->active) {
        return HF_MUT_ERR_STATE;
    }
    for (i = 0U; i < HF_MUT_MAX_TOKENS; i++) {
        if (cc->tokens[i].in_use) {
            if (cc->tokens[i].req == req) {
                return HF_MUT_ERR_STATE;
            }
        } else if (free_slot < 0) {
            free_slot = (int)i;
        }
    }
    if (free_slot < 0) {
        return HF_MUT_ERR_CAPACITY;
    }
    out = hf_cc_outstanding(cc);
    if (amount > HF_MUT_U64_MAX - cc->committed ||
        out > HF_MUT_U64_MAX - cc->committed - amount) {
        return HF_MUT_ERR_OVERFLOW;
    }
    cc->tokens[free_slot].in_use = 1;
    cc->tokens[free_slot].cell_id = cc->id;
    cc->tokens[free_slot].gen = cc->gen;
    cc->tokens[free_slot].req = req;
    cc->tokens[free_slot].amount = amount;
    return HF_MUT_OK;
}

static int hf_cc_commit_add(hf_count_cell_t *cc, const hf_count_handle_t *h, unsigned int req) {
    unsigned int i;
    if (!cc->active || h->cell_id != cc->id || h->gen != cc->gen) {
        return HF_MUT_ERR_STALE_HANDLE;
    }
    for (i = 0U; i < HF_MUT_MAX_TOKENS; i++) {
        if (cc->tokens[i].in_use && cc->tokens[i].req == req) {
            if (cc->tokens[i].cell_id != cc->id || cc->tokens[i].gen != cc->gen) {
                return HF_MUT_ERR_STALE_HANDLE;
            }
            cc->committed += cc->tokens[i].amount;
            cc->tokens[i].in_use = 0;
            return HF_MUT_OK;
        }
    }
    return HF_MUT_ERR_STATE;
}

static int hf_cc_cancel_precommit(hf_count_cell_t *cc, unsigned int req) {
    unsigned int i;
    for (i = 0U; i < HF_MUT_MAX_TOKENS; i++) {
        if (cc->tokens[i].in_use && cc->tokens[i].req == req) {
            cc->tokens[i].in_use = 0;
            return HF_MUT_OK;
        }
    }
    return HF_MUT_ERR_STATE;
}

static int hf_cc_retire_generation(hf_count_cell_t *cc, int fault_mode) {
    unsigned int i;
    if (hf_cc_pending_count(cc) != 0U && fault_mode != HF_MUT_FAULT_RETIRE_PENDING) {
        return HF_MUT_ERR_PENDING;
    }
    cc->gen += 1U;
    cc->committed = 0ULL;
    for (i = 0U; i < HF_MUT_MAX_TOKENS; i++) {
        cc->tokens[i].in_use = 0;
    }
    return HF_MUT_OK;
}

static int hf_exit_allowed(int exit_kind, const hf_exit_env_t *env, int fault_mode) {
    int base_closed = (env->open_debts == 0U && env->read_guards == 0U && env->write_guards == 0U);
    if (!base_closed) {
        return 0;
    }
    if (exit_kind == HF_EXIT_AWAIT || exit_kind == HF_EXIT_CANCEL ||
        exit_kind == HF_EXIT_SUSPEND || exit_kind == HF_EXIT_DISCARD) {
        if (env->unconsumed_tokens != 0U) {
            if (exit_kind == HF_EXIT_AWAIT && fault_mode == HF_MUT_FAULT_AWAIT_WITH_TOKEN) {
                return 1;
            }
            return 0;
        }
    }
    return 1;
}

/* One four-byte slot with eight lifetime tickets. Odd bits represent
   outstanding device operations. This driver exercises serial steps. */
typedef struct {
    unsigned char bytes[4];
    unsigned int length;
    unsigned int event;
    unsigned int live;
    unsigned int retired;
    int shared;
} hf_packet_slot_t;

static int hf_packet_publish(hf_packet_slot_t *s) {
    if (s->shared) return HF_MUT_ERR_STATE;
    s->shared = 1;
    return HF_MUT_OK;
}

static int hf_packet_acquire(hf_packet_slot_t *s, unsigned int t, int fault) {
    unsigned int bit;
    if (!s->shared || t >= 8U) return HF_MUT_ERR_STATE;
    bit = 1U << t;
    if ((s->live & bit) != 0U ||
        ((s->retired & bit) != 0U && fault != HF_MUT_FAULT_REVIVE_TICKET)) return HF_MUT_ERR_GUARD;
    s->live |= bit;
    return HF_MUT_OK;
}

static int hf_packet_release(hf_packet_slot_t *s, unsigned int t) {
    unsigned int bit;
    if (!s->shared || t >= 8U) return HF_MUT_ERR_STATE;
    bit = 1U << t;
    if ((s->live & bit) == 0U) return HF_MUT_ERR_GUARD;
    s->live &= ~bit;
    s->retired |= bit;
    return HF_MUT_OK;
}

static int hf_packet_reclaim(hf_packet_slot_t *s, int fault) {
    unsigned int pending = fault == HF_MUT_FAULT_RECLAIM_DMA ? s->live & 85U : s->live;
    if (!s->shared) return HF_MUT_ERR_STATE;
    if (pending != 0U) return HF_MUT_ERR_PENDING;
    s->shared = 0;
    return HF_MUT_OK;
}

static int hf_packet_replace(hf_packet_slot_t *s, const unsigned char *xs, unsigned int n) {
    unsigned int i;
    if (s->shared || s->live != 0U) return HF_MUT_ERR_CONFLICT;
    if (n > 4U) return HF_MUT_ERR_CAPACITY;
    if (s->event == ~0U) return HF_MUT_ERR_OVERFLOW;
    for (i = 0U; i < n; ++i) s->bytes[i] = xs[i];
    s->length = n;
    ++s->event;
    return HF_MUT_OK;
}

static int hf_packet_copy(const hf_packet_slot_t *s, unsigned int t, unsigned int event,
                          unsigned char *dst, unsigned int capacity, int fault) {
    unsigned int i, n;
    if (!s->shared || t >= 8U || (s->live & (1U << t)) == 0U) return HF_MUT_ERR_GUARD;
    if ((t & 1U) != 0U && fault != HF_MUT_FAULT_READ_DMA) return HF_MUT_ERR_GUARD;
    if (s->event != event && fault != HF_MUT_FAULT_STALE_SNAPSHOT) return HF_MUT_ERR_STALE_HANDLE;
    n = fault == HF_MUT_FAULT_COPY_TAIL ? 4U : s->length;
    if (n > capacity) return HF_MUT_ERR_CAPACITY;
    for (i = 0U; i < n; ++i) dst[i] = s->bytes[i];
    return HF_MUT_OK;
}

static unsigned long hf_packet_word(const unsigned char *xs) {
    return ((unsigned long)xs[0] << 24) | ((unsigned long)xs[1] << 16) |
           ((unsigned long)xs[2] << 8) | (unsigned long)xs[3];
}

static int hf_packet_replay(int fault, hf_mut_obs_t *obs) {
    hf_packet_slot_t slot = {{1, 2, 3, 4}, 3U, 1U, 0U, 0U, 0};
    unsigned char first[4] = {5, 6, 7, 8};
    unsigned char second[4] = {5, 6, 7, 8};
    unsigned char update[1] = {9};
    if (hf_packet_reclaim(&slot, fault) != HF_MUT_ERR_STATE ||
        hf_packet_acquire(&slot, 0U, fault) != HF_MUT_ERR_STATE ||
        hf_packet_publish(&slot) || hf_packet_publish(&slot) != HF_MUT_ERR_STATE ||
        hf_packet_acquire(&slot, 0U, fault) || hf_packet_acquire(&slot, 3U, fault) ||
        hf_packet_acquire(&slot, 4U, fault) ||
        hf_packet_acquire(&slot, 8U, fault) != HF_MUT_ERR_STATE ||
        hf_packet_replace(&slot, update, 1U) != HF_MUT_ERR_CONFLICT) return 130;
    if (hf_packet_copy(&slot, 3U, 1U, first, 4U, fault) != HF_MUT_ERR_GUARD)
        return HF_MUT_FAULT_READ_DMA;
    if (hf_packet_release(&slot, 0U) || hf_packet_release(&slot, 0U) != HF_MUT_ERR_GUARD ||
        hf_packet_copy(&slot, 0U, 1U, first, 4U, fault) != HF_MUT_ERR_GUARD ||
        hf_packet_copy(&slot, 4U, 1U, first, 2U, fault) != HF_MUT_ERR_CAPACITY ||
        hf_packet_word(first) != 0x05060708UL ||
        hf_packet_copy(&slot, 4U, 1U, first, 4U, fault)) return 131;
    obs->packet_first = hf_packet_word(first);
    if (obs->packet_first != 0x01020308UL) return HF_MUT_FAULT_COPY_TAIL;
    if (hf_packet_release(&slot, 4U)) return 132;
    if (hf_packet_reclaim(&slot, fault) != HF_MUT_ERR_PENDING) return HF_MUT_FAULT_RECLAIM_DMA;
    if (hf_packet_release(&slot, 3U) || hf_packet_reclaim(&slot, fault) ||
        hf_packet_replace(&slot, update, 1U) || hf_packet_publish(&slot)) return 133;
    if (hf_packet_acquire(&slot, 0U, fault) != HF_MUT_ERR_GUARD) return HF_MUT_FAULT_REVIVE_TICKET;
    if (hf_packet_acquire(&slot, 6U, fault)) return 134;
    if (hf_packet_copy(&slot, 6U, 1U, second, 4U, fault) != HF_MUT_ERR_STALE_HANDLE)
        return HF_MUT_FAULT_STALE_SNAPSHOT;
    if (hf_packet_word(second) != 0x05060708UL ||
        hf_packet_copy(&slot, 6U, 2U, second, 4U, fault) ||
        hf_packet_release(&slot, 6U) || hf_packet_reclaim(&slot, fault)) return 135;
    obs->packet_second = hf_packet_word(second);
    obs->packet_event = slot.event;
    obs->packet_retired = slot.retired;
    obs->packet_backing = hf_packet_word(slot.bytes);
    slot.event = ~0U;
    if (hf_packet_replace(&slot, first, 4U) != HF_MUT_ERR_OVERFLOW ||
        slot.event != ~0U || slot.length != 1U || hf_packet_word(slot.bytes) != 0x09020304UL) return 136;
    return HF_MUT_OK;
}

int hf_run_mutation_oracle(int fault_mode, hf_mut_obs_t *obs) {
    hf_local_cell_t lc;
    hf_close_debt_t debt;
    hf_close_debt_t bad_debt;
    hf_move_result_t mres;
    hf_cell_rec_t rec;
    hf_borrow_cell_t bc;
    unsigned int g1 = 0U, g2 = 0U, g_bad = 0U, gw = 0U;
    hf_count_cell_t cc, cc_a, cc_b;
    hf_count_handle_t h1, h2, h_old;
    hf_exit_env_t env;
    int rc;
    int k;

    /* Part 1: LocalCell selective invariant lifting, replace, take/put */
    lc.id = 1U;
    lc.supports_empty = 1;
    lc.is_open = 0;
    lc.open_scope = 0U;
    lc.lifted_mask = 0U;
    lc.is_empty = 0;
    lc.rec.val = 10U;
    lc.rec.aux = 7U;

    if (hf_lc_open(&lc, 1U, HF_CLAUSE_VAL_MIN, &debt) != HF_MUT_OK) {
        return 90;
    }
    rc = hf_lc_open(&lc, 2U, HF_CLAUSE_AUX_EQ, &bad_debt);
    if (rc != HF_MUT_ERR_STATE) {
        return 91;
    }
    obs->lc_reopen_rc = rc;

    /* Unlifted aux clause violation rejected while open */
    rec.val = 10U;
    rec.aux = 99U;
    rc = hf_lc_write_open(&lc, &rec, fault_mode);
    if (rc != HF_MUT_ERR_INVARIANT || lc.rec.aux != 7U) {
        return HF_MUT_FAULT_UNLIFTED_WRITE;
    }
    obs->lc_unlifted_rc = rc;

    /* Lifted val clause may be temporarily broken while open */
    rec.val = 0U;
    rec.aux = 7U;
    if (hf_lc_write_open(&lc, &rec, HF_MUT_FAULT_NONE) != HF_MUT_OK) {
        return 92;
    }
    /* Close with broken lifted clause fails */
    rc = hf_lc_close(&lc, &debt, HF_MUT_FAULT_NONE);
    if (rc != HF_MUT_ERR_INVARIANT || !lc.is_open) {
        return 93;
    }
    obs->lc_broken_lift_rc = rc;

    /* Restore lifted clause, then reject wrong debt */
    rec.val = 25U;
    rec.aux = 7U;
    if (hf_lc_write_open(&lc, &rec, HF_MUT_FAULT_NONE) != HF_MUT_OK) {
        return 94;
    }
    bad_debt = debt;
    bad_debt.scope = 999U;
    rc = hf_lc_close(&lc, &bad_debt, fault_mode);
    if (rc != HF_MUT_ERR_DEBT || !lc.is_open) {
        return HF_MUT_FAULT_WRONG_DEBT_CLOSE;
    }
    obs->lc_wrong_debt_rc = rc;

    if (hf_lc_close(&lc, &debt, HF_MUT_FAULT_NONE) != HF_MUT_OK || lc.is_open) {
        return 95;
    }
    obs->lc_closed_val = lc.rec.val;
    obs->lc_closed_aux = lc.rec.aux;

    /* Linear single-move replace */
    rec.val = 50U;
    rec.aux = 7U;
    if (hf_lc_replace(&lc, &rec, &mres) != HF_MUT_OK) {
        return 96;
    }
    if (mres.displaced.val != 25U || lc.rec.val != 50U ||
        mres.copies_in_cell_old != 0U || mres.copies_returned_old != 1U ||
        mres.copies_in_cell_new != 1U || mres.copies_returned_new != 0U) {
        return 97;
    }
    obs->lc_rep_old = mres.displaced.val;
    obs->lc_rep_new = lc.rec.val;
    obs->lc_move_sum = mres.copies_in_cell_old + mres.copies_returned_old;

    /* Take / put roundtrip */
    if (hf_lc_take(&lc, &rec) != HF_MUT_OK || !lc.is_empty || rec.val != 50U) {
        return 98;
    }
    rc = hf_lc_take(&lc, &rec);
    if (rc != HF_MUT_ERR_STATE) {
        return 99;
    }
    obs->lc_double_take_rc = rc;
    rec.val = 12U;
    rec.aux = 7U;
    if (hf_lc_put(&lc, &rec) != HF_MUT_OK || lc.is_empty) {
        return 100;
    }
    rc = hf_lc_put(&lc, &rec);
    if (rc != HF_MUT_ERR_OCCUPIED) {
        return 101;
    }
    obs->lc_put_occ_rc = rc;

    /* Part 2: BorrowCell exclusion, bounded capacity, sealed guard IDs */
    rec.val = 5U;
    rec.aux = 7U;
    hf_bc_init(&bc, 2U, &rec);
    if (hf_bc_try_read(&bc, HF_MUT_FAULT_NONE, &g1) != HF_MUT_OK ||
        hf_bc_try_read(&bc, HF_MUT_FAULT_NONE, &g2) != HF_MUT_OK || g1 == g2) {
        return 102;
    }
    rc = hf_bc_try_write(&bc, &g_bad);
    if (rc != HF_MUT_ERR_CONFLICT) {
        return 103;
    }
    obs->bc_wr_conflict_rc = rc;

    rc = hf_bc_try_read(&bc, fault_mode, &g_bad);
    if (rc != HF_MUT_ERR_CAPACITY || bc.reader_count != 2U) {
        return HF_MUT_FAULT_READER_WRAP;
    }
    obs->bc_cap_rc = rc;

    rc = hf_bc_release_read(&bc, 999U, fault_mode);
    if (rc != HF_MUT_ERR_GUARD || bc.reader_count != 2U) {
        return HF_MUT_FAULT_FORGED_GUARD;
    }
    obs->bc_forged_rc = rc;

    if (hf_bc_release_read(&bc, g1, HF_MUT_FAULT_NONE) != HF_MUT_OK) {
        return 104;
    }
    rc = hf_bc_release_read(&bc, g1, HF_MUT_FAULT_NONE);
    if (rc != HF_MUT_ERR_GUARD) {
        return 105;
    }
    obs->bc_double_rel_rc = rc;
    if (hf_bc_release_read(&bc, g2, HF_MUT_FAULT_NONE) != HF_MUT_OK || bc.state != HF_BC_IDLE) {
        return 106;
    }

    if (hf_bc_try_write(&bc, &gw) != HF_MUT_OK || bc.state != HF_BC_WRITER) {
        return 107;
    }
    rc = hf_bc_try_read(&bc, HF_MUT_FAULT_NONE, &g_bad);
    if (rc != HF_MUT_ERR_CONFLICT) {
        return 108;
    }
    obs->bc_w_rd_conflict_rc = rc;
    rec.val = 6U;
    rec.aux = 7U;
    rc = hf_bc_release_write(&bc, gw + 100U, &rec);
    if (rc != HF_MUT_ERR_GUARD || bc.state != HF_BC_WRITER) {
        return 109;
    }
    obs->bc_wrong_w_rel_rc = rc;
    if (hf_bc_release_write(&bc, gw, &rec) != HF_MUT_OK || bc.state != HF_BC_IDLE) {
        return 110;
    }
    obs->bc_final_val = bc.val.val;
    obs->bc_final_state = bc.state;

    /* Part 3: CountCell conservation, cancel release, commutativity, retirement */
    hf_cc_init(&cc, 4U, 1U);
    if (hf_cc_issue_allowance(&cc, 1U, HF_MUT_U64_MAX - 2ULL) != HF_MUT_OK) {
        return 111;
    }
    rc = hf_cc_issue_allowance(&cc, 2U, 5ULL);
    if (rc != HF_MUT_ERR_OVERFLOW) {
        return 112;
    }
    obs->cc_ovf_rc = rc;
    if (hf_cc_cancel_precommit(&cc, 1U) != HF_MUT_OK ||
        cc.committed != 0ULL || hf_cc_outstanding(&cc) != 0ULL) {
        return 113;
    }
    obs->cc_cancel_out = hf_cc_outstanding(&cc);

    hf_cc_init(&cc_a, 5U, 1U);
    hf_cc_init(&cc_b, 5U, 1U);
    h1.cell_id = 5U; h1.gen = 1U; h1.index = 0U;
    h2.cell_id = 5U; h2.gen = 1U; h2.index = 1U;
    if (hf_cc_issue_allowance(&cc_a, 1U, 3ULL) != HF_MUT_OK ||
        hf_cc_issue_allowance(&cc_a, 2U, 2ULL) != HF_MUT_OK ||
        hf_cc_issue_allowance(&cc_b, 1U, 3ULL) != HF_MUT_OK ||
        hf_cc_issue_allowance(&cc_b, 2U, 2ULL) != HF_MUT_OK) {
        return 114;
    }
    if (hf_cc_commit_add(&cc_a, &h1, 1U) != HF_MUT_OK ||
        hf_cc_commit_add(&cc_a, &h2, 2U) != HF_MUT_OK ||
        hf_cc_commit_add(&cc_b, &h2, 2U) != HF_MUT_OK ||
        hf_cc_commit_add(&cc_b, &h1, 1U) != HF_MUT_OK ||
        cc_a.committed != 5ULL || cc_a.committed != cc_b.committed) {
        return 115;
    }
    obs->cc_comm_a = cc_a.committed;
    obs->cc_comm_b = cc_b.committed;

    if (hf_cc_issue_allowance(&cc, 3U, 4ULL) != HF_MUT_OK) {
        return 116;
    }
    rc = hf_cc_retire_generation(&cc, fault_mode);
    if (rc != HF_MUT_ERR_PENDING || cc.gen != 1U) {
        return HF_MUT_FAULT_RETIRE_PENDING;
    }
    obs->cc_retire_pending_rc = rc;

    if (hf_cc_cancel_precommit(&cc, 3U) != HF_MUT_OK) {
        return 117;
    }
    if (hf_cc_retire_generation(&cc, HF_MUT_FAULT_NONE) != HF_MUT_OK || cc.gen != 2U) {
        return 118;
    }
    obs->cc_retired_gen = cc.gen;
    h_old.cell_id = 4U; h_old.gen = 1U; h_old.index = 0U;
    if (hf_cc_issue_allowance(&cc, 4U, 1ULL) != HF_MUT_OK) {
        return 119;
    }
    rc = hf_cc_commit_add(&cc, &h_old, 4U);
    if (rc != HF_MUT_ERR_STALE_HANDLE) {
        return 120;
    }
    obs->cc_stale_rc = rc;

    /* Part 4: ExitEnv closure */
    obs->ex_closed_debt_denied = 0;
    env.open_debts = 1U; env.read_guards = 0U; env.write_guards = 0U; env.unconsumed_tokens = 0U;
    for (k = HF_EXIT_RETURN; k <= HF_EXIT_DISCARD; k++) {
        if (!hf_exit_allowed(k, &env, HF_MUT_FAULT_NONE)) {
            obs->ex_closed_debt_denied += 1;
        }
    }
    env.open_debts = 0U; env.read_guards = 1U;
    for (k = HF_EXIT_RETURN; k <= HF_EXIT_DISCARD; k++) {
        if (hf_exit_allowed(k, &env, HF_MUT_FAULT_NONE)) {
            return 121;
        }
    }
    env.read_guards = 0U; env.write_guards = 1U;
    for (k = HF_EXIT_RETURN; k <= HF_EXIT_DISCARD; k++) {
        if (hf_exit_allowed(k, &env, HF_MUT_FAULT_NONE)) {
            return 122;
        }
    }
    env.write_guards = 0U; env.unconsumed_tokens = 1U;
    if (!hf_exit_allowed(HF_EXIT_RETURN, &env, HF_MUT_FAULT_NONE) ||
        !hf_exit_allowed(HF_EXIT_BREAK, &env, HF_MUT_FAULT_NONE) ||
        !hf_exit_allowed(HF_EXIT_CONTINUE, &env, HF_MUT_FAULT_NONE) ||
        !hf_exit_allowed(HF_EXIT_PROPAGATE_ERR, &env, HF_MUT_FAULT_NONE)) {
        return 123;
    }
    obs->ex_ret_tok_ok = 1;
    obs->ex_await_tok_denied = 0;
    for (k = HF_EXIT_AWAIT; k <= HF_EXIT_DISCARD; k++) {
        if (hf_exit_allowed(k, &env, fault_mode)) {
            return HF_MUT_FAULT_AWAIT_WITH_TOKEN;
        }
        obs->ex_await_tok_denied += 1;
    }
    return hf_packet_replay(fault_mode, obs);
}
"""

_MUTATION_POS_DRIVER_C: Final[str] = """\
#include <stdio.h>
int main(void) {
    hf_mut_obs_t obs;
    int rc = hf_run_mutation_oracle(HF_MUT_FAULT_NONE, &obs);
    if (rc != 0) return rc;
    printf(
        "lc_unlifted_rc=%d lc_reopen_rc=%d lc_wrong_debt_rc=%d lc_broken_lift_rc=%d "
        "lc_closed_val=%u lc_closed_aux=%u lc_rep_old=%u lc_rep_new=%u lc_move_sum=%u "
        "lc_double_take_rc=%d lc_put_occ_rc=%d "
        "bc_wr_conflict_rc=%d bc_cap_rc=%d bc_forged_rc=%d bc_double_rel_rc=%d "
        "bc_w_rd_conflict_rc=%d bc_wrong_w_rel_rc=%d bc_final_val=%u bc_final_state=%d "
        "cc_ovf_rc=%d cc_cancel_out=%u cc_comm_a=%u cc_comm_b=%u "
        "cc_retire_pending_rc=%d cc_retired_gen=%u cc_stale_rc=%d "
        "ex_closed_debt_denied=%d ex_ret_tok_ok=%d ex_await_tok_denied=%d "
        "packet_event=%u packet_retired=%u packet_copies=%08lx,%08lx packet_backing=%08lx\\n",
        obs.lc_unlifted_rc, obs.lc_reopen_rc, obs.lc_wrong_debt_rc, obs.lc_broken_lift_rc,
        obs.lc_closed_val, obs.lc_closed_aux, obs.lc_rep_old, obs.lc_rep_new, obs.lc_move_sum,
        obs.lc_double_take_rc, obs.lc_put_occ_rc,
        obs.bc_wr_conflict_rc, obs.bc_cap_rc, obs.bc_forged_rc, obs.bc_double_rel_rc,
        obs.bc_w_rd_conflict_rc, obs.bc_wrong_w_rel_rc, obs.bc_final_val, obs.bc_final_state,
        obs.cc_ovf_rc, (unsigned int)obs.cc_cancel_out,
        (unsigned int)obs.cc_comm_a, (unsigned int)obs.cc_comm_b,
        obs.cc_retire_pending_rc, obs.cc_retired_gen, obs.cc_stale_rc,
        obs.ex_closed_debt_denied, obs.ex_ret_tok_ok, obs.ex_await_tok_denied,
        obs.packet_event, obs.packet_retired, obs.packet_first, obs.packet_second, obs.packet_backing
    );
    return 0;
}
"""

_MUTATION_CCOMP_DRIVER_C: Final[str] = """\
int main(void) {
    hf_mut_obs_t obs;
    int rc = hf_run_mutation_oracle(HF_MUT_FAULT_NONE, &obs);
    if (rc != 0) return rc;
    if (obs.lc_unlifted_rc != HF_MUT_ERR_INVARIANT ||
        obs.lc_wrong_debt_rc != HF_MUT_ERR_DEBT ||
        obs.lc_closed_val != 25U || obs.lc_move_sum != 1U) return 201;
    if (obs.bc_wr_conflict_rc != HF_MUT_ERR_CONFLICT ||
        obs.bc_cap_rc != HF_MUT_ERR_CAPACITY ||
        obs.bc_forged_rc != HF_MUT_ERR_GUARD ||
        obs.bc_final_val != 6U || obs.bc_final_state != HF_BC_IDLE) return 202;
    if (obs.cc_ovf_rc != HF_MUT_ERR_OVERFLOW ||
        obs.cc_cancel_out != 0ULL ||
        obs.cc_comm_a != 5ULL || obs.cc_comm_b != 5ULL ||
        obs.cc_retire_pending_rc != HF_MUT_ERR_PENDING ||
        obs.cc_retired_gen != 2U ||
        obs.cc_stale_rc != HF_MUT_ERR_STALE_HANDLE) return 203;
    if (obs.ex_closed_debt_denied != 8 || obs.ex_ret_tok_ok != 1 || obs.ex_await_tok_denied != 4) return 204;
    if (obs.packet_event != 2U || obs.packet_retired != 89U || obs.packet_first != 0x01020308UL ||
        obs.packet_second != 0x09060708UL || obs.packet_backing != 0x09020304UL) return 205;
    return 0;
}
"""

_MUTATION_FAULT_CONTROLS: Final[tuple[tuple[str, str, int], ...]] = (
    ("unlifted_write", "HF_MUT_FAULT_UNLIFTED_WRITE", 11),
    ("wrong_debt_close", "HF_MUT_FAULT_WRONG_DEBT_CLOSE", 12),
    ("reader_wrap", "HF_MUT_FAULT_READER_WRAP", 13),
    ("forged_guard", "HF_MUT_FAULT_FORGED_GUARD", 14),
    ("retire_pending", "HF_MUT_FAULT_RETIRE_PENDING", 15),
    ("await_with_token", "HF_MUT_FAULT_AWAIT_WITH_TOKEN", 16),
    ("reclaim_dma", "HF_MUT_FAULT_RECLAIM_DMA", 17),
    ("read_dma", "HF_MUT_FAULT_READ_DMA", 18),
    ("revive_ticket", "HF_MUT_FAULT_REVIVE_TICKET", 19),
    ("stale_snapshot", "HF_MUT_FAULT_STALE_SNAPSHOT", 21),
    ("copy_tail", "HF_MUT_FAULT_COPY_TAIL", 22),
)


def verify_mutation_c11_oracle(*, ccomp_path: Path | None = None) -> dict[str, object]:
    """Compile and execute the freestanding C11 mutation-laws oracle and fault controls."""
    from toolchain import c11_oracle, first_slice

    resolved_ccomp = first_slice._resolve_ccomp(ccomp_path)
    if resolved_ccomp is None and ccomp_path is None:
        fallback = first_slice.default_freehold_ccomp() or first_slice.QUALIFIED_Q39_CCOMP
        if fallback.is_file():
            resolved_ccomp = fallback.resolve()

    return c11_oracle.replay(
        label="Q25kc",
        stem="mutation",
        prefix="holdfast-q25kc-c-",
        oracle=_MUTATION_ORACLE_C,
        positive_driver=_MUTATION_POS_DRIVER_C,
        expected_stdout=_MUTATION_ORACLE_EXPECTED_STDOUT,
        controls=_MUTATION_FAULT_CONTROLS,
        fault_body=lambda macro: f"hf_mut_obs_t obs; return hf_run_mutation_oracle({macro}, &obs);",
        ccomp=resolved_ccomp,
        ccomp_driver=_MUTATION_CCOMP_DRIVER_C,
    )


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entry point supporting ``--spec FILE`` JSON inspection or built-in qualification."""
    parser = argparse.ArgumentParser(description="Verify HoldFast cell and interference laws")
    parser.add_argument("--spec", type=Path, help="optional JSON scenario specification")
    parsed = parser.parse_args(list(argv) if argv is not None else None)
    checker = MutationCellChecker()
    if parsed.spec is not None:
        verdict = checker.run_spec(parsed.spec)
        payload: dict[str, object] = {
            "name": verdict.name,
            "accepted": verdict.accepted,
            "diagnostics": [
                {"code": d.code, "message": d.message, "premise": d.premise}
                for d in verdict.diagnostics
            ],
            "summary": verdict.summary,
        }
        print(json.dumps(payload, indent=2, sort_keys=True))
        return 0 if verdict.accepted else 1
    report = checker.run_qualification_suite()
    payload = {
        "all_passed": report.all_passed,
        "cases": [
            {
                "case_id": e.case_id,
                "expected_accepted": e.expected_accepted,
                "accepted": e.verdict.accepted,
                "matched": e.matched_expectation,
                "codes": [d.code for d in e.verdict.diagnostics],
            }
            for e in report.entries
        ],
    }
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0 if report.all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
