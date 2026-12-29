# SPDX-License-Identifier: Apache-2.0
"""Explicit bounded-pool manifest, quiescence, and checkpoint/restore verifier (Q25bx)."""

from __future__ import annotations

import argparse
import json
import re
from collections.abc import Mapping, Sequence
from dataclasses import asdict, dataclass, replace
from pathlib import Path
from typing import Literal

from toolchain import (
    elaborate,
    elaborate_types,
    gallina_module_name,
    parser,
    rocq_cache,
    solver_ledger,
)

TOOLS_DIR = Path(__file__).resolve().parents[1]
BOUNDED_POOL_V = TOOLS_DIR / "rocq" / "bounded_pool.v"
LINKS_V = TOOLS_DIR / "rocq" / "pool_links.v"
LIFETIME_V = TOOLS_DIR / "rocq" / "pool_lifetime.v"
LIFETIME_THEOREMS = (
    "reset_exact", "expiry_persists", "no_resurrection", "replacement_expires",
    "restore_expires", "reset_controls",
)
BINDING_THEOREMS = (
    "identity_test", "borrow_guard", "close_guard", "borrow_step", "close_step",
    "recycle_guard", "recycle_step", "allocation_step", "follow_step", "reset_guard", "reset_step",
    "redirect_step", "stale_close",
)
LINK_THEOREMS = (
    "published_initialization", "resolved_origin", "replacement_requires_quiescence",
    "replacement_readback", "graph_reuse", "guarded_publication",
)


def verify_links() -> tuple[str, ...]:
    """Audit typed weak links against the same [pool](../rocq/bounded_pool.v) as trace replay."""
    units = [(path.name, path.read_bytes()) for path in (BOUNDED_POOL_V, LINKS_V, LIFETIME_V)]
    source = (TOOLS_DIR.parent / "examples/pool_links.hf").read_bytes()
    with parser.cached_build(TOOLS_DIR.parent) as compiled:
        checked = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))
    words = ("Require Import PoolSource.\nImport HoldFast_Examples_PoolLinks.\n"
             + elaborate_types._EXTENT_PRELUDE + elaborate_types._WORD_REPLAY_PRELUDE
             + Path(__file__).with_name("GradedByte.v").read_text(encoding="utf-8"))
    units.extend([
        ("PoolSource.v", checked.gallina.encode()),
        ("PoolWords.v", words.encode()),
        ("PoolBinding.v", Path(__file__).with_name("PoolBinding.v").read_bytes()),
    ])
    for name, source in units:
        text = source.decode("utf-8")
        solver_ledger.check_kernel_profile(text)
        if solver_ledger.ledger(text):
            raise ValueError(f"{name} must declare zero axioms")
    refs = tuple(f"PoolLinks.{name}" for name in LINK_THEOREMS)
    refs += tuple(f"PoolLifetime.{name}" for name in LIFETIME_THEOREMS)
    refs += tuple(f"PoolBinding.{name}" for name in BINDING_THEOREMS)
    module = gallina_module_name("Examples.PoolLinks")
    refs += tuple(f"{module}.{name}" for name in solver_ledger.math_exports(checked.gallina))
    axioms, _, _ = rocq_cache.verify_gallina_units(
        units, audit_imports=("pool_links", "pool_lifetime", "PoolSource", "PoolBinding"),
        theorem_refs=refs, module_name="PoolLinks",
        audit_filename="AuditPoolLinks.v", prefix="holdfast-pool-links-",
    )
    if axioms:
        raise ValueError(f"unexpected assumptions for pool links: {axioms}")
    return refs


type PoolOpKind = Literal[
    "alloc",
    "write",
    "read",
    "borrow_reader",
    "end_reader",
    "release",
    "reclaim",
    "add_surviving_ref",
    "drop_surviving_ref",
    "checkpoint",
    "restore_checkpoint",
    "copy_to_owned",
    "overwrite_scratch",
]

_VALID_OP_KINDS: dict[str, PoolOpKind] = {
    "alloc": "alloc",
    "write": "write",
    "read": "read",
    "borrow_reader": "borrow_reader",
    "end_reader": "end_reader",
    "release": "release",
    "reclaim": "reclaim",
    "add_surviving_ref": "add_surviving_ref",
    "drop_surviving_ref": "drop_surviving_ref",
    "checkpoint": "checkpoint",
    "restore_checkpoint": "restore_checkpoint",
    "copy_to_owned": "copy_to_owned",
    "overwrite_scratch": "overwrite_scratch",
}

_IDENT_RE = re.compile(r"[^A-Za-z0-9_]")


@dataclass(frozen=True)
class PoolManifest:
    """Fixed-capacity pool manifest governed by R-08-046 and R-08-047."""

    pool_id: int
    name: str
    capacity: int
    implicit_alloc: bool = False
    allow_retry: bool = False
    allow_cross_pool_borrow: bool = False
    slot_bytes: int | None = None


@dataclass(frozen=True)
class HandleSpec:
    """Generational slot handle targeting a specific pool, index, and generation."""

    pool_id: int
    idx: int
    gen: int


@dataclass(frozen=True)
class PoolOpSpec:
    """Single bounded-pool or checkpoint operation in a trace specification."""

    label: str
    kind: PoolOpKind
    pool_id: int = 0
    handle: HandleSpec | None = None
    slot_idx: int | None = None
    data: tuple[int, ...] = ()
    checkpoint: int | None = None
    ref_epoch: int | None = None
    ref_gen: int | None = None


@dataclass(frozen=True)
class PoolTraceSpec:
    """Complete bounded-pool trace specification for verification and Rocq replay."""

    name: str
    manifests: tuple[PoolManifest, ...]
    steps: tuple[PoolOpSpec, ...]
    expected_accepted: bool = True
    expected_refusal: str | None = None
    expected_owned_bytes: tuple[int, ...] | None = None
    owned_capacity_bytes: int = 0
    memory_budget_bytes: int | None = None


@dataclass(frozen=True)
class PoolUsage:
    """Simultaneous byte counts across all pools and the client's retained copy."""

    live_payload: int = 0
    pool_payload: int = 0
    occupied_backing: int = 0
    quarantined_backing: int = 0

    def maxima(self, other: PoolUsage) -> PoolUsage:
        return PoolUsage(
            max(self.live_payload, other.live_payload),
            max(self.pool_payload, other.pool_payload),
            max(self.occupied_backing, other.occupied_backing),
            max(self.quarantined_backing, other.quarantined_backing),
        )


@dataclass(frozen=True)
class PoolMemory:
    """A model reservation for the whole trace, including unused and quarantined slots."""

    pool_backing_bytes: int
    metadata_bytes: int
    owned_capacity_bytes: int
    reservation_bytes: int
    budget_bytes: int | None
    peak_bytes: PoolUsage = PoolUsage()
    final_bytes: PoolUsage = PoolUsage()


@dataclass(frozen=True)
class PoolVerdict:
    """Outcome of checking a bounded-pool trace and compiling its Gallina witness."""

    name: str
    accepted: bool
    refusal_reason: str | None
    errors: tuple[str, ...]
    owned_bytes: tuple[int, ...]
    final_pools: tuple[dict[str, object], ...]
    unchanged_inputs: bool
    emitted_gallina: str
    module_name: str
    audited_targets: tuple[str, ...]
    rocq_verified: bool = False
    memory: PoolMemory | None = None

    def memory_report(self) -> dict[str, object] | None:
        if self.memory is None:
            return None
        return dict[str, object](asdict(self.memory))

    def matches(self, spec: PoolTraceSpec) -> bool:
        return (
            self.name == spec.name
            and self.accepted == spec.expected_accepted
            and (spec.expected_refusal is None or self.refusal_reason == spec.expected_refusal)
            and (spec.expected_owned_bytes is None or self.owned_bytes == spec.expected_owned_bytes)
        )


@dataclass
class _SimSlot:
    state: Literal["free", "live", "quarantined"]
    gen: int
    bytes_data: tuple[int, ...] = ()
    readers: int = 0
    epoch: int = 0


@dataclass(frozen=True)
class _SimRef:
    pool_id: int
    idx: int
    gen: int
    epoch: int


@dataclass
class _SimPool:
    pool_id: int
    name: str
    capacity: int
    epoch: int
    slots: list[_SimSlot]
    refs: list[_SimRef]

    def snapshot(self) -> dict[str, object]:
        return {
            "pool_id": self.pool_id,
            "name": self.name,
            "capacity": self.capacity,
            "epoch": self.epoch,
            "slots": [
                {
                    "state": slot.state,
                    "gen": slot.gen,
                    "bytes": list(slot.bytes_data),
                    "readers": slot.readers,
                    "epoch": slot.epoch,
                }
                for slot in self.slots
            ],
            "refs": [
                {
                    "pool_id": ref.pool_id,
                    "idx": ref.idx,
                    "gen": ref.gen,
                    "epoch": ref.epoch,
                }
                for ref in self.refs
            ],
        }


def _sanitize_gallina_identifier(name: str) -> str:
    cleaned = _IDENT_RE.sub("_", name).strip("_")
    return cleaned or "Trace"


def _render_nat_list(values: Sequence[int]) -> str:
    if not values:
        return "[]"
    return "[" + "; ".join(str(v) for v in values) + "]"


def _render_handle(h: HandleSpec) -> str:
    return f"(BoundedPool.mkHandle {h.pool_id} {h.idx} {h.gen})"


def _render_surviving_ref(r: _SimRef) -> str:
    return f"(BoundedPool.mkSurvivingRef {r.pool_id} {r.idx} {r.gen} {r.epoch})"


def _render_pool(raw: Mapping[str, object]) -> str:
    pool_id = _as_int(raw.get("pool_id"), "pool_id")
    capacity = _as_int(raw.get("capacity"), "capacity")
    epoch = _as_int(raw.get("epoch"), "epoch")
    raw_slots = raw.get("slots")
    if not isinstance(raw_slots, list):
        raise TypeError("snapshot slots must be a list")
    slot_terms: list[str] = []
    for item in raw_slots:
        if not isinstance(item, Mapping):
            raise TypeError("snapshot slot entry must be a mapping")
        state = str(item.get("state"))
        gen = _as_int(item.get("gen"), "gen")
        if state == "free":
            slot_terms.append(f"(BoundedPool.SlotFree {gen})")
        elif state == "live":
            raw_bytes = item.get("bytes", [])
            if not isinstance(raw_bytes, list):
                raise TypeError("slot bytes must be a list")
            data = [_as_int(b, "byte") for b in raw_bytes]
            readers = _as_int(item.get("readers", 0), "readers")
            s_epoch = _as_int(item.get("epoch", 0), "epoch")
            slot_terms.append(f"(BoundedPool.SlotLive {gen} {_render_nat_list(data)} {readers} {s_epoch})")
        else:
            readers = _as_int(item.get("readers", 0), "readers")
            slot_terms.append(f"(BoundedPool.SlotQuarantined {gen} {readers})")
    raw_refs = raw.get("refs", [])
    if not isinstance(raw_refs, list):
        raise TypeError("snapshot refs must be a list")
    ref_terms: list[str] = []
    for item in raw_refs:
        if not isinstance(item, Mapping):
            raise TypeError("snapshot ref entry must be a mapping")
        ref_terms.append(
            f"(BoundedPool.mkSurvivingRef "
            f"{_as_int(item.get('pool_id'), 'pool_id')} "
            f"{_as_int(item.get('idx'), 'idx')} "
            f"{_as_int(item.get('gen'), 'gen')} "
            f"{_as_int(item.get('epoch'), 'epoch')})"
        )
    slots_expr = "[" + "; ".join(slot_terms) + "]" if slot_terms else "[]"
    refs_expr = "[" + "; ".join(ref_terms) + "]" if ref_terms else "[]"
    return f"(BoundedPool.mkPool {pool_id} {capacity} {epoch} {slots_expr} {refs_expr})"


def _as_int(value: object, field: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{field} must be an integer, got {value!r}")
    return value


def _as_bool(value: object, field: str, *, default: bool = False) -> bool:
    if value is None:
        return default
    if not isinstance(value, bool):
        raise TypeError(f"{field} must be a boolean, got {value!r}")
    return value


def _as_bytes_tuple(value: object, field: str) -> tuple[int, ...]:
    if value is None:
        return ()
    if not isinstance(value, list):
        raise TypeError(f"{field} must be a list of byte integers")
    out: list[int] = []
    for item in value:
        num = _as_int(item, field)
        if num < 0 or num > 255:
            raise ValueError(f"{field} byte value out of 0..255 range: {num}")
        out.append(num)
    return tuple(out)


def _parse_handle(raw: object, default_pool_id: int, raw_step: Mapping[str, object]) -> HandleSpec | None:
    if isinstance(raw, list) and len(raw) == 3:
        return HandleSpec(
            pool_id=_as_int(raw[0], "handle[0]"),
            idx=_as_int(raw[1], "handle[1]"),
            gen=_as_int(raw[2], "handle[2]"),
        )
    if isinstance(raw, Mapping):
        return HandleSpec(
            pool_id=_as_int(raw.get("pool_id", default_pool_id), "handle.pool_id"),
            idx=_as_int(raw.get("idx"), "handle.idx"),
            gen=_as_int(raw.get("gen"), "handle.gen"),
        )
    if "slot_idx" in raw_step and "gen" in raw_step:
        return HandleSpec(
            pool_id=_as_int(raw_step.get("handle_pool_id", default_pool_id), "handle_pool_id"),
            idx=_as_int(raw_step["slot_idx"], "slot_idx"),
            gen=_as_int(raw_step["gen"], "gen"),
        )
    return None


def spec_from_dict(raw: Mapping[str, object]) -> PoolTraceSpec:
    """Parse a JSON-compatible mapping into a validated `PoolTraceSpec`."""
    name_raw = raw.get("name")
    if not isinstance(name_raw, str) or not name_raw.strip():
        raise ValueError("spec.name must be a nonempty string")

    raw_manifests = raw.get("manifests")
    if not isinstance(raw_manifests, list) or not raw_manifests:
        raise ValueError("spec.manifests must be a nonempty list")

    manifests: list[PoolManifest] = []
    for entry in raw_manifests:
        if not isinstance(entry, Mapping):
            raise TypeError("each manifest entry must be an object")
        m_name = entry.get("name", f"pool_{entry.get('pool_id', 0)}")
        if not isinstance(m_name, str) or not m_name.strip():
            raise ValueError("manifest.name must be a nonempty string")
        manifests.append(
            PoolManifest(
                pool_id=_as_int(entry.get("pool_id", 0), "manifest.pool_id"),
                name=m_name,
                capacity=_as_int(entry.get("capacity"), "manifest.capacity"),
                implicit_alloc=_as_bool(entry.get("implicit_alloc"), "manifest.implicit_alloc"),
                allow_retry=_as_bool(entry.get("allow_retry"), "manifest.allow_retry"),
                allow_cross_pool_borrow=_as_bool(
                    entry.get("allow_cross_pool_borrow"), "manifest.allow_cross_pool_borrow"
                ),
                slot_bytes=_as_int(entry["slot_bytes"], "manifest.slot_bytes") if "slot_bytes" in entry else None,
            )
        )

    raw_steps = raw.get("steps")
    if not isinstance(raw_steps, list):
        raise TypeError("spec.steps must be a list")

    steps: list[PoolOpSpec] = []
    for idx, step in enumerate(raw_steps):
        if not isinstance(step, Mapping):
            raise TypeError(f"steps[{idx}] must be an object")
        kind_raw = step.get("kind")
        if not isinstance(kind_raw, str) or kind_raw not in _VALID_OP_KINDS:
            raise ValueError(f"steps[{idx}].kind invalid: {kind_raw!r}")
        kind = _VALID_OP_KINDS[kind_raw]
        label = str(step.get("label", f"step_{idx}"))
        pool_id = _as_int(step.get("pool_id", manifests[0].pool_id), f"steps[{idx}].pool_id")
        handle = _parse_handle(step.get("handle"), pool_id, step)
        slot_idx_raw = step.get("slot_idx")
        slot_idx = _as_int(slot_idx_raw, f"steps[{idx}].slot_idx") if slot_idx_raw is not None else None
        data = _as_bytes_tuple(step.get("data"), f"steps[{idx}].data")
        cp_raw = step.get("checkpoint")
        checkpoint = _as_int(cp_raw, f"steps[{idx}].checkpoint") if cp_raw is not None else None
        ep_raw = step.get("ref_epoch")
        ref_epoch = _as_int(ep_raw, f"steps[{idx}].ref_epoch") if ep_raw is not None else None
        gen_raw = step.get("ref_gen")
        ref_gen = _as_int(gen_raw, f"steps[{idx}].ref_gen") if gen_raw is not None else None
        steps.append(
            PoolOpSpec(
                label=label,
                kind=kind,
                pool_id=pool_id,
                handle=handle,
                slot_idx=slot_idx,
                data=data,
                checkpoint=checkpoint,
                ref_epoch=ref_epoch,
                ref_gen=ref_gen,
            )
        )

    exp_refusal_raw = raw.get("expected_refusal")
    exp_refusal = str(exp_refusal_raw) if exp_refusal_raw is not None else None
    exp_owned_raw = raw.get("expected_owned_bytes")
    exp_owned = (
        _as_bytes_tuple(exp_owned_raw, "expected_owned_bytes")
        if exp_owned_raw is not None
        else None
    )
    return PoolTraceSpec(
        name=name_raw,
        manifests=tuple(manifests),
        steps=tuple(steps),
        expected_accepted=_as_bool(raw.get("expected_accepted"), "expected_accepted", default=True),
        expected_refusal=exp_refusal,
        expected_owned_bytes=exp_owned,
        owned_capacity_bytes=_as_int(raw.get("owned_capacity_bytes", 0), "owned_capacity_bytes"),
        memory_budget_bytes=(_as_int(raw["memory_budget_bytes"], "memory_budget_bytes")
                             if "memory_budget_bytes" in raw else None),
    )


def spec_to_dict(spec: PoolTraceSpec) -> dict[str, object]:
    """Serialize a `PoolTraceSpec` into a JSON-compatible dictionary."""
    steps_out: list[dict[str, object]] = []
    for step in spec.steps:
        item: dict[str, object] = {
            "label": step.label,
            "kind": step.kind,
            "pool_id": step.pool_id,
        }
        if step.handle is not None:
            item["handle"] = {
                "pool_id": step.handle.pool_id,
                "idx": step.handle.idx,
                "gen": step.handle.gen,
            }
        if step.slot_idx is not None:
            item["slot_idx"] = step.slot_idx
        if step.data:
            item["data"] = list(step.data)
        if step.checkpoint is not None:
            item["checkpoint"] = step.checkpoint
        if step.ref_epoch is not None:
            item["ref_epoch"] = step.ref_epoch
        if step.ref_gen is not None:
            item["ref_gen"] = step.ref_gen
        steps_out.append(item)

    out: dict[str, object] = {
        "name": spec.name,
        "manifests": [
            {
                "pool_id": m.pool_id,
                "name": m.name,
                "capacity": m.capacity,
                "implicit_alloc": m.implicit_alloc,
                "allow_retry": m.allow_retry,
                "allow_cross_pool_borrow": m.allow_cross_pool_borrow,
                **({"slot_bytes": m.slot_bytes} if m.slot_bytes is not None else {}),
            }
            for m in spec.manifests
        ],
        "steps": steps_out,
        "expected_accepted": spec.expected_accepted,
    }
    if spec.expected_refusal is not None:
        out["expected_refusal"] = spec.expected_refusal
    if spec.expected_owned_bytes is not None:
        out["expected_owned_bytes"] = list(spec.expected_owned_bytes)
    if spec.owned_capacity_bytes:
        out["owned_capacity_bytes"] = spec.owned_capacity_bytes
    if spec.memory_budget_bytes is not None:
        out["memory_budget_bytes"] = spec.memory_budget_bytes
    return out


def _reserve(spec: PoolTraceSpec) -> PoolMemory | None:
    if (all(m.slot_bytes is None for m in spec.manifests)
            and spec.memory_budget_bytes is None and not spec.owned_capacity_bytes):
        return None
    if spec.owned_capacity_bytes < 0:
        raise ValueError("owned_capacity_bytes must be nonnegative")
    backing = metadata = 0
    for manifest in spec.manifests:
        if manifest.slot_bytes is None or manifest.slot_bytes <= 0:
            raise ValueError(f"pool {manifest.name}: accounting requires positive slot_bytes in every pool")
        backing += manifest.capacity * manifest.slot_bytes
        # Four header words, five slot words and a four-word reference entry per slot.
        metadata += 8 * (4 + 9 * manifest.capacity)
    total = backing + metadata + spec.owned_capacity_bytes
    if spec.memory_budget_bytes is not None and total > spec.memory_budget_bytes:
        raise ValueError(f"reservation of {total} bytes exceeds the {spec.memory_budget_bytes} byte budget")
    return PoolMemory(backing, metadata, spec.owned_capacity_bytes, total, spec.memory_budget_bytes)


def _measure(memory: PoolMemory, spec: PoolTraceSpec, pools: Mapping[int, _SimPool], owned: int) -> PoolMemory:
    if owned > memory.owned_capacity_bytes:
        raise ValueError("retained copy exceeds owned_capacity_bytes")
    payload = occupied = quarantined = 0
    for manifest in spec.manifests:
        pool = pools[manifest.pool_id]
        width = manifest.slot_bytes
        if width is None or len(pool.refs) > pool.capacity:
            raise ValueError(f"pool {pool.name}: reference table exceeds its reservation")
        for slot in pool.slots:
            if slot.state == "live":
                if len(slot.bytes_data) > width:
                    raise ValueError(f"pool {pool.name}: live payload exceeds slot_bytes")
                payload += len(slot.bytes_data)
                occupied += width
            elif slot.state == "quarantined":
                occupied += width
                quarantined += width
    current = PoolUsage(payload + owned, payload, occupied, quarantined)
    return replace(memory, peak_bytes=memory.peak_bytes.maxima(current), final_bytes=current)


class BoundedPoolChecker:
    """Checks fixed-capacity bounded pools, quiescence, checkpoints, and Rocq replay."""

    def load_spec(self, path: Path) -> PoolTraceSpec:
        """Load and validate a bounded-pool trace specification from a JSON file."""
        raw = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(raw, Mapping):
            raise TypeError(f"{path}: top-level JSON must be an object")
        return spec_from_dict(raw)

    def run_spec(self, spec: PoolTraceSpec | Path, *, verify_rocq: bool = False) -> PoolVerdict:
        """Execute `verify_trace` from either a `PoolTraceSpec` or a JSON spec file path."""
        resolved = self.load_spec(spec) if isinstance(spec, Path) else spec
        return self.verify_trace(resolved, verify_rocq=verify_rocq)

    def verify_trace(self, spec: PoolTraceSpec, *, verify_rocq: bool = False) -> PoolVerdict:
        """Verify manifests and trace transitions, compiling a non-stub Gallina replay proof."""
        manifest_errors = self._validate_manifests(spec.manifests)
        try:
            memory = _reserve(spec)
        except ValueError as error:
            manifest_errors.append(str(error))
            memory = None
        if manifest_errors:
            return PoolVerdict(
                name=spec.name,
                accepted=False,
                refusal_reason="ErrManifestViolation",
                errors=tuple(manifest_errors),
                owned_bytes=(),
                final_pools=(),
                unchanged_inputs=True,
                emitted_gallina="",
                module_name="",
                audited_targets=(),
                rocq_verified=False,
            )

        pools: dict[int, _SimPool] = {
            m.pool_id: _SimPool(
                pool_id=m.pool_id,
                name=m.name,
                capacity=m.capacity,
                epoch=0,
                slots=[_SimSlot("free", 0) for _ in range(m.capacity)],
                refs=[],
            )
            for m in spec.manifests
        }
        pool_order = [m.pool_id for m in spec.manifests]
        owned_bytes: tuple[int, ...] = ()
        compiled_ops: list[str] = []
        refusal_reason: str | None = None
        errors: list[str] = []
        hazard_prefix_ops: list[str] = []
        hazard_snapshot: dict[str, object] | None = None
        hazard_ref: _SimRef | None = None
        hazard_checkpoint: int | None = None
        pre_hazard_world_pools: list[dict[str, object]] = []
        pre_hazard_owned: tuple[int, ...] = ()

        for step in spec.steps:
            op_term, step_err, err_msg, hazard_info = self._execute_step(
                step, pools, owned_bytes
            )
            if op_term is not None:
                compiled_ops.append(op_term)
            if step_err is not None:
                refusal_reason = step_err
                if err_msg is not None and err_msg:
                    errors.append(f"{step.label}: {err_msg}")
                if hazard_info is not None:
                    hazard_snapshot, hazard_ref, hazard_checkpoint = hazard_info
                    hazard_prefix_ops = compiled_ops[:-1]
                    pre_hazard_world_pools = [pools[pid].snapshot() for pid in pool_order]
                    pre_hazard_owned = owned_bytes
                break
            if step.kind == "copy_to_owned" and step.handle is not None:
                pool = pools[step.pool_id]
                owned_bytes = pool.slots[step.handle.idx].bytes_data
            if memory is not None:
                try:
                    memory = _measure(memory, spec, pools, len(owned_bytes))
                except ValueError as error:
                    return PoolVerdict(
                        name=spec.name, accepted=False, refusal_reason="ErrManifestViolation",
                        errors=(f"{step.label}: {error}",), owned_bytes=(), final_pools=(),
                        unchanged_inputs=True, emitted_gallina="", module_name="", audited_targets=(),
                    )

        accepted = refusal_reason is None
        final_pools = tuple(pools[pid].snapshot() for pid in pool_order)
        mod_name, gallina, targets = self._compile_gallina(
            spec=spec,
            memory=memory,
            manifests=spec.manifests,
            compiled_ops=compiled_ops,
            accepted=accepted,
            refusal_reason=refusal_reason,
            final_pools=final_pools,
            owned_bytes=owned_bytes,
            hazard_prefix_ops=hazard_prefix_ops,
            hazard_snapshot=hazard_snapshot,
            hazard_ref=hazard_ref,
            hazard_checkpoint=hazard_checkpoint,
            pre_hazard_world_pools=pre_hazard_world_pools,
            pre_hazard_owned=pre_hazard_owned,
        )

        rocq_ok = False
        if verify_rocq and gallina:
            self.verify_gallina_in_rocq(mod_name, gallina, targets)
            rocq_ok = True

        return PoolVerdict(
            name=spec.name,
            accepted=accepted,
            refusal_reason=refusal_reason,
            errors=tuple(errors),
            owned_bytes=owned_bytes,
            final_pools=final_pools,
            unchanged_inputs=True,
            emitted_gallina=gallina,
            module_name=mod_name,
            audited_targets=targets,
            rocq_verified=rocq_ok,
            memory=memory,
        )

    def verify_gallina_in_rocq(
        self,
        module_name: str,
        gallina: str,
        audited_targets: Sequence[str],
    ) -> list[str]:
        """Compile `bounded_pool.v` + emitted trace proof in Rocq and audit via `rocqchk`."""
        return self._verify_gallina_batch(((module_name, gallina, audited_targets),))

    def _verify_gallina_batch(self, traces: Sequence[tuple[str, str, Sequence[str]]]) -> list[str]:
        units = [("bounded_pool.v", BOUNDED_POOL_V.read_bytes())]
        imports: list[str] = []
        theorem_refs: list[str] = []
        for module_name, gallina, audited_targets in traces:
            solver_ledger.check_kernel_profile(gallina)
            if solver_ledger.ledger(gallina):
                raise ValueError(f"{module_name}: emitted Gallina must declare zero axioms")
            unit_stem = f"trace_{_sanitize_gallina_identifier(module_name).lower()}"
            units.append((f"{unit_stem}.v", gallina.encode("utf-8")))
            imports.append(unit_stem)
            theorem_refs.extend(f"{unit_stem}.{module_name}.{target}" for target in audited_targets)
        reported_axioms, _, _ = rocq_cache.verify_gallina_units(
            units,
            audit_imports=imports,
            theorem_refs=theorem_refs,
            module_name=traces[0][0] if len(traces) == 1 else "BoundedPoolTrace",
            audit_filename="AuditTrace.v",
            prefix="holdfast-pool-",
        )
        if reported_axioms:
            raise ValueError(f"rocqchk reported unexpected axioms: {reported_axioms}")
        return reported_axioms

    def builtin_qualification_specs(self) -> tuple[PoolTraceSpec, ...]:
        """Return the built-in Q25bx qualification traces (restore hazard, owned copy, refusals)."""
        restore_hazard = PoolTraceSpec(
            name="ZeroCSharpRestoreHazard",
            manifests=(PoolManifest(pool_id=1, name="scratch", capacity=2, slot_bytes=4),),
            memory_budget_bytes=184,
            steps=(
                PoolOpSpec("cp1", "checkpoint", pool_id=1),
                PoolOpSpec("alloc_scratch", "alloc", pool_id=1, data=(11, 22, 33)),
                PoolOpSpec(
                    "list_points_into_scratch",
                    "add_surviving_ref",
                    pool_id=1,
                    slot_idx=0,
                    ref_gen=0,
                    ref_epoch=1,
                ),
                PoolOpSpec("restore_hazard", "restore_checkpoint", pool_id=1, checkpoint=1),
            ),
            expected_accepted=False,
            expected_refusal="ErrRestoreHazard",
        )

        owned_copy_overwrite = PoolTraceSpec(
            name="OwnedCopySurvivesOverwrite",
            manifests=(PoolManifest(pool_id=1, name="scratch", capacity=2, slot_bytes=4),),
            owned_capacity_bytes=3,
            memory_budget_bytes=187,
            steps=(
                PoolOpSpec("cp1", "checkpoint", pool_id=1),
                PoolOpSpec("alloc_scratch", "alloc", pool_id=1, data=(42, 77, 99)),
                PoolOpSpec(
                    "borrow_scratch",
                    "borrow_reader",
                    pool_id=1,
                    handle=HandleSpec(1, 0, 0),
                ),
                PoolOpSpec(
                    "list_points_into_scratch",
                    "add_surviving_ref",
                    pool_id=1,
                    slot_idx=0,
                    ref_gen=0,
                    ref_epoch=1,
                ),
                PoolOpSpec(
                    "copy_into_owned_backing",
                    "copy_to_owned",
                    pool_id=1,
                    handle=HandleSpec(1, 0, 0),
                ),
                PoolOpSpec(
                    "drop_scratch_ref",
                    "drop_surviving_ref",
                    pool_id=1,
                    slot_idx=0,
                    ref_gen=0,
                    ref_epoch=1,
                ),
                PoolOpSpec(
                    "end_scratch_loan",
                    "end_reader",
                    pool_id=1,
                    handle=HandleSpec(1, 0, 0),
                ),
                PoolOpSpec("reclaim_to_checkpoint", "restore_checkpoint", pool_id=1, checkpoint=1),
                PoolOpSpec(
                    "overwrite_scratch_sentinel",
                    "overwrite_scratch",
                    pool_id=1,
                    slot_idx=0,
                    data=(255, 255, 255),
                ),
            ),
            expected_accepted=True,
            expected_owned_bytes=(42, 77, 99),
        )

        exhaustion = PoolTraceSpec(
            name="CapacityExhaustion",
            manifests=(PoolManifest(pool_id=1, name="tiny", capacity=1, slot_bytes=4),),
            memory_budget_bytes=108,
            steps=(
                PoolOpSpec("fill_slot0", "alloc", pool_id=1, data=(1, 2)),
                PoolOpSpec("overflow_slot", "alloc", pool_id=1, data=(3, 4)),
            ),
            expected_accepted=False,
            expected_refusal="ErrCapacityExhausted",
        )

        cross_pool = PoolTraceSpec(
            name="CrossPoolBorrowRefused",
            manifests=(
                PoolManifest(pool_id=1, name="pool_a", capacity=1, slot_bytes=4),
                PoolManifest(pool_id=2, name="pool_b", capacity=1, slot_bytes=8),
            ),
            memory_budget_bytes=220,
            steps=(
                PoolOpSpec("alloc_a", "alloc", pool_id=1, data=(9, 8)),
                PoolOpSpec(
                    "borrow_via_pool_b",
                    "borrow_reader",
                    pool_id=2,
                    handle=HandleSpec(1, 0, 0),
                ),
            ),
            expected_accepted=False,
            expected_refusal="ErrCrossPool",
        )

        delayed = PoolTraceSpec(
            name="QuarantineAndReuse",
            manifests=(PoolManifest(pool_id=1, name="scratch", capacity=2, slot_bytes=4),),
            memory_budget_bytes=184,
            steps=(
                PoolOpSpec("first", "alloc", pool_id=1, data=(1, 2, 3, 4)),
                PoolOpSpec("retire", "release", pool_id=1, handle=HandleSpec(1, 0, 0)),
                PoolOpSpec("second", "alloc", pool_id=1, data=(5,)),
                PoolOpSpec("quiescent", "reclaim", pool_id=1, slot_idx=0),
                PoolOpSpec("retire_second", "release", pool_id=1, handle=HandleSpec(1, 1, 0)),
                PoolOpSpec("free_second", "reclaim", pool_id=1, slot_idx=1),
                PoolOpSpec("reuse", "alloc", pool_id=1, data=(6,)),
            ),
        )
        return (restore_hazard, owned_copy_overwrite, exhaustion, cross_pool, delayed)

    def qualify_builtin(self, *, verify_rocq: bool = False) -> tuple[PoolVerdict, ...]:
        """Run all built-in Q25bx qualification traces."""
        verdicts = tuple(self.verify_trace(spec) for spec in self.builtin_qualification_specs())
        if not verify_rocq:
            return verdicts
        traces = [
            (verdict.module_name, verdict.emitted_gallina, verdict.audited_targets)
            for verdict in verdicts if verdict.emitted_gallina
        ]
        if traces:
            self._verify_gallina_batch(traces)
        return tuple(replace(verdict, rocq_verified=True) if verdict.emitted_gallina else verdict
                     for verdict in verdicts)

    def _validate_manifests(self, manifests: Sequence[PoolManifest]) -> list[str]:
        errors: list[str] = []
        if not manifests:
            errors.append("at least one fixed pool manifest is required")
            return errors
        seen_ids: set[int] = set()
        for m in manifests:
            if m.pool_id in seen_ids:
                errors.append(f"duplicate pool_id {m.pool_id} in manifests")
            seen_ids.add(m.pool_id)
            if m.capacity < 0:
                errors.append(f"pool {m.name}: capacity must be nonnegative")
            if m.implicit_alloc:
                errors.append(f"pool {m.name}: R-08-046 forbids implicit allocation")
            if m.allow_retry:
                errors.append(f"pool {m.name}: R-08-046 forbids capacity/cleanup retry")
            if m.allow_cross_pool_borrow:
                errors.append(f"pool {m.name}: R-08-047 forbids cross-pool borrowing")
        return errors

    def _execute_step(
        self,
        step: PoolOpSpec,
        pools: dict[int, _SimPool],
        _owned_bytes: tuple[int, ...],
    ) -> tuple[
        str | None,
        str | None,
        str | None,
        tuple[dict[str, object], _SimRef, int] | None,
    ]:
        pool = pools.get(step.pool_id)
        if pool is None:
            return (None, "ErrPoolNotFound", f"unknown pool_id {step.pool_id}", None)

        kind = step.kind
        if kind == "alloc":
            op_term = f"(BoundedPool.OpAlloc {step.pool_id} {_render_nat_list(step.data)})"
            for slot in pool.slots:
                if slot.state == "free":
                    slot.state = "live"
                    slot.bytes_data = step.data
                    slot.readers = 0
                    slot.epoch = pool.epoch
                    return (op_term, None, None, None)
            return (op_term, "ErrCapacityExhausted", "pool capacity exhausted", None)

        if kind in ("write", "read", "borrow_reader", "end_reader", "copy_to_owned"):
            if step.handle is None:
                return (None, "ErrInvalidSlot", f"{kind} requires a handle", None)
            h = step.handle
            if kind == "write":
                op_term = f"(BoundedPool.OpWrite {step.pool_id} {_render_handle(h)} {_render_nat_list(step.data)})"
            elif kind == "read":
                op_term = f"(BoundedPool.OpRead {step.pool_id} {_render_handle(h)})"
            elif kind == "borrow_reader":
                op_term = f"(BoundedPool.OpBorrowReader {step.pool_id} {_render_handle(h)})"
            elif kind == "end_reader":
                op_term = f"(BoundedPool.OpEndReader {step.pool_id} {_render_handle(h)})"
            else:
                op_term = f"(BoundedPool.OpCopyToOwned {step.pool_id} {_render_handle(h)})"

            if h.pool_id != pool.pool_id:
                return (
                    op_term,
                    "ErrCrossPool",
                    f"cross-pool handle pool {h.pool_id} rejected by pool {pool.pool_id} (R-08-047)",
                    None,
                )
            if h.idx < 0 or h.idx >= len(pool.slots):
                return (op_term, "ErrInvalidSlot", f"slot index {h.idx} out of bounds", None)
            slot = pool.slots[h.idx]
            if slot.gen != h.gen:
                return (
                    op_term,
                    "ErrStaleGeneration",
                    f"stale generation handle gen={h.gen}, slot gen={slot.gen}",
                    None,
                )
            if slot.state != "live" and not (kind == "end_reader" and slot.state == "quarantined"):
                return (op_term, "ErrInvalidSlot", f"slot {h.idx} is not live ({slot.state})", None)
            if kind == "write":
                if slot.readers or any(ref.idx == h.idx for ref in pool.refs):
                    return (op_term, "ErrNotQuiescent", f"slot {h.idx} still has readers or references", None)
                slot.bytes_data = step.data
            elif kind == "borrow_reader":
                slot.readers += 1
            elif kind == "end_reader":
                if slot.readers == 0:
                    return (op_term, "ErrNoActiveReader", f"slot {h.idx} has zero active readers", None)
                slot.readers -= 1
            return (op_term, None, None, None)

        if kind == "release":
            if step.handle is None:
                return (None, "ErrInvalidSlot", "release requires a handle", None)
            h = step.handle
            op_term = f"(BoundedPool.OpRelease {step.pool_id} {_render_handle(h)})"
            if h.pool_id != pool.pool_id:
                return (
                    op_term,
                    "ErrCrossPool",
                    f"cross-pool release pool {h.pool_id} rejected by pool {pool.pool_id}",
                    None,
                )
            if h.idx < 0 or h.idx >= len(pool.slots):
                return (op_term, "ErrInvalidSlot", f"slot index {h.idx} out of bounds", None)
            slot = pool.slots[h.idx]
            if slot.gen != h.gen:
                return (
                    op_term,
                    "ErrStaleGeneration",
                    f"stale generation handle gen={h.gen}, slot gen={slot.gen}",
                    None,
                )
            if slot.state != "live":
                return (
                    op_term,
                    "ErrDoubleFree",
                    f"double-free refused on {slot.state} slot {h.idx}",
                    None,
                )
            slot.state = "quarantined"
            slot.bytes_data = ()
            return (op_term, None, None, None)

        if kind == "reclaim":
            if step.slot_idx is None:
                return (None, "ErrInvalidSlot", "reclaim requires slot_idx", None)
            idx = step.slot_idx
            op_term = f"(BoundedPool.OpReclaim {step.pool_id} {idx})"
            if idx < 0 or idx >= len(pool.slots):
                return (op_term, "ErrInvalidSlot", f"slot index {idx} out of bounds", None)
            slot = pool.slots[idx]
            if slot.state == "free":
                return (op_term, "ErrInvalidSlot", f"slot {idx} is already free", None)
            if slot.state == "live":
                return (op_term, "ErrNotQuiescent", f"slot {idx} is still live", None)
            has_ref = any(r.pool_id == pool.pool_id and r.idx == idx for r in pool.refs)
            if slot.readers > 0 or has_ref:
                return (
                    op_term,
                    "ErrNotQuiescent",
                    f"quiescence gate blocked reclaim of slot {idx} (readers={slot.readers}, has_ref={has_ref})",
                    None,
                )
            slot.state = "free"
            slot.gen += 1
            slot.bytes_data = ()
            slot.readers = 0
            slot.epoch = 0
            return (op_term, None, None, None)

        if kind in ("add_surviving_ref", "drop_surviving_ref"):
            if step.slot_idx is None or step.ref_gen is None or step.ref_epoch is None:
                return (None, "ErrInvalidSlot", f"{kind} requires slot_idx, ref_gen, and ref_epoch", None)
            target_pool = step.handle.pool_id if step.handle is not None else step.pool_id
            ref = _SimRef(
                pool_id=target_pool,
                idx=step.slot_idx,
                gen=step.ref_gen,
                epoch=step.ref_epoch,
            )
            gallina_constructor = "OpAddSurvivingRef" if kind == "add_surviving_ref" else "OpDropSurvivingRef"
            op_term = f"(BoundedPool.{gallina_constructor} {step.pool_id} {_render_surviving_ref(ref)})"
            if ref.pool_id != pool.pool_id:
                return (op_term, "ErrCrossPool", "surviving ref pool mismatch", None)
            if kind == "add_surviving_ref":
                if not 0 <= ref.idx < len(pool.slots):
                    return (op_term, "ErrInvalidSlot", "reference index is outside the pool", None)
                slot = pool.slots[ref.idx]
                if slot.gen != ref.gen:
                    return (op_term, "ErrStaleGeneration", "reference generation differs from its slot", None)
                if slot.state != "live":
                    return (op_term, "ErrInvalidSlot", "only live backing can acquire a reference", None)
                if slot.epoch != ref.epoch:
                    return (op_term, "ErrInvalidEpoch", "reference epoch differs from its allocation", None)
                pool.refs.insert(0, ref)
            elif ref not in pool.refs:
                return (op_term, "ErrMissingReference", "no matching outstanding reference", None)
            else:
                pool.refs.remove(ref)
            return (op_term, None, None, None)

        if kind == "checkpoint":
            op_term = f"(BoundedPool.OpCheckpoint {step.pool_id})"
            pool.epoch += 1
            return (op_term, None, None, None)

        if kind == "restore_checkpoint":
            if step.checkpoint is None:
                return (None, "ErrInvalidSlot", "restore_checkpoint requires checkpoint", None)
            cp = step.checkpoint
            op_term = f"(BoundedPool.OpRestoreCheckpoint {step.pool_id} {cp})"
            hazard_ref = next(
                (r for r in pool.refs if r.pool_id == pool.pool_id and r.epoch >= cp),
                None,
            )
            if hazard_ref is not None:
                return (
                    op_term,
                    "ErrRestoreHazard",
                    (
                        f"Zero C# restore hazard: surviving ref to slot {hazard_ref.idx} "
                        f"at epoch {hazard_ref.epoch} >= checkpoint {cp}"
                    ),
                    (pool.snapshot(), hazard_ref, cp),
                )
            blocking = any(
                s.state == "live" and s.epoch >= cp and s.readers > 0 for s in pool.slots
            )
            if blocking:
                return (
                    op_term,
                    "ErrRestoreHazard",
                    f"active scratch readers at epoch >= checkpoint {cp} block reclaim",
                    None,
                )
            for s in pool.slots:
                if s.state == "live" and s.epoch >= cp:
                    s.state = "free"
                    s.gen += 1
                    s.bytes_data = ()
                    s.readers = 0
                    s.epoch = 0
            return (op_term, None, None, None)

        # kind == "overwrite_scratch"
        if step.slot_idx is None:
            return (None, "ErrInvalidSlot", "overwrite_scratch requires slot_idx", None)
        idx = step.slot_idx
        op_term = f"(BoundedPool.OpOverwriteScratch {step.pool_id} {idx} {_render_nat_list(step.data)})"
        if idx < 0 or idx >= len(pool.slots):
            return (op_term, "ErrInvalidSlot", f"slot index {idx} out of bounds", None)
        slot = pool.slots[idx]
        if slot.state != "free":
            return (
                op_term,
                "ErrInvalidSlot",
                f"overwrite_scratch requires a reclaimed free slot, got {slot.state}",
                None,
            )
        slot.state = "live"
        slot.bytes_data = step.data
        slot.readers = 0
        slot.epoch = pool.epoch
        return (op_term, None, None, None)

    def _compile_gallina(
        self,
        *,
        spec: PoolTraceSpec,
        memory: PoolMemory | None,
        manifests: Sequence[PoolManifest],
        compiled_ops: Sequence[str],
        accepted: bool,
        refusal_reason: str | None,
        final_pools: Sequence[dict[str, object]],
        owned_bytes: tuple[int, ...],
        hazard_prefix_ops: Sequence[str],
        hazard_snapshot: dict[str, object] | None,
        hazard_ref: _SimRef | None,
        hazard_checkpoint: int | None,
        pre_hazard_world_pools: Sequence[dict[str, object]],
        pre_hazard_owned: tuple[int, ...],
    ) -> tuple[str, str, tuple[str, ...]]:
        mod_name = f"BoundedPoolTrace_{_sanitize_gallina_identifier(spec.name)}"
        init_pools_expr = (
            "[" + "; ".join(f"(BoundedPool.init_pool {m.pool_id} {m.capacity})" for m in manifests) + "]"
        )
        ops_expr = "[\n    " + ";\n    ".join(compiled_ops) + "\n  ]" if compiled_ops else "[]"

        lines: list[str] = [
            # REUSE-IgnoreStart
            "(* SPDX-License-Identifier: Apache-2.0 *)",
            # REUSE-IgnoreEnd
            "From Stdlib Require Import Lists.List Arith.PeanoNat.",
            "Import ListNotations.",
            "Require Import bounded_pool.",
            f"Module {mod_name}.",
            f"Definition init_world : BoundedPool.WorldState :=\n  BoundedPool.mkWorld {init_pools_expr} [].",
            f"Definition trace_ops : list BoundedPool.PoolOp :=\n  {ops_expr}.",
        ]
        targets: list[str] = []

        if accepted:
            final_pools_expr = "[" + "; ".join(_render_pool(p) for p in final_pools) + "]"
            lines.extend([
                "Definition expected_world : BoundedPool.WorldState :=",
                f"  BoundedPool.mkWorld {final_pools_expr} {_render_nat_list(owned_bytes)}.",
                "Theorem trace_replay :",
                "  BoundedPool.eval_trace init_world trace_ops = BoundedPool.TraceAccepted expected_world.",
                "Proof.",
                "  exact eq_refl.",
                "Qed.",
                "Lemma init_pools_wf :",
                "  Forall BoundedPool.pool_wf (BoundedPool.w_pools init_world).",
                "Proof.",
                "  repeat constructor; apply BoundedPool.init_pool_wf.",
                "Qed.",
                "Theorem trace_capacity_preserved :",
                "  Forall BoundedPool.pool_wf (BoundedPool.w_pools expected_world).",
                "Proof.",
                "  exact (BoundedPool.eval_trace_capacity_invariant trace_ops init_world expected_world init_pools_wf trace_replay).",
                "Qed.",
            ])
            targets.extend(["trace_replay", "trace_capacity_preserved"])
            if owned_bytes:
                lines.extend([
                    "Theorem trace_owned_bytes_preserved :",
                    f"  BoundedPool.w_owned expected_world = {_render_nat_list(owned_bytes)}.",
                    "Proof.",
                    "  exact eq_refl.",
                    "Qed.",
                ])
                targets.append("trace_owned_bytes_preserved")
        elif refusal_reason is not None:
            lines.extend([
                "Theorem trace_replay_refused :",
                f"  BoundedPool.eval_trace init_world trace_ops = BoundedPool.TraceRefused BoundedPool.{refusal_reason}.",
                "Proof.",
                "  exact eq_refl.",
                "Qed.",
            ])
            targets.append("trace_replay_refused")
            if (
                refusal_reason == "ErrRestoreHazard"
                and hazard_snapshot is not None
                and hazard_ref is not None
                and hazard_checkpoint is not None
            ):
                prefix_expr = (
                    "[\n    " + ";\n    ".join(hazard_prefix_ops) + "\n  ]"
                    if hazard_prefix_ops
                    else "[]"
                )
                pre_pools_expr = "[" + "; ".join(_render_pool(p) for p in pre_hazard_world_pools) + "]"
                lines.extend([
                    f"Definition hazard_prefix : list BoundedPool.PoolOp :=\n  {prefix_expr}.",
                    f"Definition pre_hazard_world : BoundedPool.WorldState :=\n  BoundedPool.mkWorld {pre_pools_expr} {_render_nat_list(pre_hazard_owned)}.",
                    f"Definition hazard_pool : BoundedPool.Pool :=\n  {_render_pool(hazard_snapshot)}.",
                    f"Definition hazard_ref : BoundedPool.SurvivingRef :=\n  {_render_surviving_ref(hazard_ref)}.",
                    "Theorem trace_restore_hazard_prefix :",
                    "  BoundedPool.eval_trace init_world hazard_prefix = BoundedPool.TraceAccepted pre_hazard_world.",
                    "Proof.",
                    "  exact eq_refl.",
                    "Qed.",
                    "Theorem trace_restore_hazard_witness :",
                    f"  BoundedPool.restore_checkpoint hazard_pool {hazard_checkpoint} = None.",
                    "Proof.",
                    f"  exact (BoundedPool.checkpoint_reclaim_refused_with_surviving_ref hazard_pool {hazard_checkpoint} hazard_ref ltac:(cbn; repeat (try (left; reflexivity); right)) eq_refl ltac:(cbn; apply Nat.leb_le; reflexivity)).",
                    "Qed.",
                ])
                targets.extend(["trace_restore_hazard_prefix", "trace_restore_hazard_witness"])

        if memory is not None:
            widths = _render_nat_list([m.slot_bytes for m in manifests if m.slot_bytes is not None])
            owned = memory.owned_capacity_bytes
            peak, final = memory.peak_bytes, memory.final_bytes
            lines.extend([
                f"Definition widths := {widths}.",
                "Theorem trace_memory :",
                f"  BoundedPool.reservation (BoundedPool.w_pools init_world) widths {owned} =",
                f"    ({memory.pool_backing_bytes}, {memory.metadata_bytes}, {memory.reservation_bytes}) /\\",
            ])
            if memory.budget_bytes is not None:
                lines.append(f"  Nat.leb {memory.reservation_bytes} {memory.budget_bytes} = true /\\")
            lines.extend([
                f"  BoundedPool.measure_trace widths {owned} init_world trace_ops = Some (",
                f"    BoundedPool.mkUsage {peak.live_payload} {peak.pool_payload} {peak.occupied_backing} {peak.quarantined_backing},",
                f"    BoundedPool.mkUsage {final.live_payload} {final.pool_payload} {final.occupied_backing} {final.quarantined_backing}).",
                "Proof. repeat split; reflexivity. Qed.",
            ])
            targets.append("trace_memory")
        lines.append(f"End {mod_name}.")
        return mod_name, "\n".join(lines) + "\n", tuple(targets)


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entrypoint supporting `--spec FILE` JSON input or built-in qualification."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spec", type=Path, help="JSON bounded-pool trace specification file")
    parser.add_argument("--replay-rocq", "--rocq", action="store_true", help="verify compiled Gallina trace in Rocq + rocqchk")
    args = parser.parse_args(list(argv) if argv is not None else None)

    checker = BoundedPoolChecker()
    if args.spec is not None:
        spec = checker.load_spec(args.spec)
        verdict = checker.run_spec(spec, verify_rocq=args.replay_rocq)
        payload: object = {
            "name": verdict.name,
            "accepted": verdict.accepted,
            "refusal_reason": verdict.refusal_reason,
            "errors": list(verdict.errors),
            "owned_bytes": list(verdict.owned_bytes),
            "memory": verdict.memory_report(),
            "unchanged_inputs": verdict.unchanged_inputs,
            "module_name": verdict.module_name,
            "rocq_verified": verdict.rocq_verified,
        }
        print(json.dumps(payload, indent=2))
        return 0 if verdict.matches(spec) else 1

    verdicts = checker.qualify_builtin(verify_rocq=args.replay_rocq)
    summary = [
        {
            "name": v.name,
            "accepted": v.accepted,
            "refusal_reason": v.refusal_reason,
            "owned_bytes": list(v.owned_bytes),
            "memory": v.memory_report(),
            "rocq_verified": v.rocq_verified,
        }
        for v in verdicts
    ]
    print(json.dumps({"results": summary}, indent=2))
    return 0 if all(v.matches(s) for v, s in zip(verdicts, checker.builtin_qualification_specs(), strict=True)) else 1


if __name__ == "__main__":
    raise SystemExit(main())
