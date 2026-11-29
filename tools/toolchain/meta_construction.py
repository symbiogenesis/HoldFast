# SPDX-License-Identifier: Apache-2.0
"""Hygienic scoped typed AST construction and indexed tagged-union codec derivation."""

from __future__ import annotations

import hashlib
import json
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from enum import StrEnum
from pathlib import Path
from types import TracebackType
from typing import Literal, cast

from toolchain import elaborate, parser
from toolchain.ast import HoldFastError
from toolchain.elaborate_types import CheckedElaboration
from toolchain.meta_descriptors import (
    SCHEMA_VERSION,
    TypeDescriptor,
    VariantDescriptor,
    WireField,
    WireFormat,
    WireVariant,
    reify_module_descriptors,
)

MAX_NODES = 4096
MAX_DEPTH = 64

type OwnershipKind = Literal["copyable", "owned", "loan", "capability", "static_desc"]
type HygienicErrorKind = Literal[
    "binder_escape",
    "cross_stage_leak",
    "linear_duplication",
    "budget_exhausted",
    "opaque_type",
    "wire_mismatch",
    "unknown_type",
    "elaboration_failed",
]

_LINEAR_OWNERSHIP: frozenset[str] = frozenset({"owned", "loan", "capability"})


class Stage(StrEnum):
    """Two-level phase classification for hygienic metaprogramming."""

    STATIC = "static"
    RUNTIME = "runtime"


class HygienicError(ValueError):
    """Structured refusal raised by hygienic construction or codec derivation."""

    def __init__(self, kind: HygienicErrorKind, message: str) -> None:
        super().__init__(message)
        self.kind = kind
        self.message = message


@dataclass(frozen=True)
class Binder:
    """A lexically scoped binder allocated by a HygieneScope."""

    binder_id: int
    name: str
    type_repr: str
    stage: Stage
    ownership: OwnershipKind
    scope_id: int


@dataclass(frozen=True)
class TypedFragment:
    """An open typed code fragment carrying hygiene, stage, effect, and use metadata."""

    expr: str
    type_repr: str
    stage: Stage
    ownership: OwnershipKind
    effects: frozenset[str] = frozenset()
    free_binders: frozenset[int] = frozenset()
    binder_uses: Mapping[int, int] = field(default_factory=dict)
    captures: tuple[int, ...] = ()
    is_statement_block: bool = False
    node_count: int = 1
    depth: int = 1


@dataclass
class _ScopeState:
    max_nodes: int
    max_depth: int
    next_name_id: int = 0
    next_binder_id: int = 0
    next_scope_id: int = 1
    total_nodes: int = 0
    active_scopes: set[int] = field(default_factory=lambda: {0})


class HygieneScope:
    """Lexical scope enforcing fresh names, binder containment, staging, linearity, and budgets."""

    def __init__(
        self,
        *,
        stage: Stage = Stage.RUNTIME,
        max_nodes: int = MAX_NODES,
        max_depth: int = MAX_DEPTH,
        _state: _ScopeState | None = None,
        _parent: HygieneScope | None = None,
        _scope_id: int = 0,
        _depth: int = 0,
    ) -> None:
        if max_nodes <= 0 or max_depth <= 0:
            raise HygienicError("budget_exhausted", "generation budgets must be strictly positive")
        if _state is None:
            self._state = _ScopeState(max_nodes=max_nodes, max_depth=max_depth)
        else:
            self._state = _state
        self._parent = _parent
        self.scope_id = _scope_id
        self.stage = stage
        self.depth = _depth
        self._binders: dict[int, Binder] = {}
        self._closed = False

    def __enter__(self) -> HygieneScope:
        if self._closed:
            raise HygienicError("binder_escape", f"cannot re-enter closed hygiene scope {self.scope_id}")
        return self

    def __exit__(
        self,
        exc_type: type[BaseException] | None,
        exc_val: BaseException | None,
        exc_tb: TracebackType | None,
    ) -> None:
        self.close()

    def close(self) -> None:
        self._closed = True
        self._state.active_scopes.discard(self.scope_id)

    def _charge_nodes(self, count: int) -> None:
        self._state.total_nodes += count
        if self._state.total_nodes > self._state.max_nodes:
            raise HygienicError(
                "budget_exhausted",
                f"generation node budget exceeded ({self._state.total_nodes} > {self._state.max_nodes})",
            )

    def _check_depth(self, extra_depth: int = 0) -> None:
        if self.depth + extra_depth > self._state.max_depth:
            raise HygienicError(
                "budget_exhausted",
                f"generation depth budget exceeded ({self.depth + extra_depth} > {self._state.max_depth})",
            )

    def fresh_name(self) -> str:
        """Allocate a deterministic fresh identifier (_hf_gen_0, _hf_gen_1, ...)."""
        index = self._state.next_name_id
        self._state.next_name_id += 1
        return f"_hf_gen_{index}"

    def child_scope(self, *, stage: Stage | None = None) -> HygieneScope:
        """Open a nested lexical scope sharing the root name counter and budgets."""
        if self._closed:
            raise HygienicError("binder_escape", f"cannot open child under closed scope {self.scope_id}")
        self._check_depth(1)
        scope_id = self._state.next_scope_id
        self._state.next_scope_id += 1
        self._state.active_scopes.add(scope_id)
        return HygieneScope(
            stage=self.stage if stage is None else stage,
            max_nodes=self._state.max_nodes,
            max_depth=self._state.max_depth,
            _state=self._state,
            _parent=self,
            _scope_id=scope_id,
            _depth=self.depth + 1,
        )

    def _lookup_binder(self, binder_id: int) -> Binder | None:
        curr: HygieneScope | None = self
        while curr is not None:
            if curr._closed or curr.scope_id not in self._state.active_scopes:
                return None
            if binder_id in curr._binders:
                return curr._binders[binder_id]
            curr = curr._parent
        return None

    def bind(
        self,
        type_repr: str,
        *,
        stage: Stage = Stage.RUNTIME,
        ownership: OwnershipKind = "copyable",
        name: str | None = None,
    ) -> Binder:
        """Bind a new variable in this scope using a deterministic fresh name by default."""
        if self._closed:
            raise HygienicError("binder_escape", f"cannot bind inside closed scope {self.scope_id}")
        self._charge_nodes(1)
        binder_id = self._state.next_binder_id
        self._state.next_binder_id += 1
        assigned_name = self.fresh_name() if name is None else name
        binder = Binder(
            binder_id=binder_id,
            name=assigned_name,
            type_repr=type_repr,
            stage=stage,
            ownership=ownership,
            scope_id=self.scope_id,
        )
        self._binders[binder_id] = binder
        return binder

    def var(self, binder: Binder) -> TypedFragment:
        """Reference an in-scope binder, refusing escaped or cross-stage-leaked references."""
        resolved = self._lookup_binder(binder.binder_id)
        if resolved is None or resolved is not binder:
            raise HygienicError(
                "binder_escape",
                f"binder '{binder.name}' (#{binder.binder_id}) is not in scope",
            )
        if self.stage == Stage.STATIC and binder.stage == Stage.RUNTIME:
            raise HygienicError(
                "cross_stage_leak",
                f"cannot reference runtime binder '{binder.name}' ({binder.ownership}) in static stage",
            )
        self._charge_nodes(1)
        return TypedFragment(
            expr=binder.name,
            type_repr=binder.type_repr,
            stage=self.stage,
            ownership=binder.ownership,
            effects=frozenset(),
            free_binders=frozenset({binder.binder_id}),
            binder_uses={binder.binder_id: 1},
            captures=(binder.binder_id,),
            node_count=1,
            depth=1,
        )

    def literal(
        self,
        expr: str,
        type_repr: str,
        *,
        stage: Stage = Stage.STATIC,
    ) -> TypedFragment:
        """Construct a closed literal fragment."""
        self._charge_nodes(1)
        return TypedFragment(
            expr=expr,
            type_repr=type_repr,
            stage=stage,
            ownership="copyable",
            effects=frozenset(),
            free_binders=frozenset(),
            binder_uses={},
            captures=(),
            node_count=1,
            depth=1,
        )

    def static_descriptor(self, descriptor: TypeDescriptor) -> TypedFragment:
        """Lift a reified type descriptor as a zero-authority static fragment."""
        self._charge_nodes(1)
        return TypedFragment(
            expr=f"/* desc:{descriptor.type_id}@{descriptor.descriptor_sha256[:12]} */",
            type_repr=f"TypeDesc<{descriptor.type_id}>",
            stage=Stage.STATIC,
            ownership="static_desc",
            effects=frozenset(),
            free_binders=frozenset(),
            binder_uses={},
            captures=(),
            node_count=1,
            depth=1,
        )

    def validate_fragment(self, fragment: TypedFragment) -> None:
        """Ensure every free binder referenced by `fragment` is still lexically in scope."""
        for binder_id in fragment.free_binders:
            if self._lookup_binder(binder_id) is None:
                raise HygienicError(
                    "binder_escape",
                    f"fragment '{fragment.expr}' references escaped binder #{binder_id}",
                )

    def _merge_linear_uses(
        self,
        fragments: Sequence[TypedFragment],
        *,
        duplication_evidence: str | None = None,
    ) -> dict[int, int]:
        combined: dict[int, int] = {}
        for frag in fragments:
            self.validate_fragment(frag)
            for binder_id, count in frag.binder_uses.items():
                combined[binder_id] = combined.get(binder_id, 0) + count
        for binder_id, total in combined.items():
            if total <= 1:
                continue
            binder = self._lookup_binder(binder_id)
            if binder is not None and binder.ownership in _LINEAR_OWNERSHIP and duplication_evidence is None:
                raise HygienicError(
                    "linear_duplication",
                    f"linear/owned binder '{binder.name}' ({binder.ownership}) referenced {total} times without duplication evidence",
                )
        return combined

    def lift_to_static(self, fragment: TypedFragment) -> TypedFragment:
        """Lift a closed pure static value, refusing runtime values, capabilities, or loans."""
        self.validate_fragment(fragment)
        if fragment.stage != Stage.STATIC:
            raise HygienicError(
                "cross_stage_leak",
                f"cannot lift runtime fragment '{fragment.expr}' ({fragment.ownership}) into static constant",
            )
        if fragment.ownership in _LINEAR_OWNERSHIP:
            raise HygienicError(
                "cross_stage_leak",
                f"cannot lift {fragment.ownership} authority '{fragment.expr}' into static constant",
            )
        if fragment.effects:
            raise HygienicError(
                "cross_stage_leak",
                f"cannot lift effectful fragment '{fragment.expr}' into static constant",
            )
        return fragment

    def duplicate_descriptor(self, fragment: TypedFragment) -> tuple[TypedFragment, TypedFragment]:
        """Duplicate a static descriptor (zero runtime authority), refusing linear owners."""
        self.validate_fragment(fragment)
        if fragment.ownership != "static_desc" or fragment.stage != Stage.STATIC:
            raise HygienicError(
                "linear_duplication",
                f"cannot duplicate non-descriptor fragment '{fragment.expr}' ({fragment.ownership}) without evidence",
            )
        self._charge_nodes(1)
        return fragment, fragment

    def effectful_call(
        self,
        callee: str,
        args: Sequence[TypedFragment],
        result_type: str,
        *,
        effects: frozenset[str] = frozenset({"read", "write"}),
        ownership: OwnershipKind = "copyable",
        duplication_evidence: str | None = None,
    ) -> TypedFragment:
        """Construct a call expression with explicit effect and linear-use accounting."""
        merged_uses = self._merge_linear_uses(args, duplication_evidence=duplication_evidence)
        depth = max((a.depth for a in args), default=0) + 1
        self._check_depth(depth)
        nodes = 1 + sum(a.node_count for a in args)
        self._charge_nodes(nodes)
        all_free = frozenset().union(*(a.free_binders for a in args))
        all_effects = effects.union(*(a.effects for a in args))
        arg_exprs = ", ".join(a.expr for a in args)
        return TypedFragment(
            expr=f"{callee}({arg_exprs})",
            type_repr=result_type,
            stage=Stage.RUNTIME,
            ownership=ownership,
            effects=all_effects,
            free_binders=all_free,
            binder_uses=merged_uses,
            captures=tuple(sorted(all_free)),
            node_count=nodes,
            depth=depth,
        )

    def pair(
        self,
        first: TypedFragment,
        second: TypedFragment,
        *,
        duplication_evidence: str | None = None,
    ) -> TypedFragment:
        """Pair two fragments, enforcing single-use linearity unless duplication evidence is provided."""
        merged_uses = self._merge_linear_uses((first, second), duplication_evidence=duplication_evidence)
        depth = max(first.depth, second.depth) + 1
        self._check_depth(depth)
        nodes = 1 + first.node_count + second.node_count
        self._charge_nodes(nodes)
        all_free = first.free_binders | second.free_binders
        all_effects = first.effects | second.effects
        stage = Stage.RUNTIME if (first.stage == Stage.RUNTIME or second.stage == Stage.RUNTIME) else Stage.STATIC
        ownership: OwnershipKind = (
            first.ownership
            if first.ownership in _LINEAR_OWNERSHIP
            else (second.ownership if second.ownership in _LINEAR_OWNERSHIP else "copyable")
        )
        return TypedFragment(
            expr=f"({first.expr}, {second.expr})",
            type_repr=f"({first.type_repr}, {second.type_repr})",
            stage=stage,
            ownership=ownership,
            effects=all_effects,
            free_binders=all_free,
            binder_uses=merged_uses,
            captures=tuple(sorted(all_free)),
            node_count=nodes,
            depth=depth,
        )


def bind_cbv_argument(
    scope: HygieneScope,
    arg_fragment: TypedFragment,
    body_builder: Callable[[HygieneScope, TypedFragment], TypedFragment],
    *,
    duplication_evidence: str | None = None,
) -> TypedFragment:
    """Emit a single CBV let-binding for an argument before building 0-use or N-use bodies."""
    scope.validate_fragment(arg_fragment)
    bound_name = scope.fresh_name()
    with scope.child_scope(stage=arg_fragment.stage) as inner:
        bound = inner.bind(
            arg_fragment.type_repr,
            stage=arg_fragment.stage,
            ownership=arg_fragment.ownership,
            name=bound_name,
        )
        bound_ref = TypedFragment(
            expr=bound.name,
            type_repr=bound.type_repr,
            stage=bound.stage,
            ownership=bound.ownership,
            effects=frozenset(),
            free_binders=frozenset({bound.binder_id}),
            binder_uses={bound.binder_id: 1},
            captures=(bound.binder_id,),
            node_count=1,
            depth=1,
        )
        body_fragment = body_builder(inner, bound_ref)
        inner.validate_fragment(body_fragment)
        bound_uses = body_fragment.binder_uses.get(bound.binder_id, 0)
        if (
            bound.ownership in _LINEAR_OWNERSHIP
            and bound_uses > 1
            and duplication_evidence is None
        ):
            raise HygienicError(
                "linear_duplication",
                f"CBV binding '{bound.name}' ({bound.ownership}) used {bound_uses} times without duplication evidence",
            )

    remaining_free = body_fragment.free_binders - {bound.binder_id}
    for free_id in remaining_free:
        if scope._lookup_binder(free_id) is None:
            raise HygienicError(
                "binder_escape",
                f"CBV body leaked out-of-scope binder #{free_id}",
            )

    scope._charge_nodes(1 + arg_fragment.node_count + body_fragment.node_count)
    merged_uses = dict(arg_fragment.binder_uses)
    for binder_id, count in body_fragment.binder_uses.items():
        if binder_id != bound.binder_id:
            merged_uses[binder_id] = merged_uses.get(binder_id, 0) + count

    if body_fragment.is_statement_block:
        rendered = f"let {bound_name} = {arg_fragment.expr};\n{body_fragment.expr}"
    else:
        rendered = f"let {bound_name} = {arg_fragment.expr} in {body_fragment.expr}"

    return TypedFragment(
        expr=rendered,
        type_repr=body_fragment.type_repr,
        stage=Stage.RUNTIME if (arg_fragment.stage == Stage.RUNTIME or body_fragment.stage == Stage.RUNTIME) else Stage.STATIC,
        ownership=body_fragment.ownership,
        effects=arg_fragment.effects | body_fragment.effects,
        free_binders=arg_fragment.free_binders | remaining_free,
        binder_uses=merged_uses,
        captures=tuple(sorted(arg_fragment.free_binders | remaining_free)),
        is_statement_block=body_fragment.is_statement_block,
        node_count=1 + arg_fragment.node_count + body_fragment.node_count,
        depth=max(arg_fragment.depth, body_fragment.depth) + 1,
    )


@dataclass(frozen=True)
class DerivationReceipt:
    """Content-addressed provenance sealing every input and generated output."""

    schema_version: int
    source_sha256: str
    descriptor_sha256: str
    wire_format_sha256: str
    expansion_path: tuple[str, ...]
    generated_sha256: str

    def to_dict(self) -> dict[str, object]:
        return {
            "schema_version": self.schema_version,
            "source_sha256": self.source_sha256,
            "descriptor_sha256": self.descriptor_sha256,
            "wire_format_sha256": self.wire_format_sha256,
            "expansion_path": list(self.expansion_path),
            "generated_sha256": self.generated_sha256,
        }


@dataclass(frozen=True)
class CodecDerivation:
    """Result of deriving, parsing, and elaborating an indexed tagged-union codec."""

    module_name: str
    type_id: str
    capacity: int
    wire_format: WireFormat
    descriptor: TypeDescriptor
    generated_source: bytes
    elaboration: CheckedElaboration
    receipt: DerivationReceipt

    def encode_bytes(self, variant_name: str, values: Mapping[str, int | bytes]) -> bytes:
        """Encode a concrete variant value according to the validated wire format."""
        variant = next((v for v in self.wire_format.variants if v.variant_name == variant_name), None)
        if variant is None:
            raise HygienicError("wire_mismatch", f"unknown variant '{variant_name}' for '{self.type_id}'")
        if not 0 <= variant.tag_byte <= 255:
            raise HygienicError("wire_mismatch", f"tag byte {variant.tag_byte} out of u8 range")
        out = bytearray([variant.tag_byte])
        length_cache: dict[str, int] = {}
        for wf in variant.fields:
            if wf.name not in values:
                raise HygienicError("wire_mismatch", f"missing field '{wf.name}' for variant '{variant_name}'")
            val = values[wf.name]
            if wf.wire_type in {"u8", "byte"}:
                if not isinstance(val, int) or isinstance(val, bool) or not 0 <= val <= 255:
                    raise HygienicError("wire_mismatch", f"field '{wf.name}' expects u8 integer in 0..255")
                out.append(val)
                length_cache[wf.name] = val
            elif wf.wire_type in {"u16", "u32", "u64"}:
                width = {"u16": 2, "u32": 4, "u64": 8}[wf.wire_type]
                if not isinstance(val, int) or isinstance(val, bool) or not 0 <= val < (1 << (8 * width)):
                    raise HygienicError("wire_mismatch", f"field '{wf.name}' out of {wf.wire_type} range")
                out.extend(val.to_bytes(width, self.wire_format.endianness))
                length_cache[wf.name] = val
            elif wf.wire_type in {"bytes", "length_prefixed_bytes"}:
                if not isinstance(val, (bytes, bytearray)):
                    raise HygienicError("wire_mismatch", f"field '{wf.name}' expects bytes payload")
                payload = bytes(val)
                max_len = self.capacity if wf.max_length is None else min(self.capacity, wf.max_length)
                if len(payload) > max_len:
                    raise HygienicError("wire_mismatch", f"payload length {len(payload)} exceeds capacity {max_len}")
                if wf.length_field is not None:
                    declared = length_cache.get(wf.length_field)
                    if declared is not None and declared != len(payload):
                        raise HygienicError(
                            "wire_mismatch",
                            f"payload length {len(payload)} disagrees with length field '{wf.length_field}'={declared}",
                        )
                out.extend(payload)
            else:
                raise HygienicError("wire_mismatch", f"unsupported wire field type '{wf.wire_type}'")
        return bytes(out)

    def decode_bytes(self, wire: bytes) -> tuple[str, dict[str, int | bytes], bytes]:
        """Decode concrete wire bytes with explicit tag, length, and capacity checks."""
        if not wire:
            raise HygienicError("wire_mismatch", "truncated packet: empty input")
        tag = wire[0]
        cursor = 1
        variant = next((v for v in self.wire_format.variants if v.tag_byte == tag), None)
        if variant is None:
            raise HygienicError("wire_mismatch", f"bad tag byte 0x{tag:02x}")
        decoded: dict[str, int | bytes] = {}
        for wf in variant.fields:
            if wf.wire_type in {"u8", "byte"}:
                if cursor >= len(wire):
                    raise HygienicError("wire_mismatch", f"truncated packet before field '{wf.name}'")
                val = wire[cursor]
                cursor += 1
                if wf.max_length is not None and val > wf.max_length:
                    raise HygienicError(
                        "wire_mismatch",
                        f"oversized field '{wf.name}': {val} > {wf.max_length}",
                    )
                decoded[wf.name] = val
            elif wf.wire_type in {"u16", "u32", "u64"}:
                width = {"u16": 2, "u32": 4, "u64": 8}[wf.wire_type]
                if cursor + width > len(wire):
                    raise HygienicError("wire_mismatch", f"truncated packet before {wf.wire_type} field '{wf.name}'")
                val = int.from_bytes(wire[cursor : cursor + width], self.wire_format.endianness)
                cursor += width
                decoded[wf.name] = val
            elif wf.wire_type in {"bytes", "length_prefixed_bytes"}:
                if wf.length_field is not None:
                    raw_len = decoded.get(wf.length_field)
                    if not isinstance(raw_len, int):
                        raise HygienicError("wire_mismatch", f"missing decoded length field '{wf.length_field}'")
                    payload_len = raw_len
                elif wf.max_length is not None:
                    payload_len = wf.max_length
                else:
                    raise HygienicError("wire_mismatch", f"missing length bound for field '{wf.name}'")
                if payload_len > self.capacity or (wf.max_length is not None and payload_len > wf.max_length):
                    raise HygienicError(
                        "wire_mismatch",
                        f"oversized payload length {payload_len} > capacity {self.capacity}",
                    )
                if cursor + payload_len > len(wire):
                    raise HygienicError(
                        "wire_mismatch",
                        f"truncated payload: needed {payload_len} bytes, remaining {len(wire) - cursor}",
                    )
                decoded[wf.name] = wire[cursor : cursor + payload_len]
                cursor += payload_len
            else:
                raise HygienicError("wire_mismatch", f"unsupported wire field type '{wf.wire_type}'")
        return variant.variant_name, decoded, wire[cursor:]


def _resolve_target_descriptor(
    descriptors: Mapping[str, TypeDescriptor],
    type_name: str,
) -> TypeDescriptor:
    if "." in type_name:
        for desc in descriptors.values():
            if desc.type_id == type_name:
                return desc
        raise HygienicError("unknown_type", f"unknown qualified type '{type_name}'")
    if type_name in descriptors:
        return descriptors[type_name]
    raise HygienicError("unknown_type", f"unknown type '{type_name}'")


def _validate_wire_against_descriptor(
    descriptor: TypeDescriptor,
    wire_format: WireFormat,
    capacity: int,
) -> dict[str, VariantDescriptor]:
    if descriptor.opaque:
        raise HygienicError(
            "opaque_type",
            f"cannot derive codec over opaque or cross-module private type '{descriptor.type_id}'",
        )
    if descriptor.kind != "union" or not descriptor.variants:
        raise HygienicError(
            "wire_mismatch",
            f"indexed tagged-union codec requires a non-empty union, got '{descriptor.kind}'",
        )
    if not 0 <= capacity <= 255:
        raise HygienicError(
            "wire_mismatch",
            f"codec capacity must fit in u8 length prefix (0..255), got {capacity}",
        )
    if wire_format.length_prefix_bytes != 1:
        raise HygienicError(
            "wire_mismatch",
            f"only 1-byte u8 length prefixes are supported, got {wire_format.length_prefix_bytes}",
        )
    by_name = {v.name: v for v in descriptor.variants}
    seen_tags: set[int] = set()
    seen_variants: set[str] = set()

    for wv in wire_format.variants:
        if wv.variant_name not in by_name:
            raise HygienicError(
                "wire_mismatch",
                f"wire format references unknown variant '{wv.variant_name}' on '{descriptor.type_id}'",
            )
        if wv.variant_name in seen_variants:
            raise HygienicError(
                "wire_mismatch",
                f"duplicate wire variant '{wv.variant_name}'",
            )
        seen_variants.add(wv.variant_name)
        if not 0 <= wv.tag_byte <= 255:
            raise HygienicError(
                "wire_mismatch",
                f"tag byte {wv.tag_byte} for '{wv.variant_name}' out of u8 range",
            )
        if wv.tag_byte in seen_tags:
            raise HygienicError(
                "wire_mismatch",
                f"duplicate wire tag byte 0x{wv.tag_byte:02x}",
            )
        seen_tags.add(wv.tag_byte)

        dv = by_name[wv.variant_name]
        wire_names = tuple(wf.name for wf in wv.fields)
        desc_names = tuple(df.name for df in dv.fields)
        if wire_names != desc_names:
            raise HygienicError(
                "wire_mismatch",
                f"wire field order {wire_names} does not match descriptor field order {desc_names} for '{dv.name}'",
            )

        preceding_scalar_fields: set[str] = set()
        for wf, df in zip(wv.fields, dv.fields, strict=True):
            if wf.wire_type in {"bytes", "length_prefixed_bytes"}:
                if wf.length_field is None and wf.max_length is None:
                    raise HygienicError(
                        "wire_mismatch",
                        f"missing length bound for payload field '{wf.name}' in variant '{dv.name}'",
                    )
                if wf.length_field is not None and wf.length_field not in preceding_scalar_fields:
                    raise HygienicError(
                        "wire_mismatch",
                        f"length_field '{wf.length_field}' must precede payload field '{wf.name}' in '{dv.name}'",
                    )
                if wf.max_length is not None and wf.max_length > capacity:
                    raise HygienicError(
                        "wire_mismatch",
                        f"field '{wf.name}' max_length {wf.max_length} exceeds capacity {capacity}",
                    )
            elif wf.wire_type in {"u8", "byte", "u16", "u32", "u64"}:
                if wf.max_length is not None and wf.max_length > capacity:
                    raise HygienicError(
                        "wire_mismatch",
                        f"field '{wf.name}' bound {wf.max_length} exceeds capacity {capacity}",
                    )
                if df.type_repr not in {"u8", "byte", "u16", "u32", "u64", "usize"}:
                    raise HygienicError(
                        "wire_mismatch",
                        f"wire type '{wf.wire_type}' incompatible with descriptor field type '{df.type_repr}'",
                    )
                preceding_scalar_fields.add(wf.name)
            else:
                raise HygienicError("wire_mismatch", f"unsupported wire field type '{wf.wire_type}'")

    if seen_variants != set(by_name):
        missing = sorted(set(by_name) - seen_variants)
        raise HygienicError("wire_mismatch", f"wire format omits variant(s): {', '.join(missing)}")

    return by_name


def _variant_wire_width(wv: WireVariant, capacity: int) -> int:
    total = 1  # tag byte
    for wf in wv.fields:
        if wf.wire_type in {"u8", "byte"}:
            total += 1
        elif wf.wire_type == "u16":
            total += 2
        elif wf.wire_type == "u32":
            total += 4
        elif wf.wire_type == "u64":
            total += 8
        elif wf.wire_type in {"bytes", "length_prefixed_bytes"}:
            total += capacity if wf.max_length is None else min(capacity, wf.max_length)
    return total


def _emit_holdfast_codec_source(
    scope: HygieneScope,
    descriptor: TypeDescriptor,
    wire_format: WireFormat,
    capacity: int,
) -> tuple[str, bytes]:
    """Hygienically emit a bounded HoldFast codec module for the target tagged union."""
    _ = scope.static_descriptor(descriptor)
    codec_module = f"{descriptor.module}.{descriptor.name}Codec"
    error_union = f"CodecError_{scope.fresh_name()}"
    trunc_ctor = f"Truncated_{scope.fresh_name()}"
    bad_tag_ctor = f"BadTag_{scope.fresh_name()}"
    over_ctor = f"Oversized_{scope.fresh_name()}"

    union_name = descriptor.name
    variant_lines: list[str] = []
    helper_defs: list[str] = []
    decode_branches: list[str] = []
    roundtrip_lemmas: list[str] = []

    max_wire_bytes = max((_variant_wire_width(wv, capacity) for wv in wire_format.variants), default=1)
    max_wire_bytes = max(max_wire_bytes, 1)

    tag_arms: list[str] = []
    oversized_arms: list[str] = []
    width_arms: list[str] = []
    slot_arms: dict[int, list[str]] = {}

    for wv in wire_format.variants:
        ctor_params: list[str] = []
        pattern_binders: list[tuple[WireField, str]] = []
        for wf in wv.fields:
            local_name = scope.fresh_name()
            if wf.wire_type in {"u8", "byte"}:
                hf_ty = "u8"
            elif wf.wire_type == "u16":
                hf_ty = "u16"
            elif wf.wire_type == "u32":
                hf_ty = "u32"
            elif wf.wire_type == "u64":
                hf_ty = "u64"
            else:
                hf_ty = "u8"
            ctor_params.append(f"{hf_ty} {wf.name}")
            pattern_binders.append((wf, local_name))

        if ctor_params:
            variant_lines.append(f"    {wv.variant_name}({', '.join(ctor_params)});")
        else:
            variant_lines.append(f"    {wv.variant_name};")

        pat = (
            f"{wv.variant_name}({', '.join(local for _, local in pattern_binders)})"
            if pattern_binders
            else wv.variant_name
        )
        tag_arms.append(f"        {pat} => 0x{wv.tag_byte:02X}u8,")

        # Determine oversized condition, encoded byte width, and per-offset byte projections.
        len_var_for_check: str | None = None
        bound_for_check = capacity
        offset = 1
        oversized_cond = "false"
        for wf, local_name in pattern_binders:
            if wf.wire_type in {"u8", "byte"}:
                if wf.max_length is not None or any(other.length_field == wf.name for other in wv.fields):
                    bound_for_check = capacity if wf.max_length is None else min(capacity, wf.max_length)
                    len_var_for_check = local_name
                    oversized_cond = f"{local_name} > {bound_for_check}u8"
                slot_arms.setdefault(offset, []).append(f"        {pat} => {local_name},")
                offset += 1
            elif wf.wire_type in {"u16", "u32", "u64"}:
                width = {"u16": 2, "u32": 4, "u64": 8}[wf.wire_type]
                for sub in range(width):
                    slot_arms.setdefault(offset + sub, []).append(f"        {pat} => 0u8,")
                offset += width
            else:
                slot_arms.setdefault(offset, []).append(f"        {pat} => {local_name},")
                offset += 1

        oversized_arms.append(f"        {pat} => {oversized_cond},")
        if len_var_for_check is not None:
            width_arms.append(f"        {pat} => 2usize + usize.From({len_var_for_check}),")
        else:
            width_arms.append(f"        {pat} => {offset}usize,")

        # Emit decoder branch.
        branch_lines: list[str] = [f"        if (src[0usize] == 0x{wv.tag_byte:02X}u8)\n        {{"]
        dec_offset = 1
        dec_args: list[str] = []
        dec_len_local: str | None = None
        for wf, _ in pattern_binders:
            d_var = scope.fresh_name()
            if wf.wire_type in {"u8", "byte"}:
                branch_lines.append(f"            if (src.Length < {dec_offset + 1}usize) {{ return Err({trunc_ctor}); }}")
                branch_lines.append(f"            let {d_var} = src[{dec_offset}usize];")
                if wf.max_length is not None or any(other.length_field == wf.name for other in wv.fields):
                    bound = capacity if wf.max_length is None else min(capacity, wf.max_length)
                    dec_len_local = d_var
                    branch_lines.append(f"            if ({d_var} > {bound}u8) {{ return Err({over_ctor}); }}")
                dec_offset += 1
            elif wf.wire_type == "u16":
                branch_lines.append(f"            if (src.Length < {dec_offset + 2}usize) {{ return Err({trunc_ctor}); }}")
                branch_lines.append(f"            let {d_var} = u16.From(src[{dec_offset}usize]);")
                dec_offset += 2
            elif wf.wire_type == "u32":
                branch_lines.append(f"            if (src.Length < {dec_offset + 4}usize) {{ return Err({trunc_ctor}); }}")
                branch_lines.append(f"            let {d_var} = u32.From(src[{dec_offset}usize]);")
                dec_offset += 4
            elif wf.wire_type == "u64":
                branch_lines.append(f"            if (src.Length < {dec_offset + 8}usize) {{ return Err({trunc_ctor}); }}")
                branch_lines.append(f"            let {d_var} = u64.From(src[{dec_offset}usize]);")
                dec_offset += 8
            else:
                if dec_len_local is not None:
                    branch_lines.append(
                        f"            if (src.Length < 2usize + usize.From({dec_len_local})) {{ return Err({trunc_ctor}); }}"
                    )
                branch_lines.append(
                    f"            let {d_var} = if (usize.From({dec_len_local or '0u8'}) > 0usize && src.Length > {dec_offset}usize) src[{dec_offset}usize] else 0u8;"
                )
                dec_offset += 1
            dec_args.append(d_var)

        ctor_call = f"{wv.variant_name}({', '.join(dec_args)})" if dec_args else wv.variant_name
        branch_lines.append(f"            return Ok({ctor_call});")
        branch_lines.append("        }")
        decode_branches.append("\n".join(branch_lines))

        if not pattern_binders:
            tag_helper = scope.fresh_name()
            roundtrip_lemmas.append(
                f"public theorem RoundtripTag_{wv.variant_name}(ref Span<byte> dst)\n"
                f"    requires dst.CanRead && dst.CanWrite && dst.Length >= {max_wire_bytes}usize\n"
                f"    ensures dst[0usize] == 0x{wv.tag_byte:02X}u8\n"
                f"    proof\n"
                f"    {{\n"
                f"        let {tag_helper} = EncodePacket(ref dst, {wv.variant_name});\n"
                f"        assert dst[0usize] == 0x{wv.tag_byte:02X}u8;\n"
                f"    }}\n\n"
                f"public theorem DecodeTag_{wv.variant_name}(in Span<byte> src)\n"
                f"    requires src.CanRead && src.Length >= 1usize && src[0usize] == 0x{wv.tag_byte:02X}u8\n"
                f"    ensures DecodePacket(in src) == Ok({wv.variant_name})\n"
                f"    proof\n"
                f"    {{\n"
                f"        assert DecodePacket(in src) == Ok({wv.variant_name});\n"
                f"    }}"
            )

    tag_fn = f"WireTag_{scope.fresh_name()}"
    over_fn = f"IsOversized_{scope.fresh_name()}"
    width_fn = f"WireWidth_{scope.fresh_name()}"
    helper_defs.extend(
        [
            f"public definition u8 {tag_fn}({union_name} pkt) =>",
            "    match (pkt)",
            "    {",
            *tag_arms,
            "    };",
            "",
            f"public definition bool {over_fn}({union_name} pkt) =>",
            "    match (pkt)",
            "    {",
            *oversized_arms,
            "    };",
            "",
            f"public definition usize {width_fn}({union_name} pkt) =>",
            "    match (pkt)",
            "    {",
            *width_arms,
            "    };",
            "",
        ]
    )

    encode_writes: list[str] = [f"    dst[0usize] = {tag_fn}(pkt);"]
    for slot_offset in sorted(slot_arms):
        slot_fn = f"WireByte{slot_offset}_{scope.fresh_name()}"
        covered_variants = len(slot_arms[slot_offset])
        if covered_variants < len(wire_format.variants):
            arms_all: list[str] = list(slot_arms[slot_offset])
            for wv in wire_format.variants:
                prefix = f"        {wv.variant_name}"
                if not any(line.startswith(prefix) for line in arms_all):
                    pat_wild = (
                        f"{wv.variant_name}({', '.join('_' for _ in wv.fields)})"
                        if wv.fields
                        else wv.variant_name
                    )
                    arms_all.append(f"        {pat_wild} => 0u8,")
        else:
            arms_all = slot_arms[slot_offset]
        helper_defs.extend(
            [
                f"public definition u8 {slot_fn}({union_name} pkt) =>",
                "    match (pkt)",
                "    {",
                *arms_all,
                "    };",
                "",
            ]
        )
        encode_writes.append(f"    dst[{slot_offset}usize] = {slot_fn}(pkt);")

    nullary_decode_ensures = [
        f"    ensures (src.Length >= 1usize && src[0usize] == 0x{wv.tag_byte:02X}u8) ==> result == Ok({wv.variant_name})"
        for wv in wire_format.variants
        if not wv.fields
    ]

    source_text = "\n".join(
        [
            "// SPDX-License-Identifier: Apache-2.0",
            f"module {codec_module};",
            "",
            f"public union {error_union}",
            "{",
            f"    {trunc_ctor};",
            f"    {bad_tag_ctor};",
            f"    {over_ctor};",
            "}",
            "",
            f"public union {union_name}",
            "{",
            *variant_lines,
            "}",
            "",
            f"public const usize WireCapacity = {capacity}usize;",
            "",
            *helper_defs,
            f"public Result<usize, {error_union}> EncodePacket(ref Span<byte> dst, {union_name} pkt)",
            "    effects writes(dst)",
            f"    requires dst.CanRead && dst.CanWrite && dst.Length >= {max_wire_bytes}usize",
            f"    requires !{over_fn}(pkt)",
            f"    ensures result is Ok(_) && dst[0usize] == {tag_fn}(pkt)",
            "{",
            *encode_writes,
            f"    return Ok({width_fn}(pkt));",
            "}",
            "",
            f"public Result<{union_name}, {error_union}> DecodePacket(in Span<byte> src)",
            "    effects reads(src)",
            "    requires src.CanRead",
            f"    ensures !(src.Length >= 1usize) ==> result == Err({trunc_ctor})",
            *nullary_decode_ensures,
            "{",
            "    if (src.Length >= 1usize)",
            "    {",
            *decode_branches,
            f"        return Err({bad_tag_ctor});",
            "    }",
            f"    return Err({trunc_ctor});",
            "}",
            "",
            "public theorem RejectEmptyDecode(in Span<byte> src)",
            "    requires src.CanRead && !(src.Length >= 1usize)",
            f"    ensures DecodePacket(in src) == Err({trunc_ctor})",
            "    proof",
            "    {",
            f"        assert DecodePacket(in src) == Err({trunc_ctor});",
            "    }",
            "",
            *roundtrip_lemmas,
            "",
        ]
    )
    return codec_module, source_text.encode("utf-8")


def derive_indexed_codec(
    root: Path,
    source: bytes,
    type_name: str,
    wire_format: WireFormat,
    *,
    capacity: int,
    requester_module: str | None = None,
) -> CodecDerivation:
    """Derive, hygienically construct, parse, elaborate, and seal an indexed tagged-union codec."""
    descriptors = reify_module_descriptors(root, source, requester_module=requester_module)
    descriptor = _resolve_target_descriptor(descriptors, type_name)
    _validate_wire_against_descriptor(descriptor, wire_format, capacity)

    scope = HygieneScope(stage=Stage.RUNTIME)
    codec_module, generated_source = _emit_holdfast_codec_source(
        scope, descriptor, wire_format, capacity
    )

    try:
        with parser.cached_build(root) as compiled:
            parsed = parser.parse_source(compiled, generated_source, surface=True)
        checked = elaborate.elaborate(generated_source, parsed)
    except HoldFastError as err:
        raise HygienicError(
            "elaboration_failed",
            f"generated codec failed {err.kind} check at {err.line}:{err.column}: {err.message}",
        ) from err

    generated_sha256 = hashlib.sha256(generated_source).hexdigest()
    receipt = DerivationReceipt(
        schema_version=SCHEMA_VERSION,
        source_sha256=descriptor.source_sha256,
        descriptor_sha256=descriptor.descriptor_sha256,
        wire_format_sha256=wire_format.wire_format_sha256(),
        expansion_path=(descriptor.type_id, wire_format.name, codec_module),
        generated_sha256=generated_sha256,
    )
    _ = json.dumps(receipt.to_dict(), sort_keys=True)
    return CodecDerivation(
        module_name=codec_module,
        type_id=descriptor.type_id,
        capacity=capacity,
        wire_format=wire_format,
        descriptor=descriptor,
        generated_source=generated_source,
        elaboration=checked,
        receipt=receipt,
    )
