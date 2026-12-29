# SPDX-License-Identifier: Apache-2.0
"""Hygienic scoped typed AST construction and indexed tagged-union codec derivation."""

from __future__ import annotations

import hashlib
import json
import re
import tempfile
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from enum import StrEnum
from pathlib import Path
from types import TracebackType
from typing import Final, Literal

from toolchain import (
    elaborate,
    first_slice,
    parser,
    proofenv,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.ast import HoldFastError
from toolchain.elaborate_types import CheckedElaboration
from toolchain.hashing import sha256_bytes
from toolchain.meta_descriptors import (
    DESCRIPTION_PROTOCOL_SCHEMA,
    SCHEMA_VERSION,
    TypeDescriptor,
    VariantDescriptor,
    WireField,
    WireFormat,
    WireVariant,
    compute_descriptor_sha256,
    freeze_description_protocol,
    reify_module_descriptors,
)

MAX_NODES = 4096
MAX_DEPTH = 64

META_HYGIENE_V: Final[Path] = Path(__file__).resolve().parents[1] / "rocq" / "meta_hygiene.v"
FREEHOLD_CCOMP_PATH: Final[Path] = first_slice.default_freehold_ccomp() or first_slice.QUALIFIED_Q39_CCOMP
META_HYGIENE_THEOREMS: Final[tuple[str, ...]] = (
    "type_id_eqb_refl",
    "type_id_eqb_eq",
    "type_id_eqb_neq",
    "public_view_hides_private",
    "client_view_hides_private",
    "nominal_distinct_not_equal",
    "coherent_lookup_prepend",
    "coherent_lookup_append_some",
    "coherent_lookup_append_absent",
    "coherent_lookup_unrelated_import",
    "renaming_preserves_typing",
    "subst_preserves_typing",
    "cross_stage_leak_refused",
    "cbv_let_bind_single_eval",
    "descriptor_copy_zero_authority",
    "codec_roundtrip",
    "codec_canonical",
    "codec_rejects_oversized",
    "codec_rejects_truncated",
    "codec_rejects_bad_tag",
    "dep_telescope_wf_preserved_by_rename",
    "dep_telescope_subst_preserves_typing",
    "hygienic_compose_preserves_effects_and_exits",
    "closed_const_lift_sound",
)

type OwnershipKind = Literal["copyable", "owned", "loan", "capability", "static_desc"]
type HygienicErrorKind = Literal[
    "binder_escape",
    "cross_stage_leak",
    "linear_duplication",
    "dropped_obligation",
    "budget_exhausted",
    "opaque_type",
    "wire_mismatch",
    "unknown_type",
    "elaboration_failed",
    "receipt_tampered",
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
    exit_obligations: frozenset[str] = frozenset()
    dependent_telescope: tuple[tuple[str, str], ...] = ()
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
        exit_obligations: frozenset[str] = frozenset(),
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
        all_exits = exit_obligations.union(*(a.exit_obligations for a in args))
        all_telescope = tuple(row for a in args for row in a.dependent_telescope)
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
            exit_obligations=all_exits,
            dependent_telescope=all_telescope,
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
        all_exits = first.exit_obligations | second.exit_obligations
        all_telescope = (*first.dependent_telescope, *second.dependent_telescope)
        stage = Stage.RUNTIME if Stage.RUNTIME in {first.stage, second.stage} else Stage.STATIC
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
            exit_obligations=all_exits,
            dependent_telescope=all_telescope,
            node_count=nodes,
            depth=depth,
        )

    def dependent_bind(
        self,
        type_repr: str,
        body_builder: Callable[[HygieneScope, TypedFragment], TypedFragment],
        *,
        binder_kind: Literal["pi", "sigma"] = "pi",
        universe_level: int = 0,
        stage: Stage | None = None,
        ownership: OwnershipKind = "copyable",
        name: str | None = None,
        exit_obligations: frozenset[str] = frozenset(),
        duplication_evidence: str | None = None,
    ) -> TypedFragment:
        """Construct a dependent Pi/Sigma binder row preserving telescopes and universe levels."""
        if self._closed:
            raise HygienicError("binder_escape", f"cannot bind inside closed scope {self.scope_id}")
        if universe_level < 0:
            raise HygienicError(
                "elaboration_failed",
                f"dependent binder universe level must be non-negative, got {universe_level}",
            )
        binder_stage = self.stage if stage is None else stage
        bound_name = self.fresh_name() if name is None else name
        with self.child_scope(stage=binder_stage) as inner:
            bound = inner.bind(
                type_repr,
                stage=binder_stage,
                ownership=ownership,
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
                    f"dependent binder '{bound.name}' ({bound.ownership}) used {bound_uses} times without duplication evidence",
                )

        remaining_free = body_fragment.free_binders - {bound.binder_id}
        for free_id in remaining_free:
            if self._lookup_binder(free_id) is None:
                raise HygienicError(
                    "binder_escape",
                    f"dependent binder body leaked out-of-scope binder #{free_id}",
                )

        depth = body_fragment.depth + 1
        self._check_depth(depth)
        nodes = 1 + body_fragment.node_count
        self._charge_nodes(nodes)
        row_entry = (bound.name, f"{binder_kind}:u{universe_level}:{type_repr}")
        binder_head = "Pi" if binder_kind == "pi" else "Sigma"
        return TypedFragment(
            expr=f"({binder_kind} ({bound.name} : {type_repr} /* u{universe_level} */) => {body_fragment.expr})",
            type_repr=f"{binder_head}({bound.name} : {type_repr} @ u{universe_level}, {body_fragment.type_repr})",
            stage=Stage.RUNTIME if Stage.RUNTIME in {binder_stage, body_fragment.stage} else Stage.STATIC,
            ownership=body_fragment.ownership,
            effects=body_fragment.effects,
            free_binders=remaining_free,
            binder_uses={bid: cnt for bid, cnt in body_fragment.binder_uses.items() if bid != bound.binder_id},
            captures=tuple(b for b in body_fragment.captures if b != bound.binder_id),
            exit_obligations=exit_obligations | body_fragment.exit_obligations,
            dependent_telescope=(row_entry, *body_fragment.dependent_telescope),
            is_statement_block=body_fragment.is_statement_block,
            node_count=nodes,
            depth=depth,
        )

    def compose_sequence(
        self,
        fragments: Sequence[TypedFragment],
        *,
        discharged_obligations: frozenset[str] = frozenset(),
        discharge_evidence: Mapping[str, str] | None = None,
        expected_exit_obligations: frozenset[str] | None = None,
        duplication_evidence: str | None = None,
    ) -> TypedFragment:
        """Compose fragments sequentially while preserving captures, effects, and exit obligations."""
        if self._closed:
            raise HygienicError("binder_escape", f"cannot compose inside closed scope {self.scope_id}")
        if not fragments:
            self._charge_nodes(1)
            return TypedFragment(
                expr="()",
                type_repr="Unit",
                stage=self.stage,
                ownership="copyable",
                is_statement_block=True,
                node_count=1,
                depth=1,
            )

        merged_uses = self._merge_linear_uses(fragments, duplication_evidence=duplication_evidence)
        for non_final in fragments[:-1]:
            if non_final.ownership in _LINEAR_OWNERSHIP:
                raise HygienicError(
                    "dropped_obligation",
                    f"cannot discard linear result '{non_final.expr}' ({non_final.ownership}) in sequence",
                )

        all_free = frozenset().union(*(f.free_binders for f in fragments))
        ordered_captures = tuple(dict.fromkeys(cid for f in fragments for cid in f.captures))
        all_effects = frozenset().union(*(f.effects for f in fragments))
        all_exits = frozenset().union(*(f.exit_obligations for f in fragments))
        all_telescope = tuple(row for f in fragments for row in f.dependent_telescope)

        for ob in sorted(discharged_obligations & all_exits):
            ev = None if discharge_evidence is None else discharge_evidence.get(ob)
            if ev is None or ev == "":
                raise HygienicError(
                    "dropped_obligation",
                    f"cannot drop linear exit obligation '{ob}' without discharge evidence",
                )

        remaining_exits = all_exits - discharged_obligations
        if expected_exit_obligations is not None:
            dropped = remaining_exits - expected_exit_obligations
            if dropped:
                raise HygienicError(
                    "dropped_obligation",
                    f"sequence dropped linear exit obligation(s): {', '.join(sorted(dropped))}",
                )

        depth = max((f.depth for f in fragments), default=0) + 1
        self._check_depth(depth)
        nodes = 1 + sum(f.node_count for f in fragments)
        self._charge_nodes(nodes)
        last = fragments[-1]
        return TypedFragment(
            expr=";\n".join(f.expr for f in fragments),
            type_repr=last.type_repr,
            stage=Stage.RUNTIME if any(f.stage == Stage.RUNTIME for f in fragments) else Stage.STATIC,
            ownership=last.ownership,
            effects=all_effects,
            free_binders=all_free,
            binder_uses=merged_uses,
            captures=ordered_captures,
            exit_obligations=remaining_exits,
            dependent_telescope=all_telescope,
            is_statement_block=True,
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
        stage=Stage.RUNTIME if Stage.RUNTIME in {arg_fragment.stage, body_fragment.stage} else Stage.STATIC,
        ownership=body_fragment.ownership,
        effects=arg_fragment.effects | body_fragment.effects,
        free_binders=arg_fragment.free_binders | remaining_free,
        binder_uses=merged_uses,
        captures=tuple(sorted(arg_fragment.free_binders | remaining_free)),
        exit_obligations=arg_fragment.exit_obligations | body_fragment.exit_obligations,
        dependent_telescope=(*arg_fragment.dependent_telescope, *body_fragment.dependent_telescope),
        is_statement_block=body_fragment.is_statement_block,
        node_count=1 + arg_fragment.node_count + body_fragment.node_count,
        depth=max(arg_fragment.depth, body_fragment.depth) + 1,
    )


def _compute_receipt_sha256(
    *,
    schema_version: int,
    source_sha256: str,
    descriptor_sha256: str,
    wire_format_sha256: str,
    expansion_path: tuple[str, ...],
    generated_sha256: str,
    gallina_sha256: str,
) -> str:
    payload: dict[str, object] = {
        "schema_version": schema_version,
        "source_sha256": source_sha256,
        "descriptor_sha256": descriptor_sha256,
        "wire_format_sha256": wire_format_sha256,
        "expansion_path": list(expansion_path),
        "generated_sha256": generated_sha256,
        "gallina_sha256": gallina_sha256,
    }
    encoded = json.dumps(
        payload,
        ensure_ascii=True,
        allow_nan=False,
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    return sha256_bytes(encoded)


@dataclass(frozen=True)
class DerivationReceipt:
    """Content-addressed provenance sealing every input and generated output."""

    schema_version: int
    source_sha256: str
    descriptor_sha256: str
    wire_format_sha256: str
    expansion_path: tuple[str, ...]
    generated_sha256: str
    gallina_sha256: str = ""
    receipt_sha256: str = ""

    def to_dict(self) -> dict[str, object]:
        out: dict[str, object] = {
            "schema_version": self.schema_version,
            "source_sha256": self.source_sha256,
            "descriptor_sha256": self.descriptor_sha256,
            "wire_format_sha256": self.wire_format_sha256,
            "expansion_path": list(self.expansion_path),
            "generated_sha256": self.generated_sha256,
        }
        if self.gallina_sha256:
            out["gallina_sha256"] = self.gallina_sha256
        if self.receipt_sha256:
            out["receipt_sha256"] = self.receipt_sha256
        return out


_HEX_SHA256_RE: Final[re.Pattern[str]] = re.compile(r"^[0-9a-f]{64}$")
_DESC_MARKER_RE: Final[re.Pattern[str]] = re.compile(r"^// descriptor-sha256: ([0-9a-f]{64})$", re.MULTILINE)
_WIRE_MARKER_RE: Final[re.Pattern[str]] = re.compile(r"^// wire-format-sha256: ([0-9a-f]{64})$", re.MULTILINE)


def verify_derivation_receipt(
    receipt: DerivationReceipt,
    *,
    source_bytes: bytes,
    generated_source: bytes,
    elaborated_gallina: str,
    descriptor: TypeDescriptor | None = None,
    wire_format: WireFormat | None = None,
) -> dict[str, str]:
    """Verify every SHA-256 binding and kernel-admission invariant on a DerivationReceipt."""
    if receipt.schema_version != SCHEMA_VERSION:
        raise HygienicError(
            "receipt_tampered",
            f"unsupported derivation receipt schema {receipt.schema_version}, expected {SCHEMA_VERSION}",
        )
    if not receipt.expansion_path or any(not part for part in receipt.expansion_path):
        raise HygienicError("receipt_tampered", "derivation receipt expansion_path must be non-empty")

    for field_name, digest in (
        ("source_sha256", receipt.source_sha256),
        ("descriptor_sha256", receipt.descriptor_sha256),
        ("wire_format_sha256", receipt.wire_format_sha256),
        ("generated_sha256", receipt.generated_sha256),
    ):
        if not _HEX_SHA256_RE.match(digest):
            raise HygienicError("receipt_tampered", f"malformed SHA-256 digest in receipt.{field_name}")

    actual_source_sha = sha256_bytes(source_bytes)
    if actual_source_sha != receipt.source_sha256:
        raise HygienicError(
            "receipt_tampered",
            f"stale or tampered source_bytes: expected {receipt.source_sha256}, got {actual_source_sha}",
        )

    actual_generated_sha = sha256_bytes(generated_source)
    if actual_generated_sha != receipt.generated_sha256:
        raise HygienicError(
            "receipt_tampered",
            f"stale or tampered generated_source: expected {receipt.generated_sha256}, got {actual_generated_sha}",
        )

    try:
        solver_ledger.check_kernel_profile(elaborated_gallina)
        ledger = solver_ledger.ledger(elaborated_gallina)
    except ValueError as err:
        raise HygienicError("receipt_tampered", f"elaborated Gallina violated kernel profile: {err}") from err
    if ledger:
        raise HygienicError(
            "receipt_tampered",
            f"elaborated Gallina relies on solver-trusted axioms: {ledger}",
        )

    actual_gallina_sha = sha256_bytes(elaborated_gallina.encode("utf-8"))
    if receipt.gallina_sha256 and actual_gallina_sha != receipt.gallina_sha256:
        raise HygienicError(
            "receipt_tampered",
            f"stale or tampered elaborated_gallina: expected {receipt.gallina_sha256}, got {actual_gallina_sha}",
        )

    gen_text = generated_source.decode("utf-8", errors="replace")
    desc_marker = _DESC_MARKER_RE.search(gen_text)
    if desc_marker is not None and desc_marker.group(1) != receipt.descriptor_sha256:
        raise HygienicError(
            "receipt_tampered",
            "receipt.descriptor_sha256 disagrees with generated_source descriptor binding",
        )
    wire_marker = _WIRE_MARKER_RE.search(gen_text)
    if wire_marker is not None and wire_marker.group(1) != receipt.wire_format_sha256:
        raise HygienicError(
            "receipt_tampered",
            "receipt.wire_format_sha256 disagrees with generated_source wire-format binding",
        )

    if descriptor is not None:
        if descriptor.source_sha256 != actual_source_sha:
            raise HygienicError("receipt_tampered", "descriptor.source_sha256 disagrees with source_bytes")
        recomputed_desc_sha = compute_descriptor_sha256(descriptor)
        if descriptor.descriptor_sha256 != recomputed_desc_sha:
            raise HygienicError("receipt_tampered", "tampered TypeDescriptor fails canonical SHA-256 check")
        if descriptor.descriptor_sha256 != receipt.descriptor_sha256:
            raise HygienicError(
                "receipt_tampered",
                "receipt.descriptor_sha256 disagrees with TypeDescriptor digest",
            )

    if wire_format is not None and wire_format.wire_format_sha256() != receipt.wire_format_sha256:
        raise HygienicError(
            "receipt_tampered",
            "receipt.wire_format_sha256 disagrees with WireFormat digest",
        )

    if receipt.receipt_sha256:
        expected_receipt_sha = _compute_receipt_sha256(
            schema_version=receipt.schema_version,
            source_sha256=receipt.source_sha256,
            descriptor_sha256=receipt.descriptor_sha256,
            wire_format_sha256=receipt.wire_format_sha256,
            expansion_path=receipt.expansion_path,
            generated_sha256=receipt.generated_sha256,
            gallina_sha256=receipt.gallina_sha256,
        )
        if receipt.receipt_sha256 != expected_receipt_sha:
            raise HygienicError(
                "receipt_tampered",
                f"tampered receipt_sha256: expected {expected_receipt_sha}, got {receipt.receipt_sha256}",
            )

    return {
        "source_sha256": actual_source_sha,
        "descriptor_sha256": receipt.descriptor_sha256,
        "wire_format_sha256": receipt.wire_format_sha256,
        "generated_sha256": actual_generated_sha,
        "gallina_sha256": actual_gallina_sha,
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
    frozen = freeze_description_protocol((descriptor,))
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
        fields = frozen.fields_for(descriptor.type_id, variant=dv.name)
        desc_names = tuple(df.name for df in fields)
        if wire_names != desc_names:
            raise HygienicError(
                "wire_mismatch",
                f"wire field order {wire_names} does not match descriptor field order {desc_names} for '{dv.name}'",
            )

        preceding_scalar_fields: set[str] = set()
        for wf, df in zip(wv.fields, fields, strict=True):
            if wf.wire_type in {"bytes", "length_prefixed_bytes"}:
                if df.type_repr not in {"Span<byte>", "Span<u8>"}:
                    raise HygienicError(
                        "wire_mismatch", f"payload '{wf.name}' requires a byte span, got '{df.type_repr}'",
                    )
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
            # REUSE-IgnoreStart
            "// SPDX-License-Identifier: Apache-2.0",
            # REUSE-IgnoreEnd
            f"// descriptor-sha256: {descriptor.descriptor_sha256}",
            f"// wire-format-sha256: {wire_format.wire_format_sha256()}",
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
            "    ~> writes(dst)",
            f"    requires dst.CanRead && dst.CanWrite && dst.Length >= {max_wire_bytes}usize",
            f"    requires !{over_fn}(pkt)",
            f"    ensures result is Ok(_) && dst[0usize] == {tag_fn}(pkt)",
            "{",
            *encode_writes,
            f"    return Ok({width_fn}(pkt));",
            "}",
            "",
            f"public Result<{union_name}, {error_union}> DecodePacket(in Span<byte> src)",
            "    ~> reads(src)",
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
    gallina_sha256 = hashlib.sha256(checked.gallina.encode("utf-8")).hexdigest()
    wire_sha256 = wire_format.wire_format_sha256()
    expansion_path = (descriptor.type_id, wire_format.name, codec_module)
    receipt_sha256 = _compute_receipt_sha256(
        schema_version=SCHEMA_VERSION,
        source_sha256=descriptor.source_sha256,
        descriptor_sha256=descriptor.descriptor_sha256,
        wire_format_sha256=wire_sha256,
        expansion_path=expansion_path,
        generated_sha256=generated_sha256,
        gallina_sha256=gallina_sha256,
    )
    receipt = DerivationReceipt(
        schema_version=SCHEMA_VERSION,
        source_sha256=descriptor.source_sha256,
        descriptor_sha256=descriptor.descriptor_sha256,
        wire_format_sha256=wire_sha256,
        expansion_path=expansion_path,
        generated_sha256=generated_sha256,
        gallina_sha256=gallina_sha256,
        receipt_sha256=receipt_sha256,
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


def _resolve_optional_ccomp(ccomp_path: Path | None) -> Path | None:
    resolved = first_slice._resolve_ccomp(ccomp_path)
    if resolved is not None:
        return resolved
    if ccomp_path is None and FREEHOLD_CCOMP_PATH.is_file():
        return FREEHOLD_CCOMP_PATH.resolve()
    return None


def _c_scalar_type(wire_type: str) -> str:
    if wire_type in {"u8", "byte"}:
        return "unsigned char"
    if wire_type == "u16":
        return "unsigned short"
    if wire_type == "u32":
        return "unsigned int"
    if wire_type == "u64":
        return "unsigned long"
    raise HygienicError("wire_mismatch", f"unsupported scalar wire type '{wire_type}'")


def _c_scalar_width(wire_type: str) -> int:
    return {"u8": 1, "byte": 1, "u16": 2, "u32": 4, "u64": 8}[wire_type]


def emit_codec_c11(derivation: CodecDerivation) -> str:
    """Emit freestanding C11/CompCert encode/decode routines for a validated CodecDerivation."""
    scope = HygieneScope(stage=Stage.RUNTIME)
    _ = scope.static_descriptor(derivation.descriptor)
    union_c = re.sub(r"[^A-Za-z0-9_]", "_", derivation.descriptor.name)
    cap = derivation.capacity
    wf_obj = derivation.wire_format
    endian = wf_obj.endianness

    lines: list[str] = [
        # REUSE-IgnoreStart
        "/* SPDX-License-Identifier: Apache-2.0 */",
        # REUSE-IgnoreEnd
        f"/* HoldFast derived freestanding C11 codec for {derivation.type_id} */",
        f"/* descriptor-sha256: {derivation.descriptor.descriptor_sha256} */",
        f"/* wire-format-sha256: {wf_obj.wire_format_sha256()} */",
        "",
        "#ifndef HOLDFAST_CODEC_STATUS_DEFINED",
        "#define HOLDFAST_CODEC_STATUS_DEFINED",
        "enum holdfast_codec_status {",
        "    HF_CODEC_OK = 0,",
        "    HF_CODEC_TRUNCATED = 1,",
        "    HF_CODEC_BAD_TAG = 2,",
        "    HF_CODEC_OVERSIZED = 3",
        "};",
        "#endif",
        "",
        f"enum holdfast_{union_c}_tag {{",
    ]
    for idx, wv in enumerate(wf_obj.variants):
        comma = "," if idx + 1 < len(wf_obj.variants) else ""
        lines.append(f"    HF_{union_c}_{wv.variant_name} = {wv.tag_byte}U{comma}")
    lines.append("};")
    lines.append("")

    variants_with_fields = [wv for wv in wf_obj.variants if wv.fields]
    lines.append(f"struct holdfast_{union_c} {{")
    lines.append("    unsigned char tag;")
    if variants_with_fields:
        lines.append("    union {")
        for wv in variants_with_fields:
            lines.append("        struct {")
            for wf in wv.fields:
                if wf.wire_type in {"bytes", "length_prefixed_bytes"}:
                    buf_cap = max(1, cap if wf.max_length is None else min(cap, wf.max_length))
                    lines.append(f"            unsigned char {wf.name}[{buf_cap}];")
                else:
                    lines.append(f"            {_c_scalar_type(wf.wire_type)} {wf.name};")
            lines.append(f"        }} {wv.variant_name};")
        lines.append("    } data;")
    lines.append("};")
    lines.append("")

    # Zero-initializer helper (CompCert-safe, no string.h dependency)
    lines.append(
        f"static void hf_zero_{union_c}(struct holdfast_{union_c} *pkt) {{"
    )
    lines.append("    unsigned char *raw = (unsigned char *)pkt;")
    lines.append("    unsigned long i;")
    lines.append(f"    for (i = 0UL; i < (unsigned long)sizeof(struct holdfast_{union_c}); i += 1UL) {{")
    lines.append("        raw[i] = 0U;")
    lines.append("    }")
    lines.append("}")
    lines.append("")

    # Encode function
    lines.append(
        f"int hf_encode_{union_c}(const struct holdfast_{union_c} *pkt, "
        "unsigned char *dst, unsigned long dst_cap, unsigned long *out_len) {"
    )
    lines.append("    if (pkt == 0 || dst == 0 || out_len == 0) { return HF_CODEC_TRUNCATED; }")
    lines.append("    switch (pkt->tag) {")
    for wv in wf_obj.variants:
        lines.append(f"    case HF_{union_c}_{wv.variant_name}: {{")
        if not wv.fields:
            lines.append("        if (dst_cap < 1UL) { return HF_CODEC_TRUNCATED; }")
            lines.append(f"        dst[0] = (unsigned char){wv.tag_byte}U;")
            lines.append("        *out_len = 1UL;")
            lines.append("        return HF_CODEC_OK;")
        else:
            length_expr_parts: list[str] = ["1UL"]
            for wf in wv.fields:
                if wf.wire_type in {"u8", "byte", "u16", "u32", "u64"}:
                    if wf.max_length is not None:
                        bound = min(cap, wf.max_length)
                        lines.append(
                            f"        if ((unsigned long)pkt->data.{wv.variant_name}.{wf.name} > {bound}UL) "
                            "{ return HF_CODEC_OVERSIZED; }"
                        )
                    length_expr_parts.append(f"{_c_scalar_width(wf.wire_type)}UL")
                else:
                    max_len = cap if wf.max_length is None else min(cap, wf.max_length)
                    if wf.length_field is not None:
                        lines.append(
                            f"        if ((unsigned long)pkt->data.{wv.variant_name}.{wf.length_field} > {max_len}UL) "
                            "{ return HF_CODEC_OVERSIZED; }"
                        )
                        length_expr_parts.append(
                            f"(unsigned long)pkt->data.{wv.variant_name}.{wf.length_field}"
                        )
                    else:
                        length_expr_parts.append(f"{max_len}UL")
            total_var = scope.fresh_name()
            off_var = scope.fresh_name()
            lines.append(f"        unsigned long {total_var} = {' + '.join(length_expr_parts)};")
            lines.append(f"        unsigned long {off_var} = 1UL;")
            lines.append(f"        if (dst_cap < {total_var}) {{ return HF_CODEC_TRUNCATED; }}")
            lines.append(f"        dst[0] = (unsigned char){wv.tag_byte}U;")
            for wf in wv.fields:
                f_acc = f"pkt->data.{wv.variant_name}.{wf.name}"
                if wf.wire_type in {"u8", "byte"}:
                    lines.append(f"        dst[{off_var}] = (unsigned char){f_acc};")
                    lines.append(f"        {off_var} += 1UL;")
                elif wf.wire_type in {"u16", "u32", "u64"}:
                    width = _c_scalar_width(wf.wire_type)
                    indices = range(width - 1, -1, -1) if endian == "big" else range(width)
                    for shift_idx in indices:
                        lines.append(
                            f"        dst[{off_var}] = (unsigned char)((((unsigned long){f_acc}) >> {8 * shift_idx}) & 0xFFUL);"
                        )
                        lines.append(f"        {off_var} += 1UL;")
                else:
                    idx_var = scope.fresh_name()
                    len_var = (
                        f"(unsigned long)pkt->data.{wv.variant_name}.{wf.length_field}"
                        if wf.length_field is not None
                        else f"{cap if wf.max_length is None else min(cap, wf.max_length)}UL"
                    )
                    lines.append(f"        unsigned long {idx_var};")
                    lines.append(f"        for ({idx_var} = 0UL; {idx_var} < {len_var}; {idx_var} += 1UL) {{")
                    lines.append(f"            dst[{off_var} + {idx_var}] = {f_acc}[{idx_var}];")
                    lines.append("        }")
                    lines.append(f"        {off_var} += {len_var};")
            lines.append(f"        *out_len = {off_var};")
            lines.append("        return HF_CODEC_OK;")
        lines.append("    }")
    lines.append("    default:")
    lines.append("        return HF_CODEC_BAD_TAG;")
    lines.append("    }")
    lines.append("}")
    lines.append("")

    # Decode function
    lines.append(
        f"int hf_decode_{union_c}(const unsigned char *src, unsigned long src_len, "
        f"struct holdfast_{union_c} *out_pkt, unsigned long *out_consumed) {{"
    )
    lines.append("    unsigned char tag;")
    lines.append("    if (src == 0 || out_pkt == 0 || out_consumed == 0) { return HF_CODEC_TRUNCATED; }")
    lines.append("    if (src_len < 1UL) { return HF_CODEC_TRUNCATED; }")
    lines.append(f"    hf_zero_{union_c}(out_pkt);")
    lines.append("    tag = src[0];")
    for idx, wv in enumerate(wf_obj.variants):
        cond_kw = "if" if idx == 0 else "else if"
        lines.append(f"    {cond_kw} (tag == (unsigned char){wv.tag_byte}U) {{")
        if not wv.fields:
            lines.append(f"        out_pkt->tag = (unsigned char){wv.tag_byte}U;")
            lines.append("        *out_consumed = 1UL;")
            lines.append("        return HF_CODEC_OK;")
        else:
            off_var = scope.fresh_name()
            lines.append(f"        unsigned long {off_var} = 1UL;")
            for wf in wv.fields:
                f_acc = f"out_pkt->data.{wv.variant_name}.{wf.name}"
                if wf.wire_type in {"u8", "byte"}:
                    lines.append(f"        if (src_len < {off_var} + 1UL) {{ return HF_CODEC_TRUNCATED; }}")
                    lines.append(f"        {f_acc} = src[{off_var}];")
                    if wf.max_length is not None:
                        bound = min(cap, wf.max_length)
                        lines.append(
                            f"        if ((unsigned long){f_acc} > {bound}UL) {{ return HF_CODEC_OVERSIZED; }}"
                        )
                    lines.append(f"        {off_var} += 1UL;")
                elif wf.wire_type in {"u16", "u32", "u64"}:
                    width = _c_scalar_width(wf.wire_type)
                    c_ty = _c_scalar_type(wf.wire_type)
                    acc_var = scope.fresh_name()
                    lines.append(f"        if (src_len < {off_var} + {width}UL) {{ return HF_CODEC_TRUNCATED; }}")
                    lines.append(f"        unsigned long {acc_var} = 0UL;")
                    indices = range(width - 1, -1, -1) if endian == "big" else range(width)
                    for pos_offset, shift_idx in enumerate(indices):
                        lines.append(
                            f"        {acc_var} |= ((unsigned long)src[{off_var} + {pos_offset}UL]) << {8 * shift_idx};"
                        )
                    lines.append(f"        {f_acc} = ({c_ty}){acc_var};")
                    lines.append(f"        {off_var} += {width}UL;")
                else:
                    max_len = cap if wf.max_length is None else min(cap, wf.max_length)
                    len_var = scope.fresh_name()
                    idx_var = scope.fresh_name()
                    if wf.length_field is not None:
                        lines.append(
                            f"        unsigned long {len_var} = (unsigned long)out_pkt->data.{wv.variant_name}.{wf.length_field};"
                        )
                    else:
                        lines.append(f"        unsigned long {len_var} = {max_len}UL;")
                    lines.append(f"        if ({len_var} > {max_len}UL) {{ return HF_CODEC_OVERSIZED; }}")
                    lines.append(f"        if (src_len < {off_var} + {len_var}) {{ return HF_CODEC_TRUNCATED; }}")
                    lines.append(f"        unsigned long {idx_var};")
                    lines.append(f"        for ({idx_var} = 0UL; {idx_var} < {len_var}; {idx_var} += 1UL) {{")
                    lines.append(f"            {f_acc}[{idx_var}] = src[{off_var} + {idx_var}];")
                    lines.append("        }")
                    lines.append(f"        {off_var} += {len_var};")
            lines.append(f"        out_pkt->tag = (unsigned char){wv.tag_byte}U;")
            lines.append(f"        *out_consumed = {off_var};")
            lines.append("        return HF_CODEC_OK;")
        lines.append("    }")
    lines.append("    return HF_CODEC_BAD_TAG;")
    lines.append("}")
    lines.append("")
    return "\n".join(lines)


def _replay_meta_hygiene_rocq() -> tuple[bool, list[str]]:
    rocq_text = META_HYGIENE_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_text)
    if ledger := solver_ledger.ledger(rocq_text):
        raise ValueError(f"meta_hygiene.v must declare zero axioms, found {ledger}")
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("meta_hygiene.v", rocq_text.encode("utf-8"))],
        audit_imports=("meta_hygiene",),
        theorem_refs=[f"MetaHygiene.{name}" for name in META_HYGIENE_THEOREMS],
        module_name="MetaHygiene",
        audit_filename="AuditMetaHygiene.v",
        prefix="holdfast-meta-hygiene-qual-",
    )
    axioms = list(reported_axioms)
    if axioms:
        raise ValueError(f"rocqchk reported unexpected axioms in MetaHygiene: {axioms}")
    return True, axioms


def qualify_hygienic_construction(root: Path, *, replay_rocq: bool = True) -> dict[str, object]:
    """Qualify Q25cy hygienic typed construction, composition, refusals, and receipt integrity."""
    rocq_text = META_HYGIENE_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_text)
    if ledger := solver_ledger.ledger(rocq_text):
        raise ValueError(f"meta_hygiene.v must declare zero axioms, found {ledger}")

    axioms: list[str] = []
    rocq_verified = False
    if replay_rocq:
        rocq_verified, axioms = _replay_meta_hygiene_rocq()

    # 1. Fresh deterministic naming and nested dependent Pi/Sigma telescope construction.
    scope = HygieneScope(stage=Stage.RUNTIME)
    dep_frag = scope.dependent_bind(
        "u8",
        lambda inner, len_ref: inner.dependent_bind(
            f"Bytes<{len_ref.expr}>",
            lambda inner2, buf_ref: inner2.effectful_call(
                "EmitFrame",
                [len_ref, buf_ref],
                "FrameReceipt",
                effects=frozenset({"write"}),
                ownership="owned",
                exit_obligations=frozenset({"release_frame_buf"}),
            ),
            binder_kind="sigma",
            universe_level=1,
            ownership="loan",
            exit_obligations=frozenset({"restore_loan"}),
        ),
        binder_kind="pi",
        universe_level=0,
        ownership="copyable",
    )
    if len(dep_frag.dependent_telescope) != 2:
        raise ValueError(f"expected 2-row dependent telescope, got {dep_frag.dependent_telescope!r}")
    if dep_frag.dependent_telescope[0][0] == dep_frag.dependent_telescope[1][0]:
        raise ValueError("dependent_bind collided fresh binder names")
    if dep_frag.exit_obligations != frozenset({"restore_loan", "release_frame_buf"}):
        raise ValueError(f"dependent_bind dropped exit obligations: {dep_frag.exit_obligations!r}")

    # 2. Hygienic sequential composition preserving captures, effects, and exit obligations.
    cap_b = scope.bind("u8", stage=Stage.RUNTIME, ownership="copyable")
    step_a = scope.effectful_call(
        "AuditStart",
        [scope.var(cap_b)],
        "Unit",
        effects=frozenset({"read"}),
        exit_obligations=frozenset({"close_audit"}),
    )
    step_b = scope.effectful_call(
        "CommitFrame",
        [scope.var(cap_b)],
        "Unit",
        effects=frozenset({"write"}),
        exit_obligations=frozenset({"flush_tx"}),
    )
    composed = scope.compose_sequence((step_a, step_b))
    if composed.effects != frozenset({"read", "write"}):
        raise ValueError(f"compose_sequence lost effects: {composed.effects!r}")
    if composed.exit_obligations != frozenset({"close_audit", "flush_tx"}):
        raise ValueError(f"compose_sequence lost exit obligations: {composed.exit_obligations!r}")
    if composed.captures != (cap_b.binder_id,):
        raise ValueError(f"compose_sequence lost captures: {composed.captures!r}")

    # 3. Stage-sound closed constant lifting and zero-authority descriptor copy.
    const_lift = scope.lift_to_static(scope.literal("42u8", "u8", stage=Stage.STATIC))
    if const_lift.stage != Stage.STATIC or const_lift.effects:
        raise ValueError("closed constant lift altered purity/stage")

    # 4. Refusals: binder escape, cross-stage leak, linear duplication, dropped obligation, budget.
    refusals: dict[str, str] = {}
    with scope.child_scope() as ephemeral:
        escaped_b = ephemeral.bind("u8")
    owned_tok = scope.bind("OwnedToken", stage=Stage.RUNTIME, ownership="owned")
    for label, fn in (
        ("binder_escape", lambda: scope.var(escaped_b)),
        (
            "cross_stage_leak",
            lambda: scope.lift_to_static(
                scope.var(scope.bind("OwnedBuf", stage=Stage.RUNTIME, ownership="owned"))
            ),
        ),
        ("linear_duplication", lambda: scope.pair(scope.var(owned_tok), scope.var(owned_tok))),
        (
            "dropped_linear_obligation",
            lambda: scope.compose_sequence(
                (step_a, step_b),
                discharged_obligations=frozenset({"close_audit"}),
            ),
        ),
        (
            "discarded_linear_step",
            lambda: scope.compose_sequence(
                (
                    scope.effectful_call(
                        "AcquireHandle",
                        [],
                        "OwnedHandle",
                        ownership="owned",
                    ),
                    step_b,
                )
            ),
        ),
    ):
        try:
            _ = fn()
        except HygienicError as err:
            refusals[label] = err.kind
        else:
            raise AssertionError(f"expected HygienicError refusal for {label}")

    tiny = HygieneScope(max_nodes=1)
    tiny.literal("1", "Nat")
    try:
        tiny.literal("2", "Nat")
    except HygienicError as err:
        refusals["budget_exhausted"] = err.kind
    else:
        raise AssertionError("expected budget_exhausted refusal")

    # 5. Derivation receipt integrity & tamper detection without proof-admission bypass.
    packet_src = b"""module Net.QualWire;

public union Packet
{
    TagPing;
    TagData(u8 Length, Span<byte> Payload);
}
"""
    packet_wf = WireFormat(
        name="QualPacketV1",
        variants=(
            WireVariant("TagPing", tag_byte=0x01, fields=()),
            WireVariant(
                "TagData",
                tag_byte=0x02,
                fields=(
                    WireField("Length", "u8", max_length=4),
                    WireField("Payload", "length_prefixed_bytes", length_field="Length", max_length=4),
                ),
            ),
        ),
    )
    deriv = derive_indexed_codec(root, packet_src, "Packet", packet_wf, capacity=4)
    verified_digests = verify_derivation_receipt(
        deriv.receipt,
        source_bytes=packet_src,
        generated_source=deriv.generated_source,
        elaborated_gallina=deriv.elaboration.gallina,
        descriptor=deriv.descriptor,
        wire_format=packet_wf,
    )

    tamper_checks: dict[str, str] = {}
    for tamper_name, r_mod, src_mod, gen_mod, gal_mod in (
        ("tampered_source", deriv.receipt, packet_src + b"\n", deriv.generated_source, deriv.elaboration.gallina),
        ("tampered_generated", deriv.receipt, packet_src, deriv.generated_source + b"\n", deriv.elaboration.gallina),
        ("tampered_gallina", deriv.receipt, packet_src, deriv.generated_source, deriv.elaboration.gallina + "\n(* tamper *)"),
        (
            "tampered_descriptor_digest",
            DerivationReceipt(
                schema_version=deriv.receipt.schema_version,
                source_sha256=deriv.receipt.source_sha256,
                descriptor_sha256=("0" if deriv.receipt.descriptor_sha256[0] != "0" else "1")
                + deriv.receipt.descriptor_sha256[1:],
                wire_format_sha256=deriv.receipt.wire_format_sha256,
                expansion_path=deriv.receipt.expansion_path,
                generated_sha256=deriv.receipt.generated_sha256,
                gallina_sha256=deriv.receipt.gallina_sha256,
                receipt_sha256=deriv.receipt.receipt_sha256,
            ),
            packet_src,
            deriv.generated_source,
            deriv.elaboration.gallina,
        ),
        (
            "solver_axiom_bypass",
            deriv.receipt,
            packet_src,
            deriv.generated_source,
            deriv.elaboration.gallina
            + "\n(* holdfast-solver-trust: Fake at 1:1; injected *)\nAxiom holdfast_solver_Fake_0 : False.\n",
        ),
    ):
        try:
            verify_derivation_receipt(
                r_mod,
                source_bytes=src_mod,
                generated_source=gen_mod,
                elaborated_gallina=gal_mod,
            )
        except HygienicError as err:
            tamper_checks[tamper_name] = err.kind
        else:
            raise AssertionError(f"verify_derivation_receipt failed to reject {tamper_name}")

    return {
        "schema": 1,
        "item": "Q25cy",
        "accepted": True,
        "rocq_verified": rocq_verified,
        "axioms": axioms,
        "theorems": list(META_HYGIENE_THEOREMS),
        "dependent_telescope": [list(row) for row in dep_frag.dependent_telescope],
        "composition": {
            "effects": sorted(composed.effects),
            "exit_obligations": sorted(composed.exit_obligations),
            "captures": list(composed.captures),
        },
        "refusals": refusals,
        "receipt_verification": {
            "digests": verified_digests,
            "tamper_refusals": tamper_checks,
        },
    }


def _oracle_encode_packet(variant: str, values: Mapping[str, int | bytes], capacity: int) -> bytes:
    if variant == "TagPing":
        return b"\x01"
    if variant == "TagData":
        length = values["Length"]
        payload = values["Payload"]
        if not isinstance(length, int) or not isinstance(payload, bytes):
            raise TypeError("expected int Length and bytes Payload")
        if len(payload) != length or length > capacity:
            raise ValueError(f"invalid oracle TagData payload length {len(payload)} vs {length}/{capacity}")
        return bytes((0x02, length)) + payload
    raise ValueError(f"unknown oracle variant {variant}")


_PACKET_CODEC_C_CHECKS = """\
    unsigned char buf[16];
    unsigned long out_len = 0UL;
    unsigned long consumed = 0UL;
    struct holdfast_Packet pkt;
    struct holdfast_Packet dec;
    int st;
    unsigned long i;

    /* 1. TagPing encode + oracle match + decode with trailing byte + canonicality */
    hf_zero_Packet(&pkt);
    pkt.tag = HF_Packet_TagPing;
    st = hf_encode_Packet(&pkt, buf, sizeof(buf), &out_len);
    if (st != HF_CODEC_OK || out_len != 1UL || buf[0] != 0x01U) return 1;
    {
        unsigned char wire_ping[2] = {0x01U, 0xEEU};
        unsigned char re_ping[4] = {0};
        unsigned long re_len = 0UL;
        st = hf_decode_Packet(wire_ping, 2UL, &dec, &consumed);
        if (st != HF_CODEC_OK || consumed != 1UL || dec.tag != HF_Packet_TagPing) return 2;
        if (hf_encode_Packet(&dec, re_ping, sizeof(re_ping), &re_len) != HF_CODEC_OK || re_len != 1UL) return 3;
        if (re_ping[0] != wire_ping[0]) return 4;
    }

    /* 2. TagData empty (Length=0) */
    hf_zero_Packet(&pkt);
    pkt.tag = HF_Packet_TagData;
    pkt.data.TagData.Length = 0U;
    st = hf_encode_Packet(&pkt, buf, sizeof(buf), &out_len);
    if (st != HF_CODEC_OK || out_len != 2UL || buf[0] != 0x02U || buf[1] != 0x00U) return 5;
    st = hf_decode_Packet(buf, out_len, &dec, &consumed);
    if (st != HF_CODEC_OK || consumed != 2UL || dec.tag != HF_Packet_TagData || dec.data.TagData.Length != 0U) return 6;

    /* 3. TagData valid (Length=3, 0xAA 0xBB 0xCC) + trailing byte + canonicality */
    hf_zero_Packet(&pkt);
    pkt.tag = HF_Packet_TagData;
    pkt.data.TagData.Length = 3U;
    pkt.data.TagData.Payload[0] = 0xAAU;
    pkt.data.TagData.Payload[1] = 0xBBU;
    pkt.data.TagData.Payload[2] = 0xCCU;
    st = hf_encode_Packet(&pkt, buf, sizeof(buf), &out_len);
    if (st != HF_CODEC_OK || out_len != 5UL) return 7;
    if (buf[0] != 0x02U || buf[1] != 0x03U || buf[2] != 0xAAU || buf[3] != 0xBBU || buf[4] != 0xCCU) return 8;
    {
        unsigned char wire_trail[6] = {0x02U, 0x03U, 0xAAU, 0xBBU, 0xCCU, 0x77U};
        unsigned char re_buf[8] = {0};
        unsigned long re_len = 0UL;
        st = hf_decode_Packet(wire_trail, 6UL, &dec, &consumed);
        if (st != HF_CODEC_OK || consumed != 5UL || dec.data.TagData.Length != 3U) return 9;
        for (i = 0UL; i < 3UL; i += 1UL) {
            if (dec.data.TagData.Payload[i] != pkt.data.TagData.Payload[i]) return 10;
        }
        if (hf_encode_Packet(&dec, re_buf, sizeof(re_buf), &re_len) != HF_CODEC_OK || re_len != 5UL) return 11;
        for (i = 0UL; i < 5UL; i += 1UL) {
            if (re_buf[i] != wire_trail[i]) return 12;
        }
    }

    /* 4. TagData full (Length=4 == capacity) */
    hf_zero_Packet(&pkt);
    pkt.tag = HF_Packet_TagData;
    pkt.data.TagData.Length = 4U;
    pkt.data.TagData.Payload[0] = 0x11U;
    pkt.data.TagData.Payload[1] = 0x22U;
    pkt.data.TagData.Payload[2] = 0x33U;
    pkt.data.TagData.Payload[3] = 0x44U;
    st = hf_encode_Packet(&pkt, buf, sizeof(buf), &out_len);
    if (st != HF_CODEC_OK || out_len != 6UL) return 13;
    if (buf[0] != 0x02U || buf[1] != 0x04U || buf[2] != 0x11U || buf[5] != 0x44U) return 14;
    st = hf_decode_Packet(buf, out_len, &dec, &consumed);
    if (st != HF_CODEC_OK || consumed != 6UL || dec.data.TagData.Length != 4U) return 15;
    for (i = 0UL; i < 4UL; i += 1UL) {
        if (dec.data.TagData.Payload[i] != pkt.data.TagData.Payload[i]) return 16;
    }

    /* 5. Refusals: empty, tag-only truncated, short payload truncated, oversized, bad-tag, encode oversized */
    {
        unsigned char dummy = 0U;
        unsigned char tag_only[1] = {0x02U};
        unsigned char short_pay[4] = {0x02U, 0x03U, 0xAAU, 0xBBU};
        unsigned char over_pay[7] = {0x02U, 0x05U, 0x00U, 0x01U, 0x02U, 0x03U, 0x04U};
        unsigned char bad_tag[2] = {0xFFU, 0x00U};
        if (hf_decode_Packet(&dummy, 0UL, &dec, &consumed) != HF_CODEC_TRUNCATED) return 17;
        if (hf_decode_Packet(tag_only, 1UL, &dec, &consumed) != HF_CODEC_TRUNCATED) return 18;
        if (hf_decode_Packet(short_pay, 4UL, &dec, &consumed) != HF_CODEC_TRUNCATED) return 19;
        if (hf_decode_Packet(over_pay, 7UL, &dec, &consumed) != HF_CODEC_OVERSIZED) return 20;
        if (hf_decode_Packet(bad_tag, 2UL, &dec, &consumed) != HF_CODEC_BAD_TAG) return 21;
        pkt.data.TagData.Length = 5U;
        if (hf_encode_Packet(&pkt, buf, sizeof(buf), &out_len) != HF_CODEC_OVERSIZED) return 22;
    }

    /* 6. Mutually-agreeing wrong codec pair passes self-roundtrip but fails independent byte oracle */
    {
        unsigned char wrong_wire[8] = {0};
        struct holdfast_Packet wrong_dec;
        unsigned char oracle_expected[5] = {0x02U, 0x03U, 0xAAU, 0xBBU, 0xCCU};
        int differs = 0;
        hf_zero_Packet(&pkt);
        pkt.tag = HF_Packet_TagData;
        pkt.data.TagData.Length = 3U;
        pkt.data.TagData.Payload[0] = 0xAAU;
        pkt.data.TagData.Payload[1] = 0xBBU;
        pkt.data.TagData.Payload[2] = 0xCCU;
        /* Wrong encoder uses tag 0x7F and puts Payload before Length */
        wrong_wire[0] = 0x7FU;
        wrong_wire[1] = pkt.data.TagData.Payload[0];
        wrong_wire[2] = pkt.data.TagData.Payload[1];
        wrong_wire[3] = pkt.data.TagData.Payload[2];
        wrong_wire[4] = pkt.data.TagData.Length;
        /* Matching wrong decoder recovers pkt exactly */
        hf_zero_Packet(&wrong_dec);
        if (wrong_wire[0] != 0x7FU) return 23;
        wrong_dec.tag = HF_Packet_TagData;
        wrong_dec.data.TagData.Length = wrong_wire[4];
        wrong_dec.data.TagData.Payload[0] = wrong_wire[1];
        wrong_dec.data.TagData.Payload[1] = wrong_wire[2];
        wrong_dec.data.TagData.Payload[2] = wrong_wire[3];
        if (wrong_dec.data.TagData.Length != 3U || wrong_dec.data.TagData.Payload[2] != 0xCCU) return 24;
        for (i = 0UL; i < 5UL; i += 1UL) {
            if (wrong_wire[i] != oracle_expected[i]) differs = 1;
        }
        if (!differs) return 25;
    }
"""

_CODEC_CCOMP_DRIVER_C = f"""\
int main(void) {{
{_PACKET_CODEC_C_CHECKS}
    return 0;
}}
"""

_CODEC_STDIO_DRIVER_C = f"""\
#include <stdio.h>
int main(void) {{
{_PACKET_CODEC_C_CHECKS}
    printf("codec_c11=ok ping=%02x empty=2 valid=%02x:%u:%02x,%02x,%02x full=%u\\n",
           0x01U, 0x02U, 3U, 0xAAU, 0xBBU, 0xCCU, 4U);
    return 0;
}}
"""


def qualify_codec_derivation(
    root: Path,
    *,
    ccomp_path: Path | None = None,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Qualify Q25cx frozen description protocol and derived Packet codec through Rocq and C11."""
    resolved_ccomp = _resolve_optional_ccomp(ccomp_path)
    source = b"""module Net.Wire;

public union Packet
{
    TagPing;
    TagData(u8 Length, Span<byte> Payload);
}
"""
    unrelated_source = b"""module Net.Unrelated;

public record AuxTag(u8 Tag);
"""
    wire_format = WireFormat(
        name="TaggedPacketV1",
        variants=(
            WireVariant("TagPing", tag_byte=0x01, fields=()),
            WireVariant(
                "TagData",
                tag_byte=0x02,
                fields=(
                    WireField("Length", "u8", max_length=4),
                    WireField("Payload", "length_prefixed_bytes", length_field="Length", max_length=4),
                ),
            ),
        ),
    )

    reified = reify_module_descriptors(root, source)
    unrelated_descs = tuple(reify_module_descriptors(root, unrelated_source).values())
    frozen_protocol = freeze_description_protocol(
        reified,
        requester_module="Net.Wire",
        unrelated_descriptors=unrelated_descs,
    )
    if frozen_protocol.schema_version != DESCRIPTION_PROTOCOL_SCHEMA:
        raise ValueError("unexpected description protocol schema version")

    derivation = derive_indexed_codec(root, source, "Packet", wire_format, capacity=4)
    solver_ledger.check_kernel_profile(derivation.elaboration.gallina)
    if ledger := solver_ledger.ledger(derivation.elaboration.gallina):
        raise ValueError(f"derived Packet codec relies on solver axioms: {ledger}")

    receipt_digests = verify_derivation_receipt(
        derivation.receipt,
        source_bytes=source,
        generated_source=derivation.generated_source,
        elaborated_gallina=derivation.elaboration.gallina,
        descriptor=derivation.descriptor,
        wire_format=wire_format,
    )

    rocq_verified = False
    meta_axioms: list[str] = []
    codec_axioms: list[str] = []
    if replay_rocq:
        _, meta_axioms = _replay_meta_hygiene_rocq()
        compiler = [*proofenv.rocq_command(), "-q"]
        with tempfile.TemporaryDirectory(prefix="holdfast-qual-codec-") as tmp:
            directory = Path(tmp)
            unit_text, used_prelude = rocq_cache.use_cached_prelude(
                derivation.elaboration.gallina, directory, compiler=compiler
            )
            (directory / "DerivedCodec.v").write_text(unit_text, encoding="utf-8", newline="\n")
            rocq_cache.materialize_units(
                directory,
                [("DerivedCodec.v", unit_text.encode("utf-8"))],
                compiler=compiler,
            )
            codec_axioms = list(
                rocq_cache.check_kernel(
                    directory,
                    ["HoldFastPrelude", "DerivedCodec"] if used_prelude else ["DerivedCodec"],
                )
            )
            if codec_axioms:
                raise ValueError(f"rocqchk reported axioms on DerivedCodec: {codec_axioms}")
        rocq_verified = True

    # Python independent byte oracle checks (TagPing, TagData empty/valid/full, refusals, wrong pair)
    test_vectors: list[tuple[str, dict[str, int | bytes]]] = [
        ("TagPing", {}),
        ("TagData", {"Length": 0, "Payload": b""}),
        ("TagData", {"Length": 3, "Payload": b"\xAA\xBB\xCC"}),
        ("TagData", {"Length": 4, "Payload": b"\x11\x22\x33\x44"}),
    ]
    oracle_results: list[dict[str, object]] = []
    for vname, vals in test_vectors:
        encoded = derivation.encode_bytes(vname, vals)
        expected = _oracle_encode_packet(vname, vals, 4)
        if encoded != expected:
            raise ValueError(f"encoded bytes {encoded!r} != oracle {expected!r} for {vname}")
        dec_name, dec_vals, rem = derivation.decode_bytes(encoded + b"\x99")
        if (dec_name, dec_vals, rem) != (vname, vals, b"\x99"):
            raise ValueError(f"roundtrip mismatch for {vname}: {(dec_name, dec_vals, rem)!r}")
        if derivation.encode_bytes(dec_name, dec_vals) + rem != encoded + b"\x99":
            raise ValueError(f"canonicality failed for {vname}")
        oracle_results.append({"variant": vname, "wire_hex": encoded.hex(), "canonical": True})

    for bad_wire in (b"", b"\x02", b"\x02\x03\xAA\xBB", b"\x02\x05\x00\x01\x02\x03\x04", b"\xFF\x00"):
        try:
            derivation.decode_bytes(bad_wire)
        except HygienicError as err:
            if err.kind != "wire_mismatch":
                raise ValueError(f"wrong refusal kind for {bad_wire!r}: {err.kind}") from err
        else:
            raise AssertionError(f"malformed wire {bad_wire!r} unexpectedly decoded")

    # Negative derivation controls: opaque external type, swapped field order, missing length bound.
    negative_controls: dict[str, str] = {}
    private_source = b"""module Net.Opaque;

private union HiddenPacket
{
    TagPing;
    TagData(u8 Length, Span<byte> Payload);
}
"""
    try:
        derive_indexed_codec(
            root,
            private_source,
            "HiddenPacket",
            wire_format,
            capacity=4,
            requester_module="Client.Mod",
        )
    except HygienicError as err:
        if err.kind != "opaque_type":
            raise ValueError(f"expected opaque_type refusal, got {err.kind}") from err
        negative_controls["opaque_external_union"] = err.kind
    else:
        raise AssertionError("opaque external union derivation unexpectedly succeeded")

    swapped_wf = WireFormat(
        name="SwappedOrder",
        variants=(
            WireVariant("TagPing", tag_byte=0x01, fields=()),
            WireVariant(
                "TagData",
                tag_byte=0x02,
                fields=(
                    WireField("Payload", "length_prefixed_bytes", length_field="Length", max_length=4),
                    WireField("Length", "u8", max_length=4),
                ),
            ),
        ),
    )
    try:
        derive_indexed_codec(root, source, "Packet", swapped_wf, capacity=4)
    except HygienicError as err:
        if err.kind != "wire_mismatch":
            raise ValueError(f"expected wire_mismatch for swapped order, got {err.kind}") from err
        negative_controls["swapped_field_order"] = err.kind
    else:
        raise AssertionError("swapped field order derivation unexpectedly succeeded")

    unbounded_wf = WireFormat(
        name="UnboundedPayload",
        variants=(
            WireVariant("TagPing", tag_byte=0x01, fields=()),
            WireVariant(
                "TagData",
                tag_byte=0x02,
                fields=(WireField("Length", "u8"), WireField("Payload", "bytes")),
            ),
        ),
    )
    try:
        derive_indexed_codec(root, source, "Packet", unbounded_wf, capacity=4)
    except HygienicError as err:
        if err.kind != "wire_mismatch":
            raise ValueError(f"expected wire_mismatch for missing bound, got {err.kind}") from err
        negative_controls["missing_length_bound"] = err.kind
    else:
        raise AssertionError("missing length bound derivation unexpectedly succeeded")

    # Freestanding C11 emission + -O0/-O2 execution + optional FreeHold ccomp
    c_source = emit_codec_c11(derivation)
    lowered_codec = sync_lowering.LoweredModule(
        module_name="Net_Wire_PacketCodec",
        c_source=c_source,
        source_map=(),
        receipt=derivation.receipt.to_dict(),
    )
    c11_report = sync_lowering.verify_lowered_c(
        lowered_codec,
        _CODEC_STDIO_DRIVER_C,
        ccomp_path=resolved_ccomp,
        ccomp_driver_c=_CODEC_CCOMP_DRIVER_C,
    )
    expected_stdout = "codec_c11=ok ping=01 empty=2 valid=02:3:aa,bb,cc full=4\n"
    if c11_report["stdout"] != expected_stdout:
        raise ValueError(
            f"derived C11 codec output mismatch: expected {expected_stdout!r}, got {c11_report['stdout']!r}"
        )

    return {
        "schema": 1,
        "item": "Q25cx",
        "accepted": True,
        "description_protocol_schema": frozen_protocol.schema_version,
        "protocol_sha256": frozen_protocol.protocol_sha256,
        "type_id": derivation.type_id,
        "rocq_verified": rocq_verified,
        "axioms": [*meta_axioms, *codec_axioms],
        "receipt_digests": receipt_digests,
        "oracle_vectors": oracle_results,
        "negative_controls": negative_controls,
        "c11_execution": c11_report,
    }
