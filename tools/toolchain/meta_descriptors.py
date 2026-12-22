# SPDX-License-Identifier: Apache-2.0
"""Typed introspection descriptors and module-boundary registry for HoldFast."""

from __future__ import annotations

import hashlib
import json
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from types import MappingProxyType
from typing import Final, Literal, cast

from toolchain import parser

SCHEMA_VERSION: Final[int] = 1
DESCRIPTION_PROTOCOL_SCHEMA: Final[int] = SCHEMA_VERSION

type Visibility = Literal["public", "private", "internal"]
type TypeKind = Literal["record", "union"]
type Endianness = Literal["big", "little"]


def _canonical_json(payload: object) -> bytes:
    return json.dumps(
        payload,
        ensure_ascii=True,
        allow_nan=False,
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")


def _canonical_sha256(payload: object) -> str:
    return hashlib.sha256(_canonical_json(payload)).hexdigest()


def _as_node(raw: object, label: str) -> dict[str, object]:
    if not isinstance(raw, dict):
        raise TypeError(f"expected syntax node dict for {label}")
    return cast("dict[str, object]", raw)


def _as_list(raw: object, label: str) -> list[object]:
    if not isinstance(raw, list):
        raise TypeError(f"expected syntax list for {label}")
    return cast("list[object]", raw)


def _located_text(raw: object, label: str) -> str:
    node = _as_node(raw, label)
    text = node.get("text")
    if not isinstance(text, str) or not text:
        raise ValueError(f"expected non-empty located name text for {label}")
    return text


def _visibility_from_modifiers(raw_modifiers: object) -> Visibility:
    if raw_modifiers is None:
        return "private"
    modifiers = _as_list(raw_modifiers, "modifiers")
    for item in modifiers:
        if item == "public":
            return "public"
        if item == "internal":
            return "internal"
    return "private"


def _format_expr(raw: object) -> str:
    if raw is None:
        return ""
    node = _as_node(raw, "expression")
    kind = node.get("kind")
    if kind == "name":
        return _located_text(node.get("name"), "name expression")
    if kind == "nat":
        val = str(node.get("value", ""))
        suffix = str(node.get("suffix", ""))
        return f"{val}{suffix}"
    if kind == "bool":
        return "true" if node.get("value") is True else "false"
    if kind == "string":
        return json.dumps(str(node.get("value", "")))
    if kind == "unit":
        return "()"
    if kind == "group":
        return f"({_format_expr(node.get('value'))})"
    if kind == "member":
        return f"{_format_expr(node.get('value'))}.{_located_text(node.get('name'), 'member')}"
    if kind == "unary":
        op = _located_text(node.get("operator"), "unary op")
        return f"{op}{_format_expr(node.get('value'))}"
    if kind == "binary":
        op = _located_text(node.get("operator"), "binary op")
        return f"{_format_expr(node.get('left'))} {op} {_format_expr(node.get('right'))}"
    if kind == "comparison_chain":
        operands = [_format_expr(op) for op in _as_list(node.get("operands"), "chain operands")]
        operators = [_located_text(op, "chain op") for op in _as_list(node.get("operators"), "chain ops")]
        parts = [operands[0]]
        for op, rhs in zip(operators, operands[1:], strict=True):
            parts.extend((op, rhs))
        return " ".join(parts)
    if kind == "call":
        callee = _format_expr(node.get("callee"))
        args = _as_list(node.get("arguments"), "call args")
        rendered_args: list[str] = []
        for arg in args:
            arg_node = _as_node(arg, "argument")
            label = arg_node.get("label")
            val_text = _format_expr(arg_node.get("value"))
            if label is not None:
                rendered_args.append(f"{_located_text(label, 'arg label')}: {val_text}")
            else:
                rendered_args.append(val_text)
        return f"{callee}({', '.join(rendered_args)})"
    if kind == "generic_application":
        base = _format_expr(node.get("value"))
        args = [_format_type(arg) for arg in _as_list(node.get("arguments"), "generic args")]
        return f"{base}<{', '.join(args)}>"
    if kind == "tuple":
        vals = [_format_expr(v) for v in _as_list(node.get("values"), "tuple values")]
        return f"({', '.join(vals)})"
    if kind == "type_expression":
        return _format_type(node.get("type"))
    return str(kind or "expr")


def _format_type(raw: object) -> str:
    if raw is None:
        return "Unit"
    node = _as_node(raw, "type")
    kind = node.get("kind")
    if kind == "type":
        base = _located_text(node.get("name"), "type name")
        args = _as_list(node.get("arguments"), "type arguments")
        if not args:
            return base
        return f"{base}<{', '.join(_format_type(arg) for arg in args)}>"
    if kind == "type_argument":
        return _format_type(node.get("type"))
    if kind == "group_type":
        return _format_type(node.get("type"))
    if kind == "tuple_type":
        elems = [_format_type(item) for item in _as_list(node.get("types"), "tuple types")]
        return f"({', '.join(elems)})"
    if kind == "modified_type":
        modifier = str(node.get("modifier", ""))
        lifetime = node.get("lifetime")
        inner = _format_type(node.get("type"))
        if lifetime is not None:
            lt_node = _as_node(lifetime, "lifetime")
            lt_name = _located_text(lt_node.get("name"), "lifetime name")
            return f"{modifier}<{lt_name}> {inner}"
        return f"{modifier} {inner}"
    if kind == "computed_type":
        return f"type[{_format_expr(node.get('value'))}]"
    if kind == "lifetime":
        return _located_text(node.get("name"), "lifetime")
    if kind == "function_type":
        mode = str(node.get("mode", "Fn"))
        params = [_format_type(_as_node(p, "fn param").get("type")) for p in _as_list(node.get("parameters"), "fn params")]
        res = _format_type(node.get("result"))
        return f"{mode}({', '.join(params)}) -> {res}"
    return _format_expr(node)


def _extract_modifier_and_base_type(raw: object) -> tuple[str | None, str]:
    node = _as_node(raw, "parameter type")
    if node.get("kind") == "modified_type":
        modifier = str(node.get("modifier", ""))
        return modifier, _format_type(node)
    return None, _format_type(node)


def _format_generic_param(raw: object) -> str:
    node = _as_node(raw, "generic_parameter")
    mode = str(node.get("mode", "type"))
    name = _located_text(node.get("name"), "generic name")
    bound = node.get("type")
    if mode == "type":
        return name if bound is None else f"{name} : {_format_type(bound)}"
    if mode == "region":
        return f"region {name}"
    if bound is not None:
        return f"{mode} {_format_type(bound)} {name}" if mode == "ghost" else f"{mode} {name} : {_format_type(bound)}"
    return f"{mode} {name}"


def _format_contract(raw: object) -> str:
    node = _as_node(raw, "contract")
    kind = node.get("kind")
    if kind == "contract":
        role = str(node.get("role", "invariant"))
        value = _format_expr(node.get("value"))
        cname = node.get("name")
        if cname is not None:
            return f"{role} {_located_text(cname, 'contract name')}: {value}"
        return f"{role} {value}"
    if kind == "type_constraint":
        param = _located_text(node.get("parameter"), "constraint parameter")
        bounds = [_format_type(b) for b in _as_list(node.get("bounds"), "constraint bounds")]
        return f"where {param} : {', '.join(bounds)}"
    return str(kind or "contract")


@dataclass(frozen=True)
class FieldDescriptor:
    """Reified record or constructor field metadata."""

    name: str
    type_repr: str
    visibility: Visibility = "public"
    grade: str | None = None
    modifier: str | None = None

    def to_dict(self) -> dict[str, object]:
        return {
            "name": self.name,
            "type_repr": self.type_repr,
            "visibility": self.visibility,
            "grade": self.grade,
            "modifier": self.modifier,
        }


@dataclass(frozen=True)
class VariantDescriptor:
    """Reified union constructor metadata."""

    name: str
    tag_index: int
    fields: tuple[FieldDescriptor, ...] = ()
    result_type: str | None = None

    def to_dict(self) -> dict[str, object]:
        return {
            "name": self.name,
            "tag_index": self.tag_index,
            "fields": [f.to_dict() for f in self.fields],
            "result_type": self.result_type,
        }


@dataclass(frozen=True)
class TypeDescriptor:
    """Nominal reified type descriptor bound to a concrete HoldFast source hash."""

    schema_version: int
    type_id: str
    module: str
    name: str
    kind: TypeKind
    visibility: Visibility
    opaque: bool
    generics: tuple[str, ...]
    fields: tuple[FieldDescriptor, ...]
    variants: tuple[VariantDescriptor, ...]
    public_contracts: tuple[str, ...]
    source_sha256: str
    descriptor_sha256: str

    def to_dict(self) -> dict[str, object]:
        return {
            "schema_version": self.schema_version,
            "type_id": self.type_id,
            "module": self.module,
            "name": self.name,
            "kind": self.kind,
            "visibility": self.visibility,
            "opaque": self.opaque,
            "generics": list(self.generics),
            "fields": [f.to_dict() for f in self.fields],
            "variants": [v.to_dict() for v in self.variants],
            "public_contracts": list(self.public_contracts),
            "source_sha256": self.source_sha256,
            "descriptor_sha256": self.descriptor_sha256,
        }


@dataclass(frozen=True)
class WireField:
    """Independent wire-format specification for a single variant field."""

    name: str
    wire_type: str
    length_field: str | None = None
    max_length: int | None = None

    def to_dict(self) -> dict[str, object]:
        return {
            "name": self.name,
            "wire_type": self.wire_type,
            "length_field": self.length_field,
            "max_length": self.max_length,
        }


@dataclass(frozen=True)
class WireVariant:
    """Independent wire-format specification for one tagged-union variant."""

    variant_name: str
    tag_byte: int
    fields: tuple[WireField, ...] = ()

    def to_dict(self) -> dict[str, object]:
        return {
            "variant_name": self.variant_name,
            "tag_byte": self.tag_byte,
            "fields": [f.to_dict() for f in self.fields],
        }


@dataclass(frozen=True)
class WireFormat:
    """Explicit wire layout independent of compiler record/union representation."""

    name: str
    variants: tuple[WireVariant, ...]
    endianness: Endianness = "big"
    length_prefix_bytes: int = 1

    def to_dict(self) -> dict[str, object]:
        return {
            "name": self.name,
            "endianness": self.endianness,
            "length_prefix_bytes": self.length_prefix_bytes,
            "variants": [v.to_dict() for v in self.variants],
        }

    def wire_format_sha256(self) -> str:
        return _canonical_sha256(self.to_dict())


def compute_descriptor_sha256(descriptor: TypeDescriptor) -> str:
    """Recompute the canonical content-addressed SHA-256 digest of a TypeDescriptor."""
    payload: dict[str, object] = {
        "schema_version": descriptor.schema_version,
        "type_id": descriptor.type_id,
        "module": descriptor.module,
        "name": descriptor.name,
        "kind": descriptor.kind,
        "visibility": descriptor.visibility,
        "opaque": descriptor.opaque,
        "generics": list(descriptor.generics),
        "fields": [f.to_dict() for f in descriptor.fields],
        "variants": [v.to_dict() for v in descriptor.variants],
        "public_contracts": list(descriptor.public_contracts),
        "source_sha256": descriptor.source_sha256,
    }
    return _canonical_sha256(payload)


def _build_type_descriptor(
    *,
    module: str,
    name: str,
    kind: TypeKind,
    visibility: Visibility,
    opaque: bool,
    generics: tuple[str, ...],
    fields: tuple[FieldDescriptor, ...],
    variants: tuple[VariantDescriptor, ...],
    public_contracts: tuple[str, ...],
    source_sha256: str,
) -> TypeDescriptor:
    type_id = f"{module}.{name}"
    prelim = TypeDescriptor(
        schema_version=SCHEMA_VERSION,
        type_id=type_id,
        module=module,
        name=name,
        kind=kind,
        visibility=visibility,
        opaque=opaque,
        generics=generics,
        fields=fields,
        variants=variants,
        public_contracts=public_contracts,
        source_sha256=source_sha256,
        descriptor_sha256="",
    )
    return TypeDescriptor(
        schema_version=prelim.schema_version,
        type_id=prelim.type_id,
        module=prelim.module,
        name=prelim.name,
        kind=prelim.kind,
        visibility=prelim.visibility,
        opaque=prelim.opaque,
        generics=prelim.generics,
        fields=prelim.fields,
        variants=prelim.variants,
        public_contracts=prelim.public_contracts,
        source_sha256=prelim.source_sha256,
        descriptor_sha256=compute_descriptor_sha256(prelim),
    )


def _reify_parameter_field(raw: object, default_visibility: Visibility) -> FieldDescriptor:
    node = _as_node(raw, "parameter")
    if node.get("name") is None:
        raise ValueError("record or constructor field requires an explicit name")
    fname = _located_text(node.get("name"), "field name")
    modifier, type_repr = _extract_modifier_and_base_type(node.get("type"))
    grade_raw = node.get("grade")
    grade = _format_expr(grade_raw) if grade_raw is not None else None
    return FieldDescriptor(
        name=fname,
        type_repr=type_repr,
        visibility=default_visibility,
        grade=grade,
        modifier=modifier,
    )


def _reify_body_field(raw: object) -> FieldDescriptor:
    node = _as_node(raw, "field")
    fname = _located_text(node.get("name"), "field name")
    visibility = _visibility_from_modifiers(node.get("modifiers"))
    modifier, type_repr = _extract_modifier_and_base_type(node.get("type"))
    grade_raw = node.get("grade")
    grade = _format_expr(grade_raw) if grade_raw is not None else None
    return FieldDescriptor(
        name=fname,
        type_repr=type_repr,
        visibility=visibility,
        grade=grade,
        modifier=modifier,
    )


def reify_module_descriptors(
    root: Path,
    source: bytes,
    *,
    requester_module: str | None = None,
) -> dict[str, TypeDescriptor]:
    """Parse HoldFast source and reify record/union descriptors enforcing module privacy."""
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    source_sha256 = cast("str", parsed["source_sha256"])
    ast = _as_node(parsed.get("ast"), "surface_file")
    if ast.get("kind") != "surface_file":
        raise ValueError("expected surface_file AST from HoldFast parser")
    module_name = _located_text(ast.get("name"), "module name")
    is_external = requester_module is not None and requester_module != module_name
    descriptors: dict[str, TypeDescriptor] = {}

    for raw_decl in _as_list(ast.get("declarations"), "declarations"):
        decl = _as_node(raw_decl, "declaration")
        kind = decl.get("kind")
        if kind not in {"record", "union"}:
            continue
        name = _located_text(decl.get("name"), f"{kind} name")
        if name in descriptors:
            raise ValueError(f"duplicate descriptor for '{module_name}.{name}'")
        visibility = _visibility_from_modifiers(decl.get("modifiers"))
        generics = tuple(
            _format_generic_param(g) for g in _as_list(decl.get("generics"), f"{kind} generics")
        )
        contracts = tuple(
            _format_contract(c) for c in _as_list(decl.get("contracts"), f"{kind} contracts")
        )

        if kind == "record":
            header_fields = [
                _reify_parameter_field(p, visibility)
                for p in _as_list(decl.get("parameters"), "record parameters")
            ]
            body_fields: list[FieldDescriptor] = []
            for raw_member in _as_list(decl.get("declarations"), "record members"):
                member = _as_node(raw_member, "record member")
                if member.get("kind") == "field":
                    body_fields.append(_reify_body_field(member))
            all_fields = (*header_fields, *body_fields)
            all_variants: tuple[VariantDescriptor, ...] = ()
        else:
            all_fields = ()
            variants_list: list[VariantDescriptor] = []
            for idx, raw_ctor in enumerate(_as_list(decl.get("constructors"), "union constructors")):
                ctor = _as_node(raw_ctor, "constructor")
                cname = _located_text(ctor.get("name"), "constructor name")
                cfields = tuple(
                    _reify_parameter_field(p, visibility)
                    for p in _as_list(ctor.get("parameters"), "constructor parameters")
                )
                result_raw = ctor.get("result")
                result_type = _format_type(result_raw) if result_raw is not None else None
                variants_list.append(
                    VariantDescriptor(
                        name=cname,
                        tag_index=idx,
                        fields=cfields,
                        result_type=result_type,
                    )
                )
            all_variants = tuple(variants_list)

        if is_external:
            if visibility != "public":
                opaque = True
                visible_fields: tuple[FieldDescriptor, ...] = ()
                visible_variants: tuple[VariantDescriptor, ...] = ()
                visible_contracts: tuple[str, ...] = ()
            else:
                has_private_fields = any(f.visibility != "public" for f in all_fields)
                opaque = has_private_fields
                visible_fields = tuple(f for f in all_fields if f.visibility == "public")
                visible_variants = all_variants
                visible_contracts = contracts
        else:
            opaque = False
            visible_fields = all_fields
            visible_variants = all_variants
            visible_contracts = contracts

        descriptors[name] = _build_type_descriptor(
            module=module_name,
            name=name,
            kind=cast("TypeKind", kind),
            visibility=visibility,
            opaque=opaque,
            generics=generics,
            fields=visible_fields,
            variants=visible_variants,
            public_contracts=visible_contracts,
            source_sha256=source_sha256,
        )

    return descriptors


@dataclass
class DescriptorRegistry:
    """Coherent nominal registry indexed by module-qualified type identity."""

    _by_id: dict[str, TypeDescriptor] = field(default_factory=dict)
    _by_short: dict[str, list[str]] = field(default_factory=dict)

    def register(self, descriptor: TypeDescriptor) -> None:
        existing = self._by_id.get(descriptor.type_id)
        if existing is not None:
            if existing.descriptor_sha256 != descriptor.descriptor_sha256:
                raise ValueError(
                    f"conflicting registration for nominal type '{descriptor.type_id}'"
                )
            return
        self._by_id[descriptor.type_id] = descriptor
        self._by_short.setdefault(descriptor.name, []).append(descriptor.type_id)

    def register_module(self, descriptors: Mapping[str, TypeDescriptor]) -> None:
        for descriptor in descriptors.values():
            self.register(descriptor)

    @classmethod
    def from_sources(
        cls,
        root: Path,
        sources: Sequence[bytes],
        *,
        requester_module: str | None = None,
    ) -> DescriptorRegistry:
        registry = cls()
        for source in sources:
            registry.register_module(
                reify_module_descriptors(root, source, requester_module=requester_module)
            )
        return registry

    def lookup(
        self,
        qualified_name: str,
        *,
        expected_type_id: str | None = None,
    ) -> TypeDescriptor:
        if "." in qualified_name:
            descriptor = self._by_id.get(qualified_name)
            if descriptor is None:
                raise KeyError(f"unknown qualified type '{qualified_name}'")
        else:
            candidates = self._by_short.get(qualified_name, ())
            if not candidates:
                raise KeyError(f"unknown type '{qualified_name}'")
            if len(candidates) > 1:
                raise ValueError(
                    f"ambiguous unqualified type '{qualified_name}': {', '.join(sorted(candidates))}"
                )
            descriptor = self._by_id[candidates[0]]

        if expected_type_id is not None and descriptor.type_id != expected_type_id:
            raise ValueError(
                f"nominal mismatch: '{descriptor.type_id}' cannot be cast to '{expected_type_id}'"
            )
        return descriptor

    @staticmethod
    def verify_nominal_identity(descriptor: TypeDescriptor, expected_type_id: str) -> None:
        if descriptor.type_id != expected_type_id:
            raise ValueError(
                f"nominal mismatch: '{descriptor.type_id}' cannot substitute for '{expected_type_id}'"
            )

    @staticmethod
    def can_cast(source: TypeDescriptor, target: TypeDescriptor) -> bool:
        return source.type_id == target.type_id

    def all_ids(self) -> tuple[str, ...]:
        return tuple(sorted(self._by_id))


@dataclass(frozen=True)
class FrozenDescriptionProtocol:
    """Frozen schema-1 typed introspection protocol snapshot and validation verdict."""

    schema_version: int
    type_ids: tuple[str, ...]
    descriptors: Mapping[str, TypeDescriptor]
    protocol_sha256: str
    coherence_verified: bool
    privacy_verified: bool

    def fields_for(self, type_id: str, *, variant: str | None = None) -> tuple[FieldDescriptor, ...]:
        """Visit a visible record or a single union constructor in declaration order."""
        descriptor = self.descriptors.get(type_id)
        if descriptor is None:
            raise ValueError(f"unknown qualified type '{type_id}'")
        if descriptor.opaque:
            raise ValueError(f"opaque descriptor '{type_id}' cannot be traversed")
        if descriptor.kind == "record":
            if variant is not None:
                raise ValueError(f"record '{type_id}' has no constructors to select")
            return descriptor.fields
        if variant is None:
            raise ValueError(f"union '{type_id}' requires an explicit constructor")
        for case in descriptor.variants:
            if case.name == variant:
                return case.fields
        raise ValueError(f"unknown constructor '{variant}' on '{type_id}'")

    def to_dict(self) -> dict[str, object]:
        return {
            "schema_version": self.schema_version,
            "type_ids": list(self.type_ids),
            "descriptors": {tid: self.descriptors[tid].to_dict() for tid in self.type_ids},
            "protocol_sha256": self.protocol_sha256,
            "coherence_verified": self.coherence_verified,
            "privacy_verified": self.privacy_verified,
        }


def _validate_descriptor_entry(
    descriptor: TypeDescriptor,
    *,
    requester_module: str | None,
) -> None:
    if descriptor.schema_version != DESCRIPTION_PROTOCOL_SCHEMA:
        raise ValueError(
            f"unsupported descriptor schema version {descriptor.schema_version}, "
            f"expected {DESCRIPTION_PROTOCOL_SCHEMA}"
        )
    if not descriptor.module or not descriptor.name:
        raise ValueError("descriptor requires non-empty module and name")
    expected_id = f"{descriptor.module}.{descriptor.name}"
    if descriptor.type_id != expected_id:
        raise ValueError(
            f"nominal type_id '{descriptor.type_id}' does not match '{expected_id}'"
        )
    expected_sha256 = compute_descriptor_sha256(descriptor)
    if descriptor.descriptor_sha256 != expected_sha256:
        raise ValueError(
            f"non-deterministic or tampered descriptor_sha256 for '{descriptor.type_id}': "
            f"expected {expected_sha256}, got {descriptor.descriptor_sha256}"
        )
    if len({v.name for v in descriptor.variants}) != len(descriptor.variants):
        raise ValueError(f"duplicate constructor on '{descriptor.type_id}'")
    for fields in (descriptor.fields, *(v.fields for v in descriptor.variants)):
        if len({f.name for f in fields}) != len(fields):
            raise ValueError(f"duplicate field on '{descriptor.type_id}'")
        if (requester_module is not None and requester_module != descriptor.module
                and any(f.visibility != "public" for f in fields)):
            raise ValueError(
                f"descriptor '{descriptor.type_id}' leaked private field(s) to '{requester_module}'"
            )
    if requester_module is not None and requester_module != descriptor.module:
        if descriptor.visibility != "public":
            if (
                not descriptor.opaque
                or descriptor.fields
                or descriptor.variants
                or descriptor.public_contracts
            ):
                raise ValueError(
                    f"non-public descriptor '{descriptor.type_id}' leaked structure to '{requester_module}'"
                )


def freeze_description_protocol(
    descriptors: Sequence[TypeDescriptor] | Mapping[str, TypeDescriptor],
    *,
    requester_module: str | None = None,
    unrelated_descriptors: Sequence[TypeDescriptor] = (),
) -> FrozenDescriptionProtocol:
    """Validate and freeze schema-1 typed descriptors under privacy and import coherence."""
    if isinstance(descriptors, Mapping):
        items = tuple(cast("Mapping[str, TypeDescriptor]", descriptors).values())
    else:
        items = tuple(descriptors)
    if not items:
        raise ValueError("freeze_description_protocol requires at least one descriptor")

    base_registry = DescriptorRegistry()
    for desc in items:
        _validate_descriptor_entry(desc, requester_module=requester_module)
        base_registry.register(desc)

    synthetic_prefix = _build_type_descriptor(
        module="__HoldFast.ProtocolSentinelPre",
        name="UnrelatedSentinel",
        kind="record",
        visibility="public",
        opaque=False,
        generics=(),
        fields=(FieldDescriptor(name="Tag", type_repr="u8", visibility="public"),),
        variants=(),
        public_contracts=(),
        source_sha256="0" * 64,
    )
    synthetic_suffix = _build_type_descriptor(
        module="__HoldFast.ProtocolSentinelPost",
        name="UnrelatedSentinel",
        kind="record",
        visibility="public",
        opaque=False,
        generics=(),
        fields=(FieldDescriptor(name="Tag", type_repr="u8", visibility="public"),),
        variants=(),
        public_contracts=(),
        source_sha256="f" * 64,
    )

    unrelated_items = list(unrelated_descriptors)
    for udesc in unrelated_items:
        _validate_descriptor_entry(udesc, requester_module=requester_module)

    extended_registry = DescriptorRegistry()
    extended_registry.register(synthetic_prefix)
    for udesc in unrelated_items:
        extended_registry.register(udesc)
    for desc in items:
        extended_registry.register(desc)
    extended_registry.register(synthetic_suffix)

    sorted_descs = sorted(items, key=lambda d: d.type_id)
    for desc in sorted_descs:
        if base_registry.lookup(desc.type_id) != desc:
            raise ValueError(f"base registry lookup corrupted for '{desc.type_id}'")
        if extended_registry.lookup(desc.type_id) != desc:
            raise ValueError(
                f"unrelated imports altered qualified lookup for '{desc.type_id}'"
            )

    frozen_map: dict[str, TypeDescriptor] = {d.type_id: d for d in sorted_descs}
    type_ids = tuple(frozen_map.keys())
    protocol_sha256 = _canonical_sha256(
        {
            "schema_version": DESCRIPTION_PROTOCOL_SCHEMA,
            "descriptors": {tid: frozen_map[tid].to_dict() for tid in type_ids},
        }
    )
    return FrozenDescriptionProtocol(
        schema_version=DESCRIPTION_PROTOCOL_SCHEMA,
        type_ids=type_ids,
        descriptors=MappingProxyType(frozen_map),
        protocol_sha256=protocol_sha256,
        coherence_verified=True,
        privacy_verified=True,
    )
