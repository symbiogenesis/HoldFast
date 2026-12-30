# SPDX-License-Identifier: Apache-2.0
"""Core terms, fixed-width integer specifications, bindings, and Gallina prelude for HoldFast elaboration."""

import json
from collections.abc import Iterator, Mapping
from contextvars import ContextVar
from dataclasses import dataclass, field
from functools import cache
from typing import Literal, cast, override

from toolchain.ast import MAX_LITERAL_DIGITS
from toolchain.borrow_origins import ReturnOrigins

MAX_DEPTH = 128
MAX_WORK = 200_000
MAX_REDUCTIONS = 20_000
MAX_OUTPUT_BYTES = 4_194_304
MAX_UNIVERSE = 8
MAX_NAT_BITS = 4096
MAX_CONSTANT_NAT = 10 ** MAX_LITERAL_DIGITS - 1
MAX_PATTERN_NAT = 64
MAX_STRING_BYTES = 256
MAX_STATIC_VECTOR_SLOTS = 64


@dataclass(frozen=True)
class Elaboration:
    module: str
    gallina: str


@dataclass(frozen=True)
class GallinaOrigin:
    """A group of final Gallina lines and the source spans responsible for it."""

    first_line: int
    line_count: int
    source: tuple[int, int]
    declaration: tuple[int, int]
    stage: str


type Node = dict[str, object]
type RuntimeSite = tuple[str, int, int]


def definition_expression(value: Node) -> Node:
    """Lower an already decoded immutable definition block to nested lets."""
    if value["kind"] != "block":
        return value
    statements = cast("list[Node]", value["statements"])
    result = cast("Node", statements[-1]["value"])
    for binding in reversed(statements[:-1]):
        result = {
            "kind": "let_expression",
            "span": [cast("list[int]", binding["span"])[0], cast("list[int]", result["span"])[1]],
            "binding": binding,
            "body": result,
        }
    return result


def runtime_site(node: Node) -> RuntimeSite:
    start, end = cast("list[int]", node["span"])
    return cast("str", node["kind"]), start, end


@dataclass(frozen=True, slots=True)
class RuntimeSignature:
    name: str
    parameters: tuple[tuple[str, str | None], ...]
    result: str | None


@dataclass(frozen=True, slots=True)
class RuntimeTyping:
    """Representations resolved during executable checking, with exact source sites."""

    signatures: Mapping[int, RuntimeSignature]
    value_types: Mapping[RuntimeSite, str | None]
    text_constant_sites: frozenset[RuntimeSite] = frozenset()
    text_builder_capacities: Mapping[RuntimeSite, int | None] = field(default_factory=dict)
    local_name_sites: frozenset[RuntimeSite] = frozenset()
    error_maps: Mapping[RuntimeSite, tuple[str, str]] = field(default_factory=dict)

    def representation(self, node: Node) -> str:
        if (representation := self.value_types.get(runtime_site(node))) is None:
            raise ValueError(f"no checked runtime representation for {node['kind']} at {node['span']}")
        return representation


PROOF_PRELUDE = "HoldFastPreludeV1"
PROOF_PRELUDE_REQUIRE = "From Corelib Require Init.Datatypes Init.Nat Init.Logic Init.Specif Init.Peano.\n"
PROOF_PRELUDE_IMPORT = "Import Init.Datatypes Init.Nat Init.Logic Init.Specif Init.Peano.\n"


@dataclass(frozen=True)
class ProofUnit:
    name: str
    module: str
    dependencies: tuple[str, ...]


@dataclass(frozen=True)
class CheckedElaboration(Elaboration):
    source_sha256: str
    syntax: bytes
    contextual_literal_types: Mapping[int, str]
    call_declarations: Mapping[int, int]
    recursive_declarations: frozenset[int]
    constructor_suggestions: Mapping[int, str]
    semantic_lints: Mapping[tuple[str, int], str]
    empty_caller_domains: frozenset[int]
    integer_operations: Mapping[int, tuple[str, str]]
    runtime: RuntimeTyping
    borrow_origins: tuple[ReturnOrigins, ...] = ()
    proof_unit: ProofUnit | None = None

    @staticmethod
    def encode_syntax(parsed: object) -> bytes:
        return json.dumps(parsed, ensure_ascii=True, allow_nan=False, sort_keys=True, separators=(",", ":")).encode("ascii")


_HAS_META = 1 << 64


def _var_bit(variable: int) -> int:
    """Map an arbitrary-width variable serial to a 64-bit bloom bit (folding stride bits)."""
    return 1 << ((variable ^ (variable >> 256)) & 63)


_SETATTR = object.__setattr__


class _Term:
    __slots__ = ("_hash", "_var_mask", "args", "kind", "value")
    kind: str
    value: str | int
    args: tuple[_Term, ...]
    _hash: int
    _var_mask: int

    def __init__(self, kind: str, value: str | int = "", args: tuple[_Term, ...] = ()) -> None:
        _SETATTR(self, "kind", kind)
        _SETATTR(self, "value", value)
        _SETATTR(self, "args", args)
        _SETATTR(self, "_hash", hash((kind, value, args)))
        if kind == "meta":
            mask = _HAS_META
        elif kind == "var":
            mask = _var_bit(value) if isinstance(value, int) else 0
        else:
            n = len(args)
            if n == 0:
                mask = 0
            elif n == 1:
                mask = args[0]._var_mask
            elif n == 2:
                mask = args[0]._var_mask | args[1]._var_mask
            else:
                mask = 0
                for arg in args:
                    mask |= arg._var_mask
        _SETATTR(self, "_var_mask", mask)

    @override
    def __setattr__(self, name: str, value: object) -> None:
        raise AttributeError(f"cannot assign to field {name!r}")

    @override
    def __delattr__(self, name: str) -> None:
        raise AttributeError(f"cannot delete field {name!r}")

    def __deepcopy__(self, _memo: dict[int, object]) -> _Term:
        """Share immutable terms so forked checkers retain identity-keyed caches."""
        return self

    @override
    def __hash__(self) -> int:
        return self._hash

    @override
    def __eq__(self, other: object) -> bool:
        if self is other:
            return True
        if type(other) is not _Term:
            return NotImplemented
        return (
            self._hash == other._hash
            and self.kind == other.kind
            and self.value == other.value
            and self.args == other.args
        )

    @override
    def __repr__(self) -> str:
        return f"_Term(kind={self.kind!r}, value={self.value!r}, args={self.args!r})"


_BOOL_FALSE = _Term("bool", 0, ())
_BOOL_TRUE = _Term("bool", 1, ())
_UNIT_TERM = _Term("unit", "", ())


def _term(kind: str, *args: _Term, value: str | int = "") -> _Term:
    if not args:
        if kind == "bool":
            return _BOOL_TRUE if value else _BOOL_FALSE
        if kind == "unit" and value == "":
            return _UNIT_TERM
    return _Term(kind, value, args)


def _app(function: _Term, argument: _Term) -> _Term:
    return _Term("app", "", (function, argument))


def _apps(function: _Term, *arguments: _Term) -> _Term:
    for argument in arguments:
        function = _Term("app", "", (function, argument))
    return function


@cache
def _constant(name: str) -> _Term:
    return _Term("const", name, ())


_NAT = _constant("Nat")
_BOOL = _constant("bool")
_CHAR = _constant("char")
_UNIT = _constant("Unit")
_SORT = _term("sort", value=0)
_PROP = _term("sort", value=-1)


@dataclass(frozen=True, slots=True)
class _IntSpec:
    name: str
    tag: int
    bits: int
    signed: bool
    min_val: int
    max_val: int
    const: _Term


_DEFAULT_SPECS = {
    "u8": _IntSpec("u8", 0, 8, False, 0, (1 << 8) - 1, _constant("u8")),
    "u16": _IntSpec("u16", 1, 16, False, 0, (1 << 16) - 1, _constant("u16")),
    "u32": _IntSpec("u32", 2, 32, False, 0, (1 << 32) - 1, _constant("u32")),
    "u64": _IntSpec("u64", 3, 64, False, 0, (1 << 64) - 1, _constant("u64")),
    "usize": _IntSpec("usize", 4, 64, False, 0, (1 << 64) - 1, _constant("usize")),
    "i8": _IntSpec("i8", 5, 8, True, -(1 << 7), (1 << 7) - 1, _constant("i8")),
    "i16": _IntSpec("i16", 6, 16, True, -(1 << 15), (1 << 15) - 1, _constant("i16")),
    "i32": _IntSpec("i32", 7, 32, True, -(1 << 31), (1 << 31) - 1, _constant("i32")),
    "i64": _IntSpec("i64", 8, 64, True, -(1 << 63), (1 << 63) - 1, _constant("i64")),
}

# [Arithmetic replay](elaboration_check.py#check_arithmetic) can recheck the
# same syntax at a second width. Keep concurrent checks and imports isolated.
_USIZE_SPEC = ContextVar("usize_spec", default=_DEFAULT_SPECS["usize"])
_USIZE32 = _IntSpec("usize", 4, 32, False, 0, (1 << 32) - 1, _constant("usize"))


class _IntegerSpecs(Mapping[str, _IntSpec]):
    @override
    def __getitem__(self, name: str) -> _IntSpec:
        return _USIZE_SPEC.get() if name == "usize" else _DEFAULT_SPECS[name]

    @override
    def __iter__(self) -> Iterator[str]:
        return iter(_DEFAULT_SPECS)

    @override
    def __len__(self) -> int:
        return len(_DEFAULT_SPECS)


_INT_SPECS = _IntegerSpecs()
_U8 = _INT_SPECS["u8"].const
_USIZE = _INT_SPECS["usize"].const
_SYMBOLIC_DECIMAL = ("u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64")
_SYMBOLIC_BINARY = ("u16", "u32", "u64", "usize")
_WORD_SPAN_ELEMENTS = frozenset((_USIZE, _INT_SPECS["i64"].const))
_INT_INTRINSICS = {
    "ShiftLeft",
    "ShiftRight",
    "WrappingAdd",
    "WrappingSub",
    "WrappingMul",
    "WrappingNeg",
    "WrappingShiftLeft",
    "SaturatingAdd",
    "SaturatingSub",
    "SaturatingMul",
    "SaturatingNeg",
    "CheckedAdd",
    "CheckedSub",
    "CheckedMul",
    "CheckedNeg",
    "CheckedDiv",
    "CheckedRem",
    "CheckedShiftLeft",
    "CheckedShiftRight",
}


def _parse_numeric_magnitude(value: str) -> int:
    cleaned = value.replace("_", "")
    if cleaned.startswith(("0x", "0X")):
        return int(cleaned, 16)
    if cleaned.startswith(("0b", "0B")):
        return int(cleaned, 2)
    return int(cleaned, 10)


def _allows_from_conversion(src: _IntSpec, dst: _IntSpec) -> bool:
    if src.name == dst.name:
        return True
    if src.name == "usize" or dst.name == "usize":
        return dst.name == "usize" and src.name in {"u8", "u16", "u32"}
    return src.min_val >= dst.min_val and src.max_val <= dst.max_val


def _wrap_int(spec: _IntSpec, val: int) -> int:
    u = val & ((1 << spec.bits) - 1)
    if spec.signed and (u & (1 << (spec.bits - 1))):
        return u - (1 << spec.bits)
    return u


def _clamp_int(spec: _IntSpec, val: int) -> int:
    return min(spec.max_val, max(spec.min_val, val))


def _trunc_div(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q


def _trunc_rem(a: int, b: int) -> int:
    return a - _trunc_div(a, b) * b


def _int_term(spec: _IntSpec, value: int) -> _Term:
    return _term("int", spec.const, value=value)


@dataclass(slots=True)
class _Meta:
    type: _Term
    scope: frozenset[int]
    solution: _Term | None = None


@dataclass(frozen=True, slots=True)
class _FnContract:
    argument: int
    result: int
    requires: tuple[_Term, ...]
    ensures: tuple[_Term, ...]


@dataclass(frozen=True, slots=True)
class _Binding:
    term: _Term
    type: _Term
    generics: int = 0
    constant: bool = False

    def __deepcopy__(self, _memo: dict[int, object]) -> _Binding:
        """Preserve membership in sets of forbidden binding identities."""
        return self


@dataclass(frozen=True)
class _IndexedLocalBorrow:
    """Tracks a live direct local borrow of a collection element."""

    mode: Literal["in", "ref"]
    owner: str
    collection_kind: Literal["vec", "seq", "span", "slots"]
    index_term: _Term
    index_type: _Term
    owner_term: _Term
    elem_type: _Term
    type_args: tuple[_Term, ...]
    birth_id: int
    site: Node
    field_path: tuple[str, ...] = ()
    nested_indices: tuple[
        tuple[Literal["vec", "seq", "span", "slots"], _Term, _Term, tuple[_Term, ...], _Term],
        ...,
    ] = ()


@dataclass(frozen=True)
class _IndexedBorrowPeer:
    """Records a sibling indexed local borrow created under path guards."""

    birth_id: int
    owner: str
    mode: Literal["in", "ref"]
    index_term: _Term
    index_type: _Term
    guards: tuple[_Term, ...]
    site: Node
    field_path: tuple[str, ...] = ()
    nested_indices: tuple[
        tuple[Literal["vec", "seq", "span", "slots"], _Term, _Term, tuple[_Term, ...], _Term],
        ...,
    ] = ()


@dataclass(frozen=True)
class _Pattern:
    kind: str
    node: Node
    names: tuple[str, ...] = ()
    value: bool | str | int = False
    args: tuple[_Pattern, ...] = ()


@dataclass(frozen=True)
class _PatternRow:
    patterns: tuple[_Pattern, ...]
    bindings: tuple[tuple[str, _Binding], ...]
    arm: Node
    arm_index: int = 0


@dataclass(frozen=True)
class _RecordField:
    name: str
    var: _Term
    type: _Term
    proj_const: str
    readonly_span: bool = False


@dataclass(frozen=True)
class _RecordProperty:
    name: str
    self_var: _Term
    type: _Term
    prop_const: str
    private_to: str | None = None


@dataclass(frozen=True)
class _RecordInvariant:
    name: str
    self_var: _Term
    term: _Term
    type: _Term
    node: Node


@dataclass(frozen=True)
class _RecordMethod:
    returns_receiver_loan: bool
    reads_receiver: bool
    writes_receiver: bool
    name: str
    method_const: str
    binding: _Binding
    method_generics: int
    param_labels: tuple[str | None, ...]
    nullary: bool = False
    private_to: str | None = None
    record_default_span: tuple[int, int] | None = None
    receiver_fields: tuple[str, ...] = ()
    receiver_post_const: str | None = None


@dataclass
class _RecordInfo:
    name: str
    type_const: str
    ctor_const: str
    ctor_binding: _Binding
    generic_vars: tuple[_Term, ...]
    fields: tuple[_RecordField, ...]
    properties: dict[str, _RecordProperty]
    is_dependent: bool = False
    is_distinct: bool = False
    tail_sig_types: tuple[_Term, ...] = ()
    invariants: tuple[_RecordInvariant, ...] = ()
    methods: dict[str, _RecordMethod] = field(default_factory=dict)
    receiver_views: dict[str, tuple[str, ...]] = field(default_factory=dict)


@dataclass(frozen=True)
class _UnionCtor:
    name: str
    ctor_const: str
    ctor_binding: _Binding
    fields: tuple[_RecordField, ...]
    payload_type: _Term
    index: int
    is_dependent: bool = False
    tail_sig_types: tuple[_Term, ...] = ()
    result_index: _Term | None = None


@dataclass(frozen=True)
class _UnionInfo:
    name: str
    type_const: str
    generic_vars: tuple[_Term, ...]
    constructors: tuple[_UnionCtor, ...]
    suffix_types: tuple[_Term, ...]
    propagation: tuple[int, int] | None = None
    index_var: _Term | None = None


@dataclass(frozen=True)
class _DomainInfo:
    """Elaborated user-defined or built-in grade domain metadata."""

    name: str
    const_name: str
    carrier_type: _Term
    carrier_key: str
    roles: dict[str, _Term]
    concrete_grades: tuple[str, ...] = ()
    is_builtin: bool = False


@dataclass(frozen=True)
class _InductiveCtor:
    """Elaborated constructor of a first-class inductive type family."""

    name: str
    ctor_const: str
    ctor_binding: _Binding
    fields: tuple[_RecordField, ...]
    param_grades: tuple[str | None, ...]
    result_type: _Term
    index_args: tuple[_Term, ...]
    index: int


@dataclass(frozen=True)
class _InductiveInfo:
    """Elaborated first-class inductive family with dependent indices and eliminator."""

    name: str
    type_const: str
    elim_const: str
    generic_vars: tuple[_Term, ...]
    generic_modes: tuple[str, ...]
    generic_domains: tuple[str | None, ...]
    index_arity: int
    constructors: tuple[_InductiveCtor, ...]


@dataclass(frozen=True)
class _GradedBinderInfo:
    """Binder metadata tracking checked computation and type-use grades."""

    uid: int
    name: str
    domain: str
    computation: str
    type_use: str
    span: tuple[int, int] | None = None


@dataclass
class _ZeroTypeUseSummary:
    """Count substitutions skipped because a declaration's result type ignores the binder."""

    decl_name: str
    zero_binders: tuple[int, ...] = ()
    substitute_calls: int = 0
    substitute_skips: int = 0


@dataclass(frozen=True)
class _InterfaceMethodSpec:
    returns_receiver_loan: bool
    name: str
    method_generics: int
    generic_vars: tuple[_Term, ...]
    param_vars: tuple[_Term, ...]
    param_labels: tuple[str | None, ...]
    param_modifiers: tuple[str | None, ...]
    return_type: _Term
    signature: _Term
    self_var: _Term
    nullary: bool
    preconditions: tuple[tuple[tuple[int, ...], _Term], ...]
    ensures_props: tuple[_Term, ...]


@dataclass(frozen=True)
class _InterfaceLawSpec:
    name: str
    kind: str
    param_vars: tuple[_Term, ...]
    req_props: tuple[_Term, ...]
    ensures_props: tuple[_Term, ...]


@dataclass(frozen=True)
class _InterfaceInfo:
    name: str
    generic_vars: tuple[_Term, ...]
    methods: dict[str, _InterfaceMethodSpec]
    laws: dict[str, _InterfaceLawSpec]


@dataclass(frozen=True)
class _ImplInstance:
    generic_vars: tuple[_Term, ...]
    target_types: tuple[_Term, ...]
    where_constraints: tuple[tuple[str, tuple[_Term, ...]], ...]
    methods: dict[str, _Binding]


@dataclass(frozen=True)
class PackagePolicy:
    """Package-level effect confinement policy declared in holdfast-package.toml."""

    forbid_calls: tuple[str, ...] = ()
    forbid_effects: tuple[str, ...] = ()
    require_explicit_effects: bool = False


@dataclass(frozen=True)
class _EffectRule:
    label: str
    targets: frozenset[_Term]
    canceled_by: frozenset[_Term] = frozenset()


@dataclass(frozen=True)
class _EffectInvocation:
    target: _Term
    callbacks: tuple[tuple[int, _Term], ...] = ()


@dataclass(frozen=True)
class _EffectSetInfo:
    name: str
    rules: tuple[_EffectRule, ...]

    @property
    def calls(self) -> frozenset[_Term]:
        return frozenset(target for rule in self.rules for target in rule.targets)


@dataclass(frozen=True)
class PackageScope:
    """Exact package instance, available modules and importing source edition."""

    instance: str
    modules: frozenset[str]
    edition: str = "math-2"
    policy: PackagePolicy | None = None





_GALLINA = {
    "Nat": "Corelib.Init.Datatypes.nat", "bool": "Corelib.Init.Datatypes.bool",
    "char": "holdfast_char",
    "Unit": "Corelib.Init.Datatypes.unit", "Prop": "Prop",
    "char_eq": "holdfast_char_eq", "char_ne": "holdfast_char_ne",
    "char_lt": "holdfast_char_lt", "char_le": "holdfast_char_le",
    "char_gt": "holdfast_char_gt", "char_ge": "holdfast_char_ge",
    "char_to_nat": "holdfast_char_to_nat", "char_to_u32": "holdfast_char_to_u32",
    "char_from_u8": "holdfast_char_from_u8",
    "char_try_from_u32": "holdfast_char_try_from_u32",
    "char_try_from_Nat": "holdfast_char_try_from_Nat",
    "eq_unit": "holdfast_eq_unit", "ne_unit": "holdfast_ne_unit",
    "u8": "(holdfast_int (0 : Corelib.Init.Datatypes.nat))",
    "u16": "(holdfast_int (1 : Corelib.Init.Datatypes.nat))",
    "u32": "(holdfast_int (2 : Corelib.Init.Datatypes.nat))",
    "u64": "(holdfast_int (3 : Corelib.Init.Datatypes.nat))",
    "usize": "(holdfast_int (4 : Corelib.Init.Datatypes.nat))",
    "i8": "(holdfast_int (5 : Corelib.Init.Datatypes.nat))",
    "i16": "(holdfast_int (6 : Corelib.Init.Datatypes.nat))",
    "i32": "(holdfast_int (7 : Corelib.Init.Datatypes.nat))",
    "i64": "(holdfast_int (8 : Corelib.Init.Datatypes.nat))",
    "holdfast_ArithmeticError": "holdfast_ArithmeticError",
    "holdfast_ArithmeticError_Overflow": "holdfast_ArithmeticError_Overflow",
    "holdfast_ArithmeticError_ZeroDivisor": "holdfast_ArithmeticError_ZeroDivisor",
    "holdfast_ArithmeticError_InvalidShift": "holdfast_ArithmeticError_InvalidShift",
    "holdfast_ConversionError": "holdfast_ConversionError",
    "holdfast_ConversionError_OutOfRange": "holdfast_ConversionError_OutOfRange",
    "holdfast_Result": "holdfast_Result",
    "holdfast_Result_Ok": "holdfast_Result_Ok",
    "holdfast_Result_Err": "holdfast_Result_Err",
    "Succ": "Corelib.Init.Datatypes.S", "Eq": "Corelib.Init.Logic.eq",
    "Refl": "Corelib.Init.Logic.eq_refl", "Symm": "Corelib.Init.Logic.eq_sym",
    "Trans": "Corelib.Init.Logic.eq_trans", "Congr": "holdfast_Congr",
    "ExInd": "Corelib.Init.Logic.ex_ind",
    "AndLeft": "Corelib.Init.Logic.proj1", "AndRight": "Corelib.Init.Logic.proj2",
    "Fst": "Corelib.Init.Datatypes.fst", "Snd": "Corelib.Init.Datatypes.snd",
    "Vec": "holdfast_Vec", "VNil": "holdfast_VNil", "VCons": "holdfast_VCons", "ByteLength": "holdfast_ByteLength",
    "Vec_At_Nat": "holdfast_Vec_At_Nat", "Vec_Update": "holdfast_Vec_Update",
    "TextBuilder": "holdfast_TextBuilder", "TextBuilderVal": "holdfast_text_builder",
    "EmptyBuilder": "holdfast_EmptyBuilder", "FormatStep": "holdfast_FormatStep",
    "Fits": "holdfast_Fits", "Written": "holdfast_Written",
    "Fin": "holdfast_Fin", "FZero": "holdfast_FZero", "FSucc": "holdfast_FSucc", "At": "holdfast_At",
    "FiniteOffset": "holdfast_finite_offset",
    "Span": "holdfast_Span",
    "Span_Base": "holdfast_Span_Base",
    "Span_Length": "holdfast_Span_Length",
    "Span_Tag": "holdfast_Span_Tag",
    "Span_PermRead": "holdfast_Span_PermRead",
    "Span_PermWrite": "holdfast_Span_PermWrite",
    "Span_CanRead": "holdfast_Span_CanRead",
    "Span_CanWrite": "holdfast_Span_CanWrite",
    "Span_AllocZeroed": "holdfast_Span_AllocZeroed",
    "Span_ReadOnly": "holdfast_Span_ReadOnly",
    "Span_Invalidate": "holdfast_Span_Invalidate",
    "Span_Disjoint": "holdfast_Span_Disjoint",
    "Span_StablePairs": "HoldFastPairs.stable",
    "pairs_stability": "HoldFastPairs.stability",
    "pairs_sortedness": "HoldFastPairs.sortedness",
    "Span_Read": "holdfast_Span_Read",
    "Span_Write": "holdfast_Span_Write",
    "Span_Fill": "holdfast_Span_Fill",
    "Span_Slice": "holdfast_Span_Slice",
    "Span_CopyPrefix": "holdfast_Span_CopyPrefix",
    "Span_Restore": "holdfast_Span_Restore",
    "Span_ReplaceStore": "holdfast_Span_ReplaceStore",
    "nat_to_usize": "holdfast_nat_to_usize",
    "nat_hex_bytes": "holdfast_nat_hex_bytes", "ValidUtf8": "holdfast_ValidUtf8",
    "WrittenBytes": "holdfast_WrittenBytes",
    "Seq": "holdfast_Seq",
    "Seq_Empty": "holdfast_Seq_Empty",
    "Seq_Cons": "holdfast_Seq_Cons",
    "Seq_Singleton": "holdfast_Seq_Singleton",
    "Seq_Count": "holdfast_Seq_Count",
    "Seq_At": "holdfast_Seq_At",
    "Seq_Update": "holdfast_Seq_Update",
    "Seq_Append": "holdfast_Seq_Append",
    "Seq_Take": "holdfast_Seq_Take",
    "Seq_Skip": "holdfast_Seq_Skip",
    "Seq_Slice": "holdfast_Seq_Slice",
    "Seq_All": "holdfast_Seq_All",
    "Seq_Any": "holdfast_Seq_Any",
    "Seq_Eq": "holdfast_Seq_Eq",
    "Vec_Model": "holdfast_Vec_Model",
    "Span_Model": "holdfast_Span_Model",
    "Slots": "holdfast_Slots",
    "Slots_Mk": "holdfast_Slots_Mk",
    "Slots_Base": "holdfast_Slots_Base",
    "Slots_Capacity": "holdfast_Slots_Capacity",
    "Slots_LiveCount": "holdfast_Slots_LiveCount",
    "Slots_Tag": "holdfast_Slots_Tag",
    "Slots_PermRead": "holdfast_Slots_PermRead",
    "Slots_PermWrite": "holdfast_Slots_PermWrite",
    "Slots_CanRead": "holdfast_Slots_CanRead",
    "Slots_CanWrite": "holdfast_Slots_CanWrite",
    "Slots_RepModel": "holdfast_Slots_RepModel",
    "Slots_Model": "holdfast_Slots_Model",
    "Slots_AllocVacant": "holdfast_Slots_AllocVacant",
    "Slots_Write": "holdfast_Slots_Write",
    "Slots_Read": "holdfast_Slots_Read",
    "Slots_LivePrefix": "holdfast_Slots_LivePrefix",
    "Slots_VacantRange": "holdfast_Slots_VacantRange",
    "Slots_Disjoint": "holdfast_Slots_Disjoint",
    "Slots_RepEqual": "holdfast_Slots_RepEqual",
    "Slots_CopyRepresentation": "holdfast_Slots_CopyRepresentation",
    "Slots_TransferSource": "holdfast_Slots_TransferSource",
    "Slots_TransferDest": "holdfast_Slots_TransferDest",
    "Slots_TransferType": "holdfast_Slots_TransferType",
    "PrefixModel": "holdfast_PrefixModel",
    "NatFold": "holdfast_NatFold",
    "search_bound": "HoldFastSearch.bound",
    "search_bytes": "HoldFastSearch.bytes",
    "search_prefix": "HoldFastSearch.prefix",
    "search_suffix": "HoldFastSearch.suffix",
    "+": "Corelib.Init.Nat.add", "*": "Corelib.Init.Nat.mul", "-": "Corelib.Init.Nat.sub",
    "Nat.SaturatingSub": "Corelib.Init.Nat.sub",
    "/": "Corelib.Init.Nat.div", "%": "Corelib.Init.Nat.modulo",
    "<=": "Corelib.Init.Nat.leb", "<": "Corelib.Init.Nat.ltb", ">=": "holdfast_ge", ">": "holdfast_gt",
    "eq_nat": "Corelib.Init.Nat.eqb", "ne_nat": "holdfast_ne_nat",
    "eq_bool": "holdfast_eq_bool", "ne_bool": "holdfast_ne_bool",
    "&&": "holdfast_and", "||": "holdfast_or", "!": "holdfast_not", "==>": "holdfast_implies", "<==>": "holdfast_eq_bool",
    "holdfast_false_elim": "holdfast_false_elim",
    "holdfast_false_true_elim": "holdfast_false_true_elim",
    "holdfast_and_intro": "holdfast_and_intro",
    "holdfast_Slots_vacant_after_copy": "holdfast_Slots_vacant_after_copy",
    "holdfast_Slots_vacant_after_move": "holdfast_Slots_vacant_after_move",
    "holdfast_Slots_vacant_shrink": "holdfast_Slots_vacant_shrink",
    "holdfast_Seq_take_idempotent": "holdfast_Seq_take_idempotent",
    "holdfast_Slots_live_after_copy": "holdfast_Slots_live_after_copy",
    "holdfast_and_left": "holdfast_and_left",
    "holdfast_and_right": "holdfast_and_right",
    "holdfast_or_false_l": "holdfast_or_false_l",
    "holdfast_or_false_r": "holdfast_or_false_r",
    "holdfast_eq_bool_refl": "holdfast_eq_bool_refl",
    "holdfast_eq_bool_of_eq": "holdfast_eq_bool_of_eq",
    "holdfast_eq_bool_true": "holdfast_eq_bool_true",
    "holdfast_int_eq_refl": "holdfast_int_eq_refl",
    "holdfast_int_eq_of_eq": "holdfast_int_eq_of_eq",
    "holdfast_int_eq_true": "holdfast_int_eq_true",
    "holdfast_int_le_of_gt_false": "holdfast_int_le_of_gt_false",
    "holdfast_Span_Store": "holdfast_Span_Store",
    "holdfast_bs_empty": "holdfast_bs_empty",
    "holdfast_bs_slice": "holdfast_bs_slice",
    "holdfast_bs_fill": "holdfast_bs_fill",
    "holdfast_bs_write": "holdfast_bs_write",
    "holdfast_bs_copy": "holdfast_bs_copy",
    "holdfast_store_lookup": "holdfast_store_lookup",
    "holdfast_store_slice_offset": "holdfast_store_slice_offset",
    "holdfast_bs_shift": "holdfast_bs_shift",
    "holdfast_Span_Read_write_same": "holdfast_Span_Read_write_same",
    "holdfast_Span_Read_write_other_ne": "holdfast_Span_Read_write_other_ne",
    "holdfast_store_read_aligned_copy": "holdfast_store_read_aligned_copy",
    "holdfast_store_fill_byte": "holdfast_store_fill_byte",
    "holdfast_usize_zero_le": "holdfast_usize_zero_le",
    "holdfast_extent_bound": "holdfast_extent_bound",
    "holdfast_usize_lt_succ": "holdfast_usize_lt_succ",
    "holdfast_range_transport": "Corelib.Init.Logic.eq_ind",
    "holdfast_store_lookup_write_ge": "holdfast_store_lookup_write_ge",
    "holdfast_usize_le_refl": "holdfast_usize_le_refl",
    "holdfast_store_lookup_fill_ge": "holdfast_store_lookup_fill_ge",
    "holdfast_store_lookup_copy_ge": "holdfast_store_lookup_copy_ge",
    "holdfast_nat_add_assoc": "holdfast_nat_add_assoc",
    "holdfast_nat_leb_trans": "holdfast_nat_leb_trans",
    "holdfast_nat_leb_succ_self": "holdfast_nat_leb_succ_self",
    "holdfast_nat_leb_of_ltb_false": "holdfast_nat_leb_of_ltb_false",
    "holdfast_nat_ltb_of_leb_false": "holdfast_nat_ltb_of_leb_false",
    "holdfast_nat_leb_add_right": "holdfast_nat_leb_add_right",
    "holdfast_nat_leb_add_left": "holdfast_nat_leb_add_left",
    "holdfast_nat_ltb_add_right": "holdfast_nat_ltb_add_right",
    "holdfast_nat_ltb_add_left": "holdfast_nat_ltb_add_left",
    "holdfast_nat_leb_cancel_right": "holdfast_nat_leb_cancel_right",
    "holdfast_nat_leb_cancel_left": "holdfast_nat_leb_cancel_left",
    "holdfast_nat_ltb_cancel_right": "holdfast_nat_ltb_cancel_right",
    "holdfast_nat_ltb_cancel_left": "holdfast_nat_ltb_cancel_left",
    "holdfast_nat_leb_refl": "holdfast_nat_leb_refl",
    "holdfast_nat_ltb_irrefl": "holdfast_nat_ltb_irrefl",
    "holdfast_nat_leb_succ_of_ltb": "holdfast_nat_leb_succ_of_ltb",
    "holdfast_nat_ltb_of_leb_add1": "holdfast_nat_ltb_of_leb_add1",
    "holdfast_nat_ltb_of_leb_add_succ": "holdfast_nat_ltb_of_leb_add_succ",
    "holdfast_nat_leb_add1_of_succ": "holdfast_nat_leb_add1_of_succ",
    "holdfast_nat_leb_add_comm_left": "holdfast_nat_leb_add_comm_left",
    "holdfast_nat_leb_add_succ_of_ltb": "holdfast_nat_leb_add_succ_of_ltb",
    "holdfast_nat_leb_shift_trans": "holdfast_nat_leb_shift_trans",
    "holdfast_nat_leb_shift_cancel_r": "holdfast_nat_leb_shift_cancel_r",
    "holdfast_nat_leb_shift_cancel_l": "holdfast_nat_leb_shift_cancel_l",
    "holdfast_nat_leb_cancel_shift_r": "holdfast_nat_leb_cancel_shift_r",
    "holdfast_nat_leb_cancel_shift_l": "holdfast_nat_leb_cancel_shift_l",
    "holdfast_nat_leb_neg_trans": "holdfast_nat_leb_neg_trans",
    "holdfast_nat_leb_weaken_l": "holdfast_nat_leb_weaken_l",
    "holdfast_nat_leb_weaken_r": "holdfast_nat_leb_weaken_r",
    "holdfast_nat_leb_weaken_neg": "holdfast_nat_leb_weaken_neg",
    "holdfast_nat_leb_of_eqb": "holdfast_nat_leb_of_eqb",
    "holdfast_nat_eq_of_eqb": "holdfast_nat_eq_of_eqb",
    "holdfast_nat_leb_of_eq": "holdfast_nat_leb_of_eq",
    "holdfast_nat_leb_add_right_mono": "holdfast_nat_leb_add_right_mono",
    "holdfast_nat_leb_offset_cancel": "holdfast_nat_leb_offset_cancel",
    "holdfast_nat_leb_contra": "holdfast_nat_leb_contra",
    "holdfast_nat_leb_add_contra": "holdfast_nat_leb_add_contra",
    "holdfast_nat_leb_add_contra_aux": "holdfast_nat_leb_add_contra_aux",
    "holdfast_nat_leb_antisym": "holdfast_nat_leb_antisym",
    "holdfast_nat_leb_of_ltb": "HoldFastAffine.leb_of_ltb",
    "holdfast_nat_positive": "HoldFastAffine.positive",
    "holdfast_nat_ne_of_ltb": "HoldFastAffine.ne_of_ltb",
    "holdfast_nat_div_mod": "HoldFastAffine.div_mod",
    "holdfast_nat_mod_bound": "HoldFastAffine.mod_bound",
    "holdfast_nat_mod_balance": "HoldFastAffine.mod_balance",
    "holdfast_nat_mod_add": "HoldFastAffine.mod_add",
    "holdfast_nat_mod_mul": "HoldFastAffine.mod_mul",
    "holdfast_nat_mod_mod": "HoldFastAffine.mod_mod",
    "holdfast_nat_mod_nested": "HoldFastAffine.mod_nested",
    "holdfast_nat_mod_lift": "HoldFastAffine.mod_lift",
    "holdfast_nat_mod_small": "HoldFastAffine.mod_small",
    "holdfast_nat_div_bound": "HoldFastAffine.div_bound",
    "holdfast_nat_sub_bound": "HoldFastAffine.sub_bound",
    "holdfast_nat_sub_add": "HoldFastAffine.sub_add",
    "holdfast_nat_sub_zero": "HoldFastAffine.sub_zero",
    "holdfast_nat_zero_leb": "holdfast_nat_zero_leb",
    "holdfast_nat_leb_add0_r": "holdfast_nat_leb_add0_r",
    "holdfast_nat_leb_drop0_r": "holdfast_nat_leb_drop0_r",
    "holdfast_nat_leb_r_add0": "holdfast_nat_leb_r_add0",
    "holdfast_nat_leb_r_drop0": "holdfast_nat_leb_r_drop0",
    "holdfast_nat_leb_r_add1_of_succ": "holdfast_nat_leb_r_add1_of_succ",
    "holdfast_nat_leb_r_succ_of_add1": "holdfast_nat_leb_r_succ_of_add1",
    "holdfast_nat_leb_l_succ_of_add1": "holdfast_nat_leb_l_succ_of_add1",
    "holdfast_nat_leb_add_comm_right": "holdfast_nat_leb_add_comm_right",
    "holdfast_nat_leb_add_comm_goal_left": "holdfast_nat_leb_add_comm_goal_left",
    "holdfast_nat_leb_add_comm_goal_right": "holdfast_nat_leb_add_comm_goal_right",
    "holdfast_int_le_refl": "holdfast_int_le_refl",
    "holdfast_int_le_trans": "holdfast_int_le_trans",
    "holdfast_int_lt_le_trans": "holdfast_int_lt_le_trans",
    "holdfast_int_le_lt_trans": "holdfast_int_le_lt_trans",
    "holdfast_int_lt_trans": "holdfast_int_lt_trans",
    "holdfast_int_lt_imp_le": "holdfast_int_lt_imp_le",
    "holdfast_int_le_of_lt_false": "holdfast_int_le_of_lt_false",
    "holdfast_int_lt_of_le_false": "holdfast_int_lt_of_le_false",
    "holdfast_int_eq_imp_le": "holdfast_int_eq_imp_le",
    "holdfast_int_eq_imp_le_sym": "holdfast_int_eq_imp_le_sym",
    "holdfast_int_lt_le_contra": "holdfast_int_lt_le_contra",
    "holdfast_int_min": "holdfast_int_min",
    "holdfast_int_max": "holdfast_int_max",
    "holdfast_int_min_le": "holdfast_int_min_le",
    "holdfast_int_le_max": "holdfast_int_le_max",
    "holdfast_int_le_antisym": "holdfast_int_le_antisym",
    "holdfast_int_from_le_mono": "holdfast_int_from_le_mono",
    "holdfast_int_from_lt_mono": "holdfast_int_from_lt_mono",
    "holdfast_int_from_le_max": "holdfast_int_from_le_max",
    "holdfast_gt_add_pos": "holdfast_gt_add_pos",
    "holdfast_int_add_assoc": "holdfast_int_add_assoc",
    "holdfast_int_ne_false": "holdfast_int_ne_false",
    "holdfast_npe_const": "holdfast_npe_const",
    "holdfast_npe_var": "holdfast_npe_var",
    "holdfast_npe_add": "holdfast_npe_add",
    "holdfast_npe_mul": "holdfast_npe_mul",
    "holdfast_npoly_sound": "holdfast_npoly_sound",
    "holdfast_affine_add": "holdfast_affine_add",
    "holdfast_affine_scale": "holdfast_affine_scale",
    "holdfast_affine_contra": "holdfast_affine_contra",
    "holdfast_affine_div_cut": "holdfast_affine_div_cut",
    "holdfast_affine_leb_refute": "holdfast_affine_leb_refute",
    "holdfast_affine_ltb_refute": "holdfast_affine_ltb_refute",
    "holdfast_not_involutive": "holdfast_not_involutive",
    "holdfast_not_true_to_false": "holdfast_not_true_to_false",
    "holdfast_not_false_to_true": "holdfast_not_false_to_true",
    "holdfast_not_intro": "holdfast_not_intro",
    "holdfast_bool_contra": "holdfast_bool_contra",
    "holdfast_or_intro_l": "holdfast_or_intro_l",
    "holdfast_or_intro_r": "holdfast_or_intro_r",
    "holdfast_or_elim_l": "holdfast_or_elim_l",
    "holdfast_or_elim_r": "holdfast_or_elim_r",
    "holdfast_and_false_elim_l": "holdfast_and_false_elim_l",
    "holdfast_and_false_elim_r": "holdfast_and_false_elim_r",
    "holdfast_implies_mp": "holdfast_implies_mp",
    "holdfast_implies_mt": "holdfast_implies_mt",
    "holdfast_implies_of_false": "holdfast_implies_of_false",
    "holdfast_implies_of_true": "holdfast_implies_of_true",
    "holdfast_implies_false_l": "holdfast_implies_false_l",
    "holdfast_implies_false_r": "holdfast_implies_false_r",
    "holdfast_implies_of_pi": "holdfast_implies_of_pi",
    "holdfast_ne_nat_false": "holdfast_ne_nat_false",
    "holdfast_ne_bool_false": "holdfast_ne_bool_false",
    "holdfast_nat_eqb_of_eq": "holdfast_nat_eqb_of_eq",
    "holdfast_nat_eq_contra": "holdfast_nat_eq_contra",
    "holdfast_int_eq_contra": "holdfast_int_eq_contra",
    "holdfast_and_comm": "holdfast_and_comm",
    "holdfast_or_comm": "holdfast_or_comm",
    "holdfast_eq_bool_comm": "holdfast_eq_bool_comm",
    "holdfast_ne_bool_comm": "holdfast_ne_bool_comm",
    "holdfast_and_idem": "holdfast_and_idem",
    "holdfast_or_idem": "holdfast_or_idem",
    "holdfast_bool_and_true_r": "holdfast_bool_and_true_r",
    "holdfast_bool_and_false_r": "holdfast_bool_and_false_r",
    "holdfast_bool_or_false_r": "holdfast_bool_or_false_r",
    "holdfast_bool_or_true_r": "holdfast_bool_or_true_r",
    "holdfast_bool_and_not_r": "holdfast_bool_and_not_r",
    "holdfast_bool_or_not_r": "holdfast_bool_or_not_r",
    "holdfast_eq_nat_comm": "holdfast_eq_nat_comm",
    "holdfast_ne_nat_comm": "holdfast_ne_nat_comm",
    "holdfast_int_not_involutive": "holdfast_int_not_involutive",
    "holdfast_int_and_comm": "holdfast_int_and_comm",
    "holdfast_int_or_comm": "holdfast_int_or_comm",
    "holdfast_int_xor_comm": "holdfast_int_xor_comm",
    "holdfast_int_add_comm": "holdfast_int_add_comm",
    "holdfast_int_eq_comm": "holdfast_int_eq_comm",
    "holdfast_int_ne_comm": "holdfast_int_ne_comm",
    "holdfast_int_and_idem": "holdfast_int_and_idem",
    "holdfast_int_or_idem": "holdfast_int_or_idem",
    "holdfast_int_and_assoc": "holdfast_int_and_assoc",
    "holdfast_int_or_assoc": "holdfast_int_or_assoc",
    "holdfast_int_xor_assoc": "holdfast_int_xor_assoc",
    "holdfast_int_add_zero_r": "holdfast_int_add_zero_r",
    "holdfast_int_add_zero_l": "holdfast_int_add_zero_l",
    "holdfast_int_xor_self": "holdfast_int_xor_self",
    "holdfast_int_xor_zero_r": "holdfast_int_xor_zero_r",
    "holdfast_int_xor_zero_l": "holdfast_int_xor_zero_l",
    "holdfast_int_and_zero_r": "holdfast_int_and_zero_r",
    "holdfast_int_and_zero_l": "holdfast_int_and_zero_l",
    "holdfast_int_or_zero_r": "holdfast_int_or_zero_r",
    "holdfast_int_or_zero_l": "holdfast_int_or_zero_l",
    **{
        f"int_{op}_{spec.name}": f"(holdfast_int_{op} ({spec.tag} : Corelib.Init.Datatypes.nat))"
        for spec in _INT_SPECS.values()
        for op in (
            "add", "sub", "mul", "div", "rem", "neg",
            "and", "or", "xor", "not",
            "shl", "shr", "eq", "ne", "lt", "le", "gt", "ge",
            "wrap_add", "wrap_sub", "wrap_mul", "wrap_neg", "wrap_shl",
            "sat_add", "sat_sub", "sat_mul", "sat_neg",
            "chk_add", "chk_sub", "chk_mul", "chk_div",
            "chk_rem", "chk_neg", "chk_shl", "chk_shr",
            "to_nat", "try_from_Nat", "hex_bytes",
        )
    },
    **{
        f"int_decimal_bytes_{name}": f"(holdfast_int_decimal_bytes ({_INT_SPECS[name].tag} : Corelib.Init.Datatypes.nat))"
        for name in _SYMBOLIC_DECIMAL
    },
    **{
        f"int_binary_bytes_{name}": f"(holdfast_int_binary_bytes ({_INT_SPECS[name].tag} : Corelib.Init.Datatypes.nat))"
        for name in _SYMBOLIC_BINARY
    },
    **{
        f"int_from_{src.name}_{dst.name}": (
            f"(holdfast_int_from ({src.tag} : Corelib.Init.Datatypes.nat) ({dst.tag} : Corelib.Init.Datatypes.nat))"
        )
        for src in _INT_SPECS.values()
        for dst in _INT_SPECS.values()
    },
    **{
        f"int_try_from_{src.name}_{dst.name}": (
            f"(holdfast_int_try_from ({src.tag} : Corelib.Init.Datatypes.nat) ({dst.tag} : Corelib.Init.Datatypes.nat))"
        )
        for src in _INT_SPECS.values()
        for dst in _INT_SPECS.values()
    },
}

_PRELUDE = """From Corelib Require Import Init.Datatypes Init.Nat Init.Logic Init.Specif Init.Peano.

Universe holdfast_u0 holdfast_u1 holdfast_u2 holdfast_u3 holdfast_u4 holdfast_u5 holdfast_u6 holdfast_u7 holdfast_u8 holdfast_u9.
Constraint holdfast_u0 < holdfast_u1.
Constraint holdfast_u1 < holdfast_u2.
Constraint holdfast_u2 < holdfast_u3.
Constraint holdfast_u3 < holdfast_u4.
Constraint holdfast_u4 < holdfast_u5.
Constraint holdfast_u5 < holdfast_u6.
Constraint holdfast_u6 < holdfast_u7.
Constraint holdfast_u7 < holdfast_u8.
Constraint holdfast_u8 < holdfast_u9.

Definition holdfast_not (a : bool) : bool := if a then false else true.
Definition holdfast_and (a b : bool) : bool := if a then b else false.
Definition holdfast_or (a b : bool) : bool := if a then true else b.
Definition holdfast_implies (a b : bool) : bool := if a then b else true.
Definition holdfast_eq_bool (a b : bool) : bool := if a then b else holdfast_not b.
Definition holdfast_ne_bool (a b : bool) : bool := holdfast_not (holdfast_eq_bool a b).
Definition holdfast_eq_unit (_ _ : unit) : bool := true.
Definition holdfast_ne_unit (_ _ : unit) : bool := false.
Definition holdfast_ne_nat (a b : nat) : bool := holdfast_not (Corelib.Init.Nat.eqb a b).
Definition holdfast_ge (a b : nat) : bool := Corelib.Init.Nat.leb b a.
Definition holdfast_gt (a b : nat) : bool := Corelib.Init.Nat.ltb b a.

Inductive holdfast_bits : Type@{holdfast_u0} :=
| holdfast_bnil : holdfast_bits
| holdfast_bcons : bool -> holdfast_bits -> holdfast_bits.

Abbreviation holdfast_0 x := (holdfast_bcons Corelib.Init.Datatypes.false x) (only parsing).
Abbreviation holdfast_1 x := (holdfast_bcons Corelib.Init.Datatypes.true x) (only parsing).
Abbreviation holdfast_x0 x := (holdfast_0 (holdfast_0 (holdfast_0 (holdfast_0 x)))) (only parsing).
Abbreviation holdfast_x1 x := (holdfast_0 (holdfast_0 (holdfast_0 (holdfast_1 x)))) (only parsing).
Abbreviation holdfast_x2 x := (holdfast_0 (holdfast_0 (holdfast_1 (holdfast_0 x)))) (only parsing).
Abbreviation holdfast_x3 x := (holdfast_0 (holdfast_0 (holdfast_1 (holdfast_1 x)))) (only parsing).
Abbreviation holdfast_x4 x := (holdfast_0 (holdfast_1 (holdfast_0 (holdfast_0 x)))) (only parsing).
Abbreviation holdfast_x5 x := (holdfast_0 (holdfast_1 (holdfast_0 (holdfast_1 x)))) (only parsing).
Abbreviation holdfast_x6 x := (holdfast_0 (holdfast_1 (holdfast_1 (holdfast_0 x)))) (only parsing).
Abbreviation holdfast_x7 x := (holdfast_0 (holdfast_1 (holdfast_1 (holdfast_1 x)))) (only parsing).
Abbreviation holdfast_x8 x := (holdfast_1 (holdfast_0 (holdfast_0 (holdfast_0 x)))) (only parsing).
Abbreviation holdfast_x9 x := (holdfast_1 (holdfast_0 (holdfast_0 (holdfast_1 x)))) (only parsing).
Abbreviation holdfast_xa x := (holdfast_1 (holdfast_0 (holdfast_1 (holdfast_0 x)))) (only parsing).
Abbreviation holdfast_xb x := (holdfast_1 (holdfast_0 (holdfast_1 (holdfast_1 x)))) (only parsing).
Abbreviation holdfast_xc x := (holdfast_1 (holdfast_1 (holdfast_0 (holdfast_0 x)))) (only parsing).
Abbreviation holdfast_xd x := (holdfast_1 (holdfast_1 (holdfast_0 (holdfast_1 x)))) (only parsing).
Abbreviation holdfast_xe x := (holdfast_1 (holdfast_1 (holdfast_1 (holdfast_0 x)))) (only parsing).
Abbreviation holdfast_xf x := (holdfast_1 (holdfast_1 (holdfast_1 (holdfast_1 x)))) (only parsing).

Fixpoint holdfast_bits_eqb (a b : holdfast_bits) : bool :=
  match a, b with
  | holdfast_bnil, holdfast_bnil => true
  | holdfast_bcons x xs, holdfast_bcons y ys => holdfast_and (holdfast_eq_bool x y) (holdfast_bits_eqb xs ys)
  | _, _ => false
  end.

Definition holdfast_xorb (a b : bool) : bool := if a then holdfast_not b else b.

Fixpoint holdfast_bits_xor (a b : holdfast_bits) : holdfast_bits :=
  match a, b with
  | holdfast_bcons x xs, holdfast_bcons y ys => holdfast_bcons (holdfast_xorb x y) (holdfast_bits_xor xs ys)
  | _, _ => holdfast_bnil
  end.

Fixpoint holdfast_bits_and (a b : holdfast_bits) : holdfast_bits :=
  match a, b with
  | holdfast_bcons x xs, holdfast_bcons y ys => holdfast_bcons (holdfast_and x y) (holdfast_bits_and xs ys)
  | _, _ => holdfast_bnil
  end.

Fixpoint holdfast_bits_or (a b : holdfast_bits) : holdfast_bits :=
  match a, b with
  | holdfast_bcons x xs, holdfast_bcons y ys => holdfast_bcons (holdfast_or x y) (holdfast_bits_or xs ys)
  | _, _ => holdfast_bnil
  end.

Fixpoint holdfast_bits_not (a : holdfast_bits) : holdfast_bits :=
  match a with
  | holdfast_bcons x xs => holdfast_bcons (holdfast_not x) (holdfast_bits_not xs)
  | holdfast_bnil => holdfast_bnil
  end.

Fixpoint holdfast_bits_ult (a b : holdfast_bits) : bool :=
  match a, b with
  | _, holdfast_bnil => false
  | holdfast_bnil, holdfast_bcons _ _ => true
  | holdfast_bcons x xs, holdfast_bcons y ys =>
      if holdfast_eq_bool x y then holdfast_bits_ult xs ys else y
  end.

Fixpoint holdfast_bits_ule (a b : holdfast_bits) : bool :=
  match a, b with
  | holdfast_bnil, _ => true
  | holdfast_bcons _ _, holdfast_bnil => false
  | holdfast_bcons x xs, holdfast_bcons y ys =>
      if holdfast_eq_bool x y then holdfast_bits_ule xs ys else y
  end.

Fixpoint holdfast_bits_rev_acc (a acc : holdfast_bits) : holdfast_bits :=
  match a with
  | holdfast_bnil => acc
  | holdfast_bcons x xs => holdfast_bits_rev_acc xs (holdfast_bcons x acc)
  end.

Definition holdfast_bits_rev (a : holdfast_bits) : holdfast_bits :=
  holdfast_bits_rev_acc a holdfast_bnil.

Fixpoint holdfast_bits_add_lsb (a b : holdfast_bits) (carry : bool) : holdfast_bits :=
  match a, b with
  | holdfast_bcons x xs, holdfast_bcons y ys =>
      let sum := holdfast_xorb (holdfast_xorb x y) carry in
      let next_carry := holdfast_or (holdfast_and x y) (holdfast_and (holdfast_xorb x y) carry) in
      holdfast_bcons sum (holdfast_bits_add_lsb xs ys next_carry)
  | _, _ => holdfast_bnil
  end.

Definition holdfast_bits_add (a b : holdfast_bits) : holdfast_bits :=
  holdfast_bits_rev (holdfast_bits_add_lsb (holdfast_bits_rev a) (holdfast_bits_rev b) false).

Fixpoint holdfast_bits_sub_lsb (a b : holdfast_bits) (borrow : bool) : holdfast_bits :=
  match a, b with
  | holdfast_bcons x xs, holdfast_bcons y ys =>
      let diff := holdfast_xorb (holdfast_xorb x y) borrow in
      let next_borrow := holdfast_or (holdfast_and (holdfast_not x) y) (holdfast_and (holdfast_not (holdfast_xorb x y)) borrow) in
      holdfast_bcons diff (holdfast_bits_sub_lsb xs ys next_borrow)
  | _, _ => holdfast_bnil
  end.

Definition holdfast_bits_sub (a b : holdfast_bits) : holdfast_bits :=
  holdfast_bits_rev (holdfast_bits_sub_lsb (holdfast_bits_rev a) (holdfast_bits_rev b) false).

Definition holdfast_tag_bits (tag : nat) : nat :=
  match tag with
  | O => 8
  | S O => 16
  | S (S O) => 32
  | S (S (S O)) => 64
  | S (S (S (S O))) => @USIZE_BITS@
  | S (S (S (S (S O)))) => 8
  | S (S (S (S (S (S O))))) => 16
  | S (S (S (S (S (S (S O)))))) => 32
  | _ => 64
  end.

Inductive holdfast_word : nat -> Type@{holdfast_u0} :=
| holdfast_wnil : holdfast_word O
| holdfast_wcons : forall n, bool -> holdfast_word n -> holdfast_word (S n).

Fixpoint holdfast_word_bits {n : nat} (w : holdfast_word n) : holdfast_bits :=
  match w with
  | holdfast_wnil => holdfast_bnil
  | holdfast_wcons _ b tail => holdfast_bcons b (holdfast_word_bits tail)
  end.

Fixpoint holdfast_bits_word (n : nat) (bs : holdfast_bits) : holdfast_word n :=
  match n with
  | O => holdfast_wnil
  | S k => match bs with
           | holdfast_bnil => holdfast_wcons k false (holdfast_bits_word k holdfast_bnil)
           | holdfast_bcons b tail => holdfast_wcons k b (holdfast_bits_word k tail)
           end
  end.

Inductive holdfast_int (tag : nat) : Type@{holdfast_u0} :=
| holdfast_word_int : holdfast_word (holdfast_tag_bits tag) -> holdfast_int tag.

Definition holdfast_mk_int (tag : nat) (bs : holdfast_bits) : holdfast_int tag :=
  holdfast_word_int tag (holdfast_bits_word (holdfast_tag_bits tag) bs).
Definition holdfast_int_bits (tag : nat) (x : holdfast_int tag) : holdfast_bits :=
  match x with holdfast_word_int _ w => holdfast_word_bits w end.

Lemma holdfast_word_roundtrip : forall n (w : holdfast_word n),
  holdfast_bits_word n (holdfast_word_bits w) = w.
Proof. intros n w; induction w; simpl; congruence. Qed.

Definition holdfast_tag_signed (tag : nat) : bool :=
  Corelib.Init.Nat.leb 5 tag.

Fixpoint holdfast_bits_len (a : holdfast_bits) : nat :=
  match a with
  | holdfast_bnil => O
  | holdfast_bcons _ xs => S (holdfast_bits_len xs)
  end.

Fixpoint holdfast_bits_pad (n : nat) (fill : bool) (a : holdfast_bits) : holdfast_bits :=
  match n with
  | O => a
  | S k => holdfast_bcons fill (holdfast_bits_pad k fill a)
  end.

Definition holdfast_bits_head (a : holdfast_bits) : bool :=
  match a with
  | holdfast_bcons x _ => x
  | holdfast_bnil => false
  end.

Definition holdfast_bits_tail (a : holdfast_bits) : holdfast_bits :=
  match a with
  | holdfast_bcons _ xs => xs
  | holdfast_bnil => holdfast_bnil
  end.

Fixpoint holdfast_bits_snoc (a : holdfast_bits) (x : bool) : holdfast_bits :=
  match a with
  | holdfast_bnil => holdfast_bcons x holdfast_bnil
  | holdfast_bcons y ys => holdfast_bcons y (holdfast_bits_snoc ys x)
  end.

Fixpoint holdfast_bits_init (a : holdfast_bits) : holdfast_bits :=
  match a with
  | holdfast_bnil => holdfast_bnil
  | holdfast_bcons x xs =>
      match xs with
      | holdfast_bnil => holdfast_bnil
      | holdfast_bcons _ _ => holdfast_bcons x (holdfast_bits_init xs)
      end
  end.

Fixpoint holdfast_bits_fill (a : holdfast_bits) (b : bool) : holdfast_bits :=
  match a with
  | holdfast_bnil => holdfast_bnil
  | holdfast_bcons _ xs => holdfast_bcons b (holdfast_bits_fill xs b)
  end.

Definition holdfast_bits_zero_like (a : holdfast_bits) : holdfast_bits :=
  holdfast_bits_fill a false.

Definition holdfast_bits_is_zero (a : holdfast_bits) : bool :=
  holdfast_bits_eqb a (holdfast_bits_zero_like a).

Definition holdfast_bits_neg (a : holdfast_bits) : holdfast_bits :=
  holdfast_bits_sub (holdfast_bits_zero_like a) a.

Definition holdfast_bits_shl1 (a : holdfast_bits) : holdfast_bits :=
  match a with
  | holdfast_bnil => holdfast_bnil
  | holdfast_bcons _ xs => holdfast_bits_snoc xs false
  end.

Definition holdfast_bits_shr1 (fill : bool) (a : holdfast_bits) : holdfast_bits :=
  match a with
  | holdfast_bnil => holdfast_bnil
  | holdfast_bcons _ _ => holdfast_bcons fill (holdfast_bits_init a)
  end.

Fixpoint holdfast_bits_shl_n (k : nat) (a : holdfast_bits) : holdfast_bits :=
  match k with
  | O => a
  | S j => holdfast_bits_shl_n j (holdfast_bits_shl1 a)
  end.

Fixpoint holdfast_bits_shr_n (k : nat) (fill : bool) (a : holdfast_bits) : holdfast_bits :=
  match k with
  | O => a
  | S j => holdfast_bits_shr_n j fill (holdfast_bits_shr1 fill a)
  end.

Fixpoint holdfast_bits_mul_acc (b a acc : holdfast_bits) : holdfast_bits :=
  match b with
  | holdfast_bnil => acc
  | holdfast_bcons x xs =>
      let shifted := holdfast_bits_shl1 acc in
      holdfast_bits_mul_acc xs a (if x then holdfast_bits_add shifted a else shifted)
  end.

Definition holdfast_bits_mul (a b : holdfast_bits) : holdfast_bits :=
  holdfast_bits_mul_acc b a (holdfast_bits_zero_like a).

Fixpoint holdfast_bits_divmod_acc (n d r qrev : holdfast_bits) : @prod holdfast_bits holdfast_bits :=
  match n with
  | holdfast_bnil => @pair holdfast_bits holdfast_bits (holdfast_bits_rev qrev) r
  | holdfast_bcons x xs =>
      let shifted := holdfast_bits_snoc (holdfast_bits_tail r) x in
      if holdfast_bits_ule d shifted
      then holdfast_bits_divmod_acc xs d (holdfast_bits_sub shifted d) (holdfast_bcons true qrev)
      else holdfast_bits_divmod_acc xs d shifted (holdfast_bcons false qrev)
  end.

Definition holdfast_bits_udivmod (n d : holdfast_bits) : @prod holdfast_bits holdfast_bits :=
  let result :=
    holdfast_bits_divmod_acc n (holdfast_bcons false d) (holdfast_bcons false (holdfast_bits_zero_like n)) holdfast_bnil
  in
  @pair holdfast_bits holdfast_bits
    (@fst holdfast_bits holdfast_bits result) (holdfast_bits_tail (@snd holdfast_bits holdfast_bits result)).

Definition holdfast_bits_extend (signed : bool) (a : holdfast_bits) : holdfast_bits :=
  holdfast_bits_pad (holdfast_bits_len a) (holdfast_and signed (holdfast_bits_head a)) a.

Fixpoint holdfast_bits_take_lsb (n : nat) (fill : bool) (a : holdfast_bits) : holdfast_bits :=
  match n with
  | O => holdfast_bnil
  | S k =>
      match a with
      | holdfast_bnil => holdfast_bcons fill (holdfast_bits_take_lsb k fill holdfast_bnil)
      | holdfast_bcons x xs => holdfast_bcons x (holdfast_bits_take_lsb k fill xs)
      end
  end.

Definition holdfast_bits_resize (n : nat) (fill : bool) (a : holdfast_bits) : holdfast_bits :=
  holdfast_bits_rev (holdfast_bits_take_lsb n fill (holdfast_bits_rev a)).

Definition holdfast_bits_max (signed : bool) (a : holdfast_bits) : holdfast_bits :=
  if signed then holdfast_bcons false (holdfast_bits_fill (holdfast_bits_tail a) true) else holdfast_bits_fill a true.

Definition holdfast_bits_min (signed : bool) (a : holdfast_bits) : holdfast_bits :=
  if signed then holdfast_bcons true (holdfast_bits_zero_like (holdfast_bits_tail a)) else holdfast_bits_zero_like a.

Definition holdfast_bits_add_overflows (signed : bool) (a b sum : holdfast_bits) : bool :=
  if signed
  then holdfast_and (holdfast_eq_bool (holdfast_bits_head a) (holdfast_bits_head b))
                (holdfast_ne_bool (holdfast_bits_head sum) (holdfast_bits_head a))
  else holdfast_bits_ult sum a.

Definition holdfast_bits_sub_overflows (signed : bool) (a b diff : holdfast_bits) : bool :=
  if signed
  then holdfast_and (holdfast_ne_bool (holdfast_bits_head a) (holdfast_bits_head b))
                (holdfast_ne_bool (holdfast_bits_head diff) (holdfast_bits_head a))
  else holdfast_bits_ult a b.

Definition holdfast_bits_mul_overflows (signed : bool) (a b : holdfast_bits) : bool :=
  holdfast_not
    (holdfast_bits_eqb
      (holdfast_bits_extend signed (holdfast_bits_mul a b))
      (holdfast_bits_mul (holdfast_bits_extend signed a) (holdfast_bits_extend signed b))).

Fixpoint holdfast_bits_to_nat_acc (bs : holdfast_bits) (acc : nat) : nat :=
  match bs with
  | holdfast_bnil => acc
  | holdfast_bcons b rest =>
      holdfast_bits_to_nat_acc rest (Corelib.Init.Nat.add (Corelib.Init.Nat.mul 2 acc) (if b then 1 else 0))
  end.

Fixpoint holdfast_nat_to_bits_lsb (w n : nat) : holdfast_bits :=
  match w with
  | O => holdfast_bnil
  | S k => holdfast_bcons (Corelib.Init.Nat.odd n) (holdfast_nat_to_bits_lsb k (Corelib.Init.Nat.div2 n))
  end.

Definition holdfast_nat_to_bits (w n : nat) : holdfast_bits :=
  holdfast_bits_rev (holdfast_nat_to_bits_lsb w n).

Fixpoint holdfast_nat_shr_n (k n : nat) : nat :=
  match k with
  | O => n
  | S j => holdfast_nat_shr_n j (Corelib.Init.Nat.div2 n)
  end.

Definition holdfast_nat_fits (w n : nat) : bool :=
  Corelib.Init.Nat.eqb (holdfast_nat_shr_n w n) O.

Definition holdfast_ArithmeticError : Type@{holdfast_u0} :=
  @sum unit (@sum unit unit).
Definition holdfast_ArithmeticError_Overflow (_ : unit) : holdfast_ArithmeticError :=
  @inl unit (@sum unit unit) tt.
Definition holdfast_ArithmeticError_ZeroDivisor (_ : unit) : holdfast_ArithmeticError :=
  @inr unit (@sum unit unit) (@inl unit unit tt).
Definition holdfast_ArithmeticError_InvalidShift (_ : unit) : holdfast_ArithmeticError :=
  @inr unit (@sum unit unit) (@inr unit unit tt).

Definition holdfast_ConversionError : Type@{holdfast_u0} := unit.
Definition holdfast_ConversionError_OutOfRange (_ : unit) : holdfast_ConversionError := tt.

Definition holdfast_Result (TValue TError : Type@{holdfast_u0}) : Type@{holdfast_u0} :=
  @sum TError TValue.
Definition holdfast_Result_Err (TValue TError : Type@{holdfast_u0}) (e : TError) : holdfast_Result TValue TError :=
  @inl TError TValue e.
Definition holdfast_Result_Ok (TValue TError : Type@{holdfast_u0}) (v : TValue) : holdfast_Result TValue TError :=
  @inr TError TValue v.

Fixpoint holdfast_bits_zero (a : holdfast_bits) : bool :=
  match a with holdfast_bnil => true | holdfast_bcons x rest => if x then false else holdfast_bits_zero rest end.

Definition holdfast_int_add (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  if holdfast_bits_zero (holdfast_bits_rev (holdfast_int_bits tag b)) then a
  else holdfast_mk_int tag (holdfast_bits_add (holdfast_int_bits tag a) (holdfast_int_bits tag b)).
Definition holdfast_int_sub (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  holdfast_mk_int tag (holdfast_bits_sub (holdfast_int_bits tag a) (holdfast_int_bits tag b)).
Definition holdfast_int_negative (tag : nat) (bs : holdfast_bits) : bool :=
  holdfast_and (holdfast_tag_signed tag) (holdfast_bits_head bs).
Definition holdfast_int_magnitude (tag : nat) (bs : holdfast_bits) : holdfast_bits :=
  if holdfast_int_negative tag bs then holdfast_bits_neg bs else bs.
Definition holdfast_int_mul (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  holdfast_mk_int tag (holdfast_bits_mul (holdfast_int_bits tag a) (holdfast_int_bits tag b)).
Definition holdfast_int_div (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  let x := holdfast_int_bits tag a in
  let y := holdfast_int_bits tag b in
  if holdfast_bits_is_zero y then holdfast_mk_int tag (holdfast_bits_zero_like x) else
  let q := @fst holdfast_bits holdfast_bits
    (holdfast_bits_udivmod (holdfast_int_magnitude tag x) (holdfast_int_magnitude tag y)) in
  holdfast_mk_int tag
    (if holdfast_xorb (holdfast_int_negative tag x) (holdfast_int_negative tag y) then holdfast_bits_neg q else q).
Definition holdfast_int_rem (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  let x := holdfast_int_bits tag a in
  let y := holdfast_int_bits tag b in
  if holdfast_bits_is_zero y then a else
  let r := @snd holdfast_bits holdfast_bits
    (holdfast_bits_udivmod (holdfast_int_magnitude tag x) (holdfast_int_magnitude tag y)) in
  holdfast_mk_int tag (if holdfast_int_negative tag x then holdfast_bits_neg r else r).
Definition holdfast_int_neg (tag : nat) (a : holdfast_int tag) : holdfast_int tag :=
  holdfast_mk_int tag (holdfast_bits_neg (holdfast_int_bits tag a)).
Definition holdfast_int_and (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  holdfast_mk_int tag (holdfast_bits_and (holdfast_int_bits tag a) (holdfast_int_bits tag b)).
Definition holdfast_int_or (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  holdfast_mk_int tag (holdfast_bits_or (holdfast_int_bits tag a) (holdfast_int_bits tag b)).
Definition holdfast_int_xor (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  holdfast_mk_int tag (holdfast_bits_xor (holdfast_int_bits tag a) (holdfast_int_bits tag b)).
Definition holdfast_int_not (tag : nat) (a : holdfast_int tag) : holdfast_int tag :=
  holdfast_mk_int tag (holdfast_bits_not (holdfast_int_bits tag a)).
Definition holdfast_shift_amount (tag : nat) (count : holdfast_int (4 : nat)) : option nat :=
  let c := holdfast_int_bits (4 : nat) count in
  if holdfast_bits_ult c (holdfast_nat_to_bits (holdfast_bits_len c) (holdfast_tag_bits tag))
  then Some (holdfast_bits_to_nat_acc c O)
  else None.
Definition holdfast_int_shl (tag : nat) (a : holdfast_int tag) (count : holdfast_int (4 : nat)) : holdfast_int tag :=
  let x := holdfast_int_bits tag a in
  match holdfast_shift_amount tag count with
  | Some k => holdfast_mk_int tag (holdfast_bits_shl_n k x)
  | None => holdfast_mk_int tag (holdfast_bits_zero_like x)
  end.
Definition holdfast_int_shr (tag : nat) (a : holdfast_int tag) (count : holdfast_int (4 : nat)) : holdfast_int tag :=
  let x := holdfast_int_bits tag a in
  let fill := holdfast_int_negative tag x in
  match holdfast_shift_amount tag count with
  | Some k => holdfast_mk_int tag (holdfast_bits_shr_n k fill x)
  | None => holdfast_mk_int tag (holdfast_bits_fill x fill)
  end.
Definition holdfast_int_eq (tag : nat) (a b : holdfast_int tag) : bool :=
  holdfast_bits_eqb (holdfast_int_bits tag a) (holdfast_int_bits tag b).
Definition holdfast_int_ne (tag : nat) (a b : holdfast_int tag) : bool :=
  holdfast_not (holdfast_int_eq tag a b).
Definition holdfast_int_key (tag : nat) (a : holdfast_int tag) : holdfast_bits :=
  let bs := holdfast_int_bits tag a in
  if holdfast_tag_signed tag
  then match bs with
       | holdfast_bcons msb rest => holdfast_bcons (holdfast_not msb) rest
       | holdfast_bnil => holdfast_bnil
       end
  else bs.
Definition holdfast_int_lt (tag : nat) (a b : holdfast_int tag) : bool :=
  holdfast_bits_ult (holdfast_int_key tag a) (holdfast_int_key tag b).
Definition holdfast_int_le (tag : nat) (a b : holdfast_int tag) : bool :=
  holdfast_bits_ule (holdfast_int_key tag a) (holdfast_int_key tag b).
Definition holdfast_int_gt (tag : nat) (a b : holdfast_int tag) : bool :=
  holdfast_bits_ult (holdfast_int_key tag b) (holdfast_int_key tag a).
Definition holdfast_int_ge (tag : nat) (a b : holdfast_int tag) : bool :=
  holdfast_bits_ule (holdfast_int_key tag b) (holdfast_int_key tag a).
Definition holdfast_int_wrap_add (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  holdfast_int_add tag a b.
Definition holdfast_int_wrap_sub (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  holdfast_int_sub tag a b.
Definition holdfast_int_wrap_mul (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  holdfast_int_mul tag a b.
Definition holdfast_int_wrap_neg (tag : nat) (a : holdfast_int tag) : holdfast_int tag :=
  holdfast_int_neg tag a.
Definition holdfast_int_wrap_shl (tag : nat) (a : holdfast_int tag) (count : holdfast_int (4 : nat)) : holdfast_int tag :=
  holdfast_int_shl tag a count.
Definition holdfast_int_sat_add (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  let x := holdfast_int_bits tag a in
  let y := holdfast_int_bits tag b in
  let s := holdfast_tag_signed tag in
  let r := holdfast_bits_add x y in
  holdfast_mk_int tag
    (if holdfast_bits_add_overflows s x y r
     then (if holdfast_int_negative tag x then holdfast_bits_min s x else holdfast_bits_max s x)
     else r).
Definition holdfast_int_sat_sub (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  let x := holdfast_int_bits tag a in
  let y := holdfast_int_bits tag b in
  let s := holdfast_tag_signed tag in
  let r := holdfast_bits_sub x y in
  holdfast_mk_int tag
    (if holdfast_bits_sub_overflows s x y r
     then (if s then (if holdfast_bits_head x then holdfast_bits_min s x else holdfast_bits_max s x)
           else holdfast_bits_min s x)
     else r).
Definition holdfast_int_sat_mul (tag : nat) (a b : holdfast_int tag) : holdfast_int tag :=
  let x := holdfast_int_bits tag a in
  let y := holdfast_int_bits tag b in
  let s := holdfast_tag_signed tag in
  holdfast_mk_int tag
    (if holdfast_bits_mul_overflows s x y
     then (if holdfast_xorb (holdfast_int_negative tag x) (holdfast_int_negative tag y)
           then holdfast_bits_min s x else holdfast_bits_max s x)
     else holdfast_bits_mul x y).
Definition holdfast_int_sat_neg (tag : nat) (a : holdfast_int tag) : holdfast_int tag :=
  let x := holdfast_int_bits tag a in
  let s := holdfast_tag_signed tag in
  holdfast_mk_int tag
    (if s
     then (if holdfast_bits_eqb x (holdfast_bits_min s x) then holdfast_bits_max s x else holdfast_bits_neg x)
     else holdfast_bits_zero_like x).
Definition holdfast_int_ok (tag : nat) (x : holdfast_bits) : holdfast_Result (holdfast_int tag) holdfast_ArithmeticError :=
  holdfast_Result_Ok (holdfast_int tag) holdfast_ArithmeticError (holdfast_mk_int tag x).
Definition holdfast_int_err (tag : nat) (e : holdfast_ArithmeticError)
    : holdfast_Result (holdfast_int tag) holdfast_ArithmeticError :=
  holdfast_Result_Err (holdfast_int tag) holdfast_ArithmeticError e.
Definition holdfast_int_chk_add (tag : nat) (a b : holdfast_int tag)
    : holdfast_Result (holdfast_int tag) holdfast_ArithmeticError :=
  let x := holdfast_int_bits tag a in
  let y := holdfast_int_bits tag b in
  let r := holdfast_bits_add x y in
  if holdfast_bits_add_overflows (holdfast_tag_signed tag) x y r
  then holdfast_int_err tag (holdfast_ArithmeticError_Overflow tt)
  else holdfast_int_ok tag r.
Definition holdfast_int_chk_sub (tag : nat) (a b : holdfast_int tag)
    : holdfast_Result (holdfast_int tag) holdfast_ArithmeticError :=
  let x := holdfast_int_bits tag a in
  let y := holdfast_int_bits tag b in
  let r := holdfast_bits_sub x y in
  if holdfast_bits_sub_overflows (holdfast_tag_signed tag) x y r
  then holdfast_int_err tag (holdfast_ArithmeticError_Overflow tt)
  else holdfast_int_ok tag r.
Definition holdfast_int_chk_mul (tag : nat) (a b : holdfast_int tag)
    : holdfast_Result (holdfast_int tag) holdfast_ArithmeticError :=
  let x := holdfast_int_bits tag a in
  let y := holdfast_int_bits tag b in
  if holdfast_bits_mul_overflows (holdfast_tag_signed tag) x y
  then holdfast_int_err tag (holdfast_ArithmeticError_Overflow tt)
  else holdfast_int_ok tag (holdfast_bits_mul x y).
Definition holdfast_int_chk_div (tag : nat) (a b : holdfast_int tag)
    : holdfast_Result (holdfast_int tag) holdfast_ArithmeticError :=
  let x := holdfast_int_bits tag a in
  let y := holdfast_int_bits tag b in
  let s := holdfast_tag_signed tag in
  if holdfast_bits_is_zero y then holdfast_int_err tag (holdfast_ArithmeticError_ZeroDivisor tt) else
  if holdfast_and s (holdfast_and (holdfast_bits_eqb x (holdfast_bits_min s x)) (holdfast_bits_eqb y (holdfast_bits_fill y true)))
  then holdfast_int_err tag (holdfast_ArithmeticError_Overflow tt)
  else holdfast_Result_Ok (holdfast_int tag) holdfast_ArithmeticError (holdfast_int_div tag a b).
Definition holdfast_int_chk_rem (tag : nat) (a b : holdfast_int tag)
    : holdfast_Result (holdfast_int tag) holdfast_ArithmeticError :=
  if holdfast_bits_is_zero (holdfast_int_bits tag b)
  then holdfast_int_err tag (holdfast_ArithmeticError_ZeroDivisor tt)
  else holdfast_Result_Ok (holdfast_int tag) holdfast_ArithmeticError (holdfast_int_rem tag a b).
Definition holdfast_int_chk_neg (tag : nat) (a : holdfast_int tag)
    : holdfast_Result (holdfast_int tag) holdfast_ArithmeticError :=
  let x := holdfast_int_bits tag a in
  let s := holdfast_tag_signed tag in
  if (if s then holdfast_bits_eqb x (holdfast_bits_min s x) else holdfast_not (holdfast_bits_is_zero x))
  then holdfast_int_err tag (holdfast_ArithmeticError_Overflow tt)
  else holdfast_int_ok tag (holdfast_bits_neg x).
Definition holdfast_int_chk_shl (tag : nat) (a : holdfast_int tag) (count : holdfast_int (4 : nat))
    : holdfast_Result (holdfast_int tag) holdfast_ArithmeticError :=
  let x := holdfast_int_bits tag a in
  match holdfast_shift_amount tag count with
  | None => holdfast_int_err tag (holdfast_ArithmeticError_InvalidShift tt)
  | Some k =>
      let r := holdfast_bits_shl_n k x in
      if holdfast_bits_eqb (holdfast_bits_shr_n k (holdfast_int_negative tag r) r) x
      then holdfast_int_ok tag r
      else holdfast_int_err tag (holdfast_ArithmeticError_Overflow tt)
  end.
Definition holdfast_int_chk_shr (tag : nat) (a : holdfast_int tag) (count : holdfast_int (4 : nat))
    : holdfast_Result (holdfast_int tag) holdfast_ArithmeticError :=
  match holdfast_shift_amount tag count with
  | None => holdfast_int_err tag (holdfast_ArithmeticError_InvalidShift tt)
  | Some _ => holdfast_Result_Ok (holdfast_int tag) holdfast_ArithmeticError (holdfast_int_shr tag a count)
  end.
Definition holdfast_int_to_nat (tag : nat) (a : holdfast_int tag) : nat :=
  let bs := holdfast_int_bits tag a in
  if holdfast_int_negative tag bs then O else holdfast_bits_to_nat_acc bs O.
Definition holdfast_nat_hex_width (minimum value : nat) : nat :=
  Nat.max minimum (S (Nat.div (Nat.log2 value) 4)).

Fixpoint holdfast_significant_bits (bs : holdfast_bits) : nat :=
  match bs with
  | holdfast_bnil => O
  | holdfast_bcons true tail => S (holdfast_bits_len tail)
  | holdfast_bcons false tail => holdfast_significant_bits tail
  end.

Definition holdfast_int_hex_width (tag minimum : nat) (value : holdfast_int tag) : nat :=
  Nat.max minimum (S (Nat.div (Nat.pred (holdfast_significant_bits (holdfast_int_bits tag value))) 4)).

Definition holdfast_int_from (src dst : nat) (x : holdfast_int src) : holdfast_int dst :=
  let bs := holdfast_int_bits src x in
  holdfast_mk_int dst (holdfast_bits_resize (holdfast_tag_bits dst) (holdfast_int_negative src bs) bs).
Definition holdfast_int_try_from (src dst : nat) (x : holdfast_int src)
    : holdfast_Result (holdfast_int dst) holdfast_ConversionError :=
  let c := holdfast_int_from src dst x in
  if holdfast_and
       (holdfast_int_eq src (holdfast_int_from dst src c) x)
       (holdfast_eq_bool (holdfast_int_negative src (holdfast_int_bits src x)) (holdfast_int_negative dst (holdfast_int_bits dst c)))
  then holdfast_Result_Ok (holdfast_int dst) holdfast_ConversionError c
  else holdfast_Result_Err (holdfast_int dst) holdfast_ConversionError (holdfast_ConversionError_OutOfRange tt).
Definition holdfast_int_try_from_Nat (dst : nat) (n : nat)
    : holdfast_Result (holdfast_int dst) holdfast_ConversionError :=
  let w := holdfast_tag_bits dst in
  if holdfast_nat_fits (if holdfast_tag_signed dst then Corelib.Init.Nat.pred w else w) n
  then holdfast_Result_Ok (holdfast_int dst) holdfast_ConversionError (holdfast_mk_int dst (holdfast_nat_to_bits w n))
  else holdfast_Result_Err (holdfast_int dst) holdfast_ConversionError (holdfast_ConversionError_OutOfRange tt).

Definition holdfast_char_scalar_bits (bs : holdfast_bits) : bool :=
  holdfast_and
    (holdfast_bits_ule bs (holdfast_x0 (holdfast_x0 (holdfast_x1 (holdfast_x0 (holdfast_xf (holdfast_xf (holdfast_xf (holdfast_xf holdfast_bnil)))))))))
    (holdfast_or
      (holdfast_bits_ult bs (holdfast_x0 (holdfast_x0 (holdfast_x0 (holdfast_x0 (holdfast_xd (holdfast_x8 (holdfast_x0 (holdfast_x0 holdfast_bnil)))))))))
      (holdfast_bits_ult (holdfast_x0 (holdfast_x0 (holdfast_x0 (holdfast_x0 (holdfast_xd (holdfast_xf (holdfast_xf (holdfast_xf holdfast_bnil)))))))) bs)).

Definition holdfast_valid_scalar (n : nat) : bool :=
  holdfast_and (holdfast_nat_fits 32 n) (holdfast_char_scalar_bits (holdfast_nat_to_bits 32 n)).

Inductive holdfast_char : Type@{holdfast_u0} :=
| holdfast_scalar : forall n, holdfast_valid_scalar n = true -> holdfast_char.

Definition holdfast_mk_char (n : nat) : holdfast_char :=
  match holdfast_valid_scalar n as b return (holdfast_valid_scalar n = b -> holdfast_char) with
  | true => fun valid => holdfast_scalar n valid
  | false => fun _ => holdfast_scalar O eq_refl
  end eq_refl.

Definition holdfast_char_code (c : holdfast_char) : nat :=
  match c with
  | holdfast_scalar n _ => n
  end.

Lemma holdfast_char_wellformed : forall c, holdfast_valid_scalar (holdfast_char_code c) = true.
Proof. intros [n valid]; exact valid. Qed.

Definition holdfast_char_eq (a b : holdfast_char) : bool :=
  Corelib.Init.Nat.eqb (holdfast_char_code a) (holdfast_char_code b).
Definition holdfast_char_ne (a b : holdfast_char) : bool :=
  holdfast_not (holdfast_char_eq a b).
Definition holdfast_char_lt (a b : holdfast_char) : bool :=
  Corelib.Init.Nat.ltb (holdfast_char_code a) (holdfast_char_code b).
Definition holdfast_char_le (a b : holdfast_char) : bool :=
  Corelib.Init.Nat.leb (holdfast_char_code a) (holdfast_char_code b).
Definition holdfast_char_gt (a b : holdfast_char) : bool :=
  Corelib.Init.Nat.ltb (holdfast_char_code b) (holdfast_char_code a).
Definition holdfast_char_ge (a b : holdfast_char) : bool :=
  Corelib.Init.Nat.leb (holdfast_char_code b) (holdfast_char_code a).
Definition holdfast_char_to_nat (c : holdfast_char) : nat :=
  holdfast_char_code c.
Definition holdfast_char_to_u32 (c : holdfast_char) : holdfast_int (2 : nat) :=
  holdfast_mk_int (2 : nat) (holdfast_nat_to_bits 32 (holdfast_char_code c)).
Definition holdfast_char_from_u8 (b : holdfast_int (0 : nat)) : holdfast_char :=
  holdfast_mk_char (holdfast_bits_to_nat_acc (holdfast_int_bits (0 : nat) b) O).
Definition holdfast_char_try_from_u32 (v : holdfast_int (2 : nat))
    : holdfast_Result holdfast_char holdfast_ConversionError :=
  let bs := holdfast_int_bits (2 : nat) v in
  if holdfast_char_scalar_bits bs
  then holdfast_Result_Ok holdfast_char holdfast_ConversionError (holdfast_mk_char (holdfast_bits_to_nat_acc bs O))
  else holdfast_Result_Err holdfast_char holdfast_ConversionError (holdfast_ConversionError_OutOfRange tt).
Definition holdfast_char_try_from_Nat (n : nat)
    : holdfast_Result holdfast_char holdfast_ConversionError :=
  if holdfast_valid_scalar n
  then holdfast_Result_Ok holdfast_char holdfast_ConversionError (holdfast_mk_char n)
  else holdfast_Result_Err holdfast_char holdfast_ConversionError (holdfast_ConversionError_OutOfRange tt).

Definition holdfast_u8_zero : holdfast_int (0 : nat) :=
  holdfast_mk_int (0 : nat) (holdfast_bits_pad 8 false holdfast_bnil).

Definition holdfast_usize_zero : holdfast_int (4 : nat) :=
  holdfast_mk_int (4 : nat) (holdfast_bits_pad @USIZE_BITS@ false holdfast_bnil).

Definition holdfast_false_elim (P : Type@{holdfast_u0}) (h : @Corelib.Init.Logic.eq bool true false) : P :=
  match h in (@Corelib.Init.Logic.eq _ _ b) return (if b then unit else P) with
  | @Corelib.Init.Logic.eq_refl _ _ => tt
  end.

Definition holdfast_false_true_elim (P : Type@{holdfast_u0}) (h : @Corelib.Init.Logic.eq bool false true) : P :=
  holdfast_false_elim P (@Corelib.Init.Logic.eq_sym bool false true h).

Definition holdfast_and_intro (a b : bool)
    (ha : @Corelib.Init.Logic.eq bool a true)
    (hb : @Corelib.Init.Logic.eq bool b true)
    : @Corelib.Init.Logic.eq bool (holdfast_and a b) true :=
  @Corelib.Init.Logic.eq_trans bool (holdfast_and a b) (holdfast_and true b) true
    (@Corelib.Init.Logic.f_equal bool bool (fun x : bool => holdfast_and x b) a true ha)
    hb.

Definition holdfast_and_left (a b : bool)
    (h : @Corelib.Init.Logic.eq bool (holdfast_and a b) true)
    : @Corelib.Init.Logic.eq bool a true :=
  match a as a0 return (@Corelib.Init.Logic.eq bool (holdfast_and a0 b) true -> @Corelib.Init.Logic.eq bool a0 true) with
  | true => fun _ => @Corelib.Init.Logic.eq_refl bool true
  | false => fun h0 => h0
  end h.

Definition holdfast_and_right (a b : bool)
    (h : @Corelib.Init.Logic.eq bool (holdfast_and a b) true)
    : @Corelib.Init.Logic.eq bool b true :=
  match a as a0 return (@Corelib.Init.Logic.eq bool (holdfast_and a0 b) true -> @Corelib.Init.Logic.eq bool b true) with
  | true => fun h0 => h0
  | false => fun h0 => holdfast_false_true_elim (@Corelib.Init.Logic.eq bool b true) h0
  end h.

Definition holdfast_or_false_l (a b : bool)
    (h : @Corelib.Init.Logic.eq bool (holdfast_or a b) false)
    : @Corelib.Init.Logic.eq bool a false :=
  match a as a0 return (@Corelib.Init.Logic.eq bool (holdfast_or a0 b) false -> @Corelib.Init.Logic.eq bool a0 false) with
  | true => fun h0 => holdfast_false_elim (@Corelib.Init.Logic.eq bool true false) h0
  | false => fun _ => @Corelib.Init.Logic.eq_refl bool false
  end h.

Definition holdfast_or_false_r (a b : bool)
    (h : @Corelib.Init.Logic.eq bool (holdfast_or a b) false)
    : @Corelib.Init.Logic.eq bool b false :=
  match a as a0 return (@Corelib.Init.Logic.eq bool (holdfast_or a0 b) false -> @Corelib.Init.Logic.eq bool b false) with
  | true => fun h0 => holdfast_false_elim (@Corelib.Init.Logic.eq bool b false) h0
  | false => fun h0 => h0
  end h.

Definition holdfast_eq_bool_refl (b : bool) : @Corelib.Init.Logic.eq bool (holdfast_eq_bool b b) true :=
  match b as b0 return (@Corelib.Init.Logic.eq bool (holdfast_eq_bool b0 b0) true) with
  | true => @Corelib.Init.Logic.eq_refl bool true
  | false => @Corelib.Init.Logic.eq_refl bool true
  end.

Definition holdfast_eq_bool_of_eq (a b : bool) (p : @Corelib.Init.Logic.eq bool a b)
    : @Corelib.Init.Logic.eq bool (holdfast_eq_bool a b) true :=
  match p in (@Corelib.Init.Logic.eq _ _ b') return (@Corelib.Init.Logic.eq bool (holdfast_eq_bool a b') true) with
  | @Corelib.Init.Logic.eq_refl _ _ => holdfast_eq_bool_refl a
  end.

Definition holdfast_eq_bool_true (a b : bool) (h : @Corelib.Init.Logic.eq bool (holdfast_eq_bool a b) true)
    : @Corelib.Init.Logic.eq bool a b :=
  match a as a0, b as b0 return (@Corelib.Init.Logic.eq bool (holdfast_eq_bool a0 b0) true -> @Corelib.Init.Logic.eq bool a0 b0) with
  | true, true => fun _ => @Corelib.Init.Logic.eq_refl bool true
  | true, false => fun h0 => @Corelib.Init.Logic.eq_sym bool false true h0
  | false, true => fun h0 => h0
  | false, false => fun _ => @Corelib.Init.Logic.eq_refl bool false
  end h.

Fixpoint holdfast_bits_eqb_refl (a : holdfast_bits) {struct a} : @Corelib.Init.Logic.eq bool (holdfast_bits_eqb a a) true :=
  match a as a0 return (@Corelib.Init.Logic.eq bool (holdfast_bits_eqb a0 a0) true) with
  | holdfast_bnil => @Corelib.Init.Logic.eq_refl bool true
  | holdfast_bcons x xs => holdfast_and_intro (holdfast_eq_bool x x) (holdfast_bits_eqb xs xs) (holdfast_eq_bool_refl x) (holdfast_bits_eqb_refl xs)
  end.

Fixpoint holdfast_bits_eqb_true (a b : holdfast_bits) {struct a}
    : @Corelib.Init.Logic.eq bool (holdfast_bits_eqb a b) true -> @Corelib.Init.Logic.eq holdfast_bits a b :=
  match a as a0, b as b0 return (@Corelib.Init.Logic.eq bool (holdfast_bits_eqb a0 b0) true -> @Corelib.Init.Logic.eq holdfast_bits a0 b0) with
  | holdfast_bnil, holdfast_bnil => fun _ => @Corelib.Init.Logic.eq_refl holdfast_bits holdfast_bnil
  | holdfast_bnil, holdfast_bcons y ys => fun h => holdfast_false_true_elim (@Corelib.Init.Logic.eq holdfast_bits holdfast_bnil (holdfast_bcons y ys)) h
  | holdfast_bcons x xs, holdfast_bnil => fun h => holdfast_false_true_elim (@Corelib.Init.Logic.eq holdfast_bits (holdfast_bcons x xs) holdfast_bnil) h
  | holdfast_bcons x xs, holdfast_bcons y ys => fun h =>
      match holdfast_eq_bool_true x y (holdfast_and_left (holdfast_eq_bool x y) (holdfast_bits_eqb xs ys) h) in (@Corelib.Init.Logic.eq _ _ y0)
        return (@Corelib.Init.Logic.eq holdfast_bits (holdfast_bcons x xs) (holdfast_bcons y0 ys)) with
      | @Corelib.Init.Logic.eq_refl _ _ =>
          @Corelib.Init.Logic.f_equal holdfast_bits holdfast_bits (holdfast_bcons x) xs ys
            (holdfast_bits_eqb_true xs ys (holdfast_and_right (holdfast_eq_bool x y) (holdfast_bits_eqb xs ys) h))
      end
  end.

Definition holdfast_int_eq_refl (tag : nat) (x : holdfast_int tag)
    : @Corelib.Init.Logic.eq bool (holdfast_int_eq tag x x) true :=
  holdfast_bits_eqb_refl (holdfast_int_bits tag x).

Definition holdfast_int_eq_of_eq (tag : nat) (x y : holdfast_int tag)
    (p : @Corelib.Init.Logic.eq (holdfast_int tag) x y)
    : @Corelib.Init.Logic.eq bool (holdfast_int_eq tag x y) true :=
  match p in (@Corelib.Init.Logic.eq _ _ y') return (@Corelib.Init.Logic.eq bool (holdfast_int_eq tag x y') true) with
  | @Corelib.Init.Logic.eq_refl _ _ => holdfast_int_eq_refl tag x
  end.

Lemma holdfast_int_eq_true (tag : nat) (x y : holdfast_int tag)
    (h : holdfast_int_eq tag x y = true) : x = y.
Proof.
  destruct x as [a], y as [b].
  apply (holdfast_bits_eqb_true (holdfast_word_bits a) (holdfast_word_bits b)) in h.
  apply (f_equal (holdfast_bits_word (holdfast_tag_bits tag))) in h.
  rewrite !holdfast_word_roundtrip in h. now subst.
Qed.

Definition holdfast_int_ne_false (tag : nat) (x y : holdfast_int tag)
    (h : @Corelib.Init.Logic.eq bool (holdfast_int_ne tag x y) true)
    : @Corelib.Init.Logic.eq bool (holdfast_int_eq tag x y) false :=
  match holdfast_int_eq tag x y as b return (@Corelib.Init.Logic.eq bool (holdfast_not b) true -> @Corelib.Init.Logic.eq bool b false) with
  | true => fun h0 => @Corelib.Init.Logic.eq_sym bool false true h0
  | false => fun _ => @Corelib.Init.Logic.eq_refl bool false
  end h.

Definition holdfast_int_eq_sym_false (tag : nat) (x y : holdfast_int tag)
    (h : @Corelib.Init.Logic.eq bool (holdfast_int_eq tag x y) false)
    : @Corelib.Init.Logic.eq bool (holdfast_int_eq tag y x) false :=
  match holdfast_int_eq tag y x as b return (@Corelib.Init.Logic.eq bool (holdfast_int_eq tag y x) b -> @Corelib.Init.Logic.eq bool b false) with
  | true => fun hyx =>
      holdfast_false_elim (@Corelib.Init.Logic.eq bool true false)
        (@Corelib.Init.Logic.eq_trans bool true (holdfast_int_eq tag x y) false
          (@Corelib.Init.Logic.eq_sym bool (holdfast_int_eq tag x y) true
            (holdfast_int_eq_of_eq tag x y (@Corelib.Init.Logic.eq_sym (holdfast_int tag) y x (holdfast_int_eq_true tag y x hyx))))
          h)
  | false => fun _ => @Corelib.Init.Logic.eq_refl bool false
  end (@Corelib.Init.Logic.eq_refl bool (holdfast_int_eq tag y x)).

Fixpoint holdfast_bits_ult_ule_false (P : Type@{holdfast_u0}) (a b : holdfast_bits) {struct a}
    : @Corelib.Init.Logic.eq bool (holdfast_bits_ult a b) true ->
      @Corelib.Init.Logic.eq bool (holdfast_bits_ule b a) true -> P :=
  match a as a0, b as b0 return (@Corelib.Init.Logic.eq bool (holdfast_bits_ult a0 b0) true -> @Corelib.Init.Logic.eq bool (holdfast_bits_ule b0 a0) true -> P) with
  | holdfast_bnil, holdfast_bnil => fun h1 _ => holdfast_false_true_elim P h1
  | holdfast_bnil, holdfast_bcons _ _ => fun _ h2 => holdfast_false_true_elim P h2
  | holdfast_bcons _ _, holdfast_bnil => fun h1 _ => holdfast_false_true_elim P h1
  | holdfast_bcons x xs, holdfast_bcons y ys =>
      match x as x0, y as y0 return (@Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 y0 then holdfast_bits_ult xs ys else y0) true -> @Corelib.Init.Logic.eq bool (if holdfast_eq_bool y0 x0 then holdfast_bits_ule ys xs else x0) true -> P) with
      | true, true => fun h1 h2 => holdfast_bits_ult_ule_false P xs ys h1 h2
      | false, false => fun h1 h2 => holdfast_bits_ult_ule_false P xs ys h1 h2
      | true, false => fun h1 _ => holdfast_false_true_elim P h1
      | false, true => fun _ h2 => holdfast_false_true_elim P h2
      end
  end.

Fixpoint holdfast_bits_ult_ule_trans (a b c : holdfast_bits) {struct a}
    : @Corelib.Init.Logic.eq bool (holdfast_bits_ult a b) true ->
      @Corelib.Init.Logic.eq bool (holdfast_bits_ule b c) true ->
      @Corelib.Init.Logic.eq bool (holdfast_bits_ult a c) true :=
  match a as a0, b as b0, c as c0 return (@Corelib.Init.Logic.eq bool (holdfast_bits_ult a0 b0) true -> @Corelib.Init.Logic.eq bool (holdfast_bits_ule b0 c0) true -> @Corelib.Init.Logic.eq bool (holdfast_bits_ult a0 c0) true) with
  | holdfast_bnil, holdfast_bnil, _ => fun h1 _ => holdfast_false_true_elim _ h1
  | holdfast_bcons _ _, holdfast_bnil, _ => fun h1 _ => holdfast_false_true_elim _ h1
  | holdfast_bnil, holdfast_bcons _ _, holdfast_bnil => fun _ h2 => holdfast_false_true_elim _ h2
  | holdfast_bnil, holdfast_bcons _ _, holdfast_bcons _ _ => fun _ _ => @Corelib.Init.Logic.eq_refl bool true
  | holdfast_bcons _ _, holdfast_bcons _ _, holdfast_bnil => fun _ h2 => holdfast_false_true_elim _ h2
  | holdfast_bcons x xs, holdfast_bcons y ys, holdfast_bcons z zs =>
      match x as x0, y as y0, z as z0 return (@Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 y0 then holdfast_bits_ult xs ys else y0) true -> @Corelib.Init.Logic.eq bool (if holdfast_eq_bool y0 z0 then holdfast_bits_ule ys zs else z0) true -> @Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 z0 then holdfast_bits_ult xs zs else z0) true) with
      | true, true, true => fun h1 h2 => holdfast_bits_ult_ule_trans xs ys zs h1 h2
      | false, false, false => fun h1 h2 => holdfast_bits_ult_ule_trans xs ys zs h1 h2
      | false, false, true => fun _ _ => @Corelib.Init.Logic.eq_refl bool true
      | false, true, true => fun _ _ => @Corelib.Init.Logic.eq_refl bool true
      | true, false, false => fun h1 _ => holdfast_false_true_elim _ h1
      | true, false, true => fun h1 _ => holdfast_false_true_elim _ h1
      | false, true, false => fun _ h2 => holdfast_false_true_elim _ h2
      | true, true, false => fun _ h2 => holdfast_false_true_elim _ h2
      end
  end.

Fixpoint holdfast_bits_ule_of_ult_false (a b : holdfast_bits) {struct a}
    : @Corelib.Init.Logic.eq bool (holdfast_bits_ult b a) false ->
      @Corelib.Init.Logic.eq bool (holdfast_bits_ule a b) true :=
  match a as a0, b as b0 return (@Corelib.Init.Logic.eq bool (holdfast_bits_ult b0 a0) false -> @Corelib.Init.Logic.eq bool (holdfast_bits_ule a0 b0) true) with
  | holdfast_bnil, _ => fun _ => @Corelib.Init.Logic.eq_refl bool true
  | holdfast_bcons _ _, holdfast_bnil => fun h => holdfast_false_elim (@Corelib.Init.Logic.eq bool false true) h
  | holdfast_bcons x xs, holdfast_bcons y ys =>
      match x as x0, y as y0 return (@Corelib.Init.Logic.eq bool (if holdfast_eq_bool y0 x0 then holdfast_bits_ult ys xs else x0) false -> @Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 y0 then holdfast_bits_ule xs ys else y0) true) with
      | true, true => fun h => holdfast_bits_ule_of_ult_false xs ys h
      | false, false => fun h => holdfast_bits_ule_of_ult_false xs ys h
      | false, true => fun _ => @Corelib.Init.Logic.eq_refl bool true
      | true, false => fun h => holdfast_false_elim (@Corelib.Init.Logic.eq bool false true) h
      end
  end.

Definition holdfast_int_le_of_gt_false (tag : nat) (x y : holdfast_int tag)
    (h : @Corelib.Init.Logic.eq bool (holdfast_int_gt tag x y) false)
    : @Corelib.Init.Logic.eq bool (holdfast_int_le tag x y) true :=
  holdfast_bits_ule_of_ult_false (holdfast_int_key tag x) (holdfast_int_key tag y) h.

Definition holdfast_extent_end (base len : holdfast_int (4 : nat)) : holdfast_int (4 : nat) :=
  if holdfast_int_eq (4 : nat) base holdfast_usize_zero then len else holdfast_int_add (4 : nat) base len.

Lemma holdfast_usize_le_refl (x : holdfast_int (4 : nat)) : holdfast_int_le (4 : nat) x x = true.
Proof.
  destruct x as [w]. change (holdfast_bits_ule (holdfast_word_bits w) (holdfast_word_bits w) = true).
  generalize (holdfast_word_bits w); intro xs.
  induction xs as [|b xs IH]. reflexivity. destruct b; exact IH.
Qed.

Fixpoint holdfast_bits_ule_refl (a : holdfast_bits) {struct a}
    : @Corelib.Init.Logic.eq bool (holdfast_bits_ule a a) true :=
  match a as a0 return (@Corelib.Init.Logic.eq bool (holdfast_bits_ule a0 a0) true) with
  | holdfast_bnil => @Corelib.Init.Logic.eq_refl bool true
  | holdfast_bcons x xs =>
      match x as x0 return (@Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 x0 then holdfast_bits_ule xs xs else x0) true) with
      | true => holdfast_bits_ule_refl xs
      | false => holdfast_bits_ule_refl xs
      end
  end.

Fixpoint holdfast_bits_ule_trans (a b c : holdfast_bits) {struct a}
    : @Corelib.Init.Logic.eq bool (holdfast_bits_ule a b) true ->
      @Corelib.Init.Logic.eq bool (holdfast_bits_ule b c) true ->
      @Corelib.Init.Logic.eq bool (holdfast_bits_ule a c) true :=
  match a as a0, b as b0, c as c0 return (@Corelib.Init.Logic.eq bool (holdfast_bits_ule a0 b0) true -> @Corelib.Init.Logic.eq bool (holdfast_bits_ule b0 c0) true -> @Corelib.Init.Logic.eq bool (holdfast_bits_ule a0 c0) true) with
  | holdfast_bnil, _, _ => fun _ _ => @Corelib.Init.Logic.eq_refl bool true
  | holdfast_bcons _ _, holdfast_bnil, _ => fun h1 _ => holdfast_false_true_elim _ h1
  | holdfast_bcons _ _, holdfast_bcons _ _, holdfast_bnil => fun _ h2 => holdfast_false_true_elim _ h2
  | holdfast_bcons x xs, holdfast_bcons y ys, holdfast_bcons z zs =>
      match x as x0, y as y0, z as z0 return (@Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 y0 then holdfast_bits_ule xs ys else y0) true -> @Corelib.Init.Logic.eq bool (if holdfast_eq_bool y0 z0 then holdfast_bits_ule ys zs else z0) true -> @Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 z0 then holdfast_bits_ule xs zs else z0) true) with
      | true, true, true => fun h1 h2 => holdfast_bits_ule_trans xs ys zs h1 h2
      | false, false, false => fun h1 h2 => holdfast_bits_ule_trans xs ys zs h1 h2
      | false, false, true => fun _ _ => @Corelib.Init.Logic.eq_refl bool true
      | false, true, true => fun _ _ => @Corelib.Init.Logic.eq_refl bool true
      | true, false, false => fun h1 _ => holdfast_false_true_elim _ h1
      | true, false, true => fun h1 _ => holdfast_false_true_elim _ h1
      | false, true, false => fun _ h2 => holdfast_false_true_elim _ h2
      | true, true, false => fun _ h2 => holdfast_false_true_elim _ h2
      end
  end.

Fixpoint holdfast_bits_ule_ult_trans (a b c : holdfast_bits) {struct a}
    : @Corelib.Init.Logic.eq bool (holdfast_bits_ule a b) true ->
      @Corelib.Init.Logic.eq bool (holdfast_bits_ult b c) true ->
      @Corelib.Init.Logic.eq bool (holdfast_bits_ult a c) true :=
  match a as a0, b as b0, c as c0 return (@Corelib.Init.Logic.eq bool (holdfast_bits_ule a0 b0) true -> @Corelib.Init.Logic.eq bool (holdfast_bits_ult b0 c0) true -> @Corelib.Init.Logic.eq bool (holdfast_bits_ult a0 c0) true) with
  | _, holdfast_bnil, holdfast_bnil => fun _ h2 => holdfast_false_true_elim _ h2
  | holdfast_bnil, holdfast_bnil, holdfast_bcons _ _ => fun _ _ => @Corelib.Init.Logic.eq_refl bool true
  | holdfast_bcons _ _, holdfast_bnil, holdfast_bcons _ _ => fun h1 _ => holdfast_false_true_elim _ h1
  | holdfast_bnil, holdfast_bcons _ _, holdfast_bnil => fun _ h2 => holdfast_false_true_elim _ h2
  | holdfast_bnil, holdfast_bcons _ _, holdfast_bcons _ _ => fun _ _ => @Corelib.Init.Logic.eq_refl bool true
  | holdfast_bcons _ _, holdfast_bcons _ _, holdfast_bnil => fun _ h2 => holdfast_false_true_elim _ h2
  | holdfast_bcons x xs, holdfast_bcons y ys, holdfast_bcons z zs =>
      match x as x0, y as y0, z as z0 return (@Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 y0 then holdfast_bits_ule xs ys else y0) true -> @Corelib.Init.Logic.eq bool (if holdfast_eq_bool y0 z0 then holdfast_bits_ult ys zs else z0) true -> @Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 z0 then holdfast_bits_ult xs zs else z0) true) with
      | true, true, true => fun h1 h2 => holdfast_bits_ule_ult_trans xs ys zs h1 h2
      | false, false, false => fun h1 h2 => holdfast_bits_ule_ult_trans xs ys zs h1 h2
      | false, false, true => fun _ _ => @Corelib.Init.Logic.eq_refl bool true
      | false, true, true => fun _ _ => @Corelib.Init.Logic.eq_refl bool true
      | true, false, false => fun h1 _ => holdfast_false_true_elim _ h1
      | true, false, true => fun h1 _ => holdfast_false_true_elim _ h1
      | false, true, false => fun _ h2 => holdfast_false_true_elim _ h2
      | true, true, false => fun _ h2 => holdfast_false_true_elim _ h2
      end
  end.

Fixpoint holdfast_bits_ult_trans (a b c : holdfast_bits) {struct a}
    : @Corelib.Init.Logic.eq bool (holdfast_bits_ult a b) true ->
      @Corelib.Init.Logic.eq bool (holdfast_bits_ult b c) true ->
      @Corelib.Init.Logic.eq bool (holdfast_bits_ult a c) true :=
  match a as a0, b as b0, c as c0 return (@Corelib.Init.Logic.eq bool (holdfast_bits_ult a0 b0) true -> @Corelib.Init.Logic.eq bool (holdfast_bits_ult b0 c0) true -> @Corelib.Init.Logic.eq bool (holdfast_bits_ult a0 c0) true) with
  | holdfast_bnil, holdfast_bnil, _ => fun h1 _ => holdfast_false_true_elim _ h1
  | holdfast_bcons _ _, holdfast_bnil, _ => fun h1 _ => holdfast_false_true_elim _ h1
  | holdfast_bnil, holdfast_bcons _ _, holdfast_bnil => fun _ h2 => holdfast_false_true_elim _ h2
  | holdfast_bnil, holdfast_bcons _ _, holdfast_bcons _ _ => fun _ _ => @Corelib.Init.Logic.eq_refl bool true
  | holdfast_bcons _ _, holdfast_bcons _ _, holdfast_bnil => fun _ h2 => holdfast_false_true_elim _ h2
  | holdfast_bcons x xs, holdfast_bcons y ys, holdfast_bcons z zs =>
      match x as x0, y as y0, z as z0 return (@Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 y0 then holdfast_bits_ult xs ys else y0) true -> @Corelib.Init.Logic.eq bool (if holdfast_eq_bool y0 z0 then holdfast_bits_ult ys zs else z0) true -> @Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 z0 then holdfast_bits_ult xs zs else z0) true) with
      | true, true, true => fun h1 h2 => holdfast_bits_ult_trans xs ys zs h1 h2
      | false, false, false => fun h1 h2 => holdfast_bits_ult_trans xs ys zs h1 h2
      | false, false, true => fun _ _ => @Corelib.Init.Logic.eq_refl bool true
      | false, true, true => fun _ _ => @Corelib.Init.Logic.eq_refl bool true
      | true, false, false => fun h1 _ => holdfast_false_true_elim _ h1
      | true, false, true => fun h1 _ => holdfast_false_true_elim _ h1
      | false, true, false => fun _ h2 => holdfast_false_true_elim _ h2
      | true, true, false => fun _ h2 => holdfast_false_true_elim _ h2
      end
  end.

Fixpoint holdfast_bits_ult_imp_ule (a b : holdfast_bits) {struct a}
    : @Corelib.Init.Logic.eq bool (holdfast_bits_ult a b) true ->
      @Corelib.Init.Logic.eq bool (holdfast_bits_ule a b) true :=
  match a as a0, b as b0 return (@Corelib.Init.Logic.eq bool (holdfast_bits_ult a0 b0) true -> @Corelib.Init.Logic.eq bool (holdfast_bits_ule a0 b0) true) with
  | holdfast_bnil, _ => fun _ => @Corelib.Init.Logic.eq_refl bool true
  | holdfast_bcons _ _, holdfast_bnil => fun h => holdfast_false_true_elim _ h
  | holdfast_bcons x xs, holdfast_bcons y ys =>
      match x as x0, y as y0 return (@Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 y0 then holdfast_bits_ult xs ys else y0) true -> @Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 y0 then holdfast_bits_ule xs ys else y0) true) with
      | true, true => fun h => holdfast_bits_ult_imp_ule xs ys h
      | false, false => fun h => holdfast_bits_ult_imp_ule xs ys h
      | false, true => fun _ => @Corelib.Init.Logic.eq_refl bool true
      | true, false => fun h => holdfast_false_true_elim _ h
      end
  end.

Fixpoint holdfast_bits_ult_of_ule_false (a b : holdfast_bits) {struct a}
    : @Corelib.Init.Logic.eq bool (holdfast_bits_ule b a) false ->
      @Corelib.Init.Logic.eq bool (holdfast_bits_ult a b) true :=
  match a as a0, b as b0 return (@Corelib.Init.Logic.eq bool (holdfast_bits_ule b0 a0) false -> @Corelib.Init.Logic.eq bool (holdfast_bits_ult a0 b0) true) with
  | _, holdfast_bnil => fun h => holdfast_false_elim (@Corelib.Init.Logic.eq bool false true) h
  | holdfast_bnil, holdfast_bcons _ _ => fun _ => @Corelib.Init.Logic.eq_refl bool true
  | holdfast_bcons x xs, holdfast_bcons y ys =>
      match x as x0, y as y0 return (@Corelib.Init.Logic.eq bool (if holdfast_eq_bool y0 x0 then holdfast_bits_ule ys xs else x0) false -> @Corelib.Init.Logic.eq bool (if holdfast_eq_bool x0 y0 then holdfast_bits_ult xs ys else y0) true) with
      | true, true => fun h => holdfast_bits_ult_of_ule_false xs ys h
      | false, false => fun h => holdfast_bits_ult_of_ule_false xs ys h
      | false, true => fun _ => @Corelib.Init.Logic.eq_refl bool true
      | true, false => fun h => holdfast_false_elim (@Corelib.Init.Logic.eq bool false true) h
      end
  end.

Definition holdfast_int_le_refl (tag : nat) (x : holdfast_int tag)
    : @Corelib.Init.Logic.eq bool (holdfast_int_le tag x x) true :=
  holdfast_bits_ule_refl (holdfast_int_key tag x).

Definition holdfast_int_le_trans (tag : nat) (x y z : holdfast_int tag)
    (h1 : @Corelib.Init.Logic.eq bool (holdfast_int_le tag x y) true)
    (h2 : @Corelib.Init.Logic.eq bool (holdfast_int_le tag y z) true)
    : @Corelib.Init.Logic.eq bool (holdfast_int_le tag x z) true :=
  holdfast_bits_ule_trans (holdfast_int_key tag x) (holdfast_int_key tag y) (holdfast_int_key tag z) h1 h2.

Definition holdfast_int_lt_le_trans (tag : nat) (x y z : holdfast_int tag)
    (h1 : @Corelib.Init.Logic.eq bool (holdfast_int_lt tag x y) true)
    (h2 : @Corelib.Init.Logic.eq bool (holdfast_int_le tag y z) true)
    : @Corelib.Init.Logic.eq bool (holdfast_int_lt tag x z) true :=
  holdfast_bits_ult_ule_trans (holdfast_int_key tag x) (holdfast_int_key tag y) (holdfast_int_key tag z) h1 h2.

Definition holdfast_int_le_lt_trans (tag : nat) (x y z : holdfast_int tag)
    (h1 : @Corelib.Init.Logic.eq bool (holdfast_int_le tag x y) true)
    (h2 : @Corelib.Init.Logic.eq bool (holdfast_int_lt tag y z) true)
    : @Corelib.Init.Logic.eq bool (holdfast_int_lt tag x z) true :=
  holdfast_bits_ule_ult_trans (holdfast_int_key tag x) (holdfast_int_key tag y) (holdfast_int_key tag z) h1 h2.

Definition holdfast_int_lt_trans (tag : nat) (x y z : holdfast_int tag)
    (h1 : @Corelib.Init.Logic.eq bool (holdfast_int_lt tag x y) true)
    (h2 : @Corelib.Init.Logic.eq bool (holdfast_int_lt tag y z) true)
    : @Corelib.Init.Logic.eq bool (holdfast_int_lt tag x z) true :=
  holdfast_bits_ult_trans (holdfast_int_key tag x) (holdfast_int_key tag y) (holdfast_int_key tag z) h1 h2.

Definition holdfast_int_lt_imp_le (tag : nat) (x y : holdfast_int tag)
    (h : @Corelib.Init.Logic.eq bool (holdfast_int_lt tag x y) true)
    : @Corelib.Init.Logic.eq bool (holdfast_int_le tag x y) true :=
  holdfast_bits_ult_imp_ule (holdfast_int_key tag x) (holdfast_int_key tag y) h.

Definition holdfast_int_le_of_lt_false (tag : nat) (x y : holdfast_int tag)
    (h : @Corelib.Init.Logic.eq bool (holdfast_int_lt tag x y) false)
    : @Corelib.Init.Logic.eq bool (holdfast_int_le tag y x) true :=
  holdfast_bits_ule_of_ult_false (holdfast_int_key tag y) (holdfast_int_key tag x) h.

Definition holdfast_int_lt_of_le_false (tag : nat) (x y : holdfast_int tag)
    (h : @Corelib.Init.Logic.eq bool (holdfast_int_le tag x y) false)
    : @Corelib.Init.Logic.eq bool (holdfast_int_lt tag y x) true :=
  holdfast_bits_ult_of_ule_false (holdfast_int_key tag y) (holdfast_int_key tag x) h.

Lemma holdfast_int_eq_imp_le (tag : nat) (x y : holdfast_int tag)
    (h : holdfast_int_eq tag x y = true) : holdfast_int_le tag x y = true.
Proof.
  apply holdfast_int_eq_true in h. subst y. apply holdfast_int_le_refl.
Qed.

Lemma holdfast_int_eq_imp_le_sym (tag : nat) (x y : holdfast_int tag)
    (h : holdfast_int_eq tag x y = true) : holdfast_int_le tag y x = true.
Proof.
  apply holdfast_int_eq_true in h. subst y. apply holdfast_int_le_refl.
Qed.

Definition holdfast_int_lt_le_contra (P : Type@{holdfast_u0}) (tag : nat) (x y : holdfast_int tag)
    (h1 : @Corelib.Init.Logic.eq bool (holdfast_int_lt tag x y) true)
    (h2 : @Corelib.Init.Logic.eq bool (holdfast_int_le tag y x) true) : P :=
  holdfast_bits_ult_ule_false P (holdfast_int_key tag x) (holdfast_int_key tag y) h1 h2.

Definition holdfast_in_extent (addr base len : holdfast_int (4 : nat)) : bool :=
  holdfast_and
    (holdfast_int_le (4 : nat) base addr)
    (holdfast_int_lt (4 : nat) addr (holdfast_extent_end base len)).

Inductive holdfast_ByteStore : Type@{holdfast_u0} :=
| holdfast_bs_empty : holdfast_ByteStore
| holdfast_bs_slice : holdfast_int (4 : nat) -> holdfast_int (4 : nat) -> holdfast_ByteStore -> holdfast_ByteStore
| holdfast_bs_fill : holdfast_int (4 : nat) -> holdfast_int (4 : nat) -> holdfast_int (0 : nat) -> holdfast_ByteStore -> holdfast_ByteStore
| holdfast_bs_write : holdfast_int (4 : nat) -> holdfast_int (0 : nat) -> holdfast_ByteStore -> holdfast_ByteStore
| holdfast_bs_copy : holdfast_int (4 : nat) -> holdfast_int (4 : nat) -> holdfast_int (4 : nat) -> holdfast_ByteStore -> holdfast_ByteStore -> holdfast_ByteStore.

Fixpoint holdfast_store_lookup (st : holdfast_ByteStore) (addr : holdfast_int (4 : nat)) {struct st} : holdfast_int (0 : nat) :=
  match st with
  | holdfast_bs_empty => holdfast_u8_zero
  | holdfast_bs_slice off _ parent_st =>
      holdfast_store_lookup parent_st (holdfast_int_add (4 : nat) off addr)
  | holdfast_bs_fill base len val rest =>
      if holdfast_in_extent addr base len then val else holdfast_store_lookup rest addr
  | holdfast_bs_write waddr val rest =>
      if holdfast_int_eq (4 : nat) addr waddr then val else holdfast_store_lookup rest addr
  | holdfast_bs_copy dbase sbase count src_st rest =>
      if holdfast_in_extent addr dbase count then
        holdfast_store_lookup src_st (holdfast_int_add (4 : nat) sbase (holdfast_int_sub (4 : nat) addr dbase))
      else
        holdfast_store_lookup rest addr
  end.

Fixpoint holdfast_store_slice_offset (st : holdfast_ByteStore) {struct st} : holdfast_int (4 : nat) :=
  match st with
  | holdfast_bs_empty => holdfast_usize_zero
  | holdfast_bs_slice off _ _ => off
  | holdfast_bs_fill _ _ _ rest => holdfast_store_slice_offset rest
  | holdfast_bs_write _ _ rest => holdfast_store_slice_offset rest
  | holdfast_bs_copy _ _ _ _ rest => holdfast_store_slice_offset rest
  end.

Fixpoint holdfast_bs_shift (off : holdfast_int (4 : nat)) (st : holdfast_ByteStore) {struct st} : holdfast_ByteStore :=
  match st with
  | holdfast_bs_empty => holdfast_bs_empty
  | holdfast_bs_slice _ _ parent_st => parent_st
  | holdfast_bs_fill foff len val rest =>
      holdfast_bs_fill (holdfast_int_add (4 : nat) off foff) len val (holdfast_bs_shift off rest)
  | holdfast_bs_write widx val rest =>
      holdfast_bs_write (holdfast_int_add (4 : nat) off widx) val (holdfast_bs_shift off rest)
  | holdfast_bs_copy doff soff count src_st rest =>
      holdfast_bs_copy (holdfast_int_add (4 : nat) off doff) soff count src_st (holdfast_bs_shift off rest)
  end.

Fixpoint holdfast_bs_shift_onto (base : holdfast_ByteStore) (off : holdfast_int (4 : nat)) (st : holdfast_ByteStore) {struct st} : holdfast_ByteStore :=
  match st with
  | holdfast_bs_empty => base
  | holdfast_bs_slice _ _ _ => base
  | holdfast_bs_fill foff len val rest =>
      holdfast_bs_fill (holdfast_int_add (4 : nat) off foff) len val (holdfast_bs_shift_onto base off rest)
  | holdfast_bs_write widx val rest =>
      holdfast_bs_write (holdfast_int_add (4 : nat) off widx) val (holdfast_bs_shift_onto base off rest)
  | holdfast_bs_copy doff soff count src_st rest =>
      holdfast_bs_copy (holdfast_int_add (4 : nat) off doff) soff count src_st (holdfast_bs_shift_onto base off rest)
  end.

Inductive holdfast_Span (A : Type@{holdfast_u0}) : Type@{holdfast_u0} :=
| holdfast_mk_span :
    holdfast_int (4 : nat) ->
    holdfast_int (4 : nat) ->
    bool ->
    bool ->
    bool ->
    holdfast_ByteStore ->
    holdfast_Span A.

Definition holdfast_Span_Base (A : Type@{holdfast_u0}) (s : holdfast_Span A) : holdfast_int (4 : nat) :=
  match s with
  | holdfast_mk_span _ base _ _ _ _ _ => base
  end.

Definition holdfast_Span_Length (A : Type@{holdfast_u0}) (s : holdfast_Span A) : holdfast_int (4 : nat) :=
  match s with
  | holdfast_mk_span _ _ len _ _ _ _ => len
  end.

Definition holdfast_Span_Tag (A : Type@{holdfast_u0}) (s : holdfast_Span A) : bool :=
  match s with
  | holdfast_mk_span _ _ _ tag _ _ _ => tag
  end.

Definition holdfast_Span_PermRead (A : Type@{holdfast_u0}) (s : holdfast_Span A) : bool :=
  match s with
  | holdfast_mk_span _ _ _ _ pr _ _ => pr
  end.

Definition holdfast_Span_PermWrite (A : Type@{holdfast_u0}) (s : holdfast_Span A) : bool :=
  match s with
  | holdfast_mk_span _ _ _ _ _ pw _ => pw
  end.

Definition holdfast_Span_Store (A : Type@{holdfast_u0}) (s : holdfast_Span A) : holdfast_ByteStore :=
  match s with
  | holdfast_mk_span _ _ _ _ _ _ st => st
  end.

Definition holdfast_Span_CanRead (A : Type@{holdfast_u0}) (s : holdfast_Span A) : bool :=
  holdfast_and (holdfast_Span_PermRead A s) (holdfast_Span_Tag A s).

Definition holdfast_Span_CanWrite (A : Type@{holdfast_u0}) (s : holdfast_Span A) : bool :=
  holdfast_and (holdfast_Span_PermWrite A s) (holdfast_Span_Tag A s).

Definition holdfast_Span_AllocZeroed (A : Type@{holdfast_u0}) (base cap : holdfast_int (4 : nat)) : holdfast_Span A :=
  holdfast_mk_span A base cap true true true holdfast_bs_empty.

Definition holdfast_Span_ReadOnly (A : Type@{holdfast_u0}) (s : holdfast_Span A) : holdfast_Span A :=
  holdfast_mk_span A
    (holdfast_Span_Base A s)
    (holdfast_Span_Length A s)
    (holdfast_Span_Tag A s)
    (holdfast_Span_PermRead A s)
    false
    (holdfast_Span_Store A s).

Definition holdfast_Span_Invalidate (A : Type@{holdfast_u0}) (s : holdfast_Span A) : holdfast_Span A :=
  holdfast_mk_span A
    (holdfast_Span_Base A s)
    (holdfast_Span_Length A s)
    false
    false
    false
    (holdfast_Span_Store A s).

Definition holdfast_extents_disjoint (a alen b blen : holdfast_int (4 : nat)) : bool :=
  if holdfast_int_eq 4 alen holdfast_usize_zero then true else
  if holdfast_int_eq 4 blen holdfast_usize_zero then true else
  if holdfast_int_le 4 a b then holdfast_int_le 4 alen (holdfast_int_sub 4 b a)
  else holdfast_int_le 4 blen (holdfast_int_sub 4 a b).

Definition holdfast_Span_Disjoint (A : Type@{holdfast_u0}) (a b : holdfast_Span A) : bool :=
  holdfast_extents_disjoint (holdfast_Span_Base A a) (holdfast_Span_Length A a)
    (holdfast_Span_Base A b) (holdfast_Span_Length A b).

Definition holdfast_Span_Read (A : Type@{holdfast_u0}) (s : holdfast_Span A) (idx : holdfast_int (4 : nat)) : holdfast_int (0 : nat) :=
  holdfast_store_lookup (holdfast_Span_Store A s) idx.

Definition holdfast_Span_Write (A : Type@{holdfast_u0}) (s : holdfast_Span A) (idx : holdfast_int (4 : nat)) (val : holdfast_int (0 : nat)) : holdfast_Span A :=
  holdfast_mk_span A
    (holdfast_Span_Base A s)
    (holdfast_Span_Length A s)
    (holdfast_Span_Tag A s)
    (holdfast_Span_PermRead A s)
    (holdfast_Span_PermWrite A s)
    (holdfast_bs_write idx val (holdfast_Span_Store A s)).

Definition holdfast_Span_Fill (A : Type@{holdfast_u0}) (s : holdfast_Span A) (off count : holdfast_int (4 : nat)) (val : holdfast_int (0 : nat)) : holdfast_Span A :=
  holdfast_mk_span A
    (holdfast_Span_Base A s)
    (holdfast_Span_Length A s)
    (holdfast_Span_Tag A s)
    (holdfast_Span_PermRead A s)
    (holdfast_Span_PermWrite A s)
    (holdfast_bs_fill off count val (holdfast_Span_Store A s)).

Definition holdfast_Span_Slice (A : Type@{holdfast_u0}) (s : holdfast_Span A) (off count : holdfast_int (4 : nat)) : holdfast_Span A :=
  holdfast_mk_span A
    (holdfast_int_add (4 : nat) (holdfast_Span_Base A s) off)
    count
    (holdfast_Span_Tag A s)
    (holdfast_Span_PermRead A s)
    (holdfast_Span_PermWrite A s)
    (holdfast_bs_slice off count (holdfast_Span_Store A s)).

Definition holdfast_Span_CopyPrefix (A : Type@{holdfast_u0}) (dst src : holdfast_Span A) (count : holdfast_int (4 : nat)) : holdfast_Span A :=
  holdfast_mk_span A
    (holdfast_Span_Base A dst)
    (holdfast_Span_Length A dst)
    (holdfast_Span_Tag A dst)
    (holdfast_Span_PermRead A dst)
    (holdfast_Span_PermWrite A dst)
    (holdfast_bs_copy holdfast_usize_zero holdfast_usize_zero count (holdfast_Span_Store A src) (holdfast_Span_Store A dst)).

Definition holdfast_Span_Restore (A : Type@{holdfast_u0}) (parent view : holdfast_Span A) : holdfast_Span A :=
  holdfast_mk_span A
    (holdfast_Span_Base A parent)
    (holdfast_Span_Length A parent)
    (holdfast_Span_Tag A parent)
    (holdfast_Span_PermRead A parent)
    (holdfast_Span_PermWrite A parent)
    (holdfast_bs_shift_onto (holdfast_Span_Store A parent) (holdfast_store_slice_offset (holdfast_Span_Store A view)) (holdfast_Span_Store A view)).

Definition holdfast_Span_ReplaceStore (A : Type@{holdfast_u0}) (owner updated : holdfast_Span A) : holdfast_Span A :=
  holdfast_mk_span A
    (holdfast_Span_Base A owner)
    (holdfast_Span_Length A owner)
    (holdfast_Span_Tag A owner)
    (holdfast_Span_PermRead A owner)
    (holdfast_Span_PermWrite A owner)
    (holdfast_Span_Store A updated).

Definition holdfast_Span_Read_write_same (A : Type@{holdfast_u0}) (s : holdfast_Span A) (idx : holdfast_int (4 : nat)) (val : holdfast_int (0 : nat))
    : @Corelib.Init.Logic.eq (holdfast_int (0 : nat))
        (holdfast_Span_Read A (holdfast_Span_Write A s idx val) idx)
        val :=
  @Corelib.Init.Logic.f_equal bool (holdfast_int (0 : nat))
    (fun b : bool => if b then val else holdfast_store_lookup (holdfast_Span_Store A s) idx)
    (holdfast_int_eq (4 : nat) idx idx)
    true
    (holdfast_int_eq_refl (4 : nat) idx).

Definition holdfast_Span_Read_write_other_ne (A : Type@{holdfast_u0}) (s : holdfast_Span A) (widx ridx : holdfast_int (4 : nat)) (val : holdfast_int (0 : nat))
    (hne : @Corelib.Init.Logic.eq bool (holdfast_int_ne (4 : nat) widx ridx) true)
    : @Corelib.Init.Logic.eq (holdfast_int (0 : nat))
        (holdfast_Span_Read A (holdfast_Span_Write A s widx val) ridx)
        (holdfast_Span_Read A s ridx) :=
  @Corelib.Init.Logic.f_equal bool (holdfast_int (0 : nat))
    (fun b : bool => if b then val else holdfast_store_lookup (holdfast_Span_Store A s) ridx)
    (holdfast_int_eq (4 : nat) ridx widx)
    false
    (holdfast_int_eq_sym_false (4 : nat) widx ridx (holdfast_int_ne_false (4 : nat) widx ridx hne)).

Definition holdfast_int_lt_ge_false (P : Type@{holdfast_u0}) (a b c : holdfast_int (4 : nat))
    (hab : @Corelib.Init.Logic.eq bool (holdfast_int_lt (4 : nat) a b) true)
    (hcb : @Corelib.Init.Logic.eq bool (holdfast_int_ge (4 : nat) c b) true)
    (hca : @Corelib.Init.Logic.eq bool (holdfast_int_eq (4 : nat) c a) true) : P :=
  holdfast_bits_ult_ule_false P (holdfast_int_bits (4 : nat) a) (holdfast_int_bits (4 : nat) b) hab
    (match holdfast_int_eq_true (4 : nat) c a hca in (@Corelib.Init.Logic.eq _ _ a0)
       return (@Corelib.Init.Logic.eq bool (holdfast_int_ge (4 : nat) a0 b) true) with
     | @Corelib.Init.Logic.eq_refl _ _ => hcb
     end).

Definition holdfast_store_lookup_write_ge (widx hi idx : holdfast_int (4 : nat)) (val : holdfast_int (0 : nat)) (rest : holdfast_ByteStore)
    (hw : @Corelib.Init.Logic.eq bool (holdfast_int_lt (4 : nat) widx hi) true)
    (hge : @Corelib.Init.Logic.eq bool (holdfast_int_ge (4 : nat) idx hi) true)
    : @Corelib.Init.Logic.eq (holdfast_int (0 : nat))
        (holdfast_store_lookup (holdfast_bs_write widx val rest) idx)
        (holdfast_store_lookup rest idx) :=
  match holdfast_int_eq (4 : nat) idx widx as b
    return (@Corelib.Init.Logic.eq bool (holdfast_int_eq (4 : nat) idx widx) b ->
            @Corelib.Init.Logic.eq (holdfast_int (0 : nat))
              (if b then val else holdfast_store_lookup rest idx)
              (holdfast_store_lookup rest idx)) with
  | true => fun heq =>
      holdfast_int_lt_ge_false
        (@Corelib.Init.Logic.eq (holdfast_int (0 : nat)) val (holdfast_store_lookup rest idx))
        widx hi idx hw hge heq
  | false => fun _ => @Corelib.Init.Logic.eq_refl (holdfast_int (0 : nat)) (holdfast_store_lookup rest idx)
  end (@Corelib.Init.Logic.eq_refl bool (holdfast_int_eq (4 : nat) idx widx)).

Lemma holdfast_word_bits_length : forall n (w : holdfast_word n), holdfast_bits_len (holdfast_word_bits w) = n.
Proof. intros n w; induction w; simpl; congruence. Qed.

Definition holdfast_in_extent_ge_elim (P : Type@{holdfast_u0}) (base len hi idx : holdfast_int (4 : nat))
    (hbound : @Corelib.Init.Logic.eq bool (holdfast_int_le (4 : nat) (holdfast_extent_end base len) hi) true)
    (hge : @Corelib.Init.Logic.eq bool (holdfast_int_ge (4 : nat) idx hi) true)
    (hext : @Corelib.Init.Logic.eq bool (holdfast_in_extent idx base len) true) : P :=
  holdfast_bits_ult_ule_false P (holdfast_int_bits (4 : nat) idx) (holdfast_int_bits (4 : nat) hi)
    (holdfast_bits_ult_ule_trans
      (holdfast_int_bits (4 : nat) idx)
      (holdfast_int_bits (4 : nat) (holdfast_extent_end base len))
      (holdfast_int_bits (4 : nat) hi)
      (holdfast_and_right
        (holdfast_int_le (4 : nat) base idx)
        (holdfast_int_lt (4 : nat) idx (holdfast_extent_end base len))
        hext)
      hbound)
    hge.

Definition holdfast_store_lookup_fill_ge (base len hi idx : holdfast_int (4 : nat)) (val : holdfast_int (0 : nat)) (rest : holdfast_ByteStore)
    (hbound : @Corelib.Init.Logic.eq bool (holdfast_int_le (4 : nat) (holdfast_extent_end base len) hi) true)
    (hge : @Corelib.Init.Logic.eq bool (holdfast_int_ge (4 : nat) idx hi) true)
    : @Corelib.Init.Logic.eq (holdfast_int (0 : nat))
        (holdfast_store_lookup (holdfast_bs_fill base len val rest) idx)
        (holdfast_store_lookup rest idx) :=
  match holdfast_in_extent idx base len as b
    return (@Corelib.Init.Logic.eq bool (holdfast_in_extent idx base len) b ->
            @Corelib.Init.Logic.eq (holdfast_int (0 : nat))
              (if b then val else holdfast_store_lookup rest idx)
              (holdfast_store_lookup rest idx)) with
  | true => fun hext =>
      holdfast_in_extent_ge_elim
        (@Corelib.Init.Logic.eq (holdfast_int (0 : nat)) val (holdfast_store_lookup rest idx))
        base len hi idx hbound hge hext
  | false => fun _ => @Corelib.Init.Logic.eq_refl (holdfast_int (0 : nat)) (holdfast_store_lookup rest idx)
  end (@Corelib.Init.Logic.eq_refl bool (holdfast_in_extent idx base len)).

Definition holdfast_store_lookup_copy_ge (dbase sbase count hi idx : holdfast_int (4 : nat)) (src_st rest : holdfast_ByteStore)
    (hbound : @Corelib.Init.Logic.eq bool (holdfast_int_le (4 : nat) (holdfast_extent_end dbase count) hi) true)
    (hge : @Corelib.Init.Logic.eq bool (holdfast_int_ge (4 : nat) idx hi) true)
    : @Corelib.Init.Logic.eq (holdfast_int (0 : nat))
        (holdfast_store_lookup (holdfast_bs_copy dbase sbase count src_st rest) idx)
        (holdfast_store_lookup rest idx) :=
  match holdfast_in_extent idx dbase count as b
    return (@Corelib.Init.Logic.eq bool (holdfast_in_extent idx dbase count) b ->
            @Corelib.Init.Logic.eq (holdfast_int (0 : nat))
              (if b then holdfast_store_lookup src_st (holdfast_int_add (4 : nat) sbase (holdfast_int_sub (4 : nat) idx dbase))
               else holdfast_store_lookup rest idx)
              (holdfast_store_lookup rest idx)) with
  | true => fun hext =>
      holdfast_in_extent_ge_elim
        (@Corelib.Init.Logic.eq (holdfast_int (0 : nat))
          (holdfast_store_lookup src_st (holdfast_int_add (4 : nat) sbase (holdfast_int_sub (4 : nat) idx dbase)))
          (holdfast_store_lookup rest idx))
        dbase count hi idx hbound hge hext
  | false => fun _ => @Corelib.Init.Logic.eq_refl (holdfast_int (0 : nat)) (holdfast_store_lookup rest idx)
  end (@Corelib.Init.Logic.eq_refl bool (holdfast_in_extent idx dbase count)).

Definition holdfast_Congr (A B : Type@{holdfast_u0}) (x y : A) (f : A -> B)
    (p : @Corelib.Init.Logic.eq A x y) : @Corelib.Init.Logic.eq B (f x) (f y) :=
  @Corelib.Init.Logic.f_equal A B f x y p.

Lemma holdfast_freeze_observe (A : Type@{holdfast_u0}) (initial frozen : A)
    (same : initial = frozen) (P : A -> Type@{holdfast_u0}) (observe : forall a, P a) :
    @eq_rect A initial P (observe initial) frozen same = observe frozen.
Proof. destruct same. reflexivity. Qed.

Fixpoint holdfast_Vec (A : Type@{holdfast_u0}) (n : nat) {struct n} : Type@{holdfast_u0} :=
  match n with
  | O => unit
  | S k => @prod A (holdfast_Vec A k)
  end.
Definition holdfast_VNil (A : Type@{holdfast_u0}) (_ : unit) : holdfast_Vec A O := tt.
Definition holdfast_VCons (A : Type@{holdfast_u0}) (n : nat) (x : A) (xs : holdfast_Vec A n)
    : holdfast_Vec A (S n) := @pair A (holdfast_Vec A n) x xs.

Inductive holdfast_Fin : nat -> Type@{holdfast_u0} :=
| holdfast_fzero : forall n : nat, holdfast_Fin (S n)
| holdfast_fsucc : forall n : nat, holdfast_Fin n -> holdfast_Fin (S n).
Definition holdfast_FZero (n : nat) (_ : unit) : holdfast_Fin (S n) := holdfast_fzero n.
Definition holdfast_FSucc (n : nat) (i : holdfast_Fin n) : holdfast_Fin (S n) := holdfast_fsucc n i.
Fixpoint holdfast_finite_offset (n i : nat) {struct n} : holdfast_Fin (S n) :=
  match n as k return holdfast_Fin (S k) with
  | O => holdfast_fzero O
  | S k => match i with
           | O => holdfast_fzero (S k)
           | S j => holdfast_fsucc (S k) (holdfast_finite_offset k j)
           end
  end.
Fixpoint holdfast_lookup (A : Type@{holdfast_u0}) (n : nat) (i : holdfast_Fin n) {struct i}
    : holdfast_Vec A n -> A :=
  match i in holdfast_Fin size return holdfast_Vec A size -> A with
  | holdfast_fzero k => fun v => @fst A (holdfast_Vec A k) v
  | holdfast_fsucc k j => fun v => holdfast_lookup A k j (@snd A (holdfast_Vec A k) v)
  end.
Definition holdfast_At (A : Type@{holdfast_u0}) (n : nat) (xs : holdfast_Vec A n) (i : holdfast_Fin n)
    : A := holdfast_lookup A n i xs.
Fixpoint holdfast_Vec_At_Nat (A : Type@{holdfast_u0}) (n : nat) (d : A) (idx : nat) {struct n}
    : holdfast_Vec A n -> A :=
  match n return holdfast_Vec A n -> A with
  | O => fun _ => d
  | S k => fun v =>
      match idx with
      | O => @fst A (holdfast_Vec A k) v
      | S j => holdfast_Vec_At_Nat A k d j (@snd A (holdfast_Vec A k) v)
      end
  end.
Fixpoint holdfast_Vec_Update (A : Type@{holdfast_u0}) (n : nat) (idx : nat) (val : A) {struct n}
    : holdfast_Vec A n -> holdfast_Vec A n :=
  match n return holdfast_Vec A n -> holdfast_Vec A n with
  | O => fun v => v
  | S k => fun v =>
      match idx with
      | O => @pair A (holdfast_Vec A k) val (@snd A (holdfast_Vec A k) v)
      | S j => @pair A (holdfast_Vec A k) (@fst A (holdfast_Vec A k) v) (holdfast_Vec_Update A k j val (@snd A (holdfast_Vec A k) v))
      end
  end.
Definition holdfast_ByteLength (n : nat) (_ : holdfast_Vec nat n) : nat := n.

Definition holdfast_nat_to_usize (n : nat) : holdfast_int (4 : nat) :=
  holdfast_mk_int (4 : nat) (holdfast_nat_to_bits @USIZE_BITS@ n).

Inductive holdfast_Seq (A : Type@{holdfast_u0}) : Type@{holdfast_u0} :=
| holdfast_Seq_Empty : holdfast_Seq A
| holdfast_Seq_Cons : A -> holdfast_Seq A -> holdfast_Seq A.

Definition holdfast_Seq_Singleton (A : Type@{holdfast_u0}) (x : A) : holdfast_Seq A :=
  holdfast_Seq_Cons A x (holdfast_Seq_Empty A).

Fixpoint holdfast_Seq_Count (A : Type@{holdfast_u0}) (s : holdfast_Seq A) {struct s} : nat :=
  match s with
  | holdfast_Seq_Empty _ => O
  | holdfast_Seq_Cons _ _ xs => S (holdfast_Seq_Count A xs)
  end.

Fixpoint holdfast_Seq_At (A : Type@{holdfast_u0}) (d : A) (s : holdfast_Seq A) (idx : nat) {struct s} : A :=
  match s with
  | holdfast_Seq_Empty _ => d
  | holdfast_Seq_Cons _ x xs =>
      match idx with
      | O => x
      | S k => holdfast_Seq_At A d xs k
      end
  end.

Fixpoint holdfast_Seq_Update (A : Type@{holdfast_u0}) (s : holdfast_Seq A) (idx : nat) (val : A) {struct s} : holdfast_Seq A :=
  match s with
  | holdfast_Seq_Empty _ => holdfast_Seq_Empty A
  | holdfast_Seq_Cons _ x xs =>
      match idx with
      | O => holdfast_Seq_Cons A val xs
      | S k => holdfast_Seq_Cons A x (holdfast_Seq_Update A xs k val)
      end
  end.

Fixpoint holdfast_Seq_Append (A : Type@{holdfast_u0}) (a b : holdfast_Seq A) {struct a} : holdfast_Seq A :=
  match a with
  | holdfast_Seq_Empty _ => b
  | holdfast_Seq_Cons _ x xs => holdfast_Seq_Cons A x (holdfast_Seq_Append A xs b)
  end.

Inductive holdfast_TextBuilder (capacity : nat) : Type@{holdfast_u0} :=
| holdfast_text_builder : bool -> holdfast_Seq nat -> holdfast_TextBuilder capacity.
Definition holdfast_EmptyBuilder (capacity : nat) (_ : unit) : holdfast_TextBuilder capacity :=
  holdfast_text_builder capacity true (holdfast_Seq_Empty nat).
Definition holdfast_FormatStep (capacity : nat) (builder : holdfast_TextBuilder capacity) (chunk : holdfast_Seq nat)
    : holdfast_TextBuilder capacity :=
  match builder with
  | holdfast_text_builder _ ok used =>
      if holdfast_and ok (Nat.leb (Nat.add (holdfast_Seq_Count nat used) (holdfast_Seq_Count nat chunk)) capacity)
      then holdfast_text_builder capacity true (holdfast_Seq_Append nat used chunk)
      else holdfast_text_builder capacity false used
  end.
Definition holdfast_Fits (capacity : nat) (builder : holdfast_TextBuilder capacity) : bool :=
  match builder with holdfast_text_builder _ ok _ => ok end.
Definition holdfast_WrittenBytes (capacity : nat) (builder : holdfast_TextBuilder capacity) : holdfast_Seq nat :=
  match builder with holdfast_text_builder _ _ used => used end.
Definition holdfast_Written (capacity : nat) (builder : holdfast_TextBuilder capacity) : nat :=
  holdfast_Seq_Count nat (holdfast_WrittenBytes capacity builder).

Fixpoint holdfast_utf8_check (s : holdfast_Seq nat) (remaining low high : nat) {struct s} : bool :=
  match s with
  | holdfast_Seq_Empty _ => Nat.eqb remaining 0
  | holdfast_Seq_Cons _ b tail =>
      match remaining with
      | S k => holdfast_and (holdfast_and (Nat.leb low b) (Nat.leb b high)) (holdfast_utf8_check tail k 128 191)
      | O => if Nat.ltb b 128 then holdfast_utf8_check tail 0 0 0 else
             if Nat.ltb b 194 then false else
             if Nat.ltb b 224 then holdfast_utf8_check tail 1 128 191 else
             if Nat.ltb b 240 then holdfast_utf8_check tail 2
                 (if Nat.eqb b 224 then 160 else 128) (if Nat.eqb b 237 then 159 else 191) else
             if Nat.leb b 244 then holdfast_utf8_check tail 3
                 (if Nat.eqb b 240 then 144 else 128) (if Nat.eqb b 244 then 143 else 191) else false
      end
  end.
Definition holdfast_ValidUtf8 (s : holdfast_Seq nat) := holdfast_utf8_check s 0 0 0.

Fixpoint holdfast_hex_digits (count : nat) (upper : bool) (bs : holdfast_bits) : holdfast_Seq nat :=
  match count with
  | O => holdfast_Seq_Empty nat
  | S k =>
      let step := fun (n : nat) (xs : holdfast_bits) => Nat.add (Nat.double n) (if holdfast_bits_head xs then 1 else 0) in
      let t1 := holdfast_bits_tail bs in let t2 := holdfast_bits_tail t1 in let t3 := holdfast_bits_tail t2 in
      let digit := step (step (step (step 0 bs) t1) t2) t3 in
      let code := if Nat.ltb digit 10 then Nat.add 48 digit else Nat.add (if upper then 55 else 87) digit in
      holdfast_Seq_Cons nat code (holdfast_hex_digits k upper (holdfast_bits_tail t3))
  end.
Definition holdfast_nat_hex_bytes (minimum : nat) (upper : bool) (value : nat) :=
  let n := holdfast_nat_hex_width minimum value in holdfast_hex_digits n upper (holdfast_nat_to_bits (Nat.mul 4 n) value).
Definition holdfast_int_hex_bytes (tag minimum : nat) (upper : bool) (value : holdfast_int tag) :=
  let n := holdfast_int_hex_width tag minimum value in
  holdfast_hex_digits n upper (holdfast_bits_resize (Nat.mul 4 n) false (holdfast_int_bits tag value)).

Fixpoint holdfast_Seq_Take (A : Type@{holdfast_u0}) (s : holdfast_Seq A) (n : nat) {struct n} : holdfast_Seq A :=
  match n with
  | O => holdfast_Seq_Empty A
  | S k =>
      match s with
      | holdfast_Seq_Empty _ => holdfast_Seq_Empty A
      | holdfast_Seq_Cons _ x xs => holdfast_Seq_Cons A x (holdfast_Seq_Take A xs k)
      end
  end.

Fixpoint holdfast_Seq_Skip (A : Type@{holdfast_u0}) (s : holdfast_Seq A) (n : nat) {struct n} : holdfast_Seq A :=
  match n with
  | O => s
  | S k =>
      match s with
      | holdfast_Seq_Empty _ => holdfast_Seq_Empty A
      | holdfast_Seq_Cons _ _ xs => holdfast_Seq_Skip A xs k
      end
  end.

Definition holdfast_Seq_Slice (A : Type@{holdfast_u0}) (s : holdfast_Seq A) (off cnt : nat) : holdfast_Seq A :=
  holdfast_Seq_Take A (holdfast_Seq_Skip A s off) cnt.

Fixpoint holdfast_Seq_All (A : Type@{holdfast_u0}) (s : holdfast_Seq A) (p : A -> bool) {struct s} : bool :=
  match s with
  | holdfast_Seq_Empty _ => true
  | holdfast_Seq_Cons _ x xs => holdfast_and (p x) (holdfast_Seq_All A xs p)
  end.

Fixpoint holdfast_Seq_Any (A : Type@{holdfast_u0}) (s : holdfast_Seq A) (p : A -> bool) {struct s} : bool :=
  match s with
  | holdfast_Seq_Empty _ => false
  | holdfast_Seq_Cons _ x xs => holdfast_or (p x) (holdfast_Seq_Any A xs p)
  end.

Fixpoint holdfast_Seq_Eq (A : Type@{holdfast_u0}) (eqA : A -> A -> bool) (a b : holdfast_Seq A) {struct a} : bool :=
  match a, b with
  | holdfast_Seq_Empty _, holdfast_Seq_Empty _ => true
  | holdfast_Seq_Cons _ x xs, holdfast_Seq_Cons _ y ys => holdfast_and (eqA x y) (holdfast_Seq_Eq A eqA xs ys)
  | _, _ => false
  end.

Fixpoint holdfast_Vec_Model (A : Type@{holdfast_u0}) (n : nat) {struct n} : holdfast_Vec A n -> holdfast_Seq A :=
  match n return holdfast_Vec A n -> holdfast_Seq A with
  | O => fun _ => holdfast_Seq_Empty A
  | S k => fun v => holdfast_Seq_Cons A (@fst A (holdfast_Vec A k) v) (holdfast_Vec_Model A k (@snd A (holdfast_Vec A k) v))
  end.

Fixpoint holdfast_Seq_Tabulate (A : Type@{holdfast_u0}) (n : nat) (f : nat -> A) : holdfast_Seq A :=
  match n with
  | O => holdfast_Seq_Empty A
  | S k => holdfast_Seq_Cons A (f O) (holdfast_Seq_Tabulate A k (fun i => f (S i)))
  end.

Lemma holdfast_Seq_Count_Tabulate : forall (A : Type@{holdfast_u0}) n (f : nat -> A),
  holdfast_Seq_Count A (holdfast_Seq_Tabulate A n f) = n.
Proof. intros A n; induction n; intros f; simpl; auto. Qed.

Lemma holdfast_Seq_At_Tabulate : forall (A : Type@{holdfast_u0}) n (f : nat -> A) (d : A) i,
  holdfast_Seq_At A d (holdfast_Seq_Tabulate A n f) i = if Nat.ltb i n then f i else d.
Proof.
  intros A n; induction n as [|n IH]; intros f d [|i]; simpl; try reflexivity.
  apply (IH (fun j => f (S j)) d i).
Qed.

Definition holdfast_Span_Model (A : Type@{holdfast_u0}) (s : holdfast_Span A) : holdfast_Seq (holdfast_int (0 : nat)) :=
  holdfast_Seq_Tabulate (holdfast_int 0) (holdfast_int_to_nat 4 (holdfast_Span_Length A s))
    (fun i => holdfast_Span_Read A s (holdfast_nat_to_usize i)).

Inductive holdfast_Slots (A : Type@{holdfast_u0}) : nat -> Type@{holdfast_u0} :=
| holdfast_Slots_Mk : forall cap : nat,
    holdfast_int (4 : nat) ->
    holdfast_int (4 : nat) ->
    bool ->
    bool ->
    bool ->
    holdfast_Seq A ->
    holdfast_Seq A ->
    holdfast_Slots A cap.

Definition holdfast_Slots_Capacity (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) : holdfast_int 4 :=
  match s with
  | holdfast_Slots_Mk _ stored _ _ _ _ _ _ _ => holdfast_nat_to_usize stored
  end.

Lemma holdfast_Slots_Capacity_index : forall (A : Type@{holdfast_u0}) cap (s : holdfast_Slots A cap),
    holdfast_Slots_Capacity A cap s = holdfast_nat_to_usize cap.
Proof. intros A cap s; destruct s; reflexivity. Qed.

Definition holdfast_Slots_Base (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) : holdfast_int (4 : nat) :=
  match s with
  | holdfast_Slots_Mk _ _ base _ _ _ _ _ _ => base
  end.

Definition holdfast_Slots_LiveCount (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) : holdfast_int (4 : nat) :=
  match s with
  | holdfast_Slots_Mk _ _ _ live _ _ _ _ _ => live
  end.

Definition holdfast_Slots_Tag (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) : bool :=
  match s with
  | holdfast_Slots_Mk _ _ _ _ tag _ _ _ _ => tag
  end.

Definition holdfast_Slots_PermRead (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) : bool :=
  match s with
  | holdfast_Slots_Mk _ _ _ _ _ pr _ _ _ => pr
  end.

Definition holdfast_Slots_PermWrite (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) : bool :=
  match s with
  | holdfast_Slots_Mk _ _ _ _ _ _ pw _ _ => pw
  end.

Definition holdfast_Slots_RepModel (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) : holdfast_Seq A :=
  match s with
  | holdfast_Slots_Mk _ _ _ _ _ _ _ rep _ => rep
  end.

Definition holdfast_Slots_Model (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) : holdfast_Seq A :=
  match s with
  | holdfast_Slots_Mk _ _ _ _ _ _ _ _ m => m
  end.

Definition holdfast_Slots_CanRead (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) : bool :=
  holdfast_and (holdfast_Slots_Tag A cap s) (holdfast_Slots_PermRead A cap s).

Definition holdfast_Slots_CanWrite (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) : bool :=
  holdfast_and (holdfast_Slots_Tag A cap s) (holdfast_Slots_PermWrite A cap s).

Definition holdfast_Slots_AllocVacant (A : Type@{holdfast_u0}) (cap : nat) (base : holdfast_int (4 : nat)) : holdfast_Slots A cap :=
  holdfast_Slots_Mk A cap base (holdfast_nat_to_usize O) true true true (holdfast_Seq_Empty A) (holdfast_Seq_Empty A).

Definition holdfast_Slots_Write (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) (idx : holdfast_int (4 : nat)) (val : A)
    : holdfast_Slots A cap :=
  let i := holdfast_int_to_nat 4 idx in
  let live := holdfast_Slots_LiveCount A cap s in
  let model := holdfast_Slots_Model A cap s in
  let next := if holdfast_int_eq 4 idx live
              then holdfast_Seq_Append A model (holdfast_Seq_Singleton A val)
              else holdfast_Seq_Update A model i val in
  holdfast_Slots_Mk A cap (holdfast_Slots_Base A cap s)
    (if holdfast_int_eq 4 idx live then holdfast_nat_to_usize (S i) else live)
    (holdfast_Slots_Tag A cap s) (holdfast_Slots_PermRead A cap s) (holdfast_Slots_PermWrite A cap s)
    next next.

Definition holdfast_Slots_Read (A : Type@{holdfast_u0}) (cap : nat) (d : A) (s : holdfast_Slots A cap) (idx : holdfast_int (4 : nat)) : A :=
  holdfast_Seq_At A d (holdfast_Slots_Model A cap s) (holdfast_int_to_nat (4 : nat) idx).

Definition holdfast_Slots_LivePrefix (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) (cnt : holdfast_int (4 : nat)) : bool :=
  holdfast_and (holdfast_Slots_CanRead A cap s)
    (holdfast_and (Nat.leb (holdfast_int_to_nat 4 cnt) cap)
      (holdfast_and (holdfast_int_eq 4 (holdfast_Slots_LiveCount A cap s) cnt)
        (Nat.eqb (holdfast_Seq_Count A (holdfast_Slots_Model A cap s)) (holdfast_int_to_nat 4 cnt)))).

Definition holdfast_Slots_VacantRange (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) (start stop : holdfast_int (4 : nat)) : bool :=
  holdfast_and (holdfast_Slots_CanWrite A cap s)
    (holdfast_and (holdfast_int_le 4 (holdfast_Slots_LiveCount A cap s) start)
      (holdfast_and (holdfast_int_le 4 start stop) (Nat.leb (holdfast_int_to_nat 4 stop) cap))).

Definition holdfast_Slots_Disjoint (A : Type@{holdfast_u0}) (n m : nat) (a : holdfast_Slots A n) (b : holdfast_Slots A m) : bool :=
  let x := holdfast_int_to_nat 4 (holdfast_Slots_Base A n a) in
  let y := holdfast_int_to_nat 4 (holdfast_Slots_Base A m b) in
  holdfast_or (holdfast_or (Nat.eqb n O) (Nat.eqb m O))
    (holdfast_or (Nat.leb (Nat.add x n) y) (Nat.leb (Nat.add y m) x)).

Definition holdfast_Slots_RepEqual (A : Type@{holdfast_u0}) (n m : nat) (same : A -> A -> bool)
    (dst : holdfast_Slots A n) (src : holdfast_Slots A m) (cnt : holdfast_int 4) : bool :=
  let k := holdfast_int_to_nat 4 cnt in
  let rep := holdfast_Seq_Take A (holdfast_Slots_RepModel A n dst) k in
  let model := holdfast_Seq_Take A (holdfast_Slots_Model A m src) k in
  holdfast_and (Nat.eqb (holdfast_Seq_Count A rep) k) (holdfast_Seq_Eq A same rep model).

Definition holdfast_Slots_CopyRepresentation (A : Type@{holdfast_u0}) (n m : nat) (src : holdfast_Slots A n) (dst : holdfast_Slots A m) (cnt : holdfast_int (4 : nat))
    : holdfast_Slots A m :=
  holdfast_Slots_Mk A m
    (holdfast_Slots_Base A m dst)
    (holdfast_nat_to_usize O)
    (holdfast_Slots_Tag A m dst)
    (holdfast_Slots_PermRead A m dst)
    (holdfast_Slots_PermWrite A m dst)
    (holdfast_Seq_Take A (holdfast_Slots_Model A n src) (holdfast_int_to_nat 4 cnt))
    (holdfast_Seq_Empty A).

Definition holdfast_Slots_TransferSource (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) (_ : holdfast_int (4 : nat))
    : holdfast_Slots A cap :=
  holdfast_Slots_Mk A cap
    (holdfast_Slots_Base A cap s)
    (holdfast_nat_to_usize O)
    (holdfast_Slots_Tag A cap s)
    (holdfast_Slots_PermRead A cap s)
    (holdfast_Slots_PermWrite A cap s)
    (holdfast_Seq_Empty A)
    (holdfast_Seq_Empty A).

Definition holdfast_Slots_TransferDest (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) (cnt : holdfast_int (4 : nat))
    : holdfast_Slots A cap :=
  holdfast_Slots_Mk A cap
    (holdfast_Slots_Base A cap s)
    cnt
    (holdfast_Slots_Tag A cap s)
    (holdfast_Slots_PermRead A cap s)
    (holdfast_Slots_PermWrite A cap s)
    (holdfast_Slots_RepModel A cap s)
    (holdfast_Slots_RepModel A cap s).

Lemma holdfast_Seq_Count_take_exact : forall (A : Type@{holdfast_u0}) k (xs : holdfast_Seq A),
  Nat.eqb (holdfast_Seq_Count A xs) k = true ->
  Nat.eqb (holdfast_Seq_Count A (holdfast_Seq_Take A xs k)) k = true.
Proof.
  intros A k. induction k as [|k IH]; intros [|x xs] H; simpl in *;
    try reflexivity; try discriminate. exact (IH xs H).
Qed.

Module HoldFastNat.
Lemma add_0_r : forall n : nat, n + 0 = n.
Proof. intro n. symmetry. apply plus_n_O. Qed.

Lemma add_succ_r : forall n m : nat, n + S m = S (n + m).
Proof. intros n m. symmetry. apply plus_n_Sm. Qed.

Lemma add_comm : forall n m : nat, n + m = m + n.
Proof.
  induction n as [|n IH]; intro m; simpl.
  - apply plus_n_O.
  - rewrite IH. apply plus_n_Sm.
Qed.

Lemma add_assoc : forall n m p : nat, n + (m + p) = (n + m) + p.
Proof.
  induction n as [|n IH]; intros m p; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma mul_0_r : forall n : nat, n * 0 = 0.
Proof. intro n. symmetry. apply mult_n_O. Qed.

Lemma mul_succ_r : forall n m : nat, n * S m = n * m + n.
Proof. intros n m. symmetry. apply mult_n_Sm. Qed.

Lemma mul_1_l : forall n : nat, 1 * n = n.
Proof. intro n. simpl. apply add_0_r. Qed.

Lemma mul_1_r : forall n : nat, n * 1 = n.
Proof. intro n. induction n as [|n IH]; simpl; [reflexivity | f_equal; exact IH]. Qed.

Lemma mul_add_distr_r : forall n m p : nat, (n + m) * p = n * p + m * p.
Proof.
  induction n as [|n IH]; intros m p; simpl; [reflexivity |].
  rewrite IH, add_assoc. reflexivity.
Qed.

Lemma mul_comm : forall n m : nat, n * m = m * n.
Proof.
  induction n as [|n IH]; intro m; simpl.
  - apply mult_n_O.
  - rewrite mul_succ_r, IH, add_comm. reflexivity.
Qed.

Lemma mul_add_distr_l : forall n m p : nat, n * (m + p) = n * m + n * p.
Proof.
  intros n m p. rewrite mul_comm, mul_add_distr_r, (mul_comm m n), (mul_comm p n). reflexivity.
Qed.

Lemma mul_assoc : forall n m p : nat, n * (m * p) = (n * m) * p.
Proof.
  induction n as [|n IH]; intros m p; simpl; [reflexivity |].
  rewrite mul_add_distr_r, IH. reflexivity.
Qed.

Lemma le_trans : forall n m p : nat, n <= m -> m <= p -> n <= p.
Proof.
  intros n m p H1 H2. induction H2 as [|p H2 IH]; [exact H1 | apply le_S, IH].
Qed.

Lemma le_succ_diag_r : forall n : nat, n <= S n.
Proof. intro n. apply le_S, le_n. Qed.

Lemma nle_succ_diag_l : forall n : nat, S n <= n -> False.
Proof.
  induction n as [|n IH]; intro H; [inversion H | apply IH, le_S_n; exact H].
Qed.

Lemma le_antisymm : forall n m : nat, n <= m -> m <= n -> n = m.
Proof.
  induction n as [|n IH]; intros [|m] H1 H2; try reflexivity;
    try (inversion H1; fail); try (inversion H2; fail).
  f_equal. apply IH; apply le_S_n; assumption.
Qed.

Lemma add_le_mono_l : forall n m p : nat, n <= m -> p + n <= p + m.
Proof.
  intros n m p H. induction p as [|p IH]; simpl; [exact H | apply le_n_S, IH].
Qed.

Lemma add_le_mono_r : forall n m p : nat, n <= m -> n + p <= m + p.
Proof.
  intros n m p H. rewrite (add_comm n p), (add_comm m p). apply add_le_mono_l, H.
Qed.

Lemma add_le_mono : forall n m p q : nat, n <= m -> p <= q -> n + p <= m + q.
Proof.
  intros n m p q H1 H2. eapply le_trans; [apply add_le_mono_r, H1 | apply add_le_mono_l, H2].
Qed.

Lemma add_le_cancel_l : forall n m p : nat, p + n <= p + m -> n <= m.
Proof.
  intros n m p. induction p as [|p IH]; simpl; intro H; [exact H | apply IH, le_S_n, H].
Qed.

Lemma add_le_cancel_r : forall n m p : nat, n + p <= m + p -> n <= m.
Proof.
  intros n m p H. rewrite (add_comm n p), (add_comm m p) in H. eapply add_le_cancel_l, H.
Qed.

Lemma add_lt_mono_l : forall n m p : nat, n < m -> p + n < p + m.
Proof.
  intros n m p H. unfold lt in *. rewrite <- add_succ_r. apply add_le_mono_l, H.
Qed.

Lemma add_lt_mono_r : forall n m p : nat, n < m -> n + p < m + p.
Proof.
  intros n m p H. unfold lt in *. change (S n + p <= m + p). apply add_le_mono_r, H.
Qed.

Lemma add_lt_cancel_l : forall n m p : nat, p + n < p + m -> n < m.
Proof.
  intros n m p H. unfold lt in *. rewrite <- add_succ_r in H. eapply add_le_cancel_l, H.
Qed.

Lemma add_lt_cancel_r : forall n m p : nat, n + p < m + p -> n < m.
Proof.
  intros n m p H. unfold lt in *. change (S n + p <= m + p) in H. eapply add_le_cancel_r, H.
Qed.

Lemma sub_add : forall n m : nat, n <= m -> (m - n) + n = m.
Proof.
  induction n as [|n IH]; intros [|m] H; simpl; try reflexivity.
  - f_equal. apply add_0_r.
  - inversion H.
  - rewrite add_succ_r. f_equal. apply IH, le_S_n, H.
Qed.

Lemma double_lt_S : forall p q : nat, p < q -> 2 * p + 1 < 2 * q.
Proof.
  intros p q H. unfold lt in *. simpl. rewrite !add_0_r, !add_succ_r, add_0_r.
  rewrite <- (add_succ_r p p). change (S p + S p <= q + q). apply add_le_mono; exact H.
Qed.

Lemma double_lt : forall p q : nat, p < q -> 2 * p < 2 * q.
Proof.
  intros p q H. unfold lt in *. simpl. rewrite !add_0_r.
  change (S p + p <= q + q). apply add_le_mono; [exact H | eapply le_trans; [apply le_succ_diag_r | exact H]].
Qed.

Lemma eqb_refl : forall n : nat, Nat.eqb n n = true.
Proof. induction n as [|n IH]; simpl; [reflexivity | exact IH]. Qed.

Lemma eqb_eq : forall n m : nat, Nat.eqb n m = true <-> n = m.
Proof.
  induction n as [|n IH]; intros [|m]; simpl; split; intro H; try reflexivity; try discriminate.
  - f_equal. apply (proj1 (IH m) H).
  - injection H as H. apply (proj2 (IH m) H).
Qed.

Lemma eqb_sym : forall n m : nat, Nat.eqb n m = Nat.eqb m n.
Proof.
  induction n as [|n IH]; intros [|m]; simpl; [reflexivity | reflexivity | reflexivity | apply IH].
Qed.

Lemma leb_refl : forall n : nat, Nat.leb n n = true.
Proof. induction n as [|n IH]; simpl; [reflexivity | exact IH]. Qed.

Lemma leb_le : forall n m : nat, Nat.leb n m = true <-> n <= m.
Proof.
  induction n as [|n IH]; intros [|m]; simpl; split; intro H;
    try apply le_0_n; try reflexivity; try discriminate; try (inversion H; fail).
  - apply le_n_S, (proj1 (IH m) H).
  - apply (proj2 (IH m)), le_S_n, H.
Qed.

Lemma leb_gt : forall n m : nat, Nat.leb n m = false <-> m < n.
Proof.
  induction n as [|n IH]; intros [|m]; simpl; split; intro H;
    try discriminate; try (inversion H; fail); try apply le_n_S, le_0_n; try reflexivity.
  - apply le_n_S, (proj1 (IH m) H).
  - apply (proj2 (IH m)), le_S_n, H.
Qed.

Lemma ltb_lt : forall n m : nat, Nat.ltb n m = true <-> n < m.
Proof. intros n m. apply leb_le. Qed.

Lemma ltb_ge : forall n m : nat, Nat.ltb n m = false <-> m <= n.
Proof.
  intros n m. unfold Nat.ltb. split; intro H;
    [apply le_S_n, (proj1 (leb_gt (S n) m) H) | apply (proj2 (leb_gt (S n) m)), le_n_S, H].
Qed.

Lemma ltb_irrefl : forall n : nat, Nat.ltb n n = false.
Proof. intro n. apply ltb_ge, le_n. Qed.

Lemma leb_to_le : forall n m : nat, Nat.leb n m = true -> n <= m.
Proof. intros n m H. exact (proj1 (leb_le n m) H). Qed.
Lemma le_to_leb : forall n m : nat, n <= m -> Nat.leb n m = true.
Proof. intros n m H. exact (proj2 (leb_le n m) H). Qed.
Lemma leb_to_gt : forall n m : nat, Nat.leb n m = false -> m < n.
Proof. intros n m H. exact (proj1 (leb_gt n m) H). Qed.
Lemma ltb_to_lt : forall n m : nat, Nat.ltb n m = true -> n < m.
Proof. intros n m H. exact (proj1 (ltb_lt n m) H). Qed.
Lemma lt_to_ltb : forall n m : nat, n < m -> Nat.ltb n m = true.
Proof. intros n m H. exact (proj2 (ltb_lt n m) H). Qed.
Lemma ltb_to_ge : forall n m : nat, Nat.ltb n m = false -> m <= n.
Proof. intros n m H. exact (proj1 (ltb_ge n m) H). Qed.
Lemma eqb_to_eq : forall n m : nat, Nat.eqb n m = true -> n = m.
Proof. intros n m H. exact (proj1 (eqb_eq n m) H). Qed.
End HoldFastNat.

Lemma holdfast_nat_leb_trans (a b c : nat) :
  Nat.leb a b = true -> Nat.leb b c = true -> Nat.leb a c = true.
Proof.
  intros H1 H2. apply HoldFastNat.le_to_leb.
  exact (HoldFastNat.le_trans a b c (HoldFastNat.leb_to_le a b H1) (HoldFastNat.leb_to_le b c H2)).
Qed.

Lemma holdfast_nat_leb_succ_self (a : nat) : Nat.leb a (S a) = true.
Proof. apply HoldFastNat.le_to_leb, HoldFastNat.le_succ_diag_r. Qed.

Lemma holdfast_nat_leb_of_ltb_false (a b : nat) :
  Nat.ltb a b = false -> Nat.leb b a = true.
Proof. intro H. apply HoldFastNat.le_to_leb, HoldFastNat.ltb_to_ge, H. Qed.

Lemma holdfast_nat_ltb_of_leb_false (a b : nat) :
  Nat.leb a b = false -> Nat.ltb b a = true.
Proof. intro H. apply HoldFastNat.lt_to_ltb, HoldFastNat.leb_to_gt, H. Qed.

Lemma holdfast_nat_leb_add_right (a b offset : nat) :
  Nat.leb a b = true -> Nat.leb (a + offset) (b + offset) = true.
Proof. intro H. apply HoldFastNat.le_to_leb, HoldFastNat.add_le_mono_r, HoldFastNat.leb_to_le, H. Qed.

Lemma holdfast_nat_leb_add_left (a b offset : nat) :
  Nat.leb a b = true -> Nat.leb (offset + a) (offset + b) = true.
Proof. intro H. apply HoldFastNat.le_to_leb, HoldFastNat.add_le_mono_l, HoldFastNat.leb_to_le, H. Qed.

Lemma holdfast_nat_ltb_add_right (a b offset : nat) :
  Nat.ltb a b = true -> Nat.ltb (a + offset) (b + offset) = true.
Proof. intro H. apply HoldFastNat.lt_to_ltb, HoldFastNat.add_lt_mono_r, HoldFastNat.ltb_to_lt, H. Qed.

Lemma holdfast_nat_ltb_add_left (a b offset : nat) :
  Nat.ltb a b = true -> Nat.ltb (offset + a) (offset + b) = true.
Proof. intro H. apply HoldFastNat.lt_to_ltb, HoldFastNat.add_lt_mono_l, HoldFastNat.ltb_to_lt, H. Qed.

Lemma holdfast_nat_leb_cancel_right (a b offset : nat) :
  Nat.leb (a + offset) (b + offset) = true -> Nat.leb a b = true.
Proof. intro H. apply HoldFastNat.le_to_leb. eapply HoldFastNat.add_le_cancel_r, HoldFastNat.leb_to_le, H. Qed.

Lemma holdfast_nat_leb_cancel_left (a b offset : nat) :
  Nat.leb (offset + a) (offset + b) = true -> Nat.leb a b = true.
Proof. intro H. apply HoldFastNat.le_to_leb. eapply HoldFastNat.add_le_cancel_l, HoldFastNat.leb_to_le, H. Qed.

Lemma holdfast_nat_ltb_cancel_right (a b offset : nat) :
  Nat.ltb (a + offset) (b + offset) = true -> Nat.ltb a b = true.
Proof. intro H. apply HoldFastNat.lt_to_ltb. eapply HoldFastNat.add_lt_cancel_r, HoldFastNat.ltb_to_lt, H. Qed.

Lemma holdfast_nat_ltb_cancel_left (a b offset : nat) :
  Nat.ltb (offset + a) (offset + b) = true -> Nat.ltb a b = true.
Proof. intro H. apply HoldFastNat.lt_to_ltb. eapply HoldFastNat.add_lt_cancel_l, HoldFastNat.ltb_to_lt, H. Qed.

Lemma holdfast_nat_leb_refl (a : nat) : Nat.leb a a = true.
Proof. apply HoldFastNat.leb_refl. Qed.

Lemma holdfast_nat_ltb_irrefl (a : nat) : Nat.ltb a a = false.
Proof. apply HoldFastNat.ltb_irrefl. Qed.

Lemma holdfast_nat_zero_leb (a : nat) : Nat.leb 0 a = true.
Proof. reflexivity. Qed.

Lemma holdfast_nat_leb_succ_of_ltb (a b : nat) :
  Nat.ltb a b = true -> Nat.leb (a + 1) b = true.
Proof.
  intro H. apply HoldFastNat.le_to_leb. rewrite HoldFastNat.add_comm. exact (HoldFastNat.ltb_to_lt a b H).
Qed.

Lemma holdfast_nat_ltb_of_leb_add1 (a b : nat) :
  Nat.leb (a + 1) b = true -> Nat.ltb a b = true.
Proof.
  intro H. apply HoldFastNat.lt_to_ltb. apply HoldFastNat.leb_to_le in H.
  rewrite HoldFastNat.add_comm in H. exact H.
Qed.

Lemma holdfast_nat_ltb_of_leb_add_succ (a k b : nat) :
  Nat.leb (a + (k + 1)) b = true -> Nat.ltb (a + k) b = true.
Proof.
  intro H. apply HoldFastNat.lt_to_ltb. apply HoldFastNat.leb_to_le in H.
  rewrite HoldFastNat.add_assoc, (HoldFastNat.add_comm (a + k) 1) in H. exact H.
Qed.

Lemma holdfast_nat_leb_add1_of_succ (a b : nat) :
  Nat.leb (S a) b = true -> Nat.leb (a + 1) b = true.
Proof.
  intro H. apply HoldFastNat.le_to_leb. rewrite HoldFastNat.add_comm. exact (HoldFastNat.leb_to_le (S a) b H).
Qed.

Lemma holdfast_nat_leb_add_comm_left (c a b : nat) :
  Nat.leb (c + a) b = true -> Nat.leb (a + c) b = true.
Proof.
  intro H. apply HoldFastNat.le_to_leb. rewrite HoldFastNat.add_comm. exact (HoldFastNat.leb_to_le (c + a) b H).
Qed.

Lemma holdfast_nat_leb_add_succ_of_ltb (a c b : nat) :
  Nat.ltb (a + c) b = true -> Nat.leb (a + (c + 1)) b = true.
Proof.
  intro H. apply HoldFastNat.le_to_leb.
  rewrite HoldFastNat.add_assoc, (HoldFastNat.add_comm (a + c) 1). exact (HoldFastNat.ltb_to_lt (a + c) b H).
Qed.

Lemma holdfast_nat_leb_shift_trans (a b c k1 k2 : nat) :
  Nat.leb (a + k1) b = true -> Nat.leb (b + k2) c = true -> Nat.leb (a + (k1 + k2)) c = true.
Proof.
  intros H1 H2. apply HoldFastNat.le_to_leb. rewrite HoldFastNat.add_assoc.
  eapply HoldFastNat.le_trans; [apply HoldFastNat.add_le_mono_r, HoldFastNat.leb_to_le, H1 | apply HoldFastNat.leb_to_le, H2].
Qed.

Lemma holdfast_nat_leb_shift_cancel_r (a b c k m : nat) :
  Nat.leb (a + k) b = true -> Nat.leb b (c + m) = true -> Nat.leb m k = true -> Nat.leb (a + (k - m)) c = true.
Proof.
  intros H1 H2 H3. apply HoldFastNat.le_to_leb.
  apply HoldFastNat.leb_to_le in H1. apply HoldFastNat.leb_to_le in H2. apply HoldFastNat.leb_to_le in H3.
  apply HoldFastNat.add_le_cancel_r with (p := m).
  rewrite <- HoldFastNat.add_assoc, (HoldFastNat.sub_add m k H3).
  eapply HoldFastNat.le_trans; [exact H1 | exact H2].
Qed.

Lemma holdfast_nat_leb_shift_cancel_l (a b c k m : nat) :
  Nat.leb (a + k) b = true -> Nat.leb b (c + m) = true -> Nat.leb k m = true -> Nat.leb a (c + (m - k)) = true.
Proof.
  intros H1 H2 H3. apply HoldFastNat.le_to_leb.
  apply HoldFastNat.leb_to_le in H1. apply HoldFastNat.leb_to_le in H2. apply HoldFastNat.leb_to_le in H3.
  apply HoldFastNat.add_le_cancel_r with (p := k).
  rewrite <- HoldFastNat.add_assoc, (HoldFastNat.sub_add k m H3).
  eapply HoldFastNat.le_trans; [exact H1 | exact H2].
Qed.

Lemma holdfast_nat_leb_cancel_shift_r (a b c m k : nat) :
  Nat.leb a (b + m) = true -> Nat.leb (b + k) c = true -> Nat.leb m k = true -> Nat.leb (a + (k - m)) c = true.
Proof.
  intros H1 H2 H3. apply HoldFastNat.le_to_leb.
  apply HoldFastNat.leb_to_le in H1. apply HoldFastNat.leb_to_le in H2. apply HoldFastNat.leb_to_le in H3.
  eapply HoldFastNat.le_trans; [apply HoldFastNat.add_le_mono_r, H1 |].
  rewrite <- HoldFastNat.add_assoc, (HoldFastNat.add_comm m (k - m)), (HoldFastNat.sub_add m k H3). exact H2.
Qed.

Lemma holdfast_nat_leb_cancel_shift_l (a b c m k : nat) :
  Nat.leb a (b + m) = true -> Nat.leb (b + k) c = true -> Nat.leb k m = true -> Nat.leb a (c + (m - k)) = true.
Proof.
  intros H1 H2 H3. apply HoldFastNat.le_to_leb.
  apply HoldFastNat.leb_to_le in H1. apply HoldFastNat.leb_to_le in H2. apply HoldFastNat.leb_to_le in H3.
  eapply HoldFastNat.le_trans; [exact H1 |].
  eapply HoldFastNat.le_trans; [| apply (HoldFastNat.add_le_mono_r (b + k) c (m - k) H2)].
  rewrite <- HoldFastNat.add_assoc, (HoldFastNat.add_comm k (m - k)), (HoldFastNat.sub_add k m H3).
  apply le_n.
Qed.

Lemma holdfast_nat_leb_neg_trans (a b c m1 m2 : nat) :
  Nat.leb a (b + m1) = true -> Nat.leb b (c + m2) = true -> Nat.leb a (c + (m1 + m2)) = true.
Proof.
  intros H1 H2. apply HoldFastNat.le_to_leb.
  apply HoldFastNat.leb_to_le in H1. apply HoldFastNat.leb_to_le in H2.
  eapply HoldFastNat.le_trans; [exact H1 |].
  rewrite (HoldFastNat.add_comm m1 m2), HoldFastNat.add_assoc.
  apply HoldFastNat.add_le_mono_r, H2.
Qed.

Lemma holdfast_nat_leb_weaken_l (a b k req : nat) :
  Nat.leb req k = true -> Nat.leb (a + k) b = true -> Nat.leb (a + req) b = true.
Proof.
  intros H1 H2. apply HoldFastNat.le_to_leb.
  eapply HoldFastNat.le_trans; [apply HoldFastNat.add_le_mono_l, HoldFastNat.leb_to_le, H1 | apply HoldFastNat.leb_to_le, H2].
Qed.

Lemma holdfast_nat_leb_weaken_r (a b w gr : nat) :
  Nat.leb (a + w) b = true -> Nat.leb a (b + gr) = true.
Proof.
  intro H. apply HoldFastNat.le_to_leb. apply HoldFastNat.leb_to_le in H.
  eapply HoldFastNat.le_trans; [| eapply HoldFastNat.le_trans; [exact H |]].
  - exact (eq_ind (a + 0) (fun x => x <= a + w) (HoldFastNat.add_le_mono_l 0 w a (le_0_n w)) a (HoldFastNat.add_0_r a)).
  - exact (eq_ind (b + 0) (fun x => x <= b + gr) (HoldFastNat.add_le_mono_l 0 gr b (le_0_n gr)) b (HoldFastNat.add_0_r b)).
Qed.

Lemma holdfast_nat_leb_weaken_neg (a b m gr : nat) :
  Nat.leb m gr = true -> Nat.leb a (b + m) = true -> Nat.leb a (b + gr) = true.
Proof.
  intros H1 H2. apply HoldFastNat.le_to_leb.
  eapply HoldFastNat.le_trans; [apply HoldFastNat.leb_to_le, H2 | apply HoldFastNat.add_le_mono_l, HoldFastNat.leb_to_le, H1].
Qed.

Lemma holdfast_nat_leb_of_eqb (a b : nat) :
  Nat.eqb a b = true -> Nat.leb a b = true.
Proof. intro H. apply HoldFastNat.eqb_to_eq in H. subst b. apply HoldFastNat.leb_refl. Qed.

Lemma holdfast_nat_eq_of_eqb (a b : nat) :
  Nat.eqb a b = true -> a = b.
Proof. apply HoldFastNat.eqb_to_eq. Qed.

Lemma holdfast_nat_leb_of_eq (a b : nat) :
  a = b -> Nat.leb a b = true.
Proof. intros ->. apply HoldFastNat.leb_refl. Qed.

Lemma holdfast_nat_leb_add_right_mono (a b k1 k2 : nat) :
  Nat.leb a b = true -> Nat.leb k1 k2 = true -> Nat.leb (a + k1) (b + k2) = true.
Proof.
  intros H1 H2. apply HoldFastNat.le_to_leb.
  exact (HoldFastNat.add_le_mono a b k1 k2 (HoldFastNat.leb_to_le a b H1) (HoldFastNat.leb_to_le k1 k2 H2)).
Qed.

Lemma holdfast_nat_leb_offset_cancel (a b k m : nat) :
  Nat.leb (a + k) (b + m) = true -> Nat.leb m k = true -> Nat.leb (a + (k - m)) b = true.
Proof.
  intros H1 H2. apply HoldFastNat.le_to_leb.
  apply HoldFastNat.leb_to_le in H1. apply HoldFastNat.leb_to_le in H2.
  apply HoldFastNat.add_le_cancel_r with (p := m).
  rewrite <- HoldFastNat.add_assoc, (HoldFastNat.sub_add m k H2). exact H1.
Qed.

Definition holdfast_nat_leb_contra (P : Type@{holdfast_u0}) (a : nat)
    (h : Nat.leb (S a) a = true) : P :=
  False_rect P (HoldFastNat.nle_succ_diag_l a (HoldFastNat.leb_to_le (S a) a h)).

Lemma holdfast_nat_leb_add_contra_aux (a k : nat) :
  Nat.leb 1 k = true -> Nat.leb (a + k) a = true -> False.
Proof.
  intros Hk Ha. apply HoldFastNat.leb_to_le in Hk. apply HoldFastNat.leb_to_le in Ha.
  apply (HoldFastNat.nle_succ_diag_l a).
  eapply HoldFastNat.le_trans; [| exact Ha].
  rewrite HoldFastNat.add_comm. change (S a) with (1 + a). apply HoldFastNat.add_le_mono_r, Hk.
Qed.

Definition holdfast_nat_leb_add_contra (P : Type@{holdfast_u0}) (a k : nat)
    (hk : Nat.leb 1 k = true) (h : Nat.leb (a + k) a = true) : P :=
  False_rect P (holdfast_nat_leb_add_contra_aux a k hk h).

Lemma holdfast_nat_leb_add0_r (a b : nat) :
  Nat.leb a b = true -> Nat.leb (a + 0) b = true.
Proof. rewrite HoldFastNat.add_0_r. exact (fun h => h). Qed.

Lemma holdfast_nat_leb_drop0_r (a b : nat) :
  Nat.leb (a + 0) b = true -> Nat.leb a b = true.
Proof. rewrite HoldFastNat.add_0_r. exact (fun h => h). Qed.

Lemma holdfast_nat_leb_r_add0 (a b : nat) :
  Nat.leb a b = true -> Nat.leb a (b + 0) = true.
Proof. rewrite HoldFastNat.add_0_r. exact (fun h => h). Qed.

Lemma holdfast_nat_leb_r_drop0 (a b : nat) :
  Nat.leb a (b + 0) = true -> Nat.leb a b = true.
Proof. rewrite HoldFastNat.add_0_r. exact (fun h => h). Qed.

Lemma holdfast_nat_leb_r_add1_of_succ (a b : nat) :
  Nat.leb a (S b) = true -> Nat.leb a (b + 1) = true.
Proof. intro H. apply HoldFastNat.le_to_leb. rewrite HoldFastNat.add_comm. exact (HoldFastNat.leb_to_le a (S b) H). Qed.

Lemma holdfast_nat_leb_r_succ_of_add1 (a b : nat) :
  Nat.leb a (b + 1) = true -> Nat.leb a (S b) = true.
Proof.
  intro H. apply HoldFastNat.le_to_leb. apply HoldFastNat.leb_to_le in H.
  rewrite HoldFastNat.add_comm in H. exact H.
Qed.

Lemma holdfast_nat_leb_l_succ_of_add1 (a b : nat) :
  Nat.leb (a + 1) b = true -> Nat.leb (S a) b = true.
Proof.
  intro H. apply HoldFastNat.le_to_leb. apply HoldFastNat.leb_to_le in H.
  rewrite HoldFastNat.add_comm in H. exact H.
Qed.

Lemma holdfast_nat_leb_add_comm_right (a c b : nat) :
  Nat.leb a (c + b) = true -> Nat.leb a (b + c) = true.
Proof. intro H. apply HoldFastNat.le_to_leb. rewrite HoldFastNat.add_comm. exact (HoldFastNat.leb_to_le a (c + b) H). Qed.

Lemma holdfast_nat_leb_add_comm_goal_left (c a b : nat) :
  Nat.leb (a + c) b = true -> Nat.leb (c + a) b = true.
Proof. intro H. apply HoldFastNat.le_to_leb. rewrite HoldFastNat.add_comm. exact (HoldFastNat.leb_to_le (a + c) b H). Qed.

Lemma holdfast_nat_leb_add_comm_goal_right (a c b : nat) :
  Nat.leb a (b + c) = true -> Nat.leb a (c + b) = true.
Proof. intro H. apply HoldFastNat.le_to_leb. rewrite HoldFastNat.add_comm. exact (HoldFastNat.leb_to_le a (b + c) H). Qed.

Lemma holdfast_bits_value_order : forall xs ys p q,
    holdfast_bits_len xs = holdfast_bits_len ys ->
    (or (p < q) (and (p = q) (holdfast_bits_ule xs ys = true))) ->
    holdfast_bits_to_nat_acc xs p <= holdfast_bits_to_nat_acc ys q.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] p q Hlen H; simpl in Hlen; try discriminate.
  - simpl. destruct H as [Hlt | [Heq _]]; [apply HoldFastNat.le_trans with (m := S p); [apply HoldFastNat.le_succ_diag_r | exact Hlt] | subst q; apply le_n].
  - injection Hlen as Hlen. destruct x, y; cbn [holdfast_bits_to_nat_acc holdfast_bits_ule holdfast_eq_bool] in *;
      apply IH; try exact Hlen.
    + destruct H as [Hlt | [Heq Hule]]; [left; apply HoldFastNat.add_lt_mono_r, HoldFastNat.double_lt, Hlt | right; subst q; split; [reflexivity | exact Hule]].
    + destruct H as [Hlt | [Heq Hdisc]]; [left; rewrite HoldFastNat.add_0_r; apply HoldFastNat.double_lt_S, Hlt | discriminate].
    + destruct H as [Hlt | [Heq _]]; left; [rewrite HoldFastNat.add_0_r; apply HoldFastNat.le_trans with (m := 2 * q); [apply HoldFastNat.double_lt, Hlt | rewrite HoldFastNat.add_comm; apply HoldFastNat.le_succ_diag_r] | subst q; rewrite HoldFastNat.add_0_r, HoldFastNat.add_comm; apply le_n].
    + destruct H as [Hlt | [Heq Hule]]; [left; rewrite !HoldFastNat.add_0_r; apply HoldFastNat.double_lt, Hlt | right; subst q; split; [reflexivity | exact Hule]].
Qed.

Lemma holdfast_usize_zero_le : forall x, holdfast_int_le 4 holdfast_usize_zero x = true.
Proof.
  assert (H : forall n (w : holdfast_word n),
      holdfast_bits_ule (holdfast_word_bits (holdfast_bits_word n holdfast_bnil)) (holdfast_word_bits w) = true).
  { intros n w; induction w; simpl; [reflexivity | destruct b; simpl; auto]. }
  intros [w]. exact (H @USIZE_BITS@ w).
Qed.

Lemma holdfast_Slots_vacant_shrink : forall (A : Type@{holdfast_u0}) cap (s : holdfast_Slots A cap) small large,
  holdfast_Slots_VacantRange A cap s holdfast_usize_zero large = true ->
  holdfast_int_le 4 small large = true ->
  holdfast_Slots_VacantRange A cap s holdfast_usize_zero small = true.
Proof.
  intros A cap s small large Hvac Hle. unfold holdfast_Slots_VacantRange in *.
  destruct (holdfast_Slots_CanWrite A cap s), (holdfast_int_le 4 (holdfast_Slots_LiveCount A cap s) holdfast_usize_zero);
    cbn [holdfast_and] in *; try discriminate.
  rewrite holdfast_usize_zero_le in Hvac |- *. cbn [holdfast_and] in *.
  apply HoldFastNat.leb_to_le in Hvac. apply HoldFastNat.le_to_leb. eapply HoldFastNat.le_trans; [|exact Hvac].
  change (holdfast_bits_to_nat_acc (holdfast_int_bits 4 small) O <= holdfast_bits_to_nat_acc (holdfast_int_bits 4 large) O).
  apply holdfast_bits_value_order.
  - destruct small as [ws], large as [wl]. transitivity @USIZE_BITS@; [apply holdfast_word_bits_length | symmetry; apply holdfast_word_bits_length].
  - right; split; [reflexivity | exact Hle].
Qed.

Lemma holdfast_Slots_vacant_after_copy : forall (A : Type@{holdfast_u0}) n m (src : holdfast_Slots A n)
    (dst : holdfast_Slots A m) k stop,
  holdfast_Slots_VacantRange A m dst holdfast_usize_zero stop = true ->
  holdfast_int_le 4 k stop = true ->
  holdfast_Slots_VacantRange A m
    (holdfast_Slots_TransferDest A m (holdfast_Slots_CopyRepresentation A n m src dst k) k) k stop = true.
Proof.
  intros A n m src dst k stop Hvac Hle. unfold holdfast_Slots_VacantRange in Hvac |- *.
  change (holdfast_and (holdfast_Slots_CanWrite A m dst) (holdfast_and (holdfast_int_le 4 k k)
    (holdfast_and (holdfast_int_le 4 k stop) (Nat.leb (holdfast_int_to_nat 4 stop) m))) = true).
  rewrite holdfast_usize_le_refl, Hle; cbn [holdfast_and].
  destruct (holdfast_Slots_CanWrite A m dst); cbn [holdfast_and] in *; try discriminate.
  exact (holdfast_and_right _ _ (holdfast_and_right _ _ Hvac)).
Qed.

Lemma holdfast_Slots_vacant_after_move : forall (A : Type@{holdfast_u0}) n (s : holdfast_Slots A n) k start stop,
  holdfast_Slots_VacantRange A n s start stop = true ->
  holdfast_Slots_VacantRange A n (holdfast_Slots_TransferSource A n s k) holdfast_usize_zero stop = true.
Proof.
  intros A n s k start stop Hvac. unfold holdfast_Slots_VacantRange in Hvac |- *.
  change (holdfast_and (holdfast_Slots_CanWrite A n s) (holdfast_and (holdfast_int_le 4 holdfast_usize_zero holdfast_usize_zero)
    (holdfast_and (holdfast_int_le 4 holdfast_usize_zero stop) (Nat.leb (holdfast_int_to_nat 4 stop) n))) = true).
  rewrite !holdfast_usize_zero_le; cbn [holdfast_and].
  destruct (holdfast_Slots_CanWrite A n s); cbn [holdfast_and] in *; try discriminate.
  exact (holdfast_and_right _ _ (holdfast_and_right _ _ Hvac)).
Qed.

Lemma holdfast_Seq_take_idempotent : forall (A : Type@{holdfast_u0}) n (xs : holdfast_Seq A),
  holdfast_Seq_Take A (holdfast_Seq_Take A xs n) n = holdfast_Seq_Take A xs n.
Proof.
  intros A n; induction n as [|n IH]; intros [|x xs]; simpl; try reflexivity.
  now rewrite IH.
Qed.

Lemma holdfast_Slots_live_after_copy : forall (A : Type@{holdfast_u0}) n m
    (src : holdfast_Slots A n) (dst : holdfast_Slots A m) k,
  holdfast_Slots_LivePrefix A n src k = true ->
  holdfast_Slots_VacantRange A m dst holdfast_usize_zero k = true ->
  holdfast_Slots_CanRead A m dst = true ->
  holdfast_Slots_LivePrefix A m
    (holdfast_Slots_TransferDest A m (holdfast_Slots_CopyRepresentation A n m src dst k) k) k = true.
Proof.
  intros A n m src dst k Hlive Hvac Hread.
  unfold holdfast_Slots_LivePrefix in Hlive |- *. unfold holdfast_Slots_VacantRange in Hvac.
  apply holdfast_and_intro; [exact Hread |].
  apply holdfast_and_intro; [exact (holdfast_and_right _ _ (holdfast_and_right _ _ (holdfast_and_right _ _ Hvac))) |].
  apply holdfast_and_intro; [exact (holdfast_int_eq_refl 4 k) |].
  apply holdfast_Seq_Count_take_exact. exact (holdfast_and_right _ _ (holdfast_and_right _ _ (holdfast_and_right _ _ Hlive))).
Qed.

Definition holdfast_Slots_TransferType (A : Type@{holdfast_u0}) (n m : nat) (src : holdfast_Slots A n) (dst : holdfast_Slots A m) (cnt : holdfast_int (4 : nat))
    : @prod (holdfast_Slots A n) (holdfast_Slots A m) :=
  @pair (holdfast_Slots A n) (holdfast_Slots A m)
    (holdfast_Slots_TransferSource A n src cnt)
    (holdfast_Slots_TransferDest A m dst cnt).

Definition holdfast_PrefixModel (A : Type@{holdfast_u0}) (cap : nat) (s : holdfast_Slots A cap) (cnt : holdfast_int (4 : nat)) : holdfast_Seq A :=
  holdfast_Seq_Take A (holdfast_Slots_Model A cap s) (holdfast_int_to_nat 4 cnt).

Fixpoint holdfast_NatFold (A : Type@{holdfast_u0}) (step : nat -> A -> A) (initial : A) (n : nat) {struct n} : A :=
  match n with
  | O => initial
  | S k => step k (holdfast_NatFold A step initial k)
  end.

Fixpoint holdfast_nat_add_assoc (a b c : nat) {struct a}
    : @Corelib.Init.Logic.eq nat
        (Corelib.Init.Nat.add (Corelib.Init.Nat.add a b) c)
        (Corelib.Init.Nat.add a (Corelib.Init.Nat.add b c)) :=
  match a as a0 return
    (@Corelib.Init.Logic.eq nat
      (Corelib.Init.Nat.add (Corelib.Init.Nat.add a0 b) c)
      (Corelib.Init.Nat.add a0 (Corelib.Init.Nat.add b c))) with
  | O => @Corelib.Init.Logic.eq_refl nat (Corelib.Init.Nat.add b c)
  | S a' =>
      @Corelib.Init.Logic.f_equal nat nat S
        (Corelib.Init.Nat.add (Corelib.Init.Nat.add a' b) c)
        (Corelib.Init.Nat.add a' (Corelib.Init.Nat.add b c))
        (holdfast_nat_add_assoc a' b c)
  end.

Fixpoint holdfast_gt_add_pos (x k : nat) {struct x}
    : @Corelib.Init.Logic.eq bool (holdfast_gt (Corelib.Init.Nat.add x (S k)) x) true :=
  match x as x0 return (@Corelib.Init.Logic.eq bool (holdfast_gt (Corelib.Init.Nat.add x0 (S k)) x0) true) with
  | O => @Corelib.Init.Logic.eq_refl bool true
  | S x' => holdfast_gt_add_pos x' k
  end.

Lemma holdfast_bits_rev_acc_rev : forall (a acc : holdfast_bits),
  holdfast_bits_rev_acc (holdfast_bits_rev_acc a acc) holdfast_bnil = holdfast_bits_rev_acc acc a.
Proof.
  induction a as [|x xs IH]; intros acc; simpl; [reflexivity | apply IH].
Qed.

Lemma holdfast_bits_rev_rev : forall (a : holdfast_bits), holdfast_bits_rev (holdfast_bits_rev a) = a.
Proof.
  intros a. unfold holdfast_bits_rev. apply holdfast_bits_rev_acc_rev.
Qed.

Lemma holdfast_bits_add_lsb_assoc_gen : forall (a b c : holdfast_bits) (c1 c2 d1 d2 : bool),
  Corelib.Init.Nat.eqb
    (Corelib.Init.Nat.add (if c1 then 1 else 0) (if c2 then 1 else 0))
    (Corelib.Init.Nat.add (if d1 then 1 else 0) (if d2 then 1 else 0)) = true ->
  holdfast_bits_add_lsb (holdfast_bits_add_lsb a b c1) c c2 = holdfast_bits_add_lsb a (holdfast_bits_add_lsb b c d1) d2.
Proof.
  induction a as [|x xs IH]; intros b c c1 c2 d1 d2 Hc;
  destruct b as [|y ys], c as [|z zs]; simpl; try reflexivity.
  destruct x, y, z, c1, c2, d1, d2; simpl in Hc; try discriminate Hc;
  simpl; f_equal; eapply IH; reflexivity.
Qed.

Lemma holdfast_int_width : forall tag (x : holdfast_int tag), holdfast_bits_len (holdfast_int_bits tag x) = holdfast_tag_bits tag.
Proof. intros tag [w]; apply holdfast_word_bits_length. Qed.

Lemma holdfast_bits_roundtrip : forall bs, holdfast_word_bits (holdfast_bits_word (holdfast_bits_len bs) bs) = bs.
Proof. induction bs; simpl; congruence. Qed.

Lemma holdfast_bits_rev_acc_length : forall a acc,
  holdfast_bits_len (holdfast_bits_rev_acc a acc) = Corelib.Init.Nat.add (holdfast_bits_len a) (holdfast_bits_len acc).
Proof.
  induction a as [|x xs IH]; intro acc; simpl; [reflexivity | rewrite IH; simpl].
  generalize (holdfast_bits_len xs) (holdfast_bits_len acc). intros n m; induction n; simpl; congruence.
Qed.

Lemma holdfast_bits_rev_length : forall a, holdfast_bits_len (holdfast_bits_rev a) = holdfast_bits_len a.
Proof.
  intro a; unfold holdfast_bits_rev; rewrite holdfast_bits_rev_acc_length; simpl.
  generalize (holdfast_bits_len a); intro n; induction n; simpl; congruence.
Qed.

Lemma holdfast_bits_add_lsb_length : forall a b c, holdfast_bits_len a = holdfast_bits_len b ->
  holdfast_bits_len (holdfast_bits_add_lsb a b c) = holdfast_bits_len a.
Proof.
  induction a as [|x xs IH]; intros [|y ys] c H; simpl in *; try discriminate; try reflexivity.
  f_equal; apply IH; now injection H.
Qed.

Lemma holdfast_bits_word_exact : forall n bs, holdfast_bits_len bs = n ->
  holdfast_word_bits (holdfast_bits_word n bs) = bs.
Proof. intros n bs H; subst n; apply holdfast_bits_roundtrip. Qed.

Lemma holdfast_bits_zero_right : forall a b, holdfast_bits_zero b = true ->
  holdfast_bits_len a = holdfast_bits_len b -> holdfast_bits_add_lsb a b false = a.
Proof.
  induction a as [|x a IH]; intros [|y b] Hz H; try discriminate; try reflexivity.
  injection H as H. destruct y; [discriminate |]. destruct x;
    cbn [holdfast_bits_add_lsb holdfast_xorb holdfast_or holdfast_and holdfast_not]; f_equal; now apply IH.
Qed.
Lemma holdfast_int_add_bits : forall tag a b, holdfast_int_bits tag (holdfast_int_add tag a b) =
  holdfast_bits_add (holdfast_int_bits tag a) (holdfast_int_bits tag b).
Proof.
  intros tag a b. unfold holdfast_int_add.
  destruct (holdfast_bits_zero (holdfast_bits_rev (holdfast_int_bits tag b))) eqn:Hz.
  - unfold holdfast_bits_add. rewrite holdfast_bits_zero_right by
      (assumption || now rewrite !holdfast_bits_rev_length, !holdfast_int_width).
    symmetry. apply holdfast_bits_rev_rev.
  - apply holdfast_bits_word_exact. unfold holdfast_bits_add.
    rewrite holdfast_bits_rev_length, holdfast_bits_add_lsb_length;
      rewrite !holdfast_bits_rev_length, !holdfast_int_width; reflexivity.
Qed.

Lemma holdfast_bits_sub_lsb_length : forall a b borrow, holdfast_bits_len a = holdfast_bits_len b ->
  holdfast_bits_len (holdfast_bits_sub_lsb a b borrow) = holdfast_bits_len a.
Proof.
  induction a as [|x a IH]; intros [|y b] c H; cbn in *; try discriminate; try reflexivity.
  f_equal. apply IH. now injection H.
Qed.
Lemma holdfast_int_sub_bits : forall tag a b, holdfast_int_bits tag (holdfast_int_sub tag a b) =
  holdfast_bits_sub (holdfast_int_bits tag a) (holdfast_int_bits tag b).
Proof.
  intros tag [a] [b]. change (holdfast_word_bits (holdfast_bits_word (holdfast_tag_bits tag)
    (holdfast_bits_sub (holdfast_word_bits a) (holdfast_word_bits b))) = holdfast_bits_sub (holdfast_word_bits a) (holdfast_word_bits b)).
  apply holdfast_bits_word_exact. unfold holdfast_bits_sub.
  rewrite holdfast_bits_rev_length, holdfast_bits_sub_lsb_length;
    rewrite !holdfast_bits_rev_length, !holdfast_word_bits_length; reflexivity.
Qed.
Lemma holdfast_int_bits_inj : forall tag a b, holdfast_int_bits tag a = holdfast_int_bits tag b -> a = b.
Proof.
  intros tag [a] [b] H. change (holdfast_word_bits a = holdfast_word_bits b) in H.
  apply (f_equal (holdfast_bits_word (holdfast_tag_bits tag))) in H.
  rewrite !holdfast_word_roundtrip in H. now subst.
Qed.
Lemma holdfast_bits_sub_add_lsb : forall a b c, holdfast_bits_len a = holdfast_bits_len b ->
  holdfast_bits_add_lsb b (holdfast_bits_sub_lsb a b c) c = a.
Proof.
  induction a as [|x a IH]; intros [|y b] c H; try discriminate; try reflexivity.
  injection H as H. destruct x, y, c; cbn [holdfast_bits_sub_lsb holdfast_bits_add_lsb
    holdfast_xorb holdfast_or holdfast_and holdfast_not]; f_equal; now apply IH.
Qed.
Lemma holdfast_int_sub_add : forall tag a b, holdfast_int_add tag b (holdfast_int_sub tag a b) = a.
Proof.
  intros tag a b. apply holdfast_int_bits_inj. rewrite holdfast_int_add_bits, holdfast_int_sub_bits.
  unfold holdfast_bits_add, holdfast_bits_sub. rewrite holdfast_bits_rev_rev, holdfast_bits_sub_add_lsb.
  - apply holdfast_bits_rev_rev.
  - now rewrite !holdfast_bits_rev_length, !holdfast_int_width.
Qed.
Lemma holdfast_bits_zero_left : forall a b, holdfast_bits_zero a = true ->
  holdfast_bits_len a = holdfast_bits_len b -> holdfast_bits_add_lsb a b false = b.
Proof.
  induction a as [|x a IH]; intros [|y b] Hz H; try discriminate; try reflexivity.
  injection H as H. destruct x; [discriminate |]. destruct y;
    cbn [holdfast_bits_add_lsb holdfast_xorb holdfast_or holdfast_and holdfast_not]; f_equal; now apply IH.
Qed.
Lemma holdfast_int_usize_zero_left : forall x, holdfast_int_add 4 holdfast_usize_zero x = x.
Proof.
  intro x. apply holdfast_int_bits_inj. rewrite holdfast_int_add_bits. unfold holdfast_bits_add.
  rewrite holdfast_bits_zero_left. apply holdfast_bits_rev_rev. reflexivity.
  now rewrite !holdfast_bits_rev_length, !holdfast_int_width.
Qed.
Lemma holdfast_store_read_aligned_copy : forall base count idx parent rest,
  holdfast_int_ge 4 idx base = true -> holdfast_int_lt 4 idx (holdfast_extent_end base count) = true ->
  holdfast_store_lookup (holdfast_bs_copy base holdfast_usize_zero count (holdfast_bs_slice base count parent) rest) idx =
  holdfast_store_lookup parent idx.
Proof.
  intros base count idx parent rest Hlo Hhi. change (holdfast_int_le 4 base idx = true) in Hlo.
  cbn [holdfast_store_lookup]. unfold holdfast_in_extent. rewrite Hlo, Hhi.
  cbn [holdfast_and]. now rewrite holdfast_int_usize_zero_left, holdfast_int_sub_add.
Qed.
Lemma holdfast_store_fill_byte : forall base count idx val rest,
  holdfast_int_le 4 base idx = true -> holdfast_int_lt 4 idx (holdfast_extent_end base count) = true ->
  holdfast_store_lookup (holdfast_bs_fill base count val rest) idx = val.
Proof.
  intros base count idx val rest Hlo Hhi; cbn [holdfast_store_lookup]; unfold holdfast_in_extent.
  now rewrite Hlo, Hhi.
Qed.
"""

_DECIMAL_PRELUDE = """Fixpoint holdfast_decimal_digits
    (fuel : nat) (divisor magnitude : holdfast_bits) (digits : holdfast_Seq nat) : holdfast_Seq nat :=
  match fuel with
  | O => digits
  | S remaining =>
      let '(quotient, remainder) := holdfast_bits_udivmod magnitude divisor in
      let digit := Nat.add 48 (holdfast_bits_to_nat_acc remainder O) in
      let digits := holdfast_Seq_Cons nat digit digits in
      if holdfast_bits_is_zero quotient then digits
      else holdfast_decimal_digits remaining divisor quotient digits
  end.
Definition holdfast_int_decimal_bytes (tag : nat) (value : holdfast_int tag) :=
  let bits := holdfast_int_bits tag value in
  let magnitude := holdfast_int_magnitude tag bits in
  let divisor := holdfast_nat_to_bits (holdfast_tag_bits tag) 10 in
  (* The supported representations have at most 20 decimal digits. *)
  let digits := holdfast_decimal_digits 20 divisor magnitude (holdfast_Seq_Empty nat) in
  if holdfast_int_negative tag bits then holdfast_Seq_Cons nat 45 digits else digits."""

_BINARY_PRELUDE = """Fixpoint holdfast_binary_digits_nz (bs : holdfast_bits) : holdfast_Seq nat :=
  match bs with
  | holdfast_bnil => holdfast_Seq_Empty nat
  | holdfast_bcons b tail =>
      holdfast_Seq_Cons nat (if b then 49 else 48) (holdfast_binary_digits_nz tail)
  end.
Fixpoint holdfast_binary_digits (bs : holdfast_bits) : holdfast_Seq nat :=
  match bs with
  | holdfast_bnil => holdfast_Seq_Cons nat 48 (holdfast_Seq_Empty nat)
  | holdfast_bcons false tail => holdfast_binary_digits tail
  | holdfast_bcons true tail => holdfast_Seq_Cons nat 49 (holdfast_binary_digits_nz tail)
  end.
Definition holdfast_int_binary_bytes (tag : nat) (value : holdfast_int tag) : holdfast_Seq nat :=
  holdfast_binary_digits (holdfast_int_bits tag value)."""

# A typed observer keeps all element bits. The descriptor supplies only
# the element count, tag and permission, never the contents of a word.
_WORD_SPAN_PRELUDE = """Definition holdfast_WordSpan (A : Type@{holdfast_u0}) :=
  prod (holdfast_Span A) (holdfast_int 4 -> A).
Definition holdfast_WordSpan_Length (A : Type@{holdfast_u0}) (s : holdfast_WordSpan A) :=
  holdfast_Span_Length A (fst s).
Definition holdfast_WordSpan_Tag (A : Type@{holdfast_u0}) (s : holdfast_WordSpan A) :=
  holdfast_Span_Tag A (fst s).
Definition holdfast_WordSpan_PermRead (A : Type@{holdfast_u0}) (s : holdfast_WordSpan A) :=
  holdfast_Span_PermRead A (fst s).
Definition holdfast_WordSpan_CanRead (A : Type@{holdfast_u0}) (s : holdfast_WordSpan A) :=
  holdfast_Span_CanRead A (fst s).
Definition holdfast_WordSpan_Read (A : Type@{holdfast_u0}) (s : holdfast_WordSpan A)
    (i : holdfast_int 4) : A := snd s i.
"""

_EXTENT_PRELUDE = """From Stdlib Require Import ZArith.BinInt Lia.

Module HoldFastUnsigned.
Local Open Scope Z_scope.
Definition digit (b : bool) : Z := if b then 1 else 0.
Fixpoint big (xs : holdfast_bits) (prefix : Z) : Z :=
  match xs with
  | holdfast_bnil => prefix
  | holdfast_bcons x rest => big rest (2 * prefix + digit x)
  end.
Fixpoint little (xs : holdfast_bits) : Z :=
  match xs with
  | holdfast_bnil => 0
  | holdfast_bcons x rest => digit x + 2 * little rest
  end.

Lemma unsigned_order : forall a b, holdfast_bits_len a = holdfast_bits_len b ->
  forall p q, big a p <= big b q <-> p < q \\/ (p = q /\\ holdfast_bits_ule a b = true).
Proof.
  induction a as [|x a IH]; intros [|y b] H p q; try discriminate.
  - cbn. lia.
  - injection H as H. cbn [big]. rewrite (IH b H).
    destruct x, y; cbn [digit holdfast_bits_ule holdfast_eq_bool holdfast_not]; intuition (try congruence; lia).
Qed.

Lemma rev_value : forall xs acc, little (holdfast_bits_rev_acc xs acc) = big xs (little acc).
Proof.
  induction xs as [|x xs IH]; intro acc; [reflexivity |].
  cbn [holdfast_bits_rev_acc big]. rewrite IH. cbn [little]. f_equal. lia.
Qed.

Lemma value_nonnegative : forall xs p, 0 <= p -> 0 <= big xs p.
Proof.
  induction xs as [|x xs IH]; intros p H; cbn [big]; [assumption |].
  apply IH. destruct x; cbn [digit]; lia.
Qed.

Lemma little_sum_bound : forall a b c, holdfast_bits_len a = holdfast_bits_len b ->
  little (holdfast_bits_add_lsb a b c) <= little a + little b + digit c.
Proof.
  induction a as [|x a IH]; intros [|y b] c H; try discriminate.
  - destruct c; reflexivity || (cbn [little holdfast_bits_add_lsb digit]; lia).
  - injection H as H. cbn [holdfast_bits_add_lsb little].
    pose proof (IH b (holdfast_or (holdfast_and x y) (holdfast_and (holdfast_xorb x y) c)) H) as K.
    destruct x, y, c; cbn [holdfast_xorb holdfast_or holdfast_and holdfast_not digit] in *; lia.
Qed.

Definition value (x : holdfast_int 4) : Z := big (holdfast_int_bits 4 x) 0.
Lemma order : forall a b, holdfast_int_le 4 a b = true <-> value a <= value b.
Proof.
  intros a b. unfold value.
  change (holdfast_bits_ule (holdfast_int_bits 4 a) (holdfast_int_bits 4 b) = true <->
    big (holdfast_int_bits 4 a) 0 <= big (holdfast_int_bits 4 b) 0).
  rewrite unsigned_order by now rewrite !holdfast_int_width.
  intuition lia.
Qed.
Lemma sum_bound : forall a b, value (holdfast_int_add 4 a b) <= value a + value b.
Proof.
  intros a b. unfold value. rewrite holdfast_int_add_bits. unfold holdfast_bits_add.
  change 0 with (little holdfast_bnil). rewrite <- !rev_value.
  unfold holdfast_bits_rev. rewrite holdfast_bits_rev_acc_rev. cbn [holdfast_bits_rev_acc].
  pose proof (little_sum_bound (holdfast_bits_rev (holdfast_int_bits 4 a))
    (holdfast_bits_rev (holdfast_int_bits 4 b)) false) as H.
  assert (Hlen : holdfast_bits_len (holdfast_bits_rev (holdfast_int_bits 4 a)) =
    holdfast_bits_len (holdfast_bits_rev (holdfast_int_bits 4 b))) by now rewrite !holdfast_bits_rev_length, !holdfast_int_width.
  specialize (H Hlen). cbn [digit] in H. unfold holdfast_bits_rev in *; lia.
Qed.
End HoldFastUnsigned.

Lemma holdfast_extent_bound : forall base count limit hi,
  holdfast_int_le 4 count limit = true ->
  Z.leb (Z.add (HoldFastUnsigned.value base) (HoldFastUnsigned.value limit)) (HoldFastUnsigned.value hi) = true ->
  holdfast_int_le 4 (holdfast_extent_end base count) hi = true.
Proof.
  intros base count limit hi Hcount Hmax.
  apply HoldFastUnsigned.order in Hcount. apply Z.leb_le in Hmax. apply HoldFastUnsigned.order.
  unfold holdfast_extent_end. destruct (holdfast_int_eq 4 base holdfast_usize_zero).
  - pose proof (HoldFastUnsigned.value_nonnegative (holdfast_int_bits 4 base) 0%Z ltac:(lia)).
    unfold HoldFastUnsigned.value in *; lia.
  - pose proof (HoldFastUnsigned.sum_bound base count); lia.
Qed.
"""

_PRELUDE_NPOLY_CONT = """

Definition holdfast_int_agrees (tag : nat) (checked : holdfast_Result (holdfast_int tag) holdfast_ArithmeticError)
    (ordinary : holdfast_int tag) : bool :=
  match checked with inl _ => false | inr word => holdfast_int_eq tag word ordinary end.

Lemma holdfast_int_agrees_sound : forall tag checked ordinary,
  holdfast_int_agrees tag checked ordinary = true ->
  checked = holdfast_Result_Ok (holdfast_int tag) holdfast_ArithmeticError ordinary.
Proof.
  intros tag [e|x] ordinary H; [discriminate |].
  cbn [holdfast_int_agrees] in H. apply holdfast_int_eq_true in H. now subst.
Qed.

Definition holdfast_checked_wrap_shl tag (x : holdfast_int tag) (count : holdfast_int 4) :=
  match holdfast_shift_amount tag count with
  | None => holdfast_int_err tag (holdfast_ArithmeticError_InvalidShift tt)
  | Some _ => holdfast_Result_Ok (holdfast_int tag) holdfast_ArithmeticError (holdfast_int_wrap_shl tag x count)
  end.

Fixpoint holdfast_bits_every (shape : holdfast_bits) (test : holdfast_bits -> bool) : bool :=
  match shape with
  | holdfast_bnil => test holdfast_bnil
  | holdfast_bcons _ rest => holdfast_and
       (holdfast_bits_every rest (fun xs => test (holdfast_bcons false xs)))
       (holdfast_bits_every rest (fun xs => test (holdfast_bcons true xs)))
  end.
Lemma holdfast_bits_every_sound : forall shape bs test,
  holdfast_bits_len bs = holdfast_bits_len shape -> holdfast_bits_every shape test = true -> test bs = true.
Proof.
  induction shape as [|a tail IH]; intros [|b bs] test Hlen H; simpl in *; try discriminate.
  - exact H.
  - injection Hlen as Hlen. destruct b.
    + apply (IH bs (fun xs => test (holdfast_bcons true xs)) Hlen); exact (holdfast_and_right _ _ H).
    + apply (IH bs (fun xs => test (holdfast_bcons false xs)) Hlen); exact (holdfast_and_left _ _ H).
Qed.

Lemma holdfast_every_word_sound : forall tag (test : holdfast_int tag -> bool),
  holdfast_bits_every (holdfast_int_bits tag (holdfast_mk_int tag holdfast_bnil))
    (fun bits => test (holdfast_mk_int tag bits)) = true ->
  forall x, test x = true.
Proof.
  intros tag test H [w].
  pose proof (holdfast_bits_every_sound (holdfast_int_bits tag (holdfast_mk_int tag holdfast_bnil))
    (holdfast_word_bits w) (fun bits => test (holdfast_mk_int tag bits))) as specialize_word.
  assert (Hlen : holdfast_bits_len (holdfast_word_bits w) =
    holdfast_bits_len (holdfast_int_bits tag (holdfast_mk_int tag holdfast_bnil)))
    by now rewrite holdfast_word_bits_length, holdfast_int_width.
  specialize (specialize_word Hlen H). unfold holdfast_mk_int in specialize_word.
  now rewrite holdfast_word_roundtrip in specialize_word.
Qed.

Lemma holdfast_int_add_assoc : forall (tag : nat) (a b c : holdfast_int tag),
  holdfast_int_add tag (holdfast_int_add tag a b) c = holdfast_int_add tag a (holdfast_int_add tag b c).
Proof.
  intros tag a b c. apply holdfast_int_bits_inj. rewrite !holdfast_int_add_bits.
  unfold holdfast_bits_add. rewrite !holdfast_bits_rev_rev. f_equal.
  eapply holdfast_bits_add_lsb_assoc_gen. reflexivity.
Qed.

Lemma holdfast_not_involutive (a : bool) : holdfast_not (holdfast_not a) = a.
Proof. destruct a; reflexivity. Qed.

Lemma holdfast_not_true_to_false (a : bool) (h : holdfast_not a = true) : a = false.
Proof. destruct a; [discriminate | reflexivity]. Qed.

Lemma holdfast_not_false_to_true (a : bool) (h : holdfast_not a = false) : a = true.
Proof. destruct a; [reflexivity | discriminate]. Qed.

Lemma holdfast_not_intro (a : bool) (h : a = false) : holdfast_not a = true.
Proof. destruct a; [discriminate | reflexivity]. Qed.

Lemma holdfast_bool_contra (P : Type@{holdfast_u0}) (a : bool) (ht : a = true) (hf : a = false) : P.
Proof. rewrite ht in hf. discriminate. Qed.

Lemma holdfast_or_intro_l (a b : bool) (ha : a = true) : holdfast_or a b = true.
Proof. rewrite ha. reflexivity. Qed.

Lemma holdfast_or_intro_r (a b : bool) (hb : b = true) : holdfast_or a b = true.
Proof. destruct a; [reflexivity | exact hb]. Qed.

Lemma holdfast_or_elim_l (a b : bool) (hor : holdfast_or a b = true) (hna : a = false) : b = true.
Proof. rewrite hna in hor. exact hor. Qed.

Lemma holdfast_or_elim_r (a b : bool) (hor : holdfast_or a b = true) (hnb : b = false) : a = true.
Proof. destruct a; [reflexivity | rewrite hnb in hor; exact hor]. Qed.

Lemma holdfast_and_false_elim_l (a b : bool) (hand : holdfast_and a b = false) (ha : a = true) : b = false.
Proof. rewrite ha in hand. exact hand. Qed.

Lemma holdfast_and_false_elim_r (a b : bool) (hand : holdfast_and a b = false) (hb : b = true) : a = false.
Proof. destruct a; [rewrite hb in hand; exact hand | reflexivity]. Qed.

Lemma holdfast_implies_mp (a b : bool) (himp : holdfast_implies a b = true) (ha : a = true) : b = true.
Proof. rewrite ha in himp. exact himp. Qed.

Lemma holdfast_implies_mt (a b : bool) (himp : holdfast_implies a b = true) (hnb : b = false) : a = false.
Proof. destruct a; [rewrite hnb in himp; discriminate | reflexivity]. Qed.

Lemma holdfast_implies_of_false (a b : bool) (hna : a = false) : holdfast_implies a b = true.
Proof. rewrite hna. reflexivity. Qed.

Lemma holdfast_implies_of_true (a b : bool) (hb : b = true) : holdfast_implies a b = true.
Proof. destruct a; [exact hb | reflexivity]. Qed.

Lemma holdfast_implies_false_l (a b : bool) (himp : holdfast_implies a b = false) : a = true.
Proof. destruct a; [reflexivity | discriminate]. Qed.

Lemma holdfast_implies_false_r (a b : bool) (himp : holdfast_implies a b = false) : b = false.
Proof. destruct a; [exact himp | discriminate]. Qed.

Lemma holdfast_implies_of_pi (a b : bool) (f : a = true -> b = true) : holdfast_implies a b = true.
Proof. destruct a; [exact (f eq_refl) | reflexivity]. Qed.

Lemma holdfast_ne_nat_false (a b : nat) (h : holdfast_ne_nat a b = true) : Nat.eqb a b = false.
Proof. unfold holdfast_ne_nat in h. destruct (Nat.eqb a b); [discriminate | reflexivity]. Qed.

Lemma holdfast_ne_bool_false (a b : bool) (h : holdfast_ne_bool a b = true) : holdfast_eq_bool a b = false.
Proof. unfold holdfast_ne_bool in h. destruct (holdfast_eq_bool a b); [discriminate | reflexivity]. Qed.

Lemma holdfast_nat_eqb_of_eq (a b : nat) (p : a = b) : Nat.eqb a b = true.
Proof. subst b. apply HoldFastNat.eqb_refl. Qed.

Lemma holdfast_nat_eq_contra (P : Type@{holdfast_u0}) (a b : nat) (heq : a = b) (hne : Nat.eqb a b = false) : P.
Proof. subst b. rewrite HoldFastNat.eqb_refl in hne. discriminate. Qed.

Lemma holdfast_int_eq_contra (P : Type@{holdfast_u0}) (tag : nat) (a b : holdfast_int tag)
    (heq : a = b) (hne : holdfast_int_eq tag a b = false) : P.
Proof. subst b. rewrite holdfast_int_eq_refl in hne. discriminate. Qed.

Definition holdfast_int_min (tag : nat) : holdfast_int tag :=
  let w := holdfast_tag_bits tag in
  holdfast_mk_int tag
    (if holdfast_tag_signed tag
     then match w with
          | O => holdfast_bnil
          | S k => holdfast_bcons true (holdfast_bits_pad k false holdfast_bnil)
          end
     else holdfast_bits_pad w false holdfast_bnil).

Definition holdfast_int_max (tag : nat) : holdfast_int tag :=
  let w := holdfast_tag_bits tag in
  holdfast_mk_int tag
    (if holdfast_tag_signed tag
     then match w with
          | O => holdfast_bnil
          | S k => holdfast_bcons false (holdfast_bits_pad k true holdfast_bnil)
          end
     else holdfast_bits_pad w true holdfast_bnil).

Lemma holdfast_bits_pad_len : forall n fill a,
  holdfast_bits_len (holdfast_bits_pad n fill a) = Corelib.Init.Nat.add n (holdfast_bits_len a).
Proof. induction n; intros fill a; cbn [holdfast_bits_pad holdfast_bits_len Corelib.Init.Nat.add]; congruence. Qed.

Lemma holdfast_bits_ule_pad_false : forall n bs,
  holdfast_bits_len bs = n ->
  holdfast_bits_ule (holdfast_bits_pad n false holdfast_bnil) bs = true.
Proof.
  induction n as [|n IH]; intros [|b bs] H; cbn [holdfast_bits_pad holdfast_bits_len holdfast_bits_ule] in *; try discriminate; [reflexivity |].
  injection H as H. destruct b; [reflexivity | exact (IH bs H)].
Qed.

Lemma holdfast_bits_ule_pad_true : forall n bs,
  holdfast_bits_len bs = n ->
  holdfast_bits_ule bs (holdfast_bits_pad n true holdfast_bnil) = true.
Proof.
  induction n as [|n IH]; intros [|b bs] H; cbn [holdfast_bits_pad holdfast_bits_len holdfast_bits_ule] in *; try discriminate; [reflexivity |].
  injection H as H. destruct b; [exact (IH bs H) | reflexivity].
Qed.

Lemma holdfast_int_min_le (tag : nat) (x : holdfast_int tag) :
  @Corelib.Init.Logic.eq bool (holdfast_int_le tag (holdfast_int_min tag) x) true.
Proof.
  unfold holdfast_int_le, holdfast_int_key, holdfast_int_min.
  pose proof (holdfast_int_width tag x) as Hx.
  destruct (holdfast_tag_signed tag) eqn:Hs.
  - destruct (holdfast_tag_bits tag) as [|k] eqn:Hw.
    + unfold holdfast_mk_int; cbn [holdfast_int_bits]; rewrite Hw; cbn [holdfast_bits_word holdfast_word_bits holdfast_bits_ule]. reflexivity.
    + unfold holdfast_mk_int. cbn [holdfast_int_bits].
      rewrite holdfast_bits_word_exact.
      * cbn [holdfast_not]. destruct (holdfast_int_bits tag x) as [|b bs]; [discriminate Hx |].
        injection Hx as Hx. cbn [holdfast_bits_ule].
        destruct b; [cbn [holdfast_not holdfast_eq_bool]; exact (holdfast_bits_ule_pad_false k bs Hx) | reflexivity].
      * rewrite Hw. cbn [holdfast_bits_len]. rewrite holdfast_bits_pad_len. cbn [holdfast_bits_len].
        rewrite HoldFastNat.add_0_r. reflexivity.
  - unfold holdfast_mk_int. cbn [holdfast_int_bits].
    rewrite holdfast_bits_word_exact.
    + exact (holdfast_bits_ule_pad_false (holdfast_tag_bits tag) (holdfast_int_bits tag x) Hx).
    + rewrite holdfast_bits_pad_len. cbn [holdfast_bits_len]. apply HoldFastNat.add_0_r.
Qed.

Lemma holdfast_int_le_max (tag : nat) (x : holdfast_int tag) :
  @Corelib.Init.Logic.eq bool (holdfast_int_le tag x (holdfast_int_max tag)) true.
Proof.
  unfold holdfast_int_le, holdfast_int_key, holdfast_int_max.
  pose proof (holdfast_int_width tag x) as Hx.
  destruct (holdfast_tag_signed tag) eqn:Hs.
  - destruct (holdfast_tag_bits tag) as [|k] eqn:Hw.
    + destruct (holdfast_int_bits tag x); [reflexivity | discriminate Hx].
    + unfold holdfast_mk_int. cbn [holdfast_int_bits].
      rewrite holdfast_bits_word_exact.
      * cbn [holdfast_not]. destruct (holdfast_int_bits tag x) as [|b bs]; [discriminate Hx |].
        injection Hx as Hx. cbn [holdfast_bits_ule].
        destruct b; [reflexivity | cbn [holdfast_not holdfast_eq_bool]; exact (holdfast_bits_ule_pad_true k bs Hx)].
      * rewrite Hw. cbn [holdfast_bits_len]. rewrite holdfast_bits_pad_len. cbn [holdfast_bits_len].
        rewrite HoldFastNat.add_0_r. reflexivity.
  - unfold holdfast_mk_int. cbn [holdfast_int_bits].
    rewrite holdfast_bits_word_exact.
    + exact (holdfast_bits_ule_pad_true (holdfast_tag_bits tag) (holdfast_int_bits tag x) Hx).
    + rewrite holdfast_bits_pad_len. cbn [holdfast_bits_len]. apply HoldFastNat.add_0_r.
Qed.

Lemma holdfast_bits_ule_antisym : forall a b,
  holdfast_bits_len a = holdfast_bits_len b ->
  holdfast_bits_ule a b = true ->
  holdfast_bits_ule b a = true ->
  a = b.
Proof.
  induction a as [|x xs IH]; intros [|y ys] Hlen H1 H2; cbn [holdfast_bits_len holdfast_bits_ule] in *;
    try discriminate; [reflexivity |].
  injection Hlen as Hlen.
  destruct x, y; cbn [holdfast_eq_bool] in *; try discriminate; f_equal; exact (IH ys Hlen H1 H2).
Qed.

Lemma holdfast_int_key_inj (tag : nat) (x y : holdfast_int tag)
  (h : @Corelib.Init.Logic.eq holdfast_bits (holdfast_int_key tag x) (holdfast_int_key tag y)) :
  @Corelib.Init.Logic.eq (holdfast_int tag) x y.
Proof.
  apply holdfast_int_bits_inj. unfold holdfast_int_key in h.
  destruct (holdfast_tag_signed tag); [| exact h].
  destruct (holdfast_int_bits tag x) as [|b1 xs], (holdfast_int_bits tag y) as [|b2 ys]; try discriminate; [reflexivity |].
  injection h as Hb Hxs. subst ys.
  destruct b1, b2; cbn [holdfast_not] in Hb; try discriminate; reflexivity.
Qed.

Lemma holdfast_int_le_antisym (tag : nat) (x y : holdfast_int tag)
  (h1 : @Corelib.Init.Logic.eq bool (holdfast_int_le tag x y) true)
  (h2 : @Corelib.Init.Logic.eq bool (holdfast_int_le tag y x) true) :
  @Corelib.Init.Logic.eq (holdfast_int tag) x y.
Proof.
  apply holdfast_int_key_inj, holdfast_bits_ule_antisym; [| exact h1 | exact h2].
  pose proof (holdfast_int_width tag x) as Hx.
  pose proof (holdfast_int_width tag y) as Hy.
  unfold holdfast_int_key. destruct (holdfast_tag_signed tag).
  - destruct (holdfast_int_bits tag x), (holdfast_int_bits tag y); cbn [holdfast_bits_len] in *; congruence.
  - congruence.
Qed.

Lemma holdfast_bits_pad_bcons : forall n fill a,
  holdfast_bits_pad n fill (holdfast_bcons fill a) = holdfast_bcons fill (holdfast_bits_pad n fill a).
Proof. induction n as [|n IH]; intros fill a; cbn [holdfast_bits_pad]; [reflexivity | f_equal; exact (IH fill a)]. Qed.

Lemma holdfast_bits_take_lsb_nil_rev : forall k fill acc,
  holdfast_bits_rev_acc (holdfast_bits_take_lsb k fill holdfast_bnil) acc = holdfast_bits_pad k fill acc.
Proof.
  induction k as [|k IH]; intros fill acc; cbn [holdfast_bits_take_lsb holdfast_bits_rev_acc holdfast_bits_pad]; [reflexivity |].
  rewrite IH. apply holdfast_bits_pad_bcons.
Qed.

Lemma holdfast_bits_take_lsb_rev_acc : forall r k fill acc,
  holdfast_bits_rev_acc (holdfast_bits_take_lsb (Corelib.Init.Nat.add (holdfast_bits_len r) k) fill r) acc =
  holdfast_bits_pad k fill (holdfast_bits_rev_acc r acc).
Proof.
  induction r as [|x xs IH]; intros k fill acc; cbn [holdfast_bits_len Corelib.Init.Nat.add holdfast_bits_take_lsb holdfast_bits_rev_acc].
  - apply holdfast_bits_take_lsb_nil_rev.
  - apply IH.
Qed.

Lemma holdfast_bits_resize_pad : forall n fill xs,
  (holdfast_bits_len xs <= n)%nat ->
  holdfast_bits_resize n fill xs = holdfast_bits_pad (Corelib.Init.Nat.sub n (holdfast_bits_len xs)) fill xs.
Proof.
  intros n fill xs Hle. unfold holdfast_bits_resize.
  transitivity (holdfast_bits_rev (holdfast_bits_take_lsb (Corelib.Init.Nat.add (holdfast_bits_len (holdfast_bits_rev xs)) (Corelib.Init.Nat.sub n (holdfast_bits_len xs))) fill (holdfast_bits_rev xs))).
  - f_equal. f_equal. rewrite holdfast_bits_rev_length, HoldFastNat.add_comm, HoldFastNat.sub_add; [reflexivity | exact Hle].
  - unfold holdfast_bits_rev. rewrite holdfast_bits_take_lsb_rev_acc, holdfast_bits_rev_acc_rev. reflexivity.
Qed.

Lemma holdfast_bits_ule_pad_left : forall k a b,
  holdfast_bits_ule (holdfast_bits_pad k false a) (holdfast_bits_pad k false b) = holdfast_bits_ule a b.
Proof. induction k as [|k IH]; intros a b; cbn [holdfast_bits_pad holdfast_bits_ule holdfast_eq_bool]; [reflexivity | exact (IH a b)]. Qed.

Lemma holdfast_bits_ult_pad_left : forall k a b,
  holdfast_bits_ult (holdfast_bits_pad k false a) (holdfast_bits_pad k false b) = holdfast_bits_ult a b.
Proof. induction k as [|k IH]; intros a b; cbn [holdfast_bits_pad holdfast_bits_ult holdfast_eq_bool]; [reflexivity | exact (IH a b)]. Qed.

Lemma holdfast_bits_take_lsb_len : forall n fill a,
  holdfast_bits_len (holdfast_bits_take_lsb n fill a) = n.
Proof. induction n as [|n IH]; intros fill [|x xs]; cbn [holdfast_bits_take_lsb holdfast_bits_len]; auto. Qed.

Lemma holdfast_int_from_le_mono (src dst : nat) (x y : holdfast_int src)
  (hs : @Corelib.Init.Logic.eq bool (holdfast_tag_signed src) false)
  (hd : @Corelib.Init.Logic.eq bool (holdfast_tag_signed dst) false)
  (hw : @Corelib.Init.Logic.eq bool (Corelib.Init.Nat.leb (holdfast_tag_bits src) (holdfast_tag_bits dst)) true)
  (h : @Corelib.Init.Logic.eq bool (holdfast_int_le src x y) true) :
  @Corelib.Init.Logic.eq bool (holdfast_int_le dst (holdfast_int_from src dst x) (holdfast_int_from src dst y)) true.
Proof.
  unfold holdfast_int_le, holdfast_int_key, holdfast_int_from, holdfast_int_negative in *.
  rewrite hs, hd in *. cbn [holdfast_and] in *.
  unfold holdfast_mk_int. cbn [holdfast_int_bits].
  rewrite !holdfast_bits_word_exact by (unfold holdfast_bits_resize; rewrite holdfast_bits_rev_length, holdfast_bits_take_lsb_len; reflexivity).
  apply HoldFastNat.leb_to_le in hw.
  rewrite !holdfast_bits_resize_pad by (rewrite holdfast_int_width; exact hw).
  rewrite !holdfast_int_width, holdfast_bits_ule_pad_left. exact h.
Qed.

Lemma holdfast_int_from_lt_mono (src dst : nat) (x y : holdfast_int src)
  (hs : @Corelib.Init.Logic.eq bool (holdfast_tag_signed src) false)
  (hd : @Corelib.Init.Logic.eq bool (holdfast_tag_signed dst) false)
  (hw : @Corelib.Init.Logic.eq bool (Corelib.Init.Nat.leb (holdfast_tag_bits src) (holdfast_tag_bits dst)) true)
  (h : @Corelib.Init.Logic.eq bool (holdfast_int_lt src x y) true) :
  @Corelib.Init.Logic.eq bool (holdfast_int_lt dst (holdfast_int_from src dst x) (holdfast_int_from src dst y)) true.
Proof.
  unfold holdfast_int_lt, holdfast_int_key, holdfast_int_from, holdfast_int_negative in *.
  rewrite hs, hd in *. cbn [holdfast_and] in *.
  unfold holdfast_mk_int. cbn [holdfast_int_bits].
  rewrite !holdfast_bits_word_exact by (unfold holdfast_bits_resize; rewrite holdfast_bits_rev_length, holdfast_bits_take_lsb_len; reflexivity).
  apply HoldFastNat.leb_to_le in hw.
  rewrite !holdfast_bits_resize_pad by (rewrite holdfast_int_width; exact hw).
  rewrite !holdfast_int_width, holdfast_bits_ult_pad_left. exact h.
Qed.

Lemma holdfast_int_from_le_max (src dst : nat) (x : holdfast_int src)
  (hs : @Corelib.Init.Logic.eq bool (holdfast_tag_signed src) false)
  (hd : @Corelib.Init.Logic.eq bool (holdfast_tag_signed dst) false)
  (hw : @Corelib.Init.Logic.eq bool (Corelib.Init.Nat.leb (holdfast_tag_bits src) (holdfast_tag_bits dst)) true) :
  @Corelib.Init.Logic.eq bool (holdfast_int_le dst (holdfast_int_from src dst x) (holdfast_int_from src dst (holdfast_int_max src))) true.
Proof. exact (holdfast_int_from_le_mono src dst x (holdfast_int_max src) hs hd hw (holdfast_int_le_max src x)). Qed.

Lemma holdfast_and_comm (a b : bool) : holdfast_and a b = holdfast_and b a.
Proof. destruct a, b; reflexivity. Qed.

Lemma holdfast_or_comm (a b : bool) : holdfast_or a b = holdfast_or b a.
Proof. destruct a, b; reflexivity. Qed.

Lemma holdfast_eq_bool_comm (a b : bool) : holdfast_eq_bool a b = holdfast_eq_bool b a.
Proof. destruct a, b; reflexivity. Qed.

Lemma holdfast_ne_bool_comm (a b : bool) : holdfast_ne_bool a b = holdfast_ne_bool b a.
Proof. destruct a, b; reflexivity. Qed.

Lemma holdfast_and_idem (a : bool) : holdfast_and a a = a.
Proof. destruct a; reflexivity. Qed.

Lemma holdfast_or_idem (a : bool) : holdfast_or a a = a.
Proof. destruct a; reflexivity. Qed.

Lemma holdfast_bool_and_true_r (a : bool) : holdfast_and a true = a.
Proof. destruct a; reflexivity. Qed.

Lemma holdfast_bool_and_false_r (a : bool) : holdfast_and a false = false.
Proof. destruct a; reflexivity. Qed.

Lemma holdfast_bool_or_false_r (a : bool) : holdfast_or a false = a.
Proof. destruct a; reflexivity. Qed.

Lemma holdfast_bool_or_true_r (a : bool) : holdfast_or a true = true.
Proof. destruct a; reflexivity. Qed.

Lemma holdfast_bool_and_not_r (a : bool) : holdfast_and a (holdfast_not a) = false.
Proof. destruct a; reflexivity. Qed.

Lemma holdfast_bool_or_not_r (a : bool) : holdfast_or a (holdfast_not a) = true.
Proof. destruct a; reflexivity. Qed.

Lemma holdfast_eq_nat_comm (a b : nat) : Nat.eqb a b = Nat.eqb b a.
Proof. apply HoldFastNat.eqb_sym. Qed.

Lemma holdfast_ne_nat_comm (a b : nat) : holdfast_ne_nat a b = holdfast_ne_nat b a.
Proof. unfold holdfast_ne_nat. rewrite HoldFastNat.eqb_sym. reflexivity. Qed.

Lemma holdfast_bits_not_len (a : holdfast_bits) :
  holdfast_bits_len (holdfast_bits_not a) = holdfast_bits_len a.
Proof. induction a as [|x xs IH]; simpl; auto. Qed.

Lemma holdfast_bits_not_involutive (a : holdfast_bits) :
  holdfast_bits_not (holdfast_bits_not a) = a.
Proof. induction a as [|x xs IH]; simpl; [reflexivity | destruct x; simpl; f_equal; exact IH]. Qed.

Lemma holdfast_bits_and_len (a b : holdfast_bits) :
  holdfast_bits_len a = holdfast_bits_len b ->
  holdfast_bits_len (holdfast_bits_and a b) = holdfast_bits_len a.
Proof.
  revert b. induction a as [|x xs IH]; intros [|y ys] H; simpl in *; try discriminate; [reflexivity |].
  f_equal. apply IH. congruence.
Qed.

Lemma holdfast_bits_and_comm (a b : holdfast_bits) :
  holdfast_bits_and a b = holdfast_bits_and b a.
Proof.
  revert b. induction a as [|x xs IH]; intros [|y ys]; simpl; try reflexivity.
  f_equal; [apply holdfast_and_comm | apply IH].
Qed.

Lemma holdfast_bits_and_idem (a : holdfast_bits) :
  holdfast_bits_and a a = a.
Proof.
  induction a as [|x xs IH]; simpl; [reflexivity | f_equal; [apply holdfast_and_idem | exact IH]].
Qed.

Lemma holdfast_bits_and_assoc (a b c : holdfast_bits) :
  holdfast_bits_and (holdfast_bits_and a b) c = holdfast_bits_and a (holdfast_bits_and b c).
Proof.
  revert b c. induction a as [|x xs IH]; intros [|y ys] [|z zs]; simpl; try reflexivity.
  f_equal; [destruct x, y, z; reflexivity | apply IH].
Qed.

Lemma holdfast_bits_or_len (a b : holdfast_bits) :
  holdfast_bits_len a = holdfast_bits_len b ->
  holdfast_bits_len (holdfast_bits_or a b) = holdfast_bits_len a.
Proof.
  revert b. induction a as [|x xs IH]; intros [|y ys] H; simpl in *; try discriminate; [reflexivity |].
  f_equal. apply IH. congruence.
Qed.

Lemma holdfast_bits_or_comm (a b : holdfast_bits) :
  holdfast_bits_or a b = holdfast_bits_or b a.
Proof.
  revert b. induction a as [|x xs IH]; intros [|y ys]; simpl; try reflexivity.
  f_equal; [apply holdfast_or_comm | apply IH].
Qed.

Lemma holdfast_bits_or_idem (a : holdfast_bits) :
  holdfast_bits_or a a = a.
Proof.
  induction a as [|x xs IH]; simpl; [reflexivity | f_equal; [apply holdfast_or_idem | exact IH]].
Qed.

Lemma holdfast_bits_or_assoc (a b c : holdfast_bits) :
  holdfast_bits_or (holdfast_bits_or a b) c = holdfast_bits_or a (holdfast_bits_or b c).
Proof.
  revert b c. induction a as [|x xs IH]; intros [|y ys] [|z zs]; simpl; try reflexivity.
  f_equal; [destruct x, y, z; reflexivity | apply IH].
Qed.

Lemma holdfast_bits_xor_len (a b : holdfast_bits) :
  holdfast_bits_len a = holdfast_bits_len b ->
  holdfast_bits_len (holdfast_bits_xor a b) = holdfast_bits_len a.
Proof.
  revert b. induction a as [|x xs IH]; intros [|y ys] H; simpl in *; try discriminate; [reflexivity |].
  f_equal. apply IH. congruence.
Qed.

Lemma holdfast_bits_xor_comm (a b : holdfast_bits) :
  holdfast_bits_xor a b = holdfast_bits_xor b a.
Proof.
  revert b. induction a as [|x xs IH]; intros [|y ys]; simpl; try reflexivity.
  f_equal; [destruct x, y; reflexivity | apply IH].
Qed.

Lemma holdfast_bits_xor_assoc (a b c : holdfast_bits) :
  holdfast_bits_xor (holdfast_bits_xor a b) c = holdfast_bits_xor a (holdfast_bits_xor b c).
Proof.
  revert b c. induction a as [|x xs IH]; intros [|y ys] [|z zs]; simpl; try reflexivity.
  f_equal; [destruct x, y, z; reflexivity | apply IH].
Qed.

Lemma holdfast_bits_add_lsb_comm (a b : holdfast_bits) (c : bool) :
  holdfast_bits_add_lsb a b c = holdfast_bits_add_lsb b a c.
Proof.
  revert b c. induction a as [|x xs IH]; intros [|y ys] c; simpl; try reflexivity.
  f_equal; [destruct x, y, c; reflexivity |].
  replace (holdfast_or (holdfast_and x y) (holdfast_and (holdfast_xorb x y) c))
    with (holdfast_or (holdfast_and y x) (holdfast_and (holdfast_xorb y x) c))
    by (destruct x, y, c; reflexivity).
  apply IH.
Qed.

Lemma holdfast_bits_zero_rev_acc (a acc : holdfast_bits) :
  holdfast_bits_zero a = true -> holdfast_bits_zero acc = true ->
  holdfast_bits_zero (holdfast_bits_rev_acc a acc) = true.
Proof.
  revert acc. induction a as [|x xs IH]; intros acc Ha Hacc; simpl in *; [exact Hacc |].
  destruct x; [discriminate |]. apply IH; [exact Ha | simpl; exact Hacc].
Qed.

Lemma holdfast_bits_zero_rev (a : holdfast_bits) :
  holdfast_bits_zero a = true -> holdfast_bits_zero (holdfast_bits_rev a) = true.
Proof. intro Ha. apply holdfast_bits_zero_rev_acc; [exact Ha | reflexivity]. Qed.

Lemma holdfast_bits_zero_unique (a b : holdfast_bits) :
  holdfast_bits_len a = holdfast_bits_len b ->
  holdfast_bits_zero a = true -> holdfast_bits_zero b = true -> a = b.
Proof.
  revert b. induction a as [|x xs IH]; intros [|y ys] Hlen Ha Hb; simpl in *; try discriminate; [reflexivity |].
  destruct x, y; simpl in Ha, Hb; try discriminate. f_equal. apply IH; [congruence | exact Ha | exact Hb].
Qed.

Lemma holdfast_bits_xor_self_zero (a : holdfast_bits) :
  holdfast_bits_zero (holdfast_bits_xor a a) = true.
Proof. induction a as [|x xs IH]; simpl; [reflexivity | destruct x; simpl; exact IH]. Qed.

Lemma holdfast_bits_xor_zero_right (a z : holdfast_bits) :
  holdfast_bits_len a = holdfast_bits_len z ->
  holdfast_bits_zero z = true -> holdfast_bits_xor a z = a.
Proof.
  revert z. induction a as [|x xs IH]; intros [|y ys] Hlen Hz; simpl in *; try discriminate; [reflexivity |].
  destruct y; [discriminate |]. destruct x; cbn; f_equal; (apply IH; [congruence | exact Hz]).
Qed.

Lemma holdfast_bits_and_zero_right (a z : holdfast_bits) :
  holdfast_bits_len a = holdfast_bits_len z ->
  holdfast_bits_zero z = true -> holdfast_bits_and a z = z.
Proof.
  revert z. induction a as [|x xs IH]; intros [|y ys] Hlen Hz; simpl in *; try discriminate; [reflexivity |].
  destruct y; [discriminate |]. destruct x; cbn; f_equal; (apply IH; [congruence | exact Hz]).
Qed.

Lemma holdfast_bits_or_zero_right (a z : holdfast_bits) :
  holdfast_bits_len a = holdfast_bits_len z ->
  holdfast_bits_zero z = true -> holdfast_bits_or a z = a.
Proof.
  revert z. induction a as [|x xs IH]; intros [|y ys] Hlen Hz; simpl in *; try discriminate; [reflexivity |].
  destruct y; [discriminate |]. destruct x; cbn; f_equal; (apply IH; [congruence | exact Hz]).
Qed.

Lemma holdfast_bits_eqb_comm (a b : holdfast_bits) :
  holdfast_bits_eqb a b = holdfast_bits_eqb b a.
Proof.
  revert b. induction a as [|x xs IH]; intros [|y ys]; simpl; try reflexivity.
  rewrite holdfast_eq_bool_comm, IH. reflexivity.
Qed.

Lemma holdfast_int_not_bits (tag : nat) (a : holdfast_int tag) :
  holdfast_int_bits tag (holdfast_int_not tag a) = holdfast_bits_not (holdfast_int_bits tag a).
Proof.
  unfold holdfast_int_not, holdfast_mk_int. cbn [holdfast_int_bits].
  apply holdfast_bits_word_exact. rewrite holdfast_bits_not_len, holdfast_int_width. reflexivity.
Qed.

Lemma holdfast_int_not_involutive (tag : nat) (a : holdfast_int tag) :
  holdfast_int_not tag (holdfast_int_not tag a) = a.
Proof. apply holdfast_int_bits_inj. rewrite !holdfast_int_not_bits. apply holdfast_bits_not_involutive. Qed.

Lemma holdfast_int_and_bits (tag : nat) (a b : holdfast_int tag) :
  holdfast_int_bits tag (holdfast_int_and tag a b) =
  holdfast_bits_and (holdfast_int_bits tag a) (holdfast_int_bits tag b).
Proof.
  unfold holdfast_int_and, holdfast_mk_int. cbn [holdfast_int_bits].
  apply holdfast_bits_word_exact. rewrite holdfast_bits_and_len; rewrite !holdfast_int_width; reflexivity.
Qed.

Lemma holdfast_int_or_bits (tag : nat) (a b : holdfast_int tag) :
  holdfast_int_bits tag (holdfast_int_or tag a b) =
  holdfast_bits_or (holdfast_int_bits tag a) (holdfast_int_bits tag b).
Proof.
  unfold holdfast_int_or, holdfast_mk_int. cbn [holdfast_int_bits].
  apply holdfast_bits_word_exact. rewrite holdfast_bits_or_len; rewrite !holdfast_int_width; reflexivity.
Qed.

Lemma holdfast_int_xor_bits (tag : nat) (a b : holdfast_int tag) :
  holdfast_int_bits tag (holdfast_int_xor tag a b) =
  holdfast_bits_xor (holdfast_int_bits tag a) (holdfast_int_bits tag b).
Proof.
  unfold holdfast_int_xor, holdfast_mk_int. cbn [holdfast_int_bits].
  apply holdfast_bits_word_exact. rewrite holdfast_bits_xor_len; rewrite !holdfast_int_width; reflexivity.
Qed.

Lemma holdfast_int_and_comm (tag : nat) (a b : holdfast_int tag) :
  holdfast_int_and tag a b = holdfast_int_and tag b a.
Proof. apply holdfast_int_bits_inj. rewrite !holdfast_int_and_bits. apply holdfast_bits_and_comm. Qed.

Lemma holdfast_int_or_comm (tag : nat) (a b : holdfast_int tag) :
  holdfast_int_or tag a b = holdfast_int_or tag b a.
Proof. apply holdfast_int_bits_inj. rewrite !holdfast_int_or_bits. apply holdfast_bits_or_comm. Qed.

Lemma holdfast_int_xor_comm (tag : nat) (a b : holdfast_int tag) :
  holdfast_int_xor tag a b = holdfast_int_xor tag b a.
Proof. apply holdfast_int_bits_inj. rewrite !holdfast_int_xor_bits. apply holdfast_bits_xor_comm. Qed.

Lemma holdfast_int_add_comm (tag : nat) (a b : holdfast_int tag) :
  holdfast_int_add tag a b = holdfast_int_add tag b a.
Proof.
  apply holdfast_int_bits_inj. rewrite !holdfast_int_add_bits.
  unfold holdfast_bits_add. rewrite holdfast_bits_add_lsb_comm. reflexivity.
Qed.

Lemma holdfast_int_eq_comm (tag : nat) (a b : holdfast_int tag) :
  holdfast_int_eq tag a b = holdfast_int_eq tag b a.
Proof. unfold holdfast_int_eq. apply holdfast_bits_eqb_comm. Qed.

Lemma holdfast_int_ne_comm (tag : nat) (a b : holdfast_int tag) :
  holdfast_int_ne tag a b = holdfast_int_ne tag b a.
Proof. unfold holdfast_int_ne. rewrite holdfast_int_eq_comm. reflexivity. Qed.

Lemma holdfast_int_and_idem (tag : nat) (a : holdfast_int tag) :
  holdfast_int_and tag a a = a.
Proof. apply holdfast_int_bits_inj. rewrite holdfast_int_and_bits. apply holdfast_bits_and_idem. Qed.

Lemma holdfast_int_or_idem (tag : nat) (a : holdfast_int tag) :
  holdfast_int_or tag a a = a.
Proof. apply holdfast_int_bits_inj. rewrite holdfast_int_or_bits. apply holdfast_bits_or_idem. Qed.

Lemma holdfast_int_and_assoc (tag : nat) (a b c : holdfast_int tag) :
  holdfast_int_and tag (holdfast_int_and tag a b) c = holdfast_int_and tag a (holdfast_int_and tag b c).
Proof. apply holdfast_int_bits_inj. rewrite !holdfast_int_and_bits. apply holdfast_bits_and_assoc. Qed.

Lemma holdfast_int_or_assoc (tag : nat) (a b c : holdfast_int tag) :
  holdfast_int_or tag (holdfast_int_or tag a b) c = holdfast_int_or tag a (holdfast_int_or tag b c).
Proof. apply holdfast_int_bits_inj. rewrite !holdfast_int_or_bits. apply holdfast_bits_or_assoc. Qed.

Lemma holdfast_int_xor_assoc (tag : nat) (a b c : holdfast_int tag) :
  holdfast_int_xor tag (holdfast_int_xor tag a b) c = holdfast_int_xor tag a (holdfast_int_xor tag b c).
Proof. apply holdfast_int_bits_inj. rewrite !holdfast_int_xor_bits. apply holdfast_bits_xor_assoc. Qed.

Lemma holdfast_int_add_zero_r (tag : nat) (a z : holdfast_int tag)
    (hz : holdfast_bits_zero (holdfast_int_bits tag z) = true) :
  holdfast_int_add tag a z = a.
Proof.
  apply holdfast_int_bits_inj. rewrite holdfast_int_add_bits. unfold holdfast_bits_add.
  rewrite holdfast_bits_zero_right.
  - apply holdfast_bits_rev_rev.
  - apply holdfast_bits_zero_rev. exact hz.
  - rewrite !holdfast_bits_rev_length, !holdfast_int_width. reflexivity.
Qed.

Lemma holdfast_int_add_zero_l (tag : nat) (z a : holdfast_int tag)
    (hz : holdfast_bits_zero (holdfast_int_bits tag z) = true) :
  holdfast_int_add tag z a = a.
Proof. rewrite holdfast_int_add_comm. apply holdfast_int_add_zero_r. exact hz. Qed.

Lemma holdfast_int_xor_self (tag : nat) (a z : holdfast_int tag)
    (hz : holdfast_bits_zero (holdfast_int_bits tag z) = true) :
  holdfast_int_xor tag a a = z.
Proof.
  apply holdfast_int_bits_inj. rewrite holdfast_int_xor_bits.
  apply holdfast_bits_zero_unique.
  - rewrite holdfast_bits_xor_len; rewrite !holdfast_int_width; reflexivity.
  - apply holdfast_bits_xor_self_zero.
  - exact hz.
Qed.

Lemma holdfast_int_xor_zero_r (tag : nat) (a z : holdfast_int tag)
    (hz : holdfast_bits_zero (holdfast_int_bits tag z) = true) :
  holdfast_int_xor tag a z = a.
Proof.
  apply holdfast_int_bits_inj. rewrite holdfast_int_xor_bits.
  apply holdfast_bits_xor_zero_right; [rewrite !holdfast_int_width; reflexivity | exact hz].
Qed.

Lemma holdfast_int_xor_zero_l (tag : nat) (z a : holdfast_int tag)
    (hz : holdfast_bits_zero (holdfast_int_bits tag z) = true) :
  holdfast_int_xor tag z a = a.
Proof. rewrite holdfast_int_xor_comm. apply holdfast_int_xor_zero_r. exact hz. Qed.

Lemma holdfast_int_and_zero_r (tag : nat) (a z : holdfast_int tag)
    (hz : holdfast_bits_zero (holdfast_int_bits tag z) = true) :
  holdfast_int_and tag a z = z.
Proof.
  apply holdfast_int_bits_inj. rewrite holdfast_int_and_bits.
  apply holdfast_bits_and_zero_right; [rewrite !holdfast_int_width; reflexivity | exact hz].
Qed.

Lemma holdfast_int_and_zero_l (tag : nat) (z a : holdfast_int tag)
    (hz : holdfast_bits_zero (holdfast_int_bits tag z) = true) :
  holdfast_int_and tag z a = z.
Proof. rewrite holdfast_int_and_comm. apply holdfast_int_and_zero_r. exact hz. Qed.

Lemma holdfast_int_or_zero_r (tag : nat) (a z : holdfast_int tag)
    (hz : holdfast_bits_zero (holdfast_int_bits tag z) = true) :
  holdfast_int_or tag a z = a.
Proof.
  apply holdfast_int_bits_inj. rewrite holdfast_int_or_bits.
  apply holdfast_bits_or_zero_right; [rewrite !holdfast_int_width; reflexivity | exact hz].
Qed.

Lemma holdfast_int_or_zero_l (tag : nat) (z a : holdfast_int tag)
    (hz : holdfast_bits_zero (holdfast_int_bits tag z) = true) :
  holdfast_int_or tag z a = a.
Proof. rewrite holdfast_int_or_comm. apply holdfast_int_or_zero_r. exact hz. Qed.

Inductive holdfast_npoly_expr : Type@{holdfast_u0} :=
| holdfast_npe_const : nat -> holdfast_npoly_expr
| holdfast_npe_var : nat -> holdfast_npoly_expr
| holdfast_npe_add : holdfast_npoly_expr -> holdfast_npoly_expr -> holdfast_npoly_expr
| holdfast_npe_mul : holdfast_npoly_expr -> holdfast_npoly_expr -> holdfast_npoly_expr.

Fixpoint holdfast_npoly_eval (env : holdfast_Seq nat) (e : holdfast_npoly_expr) : nat :=
  match e with
  | holdfast_npe_const n => n
  | holdfast_npe_var i => holdfast_Seq_At nat 0 env i
  | holdfast_npe_add a b => Nat.add (holdfast_npoly_eval env a) (holdfast_npoly_eval env b)
  | holdfast_npe_mul a b => Nat.mul (holdfast_npoly_eval env a) (holdfast_npoly_eval env b)
  end.

Fixpoint holdfast_npoly_mono_eval (env : holdfast_Seq nat) (m : holdfast_Seq nat) : nat :=
  match m with
  | holdfast_Seq_Empty _ => 1
  | holdfast_Seq_Cons _ v rest => Nat.mul (holdfast_Seq_At nat 0 env v) (holdfast_npoly_mono_eval env rest)
  end.

Fixpoint holdfast_npoly_mono_insert (v : nat) (m : holdfast_Seq nat) : holdfast_Seq nat :=
  match m with
  | holdfast_Seq_Empty _ => holdfast_Seq_Singleton nat v
  | holdfast_Seq_Cons _ x xs =>
      if Nat.leb v x then holdfast_Seq_Cons nat v m
      else holdfast_Seq_Cons nat x (holdfast_npoly_mono_insert v xs)
  end.

Lemma holdfast_npoly_mono_insert_eval (env : holdfast_Seq nat) (v : nat) (m : holdfast_Seq nat) :
  holdfast_npoly_mono_eval env (holdfast_npoly_mono_insert v m) =
  Nat.mul (holdfast_Seq_At nat 0 env v) (holdfast_npoly_mono_eval env m).
Proof.
  induction m as [|x xs IH]; cbn; [reflexivity |].
  destruct (Nat.leb v x); cbn; [reflexivity |].
  rewrite IH, !HoldFastNat.mul_assoc.
  rewrite (HoldFastNat.mul_comm (holdfast_Seq_At nat 0 env x) (holdfast_Seq_At nat 0 env v)).
  reflexivity.
Qed.

Fixpoint holdfast_npoly_mono_mul (m1 m2 : holdfast_Seq nat) : holdfast_Seq nat :=
  match m1 with
  | holdfast_Seq_Empty _ => m2
  | holdfast_Seq_Cons _ v rest => holdfast_npoly_mono_insert v (holdfast_npoly_mono_mul rest m2)
  end.

Lemma holdfast_npoly_mono_mul_eval (env : holdfast_Seq nat) (m1 m2 : holdfast_Seq nat) :
  holdfast_npoly_mono_eval env (holdfast_npoly_mono_mul m1 m2) =
  Nat.mul (holdfast_npoly_mono_eval env m1) (holdfast_npoly_mono_eval env m2).
Proof.
  induction m1 as [|v rest IH]; cbn; [rewrite HoldFastNat.add_0_r; reflexivity |].
  rewrite holdfast_npoly_mono_insert_eval, IH, HoldFastNat.mul_assoc. reflexivity.
Qed.

Fixpoint holdfast_npoly_mono_cmp (m1 m2 : holdfast_Seq nat) : comparison :=
  match m1, m2 with
  | holdfast_Seq_Empty _, holdfast_Seq_Empty _ => Eq
  | holdfast_Seq_Empty _, holdfast_Seq_Cons _ _ _ => Lt
  | holdfast_Seq_Cons _ _ _, holdfast_Seq_Empty _ => Gt
  | holdfast_Seq_Cons _ x xs, holdfast_Seq_Cons _ y ys =>
      if Nat.ltb x y then Lt
      else if Nat.ltb y x then Gt
      else holdfast_npoly_mono_cmp xs ys
  end.

Lemma holdfast_npoly_mono_cmp_eq (m1 m2 : holdfast_Seq nat) :
  holdfast_npoly_mono_cmp m1 m2 = Eq -> m1 = m2.
Proof.
  revert m2. induction m1 as [|x xs IH]; intros [|y ys] H; cbn [holdfast_npoly_mono_cmp] in H; try discriminate; [reflexivity |].
  destruct (Nat.ltb x y) eqn:Hxy; [discriminate |].
  destruct (Nat.ltb y x) eqn:Hyx; [discriminate |].
  apply HoldFastNat.ltb_to_ge in Hxy. apply HoldFastNat.ltb_to_ge in Hyx.
  assert (x = y) by (apply HoldFastNat.le_antisymm; assumption). subst y. f_equal. apply IH. exact H.
Qed.

Fixpoint holdfast_npoly_eval_norm (env : holdfast_Seq nat) (p : holdfast_Seq (@prod nat (holdfast_Seq nat))) : nat :=
  match p with
  | holdfast_Seq_Empty _ => 0
  | holdfast_Seq_Cons _ (@pair _ _ c m) rest =>
      Nat.add (Nat.mul c (holdfast_npoly_mono_eval env m)) (holdfast_npoly_eval_norm env rest)
  end.

Fixpoint holdfast_npoly_add_term (c : nat) (m : holdfast_Seq nat)
    (p : holdfast_Seq (@prod nat (holdfast_Seq nat)))
    : holdfast_Seq (@prod nat (holdfast_Seq nat)) :=
  match c with
  | O => p
  | S _ =>
      match p with
      | holdfast_Seq_Empty _ => holdfast_Seq_Singleton _ (@pair nat (holdfast_Seq nat) c m)
      | holdfast_Seq_Cons _ (@pair _ _ c' m') rest =>
          match holdfast_npoly_mono_cmp m m' with
          | Lt => holdfast_Seq_Cons _ (@pair nat (holdfast_Seq nat) c m) p
          | Eq => holdfast_Seq_Cons _ (@pair nat (holdfast_Seq nat) (Nat.add c c') m') rest
          | Gt => holdfast_Seq_Cons _ (@pair nat (holdfast_Seq nat) c' m') (holdfast_npoly_add_term c m rest)
          end
      end
  end.

Lemma holdfast_npoly_add_term_eval (env : holdfast_Seq nat) (c : nat) (m : holdfast_Seq nat)
    (p : holdfast_Seq (@prod nat (holdfast_Seq nat))) :
  holdfast_npoly_eval_norm env (holdfast_npoly_add_term c m p) =
  Nat.add (Nat.mul c (holdfast_npoly_mono_eval env m)) (holdfast_npoly_eval_norm env p).
Proof.
  destruct c as [|c0]; [destruct p as [|[c' m'] rest]; cbn; reflexivity |].
  induction p as [|[c' m'] rest IH]; cbn; [rewrite !HoldFastNat.add_0_r; reflexivity |].
  destruct (holdfast_npoly_mono_cmp m m') eqn:Hcmp; cbn.
  - apply holdfast_npoly_mono_cmp_eq in Hcmp. subst m'.
    rewrite HoldFastNat.mul_add_distr_r, !HoldFastNat.add_assoc. reflexivity.
  - reflexivity.
  - rewrite IH.
    rewrite HoldFastNat.add_assoc, (HoldFastNat.add_comm (c' * holdfast_npoly_mono_eval env m') (S c0 * holdfast_npoly_mono_eval env m)), <- HoldFastNat.add_assoc.
    reflexivity.
Qed.

Fixpoint holdfast_npoly_add (p1 p2 : holdfast_Seq (@prod nat (holdfast_Seq nat)))
    : holdfast_Seq (@prod nat (holdfast_Seq nat)) :=
  match p1 with
  | holdfast_Seq_Empty _ => p2
  | holdfast_Seq_Cons _ (@pair _ _ c m) rest =>
      holdfast_npoly_add_term c m (holdfast_npoly_add rest p2)
  end.

Lemma holdfast_npoly_add_eval (env : holdfast_Seq nat)
    (p1 p2 : holdfast_Seq (@prod nat (holdfast_Seq nat))) :
  holdfast_npoly_eval_norm env (holdfast_npoly_add p1 p2) =
  Nat.add (holdfast_npoly_eval_norm env p1) (holdfast_npoly_eval_norm env p2).
Proof.
  induction p1 as [|[c m] rest IH]; cbn; [reflexivity |].
  rewrite holdfast_npoly_add_term_eval, IH, HoldFastNat.add_assoc. reflexivity.
Qed.

Fixpoint holdfast_npoly_mul_term (c : nat) (m : holdfast_Seq nat)
    (p : holdfast_Seq (@prod nat (holdfast_Seq nat)))
    : holdfast_Seq (@prod nat (holdfast_Seq nat)) :=
  match p with
  | holdfast_Seq_Empty _ => holdfast_Seq_Empty _
  | holdfast_Seq_Cons _ (@pair _ _ c' m') rest =>
      holdfast_npoly_add_term (Nat.mul c c') (holdfast_npoly_mono_mul m m') (holdfast_npoly_mul_term c m rest)
  end.

Lemma holdfast_npoly_mul_term_eval (env : holdfast_Seq nat) (c : nat) (m : holdfast_Seq nat)
    (p : holdfast_Seq (@prod nat (holdfast_Seq nat))) :
  holdfast_npoly_eval_norm env (holdfast_npoly_mul_term c m p) =
  Nat.mul (Nat.mul c (holdfast_npoly_mono_eval env m)) (holdfast_npoly_eval_norm env p).
Proof.
  induction p as [|[c' m'] rest IH]; cbn; [rewrite HoldFastNat.mul_0_r; reflexivity |].
  rewrite holdfast_npoly_add_term_eval, holdfast_npoly_mono_mul_eval, IH, HoldFastNat.mul_add_distr_l.
  f_equal. rewrite !HoldFastNat.mul_assoc. f_equal.
  rewrite <- !HoldFastNat.mul_assoc. rewrite (HoldFastNat.mul_comm c' (holdfast_npoly_mono_eval env m)).
  rewrite HoldFastNat.mul_assoc. reflexivity.
Qed.

Fixpoint holdfast_npoly_mul (p1 p2 : holdfast_Seq (@prod nat (holdfast_Seq nat)))
    : holdfast_Seq (@prod nat (holdfast_Seq nat)) :=
  match p1 with
  | holdfast_Seq_Empty _ => holdfast_Seq_Empty _
  | holdfast_Seq_Cons _ (@pair _ _ c m) rest =>
      holdfast_npoly_add (holdfast_npoly_mul_term c m p2) (holdfast_npoly_mul rest p2)
  end.

Lemma holdfast_npoly_mul_eval (env : holdfast_Seq nat)
    (p1 p2 : holdfast_Seq (@prod nat (holdfast_Seq nat))) :
  holdfast_npoly_eval_norm env (holdfast_npoly_mul p1 p2) =
  Nat.mul (holdfast_npoly_eval_norm env p1) (holdfast_npoly_eval_norm env p2).
Proof.
  induction p1 as [|[c m] rest IH]; cbn; [reflexivity |].
  rewrite holdfast_npoly_add_eval, holdfast_npoly_mul_term_eval, IH, HoldFastNat.mul_add_distr_r. reflexivity.
Qed.

Fixpoint holdfast_npoly_norm (e : holdfast_npoly_expr)
    : holdfast_Seq (@prod nat (holdfast_Seq nat)) :=
  match e with
  | holdfast_npe_const n => holdfast_npoly_add_term n (holdfast_Seq_Empty nat) (holdfast_Seq_Empty _)
  | holdfast_npe_var i => holdfast_Seq_Singleton _ (@pair nat (holdfast_Seq nat) 1 (holdfast_Seq_Singleton nat i))
  | holdfast_npe_add a b => holdfast_npoly_add (holdfast_npoly_norm a) (holdfast_npoly_norm b)
  | holdfast_npe_mul a b => holdfast_npoly_mul (holdfast_npoly_norm a) (holdfast_npoly_norm b)
  end.

Lemma holdfast_npoly_norm_eval (env : holdfast_Seq nat) (e : holdfast_npoly_expr) :
  holdfast_npoly_eval_norm env (holdfast_npoly_norm e) = holdfast_npoly_eval env e.
Proof.
  induction e; cbn;
    [destruct n; cbn; [reflexivity | rewrite !HoldFastNat.add_0_r, HoldFastNat.mul_1_r; reflexivity]
    | rewrite !HoldFastNat.add_0_r, ?HoldFastNat.mul_1_r; reflexivity
    | rewrite holdfast_npoly_add_eval, IHe1, IHe2; reflexivity
    | rewrite holdfast_npoly_mul_eval, IHe1, IHe2; reflexivity].
Qed.

Definition holdfast_npoly_term_eqb (t1 t2 : @prod nat (holdfast_Seq nat)) : bool :=
  holdfast_and (Nat.eqb (@fst _ _ t1) (@fst _ _ t2))
               (match holdfast_npoly_mono_cmp (@snd _ _ t1) (@snd _ _ t2) with Eq => true | _ => false end).

Definition holdfast_npoly_eqb (p1 p2 : holdfast_Seq (@prod nat (holdfast_Seq nat))) : bool :=
  holdfast_Seq_Eq _ holdfast_npoly_term_eqb p1 p2.

Lemma holdfast_npoly_eqb_eq (p1 p2 : holdfast_Seq (@prod nat (holdfast_Seq nat))) :
  holdfast_npoly_eqb p1 p2 = true -> p1 = p2.
Proof.
  revert p2. induction p1 as [|[c1 m1] xs IH]; intros [|[c2 m2] ys] H;
    unfold holdfast_npoly_eqb in H; cbn [holdfast_Seq_Eq] in H; try discriminate; [reflexivity |].
  unfold holdfast_npoly_term_eqb in H. cbn [fst snd] in H.
  pose proof (holdfast_and_left _ _ H) as Hhead.
  pose proof (holdfast_and_right _ _ H) as Htail.
  pose proof (holdfast_and_left _ _ Hhead) as Hc.
  pose proof (holdfast_and_right _ _ Hhead) as Hm.
  apply HoldFastNat.eqb_to_eq in Hc. subst c2.
  destruct (holdfast_npoly_mono_cmp m1 m2) eqn:Hcmp; try discriminate.
  apply holdfast_npoly_mono_cmp_eq in Hcmp. subst m2.
  f_equal. apply IH. exact Htail.
Qed.

Lemma holdfast_npoly_sound (env : holdfast_Seq nat) (e1 e2 : holdfast_npoly_expr) :
  holdfast_npoly_eqb (holdfast_npoly_norm e1) (holdfast_npoly_norm e2) = true ->
  holdfast_npoly_eval env e1 = holdfast_npoly_eval env e2.
Proof.
  intro H. apply holdfast_npoly_eqb_eq in H.
  rewrite <- (holdfast_npoly_norm_eval env e1), <- (holdfast_npoly_norm_eval env e2), H.
  reflexivity.
Qed.
"""

_AFFINE_PRELUDE = """
Module HoldFastAffine.
From Stdlib Require Import Lists.List ZArith.BinInt ZArith.Znat.
Local Open Scope Z_scope.

Definition form := (Z * list Z)%type.

Fixpoint unit (i : nat) : list Z :=
  match i with O => 1 :: nil | S j => 0 :: unit j end.

Fixpoint add_coefficients (xs ys : list Z) : list Z :=
  match xs, ys with
  | nil, _ => ys
  | _, nil => xs
  | x :: xt, y :: yt => (x + y) :: add_coefficients xt yt
  end.

Definition add (a b : form) : form :=
  (fst a + fst b, add_coefficients (snd a) (snd b)).

Definition scale (k : Z) (a : form) : form :=
  (k * fst a, if Z.eqb k 0 then nil else List.map (Z.mul k) (snd a)).

Definition multiply (a b : form) : option form :=
  match snd a, snd b with
  | nil, _ => Some (scale (fst a) b)
  | _, nil => Some (scale (fst b) a)
  | _, _ => None
  end.

Fixpoint normalize (e : holdfast_npoly_expr) : option form :=
  match e with
  | holdfast_npe_const n => Some (Z.of_nat n, nil)
  | holdfast_npe_var i => Some (0, unit i)
  | holdfast_npe_add a b =>
    match normalize a, normalize b with
    | Some x, Some y => Some (add x y)
    | _, _ => None
    end
  | holdfast_npe_mul a b =>
    match normalize a, normalize b with
    | Some x, Some y => multiply x y
    | _, _ => None
    end
  end.

Fixpoint dot (env : holdfast_Seq nat) (i : nat) (xs : list Z) : Z :=
  match xs with
  | nil => 0
  | x :: rest => x * Z.of_nat (holdfast_Seq_At nat 0%nat env i) + dot env (S i) rest
  end.

Definition value (env : holdfast_Seq nat) (a : form) : Z := fst a + dot env O (snd a).

Lemma dot_unit env j i : dot env j (unit i) = Z.of_nat (holdfast_Seq_At nat 0%nat env (j + i)%nat).
Proof.
  revert j. induction i as [|i IH]; intro j; cbn [dot unit].
  - now rewrite Nat.add_0_r, Z.mul_1_l, Z.add_0_r.
  - now rewrite Z.mul_0_l, Z.add_0_l, IH, Nat.add_succ_r.
Qed.

Lemma dot_add env j xs ys : dot env j (add_coefficients xs ys) = dot env j xs + dot env j ys.
Proof.
  induction xs as [|x xs IH] in j, ys |- *; destruct ys as [|y ys];
    cbn [dot add_coefficients]; try now rewrite ?Z.add_0_l, ?Z.add_0_r.
  rewrite IH, Z.mul_add_distr_r. apply Z.add_shuffle1.
Qed.

Lemma dot_scale env j k xs : dot env j (List.map (Z.mul k) xs) = k * dot env j xs.
Proof.
  induction xs as [|x xs IH] in j |- *; cbn [List.map dot].
  - now rewrite Z.mul_0_r.
  - now rewrite IH, Z.mul_add_distr_l, Z.mul_assoc.
Qed.

Lemma value_add env a b : value env (add a b) = value env a + value env b.
Proof. unfold value, add. cbn [fst snd]. rewrite dot_add. apply Z.add_shuffle1. Qed.

Lemma value_scale env k a : value env (scale k a) = k * value env a.
Proof.
  unfold value, scale. cbn [fst snd]. destruct (Z.eqb k 0) eqn:Hk.
  - apply Z.eqb_eq in Hk. subst k. cbn [dot]. now rewrite !Z.mul_0_l.
  - now rewrite dot_scale, Z.mul_add_distr_l.
Qed.

Lemma value_multiply env a b result : multiply a b = Some result ->
  value env result = value env a * value env b.
Proof.
  destruct a as [a [|x xs]], b as [b [|y ys]]; cbn [multiply fst snd];
    intro H; try discriminate; inversion H; subst result;
    rewrite value_scale; unfold value; cbn [fst snd dot];
    rewrite ?Z.add_0_r; first [reflexivity | apply Z.mul_comm].
Qed.

Lemma normalize_sound env e result : normalize e = Some result ->
  Z.of_nat (holdfast_npoly_eval env e) = value env result.
Proof.
  revert result. induction e as [n|i|a IHa b IHb|a IHa b IHb]; intros result H.
  - inversion H; subst result. unfold value. cbn [holdfast_npoly_eval fst snd dot].
    now rewrite Z.add_0_r.
  - inversion H; subst result. unfold value. cbn [holdfast_npoly_eval fst snd].
    rewrite dot_unit. cbn [Nat.add]. now rewrite Z.add_0_l.
  - cbn [normalize] in H.
    destruct (normalize a) as [x|], (normalize b) as [y|]; try discriminate.
    inversion H; subst result. cbn [holdfast_npoly_eval].
    rewrite Nat2Z.inj_add, (IHa x eq_refl), (IHb y eq_refl), value_add. reflexivity.
  - cbn [normalize] in H.
    destruct (normalize a) as [x|], (normalize b) as [y|]; try discriminate.
    cbn [holdfast_npoly_eval].
    rewrite Nat2Z.inj_mul, (IHa x eq_refl), (IHb y eq_refl), (value_multiply env x y result H).
    reflexivity.
Qed.

Fixpoint all_zero (xs : list Z) : bool :=
  match xs with
  | nil => true
  | x :: xt => andb (Z.eqb x 0) (all_zero xt)
  end.

Lemma dot_all_zero env j xs : all_zero xs = true -> dot env j xs = 0.
Proof.
  induction xs as [|x xs IH] in j |- *; cbn [all_zero dot]; intro H; [reflexivity |].
  apply Bool.andb_true_iff in H as [Hx Hxs].
  apply Z.eqb_eq in Hx. subst x. rewrite Z.mul_0_l, Z.add_0_l. exact (IH (S j) Hxs).
Qed.

Fixpoint coefficients_eqb (xs ys : list Z) : bool :=
  match xs, ys with
  | nil, ys => all_zero ys
  | xs, nil => all_zero xs
  | x :: xt, y :: yt => andb (Z.eqb x y) (coefficients_eqb xt yt)
  end.

Lemma coefficients_eqb_dot env j xs ys : coefficients_eqb xs ys = true -> dot env j xs = dot env j ys.
Proof.
  induction xs as [|x xs IH] in j, ys |- *; destruct ys as [|y ys];
    cbn [coefficients_eqb]; intro H; try reflexivity.
  - symmetry. exact (dot_all_zero env j (y :: ys) H).
  - exact (dot_all_zero env j (x :: xs) H).
  - cbn [dot]. apply Bool.andb_true_iff in H as [Hxy Hrest].
    apply Z.eqb_eq in Hxy. rewrite Hxy, (IH (S j) ys Hrest). reflexivity.
Qed.

Definition check (lhs rhs : holdfast_npoly_expr) : bool :=
  match normalize lhs, normalize rhs with
  | Some (lc, lx), Some (rc, rx) => andb (coefficients_eqb lx rx) (Z.ltb rc lc)
  | _, _ => false
  end.

Lemma contradiction env lhs rhs : check lhs rhs = true ->
  Nat.leb (holdfast_npoly_eval env lhs) (holdfast_npoly_eval env rhs) = true -> False.
Proof.
  unfold check. destruct (normalize lhs) as [[lc lx]|] eqn:Hl,
    (normalize rhs) as [[rc rx]|] eqn:Hr; try discriminate.
  intros Hcheck Hle. apply Bool.andb_true_iff in Hcheck as [Hcoeff Hlt].
  apply (coefficients_eqb_dot env O) in Hcoeff. apply Z.ltb_lt in Hlt.
  apply HoldFastNat.leb_to_le in Hle. apply Nat2Z.inj_le in Hle.
  rewrite (normalize_sound env lhs _ Hl), (normalize_sound env rhs _ Hr) in Hle.
  unfold value in Hle. cbn [fst snd] in Hle. rewrite Hcoeff in Hle.
  apply (Z.lt_irrefl rc). eapply Z.lt_le_trans; [exact Hlt |].
  exact (proj2 (Z.add_le_mono_r lc rc _) Hle).
Qed.

Definition check_div_cut (k : nat) (lhs rhs lhs' rhs' : holdfast_npoly_expr) : bool :=
  let kz := Z.of_nat k in
  match normalize lhs, normalize rhs, normalize lhs', normalize rhs' with
  | Some lf, Some rf, Some lf', Some rf' =>
    let a := add (scale kz lf') rf in
    let b := add (scale kz rf') lf in
    andb (Z.ltb 0 kz) (andb (coefficients_eqb (snd a) (snd b)) (Z.ltb (fst a - fst b) kz))
  | _, _, _, _ => false
  end.

Lemma div_cut env k lhs rhs lhs' rhs' :
  check_div_cut k lhs rhs lhs' rhs' = true ->
  Nat.leb (holdfast_npoly_eval env lhs) (holdfast_npoly_eval env rhs) = true ->
  Nat.leb (holdfast_npoly_eval env lhs') (holdfast_npoly_eval env rhs') = true.
Proof.
  unfold check_div_cut.
  destruct (normalize lhs) as [lf|] eqn:Hl,
    (normalize rhs) as [rf|] eqn:Hr,
    (normalize lhs') as [lf'|] eqn:Hl',
    (normalize rhs') as [rf'|] eqn:Hr'; try discriminate.
  intros Hcheck Hle.
  apply Bool.andb_true_iff in Hcheck as [Hk Hrest].
  apply Bool.andb_true_iff in Hrest as [Hcoeff Hlt].
  apply Z.ltb_lt in Hk. apply Z.ltb_lt in Hlt.
  apply (coefficients_eqb_dot env O) in Hcoeff.
  apply HoldFastNat.leb_to_le in Hle. apply Nat2Z.inj_le in Hle.
  rewrite (normalize_sound env lhs _ Hl), (normalize_sound env rhs _ Hr) in Hle.
  apply HoldFastNat.le_to_leb, Nat2Z.inj_le.
  rewrite (normalize_sound env lhs' _ Hl'), (normalize_sound env rhs' _ Hr').
  destruct (Z.le_gt_cases (value env lf') (value env rf')) as [Hok | Hbad]; [exact Hok |].
  exfalso.
  apply Z.le_succ_l in Hbad. rewrite <- Z.add_1_r in Hbad.
  apply (Z.mul_le_mono_nonneg_l _ _ (Z.of_nat k) (Z.lt_le_incl _ _ Hk)) in Hbad.
  rewrite Z.mul_add_distr_l, Z.mul_1_r in Hbad.
  pose proof (Z.add_le_mono _ _ _ _ Hbad Hle) as Hsum.
  rewrite <- Z.add_assoc, (Z.add_comm (Z.of_nat k) (value env lf)), Z.add_assoc in Hsum.
  rewrite <- (value_scale env (Z.of_nat k) rf'), <- (value_scale env (Z.of_nat k) lf') in Hsum.
  rewrite <- (value_add env (scale (Z.of_nat k) rf') lf),
          <- (value_add env (scale (Z.of_nat k) lf') rf) in Hsum.
  unfold value in Hsum. rewrite <- Hcoeff in Hsum.
  rewrite Z.add_shuffle0 in Hsum.
  apply (proj2 (Z.add_le_mono_r _ _ _)) in Hsum.
  rewrite Z.add_comm in Hsum.
  rewrite Z.lt_sub_lt_add_r in Hlt.
  exact (Z.lt_irrefl _ (Z.le_lt_trans _ _ _ Hsum Hlt)).
Qed.

Lemma add_le (a b c d : nat) : Nat.leb a b = true -> Nat.leb c d = true ->
  Nat.leb (Nat.add a c) (Nat.add b d) = true.
Proof. intros H1 H2. apply HoldFastNat.le_to_leb, HoldFastNat.add_le_mono;
  now apply HoldFastNat.leb_to_le.
Qed.

Lemma scale_le (k a b : nat) : Nat.leb a b = true ->
  Nat.leb (Nat.mul k a) (Nat.mul k b) = true.
Proof. intro H. apply HoldFastNat.le_to_leb, Nat.mul_le_mono_l, HoldFastNat.leb_to_le. exact H. Qed.

Lemma leb_refute (a b : nat) : (Nat.leb a b = false -> False) -> Nat.leb a b = true.
Proof. destruct (Nat.leb a b); intro H; [reflexivity | exfalso; exact (H eq_refl)]. Qed.

Lemma ltb_refute (a b : nat) : (Nat.ltb a b = false -> False) -> Nat.ltb a b = true.
Proof. destruct (Nat.ltb a b); intro H; [reflexivity | exfalso; exact (H eq_refl)]. Qed.

From Stdlib Require Import Arith.PeanoNat.
Local Open Scope nat_scope.

Lemma leb_of_ltb (a b : nat) : Nat.ltb a b = true -> Nat.leb a b = true.
Proof. intro H. apply Nat.leb_le, Nat.lt_le_incl, Nat.ltb_lt, H. Qed.

Lemma positive (d : nat) : Nat.eqb d 0 = false -> Nat.ltb 0 d = true.
Proof. destruct d; [discriminate | reflexivity]. Qed.

Lemma ne_of_ltb (a b : nat) : Nat.ltb a b = true -> holdfast_ne_nat a b = true.
Proof.
  intro H. unfold holdfast_ne_nat. destruct (Nat.eqb a b) eqn:E; [| reflexivity].
  apply Nat.eqb_eq in E. subst b. rewrite Nat.ltb_irrefl in H. discriminate.
Qed.

Lemma div_mod (n d : nat) : Nat.ltb 0 d = true -> n = d * (n / d) + n mod d.
Proof. intro H. apply Nat.div_mod. intro E. subst d. discriminate. Qed.

Lemma mod_bound (n d : nat) : Nat.ltb 0 d = true -> Nat.ltb (n mod d) d = true.
Proof. intro H. apply Nat.ltb_lt, Nat.mod_upper_bound. intro E. subst d. discriminate. Qed.

Lemma mod_balance (a b d k l : nat) :
  a + k * d = b + l * d -> a mod d = b mod d.
Proof.
  intro H. apply (f_equal (fun n => n mod d)) in H.
  now rewrite !Nat.Div0.mod_add in H.
Qed.

Lemma mod_add (a b x y d : nat) :
  a mod d = x mod d -> b mod d = y mod d -> (a + b) mod d = (x + y) mod d.
Proof.
  intros H K. rewrite (Nat.Div0.add_mod a b d), (Nat.Div0.add_mod x y d).
  now rewrite H, K.
Qed.

Lemma mod_mul (a b x y d : nat) :
  a mod d = x mod d -> b mod d = y mod d -> (a * b) mod d = (x * y) mod d.
Proof.
  intros H K. rewrite (Nat.Div0.mul_mod a b d), (Nat.Div0.mul_mod x y d).
  now rewrite H, K.
Qed.

Lemma mod_mod (a d : nat) : (a mod d) mod d = a mod d.
Proof. apply Nat.Div0.mod_mod. Qed.

Lemma mod_nested (a m d : nat) :
  m mod d = 0 mod d -> (a mod m) mod d = a mod d.
Proof.
  intro H. destruct m as [|m]; [reflexivity |].
  pose proof (Nat.div_mod a (S m) (Nat.neq_succ_0 m)) as E.
  pose proof (mod_mul (S m) (a / S m) 0 (a / S m) d H eq_refl) as K.
  pose proof (mod_add (S m * (a / S m)) (a mod S m) (0 * (a / S m)) (a mod S m) d K eq_refl) as W.
  rewrite <- E in W. symmetry. exact W.
Qed.

Lemma mod_lift (a b d : nat) : a mod d = b -> a mod d = b mod d.
Proof. intro H. subst b. symmetry. apply mod_mod. Qed.

Lemma mod_small (a d : nat) : Nat.ltb a d = true -> a mod d = a.
Proof. intro H. apply Nat.mod_small, Nat.ltb_lt, H. Qed.

Lemma div_bound (n d : nat) : Nat.ltb 0 d = true -> Nat.leb (n / d) n = true.
Proof.
  destruct d as [|d]; [discriminate |]. intro H. apply Nat.leb_le, Nat.Div0.div_le_upper_bound.
  cbn [Nat.mul]. apply Nat.le_add_r.
Qed.

Lemma sub_bound (a b : nat) : Nat.leb (a - b) a = true.
Proof. apply Nat.leb_le, Nat.le_sub_l. Qed.

Lemma sub_add (a b : nat) : Nat.leb b a = true -> (a - b) + b = a.
Proof. intro H. apply HoldFastNat.sub_add, HoldFastNat.leb_to_le, H. Qed.

Lemma sub_zero (a b : nat) : Nat.leb a b = true -> a - b = 0.
Proof. intro H. apply Nat.sub_0_le, HoldFastNat.leb_to_le, H. Qed.
End HoldFastAffine.

Lemma holdfast_nat_leb_antisym (a b : nat) :
  Nat.leb a b = true -> Nat.leb b a = true -> a = b.
Proof. intros H1 H2. apply HoldFastNat.le_antisymm; now apply HoldFastNat.leb_to_le. Qed.

Definition holdfast_affine_check := HoldFastAffine.check.
Definition holdfast_affine_add := HoldFastAffine.add_le.
Definition holdfast_affine_scale := HoldFastAffine.scale_le.
Definition holdfast_affine_contra := HoldFastAffine.contradiction.
Definition holdfast_affine_div_cut := HoldFastAffine.div_cut.
Definition holdfast_affine_leb_refute := HoldFastAffine.leb_refute.
Definition holdfast_affine_ltb_refute := HoldFastAffine.ltb_refute.
"""

_PRELUDE_TEMPLATE = _PRELUDE + _PRELUDE_NPOLY_CONT

_WORD_REPLAY_TEMPLATE = r"""
Module HoldFastWordReplay.
Import HoldFastUnsigned.
Local Open Scope Z_scope.

Definition unsigned tag (x : holdfast_int tag) := big (holdfast_int_bits tag x) 0.
Fixpoint capacity (n : nat) : Z :=
  match n with O => 1 | S k => 2 * capacity k end.

Lemma little_range : forall a, 0 <= little a < capacity (holdfast_bits_len a).
Proof.
  induction a as [|x a IH]; [cbn; lia |].
  destruct x; cbn [little digit holdfast_bits_len capacity]; lia.
Qed.
Lemma range : forall tag x, 0 <= unsigned tag x < capacity (holdfast_tag_bits tag).
Proof.
  intros tag x. pose proof (little_range (holdfast_bits_rev (holdfast_int_bits tag x))) as H.
  rewrite holdfast_bits_rev_length, holdfast_int_width in H. unfold holdfast_bits_rev in H.
  rewrite rev_value in H. exact H.
Qed.
Lemma ult_complement : forall a b, holdfast_bits_ult a b = negb (holdfast_bits_ule b a).
Proof.
  induction a as [|x a IH]; intros [|y b]; try reflexivity.
  destruct x, y; cbn [holdfast_bits_ult holdfast_bits_ule holdfast_eq_bool holdfast_not]; auto.
Qed.
Lemma bits_le : forall a b, holdfast_bits_len a = holdfast_bits_len b ->
  (holdfast_bits_ule a b = true <-> big a 0 <= big b 0).
Proof. intros a b H. rewrite unsigned_order by assumption. intuition lia. Qed.
Lemma bits_lt : forall a b, holdfast_bits_len a = holdfast_bits_len b ->
  (holdfast_bits_ult a b = true <-> big a 0 < big b 0).
Proof.
  intros a b H. rewrite ult_complement. pose proof (bits_le b a (eq_sym H)).
  destruct (holdfast_bits_ule b a); cbn; intuition (try discriminate; lia).
Qed.
Lemma le : forall tag a b, holdfast_tag_signed tag = false ->
  (holdfast_int_le tag a b = true <-> unsigned tag a <= unsigned tag b).
Proof.
  intros tag a b H. unfold holdfast_int_le, holdfast_int_key, unsigned. rewrite H.
  apply bits_le. now rewrite !holdfast_int_width.
Qed.
Lemma lt : forall tag a b, holdfast_tag_signed tag = false ->
  (holdfast_int_lt tag a b = true <-> unsigned tag a < unsigned tag b).
Proof.
  intros tag a b H. unfold holdfast_int_lt, holdfast_int_key, unsigned. rewrite H.
  apply bits_lt. now rewrite !holdfast_int_width.
Qed.

Lemma little_sum : forall a b c, holdfast_bits_len a = holdfast_bits_len b ->
  little a + little b + digit c < capacity (holdfast_bits_len a) ->
  little (holdfast_bits_add_lsb a b c) = little a + little b + digit c.
Proof.
  induction a as [|x a IH]; intros [|y b] c L H; try discriminate.
  - destruct c; cbn in *; lia.
  - injection L as L. cbn [holdfast_bits_add_lsb little holdfast_bits_len capacity] in *.
    destruct x, y, c; cbn [holdfast_xorb holdfast_or holdfast_and holdfast_not digit] in *;
      rewrite IH by (exact L || (cbn [digit]; lia)); cbn [digit]; lia.
Qed.
Lemma add_value : forall a b, holdfast_bits_len a = holdfast_bits_len b ->
  big a 0 + big b 0 < capacity (holdfast_bits_len a) ->
  big (holdfast_bits_add a b) 0 = big a 0 + big b 0.
Proof.
  intros a b L B. unfold holdfast_bits_add.
  change 0 with (little holdfast_bnil). rewrite <- !rev_value. unfold holdfast_bits_rev.
  rewrite holdfast_bits_rev_acc_rev. cbn [holdfast_bits_rev_acc]. rewrite little_sum.
  - cbn [digit]; lia.
  - change (holdfast_bits_len (holdfast_bits_rev a) = holdfast_bits_len (holdfast_bits_rev b)).
    now rewrite !holdfast_bits_rev_length.
  - rewrite !rev_value, holdfast_bits_rev_acc_length, HoldFastNat.add_0_r. cbn [little digit]; lia.
Qed.
Lemma sum : forall tag a b,
  unsigned tag a + unsigned tag b < capacity (holdfast_tag_bits tag) ->
  unsigned tag (holdfast_int_add tag a b) = unsigned tag a + unsigned tag b.
Proof.
  intros tag a b H. unfold unsigned in *. rewrite holdfast_int_add_bits.
  apply add_value; now rewrite !holdfast_int_width.
Qed.
Lemma add_ok : forall tag a b, holdfast_tag_signed tag = false ->
  unsigned tag a + unsigned tag b < capacity (holdfast_tag_bits tag) ->
  holdfast_int_chk_add tag a b = holdfast_Result_Ok _ _ (holdfast_int_add tag a b).
Proof.
  intros tag a b S H. pose proof (sum tag a b H) as E.
  unfold holdfast_int_chk_add, holdfast_bits_add_overflows. rewrite S, <- holdfast_int_add_bits.
  destruct (holdfast_bits_ult _ _) eqn:K.
  - apply bits_lt in K; [|now rewrite !holdfast_int_width].
    pose proof (range tag b). unfold unsigned in *. lia.
  - unfold holdfast_int_ok. destruct (holdfast_int_add tag a b) as [w]. cbn [holdfast_int_bits].
    unfold holdfast_mk_int. now rewrite holdfast_word_roundtrip.
Qed.
Lemma sub_ok : forall tag a b, holdfast_tag_signed tag = false -> unsigned tag b <= unsigned tag a ->
  holdfast_int_chk_sub tag a b = holdfast_Result_Ok _ _ (holdfast_int_sub tag a b).
Proof.
  intros tag a b S H. unfold holdfast_int_chk_sub, holdfast_bits_sub_overflows. rewrite S.
  destruct (holdfast_bits_ult _ _) eqn:K; [|reflexivity].
  apply bits_lt in K; [|now rewrite !holdfast_int_width]. unfold unsigned in H. lia.
Qed.

Definition half tag := capacity (Nat.pred (holdfast_tag_bits tag)).
Definition signed tag x := big (holdfast_int_key tag x) 0 - half tag.

Lemma key_length : forall tag x, holdfast_bits_len (holdfast_int_key tag x) = holdfast_tag_bits tag.
Proof.
  intros tag x. pose proof (holdfast_int_width tag x) as L.
  unfold holdfast_int_key. destruct (holdfast_tag_signed tag); [destruct (holdfast_int_bits tag x) |]; exact L.
Qed.
Lemma signed_le : forall tag a b,
  holdfast_int_le tag a b = true <-> signed tag a <= signed tag b.
Proof. intros. unfold holdfast_int_le, signed. rewrite bits_le by now rewrite !key_length. lia. Qed.
Lemma signed_lt : forall tag a b,
  holdfast_int_lt tag a b = true <-> signed tag a < signed tag b.
Proof. intros. unfold holdfast_int_lt, signed. rewrite bits_lt by now rewrite !key_length. lia. Qed.

Lemma big_prefix : forall xs p, big xs p = big xs 0 + capacity (holdfast_bits_len xs) * p.
Proof.
  induction xs as [|x xs IH]; intro p; cbn [big capacity holdfast_bits_len]; [lia |].
  rewrite (IH (2 * p + digit x)), (IH (2 * 0 + digit x)). nia.
Qed.
Lemma big_range : forall xs, 0 <= big xs 0 < capacity (holdfast_bits_len xs).
Proof.
  intro xs. pose proof (little_range (holdfast_bits_rev xs)) as R.
  rewrite holdfast_bits_rev_length in R. unfold holdfast_bits_rev in R. now rewrite rev_value in R.
Qed.
Lemma signed_parts : forall tag x, holdfast_tag_signed tag = true ->
  - half tag <= signed tag x < half tag /\
  (if holdfast_bits_head (holdfast_int_bits tag x)
   then unsigned tag x = signed tag x + 2 * half tag /\ signed tag x < 0
   else unsigned tag x = signed tag x /\ 0 <= signed tag x).
Proof.
  intros tag x S. pose proof (holdfast_int_width tag x) as W.
  unfold signed, unsigned, half, holdfast_int_key. rewrite S, <- W.
  destruct (holdfast_int_bits tag x) as [|b xs].
  - destruct tag as [|[|[|[|[|[|[|[|tag]]]]]]]]; discriminate W.
  - pose proof (big_range xs) as R. destruct b;
      cbn [holdfast_bits_head holdfast_not big digit holdfast_bits_len Nat.pred];
      rewrite !Z.mul_0_r, !Z.add_0_l; rewrite (big_prefix xs 1); lia.
Qed.
Lemma full_capacity : forall tag, capacity (holdfast_tag_bits tag) = 2 * half tag.
Proof. intro tag. unfold half. destruct tag as [|[|[|[|[|[|[|[|tag]]]]]]]]; reflexivity. Qed.

Lemma little_sum_cases : forall a b c, holdfast_bits_len a = holdfast_bits_len b ->
  let actual := little (holdfast_bits_add_lsb a b c) in
  let total := little a + little b + digit c in
  actual = total \/ actual = total - capacity (holdfast_bits_len a).
Proof.
  induction a as [|x a IH]; intros [|y b] c L; try discriminate.
  - destruct c; cbn; intuition lia.
  - injection L as L. cbn [holdfast_bits_add_lsb little capacity holdfast_bits_len].
    specialize (IH b (holdfast_or (holdfast_and x y) (holdfast_and (holdfast_xorb x y) c)) L).
    destruct x, y, c; cbn [holdfast_xorb holdfast_or holdfast_and holdfast_not digit] in *; intuition lia.
Qed.
Lemma sum_cases : forall tag a b,
  let total := unsigned tag a + unsigned tag b in
  let actual := unsigned tag (holdfast_int_add tag a b) in
  actual = total \/ actual = total - 2 * half tag.
Proof.
  intros tag a b. cbv zeta. unfold unsigned. rewrite holdfast_int_add_bits.
  unfold holdfast_bits_add. change 0 with (little holdfast_bnil). rewrite <- !rev_value.
  unfold holdfast_bits_rev. rewrite holdfast_bits_rev_acc_rev. cbn [holdfast_bits_rev_acc].
  pose proof (little_sum_cases (holdfast_bits_rev (holdfast_int_bits tag a))
    (holdfast_bits_rev (holdfast_int_bits tag b)) false ltac:(now rewrite !holdfast_bits_rev_length, !holdfast_int_width)) as H.
  cbv zeta in H. rewrite holdfast_bits_rev_length, holdfast_int_width, full_capacity in H.
  cbn [digit] in H. unfold holdfast_bits_rev in H. lia.
Qed.
Lemma signed_add_ok : forall tag a b, holdfast_tag_signed tag = true ->
  - half tag <= signed tag a + signed tag b < half tag ->
  holdfast_int_chk_add tag a b = holdfast_Result_Ok _ _ (holdfast_int_add tag a b).
Proof.
  intros tag a b S B. pose proof (sum_cases tag a b) as E. cbv zeta in E.
  pose proof (signed_parts tag a S) as A. pose proof (signed_parts tag b S) as D.
  pose proof (signed_parts tag (holdfast_int_add tag a b) S) as R.
  unfold holdfast_int_chk_add, holdfast_bits_add_overflows. rewrite S, <- holdfast_int_add_bits.
  assert (K : holdfast_and (holdfast_eq_bool (holdfast_bits_head (holdfast_int_bits tag a)) (holdfast_bits_head (holdfast_int_bits tag b)))
    (holdfast_ne_bool (holdfast_bits_head (holdfast_int_bits tag (holdfast_int_add tag a b))) (holdfast_bits_head (holdfast_int_bits tag a))) = false).
  { destruct (holdfast_bits_head (holdfast_int_bits tag a)), (holdfast_bits_head (holdfast_int_bits tag b)),
      (holdfast_bits_head (holdfast_int_bits tag (holdfast_int_add tag a b))); try reflexivity; intuition lia. }
  rewrite K. unfold holdfast_int_ok. destruct (holdfast_int_add tag a b) as [w]. cbn [holdfast_int_bits].
  unfold holdfast_mk_int. now rewrite holdfast_word_roundtrip.
Qed.
Lemma signed_sub_ok : forall tag a b, holdfast_tag_signed tag = true ->
  - half tag <= signed tag a - signed tag b < half tag ->
  holdfast_int_chk_sub tag a b = holdfast_Result_Ok _ _ (holdfast_int_sub tag a b).
Proof.
  intros tag a b S B. pose proof (sum_cases tag b (holdfast_int_sub tag a b)) as E.
  cbv zeta in E. rewrite holdfast_int_sub_add in E.
  pose proof (signed_parts tag a S) as A. pose proof (signed_parts tag b S) as D.
  pose proof (signed_parts tag (holdfast_int_sub tag a b) S) as R.
  unfold holdfast_int_chk_sub, holdfast_bits_sub_overflows. rewrite S, <- holdfast_int_sub_bits.
  assert (K : holdfast_and (holdfast_ne_bool (holdfast_bits_head (holdfast_int_bits tag a)) (holdfast_bits_head (holdfast_int_bits tag b)))
    (holdfast_ne_bool (holdfast_bits_head (holdfast_int_bits tag (holdfast_int_sub tag a b))) (holdfast_bits_head (holdfast_int_bits tag a))) = false).
  { destruct (holdfast_bits_head (holdfast_int_bits tag a)), (holdfast_bits_head (holdfast_int_bits tag b)),
      (holdfast_bits_head (holdfast_int_bits tag (holdfast_int_sub tag a b))); try reflexivity; intuition lia. }
  rewrite K. unfold holdfast_int_ok. destruct (holdfast_int_sub tag a b) as [w]. cbn [holdfast_int_bits].
  unfold holdfast_mk_int. now rewrite holdfast_word_roundtrip.
Qed.
Lemma zero_value : forall bs, big (holdfast_bits_zero_like bs) 0 = 0.
Proof.
  induction bs; [reflexivity |].
  change (big (holdfast_bits_zero_like bs) 0 = 0). exact IHbs.
Qed.
Lemma capacity_positive : forall n, 1 <= capacity n.
Proof. induction n; cbn [capacity]; lia. Qed.
Lemma capacity_add : forall n m, capacity (n + m)%nat = capacity n * capacity m.
Proof. induction n; intro m; cbn [capacity Nat.add]; [lia | rewrite IHn; lia]. Qed.
Lemma pad_length : forall n xs,
  holdfast_bits_len (holdfast_bits_pad n false xs) = (n + holdfast_bits_len xs)%nat.
Proof. induction n; intro xs; cbn [holdfast_bits_pad holdfast_bits_len Nat.add]; congruence. Qed.
Lemma pad_value : forall n xs, big (holdfast_bits_pad n false xs) 0 = big xs 0.
Proof. induction n; intro xs; [reflexivity | apply IHn]. Qed.
Lemma bits_value_inj : forall a b, holdfast_bits_len a = holdfast_bits_len b ->
  big a 0 = big b 0 -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] L V; try discriminate; [reflexivity |].
  injection L as L. cbn [big] in V.
  rewrite (big_prefix a (2 * 0 + digit x)), (big_prefix b (2 * 0 + digit y)), L in V.
  pose proof (big_range a) as A. rewrite L in A. pose proof (big_range b) as B.
  destruct x, y; cbn [digit] in V; try (exfalso; lia).
  all: f_equal; apply IH; [exact L | lia].
Qed.
Lemma snoc_length : forall xs b,
  holdfast_bits_len (holdfast_bits_snoc xs b) = S (holdfast_bits_len xs).
Proof. induction xs as [|x xs IH]; intro b; cbn [holdfast_bits_snoc holdfast_bits_len]; congruence. Qed.
Lemma big_snoc : forall xs b p, big (holdfast_bits_snoc xs b) p = 2 * big xs p + digit b.
Proof. induction xs as [|x xs IH]; intros; cbn [holdfast_bits_snoc big]; [reflexivity | apply IH]. Qed.
Lemma shl_length : forall xs, holdfast_bits_len (holdfast_bits_shl1 xs) = holdfast_bits_len xs.
Proof. destruct xs; cbn [holdfast_bits_shl1 holdfast_bits_len]; auto using snoc_length. Qed.
Lemma shl_value : forall xs, 2 * big xs 0 < capacity (holdfast_bits_len xs) ->
  big (holdfast_bits_shl1 xs) 0 = 2 * big xs 0.
Proof.
  intros [|x xs] H; [reflexivity |]. cbn [holdfast_bits_shl1 holdfast_bits_len big capacity] in *.
  rewrite big_snoc. rewrite (big_prefix xs (2 * 0 + digit x)) in H |- *.
  pose proof (big_range xs). destruct x; cbn [digit] in *; lia.
Qed.
Lemma add_length : forall a b, holdfast_bits_len a = holdfast_bits_len b ->
  holdfast_bits_len (holdfast_bits_add a b) = holdfast_bits_len a.
Proof.
  intros a b L. unfold holdfast_bits_add.
  rewrite holdfast_bits_rev_length, holdfast_bits_add_lsb_length; now rewrite !holdfast_bits_rev_length.
Qed.
Lemma zero_length : forall xs, holdfast_bits_len (holdfast_bits_zero_like xs) = holdfast_bits_len xs.
Proof. unfold holdfast_bits_zero_like. induction xs; cbn [holdfast_bits_fill holdfast_bits_len]; congruence. Qed.
Lemma mul_acc_length : forall b a acc, holdfast_bits_len acc = holdfast_bits_len a ->
  holdfast_bits_len (holdfast_bits_mul_acc b a acc) = holdfast_bits_len a.
Proof.
  induction b as [|x b IH]; intros a acc L; cbn [holdfast_bits_mul_acc]; [exact L |].
  apply IH. destruct x; [rewrite add_length |]; now rewrite shl_length.
Qed.
Lemma mul_length : forall a b, holdfast_bits_len (holdfast_bits_mul a b) = holdfast_bits_len a.
Proof. intros; apply mul_acc_length, zero_length. Qed.
Lemma mul_acc_value : forall b a acc, holdfast_bits_len acc = holdfast_bits_len a ->
  big b 0 * big a 0 + capacity (holdfast_bits_len b) * big acc 0 < capacity (holdfast_bits_len a) ->
  big (holdfast_bits_mul_acc b a acc) 0 =
    big b 0 * big a 0 + capacity (holdfast_bits_len b) * big acc 0.
Proof.
  induction b as [|x b IH]; intros a acc L B; cbn [holdfast_bits_mul_acc big holdfast_bits_len capacity] in *.
  - lia.
  - rewrite (big_prefix b (2 * 0 + digit x)) in B |- *.
    pose proof (big_range a) as A. pose proof (big_range b) as R.
    pose proof (big_range acc) as C. pose proof (capacity_positive (holdfast_bits_len b)) as P.
    assert (S : 2 * big acc 0 < capacity (holdfast_bits_len acc)) by (rewrite L; destruct x; cbn [digit] in *; nia).
    pose proof (shl_value _ S) as E. pose proof (shl_length acc) as LS.
    destruct x; cbn [digit] in *.
    + assert (L' : holdfast_bits_len (holdfast_bits_shl1 acc) = holdfast_bits_len a) by congruence.
      assert (V : big (holdfast_bits_add (holdfast_bits_shl1 acc) a) 0 = 2 * big acc 0 + big a 0).
      { rewrite add_value, E; [reflexivity | exact L' | rewrite L', E; nia]. }
      rewrite IH, V; [nia | now rewrite add_length by exact L' | rewrite V; nia].
    + rewrite IH, E; [nia | congruence | rewrite E; nia].
Qed.
Lemma mul_value : forall a b,
  big a 0 * big b 0 < capacity (holdfast_bits_len a) ->
  big (holdfast_bits_mul a b) 0 = big a 0 * big b 0.
Proof.
  intros a b B. unfold holdfast_bits_mul. rewrite mul_acc_value by (apply zero_length || (rewrite zero_value; nia)).
  rewrite zero_value. nia.
Qed.
Lemma mul_ok : forall tag a b, holdfast_tag_signed tag = false ->
  unsigned tag a * unsigned tag b < capacity (holdfast_tag_bits tag) ->
  holdfast_int_chk_mul tag a b = holdfast_Result_Ok _ _ (holdfast_int_mul tag a b).
Proof.
  intros tag a b S H. unfold unsigned in H. rewrite <- (holdfast_int_width tag a) in H.
  unfold holdfast_int_chk_mul, holdfast_bits_mul_overflows, holdfast_bits_extend. rewrite S. cbn [holdfast_and].
  assert (E : forall x y, big x 0 * big y 0 < capacity (holdfast_bits_len x) ->
    holdfast_bits_pad (holdfast_bits_len (holdfast_bits_mul x y)) false (holdfast_bits_mul x y) =
    holdfast_bits_mul (holdfast_bits_pad (holdfast_bits_len x) false x)
                      (holdfast_bits_pad (holdfast_bits_len y) false y)).
  { intros x y B. apply bits_value_inj.
    - rewrite (mul_length (holdfast_bits_pad (holdfast_bits_len x) false x)), !pad_length.
      now rewrite (mul_length x y).
    - rewrite pad_value, (mul_value x y B), mul_value, !pad_value; [reflexivity |].
      rewrite !pad_value, pad_length, capacity_add. pose proof (capacity_positive (holdfast_bits_len x)). nia. }
  now rewrite E, holdfast_bits_eqb_refl by exact H.
Qed.
Lemma take_length : forall n xs,
  holdfast_bits_len (holdfast_bits_take_lsb n false xs) = n.
Proof. induction n; intros [|x xs]; cbn [holdfast_bits_take_lsb holdfast_bits_len]; auto. Qed.
Lemma take_value : forall n xs, (holdfast_bits_len xs <= n)%nat ->
  little (holdfast_bits_take_lsb n false xs) = little xs.
Proof.
  induction n; intros [|x xs] L; cbn [holdfast_bits_len holdfast_bits_take_lsb little] in *; try reflexivity.
  - lia.
  - rewrite (IHn holdfast_bnil) by (cbn; lia). reflexivity.
  - rewrite (IHn xs) by lia. reflexivity.
Qed.
Lemma unsigned_from : forall src dst x, holdfast_tag_signed src = false ->
  (holdfast_tag_bits src <= holdfast_tag_bits dst)%nat ->
  unsigned dst (holdfast_int_from src dst x) = unsigned src x.
Proof.
  intros src dst x S W. unfold unsigned, holdfast_int_from, holdfast_int_negative.
  rewrite S. cbn [holdfast_and holdfast_mk_int holdfast_int_bits].
  rewrite holdfast_bits_word_exact by (unfold holdfast_bits_resize; now rewrite holdfast_bits_rev_length, take_length).
  unfold holdfast_bits_resize, holdfast_bits_rev.
  change 0 with (little holdfast_bnil). rewrite <- !rev_value, holdfast_bits_rev_acc_rev.
  apply take_value. change (holdfast_bits_len (holdfast_bits_rev (holdfast_int_bits src x)) <= holdfast_tag_bits dst)%nat.
  now rewrite holdfast_bits_rev_length, holdfast_int_width.
Qed.
Lemma nonzero : forall tag x, unsigned tag x <> 0 ->
  holdfast_bits_is_zero (holdfast_int_bits tag x) = false.
Proof.
  intros tag x H. unfold holdfast_bits_is_zero.
  destruct (holdfast_bits_eqb _ _) eqn:E; [|reflexivity].
  apply holdfast_bits_eqb_true in E. exfalso. apply H. unfold unsigned.
  rewrite E at 1. apply zero_value.
Qed.
Lemma rem_ok : forall tag a b, unsigned tag b <> 0 ->
  holdfast_int_chk_rem tag a b = holdfast_Result_Ok _ _ (holdfast_int_rem tag a b).
Proof. intros tag a b H. unfold holdfast_int_chk_rem. now rewrite nonzero. Qed.
Lemma div_ok : forall tag a b, holdfast_tag_signed tag = false -> unsigned tag b <> 0 ->
  holdfast_int_chk_div tag a b = holdfast_Result_Ok _ _ (holdfast_int_div tag a b).
Proof. intros tag a b S H. unfold holdfast_int_chk_div. now rewrite nonzero, S. Qed.
Lemma fill_value : forall xs bit p, big (holdfast_bits_fill xs bit) p =
  capacity (holdfast_bits_len xs) * p + (if bit then capacity (holdfast_bits_len xs) - 1 else 0).
Proof.
  induction xs as [|x xs IH]; intros bit p;
    cbn [holdfast_bits_fill holdfast_bits_len big capacity]; [destruct bit; lia |].
  rewrite IH. destruct bit; cbn [digit]; nia.
Qed.
Lemma min_value : forall xs, holdfast_bits_len xs <> O ->
  big (holdfast_bits_min true xs) 0 = capacity (Nat.pred (holdfast_bits_len xs)).
Proof.
  intros [|x xs] H; [contradiction |]. unfold holdfast_bits_min, holdfast_bits_zero_like.
  cbn [holdfast_bits_tail holdfast_bits_len big Nat.pred]. rewrite fill_value. cbn [digit]; nia.
Qed.
Lemma signed_min_excluded : forall tag x,
  unsigned tag x <> capacity (Nat.pred (holdfast_tag_bits tag)) ->
  holdfast_bits_eqb (holdfast_int_bits tag x) (holdfast_bits_min true (holdfast_int_bits tag x)) = false.
Proof.
  intros tag x H. destruct (holdfast_bits_eqb _ _) eqn:E; [|reflexivity].
  apply holdfast_bits_eqb_true in E. exfalso. apply H. unfold unsigned.
  rewrite E at 1. rewrite min_value, holdfast_int_width; [reflexivity |].
  rewrite holdfast_int_width. destruct tag as [|[|[|[|[|[|[|[|tag]]]]]]]]; discriminate.
Qed.
Lemma signed_div_ok : forall tag a b, holdfast_tag_signed tag = true -> unsigned tag b <> 0 ->
  (unsigned tag a <> capacity (Nat.pred (holdfast_tag_bits tag)) \/ unsigned tag b <> capacity (holdfast_tag_bits tag) - 1) ->
  holdfast_int_chk_div tag a b = holdfast_Result_Ok _ _ (holdfast_int_div tag a b).
Proof.
  intros tag a b S N [A|B]; unfold holdfast_int_chk_div; rewrite nonzero by exact N; rewrite S.
  - now rewrite signed_min_excluded.
  - destruct (holdfast_bits_eqb _ (holdfast_bits_fill _ true)) eqn:E.
    + apply holdfast_bits_eqb_true in E. exfalso. apply B. unfold unsigned.
      rewrite E at 1. rewrite fill_value, holdfast_int_width. lia.
    + destruct (holdfast_bits_eqb (holdfast_int_bits tag a) (holdfast_bits_min true (holdfast_int_bits tag a))); reflexivity.
Qed.
Lemma signed_neg_ok : forall tag a, holdfast_tag_signed tag = true ->
  unsigned tag a <> capacity (Nat.pred (holdfast_tag_bits tag)) ->
  holdfast_int_chk_neg tag a = holdfast_Result_Ok _ _ (holdfast_int_neg tag a).
Proof. intros tag a S H. unfold holdfast_int_chk_neg. now rewrite S, signed_min_excluded. Qed.
Lemma ne : forall tag a b, holdfast_int_ne tag a b = true -> unsigned tag a <> unsigned tag b.
Proof.
  intros tag a b H E. unfold holdfast_int_ne, holdfast_int_eq in H.
  pose proof (holdfast_int_width tag a) as A. pose proof (holdfast_int_width tag b) as B.
  assert (L : holdfast_bits_len (holdfast_int_bits tag a) = holdfast_bits_len (holdfast_int_bits tag b)) by congruence.
  assert (K : forall x y, holdfast_bits_ule x y = true -> holdfast_bits_ule y x = true -> holdfast_bits_eqb x y = true).
  { induction x as [|p x IH]; intros [|q y] P Q; try discriminate; try reflexivity.
    destruct p, q; cbn in *; intuition. }
  rewrite K in H; [discriminate | apply bits_le | apply bits_le]; try congruence;
    unfold unsigned in E; lia.
Qed.
Lemma eqv : forall tag a b, holdfast_int_eq tag a b = true -> unsigned tag a = unsigned tag b.
Proof. intros tag a b H. apply holdfast_int_eq_true in H. now subst. Qed.
Lemma signed_eqv : forall tag a b, holdfast_int_eq tag a b = true -> signed tag a = signed tag b.
Proof. intros tag a b H. apply holdfast_int_eq_true in H. now subst. Qed.
Lemma signed_ne : forall tag a b, holdfast_tag_signed tag = true ->
  holdfast_int_ne tag a b = true -> signed tag a <> signed tag b.
Proof.
  intros tag a b S H E. apply (ne tag a b H).
  pose proof (signed_parts tag a S). pose proof (signed_parts tag b S).
  destruct (holdfast_bits_head (holdfast_int_bits tag a)), (holdfast_bits_head (holdfast_int_bits tag b)); intuition lia.
Qed.
Lemma shift_amount : forall tag c,
  unsigned 4 c < big (holdfast_nat_to_bits @USIZE_BITS@ (holdfast_tag_bits tag)) 0 ->
  exists k, holdfast_shift_amount tag c = Some k.
Proof.
  intros tag c H. unfold holdfast_shift_amount. rewrite holdfast_int_width.
  assert (L : forall width n, holdfast_bits_len (holdfast_nat_to_bits width n) = width).
  { intros width n. unfold holdfast_nat_to_bits. rewrite holdfast_bits_rev_length. revert n.
    induction width; intros; cbn [holdfast_nat_to_bits_lsb holdfast_bits_len]; auto. }
  rewrite (proj2 (bits_lt _ _ ltac:(rewrite holdfast_int_width, L; reflexivity)) H). eexists; reflexivity.
Qed.
Lemma shr_ok : forall tag a c,
  unsigned 4 c < big (holdfast_nat_to_bits @USIZE_BITS@ (holdfast_tag_bits tag)) 0 ->
  holdfast_int_chk_shr tag a c = holdfast_Result_Ok _ _ (holdfast_int_shr tag a c).
Proof. intros tag a c H. destruct (shift_amount tag c H) as [k E]. unfold holdfast_int_chk_shr. now rewrite E. Qed.
Lemma wrap_shl_ok : forall tag a c,
  unsigned 4 c < big (holdfast_nat_to_bits @USIZE_BITS@ (holdfast_tag_bits tag)) 0 ->
  holdfast_checked_wrap_shl tag a c = holdfast_Result_Ok _ _ (holdfast_int_wrap_shl tag a c).
Proof. intros tag a c H. destruct (shift_amount tag c H) as [k E]. unfold holdfast_checked_wrap_shl. now rewrite E. Qed.
End HoldFastWordReplay.
"""


@cache
def _preludes_for(usize_bits: int) -> tuple[str, str]:
    width = str(usize_bits)
    return (_PRELUDE_TEMPLATE.replace("@USIZE_BITS@", width),
            _WORD_REPLAY_TEMPLATE.replace("@USIZE_BITS@", width))


_PRELUDE, _WORD_REPLAY_PRELUDE = _preludes_for(_DEFAULT_SPECS["usize"].bits)

_MIDPOINT_PRELUDE = r"""
From Stdlib Require Import ZArith.
Module HoldFastMidpoint.
Import HoldFastUnsigned HoldFastWordReplay.
Local Open Scope Z_scope.

Lemma subtract a b :
  holdfast_bits_len a = holdfast_bits_len b -> big b 0 <= big a 0 ->
  holdfast_bits_len (holdfast_bits_sub a b) = holdfast_bits_len a /\
  big (holdfast_bits_sub a b) 0 = big a 0 - big b 0.
Proof.
  intros L Bound. unfold holdfast_bits_sub. split.
  - rewrite holdfast_bits_rev_length, holdfast_bits_sub_lsb_length; now rewrite !holdfast_bits_rev_length.
  - change 0 with (little holdfast_bnil) in Bound |- *. rewrite <- !rev_value in Bound |- *.
    unfold holdfast_bits_rev. rewrite holdfast_bits_rev_acc_rev. cbn [holdfast_bits_rev_acc].
    set (u := holdfast_bits_rev_acc a holdfast_bnil) in *.
    set (v := holdfast_bits_rev_acc b holdfast_bnil) in *.
    assert (E : holdfast_bits_len u = holdfast_bits_len v).
    { unfold u, v. now rewrite !holdfast_bits_rev_acc_length, L. }
    pose proof (little_sum_cases v (holdfast_bits_sub_lsb u v false) false
      ltac:(now rewrite holdfast_bits_sub_lsb_length)) as H.
    cbv zeta in H. rewrite holdfast_bits_sub_add_lsb in H by assumption.
    pose proof (little_range (holdfast_bits_sub_lsb u v false)) as R.
    rewrite holdfast_bits_sub_lsb_length, E in R by assumption. cbn [digit] in H. rewrite <- (rev_value b holdfast_bnil). fold v. lia.
Qed.

(* The live remainder fits in the low k bits of the k+1 bit register. *)
Lemma bring_down k r x :
  holdfast_bits_len r = S k -> big r 0 < capacity k ->
  holdfast_bits_len (holdfast_bits_snoc (holdfast_bits_tail r) x) = S k /\
  big (holdfast_bits_snoc (holdfast_bits_tail r) x) 0 = 2 * big r 0 + digit x.
Proof.
  destruct r as [|h t]; [discriminate |]. intros L B. injection L as L. subst k.
  cbn [holdfast_bits_tail big] in *. rewrite snoc_length, big_snoc.
  rewrite (big_prefix t (2 * 0 + digit h)) in B |- *.
  pose proof (big_range t). destruct h; cbn [digit] in *; intuition lia.
Qed.

Lemma divide_bits k d :
  holdfast_bits_len d = S k -> 0 < big d 0 < capacity k ->
  forall n r q, holdfast_bits_len r = S k -> 0 <= big r 0 < big d 0 ->
  let qr := holdfast_bits_divmod_acc n d r q in
  holdfast_bits_len (fst qr) = (holdfast_bits_len n + holdfast_bits_len q)%nat /\
  big n (big d 0 * little q + big r 0) = big d 0 * big (fst qr) 0 + big (snd qr) 0 /\
  0 <= big (snd qr) 0 < big d 0.
Proof.
  intros L D n. induction n as [|x n IH]; intros r q R B; cbv zeta.
  - cbn [holdfast_bits_divmod_acc fst snd big holdfast_bits_len Nat.add].
    rewrite holdfast_bits_rev_length. assert (E : big (holdfast_bits_rev q) 0 = little q).
    { change 0 with (little holdfast_bnil). rewrite <- rev_value.
      change (little (holdfast_bits_rev (holdfast_bits_rev q)) = little q).
      now rewrite holdfast_bits_rev_rev. }
    rewrite E. auto.
  - destruct (bring_down k r x R ltac:(lia)) as [T V].
    cbn [holdfast_bits_divmod_acc holdfast_bits_len big].
    set (t := holdfast_bits_snoc (holdfast_bits_tail r) x) in *.
    assert (X : 0 <= digit x <= 1) by (destruct x; cbn [digit]; lia).
    pose proof (bits_le d t ltac:(congruence)) as Compare.
    destruct (holdfast_bits_ule d t) eqn:C.
    + destruct (subtract t d ltac:(congruence) ltac:(intuition lia)) as [Len Diff].
      specialize (IH (holdfast_bits_sub t d) (holdfast_bcons true q) ltac:(congruence) ltac:(lia)).
      cbv zeta in IH. cbn [holdfast_bits_len little digit] in IH.
      rewrite Nat.add_succ_r in IH. rewrite Nat.add_succ_l.
      replace (2 * (big d 0 * little q + big r 0) + digit x)
        with (big d 0 * (1 + 2 * little q) + big (holdfast_bits_sub t d) 0) by nia. exact IH.
    + assert (lt : big t 0 < big d 0) by (intuition (try discriminate; lia)).
      specialize (IH t (holdfast_bcons false q) T ltac:(lia)).
      cbv zeta in IH. cbn [holdfast_bits_len little digit] in IH.
      rewrite Nat.add_succ_r in IH. rewrite Nat.add_succ_l.
      replace (2 * (big d 0 * little q + big r 0) + digit x)
        with (big d 0 * (0 + 2 * little q) + big t 0) by nia. exact IH.
Qed.

Lemma divide tag a b :
  holdfast_tag_signed tag = false -> 0 < unsigned tag b ->
  unsigned tag (holdfast_int_div tag a b) = unsigned tag a / unsigned tag b.
Proof.
  intros S B. pose proof (range tag b) as Bound.
  unfold holdfast_int_div. rewrite nonzero by lia.
  unfold holdfast_int_magnitude, holdfast_int_negative. rewrite S.
  cbn [holdfast_and holdfast_xorb holdfast_not].
  unfold unsigned in *. set (u := holdfast_int_bits tag a). set (v := holdfast_int_bits tag b) in *.
  assert (U : holdfast_bits_len u = holdfast_tag_bits tag) by apply holdfast_int_width.
  assert (V : holdfast_bits_len v = holdfast_tag_bits tag) by apply holdfast_int_width.
  pose proof (divide_bits (holdfast_tag_bits tag) (holdfast_bcons false v)
    ltac:(cbn [holdfast_bits_len]; congruence)
    ltac:(change (0 < big v 0 < capacity (holdfast_tag_bits tag)); lia)
    u (holdfast_bcons false (holdfast_bits_zero_like u)) holdfast_bnil
    ltac:(cbn [holdfast_bits_len]; now rewrite zero_length, U)
    ltac:(change (0 <= big (holdfast_bits_zero_like u) 0 < big v 0); rewrite zero_value; lia)) as H.
  cbv zeta in H. set (qr := holdfast_bits_divmod_acc _ _ _ _) in H.
  change (big (holdfast_word_bits (holdfast_bits_word (holdfast_tag_bits tag) (fst qr))) 0 =
    big u 0 / big v 0).
  destruct H as [W [Eq Rem]]. cbn [holdfast_bits_len] in W.
  rewrite Nat.add_0_r, U in W. rewrite holdfast_bits_word_exact by exact W.
  change (big u (big v 0 * 0 + big (holdfast_bits_zero_like u) 0) =
    big v 0 * big (fst qr) 0 + big (snd qr) 0) in Eq.
  rewrite zero_value, Z.mul_0_r in Eq. apply Z.div_unique with (r := big (snd qr) 0).
  - left. exact Rem.
  - exact Eq.
Qed.

Definition middle lo hi := holdfast_int_add 4 lo
  (holdfast_int_div 4 (holdfast_int_sub 4 hi lo) (holdfast_nat_to_usize 2)).

Lemma midpoint lo hi : holdfast_int_lt 4 lo hi = true ->
  let half := holdfast_int_div 4 (holdfast_int_sub 4 hi lo) (holdfast_nat_to_usize 2) in
  holdfast_int_chk_add 4 lo half = holdfast_Result_Ok _ _ (middle lo hi) /\
  unsigned 4 (middle lo hi) = unsigned 4 lo + (unsigned 4 hi - unsigned 4 lo) / 2 /\
  unsigned 4 lo <= unsigned 4 (middle lo hi) < unsigned 4 hi /\
  holdfast_int_chk_add 4 (middle lo hi) (holdfast_nat_to_usize 1) =
    holdfast_Result_Ok _ _ (holdfast_int_add 4 (middle lo hi) (holdfast_nat_to_usize 1)).
Proof.
  intros G. apply (proj1 (lt 4 lo hi eq_refl)) in G.
  assert (Diff : unsigned 4 (holdfast_int_sub 4 hi lo) = unsigned 4 hi - unsigned 4 lo).
  { unfold unsigned in *. rewrite holdfast_int_sub_bits.
    apply (proj2 (subtract (holdfast_int_bits 4 hi) (holdfast_int_bits 4 lo)
      ltac:(now rewrite !holdfast_int_width) ltac:(lia))). }
  assert (Two : unsigned 4 (holdfast_nat_to_usize 2) = 2) by reflexivity.
  pose proof (divide 4 (holdfast_int_sub 4 hi lo) (holdfast_nat_to_usize 2) eq_refl ltac:(lia)) as Q.
  rewrite Diff, Two in Q. pose proof (range 4 hi).
  pose proof (Z.div_mod (unsigned 4 hi - unsigned 4 lo) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (unsigned 4 hi - unsigned 4 lo) 2 ltac:(lia)).
  cbv zeta. unfold middle. split; [apply add_ok; [reflexivity | lia] |].
  rewrite sum by lia. split; [lia |]. split; [lia |].
  apply add_ok; [reflexivity |]. rewrite sum by lia.
  change (unsigned 4 (holdfast_nat_to_usize 1)) with 1. lia.
Qed.
End HoldFastMidpoint.
"""
