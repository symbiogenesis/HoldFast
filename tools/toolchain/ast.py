# SPDX-License-Identifier: Apache-2.0
"""Decode located pure syntax, checking protocol and source binding.
Lexer correctness and grammar correspondence need separate evidence.
"""

# Bootstrap needs the syntax types before the version check. Only decoding hashes source.
__lazy_modules__ = ("toolchain.hashing",)

import bisect
import re
from collections.abc import Callable
from dataclasses import dataclass, fields, is_dataclass
from enum import StrEnum
from functools import cache, cached_property
from typing import Literal, cast

from toolchain.hashing import sha256_bytes

MAX_SOURCE_BYTES = 65_536
MAX_EXPRESSION_DEPTH = 64
MAX_BLOCK_DEPTH = 64
MAX_LITERAL_DIGITS = 256
MAX_SYNTAX_DEPTH = 256

type ValueType = Literal["Nat", "bool"]

IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
DECIMAL = re.compile(r"[0-9](?:_?[0-9])*")
KEYWORDS = frozenset({"module", "public", "return", "let", "const", "if", "else", "Nat", "bool",
                      "true", "false"})
UNSUPPORTED = frozenset({"fn", "Bool", "async", "await", "effect", "effects", "handler",
                        "handle", "resume", "dispose", "mut", "var", "unsafe", "borrow",
                        "requires", "ensures", "restores", "ghost", "tracked", "grade",
                        "proof", "owned", "move", "ref", "in", "out", "captures", "scope",
                        "spawn", "commit", "on", "cancel", "region", "view", "union", "foreach"})
_RESERVED = KEYWORDS | UNSUPPORTED

_EXPRESSION_FIELDS = {
    "nat": {"value"},
    "bool": {"value"},
    "name": {"name"},
    "call": {"callee", "arguments"},
    "binary": {"operator", "left", "right"},
    "unary": {"operator", "value"},
    "group": {"value"},
}
_QUALIFIED_CALL_FIELDS = _EXPRESSION_FIELDS["call"] | {"qualifier"}
_WHITESPACE_RUN = re.compile(rb"[ \t\r\n]+")
_LINE_COMMENT_END = re.compile(rb"[\r\n]")
_BLOCK_COMMENT_DELIMITER = re.compile(rb"/\*|\*/")


def unsupported_message(spelling: str) -> str:
    """Explain why the pure prototype rejects a wider-surface keyword."""
    mode = {"in": "a shared read loan", "ref": "an initialized exclusive loan",
            "out": "an exclusive initialization loan", "owned": "consuming ownership",
            "move": "an explicit ownership transfer"}.get(spelling)
    if spelling == "var":
        return ("'var' declares a mutable binding and requires the wider HoldFast surface. "
                "Use 'let' for an immutable local in the pure prototype")
    if mode is None:
        return f"'{spelling}' is outside the pure prototype"
    return (f"'{spelling}' requests {mode}; the pure Nat/bool prototype cannot check "
            "ownership, borrowing or resource lifetimes")


def trivia_end(source: bytes, offset: int, *, block_comments: bool = False,
               comment: Callable[[int, int], None] | None = None) -> int:
    """Skip complete lexer trivia; never let a source span end inside a comment."""
    length = len(source)
    if not 0 <= offset <= length:
        return -1
    while offset < length:
        if source[offset] in b" \t\r\n":
            offset += 1
            if offset < length and source[offset] in b" \t\r\n":
                offset = cast("re.Match[bytes]", _WHITESPACE_RUN.match(source, offset)).end()
        elif source.startswith(b"//", offset):
            start = offset
            end = _LINE_COMMENT_END.search(source, offset + 2)
            offset = end.start() if end is not None else length
            if comment:
                comment(start, offset)
        elif block_comments and source.startswith(b"/*", offset):
            start = offset
            level = 1
            offset += 2
            while level:
                delimiter = _BLOCK_COMMENT_DELIMITER.search(source, offset)
                if delimiter is None:
                    return -1
                offset = delimiter.end()
                if delimiter.group() == b"/*":
                    level += 1
                    if level > MAX_SYNTAX_DEPTH:
                        return -1
                else:
                    level -= 1
            if comment:
                comment(start, offset)
        else:
            break
    return offset


class DiagnosticRule(StrEnum):
    """Stable checker rule identities for source rejection cases."""

    BOOLEAN_PRECONDITION = "contract.boolean-precondition"
    RECEIVER_RESERVATION = "loan.receiver-reservation"
    SPAN_ARGUMENT_DISJOINTNESS = "loan.span-argument-disjointness"
    PROOF_JUSTIFICATION = "proof.justification"
    NAT_SUBTRACTION_BOUND = "refinement.nat-subtraction-bound"
    NONZERO_DIVISOR = "refinement.nonzero-divisor"
    FNONCE_REUSE = "resource.fnonce-reuse"


@dataclass(frozen=True)
class FactLoss:
    """Diagnostic evidence for one rejected use of an earlier value."""

    established: tuple[int, int]
    invalidated: tuple[int, int]
    use: tuple[int, int]
    fact: str
    change: str

    def locations(self) -> tuple[tuple[tuple[int, int], str], ...]:
        return ((self.established, self.fact), (self.invalidated, self.change))


class HoldFastError(Exception):
    """One bounded diagnostic; callers supply the source file's display name."""

    def __init__(self, kind: str, line: int, column: int, message: str, *,
                 rule: DiagnosticRule | None = None) -> None:
        super().__init__(message)
        self.kind = kind
        self.line = line
        self.column = column
        self.message = message
        self.rule = rule
        self.source_module: str | None = None
        self.source_span: tuple[int, int] | None = None
        self.trace: tuple[str, ...] = ()
        self.source_bytes: bytes | None = None
        self.unknown_obligation = False
        self.budget_exhausted = kind == "limit"
        self.related_spans: tuple[tuple[int, int], ...] = ()
        self.fact_loss: FactLoss | None = None

    def explain_fact_loss(self, evidence: FactLoss, sites: SourceSites) -> None:
        """Attach only complete, distinct sites in the checked source."""
        spans = evidence.established, evidence.invalidated, evidence.use
        if len(set(spans)) < 3 or any(not 0 <= start < end <= len(sites.source) for start, end in spans):
            return
        self.fact_loss = evidence
        self.source_bytes = sites.source
        self.related_spans = spans
        for (start, _), description in evidence.locations():
            site = sites.at(start)
            self.message += f". {description} at line {site.line}, column {site.column}"
        self.args = (self.message,)


@dataclass(frozen=True)
class Site:
    line: int
    column: int


@dataclass(frozen=True)
class Name:
    text: str
    site: Site


@dataclass(frozen=True)
class Expression:
    kind: str
    value: str | bool
    site: Site
    children: tuple[Expression, ...] = ()
    depth: int = 1
    nesting: int = 1
    labels: tuple[Name | None, ...] = ()


def expression(kind: str, value: str | bool, site: Site,
               children: tuple[Expression, ...] = (), *, labels: tuple[Name | None, ...] = ()) -> Expression:
    depth = max((child.depth for child in children), default=0) + (kind != "group")
    if depth > MAX_EXPRESSION_DEPTH:
        raise HoldFastError("limit", site.line, site.column,
                        f"expression exceeds depth {MAX_EXPRESSION_DEPTH}")
    nesting = max((child.nesting for child in children), default=1)
    if kind in {"group", "unary"} or (kind == "call" and children):
        nesting += 1
    if nesting > MAX_EXPRESSION_DEPTH:
        raise HoldFastError("limit", site.line, site.column,
                        f"expression nesting exceeds {MAX_EXPRESSION_DEPTH}")
    return Expression(kind, value, site, children, depth, nesting, labels)


@dataclass(frozen=True)
class Binding:
    name: Name
    value: Expression
    site: Site
    annotation: ValueType | None = None
    explicit_binding: bool = True


@dataclass(frozen=True)
class Reassignment:
    name: Name
    value: Expression
    site: Site


@dataclass(frozen=True)
class Constant:
    name: Name
    value_type: ValueType
    value: Expression
    site: Site


@dataclass(frozen=True)
class Return:
    value: Expression
    site: Site


@dataclass(frozen=True)
class Conditional:
    condition: Expression
    then_branch: Block
    else_branch: Block
    site: Site


@dataclass(frozen=True)
class Block:
    bindings: tuple[Binding | Reassignment | Constant, ...]
    terminal: Return | Conditional
    site: Site


@dataclass(frozen=True)
class Function:
    name: Name
    result: ValueType
    parameters: tuple[tuple[Name, ValueType], ...]
    body: Block
    is_const: bool = False
    const_parameters: frozenset[str] = frozenset()
    site: Site = Site(1, 1)


@dataclass(frozen=True)
class Module:
    name: Name
    declarations: tuple[Function | Constant, ...]


@cache
def _syntax_fields(node: type[object], locate: bool) -> tuple[str, ...]:
    if not is_dataclass(node):
        return ()
    return tuple(field.name for field in fields(node) if locate or field.name != "site")


def match_syntax(old: Module | Function | Constant, current: Module | Function | Constant, *,
                 locate: bool = False) -> dict[Site, Site] | None:
    """Compare decoded syntax modulo locations. Optionally map old sites to current ones.

    An empty mapping means no relocation is needed. A mismatch or an ambiguous
    relocation returns None. Token and comment checks belong to the formatter.
    """
    if old == current:
        return {}
    sites: dict[Site, Site] = {}
    pending: list[tuple[object, object]] = [(old, current)]
    while pending:
        left, right = pending.pop()
        if type(left) is not type(right):
            return None
        if isinstance(left, tuple) and isinstance(right, tuple):
            if len(left) != len(right):
                return None
            pending.extend(zip(left, right, strict=True))
        elif isinstance(left, Site) and isinstance(right, Site):
            if sites.setdefault(left, right) != right:
                return None
        elif names := _syntax_fields(type(left), locate):
            for name in names:
                first, second = getattr(left, name), getattr(right, name)
                if first is not second:
                    pending.append((first, second))
        elif left != right:
            return None
    return sites


def position(prefix: str) -> Site:
    normalized = prefix.replace("\r\n", "\n").replace("\r", "\n")
    return Site(normalized.count("\n") + 1, len(normalized.rsplit("\n", 1)[-1]) + 1)


_FORBIDDEN_SOURCE_CHAR_RE = re.compile(
    r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f\u200b-\u200f\u202a-\u202e\u2060\u2066-\u2069\ufeff\ufffd]"
)


def source_text(source: bytes) -> str:
    if len(source) > MAX_SOURCE_BYTES:
        raise HoldFastError("limit", 1, 1, f"source exceeds {MAX_SOURCE_BYTES} bytes")
    if source.startswith(b"\xef\xbb\xbf"):
        raise HoldFastError("encoding", 1, 1, "remove the initial UTF-8 byte-order mark")
    try:
        text = source.decode("utf-8")
    except UnicodeDecodeError as error:
        site = position(source[:error.start].decode("utf-8"))
        raise HoldFastError("encoding", site.line, site.column, "source is not valid UTF-8") from error
    if (match := _FORBIDDEN_SOURCE_CHAR_RE.search(text)) is not None:
        site = position(text[:match.start()])
        raise HoldFastError(
            "encoding",
            site.line,
            site.column,
            f"source contains forbidden control or formatting character U+{ord(match.group(0)):04X}",
        )
    return text


_NEWLINE_BYTES_RE = re.compile(rb"\r\n|\r|\n")


def byte_line_starts(source: bytes) -> tuple[int, ...]:
    """Return UTF-8 line starts for CRLF, CR and LF, including a final empty line."""
    return (0, *(match.end() for match in _NEWLINE_BYTES_RE.finditer(source)))


class SourceSites:
    """Locate byte offsets in checked UTF-8 source using one-based code point columns."""

    def __init__(self, source: bytes) -> None:
        self.source = source
        self.ascii = source.isascii()

    @cached_property
    def _starts(self) -> tuple[int, ...]:
        return byte_line_starts(self.source)

    def at(self, offset: int) -> Site:
        if not 0 <= offset <= len(self.source):
            return position(self.source[:offset].decode("utf-8"))
        line = bisect.bisect_right(self._starts, offset)
        if offset and self.source[offset - 1:offset + 1] == b"\r\n":
            return Site(line + 1, 1)
        start = self._starts[line - 1]
        column = offset - start if self.ascii else len(self.source[start:offset].decode("utf-8"))
        return Site(line, column + 1)


class _Decoder:
    def __init__(self, source: bytes) -> None:
        self.source = source
        self._source_end = len(source)
        self._sites = SourceSites(source)
        self.remaining = MAX_SOURCE_BYTES

    def _node(self, raw: object, kind: str, fields: set[str],
              parent: tuple[int, int], depth: int) -> tuple[dict[str, object], tuple[int, int]]:
        if depth > MAX_SYNTAX_DEPTH or self.remaining == 0:
            raise HoldFastError("limit", 1, 1, "native syntax tree exceeds decoding bounds")
        self.remaining -= 1
        if not isinstance(raw, dict) or set(raw) != {"kind", "span", *fields} or raw.get("kind") != kind:
            raise ValueError(f"native parser returned an invalid {kind} node")
        node = cast("dict[str, object]", raw)
        return node, self._span(node["span"], parent)

    def _span(self, raw: object, parent: tuple[int, int]) -> tuple[int, int]:
        if not isinstance(raw, list) or len(raw) != 2:
            raise ValueError("native parser returned an invalid source span")
        start, end = raw
        if type(start) is not int or type(end) is not int:
            raise ValueError("native parser returned an invalid source span")
        if not parent[0] <= start < end <= parent[1]:
            raise ValueError("native parser returned an empty, escaping or unordered span")
        if not self._sites.ascii and ((self.source[start] & 0xC0) == 0x80
                                      or (end < self._source_end and (self.source[end] & 0xC0) == 0x80)):
            raise ValueError("native span splits a UTF-8 character")
        return start, end

    def _keyword(self, cursor: int, keyword: bytes) -> int:
        end = cursor + len(keyword)
        following = self.source[end:end + 1]
        if (self.source[cursor:end] != keyword
                or (following and (following.isalnum() or following == b"_"))):
            raise ValueError("native syntax keyword differs from its source")
        return trivia_end(self.source, end)

    def _identifier_edges(self, start: int, end: int) -> None:
        for adjacent in (self.source[start - 1:start] if start else b"", self.source[end:end + 1]):
            if adjacent and (adjacent.isalnum() or adjacent == b"_"):
                raise ValueError("native identifier or type splits a source token")

    def _text(self, raw: object, parent: tuple[int, int], *, identifier: bool = True) -> Name:
        if not isinstance(raw, dict) or set(raw) != {"text", "span"} or not isinstance(raw["text"], str):
            raise ValueError("native parser returned an invalid name or operator")
        text = raw["text"]
        start, end = self._span(raw["span"], parent)
        if self.source[start:end] != text.encode("utf-8"):
            raise ValueError("native name or operator differs from its source span")
        if identifier:
            if not IDENTIFIER.fullmatch(text) or text in _RESERVED:
                raise ValueError("native parser returned an invalid identifier")
            self._identifier_edges(start, end)
        return Name(text, self._sites.at(start))

    def _list(self, raw: object) -> list[object]:
        if not isinstance(raw, list) or len(raw) > len(self.source):
            raise ValueError("native parser returned an invalid syntax list")
        return cast("list[object]", raw)

    def _ordered(self, raw: list[object], parent: tuple[int, int]) -> list[tuple[int, int]]:
        previous = parent[0]
        spans: list[tuple[int, int]] = []
        for item in raw:
            if not isinstance(item, dict):
                raise TypeError("native parser returned a non-node list member")
            start, previous_end = self._span(item.get("span"), parent)
            if start < previous:
                raise ValueError("native syntax list is overlapping or out of order")
            spans.append((start, previous_end))
            previous = previous_end
        return spans

    def _type(self, raw: object, parent: tuple[int, int], depth: int) -> ValueType:
        node, span = self._node(raw, "type", {"name"}, parent, depth)
        value = node["name"]
        if value not in ("Nat", "bool") or self.source[span[0]:span[1]] != str(value).encode():
            raise ValueError("native parser returned an invalid value type")
        self._identifier_edges(*span)
        return cast("ValueType", value)

    def _expression(self, raw: object, parent: tuple[int, int], depth: int) -> Expression:
        if not isinstance(raw, dict) or not isinstance(raw.get("kind"), str):
            raise TypeError("native parser returned an invalid expression")
        kind = raw["kind"]
        fields = _EXPRESSION_FIELDS.get(kind)
        if fields is None:
            raise ValueError(f"native parser returned an unknown expression kind: {kind}")
        if kind == "call" and "qualifier" in raw:
            fields = _QUALIFIED_CALL_FIELDS
        node, span = self._node(raw, kind, fields, parent, depth)
        if kind == "nat":
            value = node["value"]
            if not isinstance(value, str) or not DECIMAL.fullmatch(value):
                raise ValueError("native parser returned an invalid decimal spelling")
            site = self._sites.at(span[0])
            if len(value.replace("_", "")) > MAX_LITERAL_DIGITS:
                raise HoldFastError("limit", site.line, site.column, "native literal exceeds digit limit")
            if self.source[span[0]:span[1]] != value.encode():
                raise ValueError("native decimal differs from its source span")
            return expression(kind, value, site)
        if kind == "bool":
            value = node["value"]
            if type(value) is not bool or self.source[span[0]:span[1]] != (b"true" if value else b"false"):
                raise ValueError("native parser returned an invalid Boolean literal")
            return expression(kind, value, self._sites.at(span[0]))
        if kind == "name":
            name = self._text(node["name"], span)
            if not isinstance(node["name"], dict) or self._span(node["name"].get("span"), span) != span:
                raise ValueError("native name expression leaves source tokens uncovered")
            return expression(kind, name.text, name.site)
        if kind == "call":
            name = self._text(node["callee"], span)
            arguments = self._list(node["arguments"])
            callee_span, *argument_spans = self._ordered([node["callee"], *arguments], span)
            if "qualifier" in node:
                qualifier = self._text(node["qualifier"], span, identifier=False)
                qualifier_span, _ = self._ordered([node["qualifier"], node["callee"]], span)
                dot = trivia_end(self.source, qualifier_span[1])
                if (qualifier.text != "Nat" or qualifier_span[0] != span[0]
                        or self.source[dot:dot + 1] != b"."
                        or trivia_end(self.source, dot + 1) != callee_span[0]):
                    raise ValueError("native call qualifier differs from source delimiters")
                self._identifier_edges(*qualifier_span)
                name = Name(f"{qualifier.text}.{name.text}", qualifier.site)
            elif callee_span[0] != span[0]:
                raise ValueError("native call leaves source callee tokens uncovered")
            cursor = trivia_end(self.source, callee_span[1])
            if self.source[cursor:cursor + 1] != b"(":
                raise ValueError("native call differs from its source opening")
            cursor = trivia_end(self.source, cursor + 1)
            for index, argument_span in enumerate(argument_spans):
                if cursor != argument_span[0]:
                    raise ValueError("native call leaves source argument tokens uncovered")
                cursor = trivia_end(self.source, argument_span[1])
                if index < len(arguments) - 1:
                    if self.source[cursor:cursor + 1] != b",":
                        raise ValueError("native call differs from its source separator")
                    cursor = trivia_end(self.source, cursor + 1)
            if arguments and self.source[cursor:cursor + 1] == b",":
                cursor = trivia_end(self.source, cursor + 1)
            if cursor != span[1] - 1 or self.source[cursor:cursor + 1] != b")":
                raise ValueError("native call leaves source argument tokens uncovered")
            values: list[Expression] = []
            labels: list[Name | None] = []
            for raw_argument in arguments:
                argument, argument_span = self._node(raw_argument, "argument", {"label", "value"}, span, depth + 1)
                label = None if argument["label"] is None else self._text(argument["label"], argument_span)
                value = self._expression(argument["value"], argument_span, depth + 2)
                if not isinstance(argument["value"], dict):
                    raise TypeError("native argument has no expression")
                value_span = self._span(argument["value"].get("span"), argument_span)
                if label is None:
                    if value_span != argument_span:
                        raise ValueError("native positional argument leaves source tokens uncovered")
                else:
                    raw_label = argument["label"]
                    if not isinstance(raw_label, dict):
                        raise TypeError("native argument has an invalid label")
                    label_span = self._span(raw_label.get("span"), argument_span)
                    colon = trivia_end(self.source, label_span[1])
                    if (label_span[0] != argument_span[0] or self.source[colon:colon + 1] != b":"
                            or trivia_end(self.source, colon + 1) != value_span[0]
                            or value_span[1] != argument_span[1]):
                        raise ValueError("native argument label differs from source delimiters")
                labels.append(label)
                values.append(value)
            return expression(kind, name.text, name.site, tuple(values), labels=tuple(labels))
        if kind == "group":
            raw_value = node["value"]
            if not isinstance(raw_value, dict):
                raise TypeError("native group has no located value")
            value_span = self._span(raw_value.get("span"), span)
            if (self.source[span[0]:span[0] + 1] != b"("
                    or trivia_end(self.source, span[0] + 1) != value_span[0]
                    or trivia_end(self.source, value_span[1]) != span[1] - 1
                    or self.source[span[1] - 1:span[1]] != b")"):
                raise ValueError("native group leaves source tokens uncovered")
            return expression(kind, "", self._sites.at(span[0]),
                              (self._expression(raw_value, span, depth + 1),))
        operator = self._text(node["operator"], span, identifier=False)
        if kind == "unary":
            if operator.text != "!":
                raise ValueError("native parser returned an unknown unary operator")
            operator_span, value_span = self._ordered([node["operator"], node["value"]], span)
            if (operator_span[0] != span[0] or value_span[1] != span[1]
                    or trivia_end(self.source, operator_span[1]) != value_span[0]):
                raise ValueError("native unary expression leaves source tokens uncovered")
            return expression(kind, operator.text, operator.site,
                              (self._expression(node["value"], span, depth + 1),))
        if operator.text not in {"+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "&&", "||"}:
            raise ValueError("native parser returned an unknown binary operator")
        left_span, op_span, right_span = self._ordered([node["left"], node["operator"], node["right"]], span)
        if (left_span[0] != span[0] or right_span[1] != span[1]
                or trivia_end(self.source, left_span[1]) != op_span[0]
                or trivia_end(self.source, op_span[1]) != right_span[0]):
            raise ValueError("native binary expression leaves source tokens uncovered")
        return expression(kind, operator.text, operator.site, (
            self._expression(node["left"], span, depth + 1),
            self._expression(node["right"], span, depth + 1),
        ))

    def _constant(self, raw: object, kind: str, parent: tuple[int, int], depth: int) -> Constant:
        node, span = self._node(raw, kind, {"name", "type", "value"}, parent, depth)
        type_span, name_span, value_span = self._ordered([node["type"], node["name"], node["value"]], span)
        value_type = self._type(node["type"], span, depth + 1)
        name = self._text(node["name"], span)
        value = self._expression(node["value"], span, depth + 1)
        cursor = span[0]
        for keyword in ((b"public", b"const") if kind == "constant" else (b"const",)):
            cursor = self._keyword(cursor, keyword)
        equal = trivia_end(self.source, name_span[1])
        if (cursor != type_span[0] or trivia_end(self.source, type_span[1]) != name_span[0]
                or self.source[equal:equal + 1] != b"="
                or trivia_end(self.source, equal + 1) != value_span[0]
                or trivia_end(self.source, value_span[1]) != span[1] - 1
                or self.source[span[1] - 1:span[1]] != b";"):
            raise ValueError("native constant leaves source tokens uncovered")
        return Constant(name, value_type, value, self._sites.at(span[0]))

    def _block(self, raw: object, parent: tuple[int, int], depth: int) -> Block:
        node, span = self._node(raw, "block", {"bindings", "exit"}, parent, depth)
        bindings = self._list(node["bindings"])
        statement_spans = self._ordered([*bindings, node["exit"]], span)
        if self.source[span[0]:span[0] + 1] != b"{" or self.source[span[1] - 1:span[1]] != b"}":
            raise ValueError("native block differs from its source braces")
        cursor = trivia_end(self.source, span[0] + 1)
        for statement_span in statement_spans:
            if cursor != statement_span[0]:
                raise ValueError("native block leaves source statements uncovered")
            cursor = trivia_end(self.source, statement_span[1])
        if cursor != span[1] - 1:
            raise ValueError("native block leaves source statements uncovered")
        if len(bindings) > MAX_BLOCK_DEPTH:
            raise HoldFastError("limit", 1, 1, "native block exceeds binding limit")
        converted: list[Binding | Reassignment | Constant] = []
        for raw_binding in bindings:
            kind = raw_binding.get("kind") if isinstance(raw_binding, dict) else None
            if kind == "constant_local":
                converted.append(self._constant(raw_binding, kind, span, depth + 1))
                continue
            if kind not in {"let", "reassignment"}:
                raise ValueError("native block has an invalid binding role")
            fields = {"name", "value"}
            annotated = isinstance(raw_binding, dict) and "type" in raw_binding
            if annotated:
                if kind == "reassignment":
                    raise ValueError("native reassignment cannot carry a type annotation")
                fields.add("type")
            binding, binding_span = self._node(raw_binding, kind, fields, span, depth + 1)
            raw_annotation = binding.get("type")
            ordered_spans = self._ordered(
                ([raw_annotation] if annotated else []) + [binding["name"], binding["value"]], binding_span
            )
            name_span, value_span = ordered_spans[-2], ordered_spans[-1]
            cursor = self._keyword(binding_span[0], b"let") if kind == "let" else binding_span[0]
            annotation = None
            if annotated:
                annotation_span = ordered_spans[0]
                if cursor != annotation_span[0]:
                    raise ValueError("native typed binding leaves its annotation uncovered")
                annotation = self._type(raw_annotation, binding_span, depth + 2)
                cursor = trivia_end(self.source, annotation_span[1])
            equal = trivia_end(self.source, name_span[1])
            if (cursor != name_span[0] or self.source[equal:equal + 1] != b"="
                    or trivia_end(self.source, equal + 1) != value_span[0]
                    or trivia_end(self.source, value_span[1]) != binding_span[1] - 1
                    or self.source[binding_span[1] - 1:binding_span[1]] != b";"):
                raise ValueError("native binding differs from its source spelling or coverage")
            binding_name = self._text(binding["name"], binding_span)
            binding_value = self._expression(binding["value"], binding_span, depth + 2)
            site = self._sites.at(binding_span[0])
            converted.append(Reassignment(binding_name, binding_value, site) if kind == "reassignment"
                             else Binding(binding_name, binding_value, site, annotation))
        raw_exit = node["exit"]
        if isinstance(raw_exit, dict) and raw_exit.get("kind") == "return":
            terminal, terminal_span = self._node(raw_exit, "return", {"value"}, span, depth + 1)
            raw_value = terminal["value"]
            if not isinstance(raw_value, dict):
                raise TypeError("native return has no located value")
            value_span = self._span(raw_value.get("span"), terminal_span)
            if (self._keyword(terminal_span[0], b"return") != value_span[0]
                    or trivia_end(self.source, value_span[1]) != terminal_span[1] - 1
                    or self.source[terminal_span[1] - 1:terminal_span[1]] != b";"):
                raise ValueError("native return leaves source tokens uncovered")
            exit_value: Return | Conditional = Return(
                self._expression(raw_value, terminal_span, depth + 2), self._sites.at(terminal_span[0]))
        else:
            terminal, terminal_span = self._node(raw_exit, "if", {"condition", "then", "else"}, span, depth + 1)
            condition_span, then_span, else_span = self._ordered(
                [terminal["condition"], terminal["then"], terminal["else"]], terminal_span
            )
            opening = self._keyword(terminal_span[0], b"if")
            closing = trivia_end(self.source, condition_span[1])
            if (self.source[opening:opening + 1] != b"("
                    or trivia_end(self.source, opening + 1) != condition_span[0]
                    or self.source[closing:closing + 1] != b")"
                    or trivia_end(self.source, closing + 1) != then_span[0]
                    or self._keyword(trivia_end(self.source, then_span[1]), b"else") != else_span[0]
                    or else_span[1] != terminal_span[1]):
                raise ValueError("native conditional leaves source branches uncovered")
            exit_value = Conditional(self._expression(terminal["condition"], terminal_span, depth + 2),
                                     self._block(terminal["then"], terminal_span, depth + 2),
                                     self._block(terminal["else"], terminal_span, depth + 2),
                                     self._sites.at(terminal_span[0]))
        return Block(tuple(converted), exit_value, converted[0].site if converted else exit_value.site)

    def _body(self, raw: object, parent: tuple[int, int], depth: int) -> Block:
        if not isinstance(raw, dict) or raw.get("kind") != "expression_body":
            return self._block(raw, parent, depth)
        node, span = self._node(raw, "expression_body", {"value"}, parent, depth)
        if (self.source[span[0]:span[0] + 2] != b"=>"
                or self.source[span[1] - 1:span[1]] != b";"):
            raise ValueError("native expression body differs from its source delimiters")
        raw_value = node["value"]
        if not isinstance(raw_value, dict) or "span" not in raw_value:
            raise ValueError("native expression body has no value node")
        value_span = self._span(raw_value.get("span"), (span[0] + 2, span[1] - 1))
        if (trivia_end(self.source, span[0] + 2) != value_span[0]
                or trivia_end(self.source, value_span[1]) != span[1] - 1):
            raise ValueError("native expression body leaves source tokens uncovered")
        value = self._expression(node["value"], (span[0] + 2, span[1] - 1), depth + 1)
        return Block((), Return(value, self._sites.at(span[0])), value.site)

    def module(self, raw: object) -> Module:
        node, span = self._node(raw, "file", {"name", "declarations"}, (0, self._source_end), 1)
        declarations = self._list(node["declarations"])
        if not declarations:
            raise ValueError("native syntax module has no declarations")
        name_span, *declaration_spans = self._ordered([node["name"], *declarations], span)
        semicolon = trivia_end(self.source, name_span[1])
        if (span[0] != trivia_end(self.source, 0) or self._keyword(span[0], b"module") != name_span[0]
                or self.source[semicolon:semicolon + 1] != b";"):
            raise ValueError("native module differs from its source header")
        cursor = trivia_end(self.source, semicolon + 1)
        for declaration_span in declaration_spans:
            if declaration_span[0] != cursor:
                raise ValueError("native module leaves source declarations uncovered")
            cursor = trivia_end(self.source, declaration_span[1])
        if cursor != len(self.source):
            raise ValueError("native module leaves source declarations uncovered")
        converted: list[Function | Constant] = []
        for raw_function in declarations:
            if isinstance(raw_function, dict) and raw_function.get("kind") == "constant":
                converted.append(self._constant(raw_function, "constant", span, 2))
                continue
            function_fields = {"name", "result", "parameters", "body"}
            if isinstance(raw_function, dict) and "const" in raw_function:
                function_fields.add("const")
            function, function_span = self._node(raw_function, "function", function_fields, span, 2)
            is_const = function.get("const", False)
            if type(is_const) is not bool:
                raise ValueError("native function has an invalid const qualifier")
            parameters = self._list(function["parameters"])
            result_span, name_span, *parameter_spans, body_span = self._ordered(
                [function["result"], function["name"], *parameters, function["body"]], function_span
            )
            converted_parameters: list[tuple[Name, ValueType]] = []
            const_parameters: set[str] = set()
            parameter_part_spans: list[tuple[tuple[int, int], tuple[int, int], bool]] = []
            for raw_parameter in parameters:
                parameter_fields = {"name", "type"}
                if isinstance(raw_parameter, dict) and "const" in raw_parameter:
                    parameter_fields.add("const")
                parameter, parameter_span = self._node(raw_parameter, "parameter", parameter_fields, function_span, 3)
                parameter_const = parameter.get("const", False)
                if type(parameter_const) is not bool:
                    raise ValueError("native parameter has an invalid const qualifier")
                type_span, binder_span = self._ordered([parameter["type"], parameter["name"]], parameter_span)
                parameter_name = self._text(parameter["name"], parameter_span)
                converted_parameters.append((parameter_name, self._type(parameter["type"], parameter_span, 4)))
                if parameter_const:
                    const_parameters.add(parameter_name.text)
                parameter_part_spans.append((type_span, binder_span, parameter_const))
            opening = trivia_end(self.source, name_span[1])
            result_start = self._keyword(function_span[0], b"public")
            if is_const:
                result_start = self._keyword(result_start, b"const")
            if (result_start != result_span[0]
                    or trivia_end(self.source, result_span[1]) != name_span[0]
                    or self.source[opening:opening + 1] != b"("):
                raise ValueError("native function differs from its source signature")
            cursor = trivia_end(self.source, opening + 1)
            for index, (parameter_span, (type_span, binder_span, parameter_const)) in enumerate(
                zip(parameter_spans, parameter_part_spans, strict=True)
            ):
                type_start = self._keyword(parameter_span[0], b"const") if parameter_const else parameter_span[0]
                if (cursor != parameter_span[0] or type_span[0] != type_start
                        or trivia_end(self.source, type_span[1]) != binder_span[0]
                        or binder_span[1] != parameter_span[1]):
                    raise ValueError("native function leaves source parameters uncovered")
                cursor = trivia_end(self.source, parameter_span[1])
                if index < len(parameters) - 1:
                    if self.source[cursor:cursor + 1] != b",":
                        raise ValueError("native function parameter separator differs")
                    cursor = trivia_end(self.source, cursor + 1)
            if parameters and self.source[cursor:cursor + 1] == b",":
                cursor = trivia_end(self.source, cursor + 1)
            if (self.source[cursor:cursor + 1] != b")"
                    or trivia_end(self.source, cursor + 1) != body_span[0]
                    or body_span[1] != function_span[1]):
                raise ValueError("native function leaves source signature/body tokens uncovered")
            converted.append(Function(self._text(function["name"], function_span),
                                      self._type(function["result"], function_span, 3),
                                      tuple(converted_parameters), self._body(function["body"], function_span, 3),
                                      is_const, frozenset(const_parameters), self._sites.at(function_span[0])))
        return Module(self._text(node["name"], span), tuple(converted))


def decode(source: bytes, response: object) -> Module:
    """Accept only the complete, exact-source schema emitted by parse_source."""
    source_text(source)
    if (not isinstance(response, dict) or set(response) != {"schema", "source_sha256", "ast"}
            or type(response["schema"]) is not int or response["schema"] != 1
            or response["source_sha256"] != sha256_bytes(source)):
        raise ValueError("native parser response has an invalid schema or source binding")
    return _Decoder(source).module(response["ast"])
