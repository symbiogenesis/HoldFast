# SPDX-License-Identifier: Apache-2.0
"""Exact-source schema-2 AST protocol validation for HoldFast elaboration."""

import re
from collections.abc import Iterator
from functools import cached_property
from typing import cast

from toolchain.ast import (
    DECIMAL,
    MAX_LITERAL_DIGITS,
    MAX_SOURCE_BYTES,
    DiagnosticRule,
    HoldFastError,
    SourceSites,
    source_text,
    trivia_end,
)
from toolchain.elaborate_holes import MAX_HOLES
from toolchain.elaborate_types import MAX_DEPTH, Node
from toolchain.hashing import sha256_bytes


def syntax_nodes(node: Node) -> Iterator[Node]:
    """Walk located AST roles after protocol validation."""
    pending = [node]
    while pending:
        current = pending.pop()
        yield current
        for value in current.values():
            if isinstance(value, list):
                pending.extend([child for child in value if isinstance(child, dict) and "kind" in child])
            elif isinstance(value, dict) and "kind" in value:
                pending.append(value)


_FIELDS: dict[str, set[str]] = {
    "surface_file": {"name", "declarations"},
    "import": {"name"}, "import_item": {"name", "alias"},
    "alias": {"name", "generics", "contracts", "type", "modifiers"},
    "constant": {"name", "type", "value", "modifiers"},
    "constant_local": {"name", "type", "value"},
    "definition": {"name", "result", "generics", "parameters", "contracts", "value", "modifiers"},
    "function": {"name", "result", "generics", "parameters", "contracts", "body", "cancel", "modifiers"},
    "interface": {"name", "generics", "contracts", "declarations", "modifiers"},
    "impl": {"target", "interface", "generics", "contracts", "declarations", "modifiers"},
    "associated_type": {"name", "generics", "kind_annotation", "contracts", "definition", "modifiers"},
    "record": {"name", "generics", "parameters", "contracts", "declarations", "modifiers"},
    "view": {"name", "parts", "modifiers"},
    "view_part": {"value", "grows"},
    "distinct": {"name", "generics", "type", "contracts", "declarations", "modifiers"},
    "union": {"name", "generics", "contracts", "constructors", "modifiers"},
    "inductive": {"name", "generics", "contracts", "constructors", "modifiers"},
    "domain": {"name", "generics", "contracts", "entries", "modifiers"},
    "domain_entry": {"role", "value"},
    "constructor": {"name", "parameters", "result", "contracts"},
    "property": {"name", "type", "contracts", "value", "modifiers"},
    "theorem": {"name", "generics", "parameters", "contracts", "body", "modifiers"},
    "lemma": {"name", "generics", "parameters", "contracts", "body", "modifiers"},
    "generic_parameter": {"name", "mode", "type"},
    "parameter": {"name", "type", "grade"},
    "lambda_parameter": {"name", "type", "grade"},
    "type": {"name", "arguments"},
    "function_type": {"mode", "generics", "parameters", "result", "captures", "effects", "contracts"},
    "group_type": {"type"}, "computed_type": {"value"}, "type_argument": {"type"},
    "tuple_type": {"types"}, "modified_type": {"modifier", "lifetime", "type"},
    "name": {"name"}, "nat": {"value", "suffix"}, "bool": {"value"},
    "character": {"value"}, "string": {"value"}, "interpolated_string": {"value", "holes"},
    "member": {"value", "name"}, "index": {"value", "index"},
    "unit": set(), "tuple": {"values"}, "group": {"value"},
    "call": {"callee", "arguments"}, "generic_application": {"value", "arguments"},
    "argument": {"label", "value"}, "out_variable": {"name"},
    "binary": {"operator", "left", "right"}, "comparison_chain": {"operands", "operators"},
    "unary": {"operator", "value"},
    "pipe": {"left", "right"}, "pipe_placeholder": set(),
    "is": {"value", "pattern"},
    "with_expression": {"value", "updates"}, "field_update": {"name", "value"},
    "operator": {"name"}, "type_expression": {"type"},
    "lambda": {"parameters", "body"}, "typed_lambda": {"signature", "body"},
    "let_expression": {"binding", "body"},
    "if_expression": {"condition", "then", "else"},
    "block": {"statements"}, "return": {"value"}, "expression_body": {"value"},
    "let": {"name", "type", "grade", "value"},
    "var": {"name", "type", "grade", "value"},
    "typed_local": {"name", "type", "grade", "value"},
    "let_pattern": {"pattern", "value"},
    "var_pattern": {"pattern", "value"},
    "let_else": {"pattern", "value", "else"},
    "var_else": {"pattern", "value", "else"},
    "assignment": {"target", "operator", "value"},
    "expression_statement": {"value"},
    "range": {"start", "end"},
    "foreach": {"name", "range", "contracts", "body"},
    "foreach_collection": {"name", "type", "mode", "collection", "contracts", "body"},
    "while": {"condition", "contracts", "body"},
    "break": set(), "continue": set(),
    "using": {"binding"}, "using_block": {"binding", "body"},
    "open_invariant": {"resources", "lifts", "body"},
    "if": {"condition", "then", "else"},
    "match": {"value", "motive", "cases"}, "case": {"pattern", "statements"},
    "match_expression": {"value", "motive", "cases"},
    "expression_case": {"pattern", "value"}, "match_motive": {"name", "type"},
    "wildcard_pattern": set(), "binding_pattern": {"name"},
    "unit_pattern": set(), "group_pattern": {"pattern"},
    "tuple_pattern": {"patterns"}, "bool_pattern": {"value"},
    "character_pattern": {"value"}, "string_pattern": {"value"},
    "nat_pattern": {"value", "suffix"}, "constructor_pattern": {"name", "arguments"},
    "pin_pattern": {"value"},
    "as_pattern": {"pattern", "name"},
    "not_pattern": {"pattern"}, "or_pattern": {"patterns"},
    "grouped_pattern": {"names", "arguments"},
    "labeled_pattern": {"label", "pattern"},
    "quantifier": {"quantifier", "parameters", "value"},
    "contract": {"role", "value"},
    "unchanged": {"values"},
    "type_constraint": {"parameter", "bounds"},
    "effects": {"values"},
    "effect_set": {"name", "value", "canceled_by", "modifiers"},
    "effects_block": {"values", "body"},
    "lifetime": {"name"},
    "propagate": {"value"},
    "assert": {"value", "by"}, "proof": {"body"},
    "calc": {"start", "steps"}, "calc_step": {"operator", "value", "by"},
    "proof_by": {"value"}, "witness": {"value"},
    "hole": {"name"},
}
for _fields in _FIELDS.values():
    _fields.update(("kind", "span"))

_OPTIONAL_FIELDS = {
    "parameter": {"const"},
    "lambda_parameter": {"const"},
    "out_variable": {"immutable"},
    "contract": {"name"},
    "import": {"modifiers", "alias", "items"},
    "binding_pattern": {"grade"},
    "as_pattern": {"grade"},
    "match_motive": {"grade"},
    "foreach": {"grade"},
    "foreach_collection": {"grade", "index"},
    "case": {"guard"},
    "expression_case": {"guard"},
    "quantifier": {"guard"},
}

# Bytes are literal source tokens; strings are fields containing located children.
_FIXED_ENVELOPES: dict[str, tuple[bytes | str, ...]] = {
    "expression_statement": ("value", b";"),
    "range": ("start", b"..", "end"),
    "break": (b"break", b";"),
    "continue": (b"continue", b";"),
    "name": ("name",),
    "hole": ("name",),
    "unary": ("operator", "value"),
    "field_update": ("name", b"=", "value"),
    "member": ("value", b".", "name"),
    "index": ("value", b"[", "index", b"]"),
    "typed_lambda": ("signature", b"=>", "body"),
    "type_expression": (b"type", "type"),
    "type_argument": (b"type", "type"),
    "computed_type": (b"type", b"[", "value", b"]"),
    "propagate": ("value", b"?"),
    "pipe": ("left", b"|>", "right"),
    "pipe_placeholder": (b"$",),
    "using": (b"using", "binding", b";"),
    "using_block": (b"using", b"(", "binding", b")", "body"),
    "pin_pattern": (b"==", "value"),
    "proof_by": (b"by", "value", b";"),
}

_PATTERN_KINDS = {
    "wildcard_pattern", "binding_pattern", "unit_pattern", "group_pattern",
    "tuple_pattern", "bool_pattern", "character_pattern", "string_pattern",
    "nat_pattern", "constructor_pattern", "pin_pattern", "as_pattern",
}
_PATTERN_ARGUMENT_KINDS = _PATTERN_KINDS | {"labeled_pattern"}
_ARM_ALTERNATIVES = _PATTERN_KINDS | {"grouped_pattern"}
_ARM_PATTERNS = _ARM_ALTERNATIVES | {"or_pattern"}


def _closed_pattern(value: object) -> bool:
    if not isinstance(value, dict) or value.get("kind") not in _PATTERN_ARGUMENT_KINDS:
        return False
    if value["kind"] in {"binding_pattern", "as_pattern"}:
        return False
    pending = [(value, 0)]
    while pending:
        pattern, depth = pending.pop()
        if depth > MAX_DEPTH or pattern.get("kind") in {"binding_pattern", "as_pattern"}:
            return False
        for key in ("pattern", "patterns", "arguments"):
            children = pattern.get(key)
            if isinstance(children, dict):
                pending.append((children, depth + 1))
            elif isinstance(children, list):
                pending.extend((child, depth + 1) for child in children if isinstance(child, dict))
    return True

_IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")
_HOLE_OR_LIFETIME = re.compile(r"[?'][A-Za-z_][A-Za-z_0-9]*")
_NAME_TOKEN = re.compile(
    r"\?[A-Za-z_][A-Za-z_0-9]*|'[A-Za-z_][A-Za-z_0-9]*|[A-Za-z_][A-Za-z_0-9]*"
    r"|<==>|==>|&&|\|\||==|!=|<=|>=|[+*\-/%&|^]=|[.+*\-/%<>!&|^~=]"
)
_HEX_LITERAL = re.compile(r"0[xX][0-9a-fA-F](?:_?[0-9a-fA-F])*")
_BIN_LITERAL = re.compile(r"0[bB][01](?:_?[01])*")
_INT_SUFFIXES = {"", "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "byte"}
_OPERATORS = {
    "+", "*", "-", "/", "%", "&", "|", "^", "~",
    "==", "!=", "<", "<=", ">", ">=", "&&", "||", "!", "==>", "<==>",
}
_CHAIN_OPERATORS = {"==", "<", "<=", ">", ">="}
_ASSIGN_OPERATORS = {"=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^="}
# Match the [generic follower](../../docs/language/surface-grammar.md#bindings-match-arms-and-generic-calls)
# without accepting prefixes of longer lexer tokens.
_GENERIC_APPLICATION_FOLLOW = re.compile(
    rb"""
    [()\[\]};,] | \|> | \|\| | && | [&|^](?!=) | \.(?!\.) | :(?!:<) | \?(?![?.A-Za-z_])
  | ==(?!>) | != | <=(?!=>) | >= | => | ~> | <(?!=)
  | (?:is|as)(?![A-Za-z_0-9])
    """,
    re.VERBOSE,
)
_SYNTAX_WORDS = {
    "function_type": ("mode", {"Fn", "FnMut", "FnOnce"}),
    "generic_parameter": ("mode", {"type", "ghost", "region", "effect", "captures", "grade"}),
    "quantifier": ("quantifier", {"forall", "exists"}),
    "contract": ("role", {"requires", "ensures", "restores", "decreases", "progress", "invariant"}),
    "modified_type": ("modifier", {"owned", "in", "ref", "out", "ghost", "tracked", "scoped", "shared_ref"}),
    "foreach_collection": ("mode", {"value", "in", "ref"}),
}


class _SurfaceSyntaxDecoder:
    def __init__(self, source: bytes, *, synchronous_controls: bool = False) -> None:
        source_text(source)
        self.synchronous_controls = synchronous_controls
        self.source = bytes(source)
        self.remaining = MAX_SOURCE_BYTES
        self.holes: dict[int, Node] = {}
        self.sites = SourceSites(self.source)

    @cached_property
    def source_sha256(self) -> str:
        return sha256_bytes(self.source)

    def error(self, kind: str, message: str, node: Node | None = None, *,
              rule: DiagnosticRule | None = None) -> HoldFastError:
        offset = 0 if node is None else cast("list[int]", node.get("span", [0]))[0]
        site = self.sites.at(offset)
        error = HoldFastError(kind, site.line, site.column, message, rule=rule)
        error.source_bytes = self.source
        if node is not None and isinstance(span := node.get("span"), (list, tuple)) and len(span) == 2:
            start, end = span
            if isinstance(start, int) and isinstance(end, int) and 0 <= start < end <= len(self.source):
                error.source_span = start, end
        return error

    def _span(self, raw: object, parent: tuple[int, int]) -> tuple[int, int]:
        if (not isinstance(raw, list) or len(raw) != 2
                or type(raw[0]) is not int or type(raw[1]) is not int):
            raise self.error("protocol", "syntax span must contain two integer offsets")
        start, end = cast("list[int]", raw)
        source = self.source
        if (not parent[0] <= start < end <= parent[1]
                or (source[start] & 0xC0) == 0x80
                or (end != len(source) and (source[end] & 0xC0) == 0x80)):
            raise self.error("protocol", "syntax span is empty, escaping or splits UTF-8")
        return start, end

    def _compact_name(self, raw: bytes) -> str:
        """Remove only lexer trivia; qualified names can contain nested comments."""
        value = raw.decode("utf-8")
        result: list[str] = []
        offset = 0
        while offset < len(value):
            if value[offset].isspace():
                offset += 1
            elif value.startswith("//", offset):
                found = re.search(r"[\r\n]", value[offset + 2:])
                offset = len(value) if found is None else offset + 2 + found.start()
            elif value.startswith("/*", offset):
                level = 1
                offset += 2
                while level and offset < len(value):
                    if value.startswith("/*", offset):
                        level += 1
                        offset += 2
                    elif value.startswith("*/", offset):
                        level -= 1
                        offset += 2
                    else:
                        offset += 1
                if level:
                    raise self.error("protocol", "unterminated trivia in syntax name")
            else:
                token = _NAME_TOKEN.match(value, offset)
                if token is None:
                    return "\x00"
                result.append(token.group())
                offset = token.end()
        if len(result) == 1:
            return result[0]
        if (len(result) % 2 == 1 and all(_IDENTIFIER.fullmatch(result[index]) for index in range(0, len(result), 2))
                and all(result[index] == "." for index in range(1, len(result), 2))):
            return "".join(result)
        return "\x00"

    @staticmethod
    def _word(value: bytes) -> bool:
        return value.isalnum() or value == b"_"

    def _is_shared_ref_span(self, span: tuple[int, int]) -> bool:
        start, end = span
        before = self.source[start - 1:start] if start > 0 else b""
        after = self.source[end:end + 1]
        if self._word(before) or self._word(after):
            return False
        if self.source[start:start + 6] != b"shared" or self._word(self.source[start + 6:start + 7]):
            return False
        mid = trivia_end(self.source, start + 6, block_comments=True)
        return mid >= 0 and self.source[mid:mid + 3] == b"ref" and mid + 3 == end

    def _token(self, node: Node, cursor: int, token: bytes) -> int:
        cursor = trivia_end(self.source, cursor, block_comments=True)
        end = cursor + len(token)
        if (self.source[cursor:end] != token
                or (self._word(token[-1:]) and self._word(self.source[end:end + 1]))):
            raise self.error("protocol", "syntax delimiter or keyword differs from source", node)
        return end

    def _child(self, node: Node, span: tuple[int, int], cursor: int, raw: object) -> int:
        if not isinstance(raw, dict):
            raise self.error("protocol", "syntax envelope requires a located child", node)
        child_span = self._span(raw.get("span"), span)
        if trivia_end(self.source, cursor, block_comments=True) != child_span[0]:
            raise self.error("protocol", "syntax child leaves source tokens uncovered", node)
        return child_span[1]

    def _list(self, node: Node, span: tuple[int, int], cursor: int, raw: object,
              opening: bytes = b"(", closing: bytes = b")") -> int:
        if not isinstance(raw, list):
            raise self.error("protocol", "syntax envelope requires a child list", node)
        cursor = self._token(node, cursor, opening)
        for index, value in enumerate(raw):
            if index:
                cursor = self._token(node, cursor, b",")
            cursor = self._child(node, span, cursor, value)
        if raw:
            after = trivia_end(self.source, cursor, block_comments=True)
            trailing = self.source[after:after + 1] == b","
            if node["kind"] == "tuple_pattern":
                multiline = self.sites.at(span[0]).line != self.sites.at(span[1]).line
                if trailing != multiline:
                    raise self.error("protocol", "tuple pattern trailing comma differs from its line layout", node)
            if trailing:
                cursor = after + 1
        return self._token(node, cursor, closing)

    def _generics(self, node: Node, span: tuple[int, int], cursor: int) -> int:
        values = node["generics"]
        if not isinstance(values, list):
            raise self.error("protocol", "generic telescope must be a child list", node)
        return self._list(node, span, cursor, values, b"<", b">") if values else cursor

    def _check_by_justification(self, raw: object, owner: Node) -> None:
        if not isinstance(raw, dict) or raw.get("kind") != "call":
            return
        callee = raw.get("callee")
        if isinstance(callee, dict) and callee.get("kind") == "name":
            name = callee.get("name")
            if isinstance(name, dict) and name.get("text") == "witness":
                raise self.error("protocol", "direct witness justification requires a witness node", owner)

    def _check_chain(self, node: Node, operators: list[object]) -> None:
        direction = ""
        for operator in operators:
            text = operator.get("text") if isinstance(operator, dict) else None
            if not isinstance(text, str) or text not in _CHAIN_OPERATORS:
                raise self.error("protocol", f"{node['kind']} operator differs from source or uses '!='", node)
            if text != "==":
                if direction and direction != text[0]:
                    raise self.error("protocol", f"{node['kind']} must be monotonic", node)
                direction = text[0]

    def _ordinary_envelope(self, node: Node, span: tuple[int, int]) -> None:
        kind = cast("str", node["kind"])
        cursor = span[0]
        if (layout := _FIXED_ENVELOPES.get(kind)) is not None:
            for part in layout:
                if isinstance(part, bytes):
                    cursor = self._token(node, cursor, part)
                else:
                    cursor = self._child(node, span, cursor, node[part])
        elif kind == "out_variable":
            if "immutable" in node and node["immutable"] is not True:
                raise self.error("protocol", "out let requires immutable=true", node)
            cursor = self._token(node, cursor, b"out")
            cursor = self._token(node, cursor, b"let" if node.get("immutable") else b"var")
            cursor = self._child(node, span, cursor, node["name"])
        elif kind in {"definition", "function", "alias", "theorem", "lemma", "record", "distinct", "union", "inductive", "domain", "property"}:
            contracts = node.get("contracts")
            if node.get("cancel"):
                return  # These roles are refused by the mathematical consumer.
            if kind in {"theorem", "lemma"}:
                if not isinstance(contracts, list) or not contracts:
                    raise self.error("protocol", "theorem contracts must be a non-empty list", node)
                seen_ensures = False
                for item in contracts:
                    if not isinstance(item, dict) or item.get("kind") not in ("contract", "type_constraint"):
                        raise self.error("protocol", "theorem requires contract or type constraint nodes", node)
                    role = item.get("role") if item["kind"] == "contract" else "type_constraint"
                    if role == "ensures":
                        seen_ensures = True
                    elif seen_ensures or role not in ("decreases", "requires", "type_constraint"):
                        raise self.error(
                            "protocol",
                            "theorem contracts must be precontracts followed by ensures clauses",
                            node,
                        )
                if not seen_ensures:
                    raise self.error("protocol", "theorem requires at least one ensures clause", node)
                body = node["body"]
                if body is not None:
                    if not isinstance(body, dict) or body.get("kind") not in {"block", "proof_by"}:
                        raise self.error("protocol", "theorem requires a block or proof-by body", node)
                    if body["kind"] == "proof_by":
                        if sum(item.get("role") == "ensures" for item in contracts) != 1:
                            raise self.error("protocol", "proof by requires exactly one ensures clause", node)
                        justification = body.get("value")
                        if not isinstance(justification, dict) or justification.get("kind") == "block":
                            raise self.error("protocol", "proof by requires an expression or explicit witness", body)
                        self._check_by_justification(justification, body)
            elif kind in {"record", "distinct"} and contracts:
                allowed = ("contract", "effects") if kind == "record" else ("contract",)
                if not isinstance(contracts, list) or any(
                    not isinstance(item, dict) or item.get("kind") not in allowed
                    for item in contracts
                ):
                    raise self.error("protocol", f"{kind} contracts must be contract nodes", node)
                if any(item["kind"] == "contract" and item.get("role") != "invariant" for item in contracts):
                    return
            elif contracts and (
                kind not in {"definition", "function"}
                or not isinstance(contracts, list)
                or any(
                    not isinstance(item, dict)
                    or (
                        item.get("kind") not in ("effects", "type_constraint")
                        and (
                            item.get("kind") != "contract"
                            or item.get("role") not in {"decreases", "requires", "ensures", "restores"}
                        )
                    )
                    for item in contracts
                )
            ):
                return
            modifiers = node["modifiers"]
            if not isinstance(modifiers, list) or any(not isinstance(item, str) for item in modifiers):
                raise self.error("protocol", "declaration modifiers must be a name list", node)
            for modifier in modifiers:
                cursor = self._token(node, cursor, cast("str", modifier).encode())
            if kind not in {"function", "property"}:
                cursor = self._token(node, cursor, kind.encode())
            if kind in {"definition", "function", "property"}:
                cursor = self._child(node, span, cursor, node["type" if kind == "property" else "result"])
            cursor = self._child(node, span, cursor, node["name"])
            if kind != "property":
                cursor = self._generics(node, span, cursor)
            if kind == "distinct":
                cursor = self._token(node, cursor, b"=")
                cursor = self._child(node, span, cursor, node["type"])
            if kind not in {"alias", "distinct", "property", "union", "inductive", "domain"}:
                if kind == "record":
                    after_generics = trivia_end(self.source, cursor, block_comments=True)
                    if self.source[after_generics:after_generics + 1] == b"(":
                        cursor = self._list(node, span, cursor, node["parameters"])
                    elif node["parameters"]:
                        raise self.error("protocol", "record parameters require parentheses", node)
                else:
                    cursor = self._list(node, span, cursor, node["parameters"])
            if contracts and isinstance(contracts, list):
                for contract_item in contracts:
                    cursor = self._child(node, span, cursor, contract_item)
            if kind in {"theorem", "lemma"}:
                if node["body"] is not None:
                    cursor = self._token(node, cursor, b"proof")
                    cursor = self._child(node, span, cursor, node["body"])
                else:
                    cursor = self._token(node, cursor, b";")
            elif kind in {"record", "distinct"}:
                after = trivia_end(self.source, cursor, block_comments=True)
                if self.source[after:after + 1] == b"{":
                    self._sequence_envelope(node, span, "declarations", after + 1, b"}")
                    return
                if node["declarations"]:
                    raise self.error("protocol", f"semicolon {kind} tail cannot carry member declarations", node)
                cursor = self._token(node, cursor, b";")
            elif kind in {"union", "inductive"}:
                constructors = node["constructors"]
                if (not isinstance(constructors, list)
                        or any(not isinstance(item, dict) or item.get("kind") != "constructor" for item in constructors)):
                    raise self.error("protocol", f"{kind} requires constructor children", node)
                cursor = self._token(node, cursor, b"{")
                self._sequence_envelope(node, span, "constructors", cursor, b"}")
                return
            elif kind == "domain":
                entries = node["entries"]
                if (not isinstance(entries, list)
                        or any(not isinstance(item, dict) or item.get("kind") != "domain_entry" for item in entries)):
                    raise self.error("protocol", "domain requires domain_entry children", node)
                cursor = self._token(node, cursor, b"{")
                self._sequence_envelope(node, span, "entries", cursor, b"}")
                return
            elif kind == "definition" and isinstance(value := node["value"], dict) and value.get("kind") == "block":
                cursor = self._child(node, span, cursor, value)
            elif kind in {"alias", "definition", "property"}:
                cursor = self._token(node, cursor, b"=" if kind == "alias" else b"=>")
                cursor = self._child(node, span, cursor, node["type"] if kind == "alias" else node["value"])
                cursor = self._token(node, cursor, b";")
            elif node["body"] is None:
                cursor = self._token(node, cursor, b";")
            else:
                cursor = self._child(node, span, cursor, node["body"])
        elif kind == "view":
            modifiers = node["modifiers"]
            if not isinstance(modifiers, list) or any(not isinstance(item, str) for item in modifiers):
                raise self.error("protocol", "view modifiers must be a name list", node)
            for modifier in modifiers:
                cursor = self._token(node, cursor, cast("str", modifier).encode())
            cursor = self._token(node, cursor, b"view")
            cursor = self._child(node, span, cursor, node["name"])
            cursor = self._token(node, cursor, b"=")
            parts = node["parts"]
            if not isinstance(parts, list) or not parts or any(
                not isinstance(part, dict) or part.get("kind") != "view_part" for part in parts
            ):
                raise self.error("protocol", "view requires a nonempty list of view parts", node)
            for index, part in enumerate(parts):
                if index:
                    cursor = self._token(node, cursor, b",")
                cursor = self._child(node, span, cursor, part)
            cursor = self._token(node, cursor, b";")
        elif kind == "view_part":
            if not isinstance(node["grows"], bool):
                raise self.error("protocol", "invalid view part growth flag", node)
            cursor = self._child(node, span, cursor, node["value"])
            if node["grows"]:
                cursor = self._token(node, cursor, b"grows")
        elif kind == "domain_entry":
            role = node["role"]
            if role not in {"carrier", "zero", "one", "add", "mul", "admits", "interpret", "laws"}:
                raise self.error("protocol", f"unsupported domain_entry role '{role}'", node)
            cursor = self._token(node, cursor, cast("str", role).encode())
            cursor = self._child(node, span, cursor, node["value"])
            cursor = self._token(node, cursor, b";")
        elif kind in {"interface", "impl"}:
            modifiers = node["modifiers"]
            if not isinstance(modifiers, list) or any(not isinstance(item, str) for item in modifiers):
                raise self.error("protocol", "declaration modifiers must be a name list", node)
            for modifier in modifiers:
                cursor = self._token(node, cursor, cast("str", modifier).encode())
            cursor = self._token(node, cursor, kind.encode())
            if kind == "interface":
                cursor = self._child(node, span, cursor, node["name"])
                cursor = self._generics(node, span, cursor)
            else:
                cursor = self._generics(node, span, cursor)
                cursor = self._child(node, span, cursor, node["target"])
                cursor = self._token(node, cursor, b":")
                cursor = self._child(node, span, cursor, node["interface"])
            contracts = node["contracts"]
            if not isinstance(contracts, list) or any(
                not isinstance(item, dict) or item.get("kind") not in ("contract", "type_constraint")
                for item in contracts
            ):
                raise self.error("protocol", f"{kind} requires contract or type constraint nodes", node)
            for contract_item in contracts:
                cursor = self._child(node, span, cursor, contract_item)
            cursor = self._token(node, cursor, b"{")
            self._sequence_envelope(node, span, "declarations", cursor, b"}")
            return
        elif kind == "associated_type":
            modifiers = node["modifiers"]
            if not isinstance(modifiers, list) or any(not isinstance(item, str) for item in modifiers):
                raise self.error("protocol", "declaration modifiers must be a name list", node)
            for modifier in modifiers:
                cursor = self._token(node, cursor, cast("str", modifier).encode())
            cursor = self._token(node, cursor, b"type")
            cursor = self._child(node, span, cursor, node["name"])
            cursor = self._generics(node, span, cursor)
            if node["kind_annotation"] is not None:
                cursor = self._token(node, cursor, b":")
                cursor = self._child(node, span, cursor, node["kind_annotation"])
            contracts = node["contracts"]
            if not isinstance(contracts, list) or any(
                not isinstance(item, dict) or item.get("kind") not in ("contract", "type_constraint")
                for item in contracts
            ):
                raise self.error("protocol", "associated_type requires contract or type constraint nodes", node)
            for contract_item in contracts:
                cursor = self._child(node, span, cursor, contract_item)
            if node["definition"] is not None:
                cursor = self._token(node, cursor, b"=")
                cursor = self._child(node, span, cursor, node["definition"])
            cursor = self._token(node, cursor, b";")
        elif kind == "constructor":
            if node.get("contracts"):
                return
            cursor = self._child(node, span, cursor, node["name"])
            parameters = node["parameters"]
            if not isinstance(parameters, list):
                raise self.error("protocol", "constructor parameters must be a child list", node)
            if parameters:
                cursor = self._list(node, span, cursor, parameters)
            else:
                after_name = trivia_end(self.source, cursor, block_comments=True)
                if self.source[after_name:after_name + 1] == b"(":
                    raise self.error("protocol", "nullary constructor declaration omits '()'", node)
            if node["result"] is not None:
                cursor = self._token(node, cursor, b":")
                cursor = self._child(node, span, cursor, node["result"])
            cursor = self._token(node, cursor, b";")
        elif kind in {"let", "var", "typed_local", "parameter", "lambda_parameter", "generic_parameter"}:
            if kind == "generic_parameter":
                if node["mode"] == "ghost":
                    cursor = self._token(node, cursor, b"ghost")
                    cursor = self._child(node, span, cursor, node["type"])
                elif node["mode"] == "region":
                    cursor = self._token(node, cursor, b"region")
                elif node["mode"] == "grade":
                    cursor = self._token(node, cursor, b"grade")
                elif node["mode"] != "type":
                    return
                cursor = self._child(node, span, cursor, node["name"])
                if node["mode"] == "grade" or (node["mode"] == "type" and node["type"] is not None):
                    cursor = self._token(node, cursor, b":")
                    cursor = self._child(node, span, cursor, node["type"])
            else:
                if kind in {"let", "var"}:
                    cursor = self._token(node, cursor, kind.encode())
                if kind in {"parameter", "lambda_parameter"} and node.get("const", False):
                    cursor = self._token(node, cursor, b"const")
                if node["type"] is not None:
                    cursor = self._child(node, span, cursor, node["type"])
                if node["name"] is not None:
                    cursor = self._child(node, span, cursor, node["name"])
                if node["grade"] is not None:
                    cursor = self._token(node, cursor, b"@")
                    cursor = self._child(node, span, cursor, node["grade"])
                if kind in {"let", "var", "typed_local"}:
                    cursor = self._token(node, cursor, b"=")
                    cursor = self._child(node, span, cursor, node["value"])
                    if cursor < span[1]:
                        cursor = self._token(node, cursor, b";")
        elif kind in {"let_pattern", "var_pattern"}:
            pattern = node["pattern"]
            if (not isinstance(pattern, dict)
                    or pattern.get("kind") not in {
                        "unit_pattern", "group_pattern", "tuple_pattern",
                        "constructor_pattern", "pin_pattern", "as_pattern",
                    }):
                raise self.error("protocol", f"{kind} requires a parenthesized or constructor pattern", node)
            cursor = self._token(node, cursor, b"var" if kind == "var_pattern" else b"let")
            cursor = self._child(node, span, cursor, pattern)
            cursor = self._token(node, cursor, b"=")
            cursor = self._child(node, span, cursor, node["value"])
            if cursor < span[1]:
                cursor = self._token(node, cursor, b";")
        elif kind in {"let_else", "var_else"}:
            pattern = node["pattern"]
            if (not isinstance(pattern, dict)
                    or pattern.get("kind") not in {
                        "unit_pattern", "group_pattern", "tuple_pattern",
                        "constructor_pattern", "pin_pattern", "as_pattern",
                    }):
                raise self.error("protocol", f"{kind} requires a parenthesized or constructor pattern", node)
            if not isinstance(node["else"], dict) or node["else"].get("kind") != "block":
                raise self.error("protocol", f"{kind} requires a block else branch", node)
            cursor = self._token(node, cursor, b"var" if kind == "var_else" else b"let")
            cursor = self._child(node, span, cursor, pattern)
            cursor = self._token(node, cursor, b"=")
            cursor = self._child(node, span, cursor, node["value"])
            cursor = self._token(node, cursor, b"else")
            cursor = self._child(node, span, cursor, node["else"])
        elif kind == "assignment":
            op = node["operator"]
            if not isinstance(op, dict) or op.get("text") not in _ASSIGN_OPERATORS:
                raise self.error("protocol", "assignment operator differs from source", node)
            for field in ("target", "operator", "value"):
                cursor = self._child(node, span, cursor, node[field])
            cursor = self._token(node, cursor, b";")
        elif kind == "foreach":
            if not isinstance(node["range"], dict) or node["range"].get("kind") != "range":
                raise self.error("protocol", "foreach requires a range node", node)
            contracts = node["contracts"]
            if (not isinstance(contracts, list)
                    or any(not isinstance(item, dict) or item.get("kind") != "contract" for item in contracts)):
                raise self.error("protocol", "foreach contracts must be contract nodes", node)
            if not isinstance(node["body"], dict) or node["body"].get("kind") != "block":
                raise self.error("protocol", "foreach requires a block body", node)
            cursor = self._token(node, cursor, b"foreach")
            cursor = self._token(node, cursor, b"(")
            cursor = self._token(node, cursor, b"let")
            cursor = self._child(node, span, cursor, node["name"])
            if node.get("grade") is not None:
                cursor = self._token(node, cursor, b"@")
                cursor = self._child(node, span, cursor, node["grade"])
            cursor = self._token(node, cursor, b"in")
            cursor = self._child(node, span, cursor, node["range"])
            cursor = self._token(node, cursor, b")")
            for contract_item in contracts:
                cursor = self._child(node, span, cursor, contract_item)
            cursor = self._child(node, span, cursor, node["body"])
        elif kind == "foreach_collection":
            contracts = node["contracts"]
            if (not isinstance(contracts, list)
                    or any(not isinstance(item, dict) or item.get("kind") != "contract" for item in contracts)):
                raise self.error("protocol", "foreach_collection contracts must be contract nodes", node)
            if not isinstance(node["body"], dict) or node["body"].get("kind") != "block":
                raise self.error("protocol", "foreach_collection requires a block body", node)
            cursor = self._token(node, cursor, b"foreach")
            cursor = self._token(node, cursor, b"(")
            mode = cast("str", node["mode"])
            if mode == "value":
                after = trivia_end(self.source, cursor, block_comments=True)
                if node["type"] is None or (
                    self.source[after:after + 3] == b"let"
                    and not self._word(self.source[after + 3:after + 4])
                ):
                    cursor = self._token(node, cursor, b"let")
            else:
                cursor = self._token(node, cursor, mode.encode())
            if node["type"] is not None:
                cursor = self._child(node, span, cursor, node["type"])
            cursor = self._child(node, span, cursor, node["name"])
            if node.get("grade") is not None:
                cursor = self._token(node, cursor, b"@")
                cursor = self._child(node, span, cursor, node["grade"])
            if "index" in node:
                index = node["index"]
                if (not isinstance(index, dict) or not isinstance(name := index.get("text"), str)
                        or "." in name or not _IDENTIFIER.fullmatch(name)):
                    raise self.error("protocol", "collection index requires an unqualified name", node)
                cursor = self._token(node, cursor, b",")
                cursor = self._token(node, cursor, b"let")
                cursor = self._child(node, span, cursor, index)
            cursor = self._token(node, cursor, b"in")
            cursor = self._child(node, span, cursor, node["collection"])
            cursor = self._token(node, cursor, b")")
            for contract_item in contracts:
                cursor = self._child(node, span, cursor, contract_item)
            cursor = self._child(node, span, cursor, node["body"])
        elif kind == "while":
            contracts = node["contracts"]
            if (not isinstance(contracts, list)
                    or any(not isinstance(item, dict) or item.get("kind") != "contract" for item in contracts)):
                raise self.error("protocol", "while contracts must be contract nodes", node)
            if not isinstance(node["body"], dict) or node["body"].get("kind") != "block":
                raise self.error("protocol", "while requires a block body", node)
            cursor = self._token(node, cursor, b"while")
            cursor = self._token(node, cursor, b"(")
            cursor = self._child(node, span, cursor, node["condition"])
            cursor = self._token(node, cursor, b")")
            for contract_item in contracts:
                cursor = self._child(node, span, cursor, contract_item)
            cursor = self._child(node, span, cursor, node["body"])
        elif kind == "open_invariant":
            resources = node["resources"]
            if not isinstance(resources, list) or not resources:
                raise self.error("protocol", "open requires a non-empty resource list", node)
            if not isinstance(node["body"], dict) or node["body"].get("kind") != "block":
                raise self.error("protocol", "open requires a block body", node)
            cursor = self._token(node, cursor, b"open")
            cursor = self._list(node, span, cursor, resources)
            lifts = node["lifts"]
            if not isinstance(lifts, list) or not lifts:
                raise self.error("protocol", "open lifts must be a non-empty identifier list", node)
            cursor = self._token(node, cursor, b"lifts")
            for index, item in enumerate(lifts):
                if index:
                    cursor = self._token(node, cursor, b",")
                cursor = self._child(node, span, cursor, item)
            after_lifts = trivia_end(self.source, cursor, block_comments=True)
            if self.source[after_lifts:after_lifts + 1] == b",":
                cursor = after_lifts + 1
            cursor = self._child(node, span, cursor, node["body"])
        elif kind == "effects_block":
            values = node["values"]
            if not isinstance(values, list) or not values:
                raise self.error("protocol", "effect block requires a non-empty list", node)
            if not isinstance(node["body"], dict) or node["body"].get("kind") != "block":
                raise self.error("protocol", "effect block requires a block body", node)
            cursor = self._token(node, cursor, b"effect")
            cursor = self._list(node, span, cursor, values)
            cursor = self._child(node, span, cursor, node["body"])
        elif kind == "effect_set":
            modifiers = node.get("modifiers", [])
            if not isinstance(modifiers, list) or any(not isinstance(item, str) for item in modifiers):
                raise self.error("protocol", "declaration modifiers must be a name list", node)
            for modifier in modifiers:
                cursor = self._token(node, cursor, cast("str", modifier).encode())
            cursor = self._token(node, cursor, b"effect")
            cursor = self._child(node, span, cursor, node["name"])
            cursor = self._token(node, cursor, b"=")
            cursor = self._child(node, span, cursor, node["value"])
            if node.get("canceled_by") is not None:
                cursor = self._token(node, cursor, b"canceled")
                cursor = self._token(node, cursor, b"by")
                cursor = self._child(node, span, cursor, node["canceled_by"])
            cursor = self._token(node, cursor, b";")
        elif kind == "return":
            cursor = self._token(node, cursor, b"return")
            if node["value"] is not None:
                cursor = self._child(node, span, cursor, node["value"])
            cursor = self._token(node, cursor, b";")
        elif kind == "calc":
            cursor = self._token(node, cursor, b"calc")
            cursor = self._token(node, cursor, b"{")
            cursor = self._child(node, span, cursor, node["start"])
            cursor = self._token(node, cursor, b";")
            steps = node["steps"]
            if not isinstance(steps, list) or not steps:
                raise self.error("protocol", "calc requires at least one step", node)
            step_operators: list[object] = []
            for step in steps:
                if not isinstance(step, dict) or step.get("kind") != "calc_step":
                    raise self.error("protocol", "calc requires comparison steps", node)
                step_operators.append(step.get("operator"))
                cursor = self._child(node, span, cursor, step)
            self._check_chain(node, step_operators)
            cursor = self._token(node, cursor, b"}")
        elif kind in {"assert", "calc_step"}:
            if kind == "assert":
                cursor = self._token(node, cursor, b"assert")
            else:
                cursor = self._child(node, span, cursor, node["operator"])
            cursor = self._child(node, span, cursor, node["value"])
            if node["by"] is not None:
                self._check_by_justification(node["by"], node)
                cursor = self._token(node, cursor, b"by")
                cursor = self._child(node, span, cursor, node["by"])
                if not isinstance(node["by"], dict) or node["by"].get("kind") != "block":
                    cursor = self._token(node, cursor, b";")
            else:
                cursor = self._token(node, cursor, b";")
        elif kind == "witness":
            cursor = self._token(node, cursor, b"witness")
            cursor = self._list(node, span, cursor, [node["value"]])
        elif kind == "proof":
            if not isinstance(node["body"], dict) or node["body"].get("kind") != "block":
                raise self.error("protocol", "proof statement requires a block body", node)
            cursor = self._token(node, cursor, b"proof")
            cursor = self._child(node, span, cursor, node["body"])
        elif kind in {"if", "if_expression"}:
            cursor = self._token(node, cursor, b"if")
            cursor = self._token(node, cursor, b"(")
            cursor = self._child(node, span, cursor, node["condition"])
            cursor = self._token(node, cursor, b")")
            cursor = self._child(node, span, cursor, node["then"])
            if kind == "if_expression" or node["else"] is not None:
                if node["else"] is None:
                    raise self.error("protocol", "if_expression requires an else branch", node)
                cursor = self._token(node, cursor, b"else")
                cursor = self._child(node, span, cursor, node["else"])
        elif kind in {"match", "match_expression"}:
            cursor = self._token(node, cursor, b"match")
            cursor = self._token(node, cursor, b"(")
            cursor = self._child(node, span, cursor, node["value"])
            cursor = self._token(node, cursor, b")")
            if node["motive"] is not None:
                if not isinstance(node["motive"], dict) or node["motive"].get("kind") != "match_motive":
                    raise self.error("protocol", "match motive must be a match_motive node", node)
                cursor = self._child(node, span, cursor, node["motive"])
            cases = node["cases"]
            expected_case = "expression_case" if kind == "match_expression" else "case"
            if (not isinstance(cases, list)
                    or any(not isinstance(item, dict) or item.get("kind") != expected_case for item in cases)):
                raise self.error("protocol", f"{kind} requires {expected_case} children", node)
            if kind == "match_expression":
                cursor = self._list(node, span, cursor, cases, b"{", b"}")
            else:
                cursor = self._token(node, cursor, b"{")
                for item in cases:
                    cursor = self._child(node, span, cursor, item)
                    after = trivia_end(self.source, cursor, block_comments=True)
                    if self.source[after:after + 1] == b",":
                        cursor = after + 1
                cursor = self._token(node, cursor, b"}")
        elif kind == "case":
            if not isinstance(node["pattern"], dict) or node["pattern"].get("kind") not in _ARM_PATTERNS:
                raise self.error("protocol", "match arm requires a pattern node", node)
            cursor = self._child(node, span, cursor, node["pattern"])
            if "guard" in node:
                cursor = self._token(node, cursor, b"when")
                cursor = self._child(node, span, cursor, node["guard"])
            cursor = self._token(node, cursor, b"=>")
            self._sequence_envelope(node, span, "statements", cursor)
            return
        elif kind == "expression_case":
            if not isinstance(node["pattern"], dict) or node["pattern"].get("kind") not in _ARM_PATTERNS:
                raise self.error("protocol", "match arm requires a pattern node", node)
            cursor = self._child(node, span, cursor, node["pattern"])
            if "guard" in node:
                cursor = self._token(node, cursor, b"when")
                cursor = self._child(node, span, cursor, node["guard"])
            cursor = self._token(node, cursor, b"=>")
            cursor = self._child(node, span, cursor, node["value"])
        elif kind == "match_motive":
            cursor = self._token(node, cursor, b"as")
            cursor = self._child(node, span, cursor, node["name"])
            if node.get("grade") is not None:
                cursor = self._token(node, cursor, b"@")
                cursor = self._child(node, span, cursor, node["grade"])
            cursor = self._token(node, cursor, b":")
            cursor = self._child(node, span, cursor, node["type"])
        elif kind == "wildcard_pattern":
            if self._word(self.source[span[0] - 1:span[0]]):
                raise self.error("protocol", "wildcard pattern splits a source token", node)
            cursor = self._token(node, cursor, b"_")
        elif kind == "binding_pattern":
            name = node["name"]
            if (not isinstance(name, dict) or not isinstance(name.get("text"), str)
                    or not name["text"] or name["text"] == "_" or "." in name["text"]
                    or ("A" <= name["text"][0] <= "Z")):
                raise self.error("protocol", "binding_pattern requires a lowercase or '_' non-wildcard unqualified name", node)
            cursor = self._child(node, span, cursor, name)
            if node.get("grade") is not None:
                cursor = self._token(node, cursor, b"@")
                cursor = self._child(node, span, cursor, node["grade"])
        elif kind == "as_pattern":
            inner = node["pattern"]
            if not isinstance(inner, dict) or inner.get("kind") not in _PATTERN_KINDS:
                raise self.error("protocol", "as_pattern requires a pattern child", node)
            name = node["name"]
            if (not isinstance(name, dict) or not isinstance(name.get("text"), str)
                    or not name["text"] or name["text"] == "_" or "." in name["text"]
                    or ("A" <= name["text"][0] <= "Z")):
                raise self.error("protocol", "as_pattern requires a lowercase or '_' non-wildcard unqualified name", node)
            cursor = self._child(node, span, cursor, inner)
            cursor = self._token(node, cursor, b"as")
            cursor = self._child(node, span, cursor, name)
            if node.get("grade") is not None:
                cursor = self._token(node, cursor, b"@")
                cursor = self._child(node, span, cursor, node["grade"])
        elif kind in {"constructor_pattern", "grouped_pattern"}:
            names = node["names"] if kind == "grouped_pattern" else [node["name"]]
            if not isinstance(names, list) or (kind == "grouped_pattern" and len(names) < 2):
                raise self.error("protocol", "grouped pattern requires at least two constructors", node)
            arguments = node["arguments"]
            for cname in names:
                if (not isinstance(cname, dict) or not isinstance(cname.get("text"), str)
                        or not cname["text"].rsplit(".", 1)[-1]
                        or not ("A" <= cname["text"].rsplit(".", 1)[-1][0] <= "Z")):
                    raise self.error("protocol", "constructor_pattern requires an uppercase constructor name", node)
            if (not isinstance(arguments, list)
                    or any(not isinstance(item, dict) or item.get("kind") not in _PATTERN_ARGUMENT_KINDS for item in arguments)):
                raise self.error("protocol", "constructor_pattern arguments must be pattern nodes", node)
            cursor = (self._list(node, span, cursor, names, b"{", b"}") if kind == "grouped_pattern"
                      else self._child(node, span, cursor, names[0]))
            if arguments:
                cursor = self._list(node, span, cursor, arguments)
        elif kind == "labeled_pattern":
            if not isinstance(node["pattern"], dict) or node["pattern"].get("kind") not in _PATTERN_KINDS:
                raise self.error("protocol", "labeled_pattern requires a pattern child", node)
            cursor = self._child(node, span, cursor, node["label"])
            cursor = self._token(node, cursor, b":")
            cursor = self._child(node, span, cursor, node["pattern"])
        elif kind == "binary":
            op = node["operator"]
            if not isinstance(op, dict) or op.get("text") not in _OPERATORS:
                raise self.error("protocol", "binary operator differs from source", node)
            for field in ("left", "operator", "right"):
                cursor = self._child(node, span, cursor, node[field])
        elif kind == "comparison_chain":
            operands = node["operands"]
            operators = node["operators"]
            if (not isinstance(operands, list) or not isinstance(operators, list)
                    or len(operators) < 2 or len(operands) != len(operators) + 1):
                raise self.error("protocol", "comparison_chain arity is invalid", node)
            self._check_chain(node, operators)
            cursor = self._child(node, span, cursor, operands[0])
            for op, rhs in zip(operators, operands[1:], strict=True):
                cursor = self._child(node, span, cursor, op)
                cursor = self._child(node, span, cursor, rhs)
        elif kind == "not_pattern":
            if not _closed_pattern(node["pattern"]):
                raise self.error("protocol", "negated patterns must not introduce bindings", node)
            cursor = self._token(node, cursor, b"not")
            cursor = self._child(node, span, cursor, node["pattern"])
        elif kind == "or_pattern":
            patterns = node["patterns"]
            if (not isinstance(patterns, list) or len(patterns) < 2
                    or any(not isinstance(p, dict) or p.get("kind") not in _ARM_ALTERNATIVES for p in patterns)):
                raise self.error("protocol", "alternative patterns require at least two patterns", node)
            for index, pattern in enumerate(patterns):
                if index:
                    cursor = self._token(node, cursor, b"or")
                cursor = self._child(node, span, cursor, pattern)
        elif kind == "is":
            if not isinstance(node["pattern"], dict) or node["pattern"].get("kind") not in (_PATTERN_KINDS | {"not_pattern"}):
                raise self.error("protocol", "is expression requires a pattern child", node)
            cursor = self._child(node, span, cursor, node["value"])
            cursor = self._token(node, cursor, b"is")
            cursor = self._child(node, span, cursor, node["pattern"])
        elif kind == "with_expression":
            updates = node["updates"]
            if (not isinstance(updates, list) or not updates
                    or any(not isinstance(item, dict) or item.get("kind") != "field_update" for item in updates)):
                raise self.error("protocol", "with_expression requires nonempty field_update children", node)
            cursor = self._child(node, span, cursor, node["value"])
            cursor = self._token(node, cursor, b"with")
            cursor = self._list(node, span, cursor, updates, b"{", b"}")
        elif kind in {"group", "group_type", "group_pattern", "operator"}:
            cursor = self._token(node, cursor, b"(")
            field = {"group": "value", "group_type": "type", "group_pattern": "pattern", "operator": "name"}[kind]
            if kind == "group_pattern" and (not isinstance(node["pattern"], dict) or node["pattern"].get("kind") not in _PATTERN_KINDS):
                raise self.error("protocol", "group_pattern requires a pattern child", node)
            cursor = self._child(node, span, cursor, node[field])
            cursor = self._token(node, cursor, b")")
        elif kind in {"tuple", "tuple_type", "tuple_pattern"}:
            field = {"tuple": "values", "tuple_type": "types", "tuple_pattern": "patterns"}[kind]
            components = node[field]
            if not isinstance(components, list) or len(components) < 2:
                raise self.error("protocol", f"{kind} requires at least two components", node)
            if kind == "tuple_pattern" and any(
                not isinstance(item, dict) or item.get("kind") not in _PATTERN_KINDS for item in components
            ):
                raise self.error("protocol", "tuple_pattern requires pattern children", node)
            cursor = self._list(node, span, cursor, components)
        elif kind == "type":
            cursor = self._child(node, span, cursor, node["name"])
            values = node["arguments"]
            if not isinstance(values, list):
                raise self.error("protocol", "type arguments must be a child list", node)
            if values:
                cursor = self._list(node, span, cursor, values, b"<", b">")
        elif kind == "function_type":
            cursor = self._token(node, cursor, cast("str", node["mode"]).encode())
            cursor = self._generics(node, span, cursor)
            cursor = self._list(node, span, cursor, node["parameters"])
            cursor = self._token(node, cursor, b"->")
            cursor = self._child(node, span, cursor, node["result"])
            if (captures := node["captures"]) is not None:
                if not isinstance(captures, dict) or captures.get("kind") != "capture":
                    raise self.error("protocol", "callable captures require a capture node", node)
                cursor = self._child(node, span, cursor, captures)
            effects = node["effects"]
            if not isinstance(effects, list):
                raise self.error("protocol", "callable effects require a child list", node)
            if effects:
                cursor = self._token(node, cursor, b"~>")
                first = trivia_end(self.source, cursor, block_comments=True)
                if self.source.startswith(b"(", first):
                    cursor = self._list(node, span, cursor, effects)
                elif len(effects) == 1 and isinstance(effects[0], dict) and effects[0].get("kind") == "type":
                    cursor = self._child(node, span, cursor, effects[0])
                else:
                    raise self.error("protocol", "ungrouped callable effect must be a named type", node)
            if node["contracts"]:
                clauses = node["contracts"]
                if not isinstance(clauses, list) or any(
                    not isinstance(clause, dict) or clause.get("kind") not in ("contract", "effects")
                    for clause in clauses
                ):
                    raise self.error("protocol", "callable type requires contract nodes", node)
                cursor = self._token(node, cursor, b"with")
                cursor = self._token(node, cursor, b"{")
                for clause in clauses:
                    cursor = self._child(node, span, cursor, clause)
                    cursor = self._token(node, cursor, b";")
                cursor = self._token(node, cursor, b"}")
        elif kind == "generic_application":
            cursor = self._child(node, span, cursor, node["value"])
            if not node["arguments"]:
                raise self.error("protocol", "generic application requires nonempty arguments", node)
            cursor = self._list(node, span, cursor, node["arguments"], b"<", b">")
            if self.source[cursor:cursor + 1] == b"=":
                raise self.error("protocol", "generic application requires a standalone '>' token", node)
            following = trivia_end(self.source, cursor, block_comments=True)
            if following < 0 or _GENERIC_APPLICATION_FOLLOW.match(self.source, following) is None:
                raise self.error("protocol", "generic application has an invalid following token", node)
        elif kind == "let_expression":
            binding = node["binding"]
            if not isinstance(binding, dict) or binding.get("kind") not in {"let", "typed_local", "let_pattern"}:
                raise self.error("protocol", "let_expression requires a local binding", node)
            cursor = self._child(node, span, cursor, binding)
            if self.source[cursor - 1:cursor] == b";":
                raise self.error("protocol", "let_expression binding cannot carry a statement semicolon", node)
            cursor = self._token(node, cursor, b"in")
            cursor = self._child(node, span, cursor, node["body"])
        elif kind == "quantifier":
            cursor = self._token(node, cursor, cast("str", node["quantifier"]).encode())
            cursor = self._list(node, span, cursor, node["parameters"])
            if "guard" in node:
                cursor = self._token(node, cursor, b"when")
                cursor = self._child(node, span, cursor, node["guard"])
            cursor = self._token(node, cursor, b"=>")
            cursor = self._child(node, span, cursor, node["value"])
        elif kind == "contract":
            if "name" in node:
                label = node["name"]
                if (node["role"] not in {"requires", "ensures", "restores", "invariant"}
                        or not isinstance(label, dict) or not isinstance(text := label.get("text"), str)
                        or "." in text or not _IDENTIFIER.fullmatch(text)):
                    raise self.error("protocol", "invalid contract clause name", node)
            if node["role"] not in {"decreases", "requires", "ensures", "restores", "invariant"}:
                return
            cursor = self._token(node, cursor, cast("str", node["role"]).encode())
            if "name" in node:
                cursor = self._child(node, span, cursor, node["name"])
                cursor = self._token(node, cursor, b":")
            cursor = self._child(node, span, cursor, node["value"])
        elif kind == "unchanged":
            if (not isinstance(node["values"], list) or not node["values"]
                    or any(not isinstance(value, dict) or "kind" not in value for value in node["values"])):
                raise self.error("protocol", "unchanged requires a nonempty expression list", node)
            cursor = self._token(node, cursor, b"unchanged")
            cursor = self._list(node, span, cursor, node["values"])
        elif kind == "type_constraint":
            parameter = node["parameter"]
            spelling = parameter.get("text") if isinstance(parameter, dict) else None
            if not isinstance(spelling, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", spelling):
                raise self.error("protocol", "type constraint requires an unqualified parameter name", node)
            bounds = node["bounds"]
            if not isinstance(bounds, list) or not bounds or any(
                not isinstance(bound, dict) or bound.get("kind") != "type" for bound in bounds
            ):
                raise self.error("protocol", "type constraint requires named interface bounds", node)
            cursor = self._token(node, cursor, b"where")
            cursor = self._child(node, span, cursor, parameter)
            cursor = self._token(node, cursor, b":")
            for index, bound in enumerate(bounds):
                if index:
                    cursor = self._token(node, cursor, b",")
                cursor = self._child(node, span, cursor, bound)
        elif kind == "modified_type":
            modifier = cast("str", node["modifier"])
            if modifier == "shared_ref":
                cursor = self._token(node, cursor, b"shared")
                cursor = self._token(node, cursor, b"ref")
            else:
                cursor = self._token(node, cursor, modifier.encode())
            if node.get("lifetime") is not None:
                cursor = self._child(node, span, cursor, node["lifetime"])
            cursor = self._child(node, span, cursor, node["type"])
        elif kind == "lifetime":
            after_lt = trivia_end(self.source, cursor, block_comments=True)
            if self.source[after_lt:after_lt + 1] == b"<":
                cursor = self._token(node, cursor, b"<")
                cursor = self._child(node, span, cursor, node["name"])
                cursor = self._token(node, cursor, b">")
            else:
                cursor = self._child(node, span, cursor, node["name"])
        elif kind == "effects":
            values = node["values"]
            if not isinstance(values, list) or not values:
                raise self.error("protocol", "effects clause requires a non-empty list", node)
            cursor = self._token(node, cursor, b"~>")
            for index, value in enumerate(values):
                if index:
                    cursor = self._token(node, cursor, b",")
                cursor = self._child(node, span, cursor, value)
            after = trivia_end(self.source, cursor, block_comments=True)
            if self.source[after:after + 1] == b",":
                cursor = after + 1
        elif kind == "import":
            modifiers = node.get("modifiers", [])
            if not isinstance(modifiers, list) or modifiers:
                raise self.error("protocol", "import declarations cannot carry modifiers", node)
            cursor = self._token(node, cursor, b"import")
            cursor = self._child(node, span, cursor, node["name"])
            if "items" in node:
                items = node["items"]
                if "alias" in node or not isinstance(items, list) or not items or any(
                    not isinstance(item, dict) or item.get("kind") != "import_item" for item in items
                ):
                    raise self.error("protocol", "selective imports require a nonempty list of import items", node)
                cursor = self._list(node, span, cursor, items, b"{", b"}")
            elif "alias" in node:
                cursor = self._token(node, cursor, b"as")
                cursor = self._child(node, span, cursor, node["alias"])
            cursor = self._token(node, cursor, b";")
        elif kind == "import_item":
            cursor = self._child(node, span, cursor, node["name"])
            if node["alias"] is not None:
                cursor = self._token(node, cursor, b"as")
                cursor = self._child(node, span, cursor, node["alias"])
        else:
            return
        if cursor != span[1]:
            raise self.error("protocol", "syntax envelope leaves trailing source tokens uncovered", node)

    def _lambda_envelope(self, node: Node, span: tuple[int, int]) -> None:
        parameters = node["parameters"]
        body = node["body"]
        if not isinstance(parameters, list) or not isinstance(body, dict):
            raise self.error("protocol", "lambda has invalid parameters or body", node)
        body_span = self._span(body.get("span"), span)
        if body_span[1] != span[1]:
            raise self.error("protocol", "lambda body leaves trailing source tokens", node)
        cursor = span[0]
        parenthesized = self.source[cursor:cursor + 1] == b"("
        if parenthesized:
            cursor += 1
        elif len(parameters) != 1:
            raise self.error("protocol", "a bare lambda requires one parameter", node)
        for index, parameter in enumerate(parameters):
            if not isinstance(parameter, dict):
                raise self.error("protocol", "lambda has an invalid parameter", node)
            parameter_span = self._span(parameter.get("span"), span)
            if trivia_end(self.source, cursor, block_comments=True) != parameter_span[0]:
                raise self.error("protocol", "lambda parameter leaves source tokens uncovered", node)
            if not parenthesized and parameter.get("type") is not None:
                raise self.error("protocol", "a bare lambda parameter cannot carry a type", node)
            cursor = trivia_end(self.source, parameter_span[1], block_comments=True)
            if index != len(parameters) - 1:
                if self.source[cursor:cursor + 1] != b",":
                    raise self.error("protocol", "lambda parameter separator differs from source", node)
                cursor += 1
        cursor = trivia_end(self.source, cursor, block_comments=True)
        if parenthesized:
            if parameters and self.source[cursor:cursor + 1] == b",":
                cursor = trivia_end(self.source, cursor + 1, block_comments=True)
            if self.source[cursor:cursor + 1] != b")":
                raise self.error("protocol", "lambda parameter delimiter differs from source", node)
            cursor = trivia_end(self.source, cursor + 1, block_comments=True)
        if (self.source[cursor:cursor + 2] != b"=>"
                or trivia_end(self.source, cursor + 2, block_comments=True) != body_span[0]):
            raise self.error("protocol", "lambda arrow or body leaves source tokens uncovered", node)

    def _call_envelope(self, node: Node, span: tuple[int, int]) -> None:
        callee, arguments = node["callee"], node["arguments"]
        if not isinstance(callee, dict) or not isinstance(arguments, list):
            raise self.error("protocol", "call has invalid callee or arguments", node)
        callee_span = self._span(callee.get("span"), span)
        cursor = trivia_end(self.source, callee_span[1], block_comments=True)
        if callee_span[0] != span[0] or self.source[cursor:cursor + 1] != b"(":
            raise self.error("protocol", "call callee or opening differs from source", node)
        cursor += 1
        for index, argument in enumerate(arguments):
            if not isinstance(argument, dict) or argument.get("kind") != "argument":
                raise self.error("protocol", "call requires located argument wrappers", node)
            argument_span = self._span(argument.get("span"), span)
            if trivia_end(self.source, cursor, block_comments=True) != argument_span[0]:
                raise self.error("protocol", "call argument leaves source tokens uncovered", node)
            cursor = trivia_end(self.source, argument_span[1], block_comments=True)
            if index != len(arguments) - 1:
                if self.source[cursor:cursor + 1] != b",":
                    raise self.error("protocol", "call argument separator differs from source", node)
                cursor += 1
        cursor = trivia_end(self.source, cursor, block_comments=True)
        if arguments and self.source[cursor:cursor + 1] == b",":
            cursor = trivia_end(self.source, cursor + 1, block_comments=True)
        if self.source[cursor:cursor + 1] != b")" or cursor + 1 != span[1]:
            raise self.error("protocol", "call closing or argument list differs from source", node)

    def _constant_envelope(self, node: Node, span: tuple[int, int]) -> None:
        annotation, name, value = node["type"], node["name"], node["value"]
        if not all(isinstance(part, dict) for part in (annotation, name, value)):
            raise self.error("protocol", "constant requires a type, name and initializer", node)
        annotation_span = self._span(cast("Node", annotation).get("span"), span)
        name_span = self._span(cast("Node", name).get("span"), span)
        value_span = self._span(cast("Node", value).get("span"), span)
        modifiers = node.get("modifiers", [])
        if not isinstance(modifiers, list) or any(not isinstance(item, str) for item in modifiers):
            raise self.error("protocol", "constant modifiers must be a list of names", node)
        cursor = span[0]
        for spelling in (*modifiers, "const"):
            token = cast("str", spelling).encode()
            following = self.source[cursor + len(token):cursor + len(token) + 1]
            if (self.source[cursor:cursor + len(token)] != token
                    or following.isalnum() or following == b"_"):
                raise self.error("protocol", "constant keyword or modifiers differ from source", node)
            cursor = trivia_end(self.source, cursor + len(token), block_comments=True)
        if cursor != annotation_span[0]:
            raise self.error("protocol", "constant type leaves source tokens uncovered", node)
        if trivia_end(self.source, annotation_span[1], block_comments=True) != name_span[0]:
            raise self.error("protocol", "constant name leaves source tokens uncovered", node)
        cursor = trivia_end(self.source, name_span[1], block_comments=True)
        if (self.source[cursor:cursor + 1] != b"="
                or trivia_end(self.source, cursor + 1, block_comments=True) != value_span[0]):
            raise self.error("protocol", "constant initializer differs from source", node)
        cursor = trivia_end(self.source, value_span[1], block_comments=True)
        if self.source[cursor:cursor + 1] != b";" or cursor + 1 != span[1]:
            raise self.error("protocol", "constant terminator leaves source tokens uncovered", node)

    def _sequence_envelope(self, node: Node, span: tuple[int, int], role: str,
                           cursor: int, closing: bytes = b"") -> None:
        values = node[role]
        if not isinstance(values, list):
            raise self.error("protocol", f"{role} must be an ordered syntax list", node)
        for value in values:
            if not isinstance(value, dict):
                raise self.error("protocol", f"{role} contains an invalid syntax node", node)
            child_span = self._span(value.get("span"), span)
            if trivia_end(self.source, cursor, block_comments=True) != child_span[0]:
                raise self.error("protocol", f"{role} are reordered or leave source tokens uncovered", node)
            cursor = child_span[1]
        end = trivia_end(self.source, cursor, block_comments=True)
        if not closing and cursor <= span[1] <= end:
            return
        cursor = end
        if self.source[cursor:cursor + len(closing)] != closing or cursor + len(closing) != span[1]:
            raise self.error("protocol", f"{role} leave trailing source tokens uncovered", node)

    def visit(
        self, raw: object, parent: tuple[int, int], depth: int = 0,
        role: tuple[str, str] | None = None, *, allow_unchanged: bool = False, in_proof: bool = False,
    ) -> None:
        if depth > MAX_DEPTH or self.remaining <= 0:
            raise self.error("limit", "surface syntax exceeds elaboration bounds")
        self.remaining -= 1
        if isinstance(raw, list):
            names: set[str] = set()
            for value in raw:
                self.visit(value, parent, depth + 1, role, in_proof=in_proof)
                if (role and role[1] == "contracts" and isinstance(value, dict)
                        and value.get("kind") == "contract" and isinstance(label := value.get("name"), dict)):
                    text = cast("str", label["text"])
                    if text in names:
                        raise self.error("name", f"duplicate contract clause name '{text}'", label)
                    names.add(text)
            return
        if raw is None or isinstance(raw, (str, bool)):
            return
        if not isinstance(raw, dict):
            raise self.error("protocol", "unexpected syntax payload")
        node = cast("Node", raw)
        span = self._span(node.get("span"), parent)
        if "text" in node:
            text = node["text"]
            if text == "shared_ref" and self._is_shared_ref_span(span):
                if set(node) != {"text", "span"}:
                    raise self.error("protocol", "syntax identifier or operator differs from its source", node)
                return
            if set(node) != {"text", "span"} or not isinstance(text, str):
                raise self.error("protocol", "syntax identifier or operator differs from its source", node)
            is_name = _IDENTIFIER.fullmatch(text) or _HOLE_OR_LIFETIME.fullmatch(text)
            spelling = self.source[span[0]:span[1]]
            if (not (is_name or text in _OPERATORS or text in _ASSIGN_OPERATORS)
                    or (spelling != text.encode("ascii") and self._compact_name(spelling) != text)):
                raise self.error("protocol", "syntax identifier or operator differs from its source", node)
            if (is_name
                    and (self._word(self.source[span[0] - 1:span[0]])
                         or self._word(self.source[span[1]:span[1] + 1]))):
                raise self.error("protocol", "syntax identifier splits a source token", node)
            return
        kind = node.get("kind")
        if not isinstance(kind, str):
            raise self.error("protocol", "syntax node has no kind", node)
        if kind == "unchanged" and not allow_unchanged:
            raise self.error("protocol", "unchanged must be the complete ensures predicate", node)
        if (allow_unchanged and kind == "call" and isinstance(callee := node.get("callee"), dict)
                and callee.get("kind") == "name" and isinstance(name := callee.get("name"), dict)
                and name.get("text") == "unchanged"):
            raise self.error("protocol", "complete unchanged call requires the contextual ensures predicate", node)
        if self.synchronous_controls:
            if kind in {"handle", "rehandle", "resume", "dispose", "scope"}:
                self._token(node, span[0], kind.encode("ascii"))
                raise self.error("profile", f"the synchronous release excludes '{kind}'", node)
            if kind == "function" and isinstance(modifiers := node.get("modifiers"), list) and "async" in modifiers:
                cursor = span[0]
                for modifier in modifiers:
                    if not isinstance(modifier, str):
                        raise self.error("protocol", "invalid function modifier", node)
                    cursor = self._token(node, cursor, modifier.encode())
                    if modifier == "async":
                        raise self.error("profile", "the synchronous release excludes async functions",
                                         {"span": [cursor - len("async"), cursor]})
            if kind == "unary" and isinstance(op := node.get("operator"), dict) and op.get("text") in ("await", "spawn"):
                word = cast("str", op["text"])
                self._token(node, span[0], word.encode("ascii"))
                raise self.error("profile", f"the synchronous release excludes '{word}'", node)
        if kind == "calc" and not in_proof:
            raise self.error("type", "'calc' requires a proof block", node)
        if kind in {"or_pattern", "grouped_pattern"} and role not in {
            ("case", "pattern"), ("expression_case", "pattern"),
        } and not (kind == "grouped_pattern" and role == ("or_pattern", "patterns")):
            raise self.error("protocol", "alternative patterns require a match arm", node)
        if kind == "calc_step" and role != ("calc", "steps"):
            raise self.error("protocol", "calculation step requires a calc block", node)
        if kind == "witness" and role not in {("assert", "by"), ("calc_step", "by"), ("proof_by", "value")}:
            raise self.error("protocol", "witness syntax requires a direct proof justification", node)
        if kind == "proof_by" and role not in {("theorem", "body"), ("lemma", "body")}:
            raise self.error("protocol", "proof by requires a theorem or lemma body", node)
        fields = _FIELDS.get(kind)
        if fields is None:
            raise self.error("unsupported", f"'{kind}' is outside mathematical elaboration", node)
        optional = _OPTIONAL_FIELDS.get(kind)
        actual = set(node)
        if optional is not None:
            actual.difference_update(optional)
        if (actual != fields
                or ("const" in node and type(node["const"]) is not bool)):
            raise self.error("protocol", f"invalid fields for '{kind}'", node)
        if (syntax_word := _SYNTAX_WORDS.get(kind)) is not None:
            field, spellings = syntax_word
            word = node[field]
            if not isinstance(word, str) or word not in spellings:
                raise self.error("protocol", f"invalid syntax word for '{kind}.{field}'", node)
        if node.get("const", False) and kind == "lambda_parameter" and node["type"] is None:
            raise self.error("protocol", "a constant lambda parameter requires an explicit type", node)
        if (grade := node.get("grade")) is not None:
            if not isinstance(grade, dict) or not isinstance(grade.get("kind"), str):
                raise self.error("protocol", "optional grade must be null or a located syntax node", node)
            self._span(grade.get("span"), span)
        if kind == "using_block":
            binding, body = node["binding"], node["body"]
            if (not isinstance(binding, dict) or binding.get("kind") not in {"let", "let_pattern"}
                    or not isinstance(body, dict) or body.get("kind") != "block"):
                raise self.error("protocol", "scoped using requires a let binding and block body", node)
        if kind == "definition" and isinstance(value := node["value"], dict) and value.get("kind") == "block":
            statements = value.get("statements")
            if (
                not isinstance(statements, list)
                or not statements
                or any(
                    not isinstance(statement, dict)
                    or statement.get("kind") not in {"let", "let_pattern"}
                    for statement in statements[:-1]
                )
                or not isinstance(last := statements[-1], dict)
                or last.get("kind") != "return"
                or not isinstance(last.get("value"), dict)
            ):
                raise self.error("protocol", "definition block requires immutable let bindings and a final value return", value)
            if len(statements) > MAX_DEPTH:
                raise self.error("limit", "definition block exceeds the elaboration binding depth", value)
        self._ordinary_envelope(node, span)
        if kind == "unary":
            op = node["operator"]
            if isinstance(op, dict) and op.get("text") == "shared_ref":
                op_span = self._span(op.get("span"), span)
                if not self._is_shared_ref_span(op_span):
                    raise self.error("protocol", "shared_ref operator differs from source", node)
        if kind == "hole":
            name = node["name"]
            spelling = self.source[span[0]:span[1]]
            if (not re.fullmatch(rb"\?[A-Za-z_][A-Za-z_0-9]*", spelling)
                    or not isinstance(name, dict) or name.get("span") != node["span"]
                    or name.get("text") != spelling.decode("ascii")):
                raise self.error("protocol", "named hole differs from its source", node)
            if len(self.holes) >= MAX_HOLES:
                raise self.error("limit", f"source exceeds the {MAX_HOLES} named-hole diagnostic budget", node)
            self.holes[span[0]] = node
        if kind in {"nat", "nat_pattern"}:
            value, suffix = node["value"], node["suffix"]
            if not isinstance(value, str) or not isinstance(suffix, str):
                raise self.error("protocol", "invalid numeric literal payload", node)
            digits = value[2:] if value.startswith(("0x", "0X", "0b", "0B")) else value
            if len(digits.replace("_", "")) > MAX_LITERAL_DIGITS:
                raise self.error("limit", "numeric literal exceeds digit bound", node)
            if self.source[span[0]:span[1]] != (value + suffix).encode():
                raise self.error("protocol", "numeric literal differs from its source", node)
            if suffix not in _INT_SUFFIXES or not (
                DECIMAL.fullmatch(value) or _HEX_LITERAL.fullmatch(value) or _BIN_LITERAL.fullmatch(value)
            ):
                raise self.error("unsupported", "unsupported numeric literal format or suffix", node)
        if kind in {"bool", "bool_pattern"}:
            value = node["value"]
            if type(value) is not bool or self.source[span[0]:span[1]] != (b"true" if value else b"false"):
                raise self.error("protocol", "Boolean literal differs from its source", node)
        if kind in {"string", "string_pattern", "interpolated_string", "character", "character_pattern"}:
            value = node["value"]
            if not isinstance(value, str) or self.source[span[0]:span[1]] != value.encode("utf-8"):
                raise self.error("protocol", "character or string literal differs from its source", node)
            if kind in {"string", "string_pattern"} and (
                len(value) < 2 or not value.startswith('"') or not value.endswith('"')
            ):
                raise self.error("protocol", "string literal lacks quotation delimiters", node)
            if kind == "interpolated_string" and (
                len(value) < 3 or not value.startswith('$"') or not value.endswith('"')
            ):
                raise self.error("protocol", "interpolated string literal lacks quotation delimiters", node)
            if kind in {"character", "character_pattern"} and (
                len(value) < 3 or not value.startswith("'") or not value.endswith("'")
            ):
                raise self.error("protocol", "character literal lacks single-quote delimiters", node)
        if kind in {"unit", "unit_pattern"}:
            cursor = trivia_end(self.source, span[0] + 1, block_comments=True)
            if (self.source[span[0]:span[0] + 1] != b"("
                    or self.source[cursor:cursor + 1] != b")" or cursor + 1 != span[1]):
                raise self.error("protocol", "unit value differs from its source", node)
        if kind in {"block", "case"}:
            statements = node["statements"]
            if isinstance(statements, list):
                for statement in statements:
                    if isinstance(statement, dict) and statement.get("kind") in {
                        "let",
                        "var",
                        "typed_local",
                        "let_pattern",
                        "var_pattern",
                    }:
                        statement_span = self._span(statement.get("span"), span)
                        if self.source[statement_span[1] - 1:statement_span[1]] != b";":
                            raise self.error("protocol", "statement local binding lacks its semicolon", statement)
        if kind == "expression_body":
            if (self.source[span[0]:span[0] + 2] != b"=>"
                    or self.source[span[1] - 1:span[1]] != b";"):
                raise self.error("protocol", "expression body differs from its source delimiters", node)
            value = node["value"]
            if not isinstance(value, dict):
                raise self.error("protocol", "expression body has no value node", node)
            value_span = self._span(value.get("span"), (span[0] + 2, span[1] - 1))
            if (trivia_end(self.source, span[0] + 2, block_comments=True) != value_span[0]
                    or trivia_end(self.source, value_span[1], block_comments=True) != span[1] - 1):
                raise self.error("protocol", "expression body leaves source tokens uncovered", node)
        if kind == "lambda":
            self._lambda_envelope(node, span)
        if kind == "call":
            self._call_envelope(node, span)
        if kind in {"constant", "constant_local"}:
            self._constant_envelope(node, span)
        if kind == "surface_file":
            name = node["name"]
            if not isinstance(name, dict):
                raise self.error("protocol", "module requires its located name", node)
            name_span = self._span(name.get("span"), span)
            cursor = trivia_end(self.source, span[0] + len(b"module"), block_comments=True)
            if (self.source[span[0]:span[0] + len(b"module")] != b"module"
                    or self._word(self.source[span[0] + len(b"module"):span[0] + len(b"module") + 1])
                    or cursor != name_span[0]):
                raise self.error("protocol", "module header differs from source", node)
            cursor = trivia_end(self.source, name_span[1], block_comments=True)
            if self.source[cursor:cursor + 1] != b";":
                raise self.error("protocol", "module header lacks its source terminator", node)
            self._sequence_envelope(node, span, "declarations", cursor + 1)
        if kind == "block":
            if self.source[span[0]:span[0] + 1] != b"{":
                raise self.error("protocol", "block opening differs from source", node)
            self._sequence_envelope(node, span, "statements", span[0] + 1, b"}")
        if kind == "argument":
            value = node["value"]
            if not isinstance(value, dict):
                raise self.error("protocol", "call argument has no expression", node)
            value_span = self._span(value.get("span"), span)
            label = node["label"]
            if label is None:
                if value_span != span:
                    raise self.error("protocol", "positional argument leaves source tokens uncovered", node)
            else:
                if not isinstance(label, dict):
                    raise self.error("protocol", "call argument has an invalid label", node)
                label_span = self._span(label.get("span"), span)
                cursor = trivia_end(self.source, label_span[1], block_comments=True)
                if (label_span[0] != span[0] or self.source[cursor:cursor + 1] != b":"
                        or trivia_end(self.source, cursor + 1, block_comments=True) != value_span[0]
                        or value_span[1] != span[1]):
                    raise self.error("protocol", "argument label differs from source delimiters", node)
        if kind == "lambda_parameter" and node["type"] is None:
            name = node["name"]
            if not isinstance(name, dict):
                raise self.error("protocol", "inferred lambda parameter has no binder", node)
            name_span = self._span(name.get("span"), span)
            if name_span[0] != span[0] or (node["grade"] is None and name_span != span):
                raise self.error("protocol", "inferred lambda parameter has an annotation span", node)
        for key, value in node.items():
            if key not in {"span", "kind"}:
                self.visit(value, span, depth + 1, (kind, key),
                           in_proof=in_proof or (kind in {"lemma", "theorem", "proof"} and key == "body")
                           or (kind in {"assert", "calc_step"} and key == "by"),
                           allow_unchanged=kind == "contract" and key == "value" and node["role"] == "ensures")

    def decode(self, response: object) -> Node:
        if (not isinstance(response, dict) or set(response) != {"schema", "source_sha256", "ast"}
                or type(response["schema"]) is not int or response["schema"] != 2
                or response["source_sha256"] != self.source_sha256):
            raise self.error("protocol", "surface response has invalid schema or source binding")
        if not isinstance(response["ast"], dict):
            raise self.error("protocol", "expected a complete surface_file object")
        self.visit(response["ast"], (0, len(self.source)))
        root = cast("Node", response["ast"])
        if root.get("kind") != "surface_file":
            raise self.error("protocol", "expected a complete surface_file")
        start, end = cast("list[int]", root["span"])
        if (trivia_end(self.source, 0, block_comments=True) != start
                or trivia_end(self.source, end, block_comments=True) != len(self.source)):
            raise self.error("protocol", "module omits nontrivial source outside its span", root)
        return root
