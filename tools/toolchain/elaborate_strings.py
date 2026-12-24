# SPDX-License-Identifier: Apache-2.0
"""String literal decoding, interpolated template holes, and TextBuilder.Write elaboration for HoldFast."""

from typing import TYPE_CHECKING, Literal, cast

from toolchain.ast import (
    HoldFastError,
    trivia_end,
)
from toolchain.elaborate_types import (
    _BINARY_PRELUDE,
    _BOOL,
    _CHAR,
    _DECIMAL_PRELUDE,
    _NAT,
    _SYMBOLIC_BINARY,
    _SYMBOLIC_DECIMAL,
    _U8,
    MAX_STRING_BYTES,
    Node,
    _app,
    _apps,
    _Binding,
    _constant,
    _Term,
    _term,
    runtime_site,
)

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


class _StringsMixin:
    def _byte_digits(self: _Elaborator, byte: _Term, radix: Literal[2, 10]) -> _Term:
        """Render a byte in base two or ten, retaining the units digit even for zero."""
        value = self.fresh(_NAT)
        base = _term("nat", value=radix)
        zero_code = _term("nat", value=48)
        units = _apps(_constant("+"), zero_code, _apps(_constant("%"), value, base))
        digits = self._build_seq_term(_NAT, [units])
        empty = self._build_seq_term(_NAT, [])
        place = radix
        while place <= 255:
            weight = _term("nat", value=place)
            quotient = _apps(_constant("/"), value, weight)
            code = _apps(_constant("+"), zero_code, _apps(_constant("%"), quotient, base))
            prefix = _term("if", _app(_constant("Seq"), _NAT), _apps(_constant("<"), value, weight),
                           empty, self._build_seq_term(_NAT, [code]))
            digits = _apps(_constant("Seq_Append"), _NAT, prefix, digits)
            place *= radix
        return _app(self.wrap("lam", [value], digits), _app(_constant("int_to_nat_u8"), byte))

    def _decode_escaped_segment(self: _Elaborator, segment: str, node: Node) -> bytes:
        escapes = {"\\": "\\", '"': '"', "'": "'", "n": "\n", "r": "\r", "t": "\t", "0": "\0"}
        chars: list[str] = []
        index = 0
        while index < len(segment):
            ch = segment[index]
            if ch != "\\":
                chars.append(ch)
                index += 1
                continue
            if index + 1 >= len(segment):
                raise self.fail("syntax", "unterminated escape sequence in string literal", node)
            nxt = segment[index + 1]
            if nxt in escapes:
                chars.append(escapes[nxt])
                index += 2
                continue
            if nxt == "u" and index + 2 < len(segment) and segment[index + 2] == "{":
                end = segment.find("}", index + 3)
                if end == -1:
                    raise self.fail("syntax", "unterminated \\u{...} escape sequence", node)
                hex_digits = segment[index + 3:end]
                if not (1 <= len(hex_digits) <= 6 and all(c in "0123456789abcdefABCDEF" for c in hex_digits)):
                    raise self.fail("syntax", "invalid \\u{...} hex digits", node)
                codepoint = int(hex_digits, 16)
                if codepoint > 0x10FFFF or 0xD800 <= codepoint <= 0xDFFF:
                    raise self.fail("syntax", "Unicode scalar escape is out of range or a surrogate", node)
                chars.append(chr(codepoint))
                index = end + 1
                continue
            raise self.fail("syntax", f"unsupported string escape '\\{nxt}'", node)
        return "".join(chars).encode("utf-8")

    def _decode_char_literal(self: _Elaborator, spelling: str, node: Node) -> int:
        if len(spelling) < 3 or not spelling.startswith("'") or not spelling.endswith("'"):
            raise self.fail("protocol", "character literal lacks single-quote delimiters", node)
        body = spelling[1:-1]
        if "\n" in body or "\r" in body:
            raise self.fail("syntax", "character literal cannot contain a raw newline", node)
        if not body.startswith("\\") and "'" in body:
            raise self.fail("syntax", "unescaped single quote in character literal", node)
        raw_bytes = self._decode_escaped_segment(body, node)
        decoded = raw_bytes.decode("utf-8")
        if len(decoded) != 1:
            raise self.fail("syntax", "character literal must encode exactly one Unicode scalar value", node)
        return ord(decoded[0])

    def _decode_string_literal(self: _Elaborator, spelling: str, node: Node) -> bytes:
        if spelling.startswith('"""'):
            quotes = len(spelling) - len(spelling.lstrip('"'))
            body = spelling[quotes:-quotes]
            if "\n" in body or "\r" in body:
                normalized = body.replace("\r\n", "\n").replace("\r", "\n")
                lines = normalized.split("\n")
                closing_indent = lines[-1]
                dedented: list[str] = []
                for content_line in lines[1:-1]:
                    if content_line == "":
                        dedented.append("")
                    else:
                        if not content_line.startswith(closing_indent):
                            raise self.fail(
                                "syntax",
                                "raw string content line has less indentation than closing delimiter",
                                node,
                            )
                        dedented.append(content_line[len(closing_indent):])
                raw_bytes = "\n".join(dedented).encode("utf-8")
            else:
                raw_bytes = body.encode("utf-8")
        else:
            raw_bytes = self._decode_escaped_segment(spelling[1:-1], node)
        if len(raw_bytes) > MAX_STRING_BYTES:
            raise self.fail("limit", f"string literal exceeds {MAX_STRING_BYTES} UTF-8 bytes", node)
        return raw_bytes

    def _bytes_binding(self: _Elaborator, raw_bytes: bytes) -> _Binding:
        term = _apps(_constant("VNil"), _NAT, _term("unit"))
        for length, byte_val in enumerate(reversed(raw_bytes)):
            term = _apps(
                _constant("VCons"),
                _NAT,
                _term("nat", value=length),
                _term("nat", value=byte_val),
                term,
            )
        return _Binding(term, _apps(_constant("Vec"), _NAT, _term("nat", value=len(raw_bytes))))

    def _check_hole_target_alias(self: _Elaborator, node: Node, target_name: str) -> None:
        if node.get("kind") == "name" and self.name(node["name"]) == target_name:
            raise self.fail("type", f"TextBuilder.Write hole cannot alias or read target buffer '{target_name}'", node)
        for value in node.values():
            for child in value if isinstance(value, list) else (value,):
                if isinstance(child, dict) and "kind" in child:
                    self._check_hole_target_alias(child, target_name)

    def _format_write(
        self: _Elaborator,
        node: Node,
        receiver_node: Node,
        builder: _Binding,
        capacity: _Term,
        arguments: list[Node],
        environment: dict[str, _Binding],
    ) -> _Binding:
        if len(arguments) != 1:
            raise self.fail("type", 'TextBuilder.Write requires a ($"...") template argument', node)
        self.node(arguments[0], "argument")
        label = arguments[0]["label"]
        if label is not None:
            spelling = self.name(label)
            if spelling != "template":
                raise self.fail("name", f"expected argument label 'template', got '{spelling}'", arguments[0])
        target_inner = self._unwrap_group(receiver_node)
        target_name = self.name(target_inner["name"]) if target_inner["kind"] == "name" else None
        origin = self.fail("type", "", target_inner)
        origin_message = f"exclusive 'ref' target loan starts at line {origin.line}, column {origin.column}"
        environment = dict(environment)
        self._apply_call_updates(environment, node, self.last_call_updates)

        def evaluate_operand(operand: Node) -> _Binding:
            enclosing_updates = self.last_call_updates
            self.last_call_updates = []
            try:
                value = self.expression(operand, environment)
                self._apply_call_updates(environment, operand, self.last_call_updates)
                enclosing_updates.extend(self.last_call_updates)
                return value
            finally:
                self.last_call_updates = enclosing_updates

        capacity = self.whnf(capacity)
        template_arg = self.node(arguments[0]["value"])
        if template_arg["kind"] != "interpolated_string":
            raise self.fail(
                "type",
                'TextBuilder.Write requires an interpolated $"..." format template',
                arguments[0],
            )
        spelling = cast("str", template_arg["value"])
        holes = iter(self.nodes(template_arg["holes"]))
        body = spelling[2:-1]
        body_start_byte = cast("list[int]", template_arg["span"])[0] + 2
        literal_chars: list[str] = []
        chunk_terms: list[_Term] = []
        minimum_bytes = 0

        def count_bytes(minimum: int) -> None:
            nonlocal minimum_bytes
            minimum_bytes += minimum
            if minimum_bytes > MAX_STRING_BYTES:
                raise self.fail("limit", f"formatted template exceeds {MAX_STRING_BYTES} UTF-8 bytes", template_arg)

        def append_bytes(data: bytes) -> None:
            count_bytes(len(data))
            chunk_terms.append(self._build_seq_term(_NAT, [_term("nat", value=b) for b in data]))

        hole_count = 0
        index = 0
        while index < len(body):
            ch = body[index]
            if ch == "\\":
                escape_end = body.find("}", index + 3) + 1 if body.startswith("\\u{", index) else index + 2
                if escape_end <= index or escape_end > len(body):
                    raise self.fail("syntax", "unterminated escape sequence in format template", template_arg)
                literal_chars.append(body[index:escape_end])
                index = escape_end
                continue
            if ch == "{":
                if index + 1 < len(body) and body[index + 1] == "{":
                    literal_chars.append("{")
                    index += 2
                    continue
                if literal_chars:
                    append_bytes(self._decode_escaped_segment("".join(literal_chars), template_arg))
                    literal_chars.clear()
                hole_ast = next(holes, None)
                expr_byte_start = body_start_byte + len(body[:index + 1].encode("utf-8"))
                raw = self.protocol.source
                first = trivia_end(raw, expr_byte_start, block_comments=True)
                if hole_ast is None or cast("list[int]", hole_ast["span"])[0] != first:
                    raise self.fail("protocol", "interpolation hole differs from its source", template_arg)
                expr_byte_start, expr_byte_end = cast("list[int]", hole_ast["span"])
                delimiter = trivia_end(raw, expr_byte_end, block_comments=True)
                if raw[delimiter:delimiter + 1] == b":":
                    closing = raw.find(b"}", delimiter + 1, cast("list[int]", template_arg["span"])[1])
                    if closing <= delimiter + 1:
                        raise self.fail("syntax", "invalid interpolation format specifier", template_arg)
                    spec = raw[delimiter + 1:closing].decode("utf-8")
                elif raw[delimiter:delimiter + 1] == b"}":
                    closing = delimiter
                    spec = ""
                else:
                    raise self.fail("protocol", "interpolation expression leaves source tokens uncovered", hole_ast)
                end = len(raw[body_start_byte:closing].decode("utf-8"))
                if target_name is not None:
                    try:
                        self._check_hole_target_alias(hole_ast, target_name)
                    except HoldFastError as error:
                        repair = ""
                        offset, end_offset = cast("list[int]", node["span"])
                        raw = self.protocol.source
                        snapshot = f"{target_name}.Written"
                        if (hole_count == 0 and spec in {"x2", "x4", "x8", "X2", "X4", "X8"}
                                and raw[expr_byte_start:expr_byte_end] == snapshot.encode()
                                and "{" not in body[end + 1:]
                                and end_offset - offset <= 100 and b"\n" not in raw[offset:end_offset]
                                and b"\r" not in raw[offset:end_offset]):
                            local = "writtenBeforeFormat"
                            suffix = 2
                            while local in environment or local in self.globals:
                                local = f"writtenBeforeFormat{suffix}"
                                suffix += 1
                            revised = (raw[offset:expr_byte_start] + local.encode() + raw[expr_byte_end:end_offset]).decode("utf-8")
                            repair = f". Snapshot the count before borrowing: (let {local} = {snapshot} in {revised})"
                        raise HoldFastError(
                            error.kind, error.line, error.column, f"{error.message}. {origin_message}{repair}"
                        ) from error
                hole_binding = evaluate_operand(hole_ast)
                saved_count = (
                    hole_ast["kind"] == "name"
                    and self.name(hole_ast["name"]) in environment
                    and self.name(hole_ast["name"]) not in self.local_borrows
                    and self.whnf(hole_binding.type) == _NAT
                )
                if (not saved_count and builder.term.kind == "var"
                        and cast("int", builder.term.value) in self.free(hole_binding.term)):
                    raise self.fail(
                        "type",
                        f"TextBuilder.Write hole cannot alias or read target buffer '{target_name or 'target'}'. {origin_message}",
                        hole_ast,
                    )
                hole_type = self.whnf(hole_binding.type)
                head, type_args = self.spine(hole_type)
                hole_int_spec = self._int_spec(hole_type)
                if hole_type == _NAT or hole_int_spec is not None:
                    if spec not in {"", "d", "x", "x2", "x4", "x8", "X", "X2", "X4", "X8", "b"}:
                        raise self.fail(
                            "type", f"unsupported format specifier '{spec}' for Nat hole", template_arg
                        )
                    val = self.whnf(hole_binding.term)
                    if val.kind in {"nat", "int"}:
                        n_val = cast("int", val.value)
                        if n_val < 0 and spec not in {"", "d"}:
                            raise self.fail("type", f"format specifier '{spec}' requires a non-negative value", hole_ast)
                        fmt = ("0" + spec[1:] + spec[0]) if len(spec) == 2 else spec
                        append_bytes(format(n_val, fmt).encode("ascii"))
                    elif hole_type == _U8 and spec in {"", "d", "b"}:
                        count_bytes(1)
                        chunk_terms.append(self._byte_digits(hole_binding.term, 2 if spec == "b" else 10))
                    elif hole_int_spec is not None and hole_int_spec.name in _SYMBOLIC_DECIMAL and spec in {"", "d"}:
                        count_bytes(1)
                        name = f"int_decimal_bytes_{hole_int_spec.name}"
                        formatter = _constant(name)
                        if name not in self.constants:
                            byte_sequence = _app(_constant("Seq"), _NAT)
                            self.constants[name] = _Binding(formatter, self.pi(hole_type, byte_sequence))
                        if _DECIMAL_PRELUDE not in self.output:
                            self.output.append(_DECIMAL_PRELUDE)
                        chunk_terms.append(_app(formatter, hole_binding.term))
                    elif hole_int_spec is not None and hole_int_spec.name in _SYMBOLIC_BINARY and spec == "b":
                        count_bytes(1)
                        name = f"int_binary_bytes_{hole_int_spec.name}"
                        formatter = _constant(name)
                        if name not in self.constants:
                            byte_sequence = _app(_constant("Seq"), _NAT)
                            self.constants[name] = _Binding(formatter, self.pi(hole_type, byte_sequence))
                        if _BINARY_PRELUDE not in self.output:
                            self.output.append(_BINARY_PRELUDE)
                        chunk_terms.append(_app(formatter, hole_binding.term))
                    elif spec.lower() in {"x", "x2", "x4", "x8"} and (hole_int_spec is None or not hole_int_spec.signed):
                        op = "nat_hex_bytes" if hole_int_spec is None else f"int_hex_bytes_{hole_int_spec.name}"
                        minimum = int(spec[1:] or "1")
                        encoded = _apps(_constant(op), _term("nat", value=minimum),
                                        _term("bool", value=int(spec.startswith("X"))), hole_binding.term)
                        count_bytes(minimum)
                        chunk_terms.append(encoded)
                    else:
                        type_name = hole_int_spec.name if hole_int_spec is not None else "Nat"
                        raise self.fail(
                            "type", f"format '{spec or 'd'}' needs a concrete value for a {type_name} hole",
                            template_arg,
                        )
                elif hole_type == _BOOL:
                    if spec != "":
                        raise self.fail(
                            "type", f"unsupported format specifier '{spec}' for bool hole", template_arg
                        )
                    true_bytes = self._build_seq_term(_NAT, [_term("nat", value=b) for b in b"true"])
                    false_bytes = self._build_seq_term(_NAT, [_term("nat", value=b) for b in b"false"])
                    boolean = self.whnf(hole_binding.term)
                    minimum = 5 if boolean == _term("bool", value=0) else 4
                    count_bytes(minimum)
                    chunk_terms.append(_term(
                        "if", _app(_constant("Seq"), _NAT), hole_binding.term, true_bytes, false_bytes,
                    ))
                elif hole_type == _CHAR:
                    if spec != "":
                        raise self.fail(
                            "type", f"unsupported format specifier '{spec}' for char hole", template_arg
                        )
                    val = self.whnf(hole_binding.term)
                    if val.kind == "char":
                        cp = cast("int", val.value)
                        append_bytes(chr(cp).encode("utf-8"))
                    elif self._prove_bool_precondition(
                        _apps(_constant("char_le"), hole_binding.term, _term("char", value=0x7F)), environment
                    ):
                        code = _app(_constant("char_to_nat"), hole_binding.term)
                        count_bytes(1)
                        chunk_terms.append(_apps(_constant("Seq_Singleton"), _NAT, code))
                    else:
                        raise self.fail(
                            "type",
                            "symbolic char hole requires a concrete character value or proved ASCII bound (<= '\\u{7F}')",
                            template_arg,
                        )
                elif head == _constant("Vec") and len(type_args) == 2 and self.whnf(type_args[0]) == _NAT:
                    if spec != "":
                        raise self.fail(
                            "type", f"unsupported format specifier '{spec}' for byte-vector hole", template_arg
                        )
                    model = _apps(_constant("Vec_Model"), _NAT, type_args[1], hole_binding.term)
                    if not self._prove_bool_precondition(_app(_constant("ValidUtf8"), model), environment):
                        raise self.fail("type", "formatting a byte vector requires valid UTF-8 bytes", hole_ast)
                    value_node = self._unwrap_group(hole_ast)
                    if (self.in_executable_function and not self.in_inline_proof
                            and value_node["kind"] == "name" and self.name(value_node["name"]) not in environment):
                        self.runtime_text_constant_sites.add(runtime_site(value_node))
                    length = self.whnf(type_args[1])
                    count_bytes(cast("int", length.value) if length.kind == "nat" else 0)
                    chunk_terms.append(model)
                else:
                    raise self.fail(
                        "type",
                        "interpolated hole type does not implement static IFormat<T>",
                        template_arg,
                    )
                hole_count += 1
                index = end + 1
                continue
            if ch == "}":
                if index + 1 < len(body) and body[index + 1] == "}":
                    literal_chars.append("}")
                    index += 2
                    continue
                raise self.fail("syntax", "unescaped closing '}' in interpolated format template", template_arg)
            literal_chars.append(ch)
            index += 1
        if next(holes, None) is not None:
            raise self.fail("protocol", "unexpected interpolation expression", template_arg)
        if literal_chars:
            append_bytes(self._decode_escaped_segment("".join(literal_chars), template_arg))
        total_chunk = _app(_constant("Seq_Empty"), _NAT)
        for part in reversed(chunk_terms):
            total_chunk = _apps(_constant("Seq_Append"), _NAT, part, total_chunk)
        return _Binding(
            _apps(_constant("FormatStep"), capacity, builder.term, total_chunk),
            _app(_constant("TextBuilder"), capacity),
        )
