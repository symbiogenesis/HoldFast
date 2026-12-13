# SPDX-License-Identifier: Apache-2.0
"""Read the three guarded additions and their tests in the packet pilot's typed Clight dump.

This checks the printed expression, operand producer and immediate consumers.
The values passed through the typed builtins remain semantic premises.
"""

import re
from typing import cast

_WORD = "unsigned long long"
_SPAN = "struct holdfast_span_byte *"
_TOKEN = re.compile(r'"[\w.]+"|[$\w]+|\S')


class _Body:
    """Cursor over one function, retaining byte offsets in the original ASCII dump."""

    def __init__(self, text: str, name: str, signature: str, *, additions: int = 2) -> None:
        self.name = name
        self.text = text
        heads = list(re.finditer(rf"(?m)^[\w ]+\b{name}\s*\([^;{{}}]*\)\s*\{{", text))
        if len(heads) != 1 or heads[0][0] != signature + "\n{":
            raise ValueError(f"Clight {name} definition differs")
        start = heads[0].end()
        stop = text.index("\n}", start)
        self.tokens = list(_TOKEN.finditer(text, start, stop))
        self.words = [token[0] for token in self.tokens]
        self.pos = 0
        self.types: dict[str, str] = {}
        while self.words[self.pos:self.pos + 1] == ["register"]:
            end = self.words.index(";", self.pos)
            var = self.words[end - 1]
            if var in self.types or not var.startswith("$"):
                raise ValueError(f"Clight {name} invalid register {var}")
            self.types[var] = " ".join(self.words[self.pos + 1:end - 1])
            self.pos = end + 1
        if "register" in self.words[self.pos:] or self.words.count("+") != additions:
            raise ValueError(f"Clight {name} unexpected declarations or additions")

    def seek_statement(self, var: str) -> None:
        """Find the outer statement that next uses a local variable."""
        self.pos = self.words.index(var, self.pos)
        before = self.words[:self.pos]
        if before.count("{") != before.count("}"):
            raise ValueError(f"Clight {self.name} unexpected guard around {var}")
        while self.pos and self.words[self.pos - 1] not in {";", "}"}:
            self.pos -= 1

    def expect(self, *words: str) -> None:
        if self.words[self.pos:self.pos + len(words)] != list(words):
            raise ValueError(f"Clight {self.name} expected {' '.join(words)} at token {self.pos}")
        self.pos += len(words)

    def expression(self, *words: str) -> list[int]:
        start = self.pos
        self.expect(*words)
        return [self.tokens[start].start(), self.tokens[self.pos - 1].end()]

    def register(self, kind: str, pattern: str) -> str:
        if self.pos >= len(self.words):
            raise ValueError(f"Clight {self.name} truncated before register")
        var = self.words[self.pos]
        if self.types.get(var) != kind or not re.fullmatch(pattern, var):
            raise ValueError(f"Clight {self.name} expected {kind} register, got {var}")
        self.pos += 1
        return var

    def builtin(self, kind: str, *args: str) -> str:
        var = self.begin_builtin(kind)
        self.expect(*args, ")", ";")
        return var

    def begin_builtin(self, kind: str) -> str:
        var = self.register(kind, r"\$__vos_typed_[0-9]+_[0-9]+_result")
        name = var[1:].removesuffix("_result")
        if self.words.count(var) != 3 or self.words.count(f'"{name}"') != 1:
            raise ValueError(f"Clight {self.name} producer or use differs for {var}")
        self.expect("=", "builtin", "builtin", f'"{name}"', "(")
        return var

    def addition(self, index: int, temporary: str, consumer: str) -> dict[str, object]:
        start, end = self.expression("4LLU", "+", temporary)
        if self.text[start:end] != f"4LLU + {temporary}":
            raise ValueError(f"Clight {self.name} addition spelling differs")
        return {
            "site_index": index, "declaration": self.name, "operand": "payloadLen" if index else "i",
            "temporary": temporary, "builtin": temporary[1:].removesuffix("_result"),
            "consumer": consumer, "span": [start, end],
        }


def _read_offset(text: str) -> list[int]:
    """Check the complete read helper, including the cursor field and the byte scale."""
    body = _Body(text, "holdfast_span_read", "unsigned char holdfast_span_read(unsigned char *backing, "
                 "struct holdfast_span_byte *s, unsigned long long idx)", additions=1)
    backing = body.builtin("unsigned char *", "$backing")
    span = body.builtin(_SPAN, "$s")
    field = body.builtin(f"{_WORD} *", span, ",", "0LL")
    cursor = body.builtin(_WORD, field)
    index = body.builtin(_WORD, "$idx")
    address = body.begin_builtin("unsigned char *")
    body.expect(backing, ",")
    offset = body.expression("(", "long", "long", ")", "(", cursor, "+", index, ")", "*", "1LL")
    body.expect(")", ";")
    byte = body.builtin("unsigned char", address)
    body.expect("return", byte, ";")
    if body.pos != len(body.words):
        raise ValueError("Clight unexpected code after read helper")
    return offset


def _checksum(text: str) -> dict[str, object]:
    body = _Body(text, "ComputePacketChecksum", "unsigned char ComputePacketChecksum(unsigned char *backing, "
                 "struct holdfast_span_byte *pkt, unsigned char rawLen, unsigned long long payloadLen)")
    body.seek_statement("$i")
    if body.types.get("$i") != _WORD or body.words.count("$i") != 7:
        raise ValueError("Clight checksum index differs")
    body.expect("$i", "=", "0LLU", ";", "for", "(", ";", "1", ";")
    step = body.builtin(_WORD, "$i")
    body.expect(",", "$i", "=", step, "+", "1", ")", "{")
    limit = body.builtin(_WORD, "$i")
    body.expect("if", "(", "!", "(")
    bound = body.expression(limit, "<", "4LLU")
    body.expect(")", ")", "{", "break", ";", "}")
    index = body.builtin(_WORD, "$i")
    count = body.builtin(_WORD, "$payloadLen")
    body.expect("if", "(")
    selected = body.expression(index, "<", count)
    body.expect(")", "{")
    arena = body.builtin("unsigned char *", "$backing")
    packet = body.builtin(_SPAN, "$pkt")
    offset = body.builtin(_WORD, "$i")
    body.register("unsigned char", r"\$[0-9]+")
    body.expect("=", "holdfast_span_read", "(")
    pointers = body.expression(arena, ",", packet)
    body.expect(",")
    site = body.addition(0, offset, "holdfast_span_read")
    site["expression_spans"] = {"bound": bound, "selected": selected, "pointers": pointers,
                                "read_offset": _read_offset(text)}
    body.expect(")", ";")
    return site


def _lengths(text: str) -> list[dict[str, object]]:
    body = _Body(text, "PrepareAndValidatePacket", "void PrepareAndValidatePacket(unsigned char *backing, "
                 "struct holdfast_Result_ValidatedPacket_ValidationError *out, "
                 "struct holdfast_span_byte *dst, struct holdfast_span_byte *pkt)")
    if body.types.get("$payloadLen") != _WORD or body.types.get("$rawLen") != "unsigned char":
        raise ValueError("Clight payload length type differs")
    body.seek_statement("$rawLen")
    body.expect("$rawLen", "=")
    body.seek_statement("$rawLen")
    raw = body.builtin("unsigned char", "$rawLen")
    body.expect("$payloadLen", "=")
    widened = body.expression("(", "unsigned", "long", "long", ")", raw)
    body.expect(";")
    # The first use after widening is the four-byte limit check. Skip the header test.
    body.seek_statement("$payloadLen")
    count = body.builtin(_WORD, "$payloadLen")
    result = body.register("int", r"\$holdfast_eval_[0-9]+")
    body.expect("=")
    limit = body.expression(count, ">", "4LLU")
    body.expect(";")
    sites = []
    for index, role in enumerate(("pkt", "dst"), start=1):
        if index == 2:
            previous = body.builtin("int", result)
            result = body.register("int", r"\$holdfast_eval_[0-9]+")
            body.expect("=", previous, ";")
        refused = body.builtin("int", result)
        body.expect("if", "(", "!", refused, ")", "{")
        offset = body.builtin(_WORD, "$payloadLen")
        total = body.register(_WORD, r"\$holdfast_eval_[0-9]+")
        body.expect("=")
        sites.append(body.addition(index, offset, f"{role}.Length"))
        body.expect(";")
        span = body.builtin(_SPAN, "$" + role)
        pointer = body.builtin(f"{_WORD} *", span, ",", "16LL")
        length = body.builtin(_WORD, pointer)
        extent = body.register(_WORD, r"\$holdfast_eval_[0-9]+")
        if body.words.count(total) != 3 or body.words.count(extent) != 3:
            raise ValueError(f"Clight reused {role} comparison operands")
        body.expect("=", length, ";")
        lhs = body.builtin(_WORD, total)
        rhs = body.builtin(_WORD, extent)
        body.expect(result, "=")
        extent_test = body.expression(lhs, ">", rhs)
        body.expect(";", "}")
        sites[-1]["expression_spans"] = (
            {"widen": widened, "limit": limit, "packet_test": extent_test} if index == 1
            else {"destination_test": extent_test}
        )
    refused = body.builtin("int", result)
    body.expect("if", "(", refused, ")", "{")
    return sites


def addition_sites(dump: bytes) -> list[dict[str, object]]:
    """Bind the checksum read and the ordered packet and destination length tests."""
    text = dump.decode("ascii")
    if any(marker in text for marker in ("/", "#", "\\", "\x00")):
        raise ValueError("unexpected syntax in packet Clight dump")
    sites = [_checksum(text), *_lengths(text)]
    starts = [cast("list[int]", site["span"])[0] for site in sites]
    if len({site["temporary"] for site in sites}) != 3 or starts != sorted(starts):
        raise ValueError("Clight additions have duplicate producers or reordered definitions")
    return sites
