# SPDX-License-Identifier: Apache-2.0
"""Read the three guarded additions and their tests in the packet pilot's typed Clight dump.

This checks the printed expression, operand producer and immediate consumers.
The values passed through the typed builtins remain semantic premises.
"""

import re
from collections import Counter
from typing import cast

from toolchain.jsonutil import canonical_bytes

_WORD = "unsigned long long"
_SPAN = "struct holdfast_span_byte *"
_BYTES = "unsigned char *"
_TOKEN = re.compile(r'"[\w.]+"|[$\w]+|\S')
type Record = dict[str, object]


class _Body:
    """Cursor over one function, retaining byte offsets in the original ASCII dump."""

    def __init__(self, text: str, name: str, result: str, parameters: dict[str, str], *, additions: int = 2) -> None:
        self.name = name
        self.text = text
        self.result = result
        self.parameters = parameters
        self.producers: dict[str, str] = {}
        params = ", ".join(f"{ty}{'' if ty.endswith('*') else ' '}{arg}" for arg, ty in parameters.items())
        signature = f"{result} {name}({params})"
        heads = list(re.finditer(rf"(?m)^[\w ]+\b{name}\s*\([^;{{}}]*\)\s*\{{", text))
        if len(heads) != 1 or heads[0][0] != signature + "\n{":
            raise ValueError(f"Clight {name} definition differs")
        start = heads[0].end()
        stop = text.index("\n}", start)
        self.tokens = list(_TOKEN.finditer(text, start, stop))
        self.words = [token[0] for token in self.tokens]
        self.counts = Counter(self.words)
        self.pos = 0
        self.types: dict[str, str] = {}
        while self.words[self.pos:self.pos + 1] == ["register"]:
            end = self.words.index(";", self.pos)
            var = self.words[end - 1]
            if var in self.types or not var.startswith("$"):
                raise ValueError(f"Clight {name} invalid register {var}")
            self.types[var] = " ".join(self.words[self.pos + 1:end - 1])
            self.pos = end + 1
        if "register" in self.words[self.pos:] or self.counts["+"] != additions:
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

    def builtin(self, kind: str, *args: str, operation: str = "move") -> str:
        var = self.begin_builtin(kind, operation)
        self.expect(*args, ")", ";")
        return var

    def begin_builtin(self, kind: str, operation: str) -> str:
        var = self.register(kind, r"\$__vos_typed_[0-9]+_[0-9]+_result")
        name = var[1:].removesuffix("_result")
        if self.counts[var] != 3 or self.counts[f'"{name}"'] != 1:
            raise ValueError(f"Clight {self.name} producer or use differs for {var}")
        self.expect("=", "builtin", "builtin", f'"{name}"', "(")
        self.producers[var] = operation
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


def _read_offset(body: _Body) -> list[int]:
    """Check the complete read helper, including the cursor field and the byte scale."""
    backing = body.builtin(_BYTES, "$backing")
    span = body.builtin(_SPAN, "$s")
    field = body.builtin(f"{_WORD} *", span, ",", "0LL", operation="advance")
    cursor = body.builtin(_WORD, field, operation="load")
    index = body.builtin(_WORD, "$idx")
    address = body.begin_builtin(_BYTES, "advance")
    body.expect(backing, ",")
    offset = body.expression("(", "long", "long", ")", "(", cursor, "+", index, ")", "*", "1LL")
    body.expect(")", ";")
    byte = body.builtin("unsigned char", address, operation="load")
    body.expect("return", byte, ";")
    if body.pos != len(body.words):
        raise ValueError("Clight unexpected code after read helper")
    return offset


def _checksum(body: _Body, read: _Body) -> Record:
    body.seek_statement("$i")
    if body.types.get("$i") != _WORD or body.counts["$i"] != 7:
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
    arena = body.builtin(_BYTES, "$backing")
    packet = body.builtin(_SPAN, "$pkt")
    offset = body.builtin(_WORD, "$i")
    body.register("unsigned char", r"\$[0-9]+")
    body.expect("=", "holdfast_span_read", "(")
    pointers = body.expression(arena, ",", packet)
    body.expect(",")
    site = body.addition(0, offset, "holdfast_span_read")
    site["expression_spans"] = {"bound": bound, "selected": selected, "pointers": pointers,
                                "read_offset": _read_offset(read)}
    body.expect(")", ";")
    # The printer moves the loop increment into the header. The frontend
    # allocates its result after elaborating the body.
    body.producers[step] = body.producers.pop(step)
    return site


def _lengths(body: _Body) -> list[Record]:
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
        pointer = body.builtin(f"{_WORD} *", span, ",", "16LL", operation="advance")
        length = body.builtin(_WORD, pointer, operation="load")
        extent = body.register(_WORD, r"\$holdfast_eval_[0-9]+")
        if body.counts[total] != 3 or body.counts[extent] != 3:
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


def _parse(dump: bytes) -> tuple[list[Record], list[_Body]]:
    text = dump.decode("ascii")
    if any(marker in text for marker in ("/", "#", "\\", "\x00")):
        raise ValueError("unexpected syntax in packet Clight dump")
    read = _Body(text, "holdfast_span_read", "unsigned char",
                 {"backing": _BYTES, "s": _SPAN, "idx": _WORD}, additions=1)
    checksum = _Body(text, "ComputePacketChecksum", "unsigned char",
                     {"backing": _BYTES, "pkt": _SPAN, "rawLen": "unsigned char", "payloadLen": _WORD})
    validator = _Body(text, "PrepareAndValidatePacket", "void", {
        "backing": _BYTES, "out": "struct holdfast_Result_ValidatedPacket_ValidationError *",
        "dst": _SPAN, "pkt": _SPAN,
    })
    sites = [_checksum(checksum, read), *_lengths(validator)]
    starts = [cast("list[int]", site["span"])[0] for site in sites]
    if len({site["temporary"] for site in sites}) != 3 or starts != sorted(starts):
        raise ValueError("Clight additions have duplicate producers or reordered definitions")
    return sites, [read, checksum, validator]


def addition_sites(dump: bytes) -> list[Record]:
    """Bind the checksum read and the ordered packet and destination length tests."""
    return _parse(dump)[0]


def _records(record: Record, key: str) -> list[Record]:
    rows = record.get(key)
    if not isinstance(rows, list) or not all(isinstance(row, dict) for row in rows):
        raise ValueError(f"Clight malformed {key}")
    return cast("list[Record]", rows)


def _identifier(record: Record, key: str) -> int:
    value = record.get(key)
    if type(value) is not int or value <= 0:
        raise ValueError(f"Clight invalid {key}")
    return value


def _kind(ty: str) -> str:
    if ty.endswith(" *"):
        return "Cap"
    if ty == _WORD:
        return "I64"
    if ty in ("int", "unsigned char"):
        return "I32"
    raise ValueError(f"Clight unsupported scalar {ty}")


def _values(body: _Body, function: Record, atoms: dict[str, int], names: dict[int, str]) -> None:
    params = [_kind(ty) for ty in body.parameters.values()]
    result = [] if body.result == "void" else [_kind(body.result)]
    if (_identifier(function, "defined") != 1 or function.get("parameter_kinds") != params
            or function.get("result_kind") != result or function.get("result_handle_id") != []
            or function.get("parameter_handle_ids") != [[] for _ in params]):
        raise ValueError(f"Clight {body.name} signature differs from typed function")
    declarations = [(f"${name}", ty) for name, ty in body.parameters.items()] + list(body.types.items())
    for (name, ty), value in zip(declarations, _records(function, "values"), strict=True):
        ident = _identifier(value, "value_id")
        if (atoms.setdefault(name, ident) != ident or names.setdefault(ident, name) != name
                or (name[1:] in body.parameters and name in body.types) or value.get("kind") != _kind(ty)
                or value.get("handle_id") != [] or (name[1:].isdigit() and name != f"${ident}")):
            raise ValueError(f"Clight {body.name} inconsistent value declaration for {name}")


def _producer(row: Record, role: str, kind: str) -> Record:
    operation: Record = {"name": role}
    if role == "move":
        operation["payload_kind"] = kind
        args = [kind]
    elif role == "advance":
        args = ["Cap", "I64"]
    elif role == "load":
        args = ["Cap"]
        operation.update(payload_kind=kind, width=8 if kind == "I64" else 1,
                         extension="none" if kind == "I64" else "unsigned")
    else:
        raise ValueError(f"Clight unsupported producer {role}")
    if (canonical_bytes(row.get("operation")) != canonical_bytes(operation)
            or row.get("parameter_kinds") != args or row.get("result_kind") != [kind]
            or row.get("parameter_handle_ids") != [[] for _ in args] or row.get("result_handle_id") != []
            or row.get("ordered_effects") != ["memory_read" if role == "load" else "pure"]):
        raise ValueError(f"Clight typed producer differs for {row['token']}")
    return operation


def _results(body: _Body, fid: int, operations: list[Record]) -> dict[str, Record]:
    results = {}
    rows = [op for op in operations if _identifier(op, "function_id") == fid]
    for number, row in enumerate(rows, 1):
        token = f"__vos_typed_{fid}_{number}"
        if (_identifier(row, "operation_id") != number or row.get("token") != token
                or row.get("label") != token + "_site" or body.counts[f'"{token}"'] != 1):
            raise ValueError(f"Clight {body.name} invalid operation {token}")
        if row.get("result_kind") != []:
            var = f"${token}_result"
            if var not in body.types or row.get("result_kind") != [_kind(body.types[var])]:
                raise ValueError(f"Clight {body.name} result differs for {token}")
            results[var] = row
    registers = list(body.types)
    if (registers[:len(results)] != list(reversed(results))
            or any(var.startswith("$__vos_typed_") for var in registers[len(results):])
            or [var for var in results if var in body.producers] != list(body.producers)):
        raise ValueError(f"Clight {body.name} typed result order differs")
    return results


def typed_temporaries(dump: bytes, manifest: Record) -> dict[str, Record]:
    """Join checked expressions to Q39's ordered Clight declarations and builtin operations.

    The typed source manifest lists parameters followed by the printed register
    declarations. The frontend prepends each fresh result to the registers, so
    non-void operations must match the register prefix in reverse order.
    """
    _, bodies = _parse(dump)
    functions = _records(manifest, "functions")
    operations = _records(manifest, "operations")
    bindings: dict[str, Record] = {}
    atoms: dict[str, int] = {}
    names = {_identifier(fn, "function_id"): str(fn.get("name")) for fn in functions}
    previous = 0
    for body in bodies:
        function, = (fn for fn in functions if fn.get("name") == body.name)
        fid = _identifier(function, "function_id")
        # The compiler repeats external declarations. Each of the three
        # checked definitions must have its own unambiguous identifier.
        if sum(fn.get("function_id") == fid for fn in functions) != 1:
            raise ValueError(f"Clight {body.name} reused function identifier")
        _values(body, function, atoms, names)
        results = _results(body, fid, operations)
        for name, row in results.items():
            if atoms[name] <= previous:
                raise ValueError(f"Clight {body.name} typed value identifiers out of order")
            previous = atoms[name]
            if name in body.producers:
                ty = body.types[name]
                kind = _kind(ty)
                bindings[name] = {
                    "value_id": atoms[name], "function_id": fid, "kind": kind, "type": ty,
                    "operation": _producer(row, body.producers[name], kind),
                }
    return bindings
