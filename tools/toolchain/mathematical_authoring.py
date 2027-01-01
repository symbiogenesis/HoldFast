# SPDX-License-Identifier: Apache-2.0
"""Source-preserving authoring checks for the mathematical parser and elaborator."""

import re
from collections.abc import Sequence
from dataclasses import dataclass
from typing import cast

from toolchain import mathematical, parser
from toolchain.ast import MAX_SOURCE_BYTES, HoldFastError, SourceSites
from toolchain.authoring import Finding, is_camel_case, is_pascal_case
from toolchain.elaborate import CheckedElaboration, elaborate
from toolchain.surface_syntax import nodes, strip_spans

type Node = dict[str, parser.Json]


def _start(node: Node) -> int:
    return cast("Sequence[int]", node["span"])[0]


def _end(node: Node) -> int:
    return cast("Sequence[int]", node["span"])[1]


@dataclass(frozen=True)
class _LayoutToken:
    start: int
    spelling: bytes
    line_breaks_before: int
    is_comment: bool


def _attached_doc_comments(layout_tokens: list[_LayoutToken], index: int) -> tuple[bytes, ...]:
    comments = []
    while index and layout_tokens[index].line_breaks_before == 1:
        index -= 1
        previous = layout_tokens[index]
        if not previous.spelling.startswith(b"///") or (index and not previous.line_breaks_before):
            break
        comments.append(previous.spelling)
    return tuple(reversed(comments))


@dataclass
class Document:
    source: bytes
    ast: Node
    layout_tokens: list[_LayoutToken]
    parsed: Node
    documentation: dict[int, tuple[bytes, ...]]

    @classmethod
    def read(cls, compiled: parser.Build, source: bytes) -> Document:
        parsed = parser.parse_source(compiled, source, layout=True)
        ranges = cast("Sequence[Sequence[int]]", parsed.pop("layout"))
        ast = cast("Node", parsed["ast"])
        declarations = {_start(node) for node in nodes(ast) if "modifiers" in node}
        layout_tokens: list[_LayoutToken] = []
        documentation = {}
        cursor = 0
        for start, end in ranges:
            gap = source[cursor:start]
            breaks = gap.count(b"\n") + gap.count(b"\r") - gap.count(b"\r\n")
            value = source[start:end]
            layout_tokens.append(_LayoutToken(start, value, min(breaks, 2), value.startswith((b"//", b"/*"))))
            if start in declarations:
                documentation[start] = _attached_doc_comments(layout_tokens, len(layout_tokens) - 1)
            cursor = end
        return cls(source, ast, layout_tokens, parsed, documentation)

    def inspect(self, compiled: parser.Build, *, infer_grades: bool, annotations: bool) -> mathematical.Compilation:
        def omissions(original: CheckedElaboration) -> tuple[Finding, ...]:
            return _annotation_findings(compiled, self, original, infer_grades=infer_grades)

        return mathematical.inspect_source(self.source, self.parsed, infer_grades=infer_grades,
                                           extra_findings=omissions if annotations else None)

    def render(self) -> bytes:
        roles: dict[int, str] = {}
        after_contract = set()
        impl_target_ends: set[int] = set()
        effect_rows: dict[int, Node] = {}
        callable_rows: dict[int, Sequence[Node]] = {}
        expression_ends: dict[int, int] = {}
        tuple_patterns: dict[int, int] = {}
        for item in nodes(self.ast):
            kind = item["kind"]
            if kind in ("binary", "unary", "assignment"):
                roles[_start(cast("Node", item["operator"]))] = str(kind)
            elif kind == "calc_step":
                roles[_start(cast("Node", item["operator"]))] = "binary"
            elif kind == "ownership_loop":
                roles[_start(item)] = "ownership_loop"
            elif kind == "tuple_pattern":
                tuple_patterns[_start(item)] = _end(item) - 1
            elif kind == "grouped_pattern":
                roles[_start(item)] = "group_open"
            elif kind == "comparison_chain":
                for op in cast("Sequence[Node]", item["operators"]):
                    roles[_start(op)] = "binary"
            elif kind in ("contract", "effects", "type_constraint"):
                roles[_start(item)] = "contract"
                after_contract.add(_end(item))
                if kind == "effects":
                    effect_rows[_start(item)] = item
                if kind == "type_constraint":
                    roles[_start(cast("Node", item["parameter"]))] = "constraint_parameter"
            elif kind == "impl":
                impl_target_ends.add(cast("Sequence[int]", cast("Node", item["target"])["span"])[1])
            elif kind in ("lemma", "theorem"):
                body = item["body"]
                if isinstance(body, dict) and body.get("statements") == []:
                    roles[_start(body)] = "empty_proof"
            elif kind == "function_type":
                entries = cast("Sequence[Node]", item["effects"])
                if len(entries) > 1:
                    callable_rows[_start(entries[0])] = entries
            elif kind in ("function", "definition"):
                clauses = cast("Sequence[Node]", item["contracts"])
                body = item.get("body")
                expression_body = isinstance(body, dict) and body["kind"] == "expression_body"
                if (len(clauses) == 1 and clauses[0]["kind"] == "effects"
                        and (
                            expression_body
                            or (
                                kind == "definition"
                                and cast("Node", item["value"])["kind"] != "block"
                            )
                        )):
                    expression_ends[_start(clauses[0])] = _end(item)
        if impl_target_ends:
            for token in self.layout_tokens:
                if token.start + len(token.spelling) in impl_target_ends:
                    roles[token.start] = "impl_target_end"
        top_level = {_start(item) for item in cast("Sequence[Node]", self.ast["declarations"])}
        sections = set()
        compact_braces: dict[int, bytes] = {}
        in_group = False
        for index, token in enumerate(self.layout_tokens):
            if roles.get(token.start) == "group_open":
                in_group = True
            elif in_group and token.spelling == b"}":
                roles[token.start] = "group_close"
                in_group = False
            if (roles.get(token.start) == "empty_proof" and self.layout_tokens[index - 1].spelling == b"proof"
                    and self.layout_tokens[index + 1].spelling == b"}"):
                compact_braces[index] = b" "
                compact_braces[index + 1] = b""
            if token.start in top_level:
                first = index
                while (first and self.layout_tokens[first - 1].is_comment
                       and self.layout_tokens[first - 1].line_breaks_before):
                    first -= 1
                sections.add(first)

        result = bytearray()
        depth = 0
        pattern_closings: list[int] = []
        continuations: dict[int, int] = {}
        effect_end = 0
        for index, token in enumerate(self.layout_tokens):
            value = token.spelling
            if value == b"}" and roles.get(token.start) != "group_close":
                depth -= 1
            if index in compact_braces:
                result.extend(compact_braces[index])
            elif index:
                previous = self.layout_tokens[index - 1]
                left = previous.spelling
                breaks = int((value in (b"{", b"}", b"else") and roles.get(token.start) not in {"group_open", "group_close"})
                             or (left in (b"{", b"}", b";") and roles.get(previous.start) not in {"group_open", "group_close"}))
                indent = depth
                if value in (b";", b",", b")", b"]"):
                    breaks = 0
                if roles.get(token.start) == "contract" or (value != b";" and previous.start + len(left) in after_contract):
                    breaks = 1
                if roles.get(token.start) == "contract":
                    indent += 1
                if (row := effect_rows.get(token.start)) is not None:
                    effect_end = _end(row)
                    expr_end = expression_ends.get(token.start)
                    column = len(result[result.rfind(b"\n") + 1:].decode("utf-8"))
                    if (expr_end is not None and not previous.is_comment
                            and self._fits_on_line(index, expr_end, column + 1, roles)):
                        breaks = 0
                        after_contract.discard(effect_end)
                    elif not self._fits_on_line(index, effect_end, indent * 4, roles):
                        values = cast("Sequence[Node]", row["values"])
                        continuations.update((_start(entry), 2) for entry in values[1:])
                elif token.start < effect_end:
                    indent = depth + 2
                callable_entries = callable_rows.get(token.start)
                if callable_entries is not None:
                    column = len(result[result.rfind(b"\n") + 1:].decode("utf-8"))
                    if not self._fits_on_line(index, _end(callable_entries[-1]), column + 1, roles):
                        continuations.update((_start(entry), 1) for entry in callable_entries[1:])
                if token.is_comment or previous.is_comment:
                    breaks = token.line_breaks_before
                if token.start in continuations:
                    breaks = max(1, breaks)
                    indent = depth + continuations[token.start]
                if index in sections:
                    breaks = 2
                if pattern_closings:
                    # Line breaks govern [tuple pattern commas](../../docs/language/surface-grammar.md#concise-authoring-syntax).
                    if token.start == pattern_closings[-1]:
                        pattern_closings.pop()
                    breaks = token.line_breaks_before
                    indent = depth + len(pattern_closings)
                if breaks:
                    result.extend(b"\n" * breaks + b"    " * indent)
                elif _needs_space(previous, token, roles):
                    result.extend(b" ")
            result.extend(value)
            if len(result) >= MAX_SOURCE_BYTES:
                raise HoldFastError("limit", 1, 1, "formatted mathematical source exceeds the byte budget")
            if value == b"{" and roles.get(token.start) != "group_open":
                depth += 1
            if token.start in tuple_patterns:
                pattern_closings.append(tuple_patterns[token.start])
        result.extend(b"\n")
        return bytes(result)

    def _fits_on_line(self, index: int, end: int, width: int, roles: dict[int, str]) -> bool:
        previous = None
        while index < len(self.layout_tokens) and self.layout_tokens[index].start < end:
            token = self.layout_tokens[index]
            if token.is_comment or token.spelling in (b"{", b"}") or b"\n" in token.spelling:
                return False
            width += len(token.spelling.decode("utf-8"))
            if previous is not None and _needs_space(previous, token, roles):
                width += 1
            if width > 100:
                return False
            previous = token
            index += 1
        return True


def _needs_space(left: _LayoutToken, right: _LayoutToken, roles: dict[int, str]) -> bool:
    if left.is_comment or right.is_comment:
        return True
    before, after = left.spelling, right.spelling
    if roles.get(left.start) == "group_open" or roles.get(right.start) == "group_close":
        return False
    if before == b"?" and after in (b"?", b"."):
        return True
    if after == b":" and roles.get(left.start) in ("constraint_parameter", "impl_target_end"):
        return True
    if after in (b";", b",", b".", b":", b")", b"]", b"?") or before in (b".", b"(", b"["):
        return False
    if roles.get(left.start) == "unary":
        return before.isalpha()
    if after in (b"<", b">") and roles.get(right.start) != "binary":
        return False
    if before == b"<" and roles.get(left.start) != "binary":
        return False
    if after == b"(":
        return (roles.get(left.start) in ("binary", "assignment", "contract", "ownership_loop") or before in
                (b"if", b"while", b"match", b"when", b"foreach", b"forall", b"exists", b"let", b"in", b"return",
                 b"var", b"is", b"open", b"using", b"effect", b"assert", b"definition", b"public", b"private", b"internal", b"const",
                 b"=", b"==", b"=>", b"->", b"~>", b"|>", b",", b":"))
    return after != b"["


def format_document(compiled: parser.Build, original: Document) -> tuple[bytes, Document]:
    candidate = original.render()
    if candidate == original.source:
        return original.source, original
    checked = Document.read(compiled, candidate)
    if ([token.spelling for token in original.layout_tokens] != [token.spelling for token in checked.layout_tokens]
            or list(original.documentation.values()) != list(checked.documentation.values())
            or strip_spans(original.ast) != strip_spans(checked.ast)):
        raise HoldFastError("format", 1, 1, "formatting changed tokens, comments, documentation or syntax")
    if checked.render() != candidate:
        raise HoldFastError("format", 1, 1, "formatting did not reach a stable layout")
    return candidate, checked


def format_syntax(compiled: parser.Build, source: bytes) -> bytes:
    return format_document(compiled, Document.read(compiled, source))[0]


def format_checked(
    compiled: parser.Build, source: bytes, *, canonical: bool = True, infer_grades: bool = False,
    annotations: bool = False,
) -> tuple[bytes, mathematical.Compilation, mathematical.Compilation]:
    """Check authored and emitted bytes, obtaining token ranges only for layout or omission checks."""
    if not canonical and not annotations:
        parsed = parser.parse_source(compiled, source, surface=True)
        checked = mathematical.inspect_source(source, parsed, infer_grades=infer_grades)
        return source, checked, checked
    original = Document.read(compiled, source)
    checked_original = original.inspect(compiled, infer_grades=infer_grades, annotations=annotations)
    candidate, formatted = format_document(compiled, original) if canonical else (source, original)
    if formatted is original:
        return source, checked_original, checked_original
    return candidate, checked_original, formatted.inspect(compiled, infer_grades=infer_grades, annotations=annotations)


def lint_source(compiled: parser.Build, source: bytes, *, annotations: bool = False) -> tuple[Finding, ...]:
    document = Document.read(compiled, source)
    checked = document.inspect(compiled, infer_grades=False, annotations=annotations)
    return lint_document(source, document, checked.findings)


def lint_document(source: bytes, document: Document, checked: tuple[Finding, ...]) -> tuple[Finding, ...]:
    sites = SourceSites(source)
    findings = list(checked)
    record_fields = {_start(field) for item in nodes(document.ast) if item["kind"] == "record"
                     for field in cast("Sequence[Node]", item["parameters"])}
    bindings = {"parameter", "let", "var", "constant_local", "binding_pattern", "as_pattern", "foreach",
                "foreach_collection", "out_variable"}
    for item in nodes(document.ast):
        if (item["kind"] == "foreach_collection" and isinstance(index := item.get("index"), dict)
                and isinstance(text := index.get("text"), str) and not is_camel_case(text)):
            site = sites.at(_start(index))
            findings.append(Finding("HOLDFAST101", f"binding '{text}' should use camelCase", site.line, site.column))
        name = item.get("name")
        if not isinstance(name, dict) or not isinstance(spelling := name.get("text"), str):
            continue
        modifiers = item.get("modifiers")
        if isinstance(modifiers, list) and "public" in modifiers:
            site = sites.at(_start(name))
            if not is_pascal_case(spelling):
                findings.append(Finding("HOLDFAST100", f"public member '{spelling}' should use PascalCase",
                                        site.line, site.column))
            if item["kind"] in ("definition", "function", "constant") and not document.documentation[_start(item)]:
                findings.append(Finding("HOLDFAST102", f"public member '{spelling}' should have a /// documentation comment",
                                        site.line, site.column))
        if item["kind"] in bindings and _start(item) not in record_fields and not is_camel_case(spelling):
            site = sites.at(_start(name))
            findings.append(Finding("HOLDFAST101", f"binding '{spelling}' should use camelCase", site.line, site.column))
    return tuple(sorted(findings, key=lambda finding: (finding.line, finding.column, finding.code)))


def _annotation_terms(checked: CheckedElaboration) -> str:
    """Ignore only source-dependent hashes in replay comments, retaining the domain and erasure count."""
    terms = mathematical.gallina_without_source_digest(checked, checked.source_sha256)
    if "(* Graded replay " not in terms:
        return terms
    terms = re.sub(r"^(\(\* Graded replay \S+ \S+: SHA256 )[0-9a-f]{64}(?= \*\)$)", r"\1", terms, flags=re.MULTILINE)
    return re.sub(r"^(\(\* CBV erasure link for \S+: cert )[0-9a-f]{16}(?=, erased_dead=\d+ \*\)$)",
                  r"\1", terms, flags=re.MULTILINE)


def _annotation_findings(
    compiled: parser.Build, document: Document, original: CheckedElaboration, *, infer_grades: bool,
) -> tuple[Finding, ...]:
    """Check omission against the exact source and its resolved compiler output."""
    source = document.source
    sites = SourceSites(source)
    local_kinds = {"let", "var", "typed_local"}
    candidates: list[tuple[int, int, str]] = []
    for item in nodes(document.ast):
        kind = item["kind"]
        if kind in local_kinds and isinstance(annotation := item.get("type"), dict):
            first, last = cast("Sequence[int]", annotation["span"])
            candidates.append((first, last, "local type annotation"))
        elif kind == "generic_application":
            _, end_name = cast("Sequence[int]", cast("Node", item["value"])["span"])
            _, end_application = cast("Sequence[int]", item["span"])
            first = end_name
            while source[first:first + 1].isspace() and first < end_application:
                first += 1
            candidates.append((first, end_application, "explicit generic arguments"))
    findings: list[Finding] = []
    original_terms = _annotation_terms(original)
    for first, last, description in candidates:
        if any(token.is_comment and first <= token.start < last for token in document.layout_tokens):
            continue
        candidate = source[:first] + source[last:]
        try:
            checked = elaborate(candidate, parser.parse_source(compiled, candidate, surface=True), infer_grades=infer_grades)
        except HoldFastError:
            continue
        if _annotation_terms(checked) != original_terms:
            continue
        delta = last - first

        def relocate(offset: int, cut: int = first, shift: int = delta) -> int:
            return offset if offset < cut else offset - shift

        literal_types = {relocate(offset): value for offset, value in original.contextual_literal_types.items()
                         if not first <= offset < last}
        operations = {relocate(offset): value for offset, value in original.integer_operations.items()
                      if not first <= offset < last}
        calls = {relocate(offset): relocate(target) for offset, target in original.call_declarations.items()
                 if not first <= offset < last}
        if (literal_types == checked.contextual_literal_types and operations == checked.integer_operations
                and calls == checked.call_declarations):
            site = sites.at(first)
            findings.append(Finding("HOLDFAST133", f"{description} can be inferred with the same elaboration",
                                    site.line, site.column))
    return tuple(findings)
