# SPDX-License-Identifier: Apache-2.0
"""Bounded lowering inspection snapshots and offline query verification.

Contract owners:
- [Compiler inspection API](../../docs/tooling/tooling-protocols.md#compiler-inspection-api)
- [Q25az](../../PLAN.md#q25az)
"""

from __future__ import annotations

import json
import re
from bisect import bisect_left, bisect_right
from collections import Counter
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from heapq import heappop, heappush
from pathlib import Path
from typing import Final, cast

import tree_sitter_c
from tree_sitter import Language, Node, Parser, Query, QueryCursor

from toolchain import (
    elaborate as holdfast_elaborate,
)
from toolchain import math_inspection, solver_ledger, sync_lowering
from toolchain import (
    parser as holdfast_parser,
)
from toolchain.ast import MAX_SOURCE_BYTES, byte_line_starts, trivia_end
from toolchain.atomic import atomic_path
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes, exceeds_nesting, json_digest, unique_object
from toolchain.schema import validate
from toolchain.source import valid_source_offset
from toolchain.source_file import check_destination

SCHEMA_VERSION: Final = 2
VIEW: Final = "lowering"
CONFIGURATION: Final = "sync-lowering-v1"
TARGET: Final = "c11-clight"
MAX_EXPORT_BYTES: Final = 4_194_304
MAX_C_SOURCE_BYTES: Final = 4_194_304
MAX_QUERY_RESULTS: Final = 256
SCHEMA_PATH: Final = Path(__file__).with_name("lowering_inspection.schema.json")

SUPPORTED_VIEWS: Final[frozenset[str]] = frozenset({VIEW})
SUPPORTED_OPERATIONS: Final[frozenset[str]] = frozenset({
    "c-line-origin",
    "source-to-c",
    "erased-proofs",
    "operation-receipts",
    "resolved-calls",
    "two-phase-calls",
    "c-signatures",
    "c-function-at",
    "lowering-receipt",
})

_C_FUNCTION_HEADER: Final = re.compile(
    r"(?P<signature>static inline [^()]+ (?P<name>\w+)\([^()]*\))(?P<suffix>;| \{)"
)
_C_LINE_SPLICE: Final = re.compile(rb"\\\n")
_C_LANGUAGE: Final = Language(tree_sitter_c.language())
_C_CALL: Final = Query(
    _C_LANGUAGE, "(call_expression function: (identifier) @callee arguments: (argument_list) @args)",
)
_INLINE_PROOF_KEYWORD: Final = re.compile(rb"(assert|proof)\b")
_TOPLEVEL_PROOF_KINDS: Final[frozenset[str]] = frozenset({"theorem", "lemma", "definition"})
_VISIBILITY_MODIFIERS: Final[frozenset[bytes]] = frozenset({b"public", b"internal", b"private"})
_IDENT_BYTES: Final = re.compile(rb"[A-Za-z_][A-Za-z0-9_]*")


@dataclass(frozen=True, slots=True)
class VerifiedSnapshot:
    binding: dict[str, object]
    c_lines: list[str]
    signatures: list[dict[str, object]]
    function_ends: dict[str, int]
    publication: Mapping[str, object]
    source: bytes
    structure: _CStructure


@dataclass(frozen=True, slots=True)
class _CStructure:
    headers: list[tuple[str, str, int, int]]
    calls: dict[str, list[int]]
    root: Node
    splices: list[int]

    def line(self, node: Node) -> int:
        return node.start_point.row + 1 + bisect_right(self.splices, node.start_byte)


def _parse_c(c_source: bytes) -> _CStructure:
    """Parse emitted C after line splicing, recovering physical rows for the source map."""
    raw = c_source.replace(b"\r\n", b"\n")
    splices = [m.start() - 2 * i for i, m in enumerate(_C_LINE_SPLICE.finditer(raw))]
    code = _C_LINE_SPLICE.sub(b"", raw)
    root = Parser(_C_LANGUAGE).parse(code).root_node
    headers: list[tuple[str, str, int, int]] = []
    for node in root.named_children:
        if node.type not in {"declaration", "function_definition"}:
            continue
        decl = node.child_by_field_name("declarator")
        if decl is None or decl.type != "function_declarator":
            continue
        identifier = decl.child_by_field_name("declarator")
        if identifier is None or identifier.type != "identifier":
            continue
        start = node.start_point.row + 1 + bisect_right(splices, node.start_byte)
        end = node.end_point.row + 1 + bisect_left(splices, node.end_byte)
        suffix = ";" if node.type == "declaration" else " {"
        headers.append((code[identifier.start_byte:identifier.end_byte].decode(), suffix, start, end))

    calls: dict[str, list[int]] = {}
    for _, match in QueryCursor(_C_CALL).matches(root):
        callee, args = match["callee"][0], match["args"][0]
        before = bisect_right(splices, callee.start_byte)
        if (before == bisect_right(splices, args.start_byte) and callee.start_point.row == args.start_point.row
                and not code[callee.end_byte:args.start_byte].strip()):
            name = code[callee.start_byte:callee.end_byte].decode()
            calls.setdefault(name, []).append(callee.start_point.row + 1 + before)
    return _CStructure(headers, calls, root, splices)


def _snapshot_digest(snapshot: Mapping[str, object], binding: Mapping[str, object]) -> str:
    return json_digest({
        **snapshot,
        "binding": {key: value for key, value in binding.items() if key != "snapshot_sha256"},
    })


def _span_line_range(starts: Sequence[int], span: Sequence[int]) -> tuple[int, int]:
    start, end = span
    return bisect_right(starts, start), bisect_right(starts, max(start, end - 1))


def _refuse(
    code: str,
    message: str,
    *,
    operation: str | None = None,
    binding: Mapping[str, object] | None = None,
    detail: Mapping[str, object] | None = None,
) -> dict[str, object]:
    response: dict[str, object] = {
        "schema": SCHEMA_VERSION,
        "view": VIEW,
        "status": "refused",
        "complete": False,
        "code": code,
        "reason": code,
        "message": message,
        "operation": operation,
        "total": 0,
        "truncated": False,
        "items": [],
    }
    if binding is not None:
        response["binding"] = dict(binding)
    if detail is not None:
        response["detail"] = dict(detail)
    return response


def export_lowering_snapshot(
    root: Path,
    source_path: Path,
    *,
    output_path: Path | None = None,
    request: Mapping[str, object] | None = None,
) -> dict[str, object]:
    """Export a bounded lowering inspection snapshot and optionally query the same build."""
    source = holdfast_parser.read_source(source_path)
    with holdfast_parser.cached_build(root) as compiled:
        parsed = holdfast_parser.parse_source(compiled, source, surface=True)
        producer = math_inspection.producer_identity(root, compiled)

    checked = holdfast_elaborate.elaborate(source, parsed)
    solver_ledger.check_kernel_profile(checked.gallina)
    if ledger := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"{source_path} relies on solver axioms: {ledger}")

    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    receipt = dict(lowered.receipt)
    c_source = lowered.c_source.encode("utf-8")
    if len(c_source) > MAX_C_SOURCE_BYTES:
        raise ValueError(f"lowered C exceeds {MAX_C_SOURCE_BYTES} bytes")

    binding: dict[str, object] = {
        "uri": source_path.resolve().as_uri(),
        "view": VIEW,
        "module": lowered.module_name,
        "source_sha256": receipt["source_sha256"],
        "syntax_sha256": receipt["syntax_sha256"],
        "gallina_sha256": receipt["gallina_sha256"],
        "lowered_c_sha256": receipt["lowered_c_sha256"],
        "source_map_sha256": receipt["source_map_sha256"],
        "producer": producer,
        "configuration": CONFIGURATION,
        "target": TARGET,
        "coordinate_unit": "utf8-byte",
    }
    pending_producers = cast("dict[str, str]", receipt["pending_external_producers"])
    snapshot: dict[str, object] = {
        "schema": SCHEMA_VERSION,
        "view": VIEW,
        "status": "checked",
        "complete": True,
        "binding": binding,
        "module": lowered.module_name,
        "source_sha256": receipt["source_sha256"],
        "syntax_sha256": receipt["syntax_sha256"],
        "gallina_sha256": receipt["gallina_sha256"],
        "lowered_c_sha256": receipt["lowered_c_sha256"],
        "source_map_sha256": receipt["source_map_sha256"],
        "source_line_count": len(source.splitlines()),
        "c_line_count": len(lowered.c_source.splitlines()),
        "source_map": list(lowered.source_map),
        "lowering": {
            "executable_signatures": receipt["executable_signatures"],
            "resolved_calls": receipt["resolved_calls"],
            "erased_proof_sites": receipt["erased_proof_sites"],
            "operation_receipts": receipt["operation_receipts"],
            "pending_external_producers": pending_producers,
            "pending_external_producers_sha256": sha256_bytes(canonical_bytes(pending_producers)),
        },
        "receipt": receipt,
    }

    binding["snapshot_sha256"] = _snapshot_digest(snapshot, binding)
    encoded = canonical_bytes(snapshot) + b"\n"
    if len(encoded) > MAX_EXPORT_BYTES:
        raise ValueError(f"lowering inspection snapshot exceeds {MAX_EXPORT_BYTES} bytes")

    result = read_snapshot_query(encoded, source, c_source, request)
    if output_path is not None and result.get("status") != "refused":
        output_path.parent.mkdir(parents=True, exist_ok=True)
        check_destination(source_path, output_path)
        with atomic_path(output_path) as pending:
            pending.write_bytes(encoded)

    return result


def _verify_snapshot_binding(
    snapshot: Mapping[str, object],
    source: bytes,
    c_source: bytes,
    operation: str | None,
) -> tuple[VerifiedSnapshot | None, dict[str, object] | None]:
    if len(source) > MAX_SOURCE_BYTES or len(c_source) > MAX_C_SOURCE_BYTES:
        return None, _refuse("input-limit", "source or lowered C exceeds its byte limit", operation=operation)
    if type(snapshot.get("schema")) is not int or snapshot.get("schema") != SCHEMA_VERSION:
        return None, _refuse(
            "schema-version",
            f"unsupported lowering snapshot schema version: {snapshot.get('schema')!r}",
            operation=operation,
        )
    if snapshot.get("view") != VIEW:
        return None, _refuse(
            "unsupported-view",
            f"unsupported lowering snapshot view: {snapshot.get('view')!r}",
            operation=operation,
        )

    try:
        validate(SCHEMA_PATH, snapshot)
        binding = cast("dict[str, object]", snapshot["binding"])
        digest = _snapshot_digest(snapshot, binding)
    except (TypeError, ValueError, RecursionError):
        return None, _refuse("malformed-snapshot", "snapshot does not match lowering schema", operation=operation)
    if binding["snapshot_sha256"] != digest:
        return None, _refuse(
            "tampered-snapshot",
            "snapshot_sha256 does not match snapshot payload",
            operation=operation,
            binding=binding,
        )

    receipt = cast("dict[str, object]", snapshot["receipt"])
    lowering = cast("dict[str, object]", snapshot["lowering"])
    for key in ("module", "source_sha256", "syntax_sha256", "gallina_sha256", "lowered_c_sha256", "source_map_sha256"):
        if snapshot[key] != binding[key] or receipt[key] != binding[key]:
            return None, _refuse(
                "tampered-snapshot",
                f"snapshot or receipt {key} disagrees with binding",
                operation=operation,
                binding=binding,
            )

    for key, value in lowering.items():
        expected = json_digest(receipt["pending_external_producers"]) if key == "pending_external_producers_sha256" else receipt[key]
        if value != expected:
            return None, _refuse(
                "tampered-snapshot", f"lowering {key} disagrees with receipt", operation=operation, binding=binding,
            )

    source_map = cast("list[dict[str, object]]", snapshot["source_map"])
    if json_digest(source_map) != binding["source_map_sha256"]:
        return None, _refuse(
            "tampered-source-map",
            "source_map does not match bound source_map_sha256",
            operation=operation,
            binding=binding,
        )

    if sha256_bytes(source) != binding.get("source_sha256"):
        return None, _refuse(
            "stale-input",
            "HoldFast source bytes differ from snapshot source_sha256",
            operation=operation,
            binding=binding,
            detail={"input": "source"},
        )
    if sha256_bytes(c_source) != binding.get("lowered_c_sha256"):
        return None, _refuse(
            "stale-input",
            "lowered C source bytes differ from snapshot lowered_c_sha256",
            operation=operation,
            binding=binding,
            detail={"input": "c_source"},
        )

    try:
        source.decode("utf-8")
        c_text = c_source.decode("utf-8")
    except UnicodeError:
        return None, _refuse("malformed-input", "source and lowered C must be UTF-8", operation=operation, binding=binding)
    source_count = len(source.splitlines())
    c_lines = c_text.splitlines()
    c_count = len(c_lines)
    if snapshot["source_line_count"] != source_count or snapshot["c_line_count"] != c_count:
        return None, _refuse("malformed-snapshot", "line counts disagree with input bytes", operation=operation, binding=binding)
    if not _valid_locations(source_map, receipt, source, c_count):
        return None, _refuse(
            "malformed-snapshot", "lowering locations disagree with bound inputs", operation=operation, binding=binding,
        )
    if not _valid_operation_origins(source_map, receipt):
        return None, _refuse(
            "malformed-snapshot", "operation receipt origins disagree with the source map",
            operation=operation, binding=binding,
        )
    structure = _parse_c(c_source)
    if not _valid_inline_erasure(source_map, receipt, source, structure):
        return None, _refuse(
            "malformed-snapshot",
            "erased proof declarations or inline sites disagree with the source map, authored spans, or emitted C",
            operation=operation,
            binding=binding,
        )
    if not _valid_calls(source_map, receipt, structure):
        return None, _refuse(
            "malformed-snapshot", "lowered calls disagree with source-map or C sites", operation=operation, binding=binding,
        )
    try:
        signatures, function_ends = _c_function_origins(
            cast("list[dict[str, object]]", receipt["executable_signatures"]), source_map, c_lines, structure,
        )
    except ValueError as error:
        return None, _refuse("malformed-snapshot", str(error), operation=operation, binding=binding)
    if structure.root.has_error:
        return None, _refuse(
            "malformed-snapshot", "Tree-sitter found invalid C syntax", operation=operation, binding=binding,
        )
    return VerifiedSnapshot(binding, c_lines, signatures, function_ends, snapshot, source, structure), None


def _valid_locations(
    source_map: Sequence[Mapping[str, object]], receipt: Mapping[str, object], source: bytes, c_count: int,
) -> bool:
    starts = byte_line_starts(source)

    def valid_span(span: object) -> bool:
        start, end = cast("list[int]", span)
        return start <= end and all(valid_source_offset(offset, source) for offset in (start, end))

    def valid_position(site: Mapping[str, object], span: object) -> bool:
        if not valid_span(span):
            return False
        start = cast("list[int]", span)[0]
        line = bisect_right(starts, start)
        column = len(source[starts[line - 1]:start].decode("utf-8")) + 1
        return (site["source_line"], site["source_column"]) == (line, column)

    def valid_c_range(site: Mapping[str, object]) -> bool:
        start = cast("int", site["c_start_line"])
        end = cast("int", site["c_end_line"])
        return 1 <= start <= end <= c_count

    for entry in source_map:
        if not valid_position(entry, entry["source_span"]):
            return False
        if entry["rule_family"] == "erased_proof":
            if (entry["c_start_line"], entry["c_end_line"]) != (0, 0):
                return False
        elif not valid_c_range(entry):
            return False
    for key in ("executable_signatures", "erased_proof_sites", "operation_receipts", "resolved_calls", "two_phase_calls"):
        for site in cast("list[dict[str, object]]", receipt[key]):
            if key in {"erased_proof_sites", "operation_receipts"}:
                if not valid_position(site, site["span"]):
                    return False
            elif not valid_span(site["span"]):
                return False
            if key == "resolved_calls" and not valid_span(site["callee_span"]):
                return False
            if key in {"operation_receipts", "resolved_calls", "two_phase_calls"} and not valid_c_range(site):
                return False
    return True


def _valid_operation_origins(
    source_map: Sequence[Mapping[str, object]], receipt: Mapping[str, object],
) -> bool:
    def statement_key(site: Mapping[str, object]) -> tuple[str, int, int]:
        return cast("str", site["declaration"]), cast("int", site["c_start_line"]), cast("int", site["c_end_line"])

    statement_spans: dict[tuple[str, int, int], list[list[int]]] = {}
    for entry in source_map:
        if entry["rule_family"] not in {"erased_proof", "two_phase_receiver"}:
            statement_spans.setdefault(statement_key(entry), []).append(cast("list[int]", entry["source_span"]))
    for operation in cast("list[dict[str, object]]", receipt["operation_receipts"]):
        start, end = cast("list[int]", operation["span"])
        if not any(
            statement_start <= start < end <= statement_end
            for statement_start, statement_end in statement_spans.get(statement_key(operation), [])
        ):
            return False
    return True


def _valid_toplevel_erasure_header(span_bytes: bytes, kind: str, declaration: str) -> bool:
    first = _IDENT_BYTES.match(span_bytes, 0)
    if first is None:
        return False
    if first.group() in _VISIBILITY_MODIFIERS:
        after_vis = trivia_end(span_bytes, first.end(), block_comments=True)
        if after_vis < 0 or after_vis >= len(span_bytes):
            return False
        kw = _IDENT_BYTES.match(span_bytes, after_vis)
    else:
        kw = first
    if kw is None or kw.group() != kind.encode("ascii"):
        return False
    after_kw = trivia_end(span_bytes, kw.end(), block_comments=True)
    if after_kw <= kw.end() or after_kw >= len(span_bytes):
        return False
    target = declaration.encode("utf-8")
    if kind in {"theorem", "lemma"}:
        name = _IDENT_BYTES.match(span_bytes, after_kw)
        return name is not None and name.group() == target

    pos = after_kw
    length = len(span_bytes)
    found_name = False
    while pos < length:
        next_pos = trivia_end(span_bytes, pos, block_comments=True)
        if next_pos < 0:
            return False
        pos = next_pos
        if pos >= length:
            break
        if span_bytes.startswith(b"=>", pos) or span_bytes[pos] in b"{;":
            return found_name
        token = _IDENT_BYTES.match(span_bytes, pos)
        if token is not None:
            if token.group() == target:
                found_name = True
            pos = token.end()
        else:
            pos += 1
    return False


def _valid_inline_erasure(
    source_map: Sequence[Mapping[str, object]],
    receipt: Mapping[str, object],
    source: bytes,
    structure: _CStructure,
) -> bool:
    mapped: set[tuple[object, int, int]] = set()
    non_erased_decls: set[str] = set()
    for entry in source_map:
        if entry["rule_family"] == "erased_proof":
            start, end = cast("list[int]", entry["source_span"])
            key = (entry["declaration"], start, end)
            if key in mapped:
                return False
            mapped.add(key)
        else:
            non_erased_decls.add(cast("str", entry["declaration"]))

    exec_names = {
        cast("str", sig["name"])
        for sig in cast("list[dict[str, object]]", receipt["executable_signatures"])
    }
    seen_toplevel: set[tuple[str, int, int]] = set()
    toplevel_names: set[str] = set()

    for site in cast("list[dict[str, object]]", receipt["erased_proof_sites"]):
        kind = cast("str", site["kind"])
        declaration = cast("str", site["declaration"])
        start, end = cast("list[int]", site["span"])
        if kind in _TOPLEVEL_PROOF_KINDS:
            top_key = (declaration, start, end)
            if (
                start >= end
                or top_key in seen_toplevel
                or declaration in exec_names
                or declaration in non_erased_decls
                or not _valid_toplevel_erasure_header(source[start:end], kind, declaration)
            ):
                return False
            seen_toplevel.add(top_key)
            toplevel_names.add(declaration)
            continue

        key = (declaration, start, end)
        keyword = _INLINE_PROOF_KEYWORD.match(source, start, end)
        if key not in mapped or keyword is None or keyword.end() == end or keyword[0].decode("ascii") != kind:
            return False
        mapped.remove(key)

    return not mapped and not any(name in toplevel_names for name, _, _, _ in structure.headers)


def _distinct_call_tokens(lines: Sequence[int], ranges: Sequence[tuple[int, int]]) -> bool:
    """Give each recorded range a different token, choosing the earliest closing range first."""
    unstarted = iter(sorted(ranges))
    interval = next(unstarted, None)
    ends: list[int] = []
    for line in lines:
        while interval is not None and interval[0] <= line:
            heappush(ends, interval[1])
            interval = next(unstarted, None)
        if ends and heappop(ends) < line:
            return False
    return interval is None and not ends


def _valid_calls(
    source_map: Sequence[Mapping[str, object]], receipt: Mapping[str, object], structure: _CStructure,
) -> bool:
    def site_key(site: Mapping[str, object], caller: str) -> tuple[str, int, int]:
        return cast("str", site[caller]), cast("int", site["c_start_line"]), cast("int", site["c_end_line"])

    resolved_calls = cast("list[dict[str, object]]", receipt["resolved_calls"])
    two_phase_calls = cast("list[dict[str, object]]", receipt["two_phase_calls"])
    if len({site_key(call, "caller") for call in resolved_calls}) != len(resolved_calls):
        return False

    ranges_by_callee: dict[str, list[tuple[int, int]]] = {}
    authored_sites: set[tuple[str, int, int]] = set()
    for call in (*resolved_calls, *two_phase_calls):
        caller, c_start, c_end = site_key(call, "caller")
        start, end = cast("list[int]", call["span"])
        if start == end or (caller, start, end) in authored_sites:
            return False
        authored_sites.add((caller, start, end))
        ranges_by_callee.setdefault(cast("str", call["callee"]), []).append((c_start, c_end))

    if not all(_distinct_call_tokens(structure.calls.get(callee, []), ranges)
               for callee, ranges in ranges_by_callee.items()):
        return False

    declarations = {
        (decl["name"], *cast("list[int]", decl["span"]))
        for decl in cast("list[dict[str, object]]", receipt["executable_signatures"])
    }
    statement_sites: dict[tuple[str, int, int], list[list[int]]] = {}
    for entry in source_map:
        if entry["rule_family"] in {"call", "write"}:
            statement_sites.setdefault(site_key(entry, "declaration"), []).append(cast("list[int]", entry["source_span"]))

    def mapped_statement(call: Mapping[str, object]) -> bool:
        start, end = cast("list[int]", call["span"])
        return any(
            outer_start <= start < end <= outer_end
            for outer_start, outer_end in statement_sites.get(site_key(call, "caller"), [])
        )

    if any(
        (call["callee"], *cast("list[int]", call["callee_span"])) not in declarations
        or not mapped_statement(call)
        for call in resolved_calls
    ):
        return False

    receiver_sites = Counter(
        (*site_key(entry, "declaration"), *cast("list[int]", entry["source_span"]))
        for entry in source_map if entry["rule_family"] == "two_phase_receiver"
    )
    receiver_calls = Counter((*site_key(call, "caller"), *cast("list[int]", call["span"])) for call in two_phase_calls)
    return receiver_sites == receiver_calls


def _c_function_origins(
    signatures: Sequence[Mapping[str, object]], source_map: Sequence[Mapping[str, object]],
    c_lines: Sequence[str], structure: _CStructure,
) -> tuple[list[dict[str, object]], dict[str, int]]:
    """Check function ownership of map sites and resolve the retained runtime signatures."""
    authored_spans = {
        cast("str", signature["name"]): cast("list[int]", signature["span"])
        for signature in signatures
    }
    if len(authored_spans) != len(signatures):
        raise ValueError("duplicate authored runtime function in lowering receipt")
    names = set(authored_spans) | {cast("str", site["declaration"]) for site in source_map}
    if not names:
        return [], {}

    headers: dict[tuple[str, str], tuple[int, str]] = {}
    function_ends: dict[str, int] = {}
    for name, suffix, number, end in structure.headers:
        if name not in names:
            continue
        key = name, suffix
        match = _C_FUNCTION_HEADER.fullmatch(c_lines[number - 1])
        if match is None or (match["name"], match["suffix"]) != key:
            raise ValueError(f"C prototype and definition disagree for {name}")
        if key in headers:
            raise ValueError(f"duplicate C function header for {name}")
        headers[key] = number, match["signature"]
        if suffix == " {":
            if (end > len(c_lines) or c_lines[end - 1] != "}"
                    or any(line and not line.startswith("    ") for line in c_lines[number:end - 1])):
                raise ValueError(f"C definition does not have a closing line for {name}")
            function_ends[name] = end

    for name in sorted(names):
        prototype = headers.get((name, ";"))
        definition = headers.get((name, " {"))
        if prototype is None or definition is None or prototype[1] != definition[1] or prototype[0] >= definition[0]:
            raise ValueError(f"C prototype and definition disagree for {name}")

    for site in source_map:
        name = cast("str", site["declaration"])
        c_start = cast("int", site["c_start_line"])
        c_end = cast("int", site["c_end_line"])
        if c_start and not headers[(name, " {")][0] < c_start <= c_end < function_ends[name]:
            raise ValueError(f"C source-map site is outside the definition of {name}")
        if name in authored_spans:
            start, end = authored_spans[name]
            site_start, site_end = cast("list[int]", site["source_span"])
            if not start <= site_start <= site_end <= end:
                raise ValueError(f"lowering source-map sites disagree with authored declaration of {name}")

    items: list[dict[str, object]] = []
    for signature in signatures:
        name = cast("str", signature["name"])
        prototype = headers[(name, ";")]
        definition = headers[(name, " {")]
        start, end = cast("list[int]", signature["span"])
        if start == end:
            raise ValueError(f"lowering source-map sites disagree with authored declaration of {name}")
        items.append({
            "declaration": name,
            "source_span": [start, end],
            "source_signature": dict(signature),
            "c_signature": prototype[1],
            "c_prototype_line": prototype[0],
            "c_definition_line": definition[0],
        })
    return items, function_ends


def _c_function_at(
    functions: Sequence[Mapping[str, object]], function_ends: Mapping[str, int],
    c_lines: Sequence[str], c_line: int,
) -> list[dict[str, object]]:
    items: list[dict[str, object]] = []
    for function in functions:
        name = cast("str", function["declaration"])
        start = cast("int", function["c_definition_line"])
        end = function_ends[name]
        prototype = c_line == function["c_prototype_line"]
        if prototype or start <= c_line <= end:
            items.append({
                **function,
                "c_definition_end_line": end,
                "c_line": c_line,
                "c_text": c_lines[c_line - 1],
                "c_site": "prototype" if prototype else "definition",
            })
    return items


def _decode_publication(publication: bytes) -> tuple[dict[str, object] | None, dict[str, object] | None]:
    if len(publication) > MAX_EXPORT_BYTES:
        return None, _refuse("export-limit", f"snapshot exceeds {MAX_EXPORT_BYTES} bytes")
    if exceeds_nesting(publication, 32):
        return None, _refuse("malformed-json", "snapshot exceeds the JSON nesting limit")
    try:
        snapshot = json.loads(publication.decode("utf-8"), object_pairs_hook=unique_object)
    except (UnicodeError, ValueError):
        return None, _refuse("malformed-json", "snapshot must be unique-key UTF-8 JSON")
    if not isinstance(snapshot, dict):
        return None, _refuse("malformed-json", "snapshot must be a JSON object")
    return cast("dict[str, object]", snapshot), None


def verify_retained(publication: bytes, source: bytes, c_source: bytes) -> VerifiedSnapshot:
    """Return the checked publication and the same C tree used for origin verification."""
    data, refusal = _decode_publication(publication)
    if data is not None:
        verified, refusal = _verify_snapshot_binding(data, source, c_source, None)
        if verified is not None:
            return verified
    assert refusal is not None  # noqa: S101
    raise ValueError(f"{refusal['code']}: {refusal['message']}")


def read_snapshot_query(
    publication: bytes, source: bytes, c_source: bytes, request: Mapping[str, object] | None = None,
) -> dict[str, object]:
    """Verify retained snapshot bytes and optionally query them without compiler replay."""
    data, refusal = _decode_publication(publication)
    if data is None:
        assert refusal is not None  # noqa: S101
        return refusal
    if request is not None:
        return query_lowering_snapshot(data, source, c_source, request)
    _, refusal = _verify_snapshot_binding(data, source, c_source, None)
    return refusal if refusal is not None else data


def query_lowering_snapshot(
    snapshot: Mapping[str, object],
    source: bytes,
    c_source: bytes,
    request: Mapping[str, object],
) -> dict[str, object]:
    """Verify exact source and lowered-C bindings and execute one bounded lowering inspection query."""
    raw_op = request.get("operation")
    op_hint = raw_op if isinstance(raw_op, str) else None

    verified, refusal = _verify_snapshot_binding(snapshot, source, c_source, op_hint)
    if refusal is not None or verified is None:
        assert refusal is not None  # noqa: S101
        return refusal
    binding = verified.binding

    def refuse(code: str, message: str, *, operation: str | None = op_hint) -> dict[str, object]:
        return _refuse(code, message, operation=operation, binding=binding)

    if "schema" in request and (type(request["schema"]) is not int or request["schema"] not in (1, SCHEMA_VERSION)):
        return refuse("schema-version", f"unsupported query schema version: {request.get('schema')!r}")
    if "snapshot" in request and request["snapshot"] != binding["snapshot_sha256"]:
        return refuse("stale-snapshot", "query snapshot digest does not match snapshot binding")
    if "view" in request:
        req_view = request["view"]
        if not isinstance(req_view, str) or req_view not in SUPPORTED_VIEWS:
            return refuse("unsupported-view", f"unsupported inspection view: {req_view!r}")

    if not isinstance(raw_op, str) or raw_op not in SUPPORTED_OPERATIONS:
        return refuse("unsupported-operation", f"unsupported lowering operation: {raw_op!r}")
    operation = raw_op

    limit = request.get("limit", MAX_QUERY_RESULTS)
    if type(limit) is not int or not 1 <= limit <= MAX_QUERY_RESULTS:
        return refuse("query-limit", f"query limit must be an integer in 1..{MAX_QUERY_RESULTS}", operation=operation)

    allowed_keys = {"schema", "snapshot", "view", "operation", "limit"}
    if operation in {"c-line-origin", "c-function-at"}:
        allowed_keys.add("c_line")
    elif operation == "source-to-c":
        allowed_keys |= {"line", "declaration", "source_offset"}
    elif operation == "erased-proofs":
        allowed_keys |= {"declaration", "kind"}
    elif operation == "operation-receipts":
        allowed_keys |= {"declaration", "c_symbol", "rocq_theorem"}
    elif operation in {"resolved-calls", "two-phase-calls"}:
        allowed_keys |= {"caller", "callee"}
    elif operation == "c-signatures":
        allowed_keys.add("declaration")

    unknown_keys = set(request) - allowed_keys
    if unknown_keys:
        return refuse("malformed-request", f"unexpected query keys: {sorted(unknown_keys)}", operation=operation)

    source_map = cast("list[dict[str, object]]", snapshot["source_map"])
    lowering = cast("dict[str, object]", snapshot["lowering"])
    receipt = cast("dict[str, object]", snapshot["receipt"])
    op_receipts = cast("list[dict[str, object]]", lowering["operation_receipts"])
    resolved_calls = cast("list[dict[str, object]]", lowering["resolved_calls"])
    erased_sites = cast("list[dict[str, object]]", lowering["erased_proof_sites"])
    exec_sigs = cast("list[dict[str, object]]", lowering["executable_signatures"])
    exec_names = {str(sig["name"]) for sig in exec_sigs}

    source_line_count = cast("int", snapshot["source_line_count"])
    c_lines = verified.c_lines

    items: list[dict[str, object]] = []

    if operation == "c-line-origin":
        c_line = request.get("c_line")
        if type(c_line) is not int or not 1 <= c_line <= len(c_lines):
            return refuse(
                "invalid-c-line",
                f"c_line must be an integer in 1..{len(c_lines)}",
                operation=operation,
            )
        entry = sync_lowering.lookup_source_for_c_line(source_map, c_line)
        if entry is not None:
            decl = str(entry["declaration"])
            matched_ops = [
                dict(op)
                for op in op_receipts
                if str(op["declaration"]) == decl
                and int(cast("int", op["c_start_line"])) <= c_line <= int(cast("int", op["c_end_line"]))
            ]
            theorems = sorted({str(op["rocq_theorem"]) for op in matched_ops})
            span = cast("list[int]", entry["source_span"])
            items.append({
                "c_line": c_line,
                "c_start_line": entry["c_start_line"],
                "c_end_line": entry["c_end_line"],
                "source_span": span,
                "source_line": entry["source_line"],
                "source_column": entry["source_column"],
                "declaration": decl,
                "rule_family": entry["rule_family"],
                "source_text": source[span[0] : span[1]].decode("utf-8"),
                "c_text": c_lines[c_line - 1],
                "operation_receipts": matched_ops,
                "rocq_theorems": theorems,
                "rocq_theorem": theorems[0] if theorems else None,
            })

    elif operation == "source-to-c":
        has_line = "line" in request
        has_decl = "declaration" in request
        has_offset = "source_offset" in request
        if not (has_line or has_decl or has_offset):
            return refuse(
                "malformed-request", "source-to-c requires 'line', 'declaration' or 'source_offset'", operation=operation,
            )
        line_filter: int | None = None
        decl_filter: str | None = None
        offset_filter: int | None = None
        if has_line:
            raw_line = request["line"]
            if type(raw_line) is not int or not 1 <= raw_line <= source_line_count:
                return refuse(
                    "invalid-source-line",
                    f"line must be an integer in 1..{source_line_count}",
                    operation=operation,
                )
            line_filter = raw_line
        if has_decl:
            raw_decl = request["declaration"]
            if not isinstance(raw_decl, str) or not raw_decl:
                return refuse("malformed-request", "declaration must be a non-empty string", operation=operation)
            decl_filter = raw_decl
        if has_offset:
            raw_offset = request["source_offset"]
            if not valid_source_offset(raw_offset, source):
                return refuse("invalid-source-offset", "source_offset must be an exact UTF-8 boundary", operation=operation)
            offset_filter = raw_offset

        line_starts = byte_line_starts(source)
        seen_erased_spans: set[tuple[str, int, int]] = set()
        for entry in source_map:
            decl = str(entry["declaration"])
            if decl_filter is not None and decl != decl_filter:
                continue
            span = cast("list[int]", entry["source_span"])
            if offset_filter is not None and not span[0] <= offset_filter < span[1]:
                continue
            s_line, e_line = _span_line_range(line_starts, span)
            if line_filter is not None and not (s_line <= line_filter <= e_line):
                continue

            c_start = int(cast("int", entry["c_start_line"]))
            c_end = int(cast("int", entry["c_end_line"]))
            rule_family = str(entry["rule_family"])
            if rule_family == "erased_proof":
                seen_erased_spans.add((decl, span[0], span[1]))
                matched_ops: list[dict[str, object]] = []
                c_symbols: list[str] = []
            else:
                matched_ops = [
                    dict(op)
                    for op in op_receipts
                    if str(op["declaration"]) == decl
                    and not (
                        int(cast("int", op["c_end_line"])) < c_start
                        or int(cast("int", op["c_start_line"])) > c_end
                    )
                ]
                matched_calls = [
                    call
                    for call in resolved_calls
                    if str(call["caller"]) == decl
                    and not (
                        int(cast("int", call["c_end_line"])) < c_start
                        or int(cast("int", call["c_start_line"])) > c_end
                    )
                ]
                sym_list: list[str] = []
                for sym in (
                    *(str(op["c_symbol"]) for op in matched_ops),
                    *(str(call["callee"]) for call in matched_calls),
                    *([decl] if decl in exec_names or decl.startswith("hf_dispose_") else []),
                ):
                    if sym not in sym_list:
                        sym_list.append(sym)
                c_symbols = sym_list

            items.append({
                "declaration": decl,
                "source_span": span,
                "source_line": entry["source_line"],
                "source_column": entry["source_column"],
                "c_start_line": c_start,
                "c_end_line": c_end,
                "rule_family": rule_family,
                "c_function": decl if c_start > 0 else None,
                "c_symbols": c_symbols,
                "operation_receipts": matched_ops,
            })

        for site in erased_sites:
            decl = str(site["declaration"])
            span = cast("list[int]", site["span"])
            if (decl, span[0], span[1]) in seen_erased_spans:
                continue
            if decl_filter is not None and decl != decl_filter:
                continue
            if offset_filter is not None and not span[0] <= offset_filter < span[1]:
                continue
            s_line, e_line = _span_line_range(line_starts, span)
            if line_filter is not None and not (s_line <= line_filter <= e_line):
                continue
            items.append({
                "declaration": decl,
                "source_span": span,
                "source_line": site["source_line"],
                "source_column": site["source_column"],
                "c_start_line": 0,
                "c_end_line": 0,
                "rule_family": "erased_proof",
                "c_function": None,
                "c_symbols": [],
                "operation_receipts": [],
            })

    elif operation == "erased-proofs":
        decl_filter = request.get("declaration") if isinstance(request.get("declaration"), str) else None
        kind_filter = request.get("kind") if isinstance(request.get("kind"), str) else None
        if ("declaration" in request and decl_filter is None) or ("kind" in request and kind_filter is None):
            return refuse("malformed-request", "erased-proofs filters must be strings", operation=operation)
        for site in erased_sites:
            if decl_filter is not None and site["declaration"] != decl_filter:
                continue
            if kind_filter is not None and site["kind"] != kind_filter:
                continue
            span = cast("list[int]", site["span"])
            items.append({
                "declaration": site["declaration"],
                "kind": site["kind"],
                "source_span": span,
                "span": span,
                "source_line": site["source_line"],
                "source_column": site["source_column"],
                "c_start_line": 0,
                "c_end_line": 0,
            })

    elif operation == "operation-receipts":
        decl_filter = request.get("declaration") if isinstance(request.get("declaration"), str) else None
        sym_filter = request.get("c_symbol") if isinstance(request.get("c_symbol"), str) else None
        thm_filter = request.get("rocq_theorem") if isinstance(request.get("rocq_theorem"), str) else None
        if (
            ("declaration" in request and decl_filter is None)
            or ("c_symbol" in request and sym_filter is None)
            or ("rocq_theorem" in request and thm_filter is None)
        ):
            return refuse("malformed-request", "operation-receipts filters must be strings", operation=operation)
        for op in op_receipts:
            if decl_filter is not None and op["declaration"] != decl_filter:
                continue
            if sym_filter is not None and op["c_symbol"] != sym_filter:
                continue
            if thm_filter is not None and op["rocq_theorem"] != thm_filter:
                continue
            items.append(dict(op))

    elif operation in {"resolved-calls", "two-phase-calls"}:
        filters = {key: request[key] for key in ("caller", "callee") if key in request}
        if any(not isinstance(value, str) or not value for value in filters.values()):
            return refuse("malformed-request", "call filters must be non-empty strings", operation=operation)
        calls = resolved_calls if operation == "resolved-calls" else cast("list[dict[str, object]]", receipt["two_phase_calls"])
        for call in calls:
            if all(call[key] == value for key, value in filters.items()):
                start, end = cast("list[int]", call["span"])
                items.append({**call, "source_text": source[start:end].decode("utf-8")})

    elif operation in {"c-signatures", "c-function-at"}:
        declaration = request.get("declaration")
        if "declaration" in request and (not isinstance(declaration, str) or not declaration):
            return refuse("malformed-request", "declaration must be a non-empty string", operation=operation)
        c_line = request.get("c_line")
        if operation == "c-function-at" and (type(c_line) is not int or not 1 <= c_line <= len(c_lines)):
            return refuse("invalid-c-line", f"c_line must be an integer in 1..{len(c_lines)}", operation=operation)
        items = (
            _c_function_at(verified.signatures, verified.function_ends, c_lines, cast("int", c_line))
            if operation == "c-function-at"
            else [item for item in verified.signatures if declaration is None or item["declaration"] == declaration]
        )

    elif operation == "lowering-receipt":
        pending = cast("dict[str, str]", receipt["pending_external_producers"])
        items.append({
            "schema": receipt["schema"],
            "module": receipt["module"],
            "snapshot_sha256": binding["snapshot_sha256"],
            "source_sha256": receipt["source_sha256"],
            "syntax_sha256": receipt["syntax_sha256"],
            "gallina_sha256": receipt["gallina_sha256"],
            "lowered_c_sha256": receipt["lowered_c_sha256"],
            "source_map_sha256": receipt["source_map_sha256"],
            "producer": binding["producer"],
            "executable_signatures": exec_sigs,
            "resolved_calls_count": len(resolved_calls),
            "erased_proof_sites_count": len(erased_sites),
            "operation_receipts_count": len(op_receipts),
            "source_map_count": len(source_map),
            "pending_external_producers": dict(pending),
            "pending_external_producers_sha256": sha256_bytes(canonical_bytes(pending)),
        })

    truncated = len(items) > limit
    return {
        "schema": SCHEMA_VERSION,
        "view": VIEW,
        "binding": binding,
        "status": "partial" if truncated else "checked",
        "complete": not truncated,
        "reason": "result-limit" if truncated else None,
        "operation": operation,
        "total": len(items),
        "truncated": truncated,
        "items": items[:limit],
    }
