# SPDX-License-Identifier: Apache-2.0
"""Bounded compiler inspection snapshots and offline verification for mathematical HoldFast."""

import json
import re
import sys
from bisect import bisect_left
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import cast

from toolchain import elaborate, packages, parser, solver_ledger, trace_runtime
from toolchain.ast import MAX_SOURCE_BYTES, HoldFastError, position
from toolchain.elaborate_types import GallinaOrigin, Node
from toolchain.hashing import file_sha256, sha256_bytes, toolchain_source_hashes
from toolchain.jsonutil import unique_object
from toolchain.package_navigation import Navigation, Site, has_complete_reference_coverage
from toolchain.schema import validate
from toolchain.source import SourceIndex, valid_source_offset
from toolchain.surface_syntax import nodes

SCHEMA_VERSION = 1
CONFIGURATION = "math-default-v1"
TARGET = "rocq-gallina"
MAX_QUERY_RESULTS = 256
MAX_EXPORT_BYTES = 4_194_304
SCHEMA_PATH = Path(__file__).with_name("math_inspection.schema.json")
SUPPORTED_VIEWS = frozenset({"concrete", "resolved", "elaboration", "analysis"})
SUPPORTED_OPERATIONS = frozenset({
    "symbols",
    "symbol-at",
    "type-at",
    "references",
    "tokens",
    "token-at",
    "explain-obligation",
    "inspect-expansion",
    "specialization-at",
    "generated-origin",
    "effects-of",
    "assumptions",
})

_DECIMAL_RE = re.compile(r"[0-9](?:_?[0-9])*")
_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
_KEYWORDS = frozenset({
    "module", "public", "private", "internal", "const", "let", "var", "return", "if", "else",
    "true", "false", "Nat", "bool", "Unit", "char", "u8", "u16", "u32", "u64", "usize",
    "i8", "i16", "i32", "i64", "byte", "Prop", "record", "distinct", "union", "using",
    "interface", "impl", "import", "alias", "namespace", "as", "owned", "move", "in", "ref",
    "out", "ghost", "tracked", "scoped", "region", "captures", "grade", "domain", "requires",
    "ensures", "restores", "where", "invariant", "decreases", "progress", "view",
    "grows", "type", "proof", "effect", "resumes", "handle", "shallow", "with", "resume",
    "dispose", "rehandle", "await", "scope", "open", "lifts", "spawn", "commit", "on",
    "cancel", "canceled", "foreach", "while", "match", "break", "continue", "definition",
    "theorem", "lemma", "inductive", "coinductive", "universe", "forall", "exists", "assert",
    "by", "Fn", "FnMut", "FnOnce", "is", "laws", "carrier", "zero", "one", "add", "mul",
    "admits", "interpret", "shared",
})
_OPERATORS = frozenset({
    "==>", "<==>", "=>", "->", "|>", "==", "<=", ">=", "!=", "&&", "||",
    "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "..", "+", "-", "*", "/", "%", "<", ">",
    "=", "!", "&", "|", "^", "~", "?",
})
_CALLABLE_KINDS = frozenset({"function", "definition", "theorem", "lemma", "method", "implementation"})
_TYPE_CONTAINER_KINDS = frozenset({"record", "distinct", "union", "inductive", "interface", "impl"})


def _encoded(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, ensure_ascii=True, separators=(",", ":")).encode("utf-8")


def compiler_dependency_hashes(root: Path, compiled: parser.Build | None = None) -> dict[str, str]:
    """Hash local compiler, parser, and lock inputs without using platform-specific stat helpers."""
    optional = (
        root / "tools/opam/rocq.lock",
        root / "tools/opam/menhir.lock",
        root / "tools/pyproject.toml",
        root / "tools/uv.lock",
        SCHEMA_PATH,
    )
    hashes = toolchain_source_hashes(
        root,
        root / "tools/toolchain",
        optional_files=optional,
        resolve_paths=True,
    )
    if compiled is not None:
        hashes["holdfast-parser"] = file_sha256(compiled.executable)
        hashes["parser_runtime"] = parser.runtime_digest(compiled)
    return hashes


def producer_identity(root: Path, compiled: parser.Build | None = None) -> dict[str, object]:
    """Describe the active mathematical compiler and runtime closure."""
    images: dict[str, Path] = {"executable": Path(sys.executable)}
    if library := trace_runtime.configured_shared_library():
        images["shared-library"] = library
    producer: dict[str, object] = {
        "name": "holdfast-mathematical-elaboration",
        "stage": "mathematical-elaboration",
        "dependencies": compiler_dependency_hashes(root, compiled),
        "python": sys.version,
        "implementation": sys.implementation.name,
        "interpreter_sha256": trace_runtime.file_identity(images),
    }
    return {**producer, "version": sha256_bytes(_encoded(producer))}


def current_producer(root: Path) -> dict[str, object]:
    """Compute the live producer identity including the cached parser build."""
    with parser.cached_build(root) as compiled:
        return producer_identity(root, compiled)


def _build_binding(
    *,
    uri: str,
    source: bytes,
    dependencies: Mapping[str, str],
    producer: Mapping[str, object],
    configuration: str,
    target: str,
) -> dict[str, object]:
    core: dict[str, object] = {
        "uri": uri,
        "source_sha256": sha256_bytes(source),
        "dependencies": {str(k): str(v) for k, v in sorted(dependencies.items())},
        "producer": dict(producer),
        "configuration": configuration,
        "target": target,
        "coordinate_unit": "utf8-byte",
        "symbol_lifetime": "snapshot",
    }
    snapshot_sha256 = sha256_bytes(_encoded(core))
    return {**core, "snapshot_sha256": snapshot_sha256}


def _classify_token(text: str) -> str:
    if text.startswith("///"):
        return "documentation-comment"
    if text.startswith("//"):
        return "line-comment"
    if text.startswith("/*"):
        return "block-comment"
    if text.startswith(('"', '$"')):
        return "string"
    if text.startswith("'"):
        return "character" if len(text) >= 3 and text.endswith("'") else "lifetime"
    if text.startswith("?") and len(text) > 1 and text[1:].isidentifier():
        return "hole"
    if text[0].isdigit():
        return "decimal" if _DECIMAL_RE.fullmatch(text) else "number"
    if _IDENT_RE.fullmatch(text):
        return "keyword" if text in _KEYWORDS else "identifier"
    if text in _OPERATORS:
        return "operator"
    return "punctuation"


def _concrete_pieces(source: bytes, layout: Sequence[Sequence[int]]) -> list[dict[str, object]]:
    """Build contiguous non-empty concrete source pieces from surface layout ranges."""
    pieces: list[dict[str, object]] = []
    cursor = 0

    def append_piece(first: int, last: int, *, whitespace: bool = False) -> None:
        if first and source[first - 1 : first + 1] == b"\r\n":
            raise ValueError("concrete piece splits CRLF")
        text = source[first:last].decode("utf-8")
        pieces.append({"kind": "whitespace" if whitespace else _classify_token(text),
                       "text": text, "span": [first, last]})

    for item in layout:
        first, last = int(item[0]), int(item[1])
        if first < cursor or last <= first or last > len(source):
            raise ValueError("layout range is unordered or out of bounds")
        if cursor < first:
            gap = source[cursor:first]
            if any(byte not in b" \t\r\n" for byte in gap):
                raise ValueError("layout gap contains non-whitespace bytes")
            append_piece(cursor, first, whitespace=True)
        append_piece(first, last)
        cursor = last
    if cursor < len(source):
        gap = source[cursor:]
        if any(byte not in b" \t\r\n" for byte in gap):
            raise ValueError("trailing source contains non-whitespace bytes")
        append_piece(cursor, len(source), whitespace=True)
    return pieces


def _verify_concrete_pieces(pieces: Sequence[Mapping[str, object]], source: bytes) -> str | None:
    """Check contiguous UTF-8 byte reconstruction and piece kinds without parsing."""
    cursor = 0
    for piece in pieces:
        kind = piece.get("kind")
        text = piece.get("text")
        span = piece.get("span")
        if (
            not isinstance(kind, str)
            or not isinstance(text, str)
            or not text
            or not isinstance(span, list)
            or len(span) != 2
            or type(span[0]) is not int
            or type(span[1]) is not int
        ):
            return "tampered-concrete"
        first, last = span[0], span[1]
        if first != cursor or not first < last <= len(source):
            return "tampered-concrete"
        if source[first - 1 : first + 1] == b"\r\n":
            return "tampered-concrete"
        try:
            encoded = text.encode("utf-8")
        except UnicodeEncodeError:
            return "tampered-concrete"
        if encoded != source[first:last]:
            return "tampered-concrete"
        expected_kind = "whitespace" if not text.strip(" \t\r\n") else _classify_token(text)
        if kind != expected_kind:
            return "tampered-concrete"
        cursor = last
    if cursor != len(source):
        return "tampered-concrete"
    return None


def _slice(source: bytes, node: object) -> str:
    if not isinstance(node, dict):
        return ""
    span = cast("Sequence[int] | None", node.get("span"))
    if not isinstance(span, Sequence) or len(span) != 2:
        return ""
    return source[int(span[0]) : int(span[1])].decode("utf-8")


def _compact_type(source: bytes, node: object) -> str:
    text = " ".join(_slice(source, node).split())
    return text or "Unit"


def _visibility(modifiers: object) -> str:
    if isinstance(modifiers, list):
        for vis in ("public", "internal", "private"):
            if vis in modifiers:
                return vis
    return "private"


def _parameter_records(source: bytes, raw_params: object) -> list[dict[str, object]]:
    params: list[dict[str, object]] = []
    if not isinstance(raw_params, list):
        return params
    for raw in raw_params:
        if not isinstance(raw, dict):
            continue
        pnode = cast("Node", raw)
        pname_node = pnode.get("name")
        pname = cast("str", cast("Node", pname_node)["text"]) if isinstance(pname_node, dict) else None
        ptype_node = pnode.get("type")
        modifier: str | None = None
        if isinstance(ptype_node, dict) and ptype_node.get("kind") == "modified_type":
            mod_val = ptype_node.get("modifier")
            modifier = str(mod_val) if isinstance(mod_val, str) else None
        params.append({
            "name": pname,
            "type": _compact_type(source, ptype_node),
            "modifier": modifier,
            "const": bool(pnode.get("const", False)),
            "span": list(cast("Sequence[int]", pnode["span"])),
        })
    return params


def _callable_signature(
    kind: str,
    name: str,
    params: Sequence[Mapping[str, object]],
    return_type: str | None,
) -> str:
    formatted_params = ", ".join(
        f"{'const ' if p['const'] else ''}{p['type']} {p['name']}" if p["name"] else str(p["type"])
        for p in params
    )
    if kind in {"theorem", "lemma"}:
        return f"{kind} {name}({formatted_params}) -> Prop"
    ret = return_type or "Unit"
    return f"({formatted_params}) -> {ret}"


def _extract_module_ast(
    module_name: str,
    source: bytes,
    ast: Node,
    snapshot_id: str,
    declarations: list[dict[str, object]],
    imports: list[dict[str, object]],
    references: list[dict[str, object]],
    site_to_decl: dict[Site, str],
    decl_emitted: dict[str, str],
    nav: Navigation | None,
    module_elaborator: object | None,
) -> None:
    """Extract declarations, parameters, imports, and AST-backed links for one module."""
    seen_ref_keys: set[tuple[str, int, int, str]] = set()
    records_map = getattr(module_elaborator, "records", {})
    globals_map = getattr(module_elaborator, "globals", {})

    def add_decl(
        *,
        name: str,
        kind: str,
        visibility: str,
        span: list[int],
        name_span: list[int],
        signature: str,
        parameters: list[dict[str, object]],
        return_type: str | None,
        implements: str | None = None,
        emitted: str | None = None,
    ) -> str:
        decl_id = f"{snapshot_id}:decl:{len(declarations)}"
        record: dict[str, object] = {
            "id": decl_id,
            "name": name,
            "kind": kind,
            "visibility": visibility,
            "module": module_name,
            "span": span,
            "name_span": name_span,
            "signature": signature,
            "parameters": parameters,
            "return_type": return_type,
            "implements": implements,
        }
        declarations.append(record)
        site = Site(module_name, name_span[0], name_span[1])
        site_to_decl[site] = decl_id
        if emitted is None and nav is not None and site in nav.declarations:
            emitted = nav.declarations[site].emitted
        if emitted is not None:
            decl_emitted[decl_id] = emitted
        key = (decl_id, name_span[0], name_span[1], module_name)
        if key not in seen_ref_keys:
            seen_ref_keys.add(key)
            references.append({
                "symbol": decl_id,
                "span": list(name_span),
                "declaration": True,
                "module": module_name,
            })
        return decl_id

    def add_parameters(raw_params: object) -> None:
        if not isinstance(raw_params, list):
            return
        for raw in raw_params:
            if not isinstance(raw, dict):
                continue
            pnode = cast("Node", raw)
            pname_node = pnode.get("name")
            if not isinstance(pname_node, dict) or "span" not in pname_node:
                continue
            pname = str(pname_node["text"])
            pspan = [int(x) for x in cast("Sequence[int]", pnode["span"])]
            nspan = [int(x) for x in cast("Sequence[int]", pname_node["span"])]
            ptype = _compact_type(source, pnode.get("type"))
            add_decl(
                name=pname,
                kind="parameter",
                visibility="local",
                span=pspan,
                name_span=nspan,
                signature=ptype,
                parameters=[],
                return_type=ptype,
            )

    for raw_decl in cast("Sequence[Node]", ast.get("declarations", ())):
        kind = str(raw_decl["kind"])
        span = [int(x) for x in cast("Sequence[int]", raw_decl["span"])]
        if kind == "import":
            target_node = cast("Node", raw_decl["name"])
            target_mod = str(target_node["text"])
            alias_node = raw_decl.get("alias")
            alias = str(cast("Node", alias_node)["text"]) if isinstance(alias_node, dict) else None
            items_out: list[dict[str, object]] = []
            for raw_item in cast("Sequence[Node]", raw_decl.get("items") or ()):
                item_name_node = cast("Node", raw_item["name"])
                item_name = str(item_name_node["text"])
                item_alias_node = raw_item.get("alias")
                item_alias = str(cast("Node", item_alias_node)["text"]) if isinstance(item_alias_node, dict) else None
                target_id = next(
                    (
                        d["id"]
                        for d in declarations
                        if d["module"] == target_mod and d["name"] == item_name
                    ),
                    None,
                )
                items_out.append({
                    "name": item_name,
                    "alias": item_alias,
                    "symbol": cast("str | None", target_id),
                })
            imports.append({
                "module": module_name,
                "target_module": target_mod,
                "alias": alias,
                "items": items_out,
                "span": span,
            })
            continue

        vis = _visibility(raw_decl.get("modifiers"))
        if kind == "impl":
            target_node = cast("Node", raw_decl["target"])
            iface_node = cast("Node", raw_decl["interface"])
            target_text = _compact_type(source, target_node)
            iface_text = _compact_type(source, iface_node)
            iface_name_node = cast("Node", iface_node.get("name", iface_node))
            iface_simple = str(iface_name_node.get("text", iface_text)).rsplit(".", 1)[-1]
            iface_decl_id = next(
                (
                    cast("str", d["id"])
                    for d in reversed(declarations)
                    if d["kind"] == "interface" and d["name"] == iface_simple
                ),
                None,
            )
            if iface_decl_id is not None and isinstance(iface_name_node.get("span"), list):
                inspan = [int(x) for x in cast("Sequence[int]", iface_name_node["span"])]
                ikey = (iface_decl_id, inspan[0], inspan[1], module_name)
                if ikey not in seen_ref_keys:
                    seen_ref_keys.add(ikey)
                    references.append({
                        "symbol": iface_decl_id,
                        "span": inspan,
                        "declaration": False,
                        "module": module_name,
                    })
            nspan = [int(x) for x in cast("Sequence[int]", target_node["span"])]
            add_decl(
                name=f"impl {target_text} : {iface_text}",
                kind="impl",
                visibility=vis,
                span=span,
                name_span=nspan,
                signature=f"impl {target_text} : {iface_text}",
                parameters=[],
                return_type=None,
                implements=iface_decl_id,
            )
            for member in cast("Sequence[Node]", raw_decl.get("declarations", ())):
                mkind = str(member["kind"])
                mspan = [int(x) for x in cast("Sequence[int]", member["span"])]
                mname_node = cast("Node", member["name"])
                mnspan = [int(x) for x in cast("Sequence[int]", mname_node["span"])]
                mname = str(mname_node["text"])
                mvis = _visibility(member.get("modifiers"))
                if mkind == "associated_type":
                    mret = _compact_type(source, member.get("definition"))
                    add_decl(
                        name=mname,
                        kind="alias",
                        visibility=mvis,
                        span=mspan,
                        name_span=mnspan,
                        signature=f"type {mname} = {mret}",
                        parameters=[],
                        return_type=mret,
                    )
                    continue
                mparams = _parameter_records(source, member.get("parameters"))
                mret = _compact_type(source, member.get("result")) if member.get("result") is not None else None
                msite = Site(module_name, mnspan[0], mnspan[1])
                impl_target_id: str | None = None
                if nav is not None and msite in nav.declarations:
                    nav_impl = nav.declarations[msite].implements
                    if nav_impl is not None:
                        impl_target_id = site_to_decl.get(nav_impl)
                add_decl(
                    name=mname,
                    kind="implementation",
                    visibility=mvis,
                    span=mspan,
                    name_span=mnspan,
                    signature=_callable_signature(mkind, mname, mparams, mret),
                    parameters=mparams,
                    return_type=mret,
                    implements=impl_target_id,
                )
                add_parameters(member.get("parameters"))
            continue

        name_node = cast("Node", raw_decl["name"])
        name = str(name_node["text"])
        nspan = [int(x) for x in cast("Sequence[int]", name_node["span"])]
        if kind in {"record", "distinct"}:
            params = _parameter_records(source, raw_decl.get("parameters"))
            rec_info = records_map.get(name)
            emitted_rec = getattr(rec_info, "type_const", None)
            add_decl(
                name=name,
                kind=kind,
                visibility=vis,
                span=span,
                name_span=nspan,
                signature=f"{kind} {name}({', '.join(f'{p['type']} {p['name']}' for p in params)})",
                parameters=params,
                return_type="Type",
                emitted=emitted_rec if isinstance(emitted_rec, str) else None,
            )
            for raw_field in cast("Sequence[Node]", raw_decl.get("parameters", ())):
                f_name_node = raw_field.get("name")
                if not isinstance(f_name_node, dict):
                    continue
                fspan = [int(x) for x in cast("Sequence[int]", raw_field["span"])]
                fnspan = [int(x) for x in cast("Sequence[int]", f_name_node["span"])]
                ftype = _compact_type(source, raw_field.get("type"))
                add_decl(
                    name=str(f_name_node["text"]),
                    kind="field",
                    visibility=vis,
                    span=fspan,
                    name_span=fnspan,
                    signature=ftype,
                    parameters=[],
                    return_type=ftype,
                )
            for member in cast("Sequence[Node]", raw_decl.get("declarations", ())):
                mkind = str(member["kind"])
                mspan = [int(x) for x in cast("Sequence[int]", member["span"])]
                mname_node = cast("Node", member["name"])
                mnspan = [int(x) for x in cast("Sequence[int]", mname_node["span"])]
                mname = str(mname_node["text"])
                mvis = _visibility(member.get("modifiers"))
                mparams = _parameter_records(source, member.get("parameters"))
                mret_node = member.get("type") if mkind == "property" else member.get("result")
                mret = _compact_type(source, mret_node) if mret_node is not None else None
                m_emitted = None
                if rec_info is not None:
                    method_obj = rec_info.methods.get(mname)
                    if method_obj is not None:
                        m_emitted = str(method_obj.method_const)
                add_decl(
                    name=f"{name}.{mname}",
                    kind="property" if mkind == "property" else "method",
                    visibility=mvis,
                    span=mspan,
                    name_span=mnspan,
                    signature=_callable_signature(mkind, f"{name}.{mname}", mparams, mret),
                    parameters=mparams,
                    return_type=mret,
                    emitted=m_emitted,
                )
                add_parameters(member.get("parameters"))
        elif kind in {"union", "inductive"}:
            add_decl(
                name=name,
                kind=kind,
                visibility=vis,
                span=span,
                name_span=nspan,
                signature=f"{kind} {name}",
                parameters=[],
                return_type="Type",
            )
            for ctor in cast("Sequence[Node]", raw_decl.get("constructors", ())):
                cspan = [int(x) for x in cast("Sequence[int]", ctor["span"])]
                cname_node = cast("Node", ctor["name"])
                cnspan = [int(x) for x in cast("Sequence[int]", cname_node["span"])]
                cname = str(cname_node["text"])
                cparams = _parameter_records(source, ctor.get("parameters"))
                add_decl(
                    name=cname,
                    kind="constructor",
                    visibility=vis,
                    span=cspan,
                    name_span=cnspan,
                    signature=_callable_signature("constructor", cname, cparams, name),
                    parameters=cparams,
                    return_type=name,
                )
                for raw_field in cast("Sequence[Node]", ctor.get("parameters", ())):
                    f_name_node = raw_field.get("name")
                    if not isinstance(f_name_node, dict):
                        continue
                    fspan = [int(x) for x in cast("Sequence[int]", raw_field["span"])]
                    fnspan = [int(x) for x in cast("Sequence[int]", f_name_node["span"])]
                    ftype = _compact_type(source, raw_field.get("type"))
                    add_decl(
                        name=str(f_name_node["text"]),
                        kind="field",
                        visibility=vis,
                        span=fspan,
                        name_span=fnspan,
                        signature=ftype,
                        parameters=[],
                        return_type=ftype,
                    )
        elif kind == "interface":
            add_decl(
                name=name,
                kind="interface",
                visibility=vis,
                span=span,
                name_span=nspan,
                signature=f"interface {name}",
                parameters=[],
                return_type="Type",
            )
            for member in cast("Sequence[Node]", raw_decl.get("declarations", ())):
                mkind = str(member["kind"])
                mspan = [int(x) for x in cast("Sequence[int]", member["span"])]
                mname_node = cast("Node", member["name"])
                mnspan = [int(x) for x in cast("Sequence[int]", mname_node["span"])]
                mname = str(mname_node["text"])
                mvis = _visibility(member.get("modifiers"))
                if mkind == "associated_type":
                    add_decl(
                        name=mname,
                        kind="alias",
                        visibility=mvis,
                        span=mspan,
                        name_span=mnspan,
                        signature=f"type {mname}",
                        parameters=[],
                        return_type="Type",
                    )
                    continue
                mparams = _parameter_records(source, member.get("parameters"))
                mret = _compact_type(source, member.get("result")) if member.get("result") is not None else "Prop"
                add_decl(
                    name=mname,
                    kind="method",
                    visibility=mvis,
                    span=mspan,
                    name_span=mnspan,
                    signature=_callable_signature(mkind, mname, mparams, mret),
                    parameters=mparams,
                    return_type=mret,
                )
                add_parameters(member.get("parameters"))
        else:
            params = _parameter_records(source, raw_decl.get("parameters"))
            if kind in {"theorem", "lemma"}:
                ret_type: str | None = "Prop"
            elif kind in {"constant", "alias", "property"}:
                ret_type = _compact_type(source, raw_decl.get("type"))
            elif kind in {"domain", "effect_set"}:
                ret_type = None
            else:
                ret_type = _compact_type(source, raw_decl.get("result")) if raw_decl.get("result") is not None else "Unit"
            binding = globals_map.get(name)
            emitted_val = (
                str(binding.term.value)
                if binding is not None and getattr(binding.term, "kind", None) == "const"
                else None
            )
            sig = (
                f"{kind} {name} : {ret_type}"
                if kind in {"constant", "alias", "property"} and ret_type is not None
                else f"{kind} {name}"
                if kind in {"domain", "effect_set"}
                else _callable_signature(kind, name, params, ret_type)
            )
            add_decl(
                name=name,
                kind=kind,
                visibility=vis,
                span=span,
                name_span=nspan,
                signature=sig,
                parameters=params,
                return_type=ret_type,
                emitted=emitted_val,
            )
            add_parameters(raw_decl.get("parameters"))


def _enclosing_declaration(
    declarations: Sequence[Mapping[str, object]],
    module_name: str,
    start: int,
    end: int,
) -> str | None:
    best_id: str | None = None
    best_width = sys.maxsize
    for decl in declarations:
        if decl["module"] != module_name:
            continue
        d_first, d_last = cast("list[int]", decl["span"])
        if d_first <= start and end <= d_last:
            width = d_last - d_first
            if width < best_width:
                best_width = width
                best_id = cast("str", decl["id"])
    return best_id


def _ledger_offsets(source: bytes, entries: Sequence[solver_ledger.TrustedObligation]) -> tuple[int, ...]:
    if not entries:
        return ()
    index = SourceIndex(source)
    return tuple(index.byte_offset(entry.line, entry.column) for entry in entries)


def _trust_status(sites: Sequence[int], first: int, last: int) -> str:
    """Include every solver export for a grouped theorem or restoration in sorted site order."""
    index = bisect_left(sites, first)
    return "solver-trusted" if index < len(sites) and sites[index] < last else "discharged"


def _extract_checked_analysis_and_elaboration(
    *,
    primary_module: str,
    sources_by_module: Mapping[str, bytes],
    asts_by_module: Mapping[str, Node],
    elaborators_by_module: Mapping[str, elaborate._Elaborator],
    gallina_by_module: Mapping[str, str],
    origins: Sequence[GallinaOrigin],
    nav: Navigation,
    snapshot_id: str,
    declarations: list[dict[str, object]],
    references: list[dict[str, object]],
    site_to_decl: dict[Site, str],
    decl_emitted: Mapping[str, str],
) -> tuple[dict[str, object], dict[str, object]]:
    """Collect cross-module references, origins, specializations, effects, obligations, and ledger assumptions."""
    seen_refs: set[tuple[str, int, int, str]] = {
        (
            cast("str", ref["symbol"]),
            cast("list[int]", ref["span"])[0],
            cast("list[int]", ref["span"])[1],
            cast("str", ref["module"]),
        )
        for ref in references
    }
    for site, nav_decl in sorted(nav.declarations.items()):
        if site not in site_to_decl:
            decl_id = f"{snapshot_id}:decl:{len(declarations)}"
            declarations.append({
                "id": decl_id,
                "name": nav_decl.name,
                "kind": nav_decl.kind if nav_decl.kind in {"function", "definition", "theorem", "lemma", "constant", "alias", "property", "method", "implementation", "parameter"} else "local",
                "visibility": "local",
                "module": site.module,
                "span": [site.start, site.end],
                "name_span": [site.start, site.end],
                "signature": nav_decl.name,
                "parameters": [],
                "return_type": None,
                "implements": site_to_decl.get(nav_decl.implements) if nav_decl.implements is not None else None,
            })
            site_to_decl[site] = decl_id
            key = (decl_id, site.start, site.end, site.module)
            if key not in seen_refs:
                seen_refs.add(key)
                references.append({
                    "symbol": decl_id,
                    "span": [site.start, site.end],
                    "declaration": True,
                    "module": site.module,
                })
    for use_site, target_site in sorted(nav.references):
        target_id = site_to_decl.get(target_site)
        if target_id is None:
            continue
        key = (target_id, use_site.start, use_site.end, use_site.module)
        if key not in seen_refs:
            seen_refs.add(key)
            references.append({
                "symbol": target_id,
                "span": [use_site.start, use_site.end],
                "declaration": False,
                "module": use_site.module,
            })

    gallina_text = gallina_by_module[primary_module]
    gallina_lines = gallina_text.split("\n")
    origin_records: list[dict[str, object]] = []
    for origin in origins:
        snippet = "\n".join(gallina_lines[origin.first_line : origin.first_line + origin.line_count])
        decl_id = _enclosing_declaration(declarations, primary_module, origin.declaration[0], origin.declaration[1])
        origin_records.append({
            "first_line": origin.first_line,
            "line_count": origin.line_count,
            "end_line": origin.first_line + origin.line_count,
            "source_span": [origin.source[0], origin.source[1]],
            "declaration_span": [origin.declaration[0], origin.declaration[1]],
            "stage": origin.stage,
            "declaration": decl_id,
            "gallina": snippet,
        })

    specializations: list[dict[str, object]] = []
    for site, (target_site, type_args) in sorted(nav.instances.items()):
        target_id = site_to_decl.get(target_site)
        if target_id is None:
            continue
        target_name = nav.declarations[target_site].name if target_site in nav.declarations else target_id
        specializations.append({
            "span": [site.start, site.end],
            "module": site.module,
            "target": target_id,
            "target_name": target_name,
            "type_arguments": list(type_args),
        })

    effects: list[dict[str, object]] = []
    primary_elab = elaborators_by_module[primary_module]
    for decl in declarations:
        decl_id = cast("str", decl["id"])
        decl_kind = cast("str", decl["kind"])
        if decl_kind not in _CALLABLE_KINDS:
            continue
        mod_name = cast("str", decl["module"])
        elab_mod = elaborators_by_module.get(mod_name, primary_elab)
        emitted = decl_emitted.get(decl_id)
        if emitted is None:
            continue
        param_names = [
            cast("str", p["name"]) if p["name"] is not None else f"arg{idx}"
            for idx, p in enumerate(cast("list[dict[str, object]]", decl["parameters"]))
        ]
        reads, writes, callbacks = elab_mod.effect_parameter_names(emitted, param_names)
        calls = sorted({
            elab_mod.effect_call_path(term) for term in elab_mod.callable_effect_calls.get(emitted, set())
        } | set(callbacks))
        tracked = emitted in elab_mod.callable_has_effects
        untracked = emitted in elab_mod.untracked_effect_functions
        nonstatic = emitted in elab_mod.nonstatic_callables
        has_explicit_clause = False
        mod_ast = asts_by_module.get(mod_name)
        if mod_ast is not None:
            d_span = cast("list[int]", decl["span"])
            for node in nodes(cast("parser.Json", cast("object", mod_ast))):
                if node.get("kind") == "effects":
                    e_span = cast("Sequence[int]", node["span"])
                    if d_span[0] <= int(e_span[0]) and int(e_span[1]) <= d_span[1]:
                        has_explicit_clause = True
                        break
        effects.append({
            "declaration": decl_id,
            "name": cast("str", decl["name"]),
            "module": mod_name,
            "explicit": has_explicit_clause,
            "tracked": tracked,
            "untracked": untracked,
            "pure": tracked and not reads and not writes and not calls and not nonstatic,
            "reads": reads,
            "writes": writes,
            "calls": calls,
        })

    ledger_entries = solver_ledger.ledger(gallina_text)
    assumptions = [entry.as_json() for entry in ledger_entries]

    obligations: list[dict[str, object]] = []
    primary_source = sources_by_module[primary_module]
    trusted_sites = sorted(_ledger_offsets(primary_source, ledger_entries))
    primary_ast = asts_by_module[primary_module]
    decl_by_span = {
        (cast("list[int]", decl["span"])[0], cast("list[int]", decl["span"])[1]): decl
        for decl in declarations
        if decl["module"] == primary_module
    }

    def add_obligation(
        *,
        kind: str,
        status: str,
        decl_id: str | None,
        span: list[int],
        name: str | None,
        proposition: str | None,
        context: str,
        emitted: str | None,
    ) -> None:
        obligations.append({
            "id": f"{snapshot_id}:obl:{len(obligations)}",
            "kind": kind,
            "status": status,
            "module": primary_module,
            "declaration": decl_id,
            "span": span,
            "name": name,
            "proposition": proposition,
            "context": context,
            "emitted": emitted,
        })

    for raw_decl in cast("Sequence[Node]", primary_ast.get("declarations", ())):
        d_first, d_last = (int(x) for x in cast("Sequence[int]", raw_decl["span"]))
        decl = decl_by_span.get((d_first, d_last))
        decl_id = cast("str | None", decl["id"]) if decl is not None else None
        emitted = decl_emitted.get(decl_id) if decl_id is not None else None
        dkind = str(raw_decl["kind"])
        if dkind in {"theorem", "lemma"}:
            dname = str(cast("Node", raw_decl["name"])["text"])
            ensures_texts = [
                _slice(primary_source, c.get("value"))
                for c in cast("Sequence[Node]", raw_decl.get("contracts", ()))
                if c.get("kind") == "contract" and c.get("role") == "ensures"
            ]
            add_obligation(
                kind=dkind,
                status=_trust_status(trusted_sites, d_first, d_last),
                decl_id=decl_id,
                span=[d_first, d_last],
                name=dname,
                proposition=" && ".join(ensures_texts) if ensures_texts else None,
                context="",
                emitted=emitted,
            )
        elif dkind in {"function", "definition"}:
            ens_idx = 0
            for cnode in cast("Sequence[Node]", raw_decl.get("contracts", ())):
                if cnode.get("kind") != "contract":
                    continue
                role = str(cnode["role"])
                if role in {"ensures", "restores"}:
                    cspan = [int(x) for x in cast("Sequence[int]", cnode["span"])]
                    obl_emitted = f"{emitted}_ensures_{ens_idx}" if emitted is not None and role == "ensures" else None
                    if role == "ensures":
                        ens_idx += 1
                    add_obligation(
                        kind=role,
                        status=_trust_status(trusted_sites, cspan[0], cspan[1]),
                        decl_id=decl_id,
                        span=cspan,
                        name=None,
                        proposition=_slice(primary_source, cnode.get("value")),
                        context="",
                        emitted=obl_emitted,
                    )

    for (a_first, a_last), _witness in primary_elab.inline_assertions:
        add_obligation(
            kind="assertion",
            status="discharged",
            decl_id=_enclosing_declaration(declarations, primary_module, a_first, a_last),
            span=[a_first, a_last],
            name=None,
            proposition=primary_source[a_first:a_last].decode("utf-8"),
            context="",
            emitted=None,
        )

    for w_first, w_last, _key in sorted(primary_elab.word_proofs):
        add_obligation(
            kind="word-equation",
            status="discharged",
            decl_id=_enclosing_declaration(declarations, primary_module, w_first, w_last),
            span=[w_first, w_last],
            name=None,
            proposition=primary_source[w_first:w_last].decode("utf-8"),
            context="",
            emitted=None,
        )

    elaboration_view: dict[str, object] = {
        "gallina_sha256": sha256_bytes(gallina_text.encode("utf-8")),
        "origins": origin_records,
        "specializations": specializations,
    }
    analysis_view: dict[str, object] = {
        "effects": effects,
        "obligations": obligations,
        "assumptions": assumptions,
    }
    return elaboration_view, analysis_view


def _open_goal_obligations(
    *,
    module_name: str,
    source: bytes,
    ast: Node,
    snapshot_id: str,
    declarations: Sequence[Mapping[str, object]],
    error: HoldFastError,
) -> tuple[list[dict[str, object]], list[dict[str, object]]]:
    """Build obligation and diagnostic records from OpenGoalsError or AssertionGoalError."""
    obligations: list[dict[str, object]] = []
    diagnostics: list[dict[str, object]] = []

    from toolchain.elaborate_holes import AssertionGoalError, OpenGoalsError

    hole_nodes = sorted(
        (node for node in nodes(cast("parser.Json", cast("object", ast))) if node.get("kind") == "hole"),
        key=lambda node: int(cast("Sequence[int]", node["span"])[0]),
    )
    if isinstance(error, OpenGoalsError):
        if error.stopped is not None:
            diagnostics.append({
                "kind": error.stopped.kind,
                "severity": "error",
                "message": error.stopped.message,
                "line": error.stopped.line,
                "column": error.stopped.column,
                "module": module_name,
                "span": None,
            })
        for idx, goal in enumerate(error.goals):
            if idx < len(hole_nodes):
                hspan = [int(x) for x in cast("Sequence[int]", hole_nodes[idx]["span"])]
            else:
                hspan = [0, 0]
            decl_id = _enclosing_declaration(declarations, module_name, hspan[0], hspan[1]) if hspan[1] > hspan[0] else None
            obligations.append({
                "id": f"{snapshot_id}:obl:{len(obligations)}",
                "kind": "hole",
                "status": goal.status,
                "module": module_name,
                "declaration": decl_id,
                "span": hspan,
                "name": goal.name,
                "proposition": goal.expected,
                "context": goal.context,
                "emitted": None,
            })
            diagnostics.append({
                "kind": "open-goal",
                "severity": "error",
                "message": goal.describe(),
                "line": goal.line,
                "column": goal.column,
                "module": module_name,
                "span": hspan if hspan[1] > hspan[0] else None,
            })
        if isinstance(error.stopped, AssertionGoalError):
            stopped_err = error.stopped
            obligations.append({
                "id": f"{snapshot_id}:obl:{len(obligations)}",
                "kind": "assertion",
                "status": stopped_err.goal.status,
                "module": module_name,
                "declaration": None,
                "span": [0, 0],
                "name": None,
                "proposition": stopped_err.goal.expected,
                "context": stopped_err.goal.context,
                "emitted": None,
            })
        return obligations, diagnostics

    if isinstance(error, AssertionGoalError):
        assert_nodes = [
            node for node in nodes(cast("parser.Json", cast("object", ast)))
            if node.get("kind") in {"assert", "calc_step"}
        ]
        matched_span = [0, 0]
        for anode in assert_nodes:
            a_start, a_end = (int(x) for x in cast("Sequence[int]", anode["span"]))
            pos = position(source[:a_start].decode("utf-8"))
            if (pos.line, pos.column) == (error.line, error.column):
                matched_span = [a_start, a_end]
                break
        decl_id = (
            _enclosing_declaration(declarations, module_name, matched_span[0], matched_span[1])
            if matched_span[1] > matched_span[0]
            else None
        )
        obligations.append({
            "id": f"{snapshot_id}:obl:{len(obligations)}",
            "kind": "assertion",
            "status": error.goal.status,
            "module": module_name,
            "declaration": decl_id,
            "span": matched_span,
            "name": None,
            "proposition": error.goal.expected,
            "context": error.goal.context,
            "emitted": None,
        })
        diagnostics.append({
            "kind": error.kind,
            "severity": "error",
            "message": error.message,
            "line": error.line,
            "column": error.column,
            "module": module_name,
            "span": matched_span if matched_span[1] > matched_span[0] else None,
        })
        return obligations, diagnostics

    return obligations, diagnostics


@dataclass(frozen=True)
class MathSnapshot:
    """Immutable mathematical compiler inspection snapshot."""

    publication: bytes
    uri: str
    dependencies: dict[str, str]
    producer: dict[str, object]
    configuration: str
    target: str

    def export(self) -> dict[str, object]:
        """Return a fresh detached JSON export dictionary."""
        return cast("dict[str, object]", json.loads(self.publication))

    def query(
        self,
        source: bytes,
        request: Mapping[str, object] | None,
        *,
        uri: str | None = None,
        dependencies: Mapping[str, str] | None = None,
        configuration: str = CONFIGURATION,
        target: str = TARGET,
        producer: Mapping[str, object] | None = None,
        gallina: bytes | None = None,
    ) -> dict[str, object]:
        """Execute a bounded offline query after checking source and binding freshness."""
        return verify_and_query_snapshot(
            self.publication,
            source,
            expected_uri=self.uri if uri is None else uri,
            expected_dependencies=self.dependencies if dependencies is None else dependencies,
            expected_configuration=configuration,
            expected_target=target,
            expected_producer=self.producer if producer is None else producer,
            gallina=gallina,
            request=request,
        )


def _finalize_snapshot(
    *,
    uri: str,
    dependencies: dict[str, str],
    producer: dict[str, object],
    configuration: str,
    target: str,
    binding: dict[str, object],
    payload: dict[str, object],
) -> MathSnapshot:
    encoded = _encoded(payload)
    if len(encoded) > MAX_EXPORT_BYTES:
        overflow: dict[str, object] = {
            "schema": SCHEMA_VERSION,
            "binding": binding,
            "status": "unavailable",
            "complete": False,
            "diagnostics": [{
                "kind": "limit",
                "severity": "error",
                "message": "mathematical inspection publication exceeds export byte limit",
                "line": 1,
                "column": 1,
                "module": cast("dict[str, object]", payload["resolved"]).get("module"),
                "span": None,
            }],
            "concrete": [],
            "resolved": {"module": None, "declarations": [], "imports": [], "references": []},
            "elaboration": {"gallina_sha256": None, "origins": [], "specializations": []},
            "analysis": {"effects": [], "obligations": [], "assumptions": []},
        }
        encoded = _encoded(overflow)
        if len(encoded) > MAX_EXPORT_BYTES:
            raise ValueError("mathematical inspection metadata exceeds export byte limit")
    else:
        validate(SCHEMA_PATH, json.loads(encoded))
    return MathSnapshot(
        publication=encoded,
        uri=uri,
        dependencies=dependencies,
        producer=producer,
        configuration=configuration,
        target=target,
    )


def inspect_math_source(
    root: Path,
    source: bytes,
    *,
    uri: str = "memory:holdfast",
    configuration: str = CONFIGURATION,
    target: str = TARGET,
) -> MathSnapshot:
    """Inspect one standalone mathematical HoldFast source buffer."""
    from toolchain.elaborate_holes import AssertionGoalError, OpenGoalsError

    dependencies: dict[str, str] = {}
    with parser.cached_build(root) as compiled:
        producer = producer_identity(root, compiled)
        binding = _build_binding(
            uri=uri,
            source=source,
            dependencies=dependencies,
            producer=producer,
            configuration=configuration,
            target=target,
        )
        snapshot_id = cast("str", binding["snapshot_sha256"])

        status = "unavailable"
        complete = False
        diagnostics: list[dict[str, object]] = []
        concrete_list: list[dict[str, object]] = []
        declarations: list[dict[str, object]] = []
        imports: list[dict[str, object]] = []
        references: list[dict[str, object]] = []
        primary_module: str | None = None
        elaboration_view: dict[str, object] = {
            "gallina_sha256": None,
            "origins": [],
            "specializations": [],
        }
        analysis_view: dict[str, object] = {
            "effects": [],
            "obligations": [],
            "assumptions": [],
        }

        if configuration != CONFIGURATION or target != TARGET:
            status = "refused"
            diagnostics.append({
                "kind": "unsupported",
                "severity": "error",
                "message": "unsupported compiler configuration or target",
                "line": 1,
                "column": 1,
                "module": None,
                "span": None,
            })
        elif len(source) > MAX_SOURCE_BYTES:
            diagnostics.append({
                "kind": "limit",
                "severity": "error",
                "message": f"source exceeds {MAX_SOURCE_BYTES} bytes",
                "line": 1,
                "column": 1,
                "module": None,
                "span": None,
            })
        else:
            parsed_obj: dict[str, parser.Json] | None = None
            ast_node: Node | None = None
            try:
                parsed_obj = parser.parse_source(compiled, source, surface=True, layout=True)
                layout = cast("Sequence[Sequence[int]]", parsed_obj.pop("layout"))
                concrete_list = _concrete_pieces(source, layout)
                ast_node = cast("Node", cast("object", parsed_obj["ast"]))
                primary_module = str(cast("Node", ast_node["name"])["text"])
                nav = Navigation()
                origins: list[GallinaOrigin] = []
                checked_elab, mod_elab = elaborate._checked_elaboration(
                    source,
                    parsed_obj,
                    navigation=nav,
                    require_word_proofs=True,
                    origins=origins,
                )
                site_to_decl: dict[Site, str] = {}
                decl_emitted: dict[str, str] = {}
                _extract_module_ast(
                    primary_module,
                    source,
                    ast_node,
                    snapshot_id,
                    declarations,
                    imports,
                    references,
                    site_to_decl,
                    decl_emitted,
                    nav,
                    mod_elab,
                )
                elaboration_view, analysis_view = _extract_checked_analysis_and_elaboration(
                    primary_module=primary_module,
                    sources_by_module={primary_module: source},
                    asts_by_module={primary_module: ast_node},
                    elaborators_by_module={primary_module: mod_elab},
                    gallina_by_module={primary_module: checked_elab.gallina},
                    origins=origins,
                    nav=nav,
                    snapshot_id=snapshot_id,
                    declarations=declarations,
                    references=references,
                    site_to_decl=site_to_decl,
                    decl_emitted=decl_emitted,
                )
                status = "checked"
                complete = True
            except (OpenGoalsError, AssertionGoalError) as goal_err:
                status = "open-goals"
                complete = False
                if ast_node is not None and primary_module is not None:
                    site_to_decl = {}
                    decl_emitted = {}
                    _extract_module_ast(
                        primary_module,
                        source,
                        ast_node,
                        snapshot_id,
                        declarations,
                        imports,
                        references,
                        site_to_decl,
                        decl_emitted,
                        None,
                        None,
                    )
                    obligations, goal_diags = _open_goal_obligations(
                        module_name=primary_module,
                        source=source,
                        ast=ast_node,
                        snapshot_id=snapshot_id,
                        declarations=declarations,
                        error=goal_err,
                    )
                    analysis_view["obligations"] = obligations
                    diagnostics.extend(goal_diags)
            except HoldFastError as err:
                if ast_node is not None and primary_module is not None and not declarations:
                    _extract_module_ast(
                        primary_module,
                        source,
                        ast_node,
                        snapshot_id,
                        declarations,
                        imports,
                        references,
                        {},
                        {},
                        None,
                        None,
                    )
                diagnostics.append({
                    "kind": err.kind,
                    "severity": "error",
                    "message": err.message,
                    "line": err.line,
                    "column": err.column,
                    "module": primary_module,
                    "span": None,
                })
            except ValueError as err:
                diagnostics.append({
                    "kind": "protocol",
                    "severity": "error",
                    "message": str(err),
                    "line": 1,
                    "column": 1,
                    "module": primary_module,
                    "span": None,
                })

        payload: dict[str, object] = {
            "schema": SCHEMA_VERSION,
            "binding": binding,
            "status": status,
            "complete": complete,
            "diagnostics": diagnostics,
            "concrete": concrete_list,
            "resolved": {
                "module": primary_module,
                "declarations": declarations,
                "imports": imports,
                "references": references,
            },
            "elaboration": elaboration_view,
            "analysis": analysis_view,
        }
        return _finalize_snapshot(
            uri=uri,
            dependencies=dependencies,
            producer=producer,
            configuration=configuration,
            target=target,
            binding=binding,
            payload=payload,
        )


def _locked_dependencies(
    raw_lock: bytes,
    closure: packages.Closure,
    primary_module: str,
) -> dict[str, str]:
    deps: dict[str, str] = {"lock_sha256": sha256_bytes(raw_lock)}
    pkgs = cast("Mapping[str, object]", closure.lock["packages"])
    for pkg_name, pkg_raw in sorted(pkgs.items()):
        pkg_obj = cast("Mapping[str, object]", pkg_raw)
        deps[f"package:{pkg_name}"] = str(pkg_obj["instance"])
    for mod_name, mod_src in sorted(closure.sources.items()):
        if mod_name != primary_module:
            deps[f"module:{mod_name}"] = sha256_bytes(mod_src)
    return deps


def _module_source_uri(workspace: Path, closure: packages.Closure, module_name: str) -> str:
    pkgs = cast("Mapping[str, object]", closure.lock["packages"])
    resolved_ws = workspace.resolve(strict=True)
    for pkg_name, pkg_raw in pkgs.items():
        pkg_obj = cast("Mapping[str, object]", pkg_raw)
        revision = str(pkg_obj["revision"])
        modules = cast("Mapping[str, object]", pkg_obj["modules"])
        if module_name in modules:
            rel = str(modules[module_name])
            return (resolved_ws / pkg_name / revision / rel).as_uri()
    return f"holdfast-module://{module_name}"


@dataclass(frozen=True)
class LockedSnapshotInputs:
    """The selected module, source bytes and identities resolved from one lock."""

    module: str
    sources: Mapping[str, bytes]
    dependencies: Mapping[str, str]


def locked_snapshot_inputs(
    workspace: Path,
    lock_path: Path,
    source_uri: str,
    *,
    module: str | None = None,
) -> LockedSnapshotInputs:
    """Recheck a retained lock and its workspace against an inspection source URI."""
    raw_lock, lock, name, revision = packages.read_lock(lock_path)
    producer = lock.get("producer")
    if not isinstance(producer, dict):
        raise TypeError("invalid locked package producer")
    closure = packages.resolve(workspace, name, revision, cast("dict[str, object]", producer), locked=lock)
    primary = next(
        (name for name in closure.sources if _module_source_uri(workspace, closure, name) == source_uri),
        None,
    )
    if primary is None:
        raise ValueError("inspection source is not a module of the locked package closure")
    if module is not None and primary != module:
        raise ValueError(f"inspection source belongs to {primary}, expected {module}")
    if raw_lock != packages.read_lock(lock_path)[0]:
        raise ValueError("package lock changed during inspection")
    return LockedSnapshotInputs(primary, closure.sources, _locked_dependencies(raw_lock, closure, primary))


def inspect_locked_package(
    root: Path,
    workspace: Path,
    lock_path: Path,
    *,
    module: str | None = None,
    require_complete_references: bool = False,
) -> MathSnapshot:
    """Inspect a locked mathematical package closure with cross-module navigation and origins."""
    return _locked_snapshot(root, workspace, lock_path, module, require_complete_references, None)


def inspect_imported_laws(
    root: Path, workspace: Path, lock_path: Path, module: str,
) -> tuple[MathSnapshot, list[Node]]:
    """Project public law headers from the same checked parse as the inspection."""
    laws: list[Node] = []
    snapshot = _locked_snapshot(root, workspace, lock_path, module, False, laws)
    return snapshot, laws


def _locked_snapshot(
    root: Path, workspace: Path, lock_path: Path, module: str | None,
    require_complete_references: bool, laws: list[Node] | None,
) -> MathSnapshot:
    nav = Navigation()
    inspection = packages.Inspection(module)
    with parser.cached_build(root) as compiled:
        raw_lock, closure, outputs = packages.checked_modules(
            root, workspace, lock_path, navigation=nav, compiled=compiled, inspection=inspection,
        )
        primary_module = next(name for name in reversed(outputs) if name in inspection.origins)
        if require_complete_references and not has_complete_reference_coverage(
                primary_module, outputs[primary_module], nav, qualified_imports=True):
            raise ValueError(f"{primary_module} lacks complete scalar reference coverage")
        primary_source = closure.sources[primary_module]
        uri = _module_source_uri(workspace, closure, primary_module)
        dependencies = _locked_dependencies(raw_lock, closure, primary_module)
        concrete_list = _concrete_pieces(primary_source, inspection.layouts[primary_module])
        producer = producer_identity(root, compiled)
        binding = _build_binding(
            uri=uri,
            source=primary_source,
            dependencies=dependencies,
            producer=producer,
            configuration=CONFIGURATION,
            target=TARGET,
        )
        snapshot_id = cast("str", binding["snapshot_sha256"])

        declarations: list[dict[str, object]] = []
        imports: list[dict[str, object]] = []
        references: list[dict[str, object]] = []
        site_to_decl: dict[Site, str] = {}
        decl_emitted: dict[str, str] = {}
        for mod_name in outputs:
            _extract_module_ast(
                mod_name,
                closure.sources[mod_name],
                inspection.asts[mod_name],
                snapshot_id,
                declarations,
                imports,
                references,
                site_to_decl,
                decl_emitted,
                nav,
                inspection.contexts[mod_name],
            )
        if laws is not None:
            for entry in imports:
                if entry["module"] != primary_module or entry["items"]:
                    continue
                imported = str(entry["target_module"])
                alias = entry["alias"] or imported.rsplit(".", 1)[-1]
                headers = {tuple(cast("list[int]", node["span"])): node
                           for node in cast("list[Node]", inspection.asts[imported]["declarations"])}
                for decl in declarations:
                    if (decl["module"] != imported or decl["kind"] not in ("theorem", "lemma")
                            or decl["visibility"] != "public"):
                        continue
                    header = headers[tuple(cast("list[int]", decl["span"]))]
                    clauses: dict[str, list[str]] = {"requires": [], "ensures": []}
                    for clause in cast("list[Node]", header["contracts"]):
                        role = str(clause.get("role"))
                        if clause.get("kind") == "contract" and role in clauses:
                            clauses[role].append(_slice(closure.sources[imported], clause["value"]))
                    laws.append({"alias": alias, "declaration": decl, **clauses})
        elaboration_view, analysis_view = _extract_checked_analysis_and_elaboration(
            primary_module=primary_module,
            sources_by_module=closure.sources,
            asts_by_module=inspection.asts,
            elaborators_by_module=inspection.contexts,
            gallina_by_module={name: result.gallina for name, result in outputs.items()},
            origins=inspection.origins[primary_module],
            nav=nav,
            snapshot_id=snapshot_id,
            declarations=declarations,
            references=references,
            site_to_decl=site_to_decl,
            decl_emitted=decl_emitted,
        )
        payload: dict[str, object] = {
            "schema": SCHEMA_VERSION,
            "binding": binding,
            "status": "checked",
            "complete": True,
            "diagnostics": [],
            "concrete": concrete_list,
            "resolved": {
                "module": primary_module,
                "declarations": declarations,
                "imports": imports,
                "references": references,
            },
            "elaboration": elaboration_view,
            "analysis": analysis_view,
        }
        return _finalize_snapshot(
            uri=uri,
            dependencies=dependencies,
            producer=producer,
            configuration=CONFIGURATION,
            target=TARGET,
            binding=binding,
            payload=payload,
        )


def _fallback_binding(
    source: bytes,
    *,
    uri: str | None,
    dependencies: Mapping[str, str] | None,
    configuration: str,
    target: str,
    producer: Mapping[str, object] | None,
) -> dict[str, object]:
    fallback_producer: dict[str, object]
    if producer is not None:
        fallback_producer = dict(producer)
    else:
        zero = "0" * 64
        inner: dict[str, object] = {
            "name": "holdfast-mathematical-elaboration",
            "stage": "mathematical-elaboration",
            "dependencies": {"unavailable": zero},
            "python": sys.version,
            "implementation": sys.implementation.name,
            "interpreter_sha256": zero,
        }
        fallback_producer = {**inner, "version": sha256_bytes(_encoded(inner))}
    return _build_binding(
        uri=uri or "memory:refused",
        source=source,
        dependencies=dependencies or {},
        producer=fallback_producer,
        configuration=configuration,
        target=target,
    )


def _refusal_response(
    *,
    binding: dict[str, object],
    reason: str,
    message: str,
    request: Mapping[str, object] | None,
    operation: str | None = None,
) -> dict[str, object]:
    del request
    diag = {
        "kind": "refusal",
        "severity": "error",
        "message": message,
        "line": 1,
        "column": 1,
        "module": None,
        "span": None,
    }
    return {
        "schema": SCHEMA_VERSION,
        "binding": binding,
        "status": "refused",
        "complete": False,
        "diagnostics": [diag],
        "operation": operation,
        "reason": reason,
        "total": 0,
        "truncated": False,
        "items": [],
    }


def _verify_snapshot_handles(
    data: Mapping[str, object], source: bytes, locked_inputs: LockedSnapshotInputs | None,
) -> str | None:
    binding = cast("Mapping[str, object]", data["binding"])
    snapshot_id = cast("str", binding["snapshot_sha256"])
    resolved = cast("Mapping[str, object]", data["resolved"])
    declarations = cast("list[dict[str, object]]", resolved["declarations"])
    primary_module = cast("str | None", resolved["module"])
    dependencies = cast("Mapping[str, str]", binding["dependencies"])
    sources: Mapping[str, bytes]
    if locked_inputs is not None:
        sources = locked_inputs.sources
    elif primary_module is not None:
        sources = {primary_module: source}
    else:
        sources = dict[str, bytes]()
    declaration_sites: dict[str, tuple[str, int, int]] = {}
    for idx, decl in enumerate(declarations):
        expected_id = f"{snapshot_id}:decl:{idx}"
        if decl["id"] != expected_id:
            return "foreign-or-reordered-handle"
        module = cast("str", decl["module"])
        module_source = sources.get(module)
        start, end = cast("list[int]", decl["span"])
        first, last = cast("list[int]", decl["name_span"])
        if not start <= first < last <= end or (module_source is not None and not all(
            valid_source_offset(offset, module_source) for offset in (start, end, first, last)
        )):
            return "invalid-declaration-span"
        if module != primary_module and f"module:{module}" not in dependencies:
            return "invalid-declaration-module"
        declaration_sites[expected_id] = (module, first, last)
    for decl in declarations:
        impl = decl["implements"]
        if impl is not None and impl not in declaration_sites:
            return "foreign-or-unknown-handle"
    reference_sites: set[tuple[str, str, int, int]] = set()
    declaration_refs: set[str] = set()
    for ref in cast("list[dict[str, object]]", resolved["references"]):
        symbol = cast("str", ref["symbol"])
        if symbol not in declaration_sites:
            return "foreign-or-unknown-handle"
        module = cast("str", ref["module"])
        module_source = sources.get(module)
        first, last = cast("list[int]", ref["span"])
        if first >= last or (module_source is not None and not all(
            valid_source_offset(offset, module_source) for offset in (first, last)
        )):
            return "invalid-reference-span"
        if module != primary_module and f"module:{module}" not in dependencies:
            return "invalid-reference-module"
        site = (symbol, module, first, last)
        if site in reference_sites:
            return "duplicate-reference-site"
        reference_sites.add(site)
        if ref["declaration"]:
            if (module, first, last) != declaration_sites[symbol]:
                return "invalid-declaration-reference"
            declaration_refs.add(symbol)
    if declaration_refs != declaration_sites.keys():
        return "missing-declaration-reference"
    for imp in cast("list[dict[str, object]]", resolved["imports"]):
        for item in cast("list[dict[str, object]]", imp["items"]):
            sym = item["symbol"]
            if sym is not None and sym not in declaration_sites:
                return "foreign-or-unknown-handle"
    elaboration = cast("Mapping[str, object]", data["elaboration"])
    owners: dict[tuple[int, int], str | None] = {}
    for origin in cast("list[dict[str, object]]", elaboration["origins"]):
        decl_ref = origin["declaration"]
        if decl_ref is not None and decl_ref not in declaration_sites:
            return "foreign-or-unknown-handle"
        start, end = cast("list[int]", origin["declaration_span"])
        first, last = cast("list[int]", origin["source_span"])
        if not start <= first < last <= end or not all(
            valid_source_offset(offset, source) for offset in (start, end, first, last)
        ):
            return "invalid-origin-span"
        if primary_module is None:
            return "invalid-origin-owner"
        if (start, end) not in owners:
            owners[start, end] = _enclosing_declaration(declarations, primary_module, start, end)
        if decl_ref != owners[start, end]:
            return "invalid-origin-owner"
    specialization_sites: set[tuple[str, int, int]] = set()
    for spec in cast("list[dict[str, object]]", elaboration["specializations"]):
        if spec["target"] not in declaration_sites:
            return "foreign-or-unknown-handle"
        module = cast("str", spec["module"])
        module_source = sources.get(module)
        first, last = cast("list[int]", spec["span"])
        if first >= last or (module_source is not None and
                             not all(valid_source_offset(offset, module_source) for offset in (first, last))):
            return "invalid-specialization-span"
        if module != primary_module and f"module:{module}" not in dependencies:
            return "invalid-specialization-module"
        if (module, first, last) in specialization_sites:
            return "duplicate-specialization-site"
        specialization_sites.add((module, first, last))
    analysis = cast("Mapping[str, object]", data["analysis"])
    for eff in cast("list[dict[str, object]]", analysis["effects"]):
        if eff["declaration"] not in declaration_sites:
            return "foreign-or-unknown-handle"
    for idx, obl in enumerate(cast("list[dict[str, object]]", analysis["obligations"])):
        if obl["id"] != f"{snapshot_id}:obl:{idx}":
            return "foreign-or-reordered-handle"
        decl_ref = obl["declaration"]
        if decl_ref is not None and decl_ref not in declaration_sites:
            return "foreign-or-unknown-handle"
        first, last = cast("list[int]", obl["span"])
        if primary_module is None or obl["module"] != primary_module:
            return "invalid-obligation-owner"
        if data["status"] == "open-goals" and first == last == 0 and decl_ref is None:
            continue
        if first >= last or not all(valid_source_offset(offset, source) for offset in (first, last)):
            return "invalid-obligation-span"
        if (first, last) not in owners:
            owners[first, last] = _enclosing_declaration(declarations, primary_module, first, last)
        if decl_ref != owners[first, last]:
            return "invalid-obligation-owner"
    return None


def verify_and_query_snapshot(
    export_bytes: bytes,
    source: bytes,
    *,
    expected_uri: str | None = None,
    expected_dependencies: Mapping[str, str] | None = None,
    locked_inputs: LockedSnapshotInputs | None = None,
    expected_configuration: str = CONFIGURATION,
    expected_target: str = TARGET,
    expected_producer: Mapping[str, object] | None = None,
    gallina: bytes | None = None,
    request: Mapping[str, object] | None = None,
) -> dict[str, object]:
    """Verify a serialized mathematical snapshot and optionally answer a query offline."""
    if locked_inputs is not None:
        expected_dependencies = locked_inputs.dependencies
    fallback = _fallback_binding(
        source,
        uri=expected_uri,
        dependencies=expected_dependencies,
        configuration=expected_configuration,
        target=expected_target,
        producer=expected_producer,
    )
    if len(export_bytes) > MAX_EXPORT_BYTES:
        return _refusal_response(
            binding=fallback,
            reason="export-limit",
            message="snapshot export exceeds byte limit",
            request=request,
        )
    try:
        raw = json.loads(export_bytes.decode("utf-8"), object_pairs_hook=unique_object)
    except (UnicodeError, ValueError, RecursionError) as err:
        return _refusal_response(
            binding=fallback,
            reason="malformed-json",
            message=f"snapshot is not valid unique-key UTF-8 JSON: {err}",
            request=request,
        )
    if not isinstance(raw, dict):
        return _refusal_response(
            binding=fallback,
            reason="malformed-json",
            message="snapshot root must be a JSON object",
            request=request,
        )
    if type(raw.get("schema")) is not int or raw["schema"] != SCHEMA_VERSION:
        return _refusal_response(
            binding=fallback,
            reason="schema-version",
            message=f"unsupported snapshot schema version: {raw.get('schema')!r}",
            request=request,
        )
    try:
        validate(SCHEMA_PATH, raw)
    except ValueError as err:
        return _refusal_response(
            binding=fallback,
            reason="schema-validation",
            message=f"snapshot failed schema validation: {err}",
            request=request,
        )
    if "concrete" not in raw:
        return _refusal_response(
            binding=fallback,
            reason="not-bulk-snapshot",
            message="offline reader requires a bulk mathematical snapshot export",
            request=request,
        )

    data = cast("dict[str, object]", raw)
    binding = cast("dict[str, object]", data["binding"])
    core_binding = {key: value for key, value in binding.items() if key != "snapshot_sha256"}
    expected_snapshot_id = sha256_bytes(_encoded(core_binding))
    if binding["snapshot_sha256"] != expected_snapshot_id:
        return _refusal_response(
            binding=fallback,
            reason="tampered-snapshot-digest",
            message="snapshot_sha256 does not match binding payload",
            request=request,
        )
    if binding["source_sha256"] != sha256_bytes(source):
        return _refusal_response(
            binding=binding,
            reason="stale-source",
            message="source bytes differ from snapshot source_sha256",
            request=request,
        )
    if expected_uri is not None and binding["uri"] != expected_uri:
        return _refusal_response(
            binding=binding,
            reason="stale-uri",
            message="snapshot URI differs from expected URI",
            request=request,
        )
    if expected_dependencies is not None and binding["dependencies"] != {
        str(k): str(v) for k, v in sorted(expected_dependencies.items())
    }:
        return _refusal_response(
            binding=binding,
            reason="stale-dependencies",
            message="snapshot dependencies differ from expected dependency digests",
            request=request,
        )
    if locked_inputs is not None:
        resolved = cast("Mapping[str, object]", data["resolved"])
        if resolved["module"] != locked_inputs.module:
            return _refusal_response(
                binding=binding,
                reason="stale-module",
                message="snapshot selected module differs from the locked source module",
                request=request,
            )
        if source != locked_inputs.sources[locked_inputs.module]:
            return _refusal_response(
                binding=binding,
                reason="stale-source",
                message="source bytes differ from the locked source module",
                request=request,
            )
    if binding["configuration"] != expected_configuration:
        return _refusal_response(
            binding=binding,
            reason="stale-configuration",
            message="snapshot configuration differs from expected configuration",
            request=request,
        )
    if binding["target"] != expected_target:
        return _refusal_response(
            binding=binding,
            reason="stale-target",
            message="snapshot target differs from expected target",
            request=request,
        )
    if expected_producer is not None and binding["producer"] != dict(expected_producer):
        return _refusal_response(
            binding=binding,
            reason="stale-producer",
            message="snapshot producer identity differs from expected producer",
            request=request,
        )

    concrete_items = cast("list[dict[str, object]]", data["concrete"])
    snap_status = cast("str", data["status"])
    if snap_status in {"checked", "open-goals"} or concrete_items:
        concrete_err = _verify_concrete_pieces(concrete_items, source)
        if concrete_err is not None:
            return _refusal_response(
                binding=binding,
                reason=concrete_err,
                message="concrete source pieces disagree with exact UTF-8 bytes or their piece kinds",
                request=request,
            )

    elaboration = cast("dict[str, object]", data["elaboration"])
    gallina_sha256 = elaboration["gallina_sha256"]
    if snap_status == "checked" and not isinstance(gallina_sha256, str):
        return _refusal_response(
            binding=binding,
            reason="missing-gallina-digest",
            message="checked snapshot omitted gallina_sha256",
            request=request,
        )
    if gallina is not None:
        if len(gallina) > elaborate.MAX_OUTPUT_BYTES:
            reason, message = "gallina-limit", "Gallina output exceeds byte limit"
        elif snap_status != "checked":
            reason, message = "gallina-unavailable", "snapshot has no checked Gallina output"
        elif sha256_bytes(gallina) != gallina_sha256:
            reason, message = "stale-gallina", "Gallina bytes differ from snapshot gallina_sha256"
        elif not _verify_gallina_origins(elaboration, gallina):
            reason, message = "invalid-gallina-origins", "snapshot origins disagree with the Gallina lines"
        else:
            reason = message = None
        if reason is not None and message is not None:
            return _refusal_response(binding=binding, reason=reason, message=message, request=request)

    if not concrete_items:
        # Failed snapshots can lack a UTF-8 partition. Only their valid prefix has addressable offsets.
        try:
            source.decode("utf-8")
        except UnicodeDecodeError as error:
            source = source[:error.start]
    handle_err = _verify_snapshot_handles(data, source, locked_inputs)
    if handle_err is not None:
        return _refusal_response(
            binding=binding,
            reason=handle_err,
            message="snapshot handles disagree with their declared identities or owners",
            request=request,
        )

    assumption_sites: tuple[int, ...] = ()
    if gallina is not None:
        try:
            assumption_sites = _verify_assumptions(data, source, gallina)
        except ValueError as error:
            return _refusal_response(
                binding=binding, reason="invalid-gallina-assumptions", message=str(error), request=request,
            )
    if request is None:
        return data

    return _execute_offline_query(data, source, request, gallina=gallina, assumption_sites=assumption_sites)


def _verify_assumptions(data: Mapping[str, object], source: bytes, gallina: bytes) -> tuple[int, ...]:
    """Reconstruct the exact ordered ledger and its authored sites without re-elaboration."""
    analysis = cast("Mapping[str, object]", data["analysis"])
    entries = solver_ledger.ledger(gallina.decode("utf-8"))
    if analysis["assumptions"] != [entry.as_json() for entry in entries]:
        raise ValueError("snapshot assumptions disagree with the supplied Gallina ledger")
    sites = _ledger_offsets(source, entries)
    ordered_sites = sorted(sites)
    by_export = {entry.export: site for entry, site in zip(entries, sites, strict=True)}
    elaboration = cast("Mapping[str, object]", data["elaboration"])
    resolved = cast("Mapping[str, object]", data["resolved"])
    declarations = cast("list[dict[str, object]]", resolved["declarations"])
    by_id = {cast("str", decl["id"]): decl for decl in declarations}
    covered: set[str] = set()
    postconditions: set[tuple[str, str]] = set()
    theorems: set[str] = set()
    for origin in cast("list[dict[str, object]]", elaboration["origins"]):
        snippet = cast("str", origin["gallina"])
        if "holdfast-solver-trust:" not in snippet:
            continue
        start, end = cast("list[int]", origin["declaration_span"])
        for entry in solver_ledger.ledger(snippet):
            site = by_export.get(entry.export, -1)
            owner = cast("str | None", origin["declaration"])
            if not start <= site < end or owner is None:
                raise ValueError("assumption site is outside its generated declaration")
            covered.add(entry.export)
            kind = by_id[owner]["kind"]
            if kind in {"function", "definition", "theorem", "lemma"} and by_id[owner]["span"] != [start, end]:
                raise ValueError("solver assumption has a mismatched declaration span")
            if kind in {"function", "definition"} and source.startswith(b"ensures", site):
                postconditions.add((owner, entry.export))
            elif kind in {"theorem", "lemma"}:
                theorems.add(owner)
    if covered != by_export.keys():
        raise ValueError("missing generated origin for solver assumption")
    clause_order: dict[str | None, tuple[int, int]] = {}
    for obl in cast("list[dict[str, object]]", analysis["obligations"]):
        first, last = cast("list[int]", obl["span"])
        if obl["kind"] == "ensures":
            # All clauses consume an ordinal, including discharged ones. Swapping
            # both a span and its export must not retarget an obligation handle.
            declaration = cast("str | None", obl["declaration"])
            ordinal, previous_end = clause_order.get(declaration, (0, 0))
            export = cast("str | None", obl["emitted"])
            if first < previous_end or (export is not None and not export.endswith(f"_ensures_{ordinal}")):
                raise ValueError("postcondition order disagrees with the authored declaration")
            clause_order[declaration] = ordinal + 1, last
        expected = _trust_status(ordered_sites, first, last)
        if obl["status"] != expected:
            raise ValueError("obligation status disagrees with the supplied Gallina ledger")
        if expected == "solver-trusted":
            owner = cast("str", obl["declaration"])
            if obl["kind"] == "ensures":
                emitted = cast("str", obl["emitted"])
                if (
                    by_export.get(emitted) != first or (owner, emitted) not in postconditions
                    or bisect_left(ordered_sites, last) - bisect_left(ordered_sites, first) != 1
                ):
                    raise ValueError("postcondition export disagrees with the supplied Gallina ledger")
                postconditions.remove((owner, emitted))
            elif owner in theorems and obl["kind"] == by_id[owner]["kind"] and obl["span"] == by_id[owner]["span"]:
                theorems.remove(owner)
            elif obl["kind"] != "restores":
                raise ValueError("assumption has no corresponding trusted obligation")
    if postconditions or theorems:
        raise ValueError("missing solver-trusted obligation")
    return sites


def _verify_gallina_origins(elaboration: Mapping[str, object], gallina: bytes) -> bool:
    try:
        lines = gallina.decode("utf-8").split("\n")
    except UnicodeDecodeError:
        return False
    previous_end = 0
    for origin in cast("list[dict[str, object]]", elaboration["origins"]):
        first = cast("int", origin["first_line"])
        end = cast("int", origin["end_line"])
        if (
            not previous_end <= first < end <= len(lines)
            or end - first != origin["line_count"]
            or "\n".join(lines[first:end]) != origin["gallina"]
        ):
            return False
        previous_end = end
    return True


def _declaration_expansions(
    origins: list[dict[str, object]], declaration: Mapping[str, object], primary_module: str | None,
) -> list[dict[str, object]]:
    if declaration["module"] != primary_module:
        return []
    first, last = cast("list[int]", declaration["span"])
    return [
        origin for origin in origins
        if first <= cast("list[int]", origin["declaration_span"])[0]
        and cast("list[int]", origin["declaration_span"])[1] <= last
    ]


def _execute_offline_query(
    data: dict[str, object],
    source: bytes,
    request: Mapping[str, object],
    *,
    gallina: bytes | None,
    assumption_sites: tuple[int, ...],
) -> dict[str, object]:
    binding = cast("dict[str, object]", data["binding"])
    snapshot_id = cast("str", binding["snapshot_sha256"])

    def refuse(reason: str, message: str, op: str | None = None) -> dict[str, object]:
        return _refusal_response(
            binding=binding,
            reason=reason,
            message=message,
            request=request,
            operation=op,
        )

    if type(request.get("schema")) is not int or request["schema"] != SCHEMA_VERSION:
        return refuse("schema-version", f"unsupported query schema version: {request.get('schema')!r}")
    if request.get("snapshot") != snapshot_id:
        return refuse("stale-snapshot", "query snapshot digest does not match exported snapshot")
    if "view" in request:
        view = request["view"]
        if not isinstance(view, str) or view not in SUPPORTED_VIEWS:
            return refuse("unsupported-view", f"unsupported inspection view: {view!r}")
    operation = request.get("operation")
    if not isinstance(operation, str) or operation not in SUPPORTED_OPERATIONS:
        return refuse(
            "unsupported-operation",
            f"unsupported inspection operation: {operation!r}",
            operation if isinstance(operation, str) else None,
        )

    allowed_optional = {"limit", "view"}
    if operation == "symbols":
        allowed_optional |= {"kind", "module"}
    elif operation == "assumptions":
        allowed_optional |= {"declaration", "obligation"}
    required = {"schema", "snapshot", "operation"}
    if operation in {"symbol-at", "type-at", "token-at", "specialization-at"}:
        required.add("offset")
    elif operation == "generated-origin":
        required.add("generated_offset")
    elif operation == "references":
        required.add("symbol")
    elif operation == "effects-of":
        required.add("declaration")
    elif operation in {"explain-obligation", "inspect-expansion"}:
        allowed_optional |= {"offset", "declaration"}
        if "offset" not in request and "declaration" not in request:
            return refuse("malformed-request", f"{operation} requires 'offset' or 'declaration'", operation)

    unknown_keys = set(request) - required - allowed_optional
    missing_keys = required - set(request)
    if unknown_keys or missing_keys:
        return refuse("malformed-request", "query request has missing or unexpected fields", operation)

    limit = request.get("limit", MAX_QUERY_RESULTS)
    if type(limit) is not int or not 1 <= limit <= MAX_QUERY_RESULTS:
        return refuse("query-limit", f"query limit must be an integer in 1..{MAX_QUERY_RESULTS}", operation)

    snap_status = cast("str", data["status"])
    if snap_status in {"unavailable", "refused"}:
        diags = cast("list[dict[str, object]]", data["diagnostics"])
        msg = str(diags[0]["message"]) if diags else "snapshot is unavailable"
        return {
            "schema": SCHEMA_VERSION,
            "binding": binding,
            "status": snap_status,
            "complete": False,
            "diagnostics": diags,
            "operation": operation,
            "reason": "snapshot-unavailable",
            "total": 0,
            "truncated": False,
            "items": [],
        } if diags else refuse("snapshot-unavailable", msg, operation)

    resolved = cast("dict[str, object]", data["resolved"])
    primary_module = cast("str | None", resolved["module"])
    declarations = cast("list[dict[str, object]]", resolved["declarations"])
    decl_by_id = {cast("str", d["id"]): d for d in declarations}
    references = cast("list[dict[str, object]]", resolved["references"])
    concrete = cast("list[dict[str, object]]", data["concrete"])
    elaboration = cast("dict[str, object]", data["elaboration"])
    origins = cast("list[dict[str, object]]", elaboration["origins"])
    analysis = cast("dict[str, object]", data["analysis"])
    effects = cast("list[dict[str, object]]", analysis["effects"])
    obligations = cast("list[dict[str, object]]", analysis["obligations"])
    assumptions = cast("list[dict[str, object]]", analysis["assumptions"])

    def check_offset(raw_offset: object) -> int | None:
        return raw_offset if valid_source_offset(raw_offset, source) else None

    def check_handle(handle: object) -> str | None:
        if not isinstance(handle, str) or handle not in decl_by_id:
            return None
        return handle

    items: list[dict[str, object]] = []
    if operation == "symbols":
        kind_filter = request.get("kind")
        mod_filter = request.get("module")
        if (kind_filter is not None and not isinstance(kind_filter, str)) or (
            mod_filter is not None and not isinstance(mod_filter, str)
        ):
            return refuse("malformed-request", "symbol filters must be strings", operation)
        items = [
            d
            for d in declarations
            if (kind_filter is None or d["kind"] == kind_filter)
            and (mod_filter is None or d["module"] == mod_filter)
        ]
    elif operation in {"symbol-at", "type-at"}:
        offset = check_offset(request["offset"])
        if offset is None:
            return refuse("invalid-offset", "query offset is outside source or splits UTF-8/CRLF", operation)
        matching = [
            ref
            for ref in references
            if ref["module"] == primary_module
            and cast("list[int]", ref["span"])[0] <= offset < cast("list[int]", ref["span"])[1]
        ]
        selected = min(
            matching,
            key=lambda ref: cast("list[int]", ref["span"])[1] - cast("list[int]", ref["span"])[0],
            default=None,
        )
        if selected is not None:
            decl = decl_by_id[cast("str", selected["symbol"])]
            if operation == "symbol-at":
                items = [decl]
            else:
                items = [{
                    "symbol": decl["id"],
                    "name": decl["name"],
                    "kind": decl["kind"],
                    "span": selected["span"],
                    "signature": decl["signature"],
                    "parameters": decl["parameters"],
                    "return_type": decl["return_type"],
                }]
    elif operation == "references":
        symbol = check_handle(request["symbol"])
        if symbol is None:
            return refuse("stale-or-unknown-symbol", "unknown or cross-snapshot symbol handle", operation)
        items = [ref for ref in references if ref["symbol"] == symbol]
    elif operation == "tokens":
        items = concrete
    elif operation == "token-at":
        offset = check_offset(request["offset"])
        if offset is None:
            return refuse("invalid-offset", "query offset is outside source or splits UTF-8/CRLF", operation)
        selected_piece = next(
            (
                piece
                for piece in concrete
                if cast("list[int]", piece["span"])[0] <= offset < cast("list[int]", piece["span"])[1]
            ),
            None,
        )
        items = [] if selected_piece is None else [selected_piece]
    elif operation == "explain-obligation":
        decl_arg: str | None = None
        offset_arg: int | None = None
        if "declaration" in request:
            decl_arg = check_handle(request["declaration"])
            if decl_arg is None:
                return refuse("stale-or-unknown-declaration", "unknown or cross-snapshot declaration handle", operation)
        if "offset" in request:
            offset_arg = check_offset(request["offset"])
            if offset_arg is None:
                return refuse("invalid-offset", "query offset is outside source or splits UTF-8/CRLF", operation)
        if decl_arg is not None and offset_arg is not None:
            items = [
                obl
                for obl in obligations
                if obl["declaration"] == decl_arg
                and cast("list[int]", obl["span"])[0] <= offset_arg < cast("list[int]", obl["span"])[1]
            ]
        elif decl_arg is not None:
            items = [obl for obl in obligations if obl["declaration"] == decl_arg]
        else:
            assert offset_arg is not None  # noqa: S101
            direct = [
                obl
                for obl in obligations
                if cast("list[int]", obl["span"])[0] <= offset_arg < cast("list[int]", obl["span"])[1]
            ]
            if direct:
                items = direct
            elif primary_module is not None:
                enclosing = _enclosing_declaration(declarations, primary_module, offset_arg, offset_arg + 1)
                if enclosing is not None:
                    items = [obl for obl in obligations if obl["declaration"] == enclosing]
    elif operation == "inspect-expansion":
        decl_arg = None
        offset_arg = None
        if "declaration" in request:
            decl_arg = check_handle(request["declaration"])
            if decl_arg is None:
                return refuse("stale-or-unknown-declaration", "unknown or cross-snapshot declaration handle", operation)
        if "offset" in request:
            offset_arg = check_offset(request["offset"])
            if offset_arg is None:
                return refuse("invalid-offset", "query offset is outside source or splits UTF-8/CRLF", operation)
        items = origins
        if offset_arg is not None:
            items = [
                origin
                for origin in origins
                if cast("list[int]", origin["source_span"])[0] <= offset_arg < cast("list[int]", origin["source_span"])[1]
            ]
            if not items and primary_module is not None:
                enclosing = _enclosing_declaration(declarations, primary_module, offset_arg, offset_arg + 1)
                if enclosing is not None:
                    items = _declaration_expansions(origins, decl_by_id[enclosing], primary_module)
        if decl_arg is not None:
            items = _declaration_expansions(items, decl_by_id[decl_arg], primary_module)
    elif operation == "specialization-at":
        offset = check_offset(request["offset"])
        if offset is None:
            return refuse("invalid-offset", "query offset is outside source or splits UTF-8/CRLF", operation)
        matches = (
            spec for spec in cast("list[dict[str, object]]", elaboration["specializations"])
            if spec["module"] == primary_module
            and cast("list[int]", spec["span"])[0] <= offset < cast("list[int]", spec["span"])[1]
        )
        innermost = min(matches, key=lambda spec: cast("list[int]", spec["span"])[1] - cast("list[int]", spec["span"])[0],
                        default=None)
        if innermost is not None:
            items = [innermost]
    elif operation == "generated-origin":
        if gallina is None:
            return refuse("missing-gallina", "generated-origin requires the exact Gallina bytes", operation)
        offset = request["generated_offset"]
        if not valid_source_offset(offset, gallina):
            return refuse("invalid-generated-offset", "query offset is outside Gallina or splits UTF-8/CRLF", operation)
        if offset < len(gallina) and gallina[offset : offset + 1] not in {b"\n", b"\r"}:
            generated_line = gallina.count(b"\n", 0, offset)
            items = [
                origin for origin in origins
                if cast("int", origin["first_line"]) <= generated_line < cast("int", origin["end_line"])
            ]
    elif operation == "effects-of":
        decl_id = check_handle(request["declaration"])
        if decl_id is None:
            return refuse("stale-or-unknown-declaration", "unknown or cross-snapshot declaration handle", operation)
        items = [eff for eff in effects if eff["declaration"] == decl_id]
    elif operation == "assumptions":
        items = assumptions
        if "declaration" in request or "obligation" in request:
            if gallina is None:
                return refuse("missing-gallina", "scoped assumptions require the exact Gallina bytes", operation)
            first, last = 0, len(source)
            if "declaration" in request:
                decl_id = check_handle(request["declaration"])
                if decl_id is None:
                    return refuse("stale-or-unknown-declaration", "unknown or cross-snapshot declaration handle", operation)
                decl = decl_by_id[decl_id]
                if decl["module"] != primary_module:
                    return refuse("foreign-module", "assumptions require the selected module's declaration", operation)
                first, last = cast("list[int]", decl["span"])
            if "obligation" in request:
                obligation = next((obl for obl in obligations if obl["id"] == request["obligation"]), None)
                if obligation is None:
                    return refuse("stale-or-unknown-obligation", "unknown or cross-snapshot obligation handle", operation)
                start, end = cast("list[int]", obligation["span"])
                first, last = max(first, start), min(last, end)
            items = [
                entry for entry, site in zip(assumptions, assumption_sites, strict=True) if first <= site < last
            ]

    truncated = len(items) > limit
    if truncated:
        resp_status = "partial"
        resp_complete = False
        reason: str | None = "result-limit"
    elif snap_status == "open-goals":
        resp_status = "open-goals"
        resp_complete = False
        reason = None
    else:
        resp_status = "checked"
        resp_complete = True
        reason = None

    response: dict[str, object] = {
        "schema": SCHEMA_VERSION,
        "binding": binding,
        "status": resp_status,
        "complete": resp_complete,
        "diagnostics": list(cast("list[dict[str, object]]", data["diagnostics"])),
        "operation": operation,
        "reason": reason,
        "total": len(items),
        "truncated": truncated,
        "items": items[:limit],
    }
    if operation == "generated-origin" or (operation == "assumptions" and gallina is not None):
        response["gallina_sha256"] = elaboration["gallina_sha256"]
    return response
