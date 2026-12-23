# SPDX-License-Identifier: Apache-2.0
"""Agentic Rocq proof-engineering harness and clean-room stdio MCP server (Q25fp).

Exposes HoldFast obligation discovery, read-only [rocq_cache.py](rocq_cache.py)
inspection, deterministic premise retrieval across tracked ``tools/rocq/*.v``
units, and a ``ProofCoder``-style continuous-reasoning and proof-golfing loop
behind the [solver_ledger.py](solver_ledger.py) / ``rocqchk`` / statement-digest
firewall defined in [the completion log](../../docs/assurance/completion-log.md#q25fp-stand-up-agentic-rocq-proof-engineering-harness) and the
[verification strategy](../../docs/assurance/verification-strategy.md).
"""

import contextlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
from collections.abc import Mapping, Sequence
from concurrent.futures import Future, ThreadPoolExecutor
from pathlib import Path
from typing import TextIO, cast

from toolchain import corpus, elaborate, parser, proofenv, rocq_cache, solver_ledger
from toolchain.ast import position as source_position
from toolchain.atomic import atomic_path
from toolchain.hashing import (
    _hash_executor,
    file_sha256,
    inner_worker_budget,
    is_racily_clean,
    notify_path_read,
    sha256_bytes,
)
from toolchain.jsonutil import exceeds_nesting, finite_float, unique_object
from toolchain.proof_probe import MAX_CANDIDATES, checked_candidates

MAX_MCP_LINE_BYTES = 1_048_576
MAX_MCP_JSON_DEPTH = 64
_ROCQ_DECL_LOCK = threading.Lock()
_ROCQ_DECL_CACHE: dict[tuple[str, int, int, int, int, int], tuple[dict[str, object], ...]] = {}
_MAX_ROCQ_DECL_CACHE_ENTRIES = 4096
MAX_PREMISE_LIMIT = 100
_HEX_64_RE = re.compile(r"^[0-9a-f]{64}$")

PINNED_PYROCQ_VERSION = "0.1.0"
PINNED_PYROCQ_COMMIT = "d894975d1a1165e6f2301904ad8889d12cf84f02"
PINNED_PYROCQ_SERVER_SHA256 = "db29af15946dfbb7cdcbae08d02506875a13646a80eb9b98ef0c77bd44f0f960"
PINNED_ROCQ_MCP_VERSION = "0.4.0"
PINNED_ROCQ_MCP_COMMIT = "dc92feed7eb1bcecf073040d11030f8d56d2b7bf"
DEFAULT_PYROCQ_SERVER_PATH = Path("/root/.opam/holdfast-rocq-mcp-9.3.0-ocaml-5.4.1/bin/pyrocq-server")
DEFAULT_ROCQ_MCP_PATH = Path("/root/build/tools/rocq-mcp/venv/bin/rocq-mcp")

_ROCQ_DECL_RE = re.compile(
    r"(?m)^[ \t]*(Theorem|Lemma|Example|Corollary|Proposition|Fact|Remark)"
    r"\s+([A-Za-z_][A-Za-z0-9_']*)\b"
)
_ROCQ_MODULE_START_RE = re.compile(r"(?m)^[ \t]*Module\s+([A-Za-z_][A-Za-z0-9_']*)\s*\.")
_ROCQ_MODULE_END_RE = re.compile(r"(?m)^[ \t]*End\s+([A-Za-z_][A-Za-z0-9_']*)\s*\.")
_SENTENCE_DOT_RE = re.compile(r"\.(?=\s|$)")
_EXPORT_NAME_RE = re.compile(
    r"^holdfast(?:_m[0-9a-f]+(?:_[0-9a-f]+)?)?_(?:d\d+_(?P<decl>.+)|assert_\d+_\d+_\d+)$"
)
_GALLINA_DEF_RE = re.compile(
    r"(?m)^Definition\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(.*?)\s*:=",
    flags=re.DOTALL,
)
_IDENT_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_SYMBOL_TOKEN_RE = re.compile(r"<->|==>|<==>|=>|->|/\\|\\/|<=|>=|<>|=\?|<=?|::|\+|-|\*|=")
_CAMEL_SPLIT_RE = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])")

_SAFE_STDLIB_IMPORT_RE = re.compile(
    r"^[ \t]*(?:From\s+(?:Stdlib|Corelib)\s+Require\s+(?:(?:Import|Export)\s+)?[A-Za-z0-9_. \t]+|"
    r"Require\s+(?:(?:Import|Export)\s+)?(?:Arith|Bool|Lia|List|Lists|NArith|PeanoNat|ZArith)[A-Za-z0-9_. \t]*|"
    r"Open\s+Scope\s+(?:nat_scope|N_scope|Z_scope|bool_scope|list_scope|type_scope))\s*\."
)

_RECIPROCAL_LICENSE_RE = re.compile(
    r"(?<![A-Za-z0-9])(?:A?GPL|LGPL|CECILL(?:-C)?)(?:[-_ ]?(?:V?\d+(?:\.\d+)*|\+|ONLY|OR[-_ ]LATER))?(?![A-Za-z0-9])",
    flags=re.IGNORECASE,
)
_EXCLUDED_PROJECT_RE = re.compile(
    r"(?<![A-Za-z0-9])(?:AUTOROCQ|SMTCOQ|KOIKA|NON[-_ ]COMMERCIAL|CC[-_ ]BY[-_ ]NC(?:[-_ ]SA)?)(?![A-Za-z0-9])",
    flags=re.IGNORECASE,
)
_PROOF_END_RE = re.compile(r"\b(Qed|Defined|Admitted|Abort|Save|Give_up)\s*\.")
_PROHIBITED_DIRECT_BYPASS_RE = re.compile(
    r"\b(?:Admitted|admit|Abort|Give_up)\b"
)
_PROOF_START_RE = re.compile(r"\bProof\s*\.")
_ADMIT_TACTIC_RE = re.compile(r"\b(?:Admitted|admit|Abort|Give_up)\b")
_EXPLICIT_AXIOM_RE = re.compile(
    r"(?m)^[ \t]*(?:Axiom|Axioms|Parameter|Parameters|Variable|Variables|Hypothesis|Hypotheses|Conjecture)\b"
)
_SHADOW_BUILTINS_RE = re.compile(
    r"(?m)^[ \t]*(?:Definition|Notation|Infix|Inductive|CoInductive|Ltac|Declare)\s+"
    r"(?:nat|bool|unit|Prop|Type|Set|N|Z|eq|le|lt|plus|mult)\b"
)
_CHECK_LINE_RE = re.compile(r"(?m)^@?([A-Za-z_][A-Za-z0-9_.']*)\r?\n\s+:\s")

_PROOF_CACHE_LOCK = threading.Lock()
_VERIFIED_PROVER_VERSIONS: set[tuple[str, str | None]] = set()
_REF_STATEMENT_DIGESTS: dict[tuple[object, ...], str] = {}

_STOP_WORDS: frozenset[str] = frozenset({
    "forall", "exists", "fun", "let", "in", "match", "with", "end", "if", "then", "else",
    "prop", "type", "set", "true", "false", "and", "or", "not",
})

_MCP_TOOLS: tuple[dict[str, object], ...] = (
    {
        "name": "list_obligations",
        "description": (
            "List mathematical obligations from a HoldFast .hf source file or tracked tools/rocq/*.v "
            "Rocq declarations with source locations and SHA-256 statement digests."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "source_path": {
                    "type": "string",
                    "description": "Optional repo-relative or absolute path to a .hf or .v file.",
                },
            },
            "additionalProperties": False,
        },
    },
    {
        "name": "probe_proof",
        "description": (
            "Try one proof expression (candidate) or an ordered batch (candidates) at the zero-based "
            "UTF-8 byte offset of '?' in 'by ?name'. Each expression can use up to 4096 UTF-8 bytes. "
            "The supplied module text stays unchanged and the goal remains open. No kernel verdict."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "source": {"type": "string"},
                "offset": {"type": "integer", "minimum": 0},
                "candidate": {"type": "string"},
                "candidates": {"type": "array", "minItems": 1, "maxItems": MAX_CANDIDATES,
                               "items": {"type": "string", "minLength": 1}},
            },
            "required": ["source", "offset"],
            "oneOf": [{"required": ["candidate"]}, {"required": ["candidates"]}],
            "additionalProperties": False,
        },
    },
    {
        "name": "query_rocq_cache",
        "description": (
            "Read-only inspection of HoldFast's rocq_cache root, entry counts, and unit key status "
            "(never bypasses verification)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "unit_name": {
                    "type": "string",
                    "description": "Optional Rocq unit stem or filename (e.g. packet_span_layout).",
                },
            },
            "additionalProperties": False,
        },
    },
    {
        "name": "search_premises",
        "description": (
            "Deterministic premise retriever across tracked tools/rocq/*.v theorem and lemma "
            "signatures ranked by normalized identifier and symbol overlap."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "query": {
                    "type": "string",
                    "description": "Identifier, symbol, or proposition fragment to search for.",
                },
                "limit": {
                    "type": "integer",
                    "minimum": 1,
                    "maximum": MAX_PREMISE_LIMIT,
                    "default": 10,
                },
            },
            "required": ["query"],
            "additionalProperties": False,
        },
    },
    {
        "name": "verify_candidate_proof",
        "description": (
            "Verify a candidate Rocq proof behind HoldFast's strict firewall: dependency license check, "
            "minimal CIC profile, zero-axiom Print Assumptions, statement-digest pinning, and cold rocqchk."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "module_name": {"type": "string"},
                "theorem_name": {"type": "string"},
                "expected_statement": {"type": "string"},
                "candidate_source": {"type": "string"},
                "replay_rocq": {"type": "boolean", "default": True},
            },
            "required": ["module_name", "theorem_name", "expected_statement", "candidate_source"],
            "additionalProperties": False,
        },
    },
    {
        "name": "golf_proof",
        "description": (
            "Compact a verified Rocq candidate proof by trying smaller tactic sequences and accepting "
            "only strictly shorter proofs that pass cold verification with identical statement digest."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "module_name": {"type": "string"},
                "theorem_name": {"type": "string"},
                "expected_statement": {"type": "string"},
                "candidate_source": {"type": "string"},
                "replay_rocq": {"type": "boolean", "default": True},
            },
            "required": ["module_name", "theorem_name", "expected_statement", "candidate_source"],
            "additionalProperties": False,
        },
    },
    {
        "name": "step_proof",
        "description": (
            "Step interactively through a Rocq theorem tactic-by-tactic using pinned pyrocq-server, "
            "returning live goal states after each step without bypassing cold rocqchk verification."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "source": {"type": "string"},
                "tactics": {
                    "type": "array",
                    "items": {"type": "string"},
                },
                "theorem_name": {"type": "string"},
                "module_name": {"type": "string"},
            },
            "required": ["source", "tactics"],
            "additionalProperties": False,
        },
    },
)


def _normalize_whitespace(text: str) -> str:
    return " ".join(text.split())


def _normalize_ascii_folding(text: str) -> str:
    decomposed = unicodedata.normalize("NFKD", text)
    return "".join(ch for ch in decomposed if unicodedata.category(ch) != "Mn")


def _blank_rocq_comments_and_strings(text: str) -> tuple[str, str]:
    """Return ``(comments_blanked, comments_and_strings_blanked)`` keeping character offsets."""
    chars = list(text)
    chars_no_str = list(text)
    n = len(text)
    i = 0
    while i < n:
        if text[i : i + 2] == "(*":
            depth = 1
            chars[i] = " "
            chars[i + 1] = " "
            chars_no_str[i] = " "
            chars_no_str[i + 1] = " "
            i += 2
            while i < n and depth > 0:
                if text[i : i + 2] == "(*":
                    depth += 1
                    chars[i] = " "
                    chars[i + 1] = " "
                    chars_no_str[i] = " "
                    chars_no_str[i + 1] = " "
                    i += 2
                elif text[i : i + 2] == "*)":
                    depth -= 1
                    chars[i] = " "
                    chars[i + 1] = " "
                    chars_no_str[i] = " "
                    chars_no_str[i + 1] = " "
                    i += 2
                else:
                    if text[i] != "\n":
                        chars[i] = " "
                        chars_no_str[i] = " "
                    i += 1
        elif text[i] == '"':
            chars_no_str[i] = " "
            i += 1
            while i < n:
                if text[i] == '"':
                    if i + 1 < n and text[i + 1] == '"':
                        chars_no_str[i] = " "
                        chars_no_str[i + 1] = " "
                        i += 2
                    else:
                        chars_no_str[i] = " "
                        i += 1
                        break
                else:
                    if text[i] != "\n":
                        chars_no_str[i] = " "
                    i += 1
        else:
            i += 1
    return "".join(chars), "".join(chars_no_str)


def _find_top_level_colon(masked: str, start: int, end: int) -> int:
    """Return index of first ``:`` at delimiter depth 0 in ``masked[start:end]``, or -1."""
    depth = 0
    i = start
    while i < end:
        ch = masked[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            if i + 1 < end and masked[i + 1] in ("=", ":"):
                i += 2
                continue
            return i
        i += 1
    return -1


def _tracked_rocq_paths(root: Path) -> list[Path]:
    """Return sorted tracked ``tools/rocq/*.v`` paths under ``root``."""
    env = corpus.git_environment(root)
    result = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z", "--", "tools/rocq/*.v"],
        env=env,
        capture_output=True,
        check=False,
        timeout=30,
    )
    if result.returncode == 0 and result.stdout:
        paths = [
            root / item.decode("utf-8")
            for item in result.stdout.split(b"\0")
            if item
        ]
        existing = sorted(path for path in paths if path.is_file())
        if existing:
            return existing
    rocq_dir = root / "tools" / "rocq"
    if not rocq_dir.is_dir():
        return []
    return sorted(rocq_dir.glob("*.v"))


def _display_rel_path(root: Path, target: Path) -> str:
    try:
        return target.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        return target.as_posix()


def _extract_rocq_declarations(root: Path, path: Path) -> list[dict[str, object]]:
    """Extract Rocq theorem/lemma/example obligations with source locations and SHA-256 digests."""
    notify_path_read(path)
    rel_path = _display_rel_path(root, path)
    info = path.stat()
    cache_key = (rel_path, info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)
    if is_racily_clean(info, time.time_ns()):
        with _ROCQ_DECL_LOCK:
            cached = _ROCQ_DECL_CACHE.get(cache_key)
        if cached is not None:
            return [dict(row) for row in cached]

    raw = path.read_text(encoding="utf-8")
    no_comments, masked = _blank_rocq_comments_and_strings(raw)

    module_events: list[tuple[int, str, str]] = [
        (m.start(), "start", m.group(1)) for m in _ROCQ_MODULE_START_RE.finditer(masked)
    ]
    module_events.extend(
        (m.start(), "end", m.group(1)) for m in _ROCQ_MODULE_END_RE.finditer(masked)
    )
    module_events.sort(key=lambda item: item[0])

    def module_at(offset: int) -> str | None:
        stack: list[str] = []
        for pos, ev_kind, mod_name in module_events:
            if pos > offset:
                break
            if ev_kind == "start":
                stack.append(mod_name)
            elif stack and stack[-1] == mod_name:
                stack.pop()
        return ".".join(stack) if stack else None

    records: list[dict[str, object]] = []
    for match in _ROCQ_DECL_RE.finditer(masked):
        kind = match.group(1)
        name = match.group(2)
        dot = _SENTENCE_DOT_RE.search(masked, match.end())
        if dot is None:
            continue
        colon = _find_top_level_colon(masked, match.end(), dot.start())
        if colon == -1:
            continue
        binders = _normalize_whitespace(no_comments[match.end() : colon])
        body_type = _normalize_whitespace(no_comments[colon + 1 : dot.start()])
        statement = f"{binders} : {body_type}" if binders else body_type
        site = source_position(raw[: match.start()])
        mod_name = module_at(match.start())
        qualified = f"{mod_name}.{name}" if mod_name is not None else name
        records.append({
            "name": qualified,
            "short_name": name,
            "kind": kind.lower(),
            "module": mod_name,
            "statement": statement,
            "statement_sha256": sha256_bytes(statement.encode("utf-8")),
            "source_path": rel_path,
            "line": site.line,
            "column": site.column,
            "solver_trusted": False,
        })
    if is_racily_clean(info, time.time_ns()):
        with _ROCQ_DECL_LOCK:
            if len(_ROCQ_DECL_CACHE) >= _MAX_ROCQ_DECL_CACHE_ENTRIES:
                _ROCQ_DECL_CACHE.clear()
            _ROCQ_DECL_CACHE[cache_key] = tuple(dict(row) for row in records)
    return records


def _extract_hf_obligations(root: Path, target: Path) -> dict[str, object]:
    """Inspect a ``.hf`` file via HoldFast parser, elaboration, ``math_exports``, and ``ledger``."""
    source_bytes = parser.read_source(target)
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source_bytes, surface=True)
    checked = elaborate.elaborate(source_bytes, parsed)
    exports = solver_ledger.math_exports(checked.gallina)
    ledger_entries = solver_ledger.ledger(checked.gallina)
    ledger_by_export = {entry.export: entry for entry in ledger_entries}

    decl_sites: dict[str, tuple[int, int]] = {}
    ast_obj = parsed.get("ast")
    if isinstance(ast_obj, dict):
        declarations = ast_obj.get("declarations")
        if isinstance(declarations, list):
            for decl in declarations:
                if not isinstance(decl, dict):
                    continue
                name_obj = decl.get("name")
                span_obj = decl.get("span")
                if isinstance(name_obj, dict):
                    decl_name = name_obj.get("text")
                    if isinstance(decl_name, str):
                        site_span = name_obj.get("span") if isinstance(name_obj.get("span"), list) else span_obj
                        if isinstance(site_span, list) and site_span and isinstance(site_span[0], int):
                            prefix = source_bytes[: site_span[0]].decode("utf-8", errors="replace")
                            site = source_position(prefix)
                            decl_sites[decl_name] = (site.line, site.column)

    sorted_decl_names = sorted(decl_sites, key=len, reverse=True)
    gallina_types: dict[str, str] = {}
    for match in _GALLINA_DEF_RE.finditer(checked.gallina):
        gallina_types[match.group(1)] = _normalize_whitespace(match.group(2))

    rel_path = _display_rel_path(root, target)
    obligations: list[dict[str, object]] = []
    seen_exports: set[str] = set()

    for export_name in exports:
        seen_exports.add(export_name)
        entry = ledger_by_export.get(export_name)
        short_name = export_name
        matched_decl: str | None = None
        exp_match = _EXPORT_NAME_RE.match(export_name)
        if exp_match is not None and exp_match.group("decl") is not None:
            rest = exp_match.group("decl")
            short_name = rest
            for cand_decl in sorted_decl_names:
                if rest == cand_decl or rest.startswith(f"{cand_decl}_"):
                    matched_decl = cand_decl
                    break
        if entry is not None:
            line, column = entry.line, entry.column
        elif matched_decl is not None:
            line, column = decl_sites[matched_decl]
        else:
            line, column = 1, 1

        statement = gallina_types.get(export_name, "")
        kind = "solver_trust" if entry is not None else "export"
        obligations.append({
            "name": export_name,
            "short_name": short_name,
            "kind": kind,
            "module": checked.module,
            "statement": statement,
            "statement_sha256": sha256_bytes(statement.encode("utf-8")),
            "source_path": rel_path,
            "line": line,
            "column": column,
            "solver_trusted": entry is not None,
        })

    for entry in ledger_entries:
        if entry.export in seen_exports:
            continue
        statement = gallina_types.get(entry.export, "")
        obligations.append({
            "name": entry.export,
            "short_name": entry.export,
            "kind": "solver_trust",
            "module": checked.module,
            "statement": statement,
            "statement_sha256": sha256_bytes(statement.encode("utf-8")),
            "source_path": rel_path,
            "line": entry.line,
            "column": entry.column,
            "solver_trusted": True,
        })

    return {
        "source": rel_path,
        "kind": "holdfast",
        "module": checked.module,
        "ledger_count": len(ledger_entries),
        "obligations": obligations,
        "count": len(obligations),
    }


def list_obligations(root: Path, source_path: Path | str | None = None) -> dict[str, object]:
    """Inspect a ``.hf`` file or ``tools/rocq/*.v`` declarations for mathematical obligations."""
    resolved_root = Path(root)
    if source_path is None:
        rocq_paths = _tracked_rocq_paths(resolved_root)
        per_file = (
            list(_hash_executor().map(lambda path: _extract_rocq_declarations(resolved_root, path), rocq_paths))
            if len(rocq_paths) > 1
            else [_extract_rocq_declarations(resolved_root, path) for path in rocq_paths]
        )
        obligations = [row for rows in per_file for row in rows]
        return {
            "source": "tools/rocq",
            "kind": "rocq",
            "module": None,
            "ledger_count": 0,
            "obligations": obligations,
            "count": len(obligations),
        }

    raw_target = Path(source_path)
    target = raw_target if raw_target.is_absolute() else (resolved_root / raw_target)
    if not target.is_file():
        raise FileNotFoundError(f"source file not found: {source_path}")
    if target.suffix == ".hf":
        return _extract_hf_obligations(resolved_root, target)
    if target.suffix == ".v":
        rel_path = _display_rel_path(resolved_root, target)
        decls = _extract_rocq_declarations(resolved_root, target)
        return {
            "source": rel_path,
            "kind": "rocq",
            "module": decls[0]["module"] if decls else None,
            "ledger_count": 0,
            "obligations": decls,
            "count": len(decls),
        }
    raise ValueError(f"unsupported source extension for list_obligations: {target.suffix!r}")


def _read_json_receipt(path: Path) -> dict[str, object] | None:
    if not path.is_file():
        return None
    try:
        raw = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError):
        return None
    return cast("dict[str, object]", raw) if isinstance(raw, dict) else None


def _count_valid_subcache_entries(directory: Path | None) -> int:
    if directory is None or not directory.is_dir():
        return 0
    count = 0
    try:
        with os.scandir(directory) as entries:
            for entry in entries:
                if entry.is_dir() and _HEX_64_RE.fullmatch(entry.name):
                    receipt = _read_json_receipt(Path(entry.path) / "receipt.json")
                    if receipt is not None and receipt.get("key") == entry.name:
                        count += 1
    except OSError:
        return count
    return count


def query_rocq_cache(
    root: Path,
    unit_name: str | None = None,
    *,
    cache_dir: Path | None = None,
) -> dict[str, object]:
    """Read-only inspection of ``rocq_cache`` root, cached counts, and unit key status."""
    support_root = cache_dir if cache_dir is not None else rocq_cache.support_cache_root()
    if cache_dir is not None:
        compile_root: Path | None = cache_dir / "rocq-compile-cache"
        rocqchk_root: Path | None = cache_dir / "rocqchk-cache"
        graded_root: Path | None = cache_dir / "graded-replay-cache"
    else:
        compile_root = rocq_cache.compile_cache_root()
        rocqchk_root = rocq_cache.rocqchk_cache_root()
        graded_root = rocq_cache.graded_replay_cache_root()

    unit_stem = Path(unit_name).stem if unit_name is not None and unit_name.strip() else None
    source_sha256: str | None = None
    if unit_stem is not None:
        candidate_v = Path(root) / "tools" / "rocq" / f"{unit_stem}.v"
        if candidate_v.is_file():
            source_sha256 = file_sha256(candidate_v)

    if support_root is None or not support_root.is_dir():
        return {
            "available": False,
            "read_only": True,
            "verification_bypassed": False,
            "cache_bypassed": rocq_cache.cache_disabled(),
            "cache_root": str(support_root) if support_root is not None else None,
            "entry_count": 0,
            "support_entries": 0,
            "compile_entries": 0,
            "rocqchk_entries": 0,
            "graded_replay_entries": 0,
            "unit_name": unit_stem,
            "unit_source_sha256": source_sha256,
            "key_status": "unavailable",
            "matching_keys": [],
            "corrupt_keys": [],
        }

    support_entries = 0
    matching_keys: list[dict[str, object]] = []
    corrupt_keys: list[str] = []
    target_vo = f"{unit_stem}.vo" if unit_stem is not None else None

    with os.scandir(support_root) as entries:
        children = sorted(
            (entry for entry in entries if entry.is_dir() and _HEX_64_RE.fullmatch(entry.name)),
            key=lambda entry: entry.name,
        )
    for entry in children:
        child = Path(entry.path)
        receipt = _read_json_receipt(child / "receipt.json")
        if receipt is None or receipt.get("key") != child.name:
            continue
        vo_map = receipt.get("vo_sha256")
        if not isinstance(vo_map, dict):
            continue
        support_entries += 1
        if target_vo is not None and target_vo in vo_map:
            expected_vo_sha = vo_map[target_vo]
            vo_file = child / target_vo
            v_file = child / f"{unit_stem}.v"
            valid_entry = (
                isinstance(expected_vo_sha, str)
                and vo_file.is_file()
                and v_file.is_file()
                and file_sha256(vo_file) == expected_vo_sha
            )
            if valid_entry:
                matching_keys.append({
                    "key": child.name,
                    "unit_v_sha256": file_sha256(v_file),
                    "vo_sha256": expected_vo_sha,
                })
            else:
                corrupt_keys.append(child.name)

    compile_entries = _count_valid_subcache_entries(compile_root)
    rocqchk_entries = _count_valid_subcache_entries(rocqchk_root)
    graded_entries = _count_valid_subcache_entries(graded_root)
    total_entries = support_entries + compile_entries + rocqchk_entries + graded_entries

    if unit_stem is not None:
        if matching_keys:
            key_status = "hit"
        elif corrupt_keys:
            key_status = "corrupt"
        else:
            key_status = "miss"
    else:
        key_status = "populated" if total_entries > 0 else "empty"

    return {
        "available": True,
        "read_only": True,
        "verification_bypassed": False,
        "cache_bypassed": rocq_cache.cache_disabled(),
        "cache_root": str(support_root),
        "entry_count": total_entries,
        "support_entries": support_entries,
        "compile_entries": compile_entries,
        "rocqchk_entries": rocqchk_entries,
        "graded_replay_entries": graded_entries,
        "unit_name": unit_stem,
        "unit_source_sha256": source_sha256,
        "key_status": key_status,
        "matching_keys": matching_keys[:16],
        "corrupt_keys": corrupt_keys[:16],
    }


def _premise_tokens(text: str, *, include_stop_words: bool = False) -> set[str]:
    tokens: set[str] = set()
    for ident in _IDENT_TOKEN_RE.findall(text):
        lowered = ident.lower()
        if include_stop_words or lowered not in _STOP_WORDS:
            tokens.add(lowered)
        for underscore_part in ident.split("_"):
            if not underscore_part:
                continue
            for camel_part in _CAMEL_SPLIT_RE.split(underscore_part):
                sub = camel_part.lower()
                if sub and (include_stop_words or sub not in _STOP_WORDS):
                    tokens.add(sub)
    for sym in _SYMBOL_TOKEN_RE.findall(text):
        tokens.add(sym)
    return tokens


def search_premises(root: Path, query: str, *, limit: int = 10) -> dict[str, object]:
    """Deterministic premise retriever indexing tracked ``tools/rocq/*.v`` signatures."""
    if not isinstance(query, str) or not query.strip():
        raise ValueError("search_premises requires a non-empty query string")
    if limit <= 0 or limit > MAX_PREMISE_LIMIT:
        raise ValueError(f"search_premises limit must be in 1..{MAX_PREMISE_LIMIT}, got {limit}")

    resolved_root = Path(root)
    query_tokens = _premise_tokens(query, include_stop_words=False)
    if not query_tokens:
        query_tokens = _premise_tokens(query, include_stop_words=True)
    if not query_tokens:
        return {
            "query": query,
            "limit": limit,
            "indexed_count": 0,
            "count": 0,
            "matches": [],
        }

    rocq_paths = _tracked_rocq_paths(resolved_root)
    per_file = (
        list(_hash_executor().map(lambda path: _extract_rocq_declarations(resolved_root, path), rocq_paths))
        if len(rocq_paths) > 1
        else [_extract_rocq_declarations(resolved_root, path) for path in rocq_paths]
    )
    indexed_records = [row for rows in per_file for row in rows]

    scored: list[tuple[float, int, str, int, str, dict[str, object]]] = []
    for record in indexed_records:
        name = str(record["name"])
        short_name = str(record["short_name"])
        statement = str(record["statement"])
        name_tokens = _premise_tokens(short_name, include_stop_words=True) | _premise_tokens(
            name, include_stop_words=True
        )
        stmt_tokens = _premise_tokens(statement, include_stop_words=False)
        all_tokens = name_tokens | stmt_tokens
        overlap = query_tokens & all_tokens
        if not overlap:
            continue
        name_overlap = len(query_tokens & name_tokens)
        jaccard = len(overlap) / len(query_tokens | all_tokens)
        coverage = len(overlap) / len(query_tokens)
        name_bonus = 0.35 * (name_overlap / len(query_tokens))
        exact_bonus = 0.25 if query.strip().lower() in short_name.lower() else 0.0
        score = round(0.55 * coverage + 0.45 * jaccard + name_bonus + exact_bonus, 6)
        match_record: dict[str, object] = {
            **record,
            "score": score,
            "matched_tokens": sorted(overlap),
        }
        scored.append((
            -score,
            -name_overlap,
            str(record["source_path"]),
            int(cast("int", record["line"])),
            name,
            match_record,
        ))

    scored.sort(key=lambda item: (item[0], item[1], item[2], item[3], item[4]))
    matches = [item[5] for item in scored[:limit]]
    return {
        "query": query,
        "limit": limit,
        "indexed_count": len(indexed_records),
        "count": len(matches),
        "matches": matches,
    }


def _flatten_declaration_item(item: str | Mapping[str, object]) -> str:
    if isinstance(item, str):
        return item
    if isinstance(item, Mapping):
        parts = [f"{k}: {v}" for k, v in sorted(item.items(), key=lambda kv: str(kv[0]))]
        return " ; ".join(parts)
    raise TypeError(f"unsupported dependency declaration entry: {type(item).__name__}")


def check_dependency_licenses(
    declarations: str | Sequence[str | Mapping[str, object]],
) -> tuple[str, ...]:
    """Enforce HoldFast's licensing boundary, rejecting reciprocal and excluded dependencies."""
    raw_items: list[str]
    if isinstance(declarations, str):
        raw_items = [declarations]
    else:
        raw_items = [_flatten_declaration_item(item) for item in declarations]

    checked: list[str] = []
    for raw in raw_items:
        folded = _normalize_ascii_folding(raw)
        if (lic_match := _RECIPROCAL_LICENSE_RE.search(folded)) is not None:
            raise ValueError(
                f"refused reciprocal license dependency: {lic_match.group(0).strip()!r}"
            )
        if (proj_match := _EXCLUDED_PROJECT_RE.search(folded)) is not None:
            raise ValueError(
                f"refused excluded reciprocal/non-commercial project dependency: {proj_match.group(0).strip()!r}"
            )
        checked.append(raw)
    return tuple(checked)


def _safe_stdlib_preamble(stripped_source: str) -> str:
    lines: list[str] = []
    for raw_line in stripped_source.splitlines():
        line = raw_line.strip()
        if line and _SAFE_STDLIB_IMPORT_RE.fullmatch(line):
            lines.append(line)
    return "\n".join(lines) + ("\n" if lines else "")


def _classify_firewall_error(message: str) -> str:
    lowered = message.lower()
    if "reciprocal" in lowered or "excluded" in lowered or "license" in lowered:
        return "reciprocal_dependency"
    if "admitted" in lowered or "admit" in lowered or "proof bypass" in lowered or "abort" in lowered:
        return "admitted_proof"
    if "axiom" in lowered or "parameter" in lowered or "conjecture" in lowered or "variable" in lowered or "assumption" in lowered:
        return "injected_axiom"
    if "statement" in lowered or "digest" in lowered:
        return "altered_statement"
    if "kernel" in lowered or "profile" in lowered or "flag" in lowered:
        return "kernel_profile"
    return "verification_refused"


def _find_theorem_proof_span(
    source: str,
    theorem_name: str,
) -> tuple[int, int, int, str, str] | None:
    """Locate ``(proof_start, body_start, body_end, end_keyword, statement_text)`` for ``theorem_name``."""
    no_comments, masked = _blank_rocq_comments_and_strings(source)
    for match in _ROCQ_DECL_RE.finditer(masked):
        if match.group(2) != theorem_name:
            continue
        dot = _SENTENCE_DOT_RE.search(masked, match.end())
        if dot is None:
            return None
        colon = _find_top_level_colon(masked, match.end(), dot.start())
        if colon == -1:
            return None
        binders = _normalize_whitespace(no_comments[match.end() : colon])
        body_type = _normalize_whitespace(no_comments[colon + 1 : dot.start()])
        statement = f"{binders} : {body_type}" if binders else body_type
        after_stmt = dot.end()
        proof_kw = _PROOF_START_RE.search(masked, after_stmt)
        end_kw = _PROOF_END_RE.search(masked, after_stmt)
        if end_kw is None:
            return None
        if proof_kw is not None and proof_kw.start() < end_kw.start():
            body_start = proof_kw.end()
            proof_start = proof_kw.start()
        else:
            body_start = after_stmt
            proof_start = after_stmt
        return proof_start, body_start, end_kw.start(), str(end_kw.group(1)), statement
    return None


def _refusal_verdict(
    module_name: str,
    theorem_name: str,
    reason: str,
    error: str,
    *,
    expected_digest: str = "",
    candidate_digest: str = "",
    assumptions: list[str] | None = None,
    rocqchk_axioms: list[str] | None = None,
    rocq_replayed: bool = False,
    machine_wall_seconds: float = 0.0,
) -> dict[str, object]:
    return {
        "accepted": False,
        "module": module_name,
        "theorem": theorem_name,
        "statement_sha256": candidate_digest,
        "expected_statement_sha256": expected_digest,
        "assumptions": assumptions or [],
        "rocqchk_axioms": rocqchk_axioms or [],
        "rocq_replayed": rocq_replayed,
        "search_disabled": True,
        "cold_replay": True,
        "machine_wall_seconds": round(machine_wall_seconds, 6),
        "refusal_reason": reason,
        "error": error,
    }


def _compile_unit_cold(
    compiler: list[str],
    directory: Path,
    filename: str,
    env: Mapping[str, str],
    timeout: int = 180,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [*compiler, filename],
        cwd=directory,
        env=dict(env),
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
        timeout=timeout,
    )


def verify_candidate_proof(
    module_name: str,
    theorem_name: str,
    expected_statement: str,
    candidate_source: str,
    *,
    replay_rocq: bool = True,
    support_units: Sequence[tuple[str, bytes]] = (),
    check_kernel: bool = True,
) -> dict[str, object]:
    """Verify a candidate proof behind HoldFast's license, kernel-profile, digest, and ``rocqchk`` firewall."""
    if not module_name.strip() or not theorem_name.strip():
        return _refusal_verdict(
            module_name, theorem_name, "invalid_target", "module_name and theorem_name must be non-empty",
        )
    if not expected_statement.strip():
        return _refusal_verdict(
            module_name, theorem_name, "invalid_target", "expected_statement must be non-empty",
        )

    # 1. Dependency / reciprocal-license boundary check.
    try:
        check_dependency_licenses([candidate_source])
    except ValueError as err:
        return _refusal_verdict(module_name, theorem_name, "reciprocal_dependency", str(err))

    # 2. Static kernel profile, proof-bypass, and zero-axiom ledger checks.
    stripped = solver_ledger.strip_rocq_comments(candidate_source, strip_strings=True)
    if (admit_hit := _ADMIT_TACTIC_RE.search(stripped)) is not None:
        return _refusal_verdict(
            module_name,
            theorem_name,
            "admitted_proof",
            f"candidate source contains prohibited proof bypass: {admit_hit.group(0)!r}",
        )
    if (axiom_hit := _EXPLICIT_AXIOM_RE.search(stripped)) is not None:
        return _refusal_verdict(
            module_name,
            theorem_name,
            "injected_axiom",
            f"candidate source declares prohibited assumption: {axiom_hit.group(0).strip()!r}",
        )
    try:
        solver_ledger.check_kernel_profile(candidate_source)
        ledger_entries = solver_ledger.ledger(candidate_source)
    except ValueError as err:
        return _refusal_verdict(
            module_name, theorem_name, _classify_firewall_error(str(err)), str(err),
        )
    if ledger_entries:
        return _refusal_verdict(
            module_name,
            theorem_name,
            "injected_axiom",
            f"candidate source contains solver-trust axiom: {ledger_entries[0].axiom}",
        )
    if (shadow_hit := _SHADOW_BUILTINS_RE.search(stripped)) is not None:
        return _refusal_verdict(
            module_name,
            theorem_name,
            "altered_statement",
            f"candidate source attempts to shadow built-in kernel symbols: {shadow_hit.group(0).strip()!r}",
        )

    span_info = _find_theorem_proof_span(candidate_source, theorem_name)
    if span_info is None:
        return _refusal_verdict(
            module_name,
            theorem_name,
            "missing_theorem",
            f"theorem {theorem_name!r} with terminating Qed/Defined not found in candidate source",
        )
    _, _, _, end_kw, parsed_stmt = span_info
    if end_kw not in {"Qed", "Defined"}:
        return _refusal_verdict(
            module_name,
            theorem_name,
            "admitted_proof",
            f"theorem {theorem_name!r} ended with {end_kw!r} instead of Qed/Defined",
        )

    if not replay_rocq:
        expected_norm = _normalize_whitespace(expected_statement)
        parsed_norm = _normalize_whitespace(parsed_stmt)
        expected_digest = sha256_bytes(expected_norm.encode("utf-8"))
        cand_digest = sha256_bytes(parsed_norm.encode("utf-8"))
        if cand_digest != expected_digest:
            return _refusal_verdict(
                module_name,
                theorem_name,
                "altered_statement",
                "candidate theorem statement does not match pinned expected_statement",
                expected_digest=expected_digest,
                candidate_digest=cand_digest,
            )
        return {
            "accepted": True,
            "module": module_name,
            "theorem": theorem_name,
            "statement_sha256": cand_digest,
            "expected_statement_sha256": expected_digest,
            "assumptions": [],
            "rocqchk_axioms": [],
            "rocq_replayed": False,
            "search_disabled": True,
            "cold_replay": False,
            "machine_wall_seconds": 0.0,
            "refusal_reason": None,
            "error": None,
        }

    # 3. Cold, scrubbed-env, search-off Rocq 9.3.0 + Print Assumptions + statement-digest + rocqchk replay.
    compiler = [*proofenv.rocq_command(), "-q", "-disallow-sprop"]
    try:
        solver_ledger.check_prover_flags(compiler)
    except ValueError as err:
        return _refusal_verdict(module_name, theorem_name, "kernel_profile", str(err))

    env = rocq_cache.scrubbed_checker_env()
    t_machine_start = time.perf_counter()

    unpatched = rocq_cache.unpatched_subprocess()
    comp_digest = rocq_cache.compiler_sha256(compiler)
    ver_key = (compiler[0], comp_digest)
    with _PROOF_CACHE_LOCK:
        version_verified = unpatched and ver_key in _VERIFIED_PROVER_VERSIONS
    if not version_verified:
        ver_proc = subprocess.run(
            [compiler[0], "--version"],
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=30,
        )
        if ver_proc.returncode != 0:
            elapsed = time.perf_counter() - t_machine_start
            return _refusal_verdict(
                module_name,
                theorem_name,
                "prover_unavailable",
                f"failed to query Rocq version: {(ver_proc.stderr or ver_proc.stdout).strip()}",
                machine_wall_seconds=elapsed,
            )
        try:
            solver_ledger.check_prover_version(f"{ver_proc.stdout}\n{ver_proc.stderr}")
        except ValueError as err:
            elapsed = time.perf_counter() - t_machine_start
            return _refusal_verdict(
                module_name, theorem_name, "kernel_profile", str(err), machine_wall_seconds=elapsed,
            )
        if unpatched:
            with _PROOF_CACHE_LOCK:
                _VERIFIED_PROVER_VERSIONS.add(ver_key)

    has_module_wrapper = (
        re.search(rf"(?m)^[ \t]*Module\s+{re.escape(module_name)}\s*\.", stripped) is not None
    )
    unit_stem = f"{module_name}HarnessUnit" if has_module_wrapper else module_name
    unit_filename = f"{unit_stem}.v"
    preamble = _safe_stdlib_preamble(stripped)
    if has_module_wrapper:
        ref_source = (
            f"{preamble}"
            f"Module {module_name}.\n"
            f"Axiom {theorem_name} : {expected_statement}.\n"
            f"End {module_name}.\n"
        )
        import_stmt = f"Require Import {unit_stem}.\nImport {module_name}."
    else:
        ref_source = f"{preamble}Axiom {theorem_name} : {expected_statement}.\n"
        import_stmt = f"Require Import {unit_stem}."

    ref_key: tuple[object, ...] = (
        comp_digest,
        tuple(compiler[1:]),
        preamble,
        module_name,
        has_module_wrapper,
        theorem_name,
        expected_statement,
        tuple((name, sha256_bytes(data)) for name, data in support_units),
    )
    expected_digest: str | None = None
    ref_cache_file: Path | None = None
    if unpatched and comp_digest is not None:
        with _PROOF_CACHE_LOCK:
            expected_digest = _REF_STATEMENT_DIGESTS.get(ref_key)
        if (compile_root := rocq_cache.compile_cache_root()) is not None:
            ref_cache_key = json.dumps(
                [
                    comp_digest,
                    list(compiler[1:]),
                    preamble,
                    module_name,
                    has_module_wrapper,
                    theorem_name,
                    expected_statement,
                    [[name, sha256_bytes(data)] for name, data in support_units],
                ],
                separators=(",", ":"),
            ).encode("utf-8")
            ref_cache_file = compile_root / "proof-harness-refs" / f"{sha256_bytes(ref_cache_key)}.txt"
            if expected_digest is None and ref_cache_file.is_file():
                try:
                    cached_text = ref_cache_file.read_text(encoding="utf-8").strip()
                except OSError:
                    cached_text = ""
                if _HEX_64_RE.fullmatch(cached_text) is not None:
                    expected_digest = cached_text
                    with _PROOF_CACHE_LOCK:
                        _REF_STATEMENT_DIGESTS[ref_key] = expected_digest

    # 3a. Cold candidate compilation, Print Assumptions, Check @theorem, and optional rocqchk.
    with tempfile.TemporaryDirectory(prefix="holdfast-harness-cand-") as cand_tmp:
        cand_dir = Path(cand_tmp)
        support_stems: list[str] = []
        for sup_name, sup_bytes in support_units:
            sup_file = sup_name if sup_name.endswith(".v") else f"{sup_name}.v"
            support_stems.append(Path(sup_file).stem)
            (cand_dir / sup_file).write_bytes(sup_bytes)
            sup_res = _compile_unit_cold(compiler, cand_dir, sup_file, env)
            if sup_res.returncode != 0:
                elapsed = time.perf_counter() - t_machine_start
                return _refusal_verdict(
                    module_name,
                    theorem_name,
                    "rocq_compile_error",
                    f"support unit {sup_file} failed to compile: {(sup_res.stderr or sup_res.stdout).strip()}",
                    expected_digest=expected_digest or "",
                    machine_wall_seconds=elapsed,
                )
        (cand_dir / unit_filename).write_text(candidate_source, encoding="utf-8", newline="\n")
        cand_compile = _compile_unit_cold(compiler, cand_dir, unit_filename, env)
        if cand_compile.returncode != 0:
            elapsed = time.perf_counter() - t_machine_start
            return _refusal_verdict(
                module_name,
                theorem_name,
                "rocq_compile_error",
                f"candidate proof failed to compile: {(cand_compile.stderr or cand_compile.stdout).strip()}",
                expected_digest=expected_digest or "",
                machine_wall_seconds=elapsed,
            )

        cand_audit_src = solver_ledger.build_audit_script(import_stmt, [theorem_name])
        (cand_dir / "CandAudit.v").write_text(cand_audit_src, encoding="utf-8", newline="\n")
        cand_audit = _compile_unit_cold(compiler, cand_dir, "CandAudit.v", env)
        if cand_audit.returncode != 0:
            elapsed = time.perf_counter() - t_machine_start
            return _refusal_verdict(
                module_name,
                theorem_name,
                "rocq_compile_error",
                f"candidate audit script failed: {(cand_audit.stderr or cand_audit.stdout).strip()}",
                expected_digest=expected_digest or "",
                machine_wall_seconds=elapsed,
            )

        try:
            reported_axioms, cand_digest = solver_ledger.parse_full_audit(
                cand_audit.stdout, 1, module_name, (),
            )
        except ValueError as err:
            elapsed = time.perf_counter() - t_machine_start
            return _refusal_verdict(
                module_name,
                theorem_name,
                _classify_firewall_error(str(err)),
                str(err),
                expected_digest=expected_digest or "",
                machine_wall_seconds=elapsed,
            )

        checked_targets = _CHECK_LINE_RE.findall(cand_audit.stdout)
        if checked_targets != [solver_ledger.STATEMENT_AUDIT_MARKER, theorem_name]:
            elapsed = time.perf_counter() - t_machine_start
            return _refusal_verdict(
                module_name,
                theorem_name,
                "altered_statement",
                f"checked target list {checked_targets!r} did not match {[solver_ledger.STATEMENT_AUDIT_MARKER, theorem_name]!r}",
                expected_digest=expected_digest or "",
                candidate_digest=cand_digest,
                machine_wall_seconds=elapsed,
            )

        # 3b. Reference statement digest via STATEMENT_AUDIT_MARKER + parse_full_audit (memoized in memory and on disk).
        if expected_digest is None:
            with tempfile.TemporaryDirectory(prefix="holdfast-harness-ref-") as ref_tmp:
                ref_dir = Path(ref_tmp)
                for sup_name, sup_bytes in support_units:
                    sup_file = sup_name if sup_name.endswith(".v") else f"{sup_name}.v"
                    (ref_dir / sup_file).write_bytes(sup_bytes)
                    sup_res = _compile_unit_cold(compiler, ref_dir, sup_file, env)
                    if sup_res.returncode != 0:
                        elapsed = time.perf_counter() - t_machine_start
                        return _refusal_verdict(
                            module_name,
                            theorem_name,
                            "rocq_compile_error",
                            f"support unit {sup_file} failed to compile: {(sup_res.stderr or sup_res.stdout).strip()}",
                            machine_wall_seconds=elapsed,
                        )
                (ref_dir / unit_filename).write_text(ref_source, encoding="utf-8", newline="\n")
                ref_unit = _compile_unit_cold(compiler, ref_dir, unit_filename, env)
                if ref_unit.returncode != 0:
                    elapsed = time.perf_counter() - t_machine_start
                    return _refusal_verdict(
                        module_name,
                        theorem_name,
                        "invalid_expected_statement",
                        f"expected_statement failed to elaborate in Rocq: {(ref_unit.stderr or ref_unit.stdout).strip()}",
                        machine_wall_seconds=elapsed,
                    )
                ref_audit_src = (
                    f"{import_stmt}\n"
                    "Set Printing All.\n"
                    "Definition holdfast_ref_closed : Corelib.Init.Datatypes.unit := Corelib.Init.Datatypes.tt.\n"
                    "Print Assumptions holdfast_ref_closed.\n"
                    f"Inductive {solver_ledger.STATEMENT_AUDIT_TYPE} := {solver_ledger.STATEMENT_AUDIT_MARKER}.\n"
                    f"Check {solver_ledger.STATEMENT_AUDIT_MARKER}.\n"
                    f"Check @{theorem_name}.\n"
                )
                (ref_dir / "RefAudit.v").write_text(ref_audit_src, encoding="utf-8", newline="\n")
                ref_audit = _compile_unit_cold(compiler, ref_dir, "RefAudit.v", env)
                if ref_audit.returncode != 0:
                    elapsed = time.perf_counter() - t_machine_start
                    return _refusal_verdict(
                        module_name,
                        theorem_name,
                        "invalid_expected_statement",
                        f"expected_statement failed to elaborate in Rocq: {(ref_audit.stderr or ref_audit.stdout).strip()}",
                        machine_wall_seconds=elapsed,
                    )
                try:
                    _, expected_digest = solver_ledger.parse_full_audit(
                        ref_audit.stdout, 1, module_name, (),
                    )
                except ValueError as err:
                    elapsed = time.perf_counter() - t_machine_start
                    return _refusal_verdict(
                        module_name,
                        theorem_name,
                        "invalid_expected_statement",
                        str(err),
                        machine_wall_seconds=elapsed,
                    )
            if unpatched and comp_digest is not None:
                with _PROOF_CACHE_LOCK:
                    _REF_STATEMENT_DIGESTS[ref_key] = expected_digest
                if ref_cache_file is not None:
                    try:
                        ref_cache_file.parent.mkdir(parents=True, exist_ok=True)
                        with atomic_path(ref_cache_file) as pending:
                            pending.write_text(expected_digest, encoding="utf-8")
                    except OSError:
                        pass

        if cand_digest != expected_digest:
            elapsed = time.perf_counter() - t_machine_start
            return _refusal_verdict(
                module_name,
                theorem_name,
                "altered_statement",
                f"statement digest mismatch (expected {expected_digest[:12]}, got {cand_digest[:12]})",
                expected_digest=expected_digest,
                candidate_digest=cand_digest,
                assumptions=reported_axioms,
                machine_wall_seconds=elapsed,
            )

        chk_axioms: list[str] = []
        if check_kernel:
            try:
                chk_axioms = rocq_cache.check_kernel(
                    cand_dir,
                    [*support_stems, unit_stem],
                    allowed_axioms=(),
                    isolate=True,
                    use_cache=False,
                )
            except (ValueError, RuntimeError, subprocess.SubprocessError) as err:
                elapsed = time.perf_counter() - t_machine_start
                return _refusal_verdict(
                    module_name,
                    theorem_name,
                    _classify_firewall_error(str(err)),
                    f"rocqchk refused candidate unit: {err}",
                    expected_digest=expected_digest,
                    candidate_digest=cand_digest,
                    assumptions=reported_axioms,
                    machine_wall_seconds=elapsed,
                )

    elapsed = time.perf_counter() - t_machine_start
    return {
        "accepted": True,
        "module": module_name,
        "theorem": theorem_name,
        "statement_sha256": cand_digest,
        "expected_statement_sha256": expected_digest,
        "assumptions": reported_axioms,
        "rocqchk_axioms": chk_axioms,
        "rocq_replayed": True,
        "search_disabled": True,
        "cold_replay": True,
        "machine_wall_seconds": round(elapsed, 6),
        "refusal_reason": None,
        "error": None,
    }


def _split_proof_steps(body: str) -> list[str]:
    """Split a Rocq proof body into top-level sentences/tactic blocks."""
    steps: list[str] = []
    n = len(body)
    i = 0
    start = 0
    brace_depth = 0
    paren_depth = 0
    in_string = False
    while i < n:
        ch = body[i]
        if in_string:
            if ch == '"':
                if i + 1 < n and body[i + 1] == '"':
                    i += 2
                    continue
                in_string = False
            i += 1
            continue
        if body[i : i + 2] == "(*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if body[i : i + 2] == "(*":
                    depth += 1
                    i += 2
                elif body[i : i + 2] == "*)":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        if ch == '"':
            in_string = True
            i += 1
            continue
        if ch == "{":
            brace_depth += 1
        elif ch == "}":
            brace_depth = max(0, brace_depth - 1)
            if brace_depth == 0 and paren_depth == 0:
                seg = body[start : i + 1].strip()
                if seg:
                    steps.append(seg)
                start = i + 1
        elif ch == "(":
            paren_depth += 1
        elif ch == ")":
            paren_depth = max(0, paren_depth - 1)
        elif ch == "." and brace_depth == 0 and paren_depth == 0 and (
            i + 1 == n or body[i + 1].isspace()
        ):
            seg = body[start : i + 1].strip()
            if seg:
                steps.append(seg)
            start = i + 1
        i += 1
    tail = body[start:].strip()
    if tail:
        steps.append(tail)
    return steps


def _replace_proof_body(source: str, body_start: int, body_end: int, new_body: str) -> str:
    clean_body = new_body.strip()
    return f"{source[:body_start]} {clean_body} {source[body_end:]}"


def golf_proof(
    module_name: str,
    theorem_name: str,
    expected_statement: str,
    candidate_source: str,
    *,
    replay_rocq: bool = True,
    support_units: Sequence[tuple[str, bytes]] = (),
    max_attempts: int = 12,
) -> dict[str, object]:
    """Try compact tactic reductions and accept only shorter cold-verified zero-axiom proofs."""
    t_total_start = time.perf_counter()
    base_verdict = verify_candidate_proof(
        module_name,
        theorem_name,
        expected_statement,
        candidate_source,
        replay_rocq=replay_rocq,
        support_units=support_units,
        check_kernel=False,
    )
    machine_wall = float(cast("float", base_verdict["machine_wall_seconds"]))
    if not base_verdict["accepted"]:
        agent_loop = max(0.0, (time.perf_counter() - t_total_start) - machine_wall)
        return {
            **base_verdict,
            "golfed": False,
            "baseline_bytes": len(candidate_source.encode("utf-8")),
            "golfed_bytes": len(candidate_source.encode("utf-8")),
            "bytes_saved": 0,
            "baseline_steps": 0,
            "golfed_steps": 0,
            "attempts": 0,
            "accepted_attempts": 0,
            "golfed_source": candidate_source,
            "agent_loop_seconds": round(agent_loop, 6),
        }

    baseline_digest = str(base_verdict["statement_sha256"])
    span_info = _find_theorem_proof_span(candidate_source, theorem_name)
    if span_info is None:
        raise RuntimeError(f"missing theorem proof span after verification: {theorem_name}")
    _, body_start, body_end, _, _ = span_info
    baseline_body = candidate_source[body_start:body_end]
    baseline_steps = _split_proof_steps(baseline_body)

    best_source = candidate_source
    best_body = baseline_body.strip()
    best_steps = baseline_steps
    attempts = 0
    accepted_attempts = 0

    def try_candidate(new_body: str) -> bool:
        nonlocal best_source, best_body, best_steps, attempts, accepted_attempts, machine_wall
        if attempts >= max_attempts:
            return False
        candidate_text = _replace_proof_body(candidate_source, body_start, body_end, new_body)
        if len(candidate_text.encode("utf-8")) >= len(best_source.encode("utf-8")):
            return False
        attempts += 1
        verdict = verify_candidate_proof(
            module_name,
            theorem_name,
            expected_statement,
            candidate_text,
            replay_rocq=replay_rocq,
            support_units=support_units,
            check_kernel=False,
        )
        machine_wall += float(cast("float", verdict["machine_wall_seconds"]))
        if (
            verdict["accepted"]
            and verdict["assumptions"] == []
            and verdict["rocqchk_axioms"] == []
            and verdict["statement_sha256"] == baseline_digest
        ):
            accepted_attempts += 1
            best_source = candidate_text
            best_body = new_body.strip()
            best_steps = _split_proof_steps(best_body)
            return True
        return False

    if replay_rocq:
        # Try compact one-liner reductions first.
        direct_candidates: list[str] = [
            "lia.",
            "intros; lia.",
            "reflexivity.",
            "intros; reflexivity.",
            "congruence.",
            "intros; congruence.",
            "easy.",
            "tauto.",
        ]
        ind_match = re.search(r"\b(?:induction|destruct)\s+([A-Za-z_][A-Za-z0-9_']*)", baseline_body)
        if ind_match is not None:
            var_name = ind_match.group(1)
            direct_candidates.insert(2, f"intros {var_name}; induction {var_name}; cbn; congruence.")
            direct_candidates.insert(3, f"induction {var_name}; cbn; congruence.")
            direct_candidates.insert(4, f"destruct {var_name}; lia.")
        if re.search(r"\bLia\b", candidate_source) is None:
            direct_candidates = [cand for cand in direct_candidates if "lia" not in cand]

        for cand in direct_candidates:
            if len(best_steps) <= 1 and len(best_body) <= len(cand):
                break
            if try_candidate(cand):
                break

        # Strip explicit no-op ``idtac.`` steps before per-step pruning.
        without_idtac = [step for step in best_steps if step != "idtac."]
        if without_idtac and len(without_idtac) < len(best_steps):
            try_candidate(" ".join(without_idtac))

        # Iteratively prune redundant steps if multi-step proof remains.
        while len(best_steps) > 1 and attempts < max_attempts:
            improved = False
            for idx in range(len(best_steps)):
                if attempts >= max_attempts:
                    break
                reduced_steps = [step for pos, step in enumerate(best_steps) if pos != idx]
                reduced_body = " ".join(reduced_steps)
                if try_candidate(reduced_body):
                    improved = True
                    break
            if not improved:
                break

    # Safe whitespace/no-op compaction (valid even when replay_rocq=False).
    non_noop = [step for step in best_steps if step not in {"idtac.", "simpl.", "cbn."} or not replay_rocq]
    if replay_rocq:
        compact_body = _normalize_whitespace(" ".join(non_noop or best_steps))
    else:
        compact_body = _normalize_whitespace(
            " ".join(step for step in best_steps if step != "idtac.") or best_body
        )
    if compact_body and len(_replace_proof_body(candidate_source, body_start, body_end, compact_body).encode("utf-8")) < len(best_source.encode("utf-8")):
        try_candidate(compact_body)

    final_assumptions: list[str] = []
    final_rocqchk_axioms: list[str] = []
    final_digest = baseline_digest
    if replay_rocq:
        final_verdict = verify_candidate_proof(
            module_name,
            theorem_name,
            expected_statement,
            best_source,
            replay_rocq=True,
            support_units=support_units,
            check_kernel=True,
        )
        machine_wall += float(cast("float", final_verdict["machine_wall_seconds"]))
        if (
            not final_verdict["accepted"]
            or final_verdict["assumptions"] != []
            or final_verdict["rocqchk_axioms"] != []
            or final_verdict["statement_sha256"] != baseline_digest
        ):
            total_elapsed = time.perf_counter() - t_total_start
            agent_loop = max(0.0, total_elapsed - machine_wall)
            return {
                **final_verdict,
                "accepted": False,
                "golfed": False,
                "baseline_bytes": len(candidate_source.encode("utf-8")),
                "golfed_bytes": len(candidate_source.encode("utf-8")),
                "bytes_saved": 0,
                "baseline_steps": len(baseline_steps),
                "golfed_steps": len(best_steps),
                "attempts": attempts,
                "accepted_attempts": accepted_attempts,
                "golfed_source": candidate_source,
                "machine_wall_seconds": round(machine_wall, 6),
                "agent_loop_seconds": round(agent_loop, 6),
            }
        final_assumptions = cast("list[str]", final_verdict["assumptions"])
        final_rocqchk_axioms = cast("list[str]", final_verdict["rocqchk_axioms"])
        final_digest = str(final_verdict["statement_sha256"])

    baseline_bytes = len(candidate_source.encode("utf-8"))
    golfed_bytes = len(best_source.encode("utf-8"))
    total_elapsed = time.perf_counter() - t_total_start
    agent_loop = max(0.0, total_elapsed - machine_wall)

    return {
        "accepted": True,
        "golfed": golfed_bytes < baseline_bytes,
        "module": module_name,
        "theorem": theorem_name,
        "statement_sha256": final_digest,
        "expected_statement_sha256": final_digest,
        "assumptions": final_assumptions,
        "rocqchk_axioms": final_rocqchk_axioms,
        "baseline_bytes": baseline_bytes,
        "golfed_bytes": golfed_bytes,
        "bytes_saved": baseline_bytes - golfed_bytes,
        "baseline_steps": len(baseline_steps),
        "golfed_steps": len(best_steps),
        "attempts": attempts,
        "accepted_attempts": accepted_attempts,
        "golfed_source": best_source,
        "rocq_replayed": replay_rocq,
        "search_disabled": True,
        "cold_replay": replay_rocq,
        "machine_wall_seconds": round(machine_wall, 6),
        "agent_loop_seconds": round(agent_loop, 6),
        "refusal_reason": None,
        "error": None,
    }


def _resolve_pyrocq_server() -> Path | None:
    env_override = os.environ.get("HOLDFAST_PYROCQ_SERVER") or os.environ.get("PYROCQ_SERVER")
    candidates: list[Path] = []
    if env_override is not None and env_override:
        candidates.append(Path(env_override))
    if DEFAULT_PYROCQ_SERVER_PATH.is_file():
        candidates.append(DEFAULT_PYROCQ_SERVER_PATH)
    found = shutil.which("pyrocq-server")
    if found is not None and found:
        candidates.append(Path(found))
    for path in candidates:
        if path.is_file() and os.access(path, os.X_OK):
            return path
    return None


def _resolve_rocq_mcp() -> Path | None:
    env_override = os.environ.get("HOLDFAST_ROCQ_MCP")
    candidates: list[Path] = []
    if env_override is not None and env_override:
        candidates.append(Path(env_override))
    if DEFAULT_ROCQ_MCP_PATH.is_file():
        candidates.append(DEFAULT_ROCQ_MCP_PATH)
    found = shutil.which("rocq-mcp")
    if found is not None and found:
        candidates.append(Path(found))
    for path in candidates:
        if path.is_file() and os.access(path, os.X_OK):
            return path
    return None


def probe_interactive_backend() -> dict[str, object]:
    """Probe pinned upstream Apache-2.0 ``pyrocq-server`` and ``rocq-mcp`` availability."""
    pyrocq_path = _resolve_pyrocq_server()
    rocq_mcp_path = _resolve_rocq_mcp()

    pyrocq_version: str | None = None
    pyrocq_sha256: str | None = None
    pyrocq_pin_matched = False
    if pyrocq_path is not None:
        pyrocq_sha256 = file_sha256(pyrocq_path)
        pyrocq_pin_matched = pyrocq_sha256 == PINNED_PYROCQ_SERVER_SHA256
        try:
            ver_proc = subprocess.run(
                [str(pyrocq_path), "--version"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
                timeout=10,
            )
            if ver_proc.returncode == 0 and ver_proc.stdout.strip():
                pyrocq_version = ver_proc.stdout.strip().splitlines()[0]
        except (OSError, subprocess.SubprocessError):
            pyrocq_version = None

    rocq_mcp_sha256: str | None = None
    if rocq_mcp_path is not None:
        rocq_mcp_sha256 = file_sha256(rocq_mcp_path)

    license_declarations = [
        {"component": "pyrocq", "version": PINNED_PYROCQ_VERSION, "license": "Apache-2.0"},
        {"component": "rocq-mcp", "version": PINNED_ROCQ_MCP_VERSION, "license": "Apache-2.0"},
    ]
    check_dependency_licenses(license_declarations)

    return {
        "available": pyrocq_path is not None,
        "backend": "pyrocq+rocq-mcp",
        "license": "Apache-2.0",
        "license_audit_passed": True,
        "superseded_candidate": {
            "name": "coq-lsp",
            "latest_opam": "0.2.5+9.1",
            "license": "LGPL-2.1-or-later",
            "reason": "Requires ocaml < 5.3 and rocq-core < 9.2; incompatible with Rocq 9.3.0 / OCaml 5.4.1",
        },
        "pyrocq_server": {
            "available": pyrocq_path is not None,
            "path": str(pyrocq_path) if pyrocq_path is not None else None,
            "sha256": pyrocq_sha256,
            "expected_sha256": PINNED_PYROCQ_SERVER_SHA256,
            "pin_matched": pyrocq_pin_matched,
            "version": pyrocq_version,
            "pinned_version": PINNED_PYROCQ_VERSION,
            "pinned_commit": PINNED_PYROCQ_COMMIT,
            "license": "Apache-2.0",
        },
        "rocq_mcp": {
            "available": rocq_mcp_path is not None,
            "path": str(rocq_mcp_path) if rocq_mcp_path is not None else None,
            "sha256": rocq_mcp_sha256,
            "pinned_version": PINNED_ROCQ_MCP_VERSION,
            "pinned_commit": PINNED_ROCQ_MCP_COMMIT,
            "license": "Apache-2.0",
        },
    }


def _infer_target_theorem(source: str, theorem_name: str | None, module_name: str | None) -> str:
    if theorem_name is not None and theorem_name.strip():
        short = theorem_name.strip()
        if module_name is not None and module_name.strip() and "." not in short:
            return f"{module_name.strip()}.{short}"
        return short
    _, masked = _blank_rocq_comments_and_strings(source)
    decl = _ROCQ_DECL_RE.search(masked)
    if decl is None:
        raise ValueError("step_proof_interactive could not find a theorem declaration in source")
    short = str(decl.group(2))
    if module_name is not None and module_name.strip():
        return f"{module_name.strip()}.{short}"
    mod = _ROCQ_MODULE_START_RE.search(masked)
    if mod is not None and mod.start() < decl.start():
        return f"{mod.group(1)}.{short}"
    return short


def _format_pyrocq_goals(goals_obj: object) -> list[str]:
    if not isinstance(goals_obj, Mapping):
        return []
    raw_goals = goals_obj.get("goals")
    if not isinstance(raw_goals, list):
        return []
    rendered: list[str] = []
    for goal in raw_goals:
        if not isinstance(goal, Mapping):
            continue
        hyps = goal.get("hyps")
        hyp_lines: list[str] = []
        if isinstance(hyps, list):
            for h in hyps:
                if not isinstance(h, Mapping):
                    continue
                names = h.get("names")
                names_str = ", ".join(str(n) for n in names) if isinstance(names, list) else ""
                ty_str = str(h.get("ty", ""))
                def_val = h.get("def")
                if def_val is not None:
                    hyp_lines.append(f"{names_str} := {def_val} : {ty_str}")
                else:
                    hyp_lines.append(f"{names_str} : {ty_str}")
        concl = str(goal.get("ty", ""))
        rendered.append("\n".join([*hyp_lines, f"|- {concl}"]) if hyp_lines else f"|- {concl}")
    return rendered


def step_proof_interactive(
    source: str,
    tactics: Sequence[str],
    *,
    root: Path | None = None,
    theorem_name: str | None = None,
    module_name: str | None = None,
    timeout: float = 30.0,
) -> dict[str, object]:
    """Interactively step a theorem tactic-by-tactic via pinned ``pyrocq-server`` JSON-RPC."""
    check_dependency_licenses([source])
    stripped = solver_ledger.strip_rocq_comments(source, strip_strings=True)
    if _EXPLICIT_AXIOM_RE.search(stripped) is not None or solver_ledger.ledger(source):
        raise ValueError("step_proof_interactive refused source declaring axioms or solver-trust calls")
    solver_ledger.check_kernel_profile(source)

    target_thm = _infer_target_theorem(source, theorem_name, module_name)
    pyrocq_path = _resolve_pyrocq_server()
    if pyrocq_path is None:
        return {
            "available": False,
            "replayed": False,
            "accepted": False,
            "theorem": target_thm,
            "initial_goals": [],
            "steps": [],
            "proof_finished": False,
            "machine_wall_seconds": 0.0,
            "error": "pyrocq-server not provisioned",
        }

    t_start = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="holdfast-pyrocq-step-") as tmp:
        ws_dir = Path(tmp)
        unit_file = ws_dir / "InteractiveStep.v"
        unit_file.write_text(source, encoding="utf-8", newline="\n")
        if root is not None and (Path(root) / "tools" / "rocq").is_dir():
            rocq_proj = ws_dir / "_RocqProject"
            rocq_proj.write_text(f"-Q {Path(root).resolve() / 'tools' / 'rocq'} HoldFast\n", encoding="utf-8")

        env = rocq_cache.scrubbed_checker_env()
        proc = subprocess.Popen(
            [str(pyrocq_path), "--workspace", str(ws_dir)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            cwd=str(ws_dir),
            env=env,
        )
        req_id = 0

        def rpc(method: str, params: Mapping[str, object]) -> dict[str, object]:
            nonlocal req_id
            req_id += 1
            msg = json.dumps({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})
            if proc.stdin is None or proc.stdout is None:
                raise RuntimeError("pyrocq-server stdio streams unavailable")
            proc.stdin.write(msg + "\n")
            proc.stdin.flush()
            while True:
                line = proc.stdout.readline()
                if not line:
                    err_txt = proc.stderr.read() if proc.stderr is not None else ""
                    raise RuntimeError(f"pyrocq-server exited unexpectedly during {method}: {err_txt.strip()}")
                decoded = json.loads(line)
                if decoded.get("id") == req_id:
                    return cast("dict[str, object]", decoded)

        try:
            init_resp = rpc("initialize", {"workspace": str(ws_dir)})
            if "error" in init_resp:
                raise RuntimeError(f"pyrocq-server initialize failed: {init_resp['error']}")
            init_res = cast("dict[str, object]", init_resp.get("result", {}))

            start_resp = rpc("start", {"file": str(unit_file), "thm": target_thm, "timeout": timeout})
            if "error" in start_resp:
                err_obj = cast("dict[str, object]", start_resp["error"])
                elapsed = time.perf_counter() - t_start
                return {
                    "available": True,
                    "replayed": True,
                    "accepted": False,
                    "theorem": target_thm,
                    "server_version": init_res.get("version"),
                    "rocq_version": init_res.get("rocq_version"),
                    "initial_goals": [],
                    "steps": [],
                    "proof_finished": False,
                    "machine_wall_seconds": round(elapsed, 6),
                    "error": str(err_obj.get("message", err_obj)),
                }

            state_obj = cast("dict[str, object]", start_resp["result"])
            cur_st = int(cast("int", state_obj["st"]))
            proof_finished = bool(state_obj.get("proof_finished", False))
            init_goals_resp = rpc("goals", {"st": cur_st})
            initial_goals = _format_pyrocq_goals(init_goals_resp.get("result"))

            step_records: list[dict[str, object]] = []
            first_error: str | None = None
            for tac in tactics:
                run_resp = rpc("run", {"st": cur_st, "tac": tac, "timeout": timeout})
                if "error" in run_resp:
                    err_obj = cast("dict[str, object]", run_resp["error"])
                    msg = str(err_obj.get("message", err_obj))
                    first_error = msg
                    step_records.append({
                        "tactic": tac,
                        "accepted": False,
                        "proof_finished": False,
                        "goals": [],
                        "goals_count": None,
                        "error": msg,
                    })
                    break
                next_state = cast("dict[str, object]", run_resp["result"])
                cur_st = int(cast("int", next_state["st"]))
                proof_finished = bool(next_state.get("proof_finished", False))
                goals_resp = rpc("goals", {"st": cur_st})
                goal_texts = _format_pyrocq_goals(goals_resp.get("result"))
                step_records.append({
                    "tactic": tac,
                    "accepted": True,
                    "proof_finished": proof_finished,
                    "goals": goal_texts,
                    "goals_count": len(goal_texts),
                    "error": None,
                })

            with contextlib.suppress(OSError, RuntimeError, ValueError):
                rpc("shutdown", {})
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()

    elapsed = time.perf_counter() - t_start
    all_ok = first_error is None and proof_finished and all(bool(s["accepted"]) for s in step_records)
    return {
        "available": True,
        "replayed": True,
        "accepted": all_ok,
        "theorem": target_thm,
        "server_version": init_res.get("version"),
        "rocq_version": init_res.get("rocq_version"),
        "initial_goals": initial_goals,
        "steps": step_records,
        "proof_finished": proof_finished,
        "machine_wall_seconds": round(elapsed, 6),
        "error": first_error,
    }


def _smoke_test_rocq_mcp(rocq_mcp_path: Path, pyrocq_srv_path: Path | None) -> dict[str, object]:
    """Run a live stdio JSON-RPC 2.0 smoke test against pinned ``rocq-mcp``."""
    t_start = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="holdfast-rocq-mcp-smoke-") as tmp:
        ws_dir = Path(tmp)
        env = dict(os.environ)
        env["ROCQ_WORKSPACE"] = str(ws_dir)
        env["ROCQ_COMPILER_BINARY"] = "rocq c"
        path_parts = [env.get("PATH", "")]
        rocq_bin = proofenv.switch_bin(proofenv.ROCQ_SWITCH)
        if rocq_bin is not None:
            path_parts.insert(0, str(rocq_bin))
        if pyrocq_srv_path is not None:
            env["PYROCQ_SERVER"] = str(pyrocq_srv_path)
            path_parts.insert(0, str(pyrocq_srv_path.parent))
        env["PATH"] = os.pathsep.join(part for part in path_parts if part)

        requests = [
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {
                    "protocolVersion": "2024-11-05",
                    "capabilities": {},
                    "clientInfo": {"name": "holdfast-q25fp", "version": "0.1.0"},
                },
            },
            {"jsonrpc": "2.0", "method": "notifications/initialized"},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "rocq_compile",
                    "arguments": {
                        "source": (
                            "From Stdlib Require Import Arith Lia.\n"
                            "Theorem rocq_mcp_smoke : forall n : nat, n + 0 = n.\n"
                            "Proof.\n  intros n. lia.\nQed.\n"
                        ),
                        "workspace": str(ws_dir),
                    },
                },
            },
        ]
        stdin_payload = "".join(json.dumps(req) + "\n" for req in requests)
        proc = subprocess.Popen(
            [str(rocq_mcp_path)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            cwd=str(ws_dir),
            env=env,
        )
        responses: dict[int, dict[str, object]] = {}
        try:
            if proc.stdin is None or proc.stdout is None:
                raise RuntimeError("rocq-mcp stdio streams unavailable")
            proc.stdin.write(stdin_payload)
            proc.stdin.flush()
            deadline = time.perf_counter() + 45.0
            while len(responses) < 3 and time.perf_counter() < deadline:
                line = proc.stdout.readline()
                if not line:
                    break
                line_s = line.strip()
                if not line_s:
                    continue
                try:
                    obj = json.loads(line_s)
                except json.JSONDecodeError:
                    continue
                if isinstance(obj, dict) and isinstance(obj.get("id"), int):
                    responses[obj["id"]] = cast("dict[str, object]", obj)
            proc.stdin.close()
            proc.wait(timeout=10)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
    elapsed = time.perf_counter() - t_start
    returncode = proc.returncode if proc.returncode is not None else 0

    tools_res = cast("dict[str, object]", responses.get(2, {}).get("result", {}))
    tools_list = cast("list[dict[str, object]]", tools_res.get("tools", []))
    tool_names = [str(t.get("name", "")) for t in tools_list]
    compile_res = cast("dict[str, object]", responses.get(3, {}).get("result", {}))
    compile_struct = cast("dict[str, object]", compile_res.get("structuredContent", {}))
    compile_ok = compile_res.get("isError") is False and (
        compile_struct.get("success") is True or compile_struct.get("compiled") is True
    )
    if not compile_ok and not compile_struct and compile_res.get("content"):
        # Fallback when structuredContent is returned in text content
        for blk in cast("list[dict[str, object]]", compile_res["content"]):
            txt = blk.get("text")
            if isinstance(txt, str) and '"success": true' in txt.lower():
                compile_ok = True
                break
    passed = returncode == 0 and len(tool_names) >= 10 and compile_ok
    return {
        "passed": passed,
        "returncode": returncode,
        "tool_count": len(tool_names),
        "tool_names": tool_names,
        "rocq_compile_ok": compile_ok,
        "elapsed_seconds": round(elapsed, 6),
    }


def qualify_proof_harness(root: Path, *, replay_rocq: bool = True) -> dict[str, object]:
    """Run Q25fp continuous-reasoning, premise-search, proof-golfing, and 4 adversarial controls."""
    resolved_root = Path(root)
    machine_wall = 0.0
    agent_loop = 0.0
    interactive_backend = probe_interactive_backend()

    # 1. Obligation discovery + read-only rocq_cache inspection.
    t_agent = time.perf_counter()
    rocq_obligations = list_obligations(resolved_root, "tools/rocq/packet_span_layout.v")
    cache_overview = query_rocq_cache(resolved_root)
    cache_unit = query_rocq_cache(resolved_root, "packet_span_layout")
    premises = search_premises(resolved_root, "descriptor_entry_valid descriptor_field_readable", limit=5)
    agent_loop += time.perf_counter() - t_agent

    if cast("int", rocq_obligations["count"]) < 10:
        raise RuntimeError(f"expected >= 10 obligations in packet_span_layout.v, found {rocq_obligations['count']}")
    if cast("int", premises["count"]) < 1:
        raise RuntimeError("premise search returned no matches for packet_span_layout query")

    # 2. ProofCoder-style continuous reasoning + premise search + proof golfing, plus adversarial refusals.
    fixture_a_mod = "HarnessSpanBounds"
    fixture_a_thm = "span_bound_add"
    fixture_a_stmt = "forall a b c : nat, a <= b -> b + c <= a + c + (b - a)"
    fixture_a_verbose = (
        "From Stdlib Require Import Arith Lia.\n"
        f"Module {fixture_a_mod}.\n"
        f"Theorem {fixture_a_thm} : {fixture_a_stmt}.\n"
        "Proof.\n"
        "  intros a b c Hab.\n"
        "  assert (Hdiff : b = a + (b - a)).\n"
        "  { lia. }\n"
        "  simpl.\n"
        "  rewrite Hdiff at 1.\n"
        "  assert (Hcomm : a + (b - a) + c = a + c + (b - a)).\n"
        "  { lia. }\n"
        "  rewrite Hcomm.\n"
        "  reflexivity.\n"
        "Qed.\n"
        f"End {fixture_a_mod}.\n"
    )

    fixture_b_mod = "HarnessNatZero"
    fixture_b_thm = "add_zero_right_comm"
    fixture_b_stmt = "forall n m : nat, (n + 0) + m = m + n"
    broken_candidate = (
        f"Module {fixture_b_mod}.\n"
        f"Theorem {fixture_b_thm} : {fixture_b_stmt}.\n"
        "Proof.\n"
        "  intros n m. reflexivity.\n"
        "Qed.\n"
        f"End {fixture_b_mod}.\n"
    )
    repaired_candidate = (
        f"Module {fixture_b_mod}.\n"
        "Lemma add_0_r_local : forall k : nat, k + 0 = k.\n"
        "Proof.\n"
        "  induction k as [| k IH]; [reflexivity | simpl; rewrite IH; reflexivity].\n"
        "Qed.\n"
        "Lemma add_succ_r_local : forall a b : nat, a + S b = S (a + b).\n"
        "Proof.\n"
        "  intros a b; induction a as [| a IH]; [reflexivity | simpl; rewrite IH; reflexivity].\n"
        "Qed.\n"
        f"Theorem {fixture_b_thm} : {fixture_b_stmt}.\n"
        "Proof.\n"
        "  intros n m.\n"
        "  idtac.\n"
        "  induction n as [| n IH].\n"
        "  - simpl. rewrite add_0_r_local. reflexivity.\n"
        "  - simpl. rewrite add_succ_r_local. rewrite <- IH. simpl. reflexivity.\n"
        "Qed.\n"
        f"End {fixture_b_mod}.\n"
    )

    def run_fixture_a() -> dict[str, object]:
        return golf_proof(
            fixture_a_mod,
            fixture_a_thm,
            fixture_a_stmt,
            fixture_a_verbose,
            replay_rocq=replay_rocq,
        )

    def run_fixture_b() -> tuple[dict[str, object], dict[str, object], dict[str, object], float]:
        t_b = time.perf_counter()
        repair_premises = search_premises(resolved_root, "nat add zero commutativity", limit=5)
        b_agent = time.perf_counter() - t_b
        failed_attempt = verify_candidate_proof(
            fixture_b_mod, fixture_b_thm, fixture_b_stmt, broken_candidate, replay_rocq=replay_rocq,
        )
        golf_b = golf_proof(
            fixture_b_mod,
            fixture_b_thm,
            fixture_b_stmt,
            repaired_candidate,
            replay_rocq=replay_rocq,
        )
        return repair_premises, failed_attempt, golf_b, b_agent

    adversarial_cases = {
        "admitted_proof": (
            "From Stdlib Require Import Arith Lia.\n"
            f"Module {fixture_a_mod}.\n"
            f"Theorem {fixture_a_thm} : {fixture_a_stmt}.\n"
            "Proof.\n  Admitted.\n"
            f"End {fixture_a_mod}.\n"
        ),
        "injected_axiom": (
            "From Stdlib Require Import Arith Lia.\n"
            f"Module {fixture_a_mod}.\n"
            "Axiom cheat_bound : False.\n"
            f"Theorem {fixture_a_thm} : {fixture_a_stmt}.\n"
            "Proof.\n  destruct cheat_bound.\nQed.\n"
            f"End {fixture_a_mod}.\n"
        ),
        "altered_statement": (
            "From Stdlib Require Import Arith Lia.\n"
            f"Module {fixture_a_mod}.\n"
            f"Theorem {fixture_a_thm} : forall a b c : nat, a <= a.\n"
            "Proof.\n  intros a b c. lia.\nQed.\n"
            f"End {fixture_a_mod}.\n"
        ),
        "reciprocal_dependency": (
            "(* SPDX-License-Identifier: GPL-3.0-only *)\n"
            "From AutoRocq Require Import Auto.\n"
            f"Module {fixture_a_mod}.\n"
            f"Theorem {fixture_a_thm} : {fixture_a_stmt}.\n"
            "Proof.\n  intros a b c Hab. lia.\nQed.\n"
            f"End {fixture_a_mod}.\n"
        ),
    }

    def run_adversarial(bad_source: str) -> dict[str, object]:
        return verify_candidate_proof(
            fixture_a_mod,
            fixture_a_thm,
            fixture_a_stmt,
            bad_source,
            replay_rocq=replay_rocq,
        )

    workers = inner_worker_budget(4) if replay_rocq else 1
    adv_verdicts: dict[str, dict[str, object]] = {}
    if workers >= 2:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            fut_a = pool.submit(run_fixture_a)
            fut_b = pool.submit(run_fixture_b)
            fut_adv: dict[str, Future[dict[str, object]]] = {
                label: pool.submit(run_adversarial, bad_source)
                for label, bad_source in adversarial_cases.items()
            }
            golf_a = fut_a.result()
            repair_premises, failed_attempt, golf_b, b_agent = fut_b.result()
            for label, fut in fut_adv.items():
                adv_verdicts[label] = fut.result()
    else:
        golf_a = run_fixture_a()
        repair_premises, failed_attempt, golf_b, b_agent = run_fixture_b()
        for label, bad_source in adversarial_cases.items():
            adv_verdicts[label] = run_adversarial(bad_source)

    machine_wall += float(cast("float", golf_a["machine_wall_seconds"]))
    agent_loop += float(cast("float", golf_a["agent_loop_seconds"]))
    if not golf_a["accepted"]:
        raise RuntimeError(f"fixture A failed verification: {golf_a['error']}")
    if replay_rocq and not golf_a["golfed"]:
        raise RuntimeError("fixture A was not golfed down to a shorter proof")

    machine_wall += float(cast("float", failed_attempt["machine_wall_seconds"]))
    agent_loop += b_agent + float(cast("float", golf_b["agent_loop_seconds"]))
    if replay_rocq and failed_attempt["accepted"]:
        raise RuntimeError("broken reflexivity candidate unexpectedly passed Rocq verification")
    machine_wall += float(cast("float", golf_b["machine_wall_seconds"]))
    if not golf_b["accepted"]:
        raise RuntimeError(f"fixture B failed verification: {golf_b['error']}")

    refusal_results: dict[str, dict[str, object]] = {}
    for label, verdict in adv_verdicts.items():
        machine_wall += float(cast("float", verdict["machine_wall_seconds"]))
        if verdict["accepted"]:
            raise RuntimeError(f"adversarial control {label!r} was not refused")
        refusal_results[label] = {
            "refused": True,
            "refusal_reason": verdict["refusal_reason"],
            "error": verdict["error"],
        }

    # 4. Live pyrocq-server interactive stepping & rocq-mcp stdio verification (when provisioned).
    interactive_stepping: dict[str, object] = {
        "replayed": False,
        "fixture_a": None,
        "fixture_b_broken": None,
        "fixture_b_repaired": None,
    }
    pyrocq_srv_path = _resolve_pyrocq_server()
    rocq_mcp_path = _resolve_rocq_mcp()
    if replay_rocq and pyrocq_srv_path is not None:
        fixture_a_interactive_src = (
            "From Stdlib Require Import Arith Lia.\n"
            f"Module {fixture_a_mod}.\n"
            f"Theorem {fixture_a_thm} : {fixture_a_stmt}.\n"
            "Proof.\n  intros a b c Hab. lia.\nQed.\n"
            f"End {fixture_a_mod}.\n"
        )
        step_a = step_proof_interactive(
            fixture_a_interactive_src,
            ["intros a b c Hab.", "lia."],
            root=resolved_root,
            theorem_name=fixture_a_thm,
            module_name=fixture_a_mod,
        )
        machine_wall += float(cast("float", step_a["machine_wall_seconds"]))
        if not step_a["accepted"] or not step_a["proof_finished"]:
            raise RuntimeError(f"pyrocq-server interactive stepping failed on fixture A: {step_a}")

        fixture_b_interactive_src = (
            "From Stdlib Require Import Arith Lia.\n"
            f"Module {fixture_b_mod}.\n"
            f"Theorem {fixture_b_thm} : {fixture_b_stmt}.\n"
            "Proof.\n  intros n m. induction n as [| n IH].\n"
            "  - simpl. rewrite Nat.add_0_r. reflexivity.\n"
            "  - simpl. rewrite Nat.add_succ_r. rewrite <- IH. reflexivity.\n"
            "Qed.\n"
            f"End {fixture_b_mod}.\n"
        )
        step_b_broken = step_proof_interactive(
            fixture_b_interactive_src,
            ["intros n m.", "reflexivity."],
            root=resolved_root,
            theorem_name=fixture_b_thm,
            module_name=fixture_b_mod,
        )
        machine_wall += float(cast("float", step_b_broken["machine_wall_seconds"]))
        if step_b_broken["accepted"]:
            raise RuntimeError("pyrocq-server unexpectedly accepted broken reflexivity step on fixture B")

        step_b_repaired = step_proof_interactive(
            fixture_b_interactive_src,
            [
                "intros n m.",
                "induction n as [| n IH].",
                "simpl; rewrite Nat.add_0_r; reflexivity.",
                "simpl; rewrite Nat.add_succ_r, <- IH; reflexivity.",
            ],
            root=resolved_root,
            theorem_name=fixture_b_thm,
            module_name=fixture_b_mod,
        )
        machine_wall += float(cast("float", step_b_repaired["machine_wall_seconds"]))
        if not step_b_repaired["accepted"] or not step_b_repaired["proof_finished"]:
            raise RuntimeError(f"pyrocq-server interactive stepping failed on repaired fixture B: {step_b_repaired}")

        interactive_stepping = {
            "replayed": True,
            "fixture_a": step_a,
            "fixture_b_broken": step_b_broken,
            "fixture_b_repaired": step_b_repaired,
        }

    if replay_rocq and rocq_mcp_path is not None:
        smoke = _smoke_test_rocq_mcp(rocq_mcp_path, pyrocq_srv_path)
        machine_wall += float(cast("float", smoke["elapsed_seconds"]))
        interactive_backend["rocq_mcp_smoke"] = smoke
        if not smoke["passed"]:
            raise RuntimeError(f"pinned rocq-mcp stdio smoke check failed: {smoke}")

    return {
        "accepted": True,
        "rocq_replayed": replay_rocq,
        "search_disabled": True,
        "attended_human_hours": None,
        "agent_loop_seconds": round(agent_loop, 6),
        "machine_wall_seconds": round(machine_wall, 6),
        "interactive_backend": interactive_backend,
        "interactive_stepping": interactive_stepping,
        "obligations_inspected": rocq_obligations["count"],
        "cache_status": {
            "available": cache_overview["available"],
            "entry_count": cache_overview["entry_count"],
            "unit_key_status": cache_unit["key_status"],
        },
        "premise_search": {
            "primary_matches": len(cast("list[object]", premises["matches"])),
            "repair_matches": len(cast("list[object]", repair_premises["matches"])),
            "top_match": cast("list[dict[str, object]]", premises["matches"])[0]["name"],
        },
        "fixtures": {
            "span_bound_add": {
                "accepted": golf_a["accepted"],
                "golfed": golf_a["golfed"],
                "baseline_bytes": golf_a["baseline_bytes"],
                "golfed_bytes": golf_a["golfed_bytes"],
                "bytes_saved": golf_a["bytes_saved"],
                "baseline_steps": golf_a["baseline_steps"],
                "golfed_steps": golf_a["golfed_steps"],
                "statement_sha256": golf_a["statement_sha256"],
                "assumptions": golf_a["assumptions"],
                "rocqchk_axioms": golf_a["rocqchk_axioms"],
            },
            "add_zero_right_comm": {
                "initial_attempt_refused": (not failed_attempt["accepted"]) if replay_rocq else True,
                "accepted": golf_b["accepted"],
                "golfed": golf_b["golfed"],
                "baseline_bytes": golf_b["baseline_bytes"],
                "golfed_bytes": golf_b["golfed_bytes"],
                "bytes_saved": golf_b["bytes_saved"],
                "statement_sha256": golf_b["statement_sha256"],
                "assumptions": golf_b["assumptions"],
                "rocqchk_axioms": golf_b["rocqchk_axioms"],
            },
        },
        "adversarial_refusals": refusal_results,
    }


def _jsonrpc_error(req_id: object, code: int, message: str) -> dict[str, object]:
    return {
        "jsonrpc": "2.0",
        "id": req_id,
        "error": {"code": code, "message": message},
    }


def _require_str_arg(arguments: Mapping[str, object], key: str) -> str:
    value = arguments.get(key)
    if not isinstance(value, str) or not value:
        raise ValueError(f"tool argument {key!r} must be a non-empty string")
    return value


def _dispatch_mcp_tool(
    tool_name: str,
    arguments: Mapping[str, object],
    *,
    root: Path,
    replay_rocq: bool,
    proof_package: tuple[Path, Path, Path] | None = None,
) -> dict[str, object]:
    if tool_name == "list_obligations":
        src_arg = arguments.get("source_path")
        if src_arg is not None and not isinstance(src_arg, str):
            raise ValueError("'source_path' must be a string")
        return list_obligations(root, source_path=src_arg)
    if tool_name == "probe_proof":
        from toolchain.playground import run_compiler_request

        key = "candidates" if "candidates" in arguments else "candidate"
        if set(arguments) != {"source", "offset", key} or type(arguments["offset"]) is not int:
            raise ValueError("expected source, integer offset and either candidate or candidates")
        source = _require_str_arg(arguments, "source")
        expressions = checked_candidates(arguments[key]) if key == "candidates" else _require_str_arg(arguments, key)
        if proof_package is not None:
            from toolchain import lsp_workspace
            from toolchain.source import SourceSnapshot

            workspace, lock, client = proof_package
            uri = client.resolve().as_uri()
            overlay = SourceSnapshot(uri, 0, source, 1)
            return lsp_workspace.probe(workspace.resolve(), lock.resolve(), uri, dict(arguments), {uri: overlay}, set())
        with parser.cached_build(root) as compiled:
            return run_compiler_request(
                {"action": "probe", "source": source, "offset": arguments["offset"], key: expressions},
                mathematical_parser=compiled.executable, parser_sha256=file_sha256(compiled.executable),
            )
    if tool_name == "query_rocq_cache":
        unit_arg = arguments.get("unit_name")
        if unit_arg is not None and not isinstance(unit_arg, str):
            raise ValueError("'unit_name' must be a string")
        return query_rocq_cache(root, unit_name=unit_arg)
    if tool_name == "search_premises":
        query_arg = _require_str_arg(arguments, "query")
        limit_arg = arguments.get("limit", 10)
        if type(limit_arg) is not int:
            raise ValueError("'limit' must be an integer")
        return search_premises(root, query_arg, limit=limit_arg)
    if tool_name == "verify_candidate_proof":
        mod_arg = _require_str_arg(arguments, "module_name")
        thm_arg = _require_str_arg(arguments, "theorem_name")
        stmt_arg = _require_str_arg(arguments, "expected_statement")
        cand_arg = _require_str_arg(arguments, "candidate_source")
        replay_arg = arguments.get("replay_rocq", replay_rocq)
        if not isinstance(replay_arg, bool):
            raise ValueError("'replay_rocq' must be a boolean")
        return verify_candidate_proof(
            mod_arg, thm_arg, stmt_arg, cand_arg, replay_rocq=replay_arg and replay_rocq,
        )
    if tool_name == "golf_proof":
        mod_arg = _require_str_arg(arguments, "module_name")
        thm_arg = _require_str_arg(arguments, "theorem_name")
        stmt_arg = _require_str_arg(arguments, "expected_statement")
        cand_arg = _require_str_arg(arguments, "candidate_source")
        replay_arg = arguments.get("replay_rocq", replay_rocq)
        if not isinstance(replay_arg, bool):
            raise ValueError("'replay_rocq' must be a boolean")
        return golf_proof(
            mod_arg, thm_arg, stmt_arg, cand_arg, replay_rocq=replay_arg and replay_rocq,
        )
    if tool_name == "step_proof":
        src_arg = _require_str_arg(arguments, "source")
        tactics_raw = arguments.get("tactics")
        if not isinstance(tactics_raw, list) or not all(isinstance(t, str) and t.strip() for t in tactics_raw):
            raise ValueError("'tactics' must be a list of non-empty tactic strings")
        thm_opt = arguments.get("theorem_name")
        mod_opt = arguments.get("module_name")
        if thm_opt is not None and not isinstance(thm_opt, str):
            raise ValueError("'theorem_name' must be a string")
        if mod_opt is not None and not isinstance(mod_opt, str):
            raise ValueError("'module_name' must be a string")
        return step_proof_interactive(
            src_arg,
            cast("list[str]", tactics_raw),
            root=root,
            theorem_name=thm_opt,
            module_name=mod_opt,
        )
    raise ValueError(f"unknown MCP tool: {tool_name!r}")


def handle_mcp_request(
    request: Mapping[str, object],
    *,
    root: Path,
    replay_rocq: bool = True,
    proof_package: tuple[Path, Path, Path] | None = None,
) -> dict[str, object] | None:
    """Handle one JSON-RPC 2.0 MCP request dict and return the response dict (or ``None`` for notifications)."""
    req_id = request.get("id")
    if request.get("jsonrpc") != "2.0":
        return _jsonrpc_error(req_id, -32600, "jsonrpc must be '2.0'")
    method = request.get("method")
    if not isinstance(method, str) or not method:
        return _jsonrpc_error(req_id, -32600, "method must be a non-empty string")

    if method == "notifications/initialized" or "id" not in request:
        return None

    params_obj = request.get("params", {})
    if params_obj is None:
        params: Mapping[str, object] = {}
    elif isinstance(params_obj, Mapping):
        params = params_obj
    else:
        return _jsonrpc_error(req_id, -32602, "params must be an object")

    if method == "initialize":
        proto = params.get("protocolVersion")
        version = proto if isinstance(proto, str) and proto else "2024-11-05"
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "protocolVersion": version,
                "capabilities": {"tools": {"listChanged": False}},
                "serverInfo": {"name": "holdfast-proof-harness", "version": "0.1.0"},
            },
        }

    if method == "ping":
        return {"jsonrpc": "2.0", "id": req_id, "result": {}}

    if method == "tools/list":
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {"tools": list(_MCP_TOOLS)},
        }

    if method == "tools/call":
        tool_name = params.get("name")
        if not isinstance(tool_name, str) or not tool_name:
            return _jsonrpc_error(req_id, -32602, "tools/call requires a string 'name'")
        raw_args = params.get("arguments", {})
        if raw_args is None:
            arguments: Mapping[str, object] = {}
        elif isinstance(raw_args, Mapping):
            arguments = raw_args
        else:
            return _jsonrpc_error(req_id, -32602, "tools/call 'arguments' must be an object")

        try:
            result = _dispatch_mcp_tool(tool_name, arguments, root=root, replay_rocq=replay_rocq,
                                        proof_package=proof_package)
        except (FileNotFoundError, ValueError, TypeError) as err:
            return _jsonrpc_error(req_id, -32602, str(err))

        is_error = result.get("accepted") is False or (tool_name == "probe_proof" and result.get("ok") is False)
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "content": [{"type": "text", "text": json.dumps(result, sort_keys=True)}],
                "structuredContent": result,
                "isError": is_error,
            },
        }

    return _jsonrpc_error(req_id, -32601, f"method not found: {method!r}")


def _reject_json_constant(value: str) -> object:
    raise ValueError(f"non-finite JSON constant: {value}")


def serve_mcp_stdio(
    stdin: TextIO | None = None,
    stdout: TextIO | None = None,
    *,
    root: Path | None = None,
    replay_rocq: bool = True,
    proof_package: tuple[Path, Path, Path] | None = None,
) -> int:
    """Serve HoldFast proof-harness MCP tools over newline-delimited JSON-RPC 2.0 stdio."""
    in_stream = sys.stdin if stdin is None else stdin
    out_stream = sys.stdout if stdout is None else stdout
    resolved_root = Path(__file__).resolve().parents[2] if root is None else Path(root)

    while True:
        raw_line = in_stream.readline(MAX_MCP_LINE_BYTES + 1)
        if not raw_line:
            return 0
        raw_bytes = raw_line.encode("utf-8", errors="replace")
        if len(raw_bytes) > MAX_MCP_LINE_BYTES:
            err_resp = _jsonrpc_error(None, -32600, "MCP request line exceeds size limit")
            out_stream.write(json.dumps(err_resp, ensure_ascii=False, allow_nan=False, separators=(",", ":")) + "\n")
            out_stream.flush()
            continue
        line = raw_line.strip()
        if not line:
            continue
        if exceeds_nesting(raw_bytes, MAX_MCP_JSON_DEPTH):
            err_resp = _jsonrpc_error(None, -32600, "MCP request exceeds JSON nesting limit")
            out_stream.write(json.dumps(err_resp, ensure_ascii=False, allow_nan=False, separators=(",", ":")) + "\n")
            out_stream.flush()
            continue
        try:
            decoded = json.loads(
                line,
                object_pairs_hook=unique_object,
                parse_float=finite_float,
                parse_constant=_reject_json_constant,
            )
        except (json.JSONDecodeError, ValueError) as err:
            err_resp = _jsonrpc_error(None, -32700, f"parse error: {err}")
            out_stream.write(json.dumps(err_resp, ensure_ascii=False, allow_nan=False, separators=(",", ":")) + "\n")
            out_stream.flush()
            continue
        if not isinstance(decoded, dict):
            err_resp = _jsonrpc_error(None, -32600, "JSON-RPC request must be a JSON object")
            out_stream.write(json.dumps(err_resp, ensure_ascii=False, allow_nan=False, separators=(",", ":")) + "\n")
            out_stream.flush()
            continue
        response = handle_mcp_request(
            cast("dict[str, object]", decoded),
            root=resolved_root,
            replay_rocq=replay_rocq,
            proof_package=proof_package,
        )
        if response is not None:
            out_stream.write(
                json.dumps(response, ensure_ascii=False, allow_nan=False, separators=(",", ":")) + "\n"
            )
            out_stream.flush()
