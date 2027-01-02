# SPDX-License-Identifier: Apache-2.0
"""Repository hygiene, licensing, source-reference, and plan-summary checks."""

import ast
import configparser
import contextlib
import io
import json
import posixpath
import re
import subprocess
import tokenize
from collections import deque
from collections.abc import Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path, PurePosixPath
from typing import cast

import gitfanout_bootstrap
import toolchain as holdfast
from toolchain import (
    authoring,
    cheriasm_pin,
    corpus,
    estimates,
    hashing,
    highlight,
    highlight_qualification,
    javascript,
    licensing,
    markdown,
    markguard_pin,
    parser,
    scalar_codegen,
    solver_ledger,
)
from toolchain.ast import DiagnosticRule
from toolchain.cli import typecheck
from toolchain.jsonutil import unique_object
from toolchain.report import Reporter

_LINK_RE = re.compile(r"(?<!!)\[([^\]\n]+)\]\(([^)\s]+)\)")
_PYTHON_COMMENT_LINK_RE = re.compile(r"#[^#\n]*\]\(")
_SOURCE_REF_SUFFIXES = (
    ".py",
    ".hf",
    ".ml",
    ".mli",
    ".mll",
    ".mly",
    ".c",
    ".h",
    ".scm",
    ".v",
    ".mjs",
    ".mts",
    ".js",
    ".css",
    ".yml",
    ".yaml",
)
_FORMATTED_EXAMPLES = (parser.FUNCTIONS_EXAMPLE, parser.CONSTANTS_EXAMPLE)

_MOJIBAKE_TOKENS = (
    "\u00e2\u20ac\u201d",
    "\u00e2\u20ac\u201c",
    "\u00e2\u20ac\u2122",
    "\u00e2\u20ac\u0153",
    "\u00c3\u00a9",
    "\u00c3\u00a8",
    "\u00c3\u00a2",
    "\u00c2\u00a7",
    "\u00c2\u00b7",
)
_FORBIDDEN_CHARS = r"\x00-\x09\x0b-\x1f\x7f\u200b-\u200f\u202a-\u202e\u2060\u2066-\u2069\ufeff\ufffd"
_FORBIDDEN_CHAR_RE = re.compile(f"[{_FORBIDDEN_CHARS}]")
# One scan can rule out both forbidden characters and every start of a mojibake sequence.
_MOJIBAKE_STARTS = re.escape("".join(token[0] for token in _MOJIBAKE_TOKENS))
_GLYPH_CANDIDATE_RE = re.compile(f"[{_FORBIDDEN_CHARS}{_MOJIBAKE_STARTS}]")

_HTML_ID_RE = re.compile(r'\bid="([^"]+)"')
_HTML_TAB_RE = re.compile(r'\bdata-tab="([^"]+)"')
_HTML_LOAD_EXAMPLE_RE = re.compile(r'\bdata-load-example="([^"]+)"')
_HTML_EXPAND_TARGET_RE = re.compile(r'\bdata-expand-target="([^"]+)"')
_HTML_ARIA_CONTROLS_RE = re.compile(r'\baria-controls="([^"]+)"')
_HTML_EXAMPLES_SELECT_RE = re.compile(r'<select[^>]*\bid="examples"[^>]*>(.*?)</select>', re.DOTALL)
_HTML_OPTION_VALUE_RE = re.compile(r'<option[^>]*\bvalue="([^"]+)"')
_JS_DOLLAR_ID_RE = re.compile(r'\$\(\s*"([A-Za-z0-9_-]+)"\s*\)')
_JS_SELECT_TAB_RE = re.compile(r'\bselectTab\(\s*"([A-Za-z0-9_-]+)"\s*\)')


def editorconfig_findings(
    root: Path,
    tracked: Sequence[str],
    *,
    raw_cache: Mapping[str, bytes] | None = None,
    text_cache: Mapping[str, str] | None = None,
) -> list[str]:
    """Enforce .editorconfig UTF-8, LF, single final newline, trailing-space, and tab rules."""
    cfg_path = root / ".editorconfig"
    if not cfg_path.is_file():
        return [".editorconfig is missing from the repository root"]
    parser = configparser.ConfigParser()
    try:
        parser.read_string("[__root__]\n" + cfg_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, configparser.Error) as err:
        return [f".editorconfig could not be parsed: {err}"]
    if "*" not in parser or parser["*"].get("end_of_line") != "lf":
        return [".editorconfig must declare [*] with end_of_line = lf"]
    findings: list[str] = []
    for rel in tracked:
        try:
            raw = raw_cache[rel] if raw_cache is not None and rel in raw_cache else (root / rel).read_bytes()
        except OSError as err:
            findings.append(f"{rel}: cannot read bytes: {err}")
            continue
        if rel in licensing.BINARY_ASSETS:
            continue
        if raw.startswith(b"\xef\xbb\xbf"):
            findings.append(f"{rel}:1: UTF-8 BOM is not permitted")
        if b"\r" in raw:
            findings.append(f"{rel}: CR byte is not permitted (end_of_line = lf)")
        if not raw.endswith(b"\n"):
            findings.append(f"{rel}: missing final newline")
        elif raw.endswith(b"\n\n"):
            findings.append(f"{rel}: multiple trailing newlines at end of file")
        try:
            text = (
                text_cache[rel]
                if text_cache is not None and rel in text_cache
                else raw.decode("utf-8")
            )
        except UnicodeDecodeError as err:
            findings.append(f"{rel}: invalid UTF-8 ({err})")
            continue
        for lineno, line in enumerate(text.splitlines(), 1):
            if line.endswith((" ", "\t")):
                findings.append(f"{rel}:{lineno}: trailing whitespace is not permitted")
            if line.startswith("\t"):
                findings.append(f"{rel}:{lineno}: leading tab indentation is not permitted")
    return findings


def glyph_findings(
    root: Path,
    tracked: Sequence[str],
    *,
    text_cache: Mapping[str, str] | None = None,
) -> list[str]:
    """Refuse bidi/zero-width formatting characters, control characters, tabs, and mojibake."""
    findings: list[str] = []
    for rel in tracked:
        if rel in licensing.BINARY_ASSETS:
            continue
        try:
            text = text_cache[rel] if text_cache is not None and rel in text_cache else (root / rel).read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as err:
            findings.append(f"{rel}: cannot read UTF-8 text: {err}")
            continue
        if _GLYPH_CANDIDATE_RE.search(text) is None:
            continue
        for lineno, line in enumerate(text.splitlines(), 1):
            findings.extend(
                f"{rel}:{lineno}:{match.start() + 1}: forbidden control or formatting character U+{ord(match[0]):04X}"
                for match in _FORBIDDEN_CHAR_RE.finditer(line)
            )
            findings.extend(
                f"{rel}:{lineno}: suspected UTF-8/CP1252 mojibake {token!r}"
                for token in _MOJIBAKE_TOKENS
                if token in line
            )
    return findings


type _Docstrings = list[tuple[int, str]]


def _docstrings(tree: ast.Module) -> _Docstrings:
    """Collect document text and locations without retaining the syntax tree."""
    chunks: _Docstrings = []
    pending = deque[ast.AST]([tree])
    while pending:
        node = pending.popleft()
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            doc = ast.get_docstring(node, clean=False)
            if doc is not None and "](" in doc:
                chunks.append((node.body[0].lineno, doc))
        # Only suites can contain declarations. Follow their statement lists in AST order.
        for field, children in ast.iter_fields(node):
            if field in {"body", "orelse", "handlers", "finalbody", "cases"}:
                pending.extend(children)
    return chunks


def _comment_and_docstring_chunks(
    rel: str, text: str, docstrings: Mapping[str, _Docstrings] | None = None,
) -> list[tuple[int, str]]:
    chunks: list[tuple[int, str]] = []
    if rel.endswith(".py"):
        try:
            shared = docstrings.get(text) if docstrings is not None else None
            chunks.extend(shared if shared is not None else _docstrings(ast.parse(text, filename=rel)))
            # Every comment link has a # before its ]( on the same physical line.
            if _PYTHON_COMMENT_LINK_RE.search(text):
                chunks.extend(
                    (tok.start[0], tok.string)
                    for tok in tokenize.generate_tokens(io.StringIO(text).readline)
                    if tok.type == tokenize.COMMENT
                )
        except (SyntaxError, tokenize.TokenError) as err:
            chunks.append((1, f"[invalid-python](__syntax_error__:{err})"))
        return chunks
    if rel.endswith((".yml", ".yaml")):
        return [
            (lineno, line)
            for lineno, line in enumerate(text.splitlines(), 1)
            if line.lstrip().startswith("#")
        ]
    return [
        (lineno, line)
        for lineno, line in enumerate(text.splitlines(), 1)
        if any(marker in line for marker in ("//", "/*", "(*"))
    ]


def source_ref_findings(
    root: Path,
    loaded: corpus.Corpus,
    *,
    text_cache: Mapping[str, str] | None = None,
    docstrings: Mapping[str, _Docstrings] | None = None,
) -> list[str]:
    """Verify relative Markdown links and #fragments in source comments and docstrings."""
    findings: list[str] = []
    indexed = loaded.indexed
    directories = {
        parent.as_posix()
        for path in indexed
        for parent in PurePosixPath(path).parents
        if parent.as_posix() != "."
    }
    for rel in loaded.tracked:
        if not rel.endswith(_SOURCE_REF_SUFFIXES):
            continue
        try:
            text = text_cache[rel] if text_cache is not None and rel in text_cache else (root / rel).read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as err:
            findings.append(f"{rel}: cannot read source file: {err}")
            continue
        if "](" not in text:
            continue
        parent_rel = posixpath.dirname(rel)
        for lineno, chunk in _comment_and_docstring_chunks(rel, text, docstrings):
            for match in _LINK_RE.finditer(chunk):
                url = match.group(2)
                if (
                    url.startswith(("http://", "https://", "mailto:", "#"))
                    or "<" in url
                    or "{" in url
                ):
                    continue
                path_part, sep, fragment = url.partition("#")
                if not path_part:
                    continue
                if path_part.startswith("/") or (len(path_part) >= 2 and path_part[1] == ":" and path_part[0].isalpha()):
                    findings.append(f"{rel}:{lineno}: link {url!r} escapes repository root")
                    continue
                target_rel = posixpath.normpath(
                    posixpath.join(parent_rel, path_part) if parent_rel else path_part
                )
                if target_rel == ".." or target_rel.startswith("../"):
                    findings.append(f"{rel}:{lineno}: link {url!r} escapes repository root")
                    continue
                if target_rel not in indexed and target_rel not in directories:
                    findings.append(
                        f"{rel}:{lineno}: relative link {url!r} resolves to untracked path {target_rel!r}"
                    )
                    continue
                if sep and target_rel.endswith(".md"):
                    doc = loaded.get(target_rel)
                    if doc is not None and fragment not in doc.targets:
                        findings.append(
                            f"{rel}:{lineno}: link {url!r} fragment #{fragment} not found in {target_rel}"
                        )
    return findings


def holdfast_example_findings(
    root: Path,
    tracked: Sequence[str],
    *,
    raw_cache: Mapping[str, bytes] | None = None,
) -> list[str]:
    """Check tracked pure HoldFast example files for translation and canonical layout."""
    findings: list[str] = []
    for rel in tracked:
        if rel not in parser.PURE_EXAMPLES:
            continue
        try:
            raw = raw_cache[rel] if raw_cache is not None and rel in raw_cache else (root / rel).read_bytes()
        except OSError as err:
            findings.append(f"{rel}: cannot read HoldFast example: {err}")
            continue
        try:
            checked = holdfast.check_source(raw)
        except holdfast.HoldFastError as err:
            findings.append(f"{rel}: pure HoldFast example failed translation: {err.message}")
            continue
        if rel in _FORMATTED_EXAMPLES:
            try:
                formatted = authoring.format_checked(checked).source
            except holdfast.HoldFastError as err:
                findings.append(f"{rel}: pure HoldFast example failed formatting: {err.message}")
                continue
            if formatted != raw:
                findings.append(f"{rel}: pure HoldFast example is not in canonical format_source layout")
    return findings


def _example_values(name: str, example: corpus.HoldFastFence) -> list[str]:
    """Check [expected results](../../docs/tooling/authoring-tools.md#checked-examples-in-markdown) in this module."""
    findings = []
    count = 0
    for line, text in enumerate(example.source.split("\n"), example.line + 1):
        marker = re.match(r"[ \t]*//[ \t]*expect\b", text)
        if not marker:
            continue
        location = f"{name}:{line}"
        count += 1
        if count > 8:
            findings.append(f"{location}: at most eight expected results per example")
            break
        query, _, expected = text[marker.end():].rpartition("=>")
        parts = query.split(maxsplit=1)
        expected = expected.strip()
        if (len(parts) != 2 or parts[0] not in {"Nat", "bool"}
                or not re.fullmatch(r"0|[1-9][0-9]*" if parts[0] == "Nat" else "true|false", expected)
                or len(expected) > holdfast.MAX_LITERAL_DIGITS):
            findings.append(f"{location}: expected // expect TYPE EXPRESSION => VALUE with a Nat or bool result")
            continue
        value_type = parts[0]
        expression = parts[1].rstrip()
        try:
            result = holdfast.evaluate(example.source.encode(), expression, value_type)
        except holdfast.HoldFastError as error:
            findings.append(f"{location}: expected {value_type} result, got {error.kind}: {error.message}")
        else:
            actual = str(result.value).lower()
            if actual != expected:
                findings.append(f"{location}: expected {expression} to return {expected}, got {actual}")
    return findings


def holdfast_documentation_findings(documents: Sequence[corpus.Document]) -> list[str]:
    """Run the pure checker on complete source examples marked in Markdown."""
    findings = []
    for document in documents:
        for example in document.holdfast_examples:
            location = f"{document.name}:{example.line}"
            marker = example.info.split()
            rule = None
            if marker == ["holdfast-check"]:
                expected = None
            elif len(marker) in (2, 3) and marker[0] == "holdfast-reject" and marker[1] in ("syntax", "name", "type"):
                expected = marker[1]
                if len(marker) == 3:
                    if marker[2] not in DiagnosticRule:
                        findings.append(f"{location}: unknown diagnostic rule {marker[2]!r}")
                        continue
                    rule = DiagnosticRule(marker[2])
            else:
                findings.append(f"{location}: expected holdfast-check or holdfast-reject CATEGORY")
                continue
            try:
                holdfast.translate(example.source.encode("utf-8"))
            except holdfast.HoldFastError as error:
                if error.kind != expected:
                    findings.append(f"{location}: expected {expected or 'acceptance'}, got {error.kind} "
                                    f"at example line {error.line}: {error.message}")
                elif rule is not None and error.rule != rule:
                    findings.append(f"{location}: expected {rule}, got {error.rule or 'no rule'} "
                                    f"at example line {error.line}: {error.message}")
            else:
                if expected is not None:
                    findings.append(f"{location}: expected {expected}, but the example checked")
                else:
                    findings.extend(_example_values(document.name, example))
    return findings


# Read only the exported data literals. Oxlint owns JavaScript syntax and scope.
_PLAYGROUND_DATA = re.compile(
    r'(?P<string>"(?:[^"\\]|\\.)*")|(?P<template>`[^`]*`)'
    r"|(?P<key>[A-Za-z_][A-Za-z_0-9]*)(?=\s*:)"
    r"|(?P<skip>Object\.freeze\((?=[{\[])|(?<=[}\]])\)|,(?=\s*[}\]]))"
    r"|(?P<end>;)|[\s{}\[\]:,0-9-]"
)


def _playground_table(script: str, name: str) -> dict[str, object]:
    """Normalize identifier keys, trailing commas and plain templates into unique-key JSON."""
    starts = list(re.finditer(rf"(?m)^export const {name}\s*=\s*", script))
    if len(starts) != 1:
        raise ValueError(f"expected one exported {name} definition")
    cursor = starts[0].end()
    parts: list[str] = []
    while token := _PLAYGROUND_DATA.match(script, cursor):
        cursor = token.end()
        if token.lastgroup == "end":
            data = json.loads("".join(parts), object_pairs_hook=unique_object)
            if not isinstance(data, dict) or not data or "__proto__" in data:
                raise ValueError(f"expected a non-empty {name} object with ordinary keys")
            return cast("dict[str, object]", data)
        if token.lastgroup == "skip":
            continue
        if token.lastgroup == "template":
            if "${" in token[0] or "\\" in token[0]:
                raise ValueError(f"{name} templates must contain literal text without escapes")
            parts.append(json.dumps(token[0][1:-1]))
        elif token.lastgroup == "key":
            parts.append(json.dumps(token[0]))
        else:
            parts.append(token[0])
    raise ValueError(f"expected literal data in {name} at line {script.count('\n', 0, cursor) + 1}")


def _playground_sources(script: str) -> dict[str, bytes]:
    sources: dict[str, bytes] = {}
    for key, example in _playground_table(script, "EXAMPLES").items():
        source = example.get("source") if isinstance(example, dict) else None
        if not isinstance(source, str) or not source.strip():
            raise ValueError(f"EXAMPLES.{key} requires a nonempty source string")
        sources[key] = source.encode("utf-8")
    return sources


def _playground_keywords(root: Path, script: str) -> list[str]:
    grammar = _playground_table(script, "HOLDFAST_GRAMMAR")
    words: dict[str, set[str]] = {}
    seen: set[str] = set()
    for field in ("keywords", "typeKeywords", "constants", "retiredKeywords"):
        entries = grammar.get(field)
        if not isinstance(entries, list) or not all(isinstance(word, str) for word in entries):
            raise ValueError(f"{field} must be an array of strings")
        for word in entries:
            if word in seen:
                raise ValueError(f"{field} repeats {word!r} in HOLDFAST_GRAMMAR")
            seen.add(word)
        words[field] = set(entries)
    lexer = highlight.lexer_vocabulary(root)
    findings = []
    for word, token in lexer.active.items():
        if token in {"NAT", "BOOL", "FN", "FNMUT", "FNONCE"}:
            field = "typeKeywords"
        elif token in {"TRUE", "FALSE"}:
            field = "constants"
        else:
            field = "keywords"
        if word not in words[field]:
            findings.append(f"HOLDFAST_GRAMMAR.{field} omitted lexer keyword {word!r}")
    if words["retiredKeywords"] != lexer.retired:
        findings.append("HOLDFAST_GRAMMAR.retiredKeywords drifted from the lexer")
    return findings


def _playground_asset_findings(root: Path, loaded: corpus.Corpus, *, native_examples: bool) -> list[str]:
    indexed = loaded.indexed
    findings: list[str] = [
        f"{rel}: duplicate playground asset; docs/ is the single canonical asset directory"
        for rel in sorted(indexed)
        if rel.startswith("tools/toolchain/playground/")
    ]

    app_rel = "docs/app.mjs"
    html_rel = "docs/index.html"
    if app_rel not in indexed or html_rel not in indexed:
        return findings
    try:
        app_text = (root / app_rel).read_text(encoding="utf-8")
        html_text = (root / html_rel).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as err:
        findings.append(f"{app_rel}: cannot read playground assets: {err}")
        return findings

    html_ids = set(_HTML_ID_RE.findall(html_text))
    html_tabs = set(_HTML_TAB_RE.findall(html_text))
    findings.extend(
        f"{app_rel}: DOM lookup $({dom_id!r}) has no matching id in {html_rel}"
        for dom_id in sorted(set(_JS_DOLLAR_ID_RE.findall(app_text)) - html_ids)
    )
    findings.extend(
        f"{html_rel}: [data-tab={tab!r}] has no matching id='{tab}-panel'"
        for tab in sorted(html_tabs)
        if f"{tab}-panel" not in html_ids
    )
    findings.extend(
        f"{app_rel}: selectTab({tab!r}) has no matching [data-tab={tab!r}] in {html_rel}"
        for tab in sorted(set(_JS_SELECT_TAB_RE.findall(app_text)) - html_tabs)
    )
    findings.extend(
        f"{html_rel}: data-expand-target={target!r} has no matching id in {html_rel}"
        for target in sorted(set(_HTML_EXPAND_TARGET_RE.findall(html_text)) - html_ids)
    )
    findings.extend(
        f"{html_rel}: aria-controls={target!r} has no matching id in {html_rel}"
        for target in sorted(set(_HTML_ARIA_CONTROLS_RE.findall(html_text)) - html_ids)
    )

    if highlight.LEXER in indexed:
        try:
            grammar_path = "docs/compiler/grammar.mjs"
            grammar = (root / grammar_path).read_text(encoding="utf-8") if grammar_path in indexed else app_text
            findings.extend(f"{app_rel}: {issue}" for issue in _playground_keywords(root, grammar))
        except (OSError, ValueError, RecursionError) as err:
            findings.append(f"{app_rel}: cannot verify HOLDFAST_GRAMMAR against {highlight.LEXER}: {err}")

    try:
        examples = _playground_sources(app_text)
    except (ValueError, RecursionError) as err:
        findings.append(f"{app_rel}: invalid EXAMPLES catalog: {err}")
        return findings
    example_keys = examples.keys()
    findings.extend(
        f"{html_rel}: data-load-example={key!r} is not defined in {app_rel} EXAMPLES"
        for key in sorted(set(_HTML_LOAD_EXAMPLE_RE.findall(html_text)) - example_keys)
    )
    select_match = _HTML_EXAMPLES_SELECT_RE.search(html_text)
    if select_match is None:
        findings.append(f"{html_rel}: missing #examples <select> element")
    else:
        options = _HTML_OPTION_VALUE_RE.findall(select_match.group(1))
        option_keys = set(options)
        if len(option_keys) != len(options):
            findings.append(f"{html_rel}: duplicate #examples option value")
        findings.extend(
            f"{html_rel}: #examples option value={key!r} is not defined in {app_rel} EXAMPLES"
            for key in sorted(option_keys - example_keys)
        )
        findings.extend(
            f"{html_rel}: EXAMPLES.{key} has no #examples option"
            for key in sorted(example_keys - option_keys)
        )

    if native_examples:
        for key, raw_bytes in examples.items():
            try:
                checked = holdfast.check_source(raw_bytes)
            except holdfast.HoldFastError:
                continue
            try:
                if authoring.format_checked(checked).source != raw_bytes:
                    findings.append(f"{app_rel}: EXAMPLES.{key} is not canonically formatted")
            except holdfast.HoldFastError as err:
                findings.append(f"{app_rel}: EXAMPLES.{key} failed canonical formatting: {err}")

    return findings


def javascript_findings(
    root: Path,
    loaded: corpus.Corpus,
    *,
    native_examples: bool = True,
) -> list[str]:
    """Check JavaScript syntax, scope, and the playground asset contracts."""
    paths = [rel for rel in loaded.tracked if rel.endswith((".mjs", ".js"))]
    findings = javascript.lint_findings(root, paths)
    if "tools/toolchain/scalar.py" in loaded.indexed:
        try:
            if scalar_codegen.OUTPUT not in loaded.indexed or not scalar_codegen.prepare(root, check=True):
                findings.append(f"{scalar_codegen.OUTPUT}: stale or missing. Run python tools/run.py prepare scalar")
        except (OSError, ValueError) as error:
            findings.append(f"{scalar_codegen.OUTPUT}: {error}")
    findings.extend(_playground_asset_findings(root, loaded, native_examples=native_examples))
    return findings


def rocq_kernel_profile_findings(
    root: Path,
    loaded: corpus.Corpus,
    *,
    text_cache: Mapping[str, str] | None = None,
) -> list[str]:
    """Verify locked Rocq TCB, critical-bug register, and tracked ``tools/rocq/*.v`` files."""
    findings: list[str] = []
    lock_rel = "tools/opam/rocq.lock"
    if lock_rel not in loaded.indexed:
        findings.append(f"{lock_rel}: missing from repository index")
    else:
        try:
            lock_text = (
                text_cache[lock_rel]
                if text_cache is not None and lock_rel in text_cache
                else (root / lock_rel).read_text(encoding="utf-8")
            )
        except (OSError, UnicodeDecodeError) as err:
            findings.append(f"{lock_rel}: cannot read lockfile: {err}")
        else:
            findings.extend(solver_ledger.verify_critical_bug_register(lock_text))

    for rel in loaded.tracked:
        if not rel.startswith("tools/rocq/") or not rel.endswith(".v"):
            continue
        try:
            text = (
                text_cache[rel]
                if text_cache is not None and rel in text_cache
                else (root / rel).read_text(encoding="utf-8")
            )
        except (OSError, UnicodeDecodeError) as err:
            findings.append(f"{rel}: cannot read Rocq support source: {err}")
            continue
        try:
            entries = solver_ledger.ledger(text)
        except ValueError as err:
            findings.append(f"{rel}: {err}")
            continue
        if entries:
            findings.append(f"{rel}: tracked Rocq support library must not declare solver-trust axioms")
    return findings


def _read_optional_bytes(path: Path) -> bytes | None:
    try:
        return path.read_bytes()
    except OSError:
        return None


def _load_tracked_caches(root: Path, loaded: corpus.Corpus,
                         modules: typecheck.Sources | None = None) -> tuple[dict[str, bytes], dict[str, str]]:
    # Both readers preserve newlines, so UTF-8 encoding recovers the bytes checked for whitespace.
    text_cache = {doc.name: doc.raw for doc in loaded.docs}
    if modules is not None:
        text_cache.update((typecheck.TOOLS + path, text) for path, text in modules.items() if isinstance(text, str))
    raw_cache = {path: text.encode("utf-8") for path, text in text_cache.items()}
    unread = (rel for rel in loaded.tracked if rel not in raw_cache)
    files = hashing.probe_many(unread, lambda rel: _read_optional_bytes(root / rel))
    for rel, raw in files.items():
        if raw is None:
            continue
        raw_cache[rel] = raw
        with contextlib.suppress(UnicodeDecodeError):
            text_cache[rel] = raw.decode("utf-8")
    return raw_cache, text_cache


def markguard_findings(root: Path, indexed: frozenset[str]) -> list[str]:
    """Require the external MarkGuard pin and exclude legacy snapshots from the index."""
    if markguard_pin.MANIFEST not in indexed:
        return [f"{markguard_pin.MANIFEST} must be tracked"]
    if any(path.startswith("tools/markguard/") or path == "tools/markguard-pin.json" for path in indexed):
        return ["remove the legacy MarkGuard snapshot and keep only the external pin"]
    try:
        markguard_pin.prepare(root)
    except (OSError, ValueError) as error:
        return [str(error)]
    return []


def gitfanout_findings(root: Path, indexed: frozenset[str]) -> list[str]:
    """Only the verified dependency pin and its loader belong in the index."""
    required = {"tools/gitfanout-pin.json", "tools/gitfanout_bootstrap.py"}
    vendored = {path for path in indexed if path.startswith("tools/gitfanout/")}
    if missing := required - indexed:
        return [f"missing tracked GitFanout input: {path}" for path in sorted(missing)]
    if vendored:
        return ["keep GitFanout sources out of the index: " + ", ".join(sorted(vendored))]
    try:
        gitfanout_bootstrap.prepare(root)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        return [str(error)]
    return []


def cheriasm_findings(root: Path, indexed: frozenset[str]) -> list[str]:
    """Verify the offline assembler package and require only its pin in the index."""
    manifest = "tools/cheriasm-pin.json"
    if manifest not in indexed:
        return [f"{manifest} must be tracked"]
    if any(path.startswith("tools/cheriasm/") for path in indexed):
        return ["keep CheriAsm sources out of the index"]
    try:
        cheriasm_pin.verify(root / "tools")
    except (OSError, ValueError) as error:
        return [str(error)]
    return []


def run(root: Path, *, loaded: corpus.Corpus | RuntimeError | None = None, native_examples: bool = True,
        docstrings: Mapping[str, _Docstrings] | None = None, modules: typecheck.Sources | None = None) -> Reporter:
    """Run all repository hygiene, licensing, source-reference, and plan-summary checks."""
    reporter = Reporter()
    reporter.line("=== check ===" if native_examples else "=== check (portable) ===")
    try:
        if isinstance(loaded, RuntimeError):
            raise loaded
        if loaded is None:
            loaded = corpus.load(root)
    except (OSError, ValueError, RuntimeError) as err:
        reporter.report("corpus", "load error(s):", [f"cannot load repository corpus: {err}"])
        return reporter
    plan = loaded.get("PLAN.md")
    completion_log = loaded.get(estimates.COMPLETION_LOG)
    missing = [
        f"{path} is missing"
        for path, doc in (("PLAN.md", plan), (estimates.COMPLETION_LOG, completion_log))
        if doc is None
    ]
    has_editor_syntax = "tools/editor/tree-sitter/grammar.js" in loaded.tracked
    reporter.report(
        "markguard", "MarkGuard pin finding(s):", markguard_findings(root, loaded.indexed),
        "the external MarkGuard package matches its tracked pin",
    )
    with ThreadPoolExecutor(max_workers=4) as pool:
        # Start independent checks, including external tools, while reading the files.
        js_future = pool.submit(javascript_findings, root, loaded, native_examples=native_examples)
        docs_future = (
            pool.submit(holdfast_documentation_findings, loaded.docs)
            if native_examples
            else None
        )
        licensing_future = pool.submit(licensing.findings, root, loaded)
        syntax_future = (
            pool.submit(highlight_qualification.check_generated, root)
            if has_editor_syntax
            else None
        )
        raw_cache, text_cache = _load_tracked_caches(root, loaded, modules)
        marks_future = pool.submit(licensing.marks_findings, root, loaded, text_cache=text_cache)
        editorconfig_future = pool.submit(
            editorconfig_findings,
            root,
            loaded.tracked,
            raw_cache=raw_cache,
            text_cache=text_cache,
        )
        glyphs_future = pool.submit(glyph_findings, root, loaded.tracked, text_cache=text_cache)
        source_refs_future = pool.submit(source_ref_findings, root, loaded, text_cache=text_cache,
                                         docstrings=docstrings)
        examples_future = (
            pool.submit(holdfast_example_findings, root, loaded.tracked, raw_cache=raw_cache)
            if native_examples
            else None
        )
        rocq_future = pool.submit(
            rocq_kernel_profile_findings,
            root,
            loaded,
            text_cache=text_cache,
        )
        estimate_findings = (
            estimates.findings(plan.raw, completion_log.raw)
            if plan is not None and completion_log is not None
            else missing
        )
        reporter.report(
            "estimates",
            "plan-summary finding(s):",
            estimate_findings,
            "the plan summary matches open and completed calibration",
        )
        reporter.report(
            "gitfanout", "GitFanout pin finding(s):", gitfanout_findings(root, loaded.indexed),
            "GitFanout matches its tracked revision and file digests",
        )
        reporter.report(
            "cheriasm", "CheriAsm pin finding(s):", cheriasm_findings(root, loaded.indexed),
            "the CheriAsm package matches its tracked source pin",
        )
        reporter.report(
            "licensing",
            "license policy finding(s):",
            licensing_future.result(),
            "tracked files have the required path assignments, license texts, and SVG MIT notice",
        )
        reporter.report(
            "marks",
            "SPDX file-header finding(s):",
            marks_future.result(),
            "every markable tracked file opens with its canonical SPDX-License-Identifier header",
        )
        reporter.report(
            "editorconfig",
            "EditorConfig finding(s):",
            editorconfig_future.result(),
            f"all {len(loaded.tracked)} tracked file(s) obey .editorconfig encoding, newline, and whitespace rules",
        )
        reporter.report(
            "glyphs",
            "Unicode hygiene finding(s):",
            glyphs_future.result(),
            "no tracked file contains forbidden bidi, control, tab, or mojibake characters",
        )
        reporter.report(
            "source-refs",
            "source-comment link finding(s):",
            source_refs_future.result(),
            "every relative link and #fragment in source comments and docstrings resolves",
        )
        if examples_future is not None and docs_future is not None:
            reporter.report(
                "holdfast-examples",
                "HoldFast example finding(s):",
                examples_future.result(),
                "all tracked pure HoldFast example files translate and hold to their canonical layout",
            )
            reporter.report(
                "holdfast-documentation",
                "HoldFast documentation example finding(s):",
                docs_future.result(),
                "all marked HoldFast examples check or reach the documented refusal",
            )
        reporter.report(
            "javascript",
            "JavaScript and playground asset finding(s):",
            js_future.result(),
            "all tracked JavaScript modules and playground DOM/asset bindings resolve cleanly",
        )
        if syntax_future is not None:
            reporter.report(
                "editor-syntax",
                "generated editor-asset finding(s):",
                syntax_future.result(),
                "secondary syntax grammars and queries match the canonical Menhir owner",
            )
        reporter.report(
            "rocq-kernel-profile",
            "Rocq kernel-profile finding(s):",
            rocq_future.result(),
            "locked Rocq TCB, critical-bug register, and tracked tools/rocq/*.v stay inside the minimal CIC profile",
        )
    return reporter


def run_gate(root: Path, *, native_examples: bool = True) -> Reporter:
    """Run check, markdown, and typecheck in one unified static gate."""
    docstrings: dict[str, _Docstrings] = {}

    def collect(text: str, tree: ast.Module) -> None:
        # Share completed results by exact source text. A miss still parses independently.
        if "](" in text:
            docstrings[text] = _docstrings(tree)

    with ThreadPoolExecutor(max_workers=3) as pool:
        modules = None
        try:
            listing = corpus.checkout(root)
        except (OSError, ValueError, RuntimeError) as error:
            # Leave typecheck free to obtain its own narrower listing on a checkout failure.
            loaded: corpus.Corpus | RuntimeError = RuntimeError(str(error))
            type_future = pool.submit(typecheck.run, root)
        else:
            documents = pool.submit(corpus.load, root, listing=listing)
            modules = typecheck.module_sources(root, listing)
            type_future = pool.submit(typecheck.run, root, sources=modules, on_parse=collect)
            try:
                loaded = documents.result()
            except (OSError, ValueError, RuntimeError) as error:
                loaded = RuntimeError(str(error))
        check_future = pool.submit(run, root, loaded=loaded, native_examples=native_examples,
                                   docstrings=docstrings, modules=modules)
        markdown_future = pool.submit(markdown.run, root, loaded=loaded)
        reporter = check_future.result()
        reporter.extend(markdown_future.result())
        reporter.extend(type_future.result())
    return reporter
