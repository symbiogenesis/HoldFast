# SPDX-License-Identifier: Apache-2.0
"""Repository hygiene, licensing, source-reference, and plan-summary checks."""

import ast
import configparser
import contextlib
import io
import posixpath
import re
import subprocess
import tokenize
from collections import deque
from collections.abc import Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path, PurePosixPath

import gitfanout_bootstrap
import toolchain as holdfast
from cheriasm import pin as cheriasm_pin
from toolchain import (
    authoring,
    corpus,
    estimates,
    hashing,
    highlight_qualification,
    javascript,
    licensing,
    markdown,
    markguard_pin,
    solver_ledger,
)
from toolchain.cli import typecheck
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
_PURE_EXAMPLES = frozenset({
    "examples/pure.hf",
    "examples/constants.hf",
    "examples/expressions.hf",
})
_FORMATTED_EXAMPLES = frozenset({
    "examples/pure.hf",
    "examples/constants.hf",
})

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

_JS_REGEX_PREV_PUNC = frozenset({
    "(", ",", "=", ":", "[", "!", "&", "|", "?", "{", "}", ";", "${",
    "+", "-", "*", "/", "%", "~", "^", "<", ">", "<=", ">=", "==", "!=",
    "===", "!==", "&&", "||", "??", "=>", "...", "+=", "-=", "*=", "/=",
    "%=", "&&=", "||=", "??=",
})

_JS_REGEX_PREV_KW = frozenset({
    "return", "throw", "case", "in", "of", "typeof", "void", "delete",
    "new", "instanceof", "yield", "await", "else", "do",
})

_JS_MULTI_OP_RE = re.compile("|".join(map(re.escape, (
    "===", "!==", ">>>", "<<=", ">>=", "&&=", "||=", "??=", "...",
    "<=", ">=", "==", "!=", "&&", "||", "??", "=>", "++", "--",
    "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<", ">>", "?.",
))))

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
        if rel not in _PURE_EXAMPLES:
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


def holdfast_documentation_findings(documents: Sequence[corpus.Document]) -> list[str]:
    """Run the pure checker on complete source examples marked in Markdown."""
    findings = []
    for document in documents:
        for example in document.holdfast_examples:
            location = f"{document.name}:{example.line}"
            marker = example.info.split()
            if marker == ["holdfast-check"]:
                expected = None
            elif len(marker) == 2 and marker[0] == "holdfast-reject" and marker[1] in ("syntax", "name", "type"):
                expected = marker[1]
            else:
                findings.append(f"{location}: expected holdfast-check or holdfast-reject CATEGORY")
                continue
            try:
                holdfast.translate(example.source.encode("utf-8"))
            except holdfast.HoldFastError as error:
                if error.kind != expected:
                    findings.append(f"{location}: expected {expected or 'acceptance'}, got {error.kind} "
                                    f"at example line {error.line}: {error.message}")
            else:
                if expected is not None:
                    findings.append(f"{location}: expected {expected}, but the example checked")
    return findings


def _tokenize_js(relative_path: str, source: str) -> tuple[list[tuple[str, str, int, int]], list[str]]:
    tokens: list[tuple[str, str, int, int]] = []
    findings: list[str] = []
    delimiters: list[tuple[str, int, int, bool]] = []
    length = len(source)
    offset = 0
    line = 1
    column = 1

    def scan_template(cursor: int, template_line: int, template_column: int) -> tuple[int, int, int]:
        segment_line, segment_column = template_line, template_column
        while cursor < length:
            current = source[cursor]
            if current == "\\":
                if cursor + 1 < length and source[cursor + 1] == "\n":
                    template_line += 1
                    template_column = 1
                else:
                    template_column += 2
                cursor += 2
                continue
            if current == "`":
                tokens.append(("tpl", "``", segment_line, segment_column))
                return cursor + 1, template_line, template_column + 1
            if current == "$" and cursor + 1 < length and source[cursor + 1] == "{":
                tokens.append(("tpl", "``", segment_line, segment_column))
                tokens.append(("punc", "${", template_line, template_column))
                delimiters.append(("}", template_line, template_column, True))
                return cursor + 2, template_line, template_column + 2
            if current == "\n":
                template_line += 1
                template_column = 1
            else:
                template_column += 1
            cursor += 1
        findings.append(f"{relative_path}:{segment_line}:{segment_column}: unterminated template literal")
        return cursor, template_line, template_column

    while offset < length:
        character = source[offset]
        if character == "\n":
            line += 1
            column = 1
            offset += 1
            continue
        if character in " \t\r":
            column += 1
            offset += 1
            continue
        if character == "/" and offset + 1 < length and source[offset + 1] == "/":
            while offset < length and source[offset] != "\n":
                offset += 1
            continue
        if character == "/" and offset + 1 < length and source[offset + 1] == "*":
            start_line, start_column = line, column
            offset += 2
            column += 2
            closed = False
            while offset < length:
                if source[offset] == "*" and offset + 1 < length and source[offset + 1] == "/":
                    offset += 2
                    column += 2
                    closed = True
                    break
                if source[offset] == "\n":
                    line += 1
                    column = 1
                else:
                    column += 1
                offset += 1
            if not closed:
                findings.append(f"{relative_path}:{start_line}:{start_column}: unterminated block comment")
            continue
        if character in ('"', "'"):
            quote = character
            start_line, start_column = line, column
            offset += 1
            column += 1
            string_parts: list[str] = []
            closed = False
            while offset < length:
                current = source[offset]
                if current == "\\":
                    if offset + 1 < length:
                        string_parts.append(source[offset : offset + 2])
                    offset += 2
                    column += 2
                    continue
                if current == quote:
                    offset += 1
                    column += 1
                    closed = True
                    break
                if current == "\n":
                    break
                string_parts.append(current)
                offset += 1
                column += 1
            if not closed:
                findings.append(f"{relative_path}:{start_line}:{start_column}: unterminated string literal")
            tokens.append(("str", "".join(string_parts), start_line, start_column))
            continue
        if character == "`":
            offset, line, column = scan_template(offset + 1, line, column + 1)
            continue
        if character == "/":
            previous = tokens[-1] if tokens else None
            is_regex = (
                previous is None
                or (previous[0] == "punc" and previous[1] in _JS_REGEX_PREV_PUNC)
                or (previous[0] == "id" and previous[1] in _JS_REGEX_PREV_KW)
            )
            if is_regex and not (
                offset + 1 < length and source[offset + 1] == "=" and previous is not None and previous[0] in {"id", "num"}
            ):
                start_line, start_column = line, column
                offset += 1
                column += 1
                in_character_class = False
                closed = False
                while offset < length:
                    current = source[offset]
                    if current == "\\":
                        offset += 2
                        column += 2
                        continue
                    if current == "[":
                        in_character_class = True
                    elif current == "]":
                        in_character_class = False
                    elif current == "/" and not in_character_class:
                        offset += 1
                        column += 1
                        while offset < length and source[offset].isalpha():
                            offset += 1
                            column += 1
                        closed = True
                        break
                    elif current == "\n":
                        break
                    offset += 1
                    column += 1
                if not closed:
                    findings.append(f"{relative_path}:{start_line}:{start_column}: unterminated regular expression literal")
                tokens.append(("rx", "//", start_line, start_column))
                continue
        if character.isalpha() or character in "_$":
            start_line, start_column = line, column
            start = offset
            offset += 1
            column += 1
            while offset < length and (source[offset].isalnum() or source[offset] in "_$"):
                offset += 1
                column += 1
            tokens.append(("id", source[start:offset], start_line, start_column))
            continue
        if character.isdigit():
            start_line, start_column = line, column
            start = offset
            offset += 1
            column += 1
            while offset < length and (source[offset].isalnum() or source[offset] in "_."):
                offset += 1
                column += 1
            tokens.append(("num", source[start:offset], start_line, start_column))
            continue
        if operator := _JS_MULTI_OP_RE.match(source, offset):
            tokens.append(("punc", operator.group(), line, column))
            column += operator.end() - offset
            offset = operator.end()
            continue
        if character in "({[":
            close = {"(": ")", "{": "}", "[": "]"}[character]
            delimiters.append((close, line, column, False))
            tokens.append(("punc", character, line, column))
            offset += 1
            column += 1
            continue
        if character in ")}]":
            if not delimiters or delimiters[-1][0] != character:
                findings.append(f"{relative_path}:{line}:{column}: unmatched delimiter {character!r}")
                tokens.append(("punc", character, line, column))
                offset += 1
                column += 1
                continue
            _, _, _, in_template = delimiters.pop()
            tokens.append(("punc", character, line, column))
            offset += 1
            column += 1
            if in_template:
                offset, line, column = scan_template(offset, line, column)
            continue
        tokens.append(("punc", character, line, column))
        offset += 1
        column += 1

    findings.extend(
        f"{relative_path}:{delimiter_line}:{delimiter_column}: unclosed delimiter expecting {expected!r}"
        for expected, delimiter_line, delimiter_column, _ in delimiters
    )
    return tokens, findings


def _extract_js_object_keys(
    tokens: Sequence[tuple[str, str, int, int]],
    const_name: str,
) -> set[str] | None:
    token_count = len(tokens)
    for index in range(token_count - 2):
        if (
            tokens[index][0] == "id"
            and tokens[index][1] == const_name
            and tokens[index + 1][0] == "punc"
            and tokens[index + 1][1] == "="
            and tokens[index + 2][0] == "punc"
            and tokens[index + 2][1] == "{"
        ):
            keys: set[str] = set()
            depth = 1
            cursor = index + 3
            while cursor < token_count and depth > 0:
                kind, text, _, _ = tokens[cursor]
                if kind == "punc" and text in {"{", "(", "[", "${"}:
                    depth += 1
                elif kind == "punc" and text in {"}", ")", "]"}:
                    depth -= 1
                elif (
                    depth == 1
                    and kind == "id"
                    and cursor + 1 < token_count
                    and tokens[cursor + 1][0] == "punc"
                    and tokens[cursor + 1][1] == ":"
                    and tokens[cursor - 1][0] == "punc"
                    and tokens[cursor - 1][1] in {"{", ","}
                ):
                    keys.add(text)
                cursor += 1
            return keys
    return None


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

    app_tokens, _ = _tokenize_js(app_rel, app_text)
    example_keys = _extract_js_object_keys(app_tokens, "EXAMPLES")
    if example_keys is None:
        findings.append(f"{app_rel}: missing EXAMPLES catalog definition")
        return findings
    findings.extend(
        f"{html_rel}: data-load-example={key!r} is not defined in {app_rel} EXAMPLES"
        for key in sorted(set(_HTML_LOAD_EXAMPLE_RE.findall(html_text)) - example_keys)
    )
    select_match = _HTML_EXAMPLES_SELECT_RE.search(html_text)
    if select_match is None:
        findings.append(f"{html_rel}: missing #examples <select> element")
    else:
        option_keys = set(_HTML_OPTION_VALUE_RE.findall(select_match.group(1)))
        findings.extend(
            f"{html_rel}: #examples option value={key!r} is not defined in {app_rel} EXAMPLES"
            for key in sorted(option_keys - example_keys)
        )

    if native_examples and "export const EXAMPLES = {" in app_text and "\nconst UTF8_ENCODER" in app_text:
        examples_block = app_text.split("export const EXAMPLES = {", 1)[1].split("\nconst UTF8_ENCODER", 1)[0]
        for key, raw_source in re.findall(
            r"^\s{2}([A-Za-z_][A-Za-z0-9_]*):\s*\{.*?source:\s*`([^`]*)`",
            examples_block,
            re.MULTILINE | re.DOTALL,
        ):
            raw_bytes = raw_source.encode("utf-8")
            try:
                checked = holdfast.check_source(raw_bytes)
            except holdfast.HoldFastError:
                continue
            try:
                if authoring.format_checked(checked).source != raw_bytes:
                    findings.append(f"{app_rel}: EXAMPLES.{key} is not canonically formatted")
            except holdfast.HoldFastError as err:
                findings.append(f"{app_rel}: EXAMPLES.{key} failed canonical formatting: {err}")

    lexer_rel = "tools/toolchain/parser/lexer.mll"
    if lexer_rel in indexed and "export const HOLDFAST_GRAMMAR = Object.freeze({" in app_text:
        try:
            lexer_source = (root / lexer_rel).read_text(encoding="utf-8")
            ident_table = lexer_source.split("let identifier state lexbuf =", 1)[1].split("let digit_run", 1)[0]
            lexer_active: set[str] = set()
            lexer_retired: set[str] = set()
            for word, action in re.findall(r'\|\s*"([A-Za-z0-9_]+)"\s*->\s*([^|\n]+)', ident_table):
                if action.strip().startswith("refuse "):
                    lexer_retired.add(word)
                else:
                    lexer_active.add(word)
            grammar_block = app_text.split("export const HOLDFAST_GRAMMAR = Object.freeze({", 1)[1].split("});", 1)[0]
            js_sets: dict[str, set[str]] = {}
            for field in ("keywords", "typeKeywords", "constants", "retiredKeywords"):
                section = grammar_block.split(f"{field}: Object.freeze([", 1)[1].split("]),", 1)[0]
                js_sets[field] = set(re.findall(r'"([^"]+)"', section))
            js_active = js_sets["keywords"] | js_sets["typeKeywords"] | js_sets["constants"]
            missing_active = sorted(lexer_active - js_active)
            if missing_active:
                findings.append(f"{app_rel}: HOLDFAST_GRAMMAR omitted lexer keywords: {', '.join(missing_active)}")
            if js_sets["retiredKeywords"] != lexer_retired:
                findings.append(f"{app_rel}: HOLDFAST_GRAMMAR retiredKeywords drifted from {lexer_rel}")
        except (OSError, UnicodeDecodeError, IndexError) as err:
            findings.append(f"{app_rel}: cannot verify HOLDFAST_GRAMMAR against {lexer_rel}: {err}")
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


def _load_tracked_caches(root: Path, loaded: corpus.Corpus) -> tuple[dict[str, bytes], dict[str, str]]:
    raw_cache: dict[str, bytes] = {}
    text_cache: dict[str, str] = {}
    files = hashing.probe_many(loaded.tracked, lambda rel: _read_optional_bytes(root / rel))
    for rel, raw in files.items():
        doc = loaded.get(rel)
        if doc is not None:
            text_cache[rel] = doc.raw
        if raw is None:
            continue
        raw_cache[rel] = raw
        if rel not in text_cache:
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


_SOURCE_PINS = {"CheriAsm": cheriasm_pin.verify}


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


def snapshot_findings(root: Path, indexed: frozenset[str], project: str) -> list[str]:
    """Check both the offline source digests and the files a clone receives."""
    tools = root / "tools"
    package = project.lower()
    manifest = f"tools/{package}-pin.json"
    try:
        _SOURCE_PINS[project](tools)
        files = {f"tools/{package}/{p.name}" for p in (tools / package).iterdir() if p.suffix == ".py"}
    except (OSError, ValueError) as error:
        return [str(error)]
    files.add(manifest)
    tracked = {name for name in indexed if name.startswith(f"tools/{package}/") or name == manifest}
    return [f"{project} index membership differs from the snapshot for {name}" for name in sorted(files ^ tracked)]


def run(root: Path, *, loaded: corpus.Corpus | RuntimeError | None = None, native_examples: bool = True,
        docstrings: Mapping[str, _Docstrings] | None = None) -> Reporter:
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
        raw_cache, text_cache = _load_tracked_caches(root, loaded)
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
        for project in _SOURCE_PINS:
            reporter.report(
                project.lower(),
                f"{project} snapshot finding(s):",
                snapshot_findings(root, loaded.indexed, project),
                f"the tracked {project} package matches its reviewed source pin",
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
        type_future = pool.submit(typecheck.run, root, on_parse=collect)
        try:
            loaded: corpus.Corpus | RuntimeError = corpus.load(root)
        except (OSError, ValueError, RuntimeError) as error:
            loaded = RuntimeError(str(error))
        check_future = pool.submit(run, root, loaded=loaded, native_examples=native_examples,
                                   docstrings=docstrings)
        markdown_future = pool.submit(markdown.run, root, loaded=loaded)
        reporter = check_future.result()
        reporter.extend(markdown_future.result())
        reporter.extend(type_future.result())
    return reporter
