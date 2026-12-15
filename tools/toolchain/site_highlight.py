# SPDX-License-Identifier: Apache-2.0
"""Produce styled HTML for documentation code fences at build time."""

import re
from collections.abc import Iterable
from html import escape
from pathlib import Path

from pygments.lexer import RegexLexer, words
from pygments.lexers import get_lexer_by_name
from pygments.token import Comment, Keyword, Name, Number, Operator, String, Text, Token, Whitespace
from pygments.util import ClassNotFound

from toolchain.highlight import lexer_keywords

_HOLDFAST_FENCE_ALIASES = frozenset({"hf", "holdfast", "holdfast-check", "holdfast-reject"})
_LANGUAGE_LABELS = {
    "bash": "Shell", "console": "Console", "js": "JavaScript", "shell": "Shell",
    "holdfast": "HoldFast", "text": "Plain text",
}
_TOKEN_CSS_CLASSES = (
    (Comment, "comment"), (String, "string"), (Number, "number"),
    (Keyword.Type, "type"), (Keyword, "keyword"), (Name.Class, "type"),
    (Name.Function, "function"), (Name.Variable, "variable"), (Name.Builtin, "function"),
    (Operator, "operator"), (Token.Generic.Prompt, "operator"),
)


class CodeHighlighter:
    def __init__(self, root: Path) -> None:
        language_words = lexer_keywords(root)

        class HoldFastLexer(RegexLexer):
            name = "HoldFast"
            tokens = {  # noqa: RUF012 - RegexLexer consumes these rules from the class.
                "root": [
                    (r"\s+", Whitespace),
                    (r"//[^\n]*", Comment.Single),
                    (r"/\*", Comment.Multiline, "comment"),
                    (r'("{3,}).*?\1', String),
                    (r'"(?:[^"\\\n]|\\.)*"?', String),
                    (r"'(?:[^'\\\n]|\\.)'", String),
                    (r"(?:0[xX][\da-fA-F_]+|0[bB][01_]+|[0-9][0-9_]*)(?:[A-Za-z_][A-Za-z0-9_]*)?", Number),
                    (r"\b(?:Nat|bool|byte|Unit)\b", Keyword.Type),
                    (r"\bcalc(?=\s*\{)", Keyword),
                    (words(language_words, suffix=r"\b"), Keyword),
                    (r"[A-Za-z_]\w*(?=\s*\()", Name.Function),
                    (r"[A-Z]\w*", Name.Class),
                    (r"[A-Za-z_]\w*", Name.Variable),
                    (r"[=+*/%<>!&|^~$?\-]+", Operator),
                    (r".", Text),
                ],
                "comment": [
                    (r"/\*", Comment.Multiline, "#push"),
                    (r"\*/", Comment.Multiline, "#pop"),
                    (r"[^*/]+|[*/]", Comment.Multiline),
                ],
            }
            flags = re.MULTILINE | re.DOTALL

        self.holdfast_lexer = HoldFastLexer(stripnl=False, ensurenl=False)

    def render_figure(self, source: str, fence_info: str = "") -> str:
        """Render focusable code with a visible language label and escaped token text."""
        language = next(iter(fence_info.lower().split()), "text")
        if language in _HOLDFAST_FENCE_ALIASES:
            language = "holdfast"
            lexer = self.holdfast_lexer
        elif language in {"text", "plain"}:
            language = "text"
            lexer = None
        else:
            try:
                lexer = get_lexer_by_name({"shell": "bash"}.get(language, language),
                                          stripnl=False, ensurenl=False)
            except ClassNotFound:
                lexer = None
        lexer_name = lexer.name if lexer is not None else None
        label = _LANGUAGE_LABELS.get(language, lexer_name if isinstance(lexer_name, str) else language)
        if lexer is None:
            code = escape(source, quote=False)
        else:
            code = self._render_token_spans(lexer.get_tokens(source))
        return (f'<figure class="topic-code"><figcaption>{escape(label)}</figcaption>'
                f'<pre tabindex="0"><code class="language-{escape(language)}">{code}</code></pre></figure>\n')

    @staticmethod
    def _render_token_spans(tokens: Iterable[tuple[object, str]]) -> str:
        spans: list[str] = []
        for kind, value in tokens:
            css_class = next((css for category, css in _TOKEN_CSS_CLASSES if kind in category), "")
            content = escape(value, quote=False)
            spans.append(f'<span class="tok-{css_class}">{content}</span>' if css_class else content)
        return "".join(spans)
