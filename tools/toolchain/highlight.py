# SPDX-License-Identifier: Apache-2.0
"""Secondary editor assets generated from the canonical Menhir syntax owner."""

import json
import re
from pathlib import Path
from typing import NamedTuple

from toolchain.hashing import sha256_bytes
from toolchain.parser_checked import _strip_comments_and_actions

ASSETS = "tools/editor"
LEXER = "tools/toolchain/parser/lexer.mll"
TREE_SITTER_CONFLICTS = [
    ["s_identifier", "s_value_identifier"],
    ["s_value_identifier", "s_nonparen_atom"],
    ["s_postfix(s_parameter_open)", "s_prefix(s_parameter_open)"],
    ["s_prefix(LPAREN)", "s_postfix(LPAREN)"],
    ["s_type_modifier", "s_annotation_type"],
    ["s_type_modifier", "s_annotation_type", "s_prefix_app"],
    ["s_value_identifier", "s_annotation_path"],
    ["s_lambda_parameter", "s_nonparen_atom"],
    ["s_parameter_open", "s_parenthesized_type(ANNOTATION_OPEN)"],
    ["s_statement_expression", "s_local_kind"],
    ["s_qualified_name(s_type_identifier)", "s_value_identifier"],
    ["s_qualified_name(s_type_identifier)", "s_value_identifier", "s_annotation_path"],
    ["s_statement_expression", "s_open_paren", "s_parenthesized_type(ANNOTATION_OPEN)", "s_paren_atom(LPAREN)"],
    ["s_statement_expression", "s_open_paren", "s_parenthesized_type(ANNOTATION_OPEN)"],
    ["s_qualified_name(s_type_identifier)", "s_annotation_path"],
]
PUNCTUATION = {
    "LPAREN": "(", "RPAREN": ")", "LBRACE": "{", "RBRACE": "}", "LBRACKET": "[", "RBRACKET": "]",
    "SEMICOLON": ";", "COMMA": ",", "DOT": ".", "COLON": ":", "AT": "@", "QUESTION": "?",
    "RANGE": "..", "ARROW": "->", "EFFECT_ARROW": "~>", "FATARROW": "=>", "IMPLIES": "==>", "IFF": "<==>", "PIPE": "|>",
    "EQUAL": "=", "PLUS": "+", "STAR": "*", "EQ": "==", "LE": "<=", "MINUS": "-", "SLASH": "/",
    "PERCENT": "%", "LT": "<", "GT": ">", "GE": ">=", "NE": "!=", "AND": "&&", "OR": "||",
    "NOT": "!", "AMP": "&", "BAR": "|", "CARET": "^", "TILDE": "~", "DOLLAR": "$", "PLUS_ASSIGN": "+=",
    "MINUS_ASSIGN": "-=", "STAR_ASSIGN": "*=", "SLASH_ASSIGN": "/=", "MOD_ASSIGN": "%=",
    "AMP_ASSIGN": "&=", "BAR_ASSIGN": "|=", "CARET_ASSIGN": "^=",
    "ANGLE_GENERIC_OPEN": "<", "ANNOTATION_OPEN": "(", "LAMBDA_OPEN": "(",
}


def _license_comment(prefix: str) -> str:
    return prefix + " SPDX-License-" + "Identifier: Apache-2.0"


class LexerVocabulary(NamedTuple):
    active: dict[str, str]
    retired: frozenset[str]


def lexer_vocabulary(root: Path) -> LexerVocabulary:
    """Read the literal identifier cases, including the ordinary tokens of contextual types."""
    source = (root / LEXER).read_text(encoding="utf-8")
    section, end, _ = source.partition("let identifier state lexbuf =")[2].partition("let digit_run")
    active: dict[str, str] = {}
    retired: set[str] = set()
    for word, action in re.findall(r'\|\s*"([A-Za-z_][A-Za-z0-9_]*)"\s*->\s*([^|\n]+)', section):
        if word in active or word in retired:
            raise ValueError(f"{LEXER}: duplicate identifier case for {word!r}")
        if action.startswith("refuse "):
            retired.add(word)
        elif match := re.fullmatch(r"(?:if .* else )?([A-Z][A-Z_0-9]*)", action.strip()):
            active[word] = match[1]
        else:
            raise ValueError(f"{LEXER}: unsupported identifier case for {word!r}")
    if not end or not active:
        raise ValueError(f"{LEXER}: missing identifier table")
    return LexerVocabulary(active, frozenset(retired))


def lexer_keywords(root: Path) -> dict[str, str]:
    return lexer_vocabulary(root).active


def _js_call(name: str, *args: str) -> str:
    if not args:
        return ""
    if len(args) == 1 and name in {"seq", "choice"}:
        return args[0]
    return f"{name}({', '.join(args)})"


def _split_js_arguments(value: str) -> list[str]:
    start = value.index("(") + 1
    parts: list[str] = []
    depth = 0
    quoted = False
    escaped = False
    for index in range(start, len(value) - 1):
        char = value[index]
        if quoted:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                quoted = False
        elif char == '"':
            quoted = True
        elif char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
        elif char == "," and depth == 0:
            parts.append(value[start:index].strip())
            start = index + 1
    parts.append(value[start:-1].strip())
    return parts


def _is_nullable(value: str, names: set[str]) -> bool:
    if value.startswith("$."):
        return value[2:] in names
    if value.startswith(("optional(", "repeat(")):
        return True
    if value.startswith("seq("):
        return all(_is_nullable(part, names) for part in _split_js_arguments(value))
    if value.startswith("choice("):
        return any(_is_nullable(part, names) for part in _split_js_arguments(value))
    return False


def tree_sitter_grammar(root: Path, *, keywords: dict[str, str] | None = None) -> str:
    """Translate Menhir productions and parameterized combinators, without semantic actions."""
    source = (root / "tools/toolchain/parser/parser.mly").read_text(encoding="utf-8")
    body = _strip_comments_and_actions(source.split("\n%%\n", 1)[1])
    headers = list(re.finditer(r"(?m)^(?:%inline\s+)?(\w+)(?:\(([^)]*)\))?\s*:", body))
    rules: dict[str, tuple[list[str], list[str]]] = {}
    for index, match in enumerate(headers):
        end = headers[index + 1].start() if index + 1 < len(headers) else len(body)
        rhs = re.sub(r"\b\w+\s*=\s*", "", body[match.end():end])
        rules[match[1]] = ([part.strip() for part in (match[2] or "").split(",") if part.strip()],
                            [part.strip() for part in rhs.split("|")])
    if keywords is None:
        keywords = lexer_keywords(root)
    terminals = {token: json.dumps(word) for word, token in keywords.items()}
    terminals.update({name: json.dumps(value) for name, value in PUNCTUATION.items()})
    # Match the contextual opener checked by Menhir's semantic action.
    if rules.get("s_calc_open") == ([], ["IDENT LBRACE"]):
        terminals["s_calc_open"] = 'seq("calc", "{")'
    if rules.get("s_always_keyword") == ([], ["IDENT"]):
        terminals["s_always_keyword"] = '"always"'
    # Keep contextual words available as identifiers outside their special forms.
    terminals.update({"IDENT": "$.identifier",
                      "OWNERSHIP_LOOP": '"loop"',
                      "ANNOTATION_NAME": 'choice($.identifier, "Nat", "bool", alias("shared", $.identifier), '
                                         'alias("loop", $.identifier), alias("calc", $.identifier), '
                                         'alias("always", $.identifier))',
                      "DECIMAL": "$.number", "NUMBER": "$.number", "STRING": "$.string",
                      "INTERPOLATED_STRING": "$.interpolated_string", "CHARACTER": "$.character",
                      "LIFETIME": "$.lifetime", "HOLE": "$.hole", "SHARED": '"shared"', "EOF": ""})
    # Both annotation mode heads lex as the same identifier token in the secondary lexer.
    terminals["s_type_identifier"] = terminals["s_plain_value_identifier"] = terminals["ANNOTATION_NAME"]
    emitted: dict[str, str] = {}
    pending: list[tuple[str, tuple[str, ...]]] = []
    instances: dict[tuple[str, tuple[str, ...]], str] = {}
    instance_names: set[str] = set()

    def expr(text: str, substitutions: dict[str, str]) -> str:
        symbols: list[str] = []
        cursor = 0
        while cursor < len(text):
            if text[cursor].isspace():
                cursor += 1
                continue
            match = re.match(r"\w+", text[cursor:])
            if match is None:
                raise ValueError(f"unsupported Menhir form: {text[cursor:]}")
            name = match[0]
            cursor += len(name)
            arguments: list[str] = []
            if cursor < len(text) and text[cursor] == "(":
                start = cursor + 1
                depth = 1
                cursor += 1
                while depth:
                    if text[cursor] == "(":
                        depth += 1
                    elif text[cursor] == ")":
                        depth -= 1
                    if depth == 0 or (text[cursor] == "," and depth == 1):
                        # Keep an unapplied rule as a symbol until its caller supplies arguments.
                        actual = text[start:cursor].strip()
                        if actual not in substitutions and actual in rules and rules[actual][0]:
                            arguments.append(actual)
                        else:
                            arguments.append(expr(actual, substitutions))
                        start = cursor + 1
                    cursor += 1
            if name in substitutions and not arguments:
                value = substitutions[name]
            elif name in terminals:
                value = terminals[name]
            elif name in {"list", "nonempty_list", "option", "ioption", "loption"}:
                value = _js_call({"list": "repeat", "nonempty_list": "repeat1"}.get(name, "optional"), *arguments)
            elif name in {"separated_list", "separated_nonempty_list"}:
                separator, item = arguments
                value = _js_call("seq", item, _js_call("repeat", _js_call("seq", separator, item)))
                if name == "separated_list":
                    value = _js_call("optional", value)
            elif name == "terminated":
                value = _js_call("seq", *arguments)
            elif name == "comma_list":
                item = arguments[0]
                value = _js_call("optional", _js_call("seq", item, _js_call("repeat", _js_call("seq", '","', item)), _js_call("optional", '","')))
            elif name == "comma_nonempty_list":
                item = arguments[0]
                value = _js_call("seq", item, _js_call("repeat", _js_call("seq", '","', item)), _js_call("optional", '","'))
            else:
                name = substitutions.get(name, name)
                if name not in rules or len(rules[name][0]) != len(arguments):
                    raise ValueError(f"unknown Menhir rule or wrong arity: {name} with {len(arguments)} arguments")
                key = (name, tuple(arguments))
                if key not in instances:
                    suffix = "_" + sha256_bytes(repr(key).encode())[:10] if arguments else ""
                    instance = ("source_identifier" if name == "s_identifier" else name.removeprefix("s_")) + suffix
                    if instance in instance_names:
                        raise ValueError(f"Tree-sitter rule name collision: {instance}")
                    instance_names.add(instance)
                    instances[key] = instance
                    pending.append(key)
                value = "$." + instances[key]
            if value:
                symbols.append(value)
        return _js_call("seq", *symbols)

    expr("surface_file", {})
    index = 0
    while index < len(pending):
        name, args = pending[index]
        index += 1
        params, alternatives = rules[name]
        substitutions = dict(zip(params, args, strict=True))
        options = list(dict.fromkeys(expr(part, substitutions) for part in alternatives))
        if "" in options:
            options.remove("")
            value = _js_call("optional", _js_call("choice", *options))
        else:
            value = _js_call("choice", *options)
        emitted[instances[(name, args)]] = value
    # Expand nullable owner rules at call sites. Tree-sitter allows empty matches only at the start.
    names: set[str] = set()
    for _ in range(len(emitted)):
        found = {name for name, value in emitted.items() if _is_nullable(value, names)}
        if found == names:
            break
        names = found
    nullable = {name: value for name, value in emitted.items() if name in names}
    for _ in range(len(nullable) + 1):
        changed = False
        for name, value in list(emitted.items()):
            current = value
            for empty_name, expansion in nullable.items():
                replacement = re.sub(r"\$\." + empty_name + r"\b", lambda _, expansion=expansion: expansion, current)
                changed |= replacement != current
                current = replacement
            emitted[name] = current
        if not changed:
            break
    for name in nullable:
        emitted.pop(name)

    # Resolve conflict members through the same specialization as the productions.
    def conflict_member(rule: str) -> str:
        reference = expr(rule, {})
        if not reference.startswith("$.") or reference[2:] not in emitted:
            raise ValueError(f"unreachable Tree-sitter conflict member: {rule}")
        return reference

    conflicts = ["[" + ", ".join(map(conflict_member, group)) + "]" for group in TREE_SITTER_CONFLICTS]
    lines = [_license_comment("//"), "// Generated from the canonical Menhir productions; regenerate with holdfast-highlight.",
             "module.exports = grammar({", "  name: 'holdfast',", "  word: $ => $.identifier,",
             "  extras: $ => [/\\s/, $.line_comment, $.block_comment],",
             "  externals: $ => [$.block_comment, $.raw_string, $.interpolated_string],",
             "  conflicts: $ => [" + ", ".join(conflicts) + "],",
             "  rules: {"]
    for name, value in emitted.items():
        lines.append(f"    {name}: $ => {value},")
    lines.extend([
        r"    identifier: $ => /[A-Za-z_][A-Za-z_0-9]*/,",
        r"    number: $ => /[0-9][A-Za-z_0-9]*/,",
        r"""    string: $ => choice($.raw_string, token(seq('"', repeat(choice(/[^"\\\r\n]/, /\\./)), '"'))),""",
        r"""    character: $ => token(seq("'", choice(/[^'\\\r\n]/, /\\./), "'")),""",
        r"    lifetime: $ => /'[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*/,",
        r"    hole: $ => /\?[A-Za-z_][A-Za-z_0-9]*/,",
        r"    line_comment: $ => token(seq('//', /[^\r\n]*/)),",
        "  },", "});", ""])
    return "\n".join(lines)


def _textmate_grammar(words: list[str]) -> dict[str, object]:
    """Build lexical scopes from the same keyword inventory as the compiler lexer."""
    return {
        "name": "HoldFast", "scopeName": "source.holdfast", "fileTypes": ["hf"],
        "patterns": [{"include": "#comments"}, {"include": "#raw-string"}, {"include": "#interpolated"},
                     {"include": "#string"}, {"include": "#character"}, {"include": "#tokens"}],
        "repository": {
            "comments": {"patterns": [{"name": "comment.line.double-slash.holdfast", "match": "//.*$"},
                                        {"include": "#block-comment"}]},
            "block-comment": {"name": "comment.block.holdfast", "begin": "/\\*", "end": "\\*/",
                              "patterns": [{"include": "#block-comment"}]},
            "raw-string": {"name": "string.quoted.other.raw.holdfast", "begin": '("{3,})', "end": '\\1(?!")'},
            "interpolated": {"name": "string.quoted.double.interpolated.holdfast", "begin": '\\$"', "end": '"',
                             "patterns": [{"name": "constant.character.escape.holdfast", "match": r"\\.|\{\{|\}\}"},
                                          {"name": "meta.interpolation.holdfast", "begin": r"\{(?!\{)", "end": r"\}",
                                           "patterns": [{"include": "#interpolation-brace"}, {"include": "$self"}]}]},
            "interpolation-brace": {"name": "meta.interpolation.block.holdfast", "begin": r"\{", "end": r"\}",
                                    "patterns": [{"include": "#interpolation-brace"}, {"include": "$self"}]},
            "string": {"name": "string.quoted.double.holdfast", "begin": '"', "end": '"|(?=$)',
                       "patterns": [{"name": "constant.character.escape.holdfast", "match": r"\\."}]},
            "character": {"name": "string.quoted.single.holdfast", "match": r"'(?:[^'\\\r\n]|\\.)'"},
            "tokens": {"patterns": [
                {"name": "keyword.control.holdfast", "match": r"\bcalc(?=\s*(?:\{|$))"},
                {"name": "keyword.control.holdfast", "match": r"\balways(?=\s+[A-Za-z_]\w*\s*:)"},
                {"name": "keyword.control.holdfast", "match": r"\b(?:" + "|".join(words) + r")\b"},
                {"name": "storage.type.holdfast", "match": r"\b(?:Nat|bool)\b"},
                {"name": "constant.language.holdfast", "match": r"\b(?:true|false)\b"},
                {"name": "constant.numeric.holdfast", "match": r"\b[0-9][A-Za-z_0-9]*\b"},
                {"name": "entity.name.type.lifetime.holdfast", "match": r"'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*"},
                {"name": "invalid.deprecated.hole.holdfast", "match": r"\?[A-Za-z_][A-Za-z_0-9]*"},
                {"name": "keyword.operator.holdfast", "match": r"[+*/%=!<>&|^~?:@$-]+"},
                {"name": "punctuation.separator.holdfast", "match": r"[(){}\[\],;.]"},
            ]},
        },
    }


def generated_assets(root: Path) -> dict[str, str]:
    """Return deterministic authored-asset bytes; generated parser/runtime bytes stay outside Git."""
    queries = [_license_comment(";"), "(identifier) @variable", "(number) @number",
               "(string) @string", "(character) @string", "(interpolated_string) @string",
               "(line_comment) @comment", "(block_comment) @comment", "(lifetime) @label", "(hole) @error",
               '["Nat" "bool"] @type.builtin',
               '((identifier) @type.builtin (#match? @type.builtin "^(Nat|bool)$"))',
               '["true" "false"] @boolean']
    keywords = lexer_keywords(root)
    words = sorted(keywords.keys() - {"Nat", "bool", "true", "false"})
    queries.append("[" + " ".join(json.dumps(word) for word in words) + "] @keyword")
    queries.append('"calc" @keyword')
    queries.append('"always" @keyword')
    queries.append('["(" ")" "{" "}" "[" "]"] @punctuation.bracket')
    queries.append('[";" "," "."] @punctuation.delimiter')
    queries.append('"~>" @operator')
    return {
        "tree-sitter/grammar.js": tree_sitter_grammar(root, keywords=keywords),
        "tree-sitter/queries/highlights.scm": "\n".join(queries) + "\n",
        "textmate/holdfast.tmLanguage.json": json.dumps(_textmate_grammar(words), indent=2, ensure_ascii=False) + "\n",
    }
