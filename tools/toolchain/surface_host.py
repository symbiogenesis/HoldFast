# SPDX-License-Identifier: Apache-2.0
"""Emit trusted [hosted functions](../../docs/tooling/pure-prototype.md#hosted-surface-functions)
from the development parser. The host checks types and supplies imported namespaces.
"""

import keyword
from collections.abc import Mapping
from itertools import pairwise
from typing import cast

from toolchain.elaborate_types import _parse_numeric_magnitude

type Node = Mapping[str, object]

_BUILTINS = frozenset({
    "abs", "all", "any", "bool", "bytearray", "bytes", "chr", "dict", "divmod", "enumerate",
    "frozenset", "int", "isinstance", "len", "list", "max", "memoryview", "min", "ord", "range",
    "reversed", "set", "sorted", "str", "sum", "tuple", "type", "zip",
})
_SCALARS = {"Int": "int", "Nat": "int", "bool": "bool", "Text": "str", "Bytes": "bytes",
            "Buffer": "bytearray", "Unit": "None"}
_CONTAINERS = {"List": "list", "Set": "set", "Map": "dict", "FrozenSet": "frozenset"}
_COMPARE = frozenset({"<", ">", "<=", ">=", "==", "!="})
_BINARY = {name: name for name in (*_COMPARE, "+", "-", "*", "%", "&", "|", "^")}
_BINARY.update({"/": "//", "&&": "and", "||": "or"})
_UNARY = {"!": "not ", "-": "-", "~": "~"}
_ASSIGN = {name: name for name in ("=", "+=", "-=", "*=", "%=", "&=", "|=", "^=")}
_ASSIGN["/="] = "//="


def _binary_operator(left: str, op: str, right: str) -> str:
    if "None" in (left, right) and op in {"==", "!="}:
        return "is" if op == "==" else "is not"
    return _BINARY[op]


def _node(value: object) -> Node:
    if not isinstance(value, dict):
        raise TypeError("expected a surface node")
    return cast("Node", value)


def _children(node: Node, role: str) -> list[Node]:
    items = node[role]
    if not isinstance(items, list):
        raise TypeError(f"expected a list for {role}")
    return [_node(item) for item in items]


def _text(value: object) -> str:
    if not isinstance(value, str):
        raise TypeError("expected text")
    return value


def _identifier(name: str) -> str:
    if not name.isascii() or not name.isidentifier() or "__" in name or keyword.iskeyword(name):
        raise ValueError(f"invalid host name {name!r}")
    return name


def _name(node: Node) -> str:
    return _identifier(_text(_node(node["name"])["text"]))


def _unsupported(node: Node) -> ValueError:
    return ValueError(f"unsupported hosted {node.get('kind')} at {node.get('span')}")


def _literal(text: str) -> str:
    """Decode ordinary HoldFast escapes before quoting text for the target."""
    if text.startswith('"""') or len(text) < 2 or text[0] not in "\"'" or text[0] != text[-1]:
        raise ValueError("expected ordinary string or character")
    escapes = {"n": "\n", "t": "\t", "r": "\r", "0": "\0", "'": "'", '"': '"', "\\": "\\"}
    body = iter(text[1:-1])
    return "".join(escapes[next(body, "")] if ch == "\\" else ch for ch in body)


def _annotation(node: Node, imports: set[str]) -> str:
    match node["kind"]:
        case "group_type" | "type_argument":
            return _annotation(_node(node["type"]), imports)
        case "tuple_type":
            parts = [_annotation(part, imports) for part in _children(node, "types")]
            if len(parts) < 2:
                raise _unsupported(node)
            return f"tuple[{', '.join(parts)}]"
        case "type":
            path = _text(_node(node["name"])["text"]).split(".")
            name = ".".join(map(_identifier, path))
            args = [_annotation(arg, imports) for arg in _children(node, "arguments")]
            if name in _SCALARS and not args:
                return _SCALARS[name]
            if name == "Maybe" and len(args) == 1:
                return f"{args[0]} | None"
            if name in _CONTAINERS and len(args) == (2 if name == "Map" else 1):
                return f"{_CONTAINERS[name]}[{', '.join(args)}]"
            if len(path) > 1 and path[0] in imports:
                return name + (f"[{', '.join(args)}]" if args else "")
            raise ValueError(f"unsupported host type {name!r} with {len(args)} arguments")
        case _:
            raise _unsupported(node)


class _Function:
    def __init__(self, imports: set[str], functions: set[str]) -> None:
        self.imports = imports
        self.globals = _BUILTINS | imports | functions
        self.locals: dict[str, bool] = {}
        self.lines: list[str] = []
        self.indent = 0
        self.loops = 0

    def bind(self, node: Node, *, mutable: bool = False) -> str:
        name = _name(node)
        if name in self.locals or name in self.globals or name == "_":
            raise ValueError(f"duplicate or reserved binding {name!r}")
        if node.get("grade") or node.get("const"):
            raise _unsupported(node)
        self.locals[name] = mutable
        return name

    def pattern(self, node: Node, mutable: bool) -> str:
        match node["kind"]:
            case "tuple_pattern":
                parts = (self.pattern(part, mutable) for part in _children(node, "patterns"))
                return f"({', '.join(parts)})"
            case "binding_pattern":
                return self.bind(node, mutable=mutable)
            case "wildcard_pattern":
                return "_"
            case _:
                raise _unsupported(node)

    def argument(self, node: Node) -> str:
        if node["kind"] != "argument":
            raise _unsupported(node)
        label = node["label"]
        prefix = "" if label is None else _identifier(_text(_node(label)["text"])) + "="
        return prefix + self.expr(node["value"])

    def expr(self, value: object) -> str:
        node = _node(value)
        match node["kind"]:
            case "name":
                if _node(node["name"])["text"] == "None":
                    return "None"
                name = _name(node)
                if name not in self.locals and name not in self.globals:
                    raise ValueError(f"unbound hosted name {name!r} at {node.get('span')}")
                return name
            case "nat" if node["suffix"] == "":
                number = _parse_numeric_magnitude(_text(node["value"]))
                if number < 0:
                    raise _unsupported(node)
                return str(number)
            case "bool" if isinstance(node["value"], bool):
                return str(node["value"])
            case "string":
                return repr(_literal(_text(node["value"])))
            case "character":
                return str(ord(_literal(_text(node["value"]))))
            case "unit":
                return "None"
            case "group":
                return self.expr(node["value"])
            case "tuple":
                return f"({', '.join(map(self.expr, _children(node, 'values')))})"
            case "unary":
                op = _UNARY[_text(_node(node["operator"])["text"])]
                return f"({op}{self.expr(node['value'])})"
            case "binary":
                left = self.expr(node["left"])
                right = self.expr(node["right"])
                op = _binary_operator(left, _text(_node(node["operator"])["text"]), right)
                return f"({left} {op} {right})"
            case "comparison_chain":
                args = [self.expr(arg) for arg in _children(node, "operands")]
                operators = [_text(op["text"]) for op in _children(node, "operators")]
                if any(op not in _COMPARE for op in operators):
                    raise _unsupported(node)
                pairs = zip(pairwise(args), operators, strict=True)
                tail = "".join(f" {_binary_operator(left, op, right)} {right}" for (left, right), op in pairs)
                return f"({args[0]}{tail})"
            case "member":
                owner = self.expr(node["value"])
                if owner.isdecimal():
                    owner = f"({owner})"
                return f"{owner}.{_name(node)}"
            case "index":
                return f"{self.expr(node['value'])}[{self.expr(node['index'])}]"
            case "call":
                args = (self.argument(arg) for arg in _children(node, "arguments"))
                return f"{self.expr(node['callee'])}({', '.join(args)})"
            case "if_expression":
                return f"({self.expr(node['then'])} if {self.expr(node['condition'])} else {self.expr(node['else'])})"
            case _:
                raise _unsupported(node)

    def line(self, text: str) -> None:
        self.lines.append("    " * self.indent + text)

    def block(self, value: object, *, loop: bool = False, binder: Node | None = None) -> None:
        node = _node(value)
        old = self.locals
        self.locals = old.copy()
        self.indent += 1
        self.loops += loop
        if binder is not None:
            self.bind(binder)
        statements = _children(node, "statements") if node["kind"] == "block" else [node]
        for statement in statements:
            self.statement(statement)
        if not statements:
            self.line("pass")
        self.loops -= loop
        self.indent -= 1
        self.locals = old

    def statement(self, node: Node) -> None:
        if node.get("contracts"):
            raise _unsupported(node)
        match node["kind"]:
            case "expression_body" | "return":
                self.line("return" if node["value"] is None else f"return {self.expr(node['value'])}")
            case "let" | "var":
                value = self.expr(node["value"])
                annotation = "" if node["type"] is None else ": " + _annotation(_node(node["type"]), self.imports)
                name = self.bind(node, mutable=node["kind"] == "var")
                self.line(f"{name}{annotation} = {value}")
            case "let_pattern" | "var_pattern":
                value = self.expr(node["value"])
                names = self.pattern(_node(node["pattern"]), node["kind"] == "var_pattern")
                self.line(f"{names} = {value}")
            case "assignment":
                target = _node(node["target"])
                if target["kind"] == "name":
                    if not self.locals.get(_name(target), False):
                        raise ValueError(f"cannot assign to {_name(target)}")
                elif target["kind"] not in {"index", "member"}:
                    raise _unsupported(target)
                op = _ASSIGN[_text(_node(node["operator"])["text"])]
                self.line(f"{self.expr(target)} {op} {self.expr(node['value'])}")
            case "expression_statement" if _node(node["value"])["kind"] == "call":
                self.line(self.expr(node["value"]))
            case "if":
                self.line(f"if {self.expr(node['condition'])}:")
                self.block(node["then"])
                if node["else"] is not None:
                    self.line("else:")
                    self.block(node["else"])
            case "while":
                self.line(f"while {self.expr(node['condition'])}:")
                self.block(node["body"], loop=True)
            case "foreach" | "foreach_collection":
                if node["kind"] == "foreach":
                    span = _node(node["range"])
                    items = f"range({self.expr(span['start'])}, {self.expr(span['end'])})"
                elif node["mode"] == "value" and node["type"] is None and "index" not in node:
                    items = self.expr(node["collection"])
                else:
                    raise _unsupported(node)
                self.line(f"for {_name(node)} in {items}:")
                self.block(node["body"], loop=True, binder=node)
            case "break" | "continue" if self.loops:
                self.line(_text(node["kind"]))
            case _:
                raise _unsupported(node)

    def render(self, node: Node) -> str:
        params = []
        for param in _children(node, "parameters"):
            if param["kind"] != "parameter":
                raise _unsupported(param)
            annotation = _annotation(_node(param["type"]), self.imports)
            params.append(f"{self.bind(param)}: {annotation}")
        result = _annotation(_node(node["result"]), self.imports)
        self.line(f"def {_name(node)}({', '.join(params)}) -> {result}:")
        self.block(node["body"])
        return "\n".join(self.lines) + "\n"


def emit(parsed: Mapping[str, object]) -> str:
    """Render functions from a trusted surface parser response. Emit no imports."""
    try:
        root = _node(parsed["ast"])
        if root["kind"] != "surface_file":
            raise _unsupported(root)
        for part in _text(_node(root["name"])["text"]).split("."):
            _identifier(part)
        functions: dict[str, Node] = {}
        imports: set[str] = set()
        for decl in _children(root, "declarations"):
            name = _name(decl)
            if name in _BUILTINS or name in functions or name in imports or name == "_":
                raise ValueError(f"duplicate or reserved declaration {name}")
            if decl["kind"] == "import" and not decl["modifiers"] and not ("alias" in decl or "items" in decl):
                imports.add(name)
            elif (decl["kind"] == "function" and decl["modifiers"] in (["public"], ["private"], [])
                  and not decl["generics"] and not decl["contracts"] and decl["cancel"] is None):
                functions[name] = decl
            else:
                raise _unsupported(decl)
        if not functions:
            raise ValueError("expected a hosted function")
        names = set(functions)
        source = "\n\n".join(_Function(imports, names).render(decl) for decl in functions.values())
        compile(source, "<HoldFast hosted functions>", "exec")
    except (KeyError, IndexError, TypeError, SyntaxError) as exc:
        raise ValueError(f"unsupported hosted surface syntax: {exc}") from exc
    return source
