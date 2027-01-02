# SPDX-License-Identifier: Apache-2.0
"""Export [scalar decisions](scalar.py) as a dependency-free Playground module.

Only total operations on ASCII terms, Boolean values, optional values and natural
numbers cross this boundary. In particular, integer division requires Nat inputs.
There is no source evaluation or Python runtime in the generated module.
"""

import ast
import json
from pathlib import Path

from toolchain import MAX_STATIC_DEPTH, scalar
from toolchain import ast as syntax
from toolchain.atomic import atomic_path

OUTPUT = "docs/compiler/scalar.mjs"
_BINARY: dict[type[ast.AST], str] = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "/", ast.Mod: "%",
           ast.Eq: "===", ast.NotEq: "!==", ast.Is: "===", ast.IsNot: "!==",
           ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}


def _expression(node: ast.expr) -> str:
    match node:
        case ast.Constant(value=value) if type(value) is int:
            return f"{value}n"
        case ast.Constant(value=value) if value is None or isinstance(value, str | bool):
            return json.dumps(value)
        case ast.Name(id=name):
            return name
        case ast.Tuple(elts=items):
            return "[" + ", ".join(map(_expression, items)) + "]"
        case ast.UnaryOp(op=ast.Not(), operand=operand):
            return "!" + _expression(operand)
        case ast.BoolOp(op=op, values=values):
            separator = " && " if isinstance(op, ast.And) else " || "
            return "(" + separator.join(map(_expression, values)) + ")"
        case ast.IfExp(test=test, body=yes, orelse=no):
            return f"({_expression(test)} ? {_expression(yes)} : {_expression(no)})"
        case ast.Compare(left=left, ops=[ast.In()], comparators=[ast.Tuple() as options]):
            return f"{_expression(options)}.includes({_expression(left)})"
        case ast.Compare(left=left, ops=[op], comparators=[right]) | ast.BinOp(left=left, op=op, right=right):
            if type(op) in _BINARY:
                return f"({_expression(left)} {_BINARY[type(op)]} {_expression(right)})"
        case ast.Call(func=ast.Name(id=name), args=args, keywords=[]) if name in ("has", "closed_left", "closed_right"):
            return f"{name}(" + ", ".join(map(_expression, args)) + ")"
        case ast.Call(func=ast.Name(id="min"), args=[ast.Name(id=a), ast.Name(id=b)], keywords=[]):
            return f"({a} < {b} ? {a} : {b})"
        case ast.JoinedStr(values=parts):
            return "(" + " + ".join(map(_expression, parts)) + ")"
        case ast.FormattedValue(value=ast.Name(id=name), conversion=-1, format_spec=None):
            return name
        case _:
            pass
    raise ValueError(f"nonportable scalar expression at line {node.lineno}: {ast.dump(node)}")


def _statements(body: list[ast.stmt], indent: str = "  ") -> list[str]:
    lines = []
    for node in body:
        match node:
            case ast.If(test=test, body=block, orelse=[]):
                lines.append(indent + f"if ({_expression(test)}) {{")
                lines.extend(_statements(block, indent + "  "))
                lines.append(indent + "}")
            case ast.Assign(targets=[ast.Name(id=name)], value=value):
                lines.append(indent + f"const {name} = {_expression(value)};")
            case ast.Return(value=ast.expr() as value):
                lines.append(indent + f"return {_expression(value)};")
            case ast.Raise(exc=ast.Call(func=ast.Name(id="ValueError"), args=[ast.Constant() as message], keywords=[]), cause=None):
                lines.append(indent + f"throw new Error({_expression(message)});")
            case _:
                raise ValueError(f"nonportable scalar statement at line {node.lineno}: {ast.dump(node)}")
    return lines


def render() -> str:
    # REUSE-IgnoreStart
    lines = ["// SPDX-License-Identifier: Apache-2.0",
             "// Generated from [scalar rules](../../tools/toolchain/scalar.py) by python tools/run.py prepare scalar.", ""]
    # REUSE-IgnoreEnd
    for name, value in (("TRUE", scalar.TRUE), ("FALSE", scalar.FALSE), ("SATURATING_SUB", scalar.SATURATING_SUB),
                        ("MAX_STATIC_DEPTH", MAX_STATIC_DEPTH),
                        ("MAX_SOURCE_BYTES", syntax.MAX_SOURCE_BYTES), ("MAX_BLOCK_DEPTH", syntax.MAX_BLOCK_DEPTH),
                        ("MAX_EXPRESSION_DEPTH", syntax.MAX_EXPRESSION_DEPTH), ("MAX_LITERAL_DIGITS", syntax.MAX_LITERAL_DIGITS)):
        lines.append(f"export const {name} = {json.dumps(value)};")
    for name, table in (("TYPES", scalar.TYPES), ("PREMISES", scalar.PREMISES),
                        ("KEYWORDS", sorted(syntax.KEYWORDS)), ("UNSUPPORTED", sorted(syntax.UNSUPPORTED))):
        lines.append(f"export const {name} = Object.freeze({json.dumps(table)});")
    lines.append("const operators = new Map([")
    lines.extend(f"  [{json.dumps(op)}, Object.freeze({json.dumps(rule._asdict())})],"
                 for op, rule in scalar.OPERATORS.items())
    lines.extend(("]);", "export function scalarOperator(op, arity) {",
                  "  const rule = operators.get(op);",
                  "  return rule?.arity === arity ? rule : undefined;",
                  "}"))
    tree = ast.parse(Path(scalar.__file__).read_text(encoding="utf-8"))
    for node in tree.body:
        if not isinstance(node, ast.FunctionDef):
            continue
        args = node.args
        if (node.decorator_list or args.posonlyargs or args.defaults or args.kwonlyargs
                or args.vararg or args.kwarg or node.type_params):
            raise ValueError(f"nonportable scalar signature: {node.name}")
        params = ", ".join(arg.arg for arg in args.args)
        lines.extend(("", f"export function {node.name}({params}) {{", *_statements(node.body), "}"))
    return "\n".join(lines) + "\n"


def prepare(root: Path, *, check: bool) -> bool:
    path = root / OUTPUT
    data = render().encode()
    if path.is_file() and path.read_bytes() == data:
        return True
    if check:
        return False
    if path.parent.resolve() != root.resolve() / "docs/compiler" or path.is_symlink():
        raise ValueError("expected ordinary compiler asset directory")
    path.parent.mkdir(exist_ok=True)
    with atomic_path(path) as pending:
        pending.write_bytes(data)
    return True
