# SPDX-License-Identifier: Apache-2.0
"""Emit offline host bindings from checked pure HoldFast functions.

The host supplies true booleans and nonnegative arbitrary-precision integers.
Only trusted, checked inputs are in scope. See the
[host binding boundary](../../docs/tooling/pure-prototype.md#offline-host-bindings).
"""

import keyword

from toolchain import CheckedSource, ast

_TYPES = {"Nat": "int", "bool": "bool"}
_OPERATORS = {op: op for op in ("+", "-", "*", "%", "==", "!=", "<", "<=", ">", ">=")}
_OPERATORS.update({"/": "//", "&&": "and", "||": "or"})


def _name(name: str) -> str:
    if (not name.isidentifier() or keyword.iskeyword(name) or name.startswith("__")
            or name in {"max", "bool", "int"}):
        raise ValueError(f"unsupported host name {name!r}")
    return name


def _expression(node: ast.Expression, functions: set[str]) -> str:
    value = str(node.value)
    parts = [_expression(child, functions) for child in node.children]
    match node.kind:
        case "name":
            return _name(value)
        case "nat":
            return str(int(value.replace("_", "")))
        case "bool":
            return value
        case "group":
            return parts[0]
        case "binary" if value in _OPERATORS:
            return f"({parts[0]} {_OPERATORS[value]} {parts[1]})"
        case "unary" if value == "!":
            return f"(not {parts[0]})"
        case "call" if not any(node.labels):
            if value == "Nat.SaturatingSub":
                return f"max(0, {parts[0]} - {parts[1]})"
            if value in functions:
                return f"{value}({', '.join(parts)})"
        case _:
            pass
    raise ValueError(f"unsupported host expression {node.kind} {value}")


def _block(block: ast.Block, functions: set[str], indent: str) -> list[str]:
    lines = []
    for binding in block.bindings:
        if not isinstance(binding, ast.Binding) or binding.name.text in functions:
            raise ValueError(f"unsupported host binding {binding.name.text}")
        lines.append(f"{indent}{_name(binding.name.text)} = {_expression(binding.value, functions)}")
    terminal = block.terminal
    if isinstance(terminal, ast.Return):
        lines.append(f"{indent}return {_expression(terminal.value, functions)}")
    else:
        lines.append(f"{indent}if {_expression(terminal.condition, functions)}:")
        lines.extend(_block(terminal.then_branch, functions, indent + "    "))
        lines.append(f"{indent}else:")
        lines.extend(_block(terminal.else_branch, functions, indent + "    "))
    return lines


def emit(checked: CheckedSource) -> str:
    """Render functions with their public names, typed parameters and LF endings."""
    definitions = []
    functions: set[str] = set()
    for decl in checked.module.declarations:
        if not isinstance(decl, ast.Function) or decl.const_parameters or decl.is_const:
            raise ValueError("host bindings require ordinary functions")
        name = _name(decl.name.text)
        parameters = []
        for param, kind in decl.parameters:
            if param.text in functions:
                raise ValueError(f"host parameter shadows function {param.text}")
            parameters.append(f"{_name(param.text)}: {_TYPES[kind]}")
        header = f"def {name}({', '.join(parameters)}) -> {_TYPES[decl.result]}:"
        definitions.append("\n".join([header, *_block(decl.body, functions, "    ")]))
        functions.add(name)
    result = "\n\n\n".join(definitions) + "\n"
    compile(result, "<HoldFast host bindings>", "exec")
    return result
