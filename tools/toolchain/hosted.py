# SPDX-License-Identifier: Apache-2.0
"""Generate hosted C11 callers and finite proof units for checked HoldFast modules.

See the [hosted adapters](../../docs/tooling/pure-prototype.md#hosted-adapters).
"""

import re

from toolchain import CheckedSource, ast, gallina_module_name, runtime_primitives

_HOST = """
#include <limits.h>
_Static_assert(CHAR_BIT == 8 && USHRT_MAX == 65535 && UINT_MAX == 4294967295U &&
               ULONG_MAX == 18446744073709551615UL && sizeof(void *) == 8 &&
               sizeof(int) == 4 && sizeof(unsigned long) == 8, "expected LP64");
"""


def _identifier(name: str) -> str:
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
        raise ValueError(f"expected an unqualified identifier, got {name!r}")
    return name


def _signature(name: str, result: str, types: list[str]) -> str:
    expected = f"{result} (*)({', '.join(types) or 'void'})"
    return (f'_Static_assert(_Generic(&{_identifier(name)}, {expected}: 1, default: 0), '
            '"HoldFast entry signature mismatch");')


def _scalar(name: str) -> str:
    if name == "bool":
        return "int"
    if name == "byte":
        name = "u8"
    spec = runtime_primitives.WIDTH_BY_NAME.get(name)
    if spec is None:
        raise ValueError(f"unsupported scalar {name!r}")
    return spec.c_type


def span_export(entry: str, parameters: tuple[str, ...] = (), *, writable: bool = False,
                spans: int = 1, result: str = "usize", output_index: int | None = None) -> str:
    """Expose adjacent byte spans in a single caller allocation, followed by scalar arguments."""
    if type(spans) is not int or not 0 <= spans <= 32 or (writable and not spans) or len(parameters) > 32:
        raise ValueError("invalid host argument layout")
    if output_index is not None and (type(output_index) is not int or writable or not 0 <= output_index < spans):
        raise ValueError("invalid mutable span position")
    if writable:
        output_index = spans - 1
    returns = _scalar(result)
    types = [_scalar(kind) for kind in parameters]
    native = ["unsigned char *", *(["struct holdfast_span_byte *"] * spans)] if spans else []
    lines = [_HOST, _signature(entry, returns, native + types)]
    args = ["unsigned char *hf_data"] if spans else []
    args.extend(f"unsigned long hf_n{i}" for i in range(spans))
    args.extend(f"{kind} hf_x{i}" for i, kind in enumerate(types))
    lines.append(f"{returns} hf_{entry}({', '.join(args) or 'void'}) {{")
    invalid = f"({returns})-1"
    call: list[str] = []
    if spans:
        lines.extend([f"    if (!hf_data) return {invalid};", "    unsigned long hf_base = 0UL;"])
        call.append("hf_data")
        for i in range(spans):
            access = int(i == output_index)
            lines.append(f"    if (hf_n{i} > ULONG_MAX - hf_base) return {invalid};")
            lines.append(f"    struct holdfast_span_byte hf_s{i} = "
                         f"{{hf_base, hf_base, hf_n{i}, 1, 1, {access}}};")
            call.append(f"&hf_s{i}")
            if i < spans - 1:
                lines.append(f"    hf_base += hf_n{i};")
    for i, kind in enumerate(parameters):
        if kind == "bool":
            lines.append(f"    if ((unsigned int)hf_x{i} > 1U) return {invalid};")
        call.append(f"hf_x{i}")
    lines.append(f"    return {entry}({', '.join(call)});")
    return "\n".join([*lines, "}", ""])


def truth_table_driver(entries: tuple[tuple[str, int], ...]) -> str:
    """Emit a binary result byte per Boolean tuple, first parameter changing slowest."""
    if not entries or len({name for name, _ in entries}) != len(entries):
        raise ValueError("expected distinct truth tables")
    checks = []
    body = []
    for name, arity in entries:
        if type(arity) is not int or not 0 <= arity <= 16:
            raise ValueError("invalid truth table arity")
        checks.append(_signature(name, _scalar("u8"), ["int"] * arity))
        args = ", ".join(f"(int)((hf_row >> {i}) & 1U)" for i in reversed(range(arity)))
        body.extend([f"    for (unsigned hf_row = 0; hf_row < {1 << arity}U; ++hf_row)",
                     f"        if (putchar({name}({args})) == EOF) return 1;"])
    return "\n".join([_HOST, "#include <stdio.h>", *checks, "int main(void) {", *body,
                      "    return fflush(stdout) != 0;", "}", ""])


def decimal_driver(entry: str, arity: int, *, bits: int = 32, reject: int | None = None) -> str:
    """Read unsigned decimal rows and print each result, stopping at the first error."""
    if type(arity) is not int or not 1 <= arity <= 32 or bits not in (8, 16, 32, 64):
        raise ValueError("invalid decimal entry shape")
    limit = (1 << bits) - 1
    if reject is not None and (type(reject) is not int or not 0 <= reject <= limit):
        raise ValueError("invalid rejection sentinel")
    scalar = _scalar(f"u{bits}")
    args = ", ".join(f"hf_args[{i}]" for i in range(arity))
    refused = "" if reject is None else f"hf_result == {reject}UL || "
    return _HOST + rf"""
#include <stdio.h>
{_signature(entry, scalar, [scalar] * arity)}
int main(void) {{
    {scalar} hf_args[{arity}];
    unsigned hf_count = 0;
    unsigned long hf_value = 0;
    int hf_digits = 0;
    for (;;) {{
        int hf_ch = getchar();
        if (hf_ch >= '0' && hf_ch <= '9') {{
            unsigned long hf_digit = (unsigned long)(hf_ch - '0');
            if (hf_value > ({limit}UL - hf_digit) / 10UL) return 1;
            hf_value = hf_value * 10UL + hf_digit;
            hf_digits = 1;
            continue;
        }}
        if (hf_ch == EOF && ferror(stdin)) return 1;
        if (hf_ch != ' ' && hf_ch != '\t' && hf_ch != '\r' && hf_ch != '\n' && hf_ch != EOF) return 1;
        if (hf_digits) {{
            if (hf_count == {arity}U) return 1;
            hf_args[hf_count++] = ({scalar})hf_value;
            hf_digits = 0;
            hf_value = 0;
        }}
        if (hf_ch != '\n' && hf_ch != EOF) continue;
        if (hf_count) {{
            if (hf_count != {arity}U) return 1;
            unsigned long hf_result = {entry}({args});
            if ({refused}printf("%lu\n", hf_result) < 0) return 1;
            hf_count = 0;
        }}
        if (hf_ch == EOF) return fflush(stdout) != 0;
    }}
}}
"""


def protocol_driver(context: str, methods: tuple[tuple[str, tuple[int, ...]], ...], *,
                    fields: int, steps: int) -> str:
    """Link a bounded HoldFast protocol to one zero-initialized external receiver."""
    if (type(fields) is not int or not 1 <= fields <= 16 or type(steps) is not int
            or not 1 <= steps <= 256 or not 1 <= len(methods) <= 64):
        raise ValueError("invalid protocol shape")
    state = f"static {_identifier(context)} hf_receiver;"
    word = _scalar("u64")
    inputs = [f"hf_input{i}" for i in range(fields)]
    formals = ", ".join(f"{word} {item}" for item in inputs)
    values = ", ".join(inputs)
    lines = [_HOST, state, _signature("Operation", word, [word]),
             _signature("Argument", word, [word] * (3 + fields)),
             _signature("Accept", "int", [word] * (2 + fields)),
             f"static {word} HoldFastRow({formals}) {{",
             "    unsigned long hf_saved = 0;",
             f"    for (unsigned long hf_step = 0; hf_step < {steps}UL; ++hf_step) {{",
             "        unsigned long hf_observation;",
             "        switch (Operation(hf_step)) {"]
    for index, (name, widths) in enumerate(methods):
        if len(widths) > 16 or any(width not in (8, 16, 32, 64) for width in widths):
            raise ValueError("expected unsigned scalar method arguments")
        lines.append(f"        case {index}: {{")
        args = ["&hf_receiver"]
        for i, width in enumerate(widths):
            var = f"hf_arg{i}"
            lines.append(f"            {word} {var} = Argument(hf_step, {i}UL, hf_saved, {values});")
            if width < 64:
                lines.append(f"            if ({var} > {(1 << width) - 1}UL) return 1;")
            args.append(f"({_scalar(f'u{width}')}){var}")
        lines.extend([f"            hf_observation = ({word}){_identifier(name)}({', '.join(args)});",
                      "            break;", "        }"])
    lines.extend(["        default: return 1;", "        }",
                  f"        if (!Accept(hf_step, hf_observation, {values})) return 1;",
                  "        if (!hf_step) hf_saved = hf_observation;",
                  "    }", "    return 0;", "}", decimal_driver("HoldFastRow", fields, bits=64, reject=1)])
    return "\n".join(lines)


def boolean_proofs(checked: CheckedSource, properties: tuple[str, ...], *,
                   source_unit: str, proof_module: str) -> str:
    """Emit universal statements. Only successful independent Rocq replay establishes them."""
    if not properties or len(set(properties)) != len(properties):
        raise ValueError("expected distinct Boolean properties")
    module = gallina_module_name(checked.translation.module)
    declarations = {item.name.text: item for item in checked.module.declarations}
    lines = [f"Require Import {_identifier(source_unit)}.", f"Module {_identifier(proof_module)}."]
    for name in properties:
        function = declarations.get(_identifier(name))
        if (not isinstance(function, ast.Function) or function.const_parameters or function.is_const
                or function.result != "bool" or len(function.parameters) > 10
                or any(kind != "bool" for _, kind in function.parameters)):
            raise ValueError(f"expected a Boolean property of at most ten Boolean inputs: {name}")
        args = [f"hf_b{i}" for i in range(len(function.parameters))]
        quantifier = f"forall {' '.join(args)} : bool, " if args else ""
        goal = " ".join([f"{module}.f_{name}", *args])
        steps = f"intros {' '.join(args)}; destruct {', '.join(args)}; " if args else ""
        lines.extend([f"Theorem {name} : {quantifier}{goal} = true.",
                      f"Proof. {steps}reflexivity. Qed."])
    return "\n".join([*lines, f"End {proof_module}.", ""])
