# SPDX-License-Identifier: Apache-2.0
"""Typecheck Rocq-parsed pure HoldFast and emit Gallina.
[Pure subset](../../docs/tooling/pure-prototype.md)
"""

# The runner imports this package before it can diagnose a version mismatch.
# Defer compiler dependencies without requiring new syntax during bootstrap.
__lazy_modules__ = ("toolchain.compiler_trace", "toolchain.hashing")

from collections.abc import Callable, Mapping
from dataclasses import dataclass, replace
from importlib import import_module
from typing import TYPE_CHECKING, Literal, cast

from toolchain import ast as syntax
from toolchain.ast import (
    MAX_BLOCK_DEPTH,
    MAX_EXPRESSION_DEPTH,
    MAX_LITERAL_DIGITS,
    MAX_SOURCE_BYTES,
    HoldFastError,
    ValueType,
)
from toolchain.compiler_trace import Recorder
from toolchain.facts import Facts, PureType, SymbolKind
from toolchain.hashing import sha256_bytes

if TYPE_CHECKING:
    from toolchain.remarks import Decisions

__all__ = [
    "MAX_BLOCK_DEPTH",
    "MAX_EXPRESSION_DEPTH",
    "MAX_LITERAL_DIGITS",
    "MAX_SOURCE_BYTES",
    "CheckedSource",
    "HoldFastError",
    "StaticEvaluation",
    "Translation",
    "ValueType",
    "check_source",
    "evaluate",
    "inspect_source",
    "parse_module",
    "translate",
    "translate_ast",
]

_TYPES: dict[ValueType, str] = {
    "Nat": "Corelib.Init.Datatypes.nat",
    "bool": "Corelib.Init.Datatypes.bool",
}
_TRUE = "Corelib.Init.Datatypes.true"
_FALSE = "Corelib.Init.Datatypes.false"
_SATURATING_SUB = "Nat.SaturatingSub"
_NAT_ARITHMETIC = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "modulo",
                   _SATURATING_SUB: "sub"}
_NAT_PREMISES = {"-": "Nat subtraction requires proof that the left operand is at least the right operand. "
                       "Use Nat.SaturatingSub to clamp at zero",
                 "/": "Nat division requires proof of a nonzero divisor",
                 "%": "Nat remainder requires proof of a nonzero divisor"}
MAX_STATIC_WORK = 20_000
MAX_STATIC_DEPTH = 128
MAX_STATIC_NAT = 10 ** MAX_LITERAL_DIGITS - 1
MAX_OUTPUT_BYTES = 1_048_576
type _Premises = frozenset[tuple[str, str, str]]
type _Dependency = tuple[Literal["binding", "body"], str]


def _nat_term(value: int) -> str:
    return f"({value} : {_TYPES['Nat']})"


@dataclass(frozen=True)
class Translation:
    module: str
    gallina: str


@dataclass(frozen=True)
class CheckedSource:
    source: bytes
    module: syntax.Module
    translation: Translation
    _facts: Facts | None
    _lint_error: HoldFastError | None

    @property
    def collects_lints(self) -> bool:
        return self._facts is not None

    def lint_facts(self) -> dict[str, object]:
        if self._lint_error is not None:
            raise self._lint_error
        if self._facts is None:
            raise ValueError("checked source did not collect lint facts")
        return self._facts.result()


@dataclass(frozen=True)
class StaticEvaluation:
    value_type: ValueType
    value: int | bool


@dataclass(frozen=True)
class _Token:
    kind: str
    text: str
    line: int
    column: int

    @property
    def site(self) -> syntax.Site:
        return syntax.Site(self.line, self.column)


@dataclass(frozen=True)
class _CheckedExpression:
    value_type: ValueType
    gallina: str
    depth: int = 1
    known_nat: int | None = None
    nat_lower_bound: int = 0
    known_bool: bool | None = None
    when_true: _Premises = frozenset()
    when_false: _Premises = frozenset()

    @property
    def proof_term(self) -> str:
        return self.gallina if self.known_nat is None else _nat_term(self.known_nat)


@dataclass(frozen=True)
class _Signature:
    name: str
    parameters: tuple[tuple[str, ValueType, int | None], ...]
    result: ValueType
    symbol: int | None
    const_parameters: frozenset[str]
    is_const: bool


@dataclass(frozen=True)
class _StaticValue:
    value_type: ValueType
    value: int | bool


@dataclass(frozen=True)
class _Local:
    value_type: ValueType
    symbol: int | None
    static: _StaticValue | None = None
    required_static: bool = False
    gallina: str | None = None
    initializer: _CheckedExpression | None = None


def _tokens(source: bytes) -> list[_Token]:
    text = syntax.source_text(source).replace("\r\n", "\n").replace("\r", "\n")
    result: list[_Token] = []
    offset, line, column = 0, 1, 1
    while offset < len(text):
        character = text[offset]
        if character in " \t\n":
            if character == "\n":
                line, column = line + 1, 1
            else:
                column += 1
            offset += 1
            continue
        if text.startswith("//", offset):
            end = text.find("\n", offset)
            end = len(text) if end == -1 else end
            column += end - offset
            offset = end
            continue
        if match := syntax.IDENTIFIER.match(text, offset):
            spelling = match.group()
            if spelling in syntax.UNSUPPORTED:
                raise HoldFastError("unsupported", line, column, syntax.unsupported_message(spelling))
            kind = "keyword" if spelling in syntax.KEYWORDS else "name"
        elif match := syntax.DECIMAL.match(text, offset):
            spelling = match.group()
            if len(spelling.replace("_", "")) > MAX_LITERAL_DIGITS:
                raise HoldFastError("limit", line, column,
                                f"literal exceeds {MAX_LITERAL_DIGITS} decimal digits")
            kind = "decimal"
        elif text[offset:offset + 2] in {"->", "=>", "==", "!=", "<=", ">=", "&&", "||"}:
            spelling, kind = text[offset:offset + 2], "symbol"
        elif character in "();,:.{}=+*/%-!<>":
            spelling, kind = character, "symbol"
        else:
            raise HoldFastError("syntax", line, column, f"unexpected character {character!r}")
        result.append(_Token(kind, spelling, line, column))
        offset += len(spelling)
        column += len(spelling)
    result.append(_Token("eof", "end of file", line, column))
    return result


def _nat_error(operator: str, site: syntax.Site) -> HoldFastError:
    rule = (syntax.DiagnosticRule.NAT_SUBTRACTION_BOUND if operator == "-"
            else syntax.DiagnosticRule.NONZERO_DIVISOR)
    return HoldFastError("type", site.line, site.column, _NAT_PREMISES[operator], rule=rule)


def _error(kind: str, message: str, site: syntax.Site) -> HoldFastError:
    return HoldFastError(kind, site.line, site.column, message)


def _comparison_premises(op: str, left: str, right: str) -> tuple[_Premises, _Premises]:
    if op in {">", ">="}:
        op, left, right = ("<" if op == ">" else "<="), right, left
    if op in {"==", "!="}:
        left, right = sorted((left, right))
        return frozenset({(op, left, right)}), frozenset({("!=" if op == "==" else "==", left, right)})
    return frozenset({(op, left, right)}), frozenset({("<=" if op == "<" else "<", right, left)})


def _evaluate_nat_binary(op: str, left: int, right: int) -> int | None:
    if op == "+":
        return left + right
    if op == "*":
        return left * right
    if op == _SATURATING_SUB:
        return max(0, left - right)
    if op == "-":
        return left - right if left >= right else None
    if not right:
        return None
    return left // right if op == "/" else left % right


class _Elaborator:
    """Resolve and type located syntax, emitting only the established pure terms."""

    def __init__(self, facts: Facts | None = None, *, decisions: Decisions | None = None,
                 lint_facts: bool = False, reads: set[_Dependency] | None = None) -> None:
        self.reads = reads
        self.functions: dict[str, tuple[_Signature, syntax.Function]] = {}
        # Functions see earlier constants only. Later declarations add fresh names.
        self.constants: dict[str, _Local] = {}
        self.static_work = MAX_STATIC_WORK
        self.guard_evaluation_exhausted = False
        self.specialization_depth = 0
        self.fresh_argument = 0
        self.facts = facts
        self.decisions = decisions
        self.lint_facts = lint_facts
        self.lint_error: HoldFastError | None = None

    def _lookup_constant(self, name: str) -> _Local | None:
        if self.reads is not None:
            self.reads.add(("binding", name))
        return self.constants.get(name)

    def _lookup_function(self, name: str) -> _Signature | None:
        if self.reads is not None:
            self.reads.add(("binding", name))
        entry = self.functions.get(name)
        return None if entry is None else entry[0]

    def _function_body(self, name: str) -> syntax.Function:
        """Only evaluation and specialization depend on an earlier function's implementation."""
        if self.reads is not None:
            self.reads.add(("body", name))
        return self.functions[name][1]

    def declaration(self, declaration: syntax.Function | syntax.Constant) -> str:
        if self.decisions is not None:
            prefix = "c_" if isinstance(declaration, syntax.Constant) else "f_"
            self.decisions.function = prefix + declaration.name.text
        if isinstance(declaration, syntax.Constant):
            return self.constant(declaration)
        return self.function(declaration)

    def _declare(self, name: syntax.Name, kind: SymbolKind, detail: str, value_type: PureType, *,
                 inferred: bool | None = None) -> int | None:
        if self.facts is not None:
            try:
                return self.facts.declare(name, kind, detail, value_type, inferred=inferred)
            except HoldFastError as error:
                self._lint_limit(error)
        return None

    def _lint_limit(self, error: HoldFastError) -> None:
        if not self.lint_facts or error.kind != "inspection-limit":
            raise error
        self.lint_error = error
        self.facts = None

    def _reference(self, identity: int | None, site: syntax.Site) -> None:
        if self.facts is not None:
            if identity is None:
                raise RuntimeError("pure inspection is missing a resolved declaration identity")
            try:
                self.facts.reference(identity, site)
            except HoldFastError as error:
                self._lint_limit(error)

    def _bounded_expression(self, value_type: ValueType, gallina: str,
                            children: tuple[_CheckedExpression, ...], site: syntax.Site) -> _CheckedExpression:
        if len(gallina) > MAX_OUTPUT_BYTES:
            raise _error("limit", "pure translation exceeds its output byte budget", site)
        depth = max((child.depth for child in children), default=0) + 1
        if depth > MAX_EXPRESSION_DEPTH:
            raise _error("limit", f"expression exceeds depth {MAX_EXPRESSION_DEPTH}", site)
        return _CheckedExpression(value_type, gallina, depth)

    def function(self, function: syntax.Function) -> str:
        name = function.name
        if name.text in self.functions or name.text in self.constants:
            raise _error("name", f"duplicate function '{name.text}'", name.site)
        parameters = ", ".join(f"{'const ' if parameter.text in function.const_parameters else ''}{value_type} {parameter.text}"
                               for parameter, value_type in function.parameters)
        identity = self._declare(name, "function",
                                 f"public {'const ' if function.is_const else ''}{function.result} {name.text}({parameters})",
                                 PureType(function.result, tuple(
                                     (value_type, parameter.text in function.const_parameters)
                                     for parameter, value_type in function.parameters), function.is_const))
        if self.facts is not None:
            self.facts.enter_scope("function", name.site)
        environment: dict[str, _Local] = {}
        parameter_facts: list[tuple[str, ValueType, int | None]] = []
        for parameter, value_type in function.parameters:
            if parameter.text in environment:
                raise _error("name", f"duplicate parameter '{parameter.text}'", parameter.site)
            required_static = parameter.text in function.const_parameters
            symbol = self._declare(parameter, "parameter",
                                   f"{'const ' if required_static else ''}{parameter.text}: {value_type}",
                                   PureType(value_type))
            environment[parameter.text] = _Local(value_type, symbol, required_static=required_static)
            parameter_facts.append((parameter.text, value_type, symbol))
        body = self._block(function.body, environment, 1)
        if self.facts is not None:
            self.facts.leave_scope()
        if body.value_type != function.result:
            raise _error("type", f"function '{name.text}' returns {body.value_type}, "
                         f"expected {function.result}", function.body.site)
        signature = _Signature(name.text, tuple(parameter_facts), function.result, identity,
                               function.const_parameters, function.is_const)
        self.functions[name.text] = signature, function
        binders = "".join(f" (v_{parameter.text} : {_TYPES[value_type]})"
                          for parameter, value_type in function.parameters)
        return f"Definition f_{name.text}{binders} : {_TYPES[function.result]} :=\n  {body.gallina}."

    def _static_tick(self, site: syntax.Site, depth: int = 0) -> None:
        self.static_work -= 1
        if self.static_work < 0 or depth > MAX_STATIC_DEPTH:
            raise _error("limit", "constant evaluation work or nesting budget exhausted", site)

    def _literal(self, value: _StaticValue) -> str:
        if value.value_type == "bool":
            return _TRUE if value.value else _FALSE
        return _nat_term(int(value.value))

    def _require_static(self, expression: syntax.Expression, environment: dict[str, _Local]) -> None:
        pending = [expression]
        while pending:
            current = pending.pop()
            self._static_tick(current.site)
            if self.facts is not None:
                self.facts.require_static_literal(current.site)
            if current.kind == "name":
                name = cast("str", current.value)
                local = environment.get(name) or self._lookup_constant(name)
                if local is not None and local.static is None and not local.required_static:
                    raise _error("unsupported", f"constant initializer depends on runtime binding '{name}'; "
                                 "only earlier constants and static pure-call arguments are permitted", current.site)
            pending.extend(reversed(current.children))

    def _static_value(self, expression: syntax.Expression, environment: dict[str, _Local]) -> _StaticValue | None:
        """Evaluate closed static inputs; retain symbolic static binders until specialization."""
        pending = [expression]
        while pending:
            current = pending.pop()
            self._static_tick(current.site)
            if current.kind == "name":
                name = cast("str", current.value)
                local = environment.get(name) or self._lookup_constant(name)
                if local is not None and local.static is None:
                    return None
            pending.extend(current.children)
        return self._evaluate(expression, environment)

    def _initializer(self, expression: syntax.Expression, environment: dict[str, _Local],
                     premises: _Premises, expected: ValueType | None,
                     name: syntax.Name | None = None) -> tuple[_CheckedExpression, _StaticValue | None]:
        checked = self._expression(expression, environment, premises)
        if expected is not None and checked.value_type != expected:
            if name is None:
                raise _error("type", f"expected {expected}, got {checked.value_type}", expression.site)
            raise _error("type", f"constant '{name.text}' must be {expected}, got {checked.value_type}", name.site)
        self._require_static(expression, environment)
        return checked, self._static_value(expression, environment)

    def _constant(self, declaration: syntax.Constant, environment: dict[str, _Local],
                  premises: _Premises = frozenset()) -> _Local:
        checked, value = self._initializer(declaration.value, environment, premises,
                                           declaration.value_type, declaration.name)
        detail = f"const {declaration.value_type} {declaration.name.text}"
        if value is not None:
            spelling = ("true" if value.value else "false") if value.value_type == "bool" else str(value.value)
            detail += f" = {spelling}"
        symbol = self._declare(declaration.name, "constant", detail, PureType(declaration.value_type))
        return _Local(declaration.value_type, symbol, value, True,
                      initializer=checked if value is None else replace(checked, gallina=self._literal(value)))

    def constant(self, declaration: syntax.Constant) -> str:
        name = declaration.name
        if name.text in self.constants or name.text in self.functions:
            raise _error("name", f"duplicate declaration '{name.text}'", name.site)
        local = self._constant(declaration, {})
        self.constants[name.text] = local
        if local.static is None:
            raise RuntimeError("constant declaration lost its static value")
        return f"Definition c_{name.text} : {_TYPES[local.value_type]} :=\n  {self._literal(local.static)}."

    def _evaluate(self, expression: syntax.Expression,
                  environment: Mapping[str, _Local | _StaticValue], depth: int = 0) -> _StaticValue:
        self._static_tick(expression.site, depth)
        kind, name = expression.kind, cast("str", expression.value)
        if kind == "nat":
            return _StaticValue("Nat", int(name.replace("_", "")))
        if kind == "bool":
            return _StaticValue("bool", cast("bool", expression.value))
        if kind == "name":
            binding = environment.get(name)
            if binding is None:
                binding = self._lookup_constant(name)
            value = binding.static if isinstance(binding, _Local) else binding
            if value is None:
                raise _error("unsupported", f"constant initializer has no static value for '{name}'", expression.site)
            return value
        if kind == "group":
            return self._evaluate(expression.children[0], environment, depth + 1)
        if kind == "unary":
            operand = self._evaluate(expression.children[0], environment, depth + 1)
            return _StaticValue("bool", not operand.value)
        if kind == "binary" and name in {"&&", "||"}:
            left = self._evaluate(expression.children[0], environment, depth + 1)
            if name == "&&" and not left.value:
                return _StaticValue("bool", False)
            if name == "||" and left.value:
                return _StaticValue("bool", True)
            return self._evaluate(expression.children[1], environment, depth + 1)
        depth += 1
        if kind == "call" and name != _SATURATING_SUB:
            function = self._function_body(name)
            inputs = {parameter.text: self._evaluate(child, environment, depth)
                      for (parameter, _), child in zip(function.parameters, expression.children, strict=True)}
            return self._evaluate_block(function.body, inputs, depth)
        left, right = expression.children
        first = self._evaluate(left, environment, depth).value
        second = self._evaluate(right, environment, depth).value
        if name == "==":
            return _StaticValue("bool", first == second)
        if name == "!=":
            return _StaticValue("bool", first != second)
        if name == "<=":
            return _StaticValue("bool", first <= second)
        if name == "<":
            return _StaticValue("bool", first < second)
        if name == ">=":
            return _StaticValue("bool", first >= second)
        if name == ">":
            return _StaticValue("bool", first > second)
        if ((name == "+" and first > MAX_STATIC_NAT - second)
                or (name == "*" and first != 0 and second > MAX_STATIC_NAT // first)):
            raise _error("limit", f"constant result exceeds {MAX_LITERAL_DIGITS} decimal digits", expression.site)
        result = _evaluate_nat_binary(name, first, second)
        if result is None:
            raise _nat_error(name, expression.site)
        return _StaticValue("Nat", result)

    def _evaluate_block(self, block: syntax.Block, environment: dict[str, _StaticValue], depth: int) -> _StaticValue:
        self._static_tick(block.site, depth)
        # This call owns the local bindings and follows only the selected exit.
        for binding in block.bindings:
            if isinstance(binding, syntax.Reassignment):
                raise _error("unsupported", "constant evaluation does not admit reassignment", binding.site)
            environment[binding.name.text] = self._evaluate(binding.value, environment, depth + 1)
        terminal = block.terminal
        if isinstance(terminal, syntax.Return):
            return self._evaluate(terminal.value, environment, depth + 1)
        condition = self._evaluate(terminal.condition, environment, depth + 1)
        return self._evaluate_block(terminal.then_branch if condition.value else terminal.else_branch,
                                    environment, depth + 1)

    def _block(self, block: syntax.Block, environment: dict[str, _Local], nesting: int,
               premises: _Premises = frozenset()) -> _CheckedExpression:
        if self.facts is not None:
            self.facts.enter_scope("block", block.site)
        try:
            return self._scoped_block(block, environment, nesting, premises)
        finally:
            if self.facts is not None:
                self.facts.leave_scope()

    def _scoped_block(self, block: syntax.Block, environment: dict[str, _Local], nesting: int,
                      premises: _Premises) -> _CheckedExpression:
        if nesting + len(block.bindings) > MAX_BLOCK_DEPTH:
            raise _error("limit", f"block or binding nesting exceeds {MAX_BLOCK_DEPTH}", block.site)
        extended = dict(environment)
        values: list[tuple[syntax.Binding | syntax.Constant, _CheckedExpression]] = []
        for binding in block.bindings:
            if isinstance(binding, syntax.Reassignment):
                selected = extended.get(binding.name.text) or self._lookup_constant(binding.name.text)
                if selected is None:
                    raise _error("name", f"unbound assignment target '{binding.name.text}'", binding.name.site)
                mode = "const" if selected.static is not None or selected.required_static else "immutable binding"
                raise _error("unsupported", f"cannot reassign {mode} '{binding.name.text}' in the pure prototype. "
                             "Declare a mutable local with 'var' in the wider HoldFast surface",
                             binding.name.site)
            if binding.name.text in extended:
                raise _error("name", f"duplicate local binding '{binding.name.text}'", binding.name.site)
            if isinstance(binding, syntax.Constant):
                local = self._constant(binding, extended, premises)
                extended[binding.name.text] = local
                if local.initializer is None:
                    raise RuntimeError("local constant lost its checked expression")
                values.append((binding, local.initializer))
                continue
            value = self._expression(binding.value, extended, premises)
            if binding.annotation is not None and binding.annotation != value.value_type:
                raise _error("type", f"local '{binding.name.text}' requires {binding.annotation}, "
                             f"but its initializer has type {value.value_type}", binding.site)
            symbol = self._declare(binding.name, "variable", f"{binding.name.text}: {value.value_type}",
                                   PureType(value.value_type),
                                   inferred=False if binding.annotation is not None else None)
            extended[binding.name.text] = _Local(value.value_type, symbol, initializer=value)
            values.append((binding, value))
        terminal = block.terminal
        if isinstance(terminal, syntax.Return):
            body = self._expression(terminal.value, extended, premises)
        else:
            condition = self._expression(terminal.condition, extended, premises)
            if condition.value_type != "bool":
                raise _error("type", "if condition must be bool", terminal.site)
            branch_depth = nesting + len(values) + 1
            if self.specialization_depth and condition.known_bool is not None:
                # The source definition has already checked both branches.
                branch, guard = ((terminal.then_branch, condition.when_true) if condition.known_bool
                                 else (terminal.else_branch, condition.when_false))
                body = self._block(branch, extended, branch_depth, premises | guard)
            else:
                then_branch = self._block(terminal.then_branch, extended, branch_depth,
                                          premises | condition.when_true)
                else_branch = self._block(terminal.else_branch, extended, branch_depth,
                                          premises | condition.when_false)
                if then_branch.value_type != else_branch.value_type:
                    raise _error("type", "if branches must have the same type", terminal.site)
                body = self._bounded_expression(
                    then_branch.value_type,
                    f"(if {condition.gallina} then {then_branch.gallina} else {else_branch.gallina})",
                    (condition, then_branch, else_branch), terminal.site,
                )
        for binding, value in reversed(values):
            body = self._bounded_expression(
                body.value_type, f"(let v_{binding.name.text} := {value.gallina} in {body.gallina})",
                (value, body), binding.site,
            )
        return body

    def _expression(self, expression: syntax.Expression,
                    environment: dict[str, _Local], premises: _Premises = frozenset()) -> _CheckedExpression:
        checked = self._checked_expression(expression, environment, premises)
        if self.facts is not None:
            self.facts.expression(expression.kind, expression.site, checked.value_type)
            if self.facts.collect_completion_options and expression.kind in {"nat", "bool"}:
                available = {**self.constants, **environment}
                candidates = tuple(local for local in available.values()
                                   if local.symbol is not None and local.value_type == checked.value_type)
                choices = tuple(local.symbol for local in candidates if local.symbol is not None)
                static = tuple(local.symbol for local in candidates if local.symbol is not None
                               and (local.required_static or local.static is not None))
                spelling = (cast("str", expression.value) if expression.kind == "nat"
                            else "true" if expression.value else "false")
                self.facts.literal_values(expression.site, spelling, checked.value_type, choices, static)
        return checked

    def _checked_expression(self, expression: syntax.Expression,
                            environment: dict[str, _Local], premises: _Premises) -> _CheckedExpression:
        kind, value, site = expression.kind, expression.value, expression.site
        if kind == "nat":
            literal = int(cast("str", value).replace("_", ""))
            return _CheckedExpression("Nat", _nat_term(literal), known_nat=literal, nat_lower_bound=literal)
        if kind == "bool":
            return _CheckedExpression("bool", _TRUE if value else _FALSE, known_bool=bool(value))
        if kind == "group":
            return self._expression(expression.children[0], environment, premises)
        name = cast("str", value)
        if kind == "name":
            local = environment.get(name) or self._lookup_constant(name)
            if local is None:
                raise _error("name", f"unbound value '{name}'", site)
            self._reference(local.symbol, site)
            if self.facts is not None and self.facts.collect_completion_options:
                available = {**self.constants, **environment}
                choices = tuple(candidate.symbol for candidate in available.values()
                                if candidate.symbol is not None and candidate.value_type == local.value_type
                                and (not (local.required_static or local.static is not None)
                                     or candidate.required_static or candidate.static is not None))
                self.facts.visible_values(site, choices)
            term = local.gallina if local.gallina is not None else f"v_{name}" if name in environment else f"c_{name}"
            defined = local.initializer or _CheckedExpression(local.value_type, term)
            if local.static is not None and local.value_type == "Nat":
                literal = int(local.static.value)
                return replace(defined, gallina=term, depth=1, known_nat=literal, nat_lower_bound=literal)
            if local.static is not None:
                return replace(defined, gallina=term, depth=1, known_bool=bool(local.static.value))
            return replace(defined, gallina=term, depth=1)
        # Budget retained specialized arguments before joining them. Short source arguments can expand.
        collected: list[_CheckedExpression] = []
        argument_bytes = 0
        for child in expression.children:
            child_premises = premises
            if collected and kind == "binary":
                if name == "&&":
                    child_premises |= collected[0].when_true
                elif name == "||":
                    child_premises |= collected[0].when_false
            argument = self._expression(child, environment, child_premises)
            argument_bytes += len(argument.gallina)
            if argument_bytes > MAX_OUTPUT_BYTES:
                raise _error("limit", "pure translation exceeds its output byte budget", site)
            collected.append(argument)
        arguments = tuple(collected)
        if kind == "call" and name == _SATURATING_SUB:
            if len(arguments) != 2:
                raise _error("type", f"'{name}' expects 2 arguments, got {len(arguments)}", site)
            if any(label is not None for label in expression.labels):
                raise _error("type", f"'{name}' takes positional arguments", site)
        elif kind == "call":
            signature = self._lookup_function(name)
            if signature is None:
                local = environment.get(name) or self._lookup_constant(name)
                if local is not None and (local.static is not None or local.required_static):
                    raise _error("type", f"constant '{name}' is a value and cannot be called", site)
                raise _error("name", f"unknown or forward function '{name}'; "
                             "only earlier declarations are callable", site)
            if len(arguments) != len(signature.parameters):
                raise _error("type", f"function '{name}' expects {len(signature.parameters)} arguments, "
                             f"got {len(arguments)}", site)
            labeled = False
            for index, (argument, (parameter, expected, symbol), label) in enumerate(
                    zip(arguments, signature.parameters, expression.labels, strict=True), start=1):
                if label is None:
                    if labeled:
                        raise _error("name", "positional arguments cannot follow a named argument", expression.children[index - 1].site)
                else:
                    labeled = True
                    if label.text != parameter:
                        raise _error("name", f"argument {index} to '{name}' must name parameter '{parameter}', "
                                     f"got '{label.text}'", label.site)
                    self._reference(symbol, label.site)
                if argument.value_type != expected:
                    raise _error("type", f"argument {index} to '{name}' must be {expected}, "
                                 f"got {argument.value_type}", site)
                if parameter in signature.const_parameters:
                    try:
                        self._require_static(expression.children[index - 1], environment)
                    except HoldFastError as error:
                        if self.decisions is not None:
                            self.decisions.refused(site, self._function_body(name).name, error)
                        raise
            self._reference(signature.symbol, site)
            if signature.const_parameters:
                try:
                    static_arguments = {parameter: self._static_value(source, environment)
                                        for (parameter, _, _), source in zip(signature.parameters, expression.children, strict=True)
                                        if parameter in signature.const_parameters}
                    closed_arguments = {key: value for key, value in static_arguments.items() if value is not None}
                    if len(closed_arguments) == len(static_arguments):
                        specialized = self._specialize(signature, arguments, closed_arguments, site)
                        if self.decisions is not None:
                            self.decisions.record("Specialized", site, self._function_body(name).name, "closed static inputs substituted; call eliminated")
                        return specialized
                except HoldFastError as error:
                    if self.decisions is not None:
                        self.decisions.refused(site, self._function_body(name).name, error)
                    raise
                if self.decisions is not None:
                    pending = ", ".join(key for key, value in static_arguments.items() if value is None)
                    self.decisions.record("SymbolicStaticArgument", site, self._function_body(name).name,
                                          f"call retained pending static parameter(s): {pending}")
            term = f"f_{name}"
            if arguments:
                term = "(" + term + " " + " ".join(argument.gallina for argument in arguments) + ")"
            return self._bounded_expression(signature.result, term, arguments, site)
        if kind == "unary":
            operand, = arguments
            if operand.value_type != "bool":
                raise _error("type", "'!' operand must be bool", site)
            checked = self._bounded_expression(
                "bool", f"(if {operand.gallina} then {_FALSE} else {_TRUE})", arguments, site,
            )
            return replace(checked, known_bool=None if operand.known_bool is None else not operand.known_bool,
                           when_true=operand.when_false, when_false=operand.when_true)
        left, right = arguments
        if name in {"&&", "||"}:
            if left.value_type != "bool" or right.value_type != "bool":
                raise _error("type", f"'{name}' operands must be bool", site)
            term = (f"(if {left.gallina} then {right.gallina} else {_FALSE})" if name == "&&"
                    else f"(if {left.gallina} then {_TRUE} else {right.gallina})")
            checked = self._bounded_expression("bool", term, arguments, site)
            operand_values = left.known_bool, right.known_bool
            if name == "&&":
                known_bool = False if False in operand_values else True if operand_values == (True, True) else None
                return replace(checked, known_bool=known_bool, when_true=left.when_true | right.when_true)
            known_bool = True if True in operand_values else False if operand_values == (False, False) else None
            return replace(checked, known_bool=known_bool, when_false=left.when_false | right.when_false)
        if name in _NAT_ARITHMETIC:
            if left.value_type != "Nat" or right.value_type != "Nat":
                raise _error("type", f"'{name}' operands must be Nat", site)
            return self._check_nat_binary(name, expression, environment, premises, left, right)
        if left.value_type != right.value_type:
            raise _error("type", f"'{name}' operands must have the same type", site)
        if name in {"<", "<=", ">", ">="}:
            if left.value_type != "Nat":
                raise _error("type", f"'{name}' operands must be Nat", site)
            operation = "ltb" if name in {"<", ">"} else "leb"
            if name in {">", ">="}:
                term = (f"(let holdfast_cmp_left := {left.gallina} in "
                        f"let holdfast_cmp_right := {right.gallina} in "
                        f"Corelib.Init.Nat.{operation} holdfast_cmp_right holdfast_cmp_left)")
            else:
                term = f"(Corelib.Init.Nat.{operation} {left.gallina} {right.gallina})"
        elif left.value_type == "Nat":
            term = f"(Corelib.Init.Nat.eqb {left.gallina} {right.gallina})"
        else:
            # User locals start with v_; these fresh binders evaluate operands once.
            term = (f"(let holdfast_eq_left := {left.gallina} in "
                    f"let holdfast_eq_right := {right.gallina} in "
                    "if holdfast_eq_left then holdfast_eq_right else "
                    f"(if holdfast_eq_right then {_FALSE} else {_TRUE}))")
        if name == "!=":
            term = f"(if {term} then {_FALSE} else {_TRUE})"
        checked = self._bounded_expression("bool", term, arguments, site)
        if left.value_type == "Nat":
            when_true, when_false = _comparison_premises(name, left.proof_term, right.proof_term)
            lhs, rhs = left.known_nat, right.known_nat
            if self.specialization_depth:
                if lhs is None:
                    lhs = self._try_guard_nat(expression.children[0], environment)
                if rhs is None and lhs is not None:
                    rhs = self._try_guard_nat(expression.children[1], environment)
            known_bool = None if lhs is None or rhs is None else {
                "<": lhs < rhs, "<=": lhs <= rhs, ">": lhs > rhs, ">=": lhs >= rhs,
                "==": lhs == rhs, "!=": lhs != rhs,
            }[name]
            return replace(checked, known_bool=known_bool, when_true=when_true, when_false=when_false)
        if left.known_bool is not None and right.known_bool is not None:
            return replace(checked, known_bool=(left.known_bool == right.known_bool) == (name == "=="))
        return checked

    def _try_guard_nat(self, expression: syntax.Expression, environment: dict[str, _Local]) -> int | None:
        if self.guard_evaluation_exhausted:
            return None
        work = self.static_work
        try:
            value = self._static_value(expression, environment)
        except HoldFastError as error:
            if error.kind == "limit":
                # Required static evaluation can still use its remaining work.
                self.static_work = work
                self.guard_evaluation_exhausted = True
            elif error.rule not in (syntax.DiagnosticRule.NAT_SUBTRACTION_BOUND, syntax.DiagnosticRule.NONZERO_DIVISOR):
                raise
            return None
        return None if value is None else int(value.value)

    def _check_nat_binary(
        self, op: str, expression: syntax.Expression, environment: dict[str, _Local],
        premises: _Premises, left: _CheckedExpression, right: _CheckedExpression,
    ) -> _CheckedExpression:
        if op == "-":
            lhs, rhs = left.proof_term, right.proof_term
            proven = (lhs == rhs or (right.known_nat is not None and left.nat_lower_bound >= right.known_nat)
                      or ("<=", rhs, lhs) in premises or ("<", rhs, lhs) in premises
                      or ("==", min(lhs, rhs), max(lhs, rhs)) in premises)
            if not proven:
                bound = self._static_value(expression.children[1], environment)
                if bound is not None:
                    proven = left.nat_lower_bound >= bound.value
                    if not proven:
                        actual = self._static_value(expression.children[0], environment)
                        proven = actual is not None and actual.value >= bound.value
            if not proven:
                raise _nat_error(op, expression.site)
        elif op in {"/", "%"}:
            zero, one, divisor = _nat_term(0), _nat_term(1), right.proof_term
            proven = (right.nat_lower_bound > 0 or ("<", zero, divisor) in premises
                      or ("<=", one, divisor) in premises
                      or ("==", min(one, divisor), max(one, divisor)) in premises
                      or ("!=", min(zero, divisor), max(zero, divisor)) in premises)
            if not proven:
                bound = self._static_value(expression.children[1], environment)
                if bound is None or bound.value == 0:
                    raise _nat_error(op, expression.site)
        known_nat = (_evaluate_nat_binary(op, left.known_nat, right.known_nat)
                     if left.known_nat is not None and right.known_nat is not None else None)
        if known_nat is not None and known_nat > MAX_STATIC_NAT:
            known_nat = None
        nat_lower_bound = known_nat or 0
        if op == "+":
            nat_lower_bound = min(MAX_STATIC_NAT, left.nat_lower_bound + right.nat_lower_bound)
        elif op == "*":
            nat_lower_bound = min(MAX_STATIC_NAT, left.nat_lower_bound * right.nat_lower_bound)
        operation = _NAT_ARITHMETIC[op]
        term = f"(Corelib.Init.Nat.{operation} {left.gallina} {right.gallina})"
        checked = self._bounded_expression("Nat", term, (left, right), expression.site)
        return replace(checked, known_nat=known_nat, nat_lower_bound=nat_lower_bound)

    def _specialize(self, signature: _Signature, arguments: tuple[_CheckedExpression, ...],
                    static_arguments: dict[str, _StaticValue], site: syntax.Site) -> _CheckedExpression:
        """Instantiate static binders while evaluating each runtime argument exactly once."""
        self.specialization_depth += 1
        if self.decisions is not None:
            self.decisions.expansions.append(syntax.Name(signature.name, site))
        previous_facts = self.facts
        self.facts = None
        try:
            self._static_tick(site, self.specialization_depth)
            environment: dict[str, _Local] = {}
            bindings: list[tuple[str, _CheckedExpression]] = []
            for (parameter, value_type, _), argument in zip(signature.parameters, arguments, strict=True):
                value = static_arguments.get(parameter)
                if value is not None:
                    environment[parameter] = _Local(value_type, None, value, True, self._literal(value))
                else:
                    fresh = f"holdfast_arg_{self.fresh_argument}"
                    self.fresh_argument += 1
                    bindings.append((fresh, argument))
                    environment[parameter] = _Local(value_type, None, gallina=fresh)
            body = self._block(self._function_body(signature.name).body, environment, 1)
            for fresh, argument in reversed(bindings):
                body = self._bounded_expression(
                    body.value_type, f"(let {fresh} := {argument.gallina} in {body.gallina})",
                    (argument, body), site,
                )
            return body
        finally:
            if self.decisions is not None:
                self.decisions.expansions.pop()
            self.facts = previous_facts
            self.specialization_depth -= 1


def gallina_module_name(name: str) -> str:
    """Encode an ASCII HoldFast module path injectively as a standalone Gallina identifier."""
    if "_" in name:
        return "HoldFastEncoded_" + name.encode("ascii").hex()
    return "HoldFast_" + name.replace(".", "_")


def _translate(source: bytes, module: syntax.Module, facts: Facts | None = None, *,
               elaborator: _Elaborator | None = None, trace: Recorder | None = None) -> Translation:
    elaborator = _Elaborator(facts) if elaborator is None else elaborator
    return _emit_module(source, module, elaborator.declaration, trace=trace)


def _emit_module(source: bytes, module: syntax.Module,
                 define: Callable[[syntax.Function | syntax.Constant], str], *,
                 trace: Recorder | None = None) -> Translation:
    """Bind each emission to the current bytes and charge every definition in order."""
    name = module.name.text
    emitted_module = gallina_module_name(name)
    # REUSE-IgnoreStart
    header = ("(* SPDX-License-Identifier: Apache-2.0 *)\n"
              # REUSE-IgnoreEnd
              f"(* HoldFast pure prototype: unqualified. Source SHA256: {sha256_bytes(source)} *)\n"
              "From Corelib Require Import Init.Datatypes Init.Nat.\n\n"
              f"Module {emitted_module}.\n\n")
    footer = f"\n\nEnd {emitted_module}.\n"
    output_bytes = len(header) + len(footer)
    if output_bytes > MAX_OUTPUT_BYTES:
        raise _error("limit", "pure translation exceeds its output byte budget", module.name.site)
    definitions: list[str] = []
    for declaration in module.declarations:
        if trace is None:
            definition = define(declaration)
        else:
            kind = "constant" if isinstance(declaration, syntax.Constant) else "function"
            with trace.declaration(declaration.name.text, kind,
                                   declaration.name.site.line, declaration.name.site.column):
                definition = define(declaration)
        # ASCII identifiers and omitted comments keep output ASCII. Budget separators and footer before another definition.
        output_bytes += len(definition) + (2 if definitions else 0)
        if output_bytes > MAX_OUTPUT_BYTES:
            raise _error("limit", "pure translation exceeds its output byte budget", declaration.name.site)
        definitions.append(definition)
    gallina = header + "\n\n".join(definitions) + footer
    return Translation(name, gallina)


def parse_module(source: bytes, *, trace: Recorder | None = None) -> syntax.Module:
    """Parse and decode pure HoldFast source through the Rocq-extracted checked parser."""
    checked = import_module("toolchain.parser_checked")
    if trace is None:
        return syntax.decode(source, checked.parse_checked(source))
    with trace.span("checked-parse"):
        parsed = checked.parse_checked(source)
    with trace.span("syntax-decode"):
        return syntax.decode(source, parsed)


def _facts_for_module(source: bytes, module: syntax.Module, *, syntax_tree: bool = False,
                      completion_options: bool = False) -> Facts:
    declaration_sites = {declaration.name.site: declaration.site for declaration in module.declarations}
    facts = Facts(source, declaration_sites, expression_types=syntax_tree,
                  completion_options=completion_options)
    facts.enter_scope("module", module.name.site)
    return facts


def _check_parsed(source: bytes, module: syntax.Module, *, lint: bool) -> CheckedSource:
    facts = _facts_for_module(source, module) if lint else None
    elaborator = _Elaborator(facts, lint_facts=lint)
    translation = _translate(source, module, elaborator=elaborator)
    return CheckedSource(source, module, translation, facts, elaborator.lint_error)


def check_source(source: bytes, *, lint: bool = False) -> CheckedSource:
    """Check one exact source snapshot and optionally retain bounded lint facts."""
    return _check_parsed(source, parse_module(source), lint=lint)


def translate(source: bytes, *, trace: Recorder | None = None) -> Translation:
    """Validate the complete bounded source through the Rocq-extracted checked parser."""
    if trace is None:
        return _translate(source, parse_module(source))
    with trace.span("compile"):
        trace.counter("source_bytes", len(source))
        with trace.span("parse"):
            module = parse_module(source, trace=trace)
        with trace.span("elaborate-and-emit"):
            translated = _translate(source, module, trace=trace)
        trace.counter("gallina_bytes", len(translated.gallina.encode("utf-8")))
    return translated


def evaluate(source: bytes, expression: str, value_type: ValueType | None = None) -> StaticEvaluation:
    """Check the source and evaluate one closed constant with the bounded static evaluator.
    Omit the result type to infer it from the expression.
    [Playground contract](../../docs/tooling/playground.md#browser-behavior)
    """
    elaborator = _Elaborator()
    _translate(source, parse_module(source), elaborator=elaborator)
    return _evaluate_probe(elaborator, expression, value_type)


def _evaluate_probe(elaborator: _Elaborator, expression: str, value_type: ValueType | None) -> StaticEvaluation:
    if value_type is not None and value_type not in {"Nat", "bool"}:
        raise HoldFastError("type", 1, 1, "expression: expected Nat or bool result type")
    try:
        raw = expression.encode("utf-8")
    except UnicodeEncodeError as error:
        raise HoldFastError("encoding", 1, 1, "expression: invalid Unicode text") from error
    if len(raw) > 4096:
        raise HoldFastError("limit", 1, 1, "expression: exceeds 4096 UTF-8 bytes")
    # The parser requires a type even when only the initializer's inferred type is requested.
    prefix = f"module Playground;\npublic const {value_type or 'Nat'} __holdfast_console_result =\n".encode()
    probe = prefix + raw + b"\n;"
    try:
        parsed = parse_module(probe)
    except HoldFastError as error:
        lines = expression.replace("\r\n", "\n").replace("\r", "\n").split("\n")
        line = max(1, error.line - 2)
        column = error.column if line <= len(lines) else len(lines[-1]) + 1
        line = min(line, len(lines))
        column = min(column, len(lines[line - 1]) + 1)
        raise HoldFastError(error.kind, line, column,
                        f"expression: {error.message}") from error
    if (len(parsed.declarations) != 1
            or not isinstance(parsed.declarations[0], syntax.Constant)
            or parsed.declarations[0].name.text != "__holdfast_console_result"):
        raise HoldFastError("syntax", 1, 1, "expression: expected exactly one constant initializer")
    try:
        _, result = elaborator._initializer(parsed.declarations[0].value, {}, frozenset(), value_type)
    except HoldFastError as error:
        # A refusal points to the console invocation even when evaluation reaches earlier function code.
        raise HoldFastError(error.kind, 1, 1,
                        f"expression: {error.message}") from error
    if result is None:
        raise HoldFastError("unsupported", 1, 1, "expression: expression must be closed and static")
    return StaticEvaluation(result.value_type, result.value)


def inspect_source(source: bytes, *, syntax_tree: bool = False,
                   completion_options: bool = False) -> dict[str, object]:
    """Return diagnostic resolution facts only after a complete successful pure check."""
    response = None
    if syntax_tree:
        response = import_module("toolchain.parser_checked").parse_checked(source)
        module = syntax.decode(source, response)
    else:
        module = parse_module(source)
    facts = _facts_for_module(source, module, syntax_tree=syntax_tree, completion_options=completion_options)
    _translate(source, module, facts)
    result = facts.result(expression_types=syntax_tree)
    if response is not None:
        result["syntax"] = response
    return result


def translate_ast(source: bytes, response: object) -> Translation:
    """Decode native located syntax and use the common checker/emitter, with no fallback."""
    return _translate(source, syntax.decode(source, response))
