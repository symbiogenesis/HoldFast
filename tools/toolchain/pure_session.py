# SPDX-License-Identifier: Apache-2.0
"""Incremental queries for the [source-ordered pure compiler](../../docs/tooling/pure-prototype.md#source-fragment)."""

from dataclasses import dataclass

import toolchain as pure
from toolchain import ast, facts

type _Declaration = ast.Function | ast.Constant


@dataclass(frozen=True)
class _Definition:
    declaration: _Declaration
    gallina: str
    binding: pure._Signature | pure._Local
    static_work: int
    guard_evaluation_exhausted: bool
    fresh_argument: int
    boundary: facts.ResolutionBoundary | None


@dataclass(frozen=True)
class _Revision:
    name: ast.Name
    limits: tuple[int, ...]
    definitions: tuple[_Definition, ...]
    resolutions: facts.Resolution | None

    def prefix(self, module: ast.Module, limits: tuple[int, ...],
               resolutions: facts.Facts | None) -> tuple[_Definition, ...]:
        if self.name != module.name or self.limits != limits:
            return ()
        if (self.resolutions is None) != (resolutions is None):
            return ()
        if (self.resolutions is not None and resolutions is not None
                and self.resolutions.collect_completion_options != resolutions.collect_completion_options):
            return ()
        count = 0
        for old, current in zip(self.definitions, module.declarations, strict=False):
            if old.declaration != current:
                break
            count += 1
        return self.definitions[:count]


def _compile(source: bytes, module: ast.Module, previous: _Revision | None,
             resolutions: facts.Facts | None = None) -> tuple[pure.Translation, pure._Elaborator, _Revision]:
    limits = (pure.MAX_STATIC_WORK, pure.MAX_STATIC_DEPTH, pure.MAX_STATIC_NAT, pure.MAX_LITERAL_DIGITS,
              pure.MAX_BLOCK_DEPTH, pure.MAX_EXPRESSION_DEPTH, pure.MAX_OUTPUT_BYTES)
    if resolutions is not None:
        limits += (facts.MAX_SYMBOLS, facts.MAX_OCCURRENCES, facts.MAX_COMPLETION_OPTIONS)
    prefix = () if previous is None else previous.prefix(module, limits, resolutions)
    checker = pure._Elaborator(resolutions)
    if prefix:
        # A definition adds exactly one binding. Keep linear storage even for long modules.
        for item in prefix:
            name = item.declaration.name.text
            if isinstance(item.binding, pure._Signature):
                checker.functions[name] = item.binding
            else:
                checker.constants[name] = item.binding
        last = prefix[-1]
        checker.static_work = last.static_work
        checker.guard_evaluation_exhausted = last.guard_evaluation_exhausted
        checker.fresh_argument = last.fresh_argument
        if resolutions is not None:
            if previous is None or previous.resolutions is None or last.boundary is None:
                raise RuntimeError("missing resolver prefix")
            resolutions.inherit(previous.resolutions, last.boundary)

    definitions: list[_Definition] = []

    def define(declaration: _Declaration) -> str:
        if len(definitions) < len(prefix):
            item = prefix[len(definitions)]
        else:
            gallina = checker.declaration(declaration)
            name = declaration.name.text
            binding = checker.functions[name] if isinstance(declaration, ast.Function) else checker.constants[name]
            item = _Definition(declaration, gallina, binding, checker.static_work,
                               checker.guard_evaluation_exhausted, checker.fresh_argument,
                               None if resolutions is None else resolutions.boundary())
        definitions.append(item)
        return item.gallina

    translation = pure._emit_module(source, module, define)
    frozen = None if resolutions is None else resolutions.freeze_resolution()
    return translation, checker, _Revision(module.name, limits, tuple(definitions), frozen)


class PureSession:
    """One sequential caller's last successful check and last resolver inspection.

    Each request parses and decodes its exact bytes. Only the common prefix of
    located declarations has identical inputs, including all earlier bindings.
    Never return retained mutable state or publish an unfinished revision.
    """

    def __init__(self) -> None:
        self._checked: _Revision | None = None
        self._inspected: _Revision | None = None

    def translate(self, source: bytes) -> pure.Translation:
        translation, _, self._checked = _compile(source, pure.parse_module(source), self._checked)
        return translation

    def evaluate(self, source: bytes, expression: str, value_type: ast.ValueType) -> pure.StaticEvaluation:
        _, checker, self._checked = _compile(source, pure.parse_module(source), self._checked)
        return pure._evaluate_probe(checker, expression, value_type)

    def inspect(self, source: bytes, *, syntax_tree: bool = False,
                completion_options: bool = False) -> dict[str, object]:
        """Return detached resolution facts. Full exports check every syntax and scope link afresh."""
        if syntax_tree:
            return pure.inspect_source(source, syntax_tree=True, completion_options=completion_options)
        module = pure.parse_module(source)
        resolutions = pure._facts_for_module(source, module, completion_options=completion_options)
        _, _, revision = _compile(source, module, self._inspected, resolutions)
        result = resolutions.result()
        self._inspected = revision
        return result
