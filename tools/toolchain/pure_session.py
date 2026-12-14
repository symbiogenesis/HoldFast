# SPDX-License-Identifier: Apache-2.0
"""Incremental queries for the [source-ordered pure compiler](../../docs/tooling/pure-prototype.md#source-fragment)."""

from dataclasses import dataclass

import toolchain as pure
from toolchain import ast, facts

type _Declaration = ast.Function | ast.Constant


@dataclass(frozen=True)
class _State:
    work: int
    guard_exhausted: bool
    fresh: int
    constants: int
    boundary: facts.ResolutionBoundary | None

    @classmethod
    def capture(cls, checker: pure._Elaborator) -> _State:
        return cls(checker.static_work, checker.guard_evaluation_exhausted, checker.fresh_argument,
                   len(checker.constants), None if checker.facts is None else checker.facts.boundary())


@dataclass(frozen=True)
class _Definition:
    declaration: _Declaration
    gallina: str
    binding: pure._Signature | pure._Local
    reads: frozenset[pure._Dependency]
    before: _State
    after: _State

    def replay(self, checker: pure._Elaborator, current: _Declaration, sites: dict[ast.Site, ast.Site],
               previous: facts.Resolution | None, same_constants: bool) -> bool:
        name = current.name.text
        if name in checker.functions or name in checker.constants:
            return False
        work = self.before.work - self.after.work
        fresh = self.after.fresh - self.before.fresh
        # An optional guard can roll back its work on exhaustion. A different budget
        # may let it succeed, changing which branch gets specialized.
        if (checker.static_work < work or checker.guard_evaluation_exhausted != self.before.guard_exhausted
                or (self.before.guard_exhausted != self.after.guard_exhausted and checker.static_work != self.before.work)
                or (fresh and checker.fresh_argument != self.before.fresh)):
            return False
        if checker.facts is not None:
            if previous is None or self.before.boundary is None or self.after.boundary is None:
                raise RuntimeError("missing resolver decisions")
            if (previous.collect_completion_options
                    and (not same_constants or self.before.constants != len(checker.constants))):
                return False
            if not checker.facts.replay(previous, self.before.boundary, self.after.boundary, sites):
                return False

        checker.static_work -= work
        checker.guard_evaluation_exhausted = self.after.guard_exhausted
        checker.fresh_argument += fresh
        if isinstance(self.binding, pure._Signature):
            if not isinstance(current, ast.Function):
                raise TypeError("expected function declaration")
            checker.functions[name] = self.binding, current
        else:
            checker.constants[name] = self.binding
        return True


@dataclass(frozen=True)
class _Revision:
    name: str
    limits: tuple[int, ...]
    definitions: tuple[_Definition, ...]
    resolutions: facts.Resolution | None


def _compile(source: bytes, module: ast.Module, previous: _Revision | None,
             resolutions: facts.Facts | None = None) -> tuple[pure.Translation, pure._Elaborator, _Revision]:
    limits = (pure.MAX_STATIC_WORK, pure.MAX_STATIC_DEPTH, pure.MAX_STATIC_NAT, pure.MAX_LITERAL_DIGITS,
              pure.MAX_BLOCK_DEPTH, pure.MAX_EXPRESSION_DEPTH, pure.MAX_OUTPUT_BYTES)
    if resolutions is not None:
        limits += (facts.MAX_SYMBOLS, facts.MAX_OCCURRENCES, facts.MAX_COMPLETION_OPTIONS,
                   int(resolutions.collect_completion_options))
    if previous is not None and (previous.name != module.name.text or previous.limits != limits):
        previous = None
    prior = {} if previous is None else {item.declaration.name.text: item for item in previous.definitions}
    prior_facts = None if previous is None else previous.resolutions
    reads: set[pure._Dependency] = set()
    checker = pure._Elaborator(resolutions, reads=reads)
    definitions: list[_Definition] = []
    unchanged: set[pure._Dependency] = set()
    same_constants = True

    def define(declaration: _Declaration) -> str:
        nonlocal same_constants
        name = declaration.name.text
        old = prior.get(name)
        sites = None if old is None else ast.match_syntax(old.declaration, declaration, locate=resolutions is not None)
        before = definitions[-1].after if definitions else _State.capture(checker)
        if (old is not None and sites is not None and old.reads <= unchanged
                and old.replay(checker, declaration, sites, prior_facts, same_constants)):
            gallina, dependencies = old.gallina, old.reads
        else:
            reads.clear()
            gallina = checker.declaration(declaration)
            dependencies = frozenset(reads)

        # Only earlier, still available results can satisfy the next declaration's reads.
        # A different implementation can publish the same signature or constant.
        if isinstance(declaration, ast.Function):
            binding = checker.functions[name][0]
            if sites is not None:
                unchanged.add(("body", name))
        else:
            binding = checker.constants[name]
            # Completions enumerate even otherwise unread constants. Their absolute
            # symbol IDs and the count at the replay point also rule out removals.
            if (old is None or not isinstance(old.binding, pure._Local)
                    or old.binding.symbol != binding.symbol or old.binding.value_type != binding.value_type):
                same_constants = False
        if old is not None and old.binding == binding:
            unchanged.add(("binding", name))
        definitions.append(_Definition(declaration, gallina, binding, dependencies, before, _State.capture(checker)))
        return gallina

    translation = pure._emit_module(source, module, define)
    frozen = None if resolutions is None else resolutions.freeze_resolution()
    return translation, checker, _Revision(module.name.text, limits, tuple(definitions), frozen)


class PureSession:
    """One sequential caller's last successful check and last resolver inspection.

    Parse each request's exact bytes, then validate declaration reads in source
    order. Never return retained mutable state or publish an unfinished revision.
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
