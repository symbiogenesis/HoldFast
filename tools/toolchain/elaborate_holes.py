# SPDX-License-Identifier: Apache-2.0
"""Report open goals from a diagnostic-only mathematical elaboration."""

from contextvars import ContextVar
from dataclasses import dataclass
from typing import TYPE_CHECKING, Literal, cast

from toolchain.ast import HoldFastError, Site
from toolchain.elaborate_types import _SORT, Node, _Binding, _IntSpec, _Meta, _Term

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator

MAX_HOLES = 128
MAX_GOAL_BYTES = 65_536
MAX_CHECKED_ASSERTIONS = 128
MAX_BRANCH_FACTS = 128
MAX_ASSERTION_COMPARISON_BYTES = 16_384
_UNREACHED = "Checking did not reach this site"
_EMPTY = "Empty local context"
_CONTEXT_LIMIT = "Local context exceeds the diagnostic budget"


type ClauseRole = Literal["precondition", "postcondition", "loop-invariant-entry",
                          "loop-invariant-maintenance", "decreases-termination", "representability", "assertion"]


@dataclass(frozen=True)
class FailedClause:
    error: HoldFastError
    checker: _Elaborator
    role: ClauseRole
    span: tuple[int, int]
    goal: _Term
    hypotheses: tuple[_Term, ...]
    environment: dict[str, _Binding]
    arithmetic: tuple[str, _IntSpec, _Term] | None
    operation: tuple[int, int] | None
    clause_name: str | None = None
    imported: tuple[str, int] | None = None

    def _provider_site(self) -> tuple[str, bytes, Node] | None:
        if self.imported is None:
            return None
        symbol, index = self.imported
        requirements = self.checker.callable_preconditions.get(symbol)
        if requirements is None or not 0 <= index < len(requirements):
            return None
        # Each import shares the [provider's conditions](elaborate_declarations.py)
        # with its callers. Only the defining module holds the authored sites.
        matches = []
        for module, provider in self.checker.available_modules.items():
            sites = provider.precondition_sites.get(symbol)
            if (provider.callable_preconditions.get(symbol) is requirements
                    and sites is not None and len(sites) == len(requirements)):
                matches.append((module, provider.protocol.source, sites[index]))
        return matches[0] if len(matches) == 1 else None

    def provider_requirement(self) -> tuple[str, bytes, int, int] | None:
        """Locate a resolved imported requirement without applying its span to the caller's bytes."""
        site = self._provider_site()
        if site is None:
            return None
        module, source, node = site
        start, end = cast("list[int]", node["span"])
        return module, source, start, end

    def authored_name(self) -> str | None:
        if self.imported is None:
            return self.clause_name
        site = self._provider_site()
        return _clause_name(site[2]) if site is not None else None


def _clause_name(node: Node) -> str | None:
    label = node.get("name") if node.get("kind") == "contract" else None
    return cast("str", label["text"]) if isinstance(label, dict) else None


# A speculative proof can fail and be retried. Only consume the observation if
# the identical exception reaches the outer diagnostic boundary.
clause_observer: ContextVar[list[FailedClause] | None] = ContextVar("clause_observer", default=None)


@dataclass(frozen=True)
class WordClause:
    """Resolved operands and ordered premises at an emitted word equation."""

    checker: _Elaborator
    span: tuple[int, int]
    goal: _Term
    hypotheses: tuple[_Term, ...]
    environment: dict[str, _Binding]
    arithmetic: tuple[str, _IntSpec, _Term]
    export: str
    statement: str


word_observer: ContextVar[list[WordClause] | None] = ContextVar("word_observer", default=None)


def observe_clause(checker: _Elaborator, error: HoldFastError, role: ClauseRole, node: Node,
                   goal: _Term, environment: dict[str, _Binding], *, extra: tuple[_Term, ...] = (),
                   arithmetic: tuple[str, _IntSpec, _Term] | None = None, operation: Node | None = None,
                   imported: tuple[str, int] | None = None) -> None:
    observer = clause_observer.get()
    if observer is not None and error.kind in {"type", "limit"}:
        start, end = cast("list[int]", node["span"])
        operation_span = None
        if operation is not None:
            first, last = cast("list[int]", operation["span"])
            operation_span = first, last
        observer[:] = [FailedClause(error, checker, role, (start, end), goal,
                                    (*checker.active_facts, *extra), environment.copy(), arithmetic, operation_span,
                                    _clause_name(node), imported)]


@dataclass(frozen=True)
class HoleGoal:
    name: str
    line: int
    column: int
    status: str
    expected: str | None
    context: str

    def describe(self) -> str:
        goal = f"expected {self.expected}" if self.expected is not None else "expected type unavailable"
        return f"{self.name} {self.status} at {self.line}:{self.column}, {goal}. {self.context}"


@dataclass(frozen=True)
class AssertionGoal:
    expected: str
    context: str
    status: str = "unresolved"


class AssertionGoalError(HoldFastError):
    def __init__(self, failure: HoldFastError, goal: AssertionGoal, branch_facts: tuple[str, ...] | None) -> None:
        super().__init__(failure.kind, failure.line, failure.column, failure.message)
        self.goal = goal
        self.source_span = failure.source_span
        self.refuted_values: tuple[str, str] | None = None
        self.branch_facts = branch_facts


@dataclass(frozen=True)
class CheckedAssertion:
    site: Site
    expected: str
    branch_facts: tuple[str, ...]


class AssertionInspection:
    def __init__(self, elaborator: _Elaborator) -> None:
        self.renderer = HoleInspection(elaborator, budget=MAX_ASSERTION_COMPARISON_BYTES)
        self.assertions: dict[int, CheckedAssertion | None] = {}

    def observe(self, start: int, goal: _Term, environment: dict[str, _Binding]) -> None:
        if start in self.assertions:
            if self.assertions[start] is None:
                return
        elif len(self.assertions) >= MAX_CHECKED_ASSERTIONS:
            return
        checker = self.renderer.elaborator
        snapshot = None
        if self.renderer.remaining > 0 and len(checker.active_facts) <= MAX_BRANCH_FACTS:
            saved_work = checker.work
            checker.work = MAX_ASSERTION_COMPARISON_BYTES
            try:
                names = self.renderer._names(environment)

                def rendered(term: _Term) -> str:
                    chunks: list[str] = []
                    self.renderer._term(chunks, term, names)
                    return "".join(chunks)

                expected = rendered(goal)
                branches = tuple(rendered(fact) for fact in checker.active_facts)
                snapshot = CheckedAssertion(checker.protocol.sites.at(start), expected, branches)
            except (HoldFastError, RecursionError):
                self.renderer.remaining = 0
            finally:
                checker.work = saved_work
        if start not in self.assertions:
            self.assertions[start] = snapshot
        elif self.assertions[start] != snapshot:
            self.assertions[start] = None

    def finish(self) -> tuple[CheckedAssertion, ...]:
        return tuple(snapshot for _, snapshot in sorted(self.assertions.items()) if snapshot is not None)


class OpenGoalsError(HoldFastError):
    def __init__(self, goals: tuple[HoleGoal, ...], stopped: HoldFastError | None) -> None:
        first = goals[0]
        message = "\n".join(goal.describe() for goal in goals)
        if stopped is None:
            super().__init__("inference", first.line, first.column, message)
        else:
            super().__init__(stopped.kind, stopped.line, stopped.column,
                             f"{stopped.message} at {stopped.line}:{stopped.column}\n{message}")
        self.goals = goals
        self.stopped = stopped


class HoleInspection:
    def __init__(self, elaborator: _Elaborator, *, budget: int | None = None) -> None:
        self.elaborator = elaborator
        self.observations: dict[int, tuple[str | None, str]] = {}
        self.pending_types: dict[int, tuple[int, _Meta, dict[int, str]]] = {}
        self.placeholders: dict[int, str] = {}
        limit = MAX_GOAL_BYTES if budget is None else budget
        self.remaining = limit - len(elaborator.protocol.holes) * max(len(_EMPTY), len(_UNREACHED))

    def _write(self, chunks: list[str], text: str) -> None:
        self.remaining -= len(text.encode("utf-8"))
        if self.remaining < 0:
            raise self.elaborator.fail("limit", "named-hole context exceeds the diagnostic budget")
        chunks.append(text)

    def _term(self, chunks: list[str], term: _Term, names: dict[int, str]) -> None:
        checker = self.elaborator
        term = checker.resolve(term)
        if term.kind == "var":
            index = cast("int", term.value)
            self._write(chunks, names.get(index, self.placeholders.get(index, f"#{index}")))
        elif term.kind in {"const", "nat"}:
            self._write(chunks, str(term.value))
        elif term.kind == "bool":
            self._write(chunks, "true" if term.value else "false")
        elif term.kind == "app":
            head, args = checker.spine(term)
            self._term(chunks, head, names)
            self._args(chunks, args, names)
        else:
            self._write(chunks, term.kind)
            if term.value != "":
                self._write(chunks, f"[{term.value}]")
            if term.args:
                self._args(chunks, term.args, names)

    def proof_comparison(self, goal: _Term, other: _Term, environment: dict[str, _Binding], *,
                         missing: bool) -> str:
        """Render both sides together, without spending any remaining proof search work."""
        checker = self.elaborator
        saved_work = checker.work
        checker.work = MAX_ASSERTION_COMPARISON_BYTES
        try:
            names = self._names(environment)
            chunks: list[str] = []
            self._write(chunks, ". Expected ")
            self._term(chunks, goal, names)
            self._write(chunks, ". Missing premise " if missing else ". Supplied ")
            self._term(chunks, other, names)
            return "".join(chunks)
        except (HoldFastError, RecursionError):
            return ""
        finally:
            checker.work = saved_work

    def _args(self, chunks: list[str], args: list[_Term] | tuple[_Term, ...], names: dict[int, str]) -> None:
        self._write(chunks, "(")
        for index, argument in enumerate(args):
            if index:
                self._write(chunks, ", ")
            self._term(chunks, argument, names)
        self._write(chunks, ")")

    def observe(self, node: Node, expected: _Term | None, environment: dict[str, _Binding],
                *, facts: tuple[_Binding, ...] = ()) -> _Binding:
        checker = self.elaborator
        start, end = cast("list[int]", node["span"])
        names = self._names(environment)
        chunks: list[str] = []
        domain = checker.resolve(expected) if expected is not None else checker.meta(_SORT, environment)
        if domain.kind != "meta":
            self._term(chunks, domain, names)
        goal = "".join(chunks) or None
        self.observations[start] = (goal, self._context(environment, facts, names))
        if domain.kind == "meta":
            index = cast("int", domain.value)
            self.pending_types[start] = (index, checker.metas[index], names)
        else:
            self.pending_types.pop(start, None)
        variable = checker.fresh(domain)
        self.placeholders[cast("int", variable.value)] = checker.protocol.source[start:end].decode("ascii")
        return _Binding(variable, domain)

    @staticmethod
    def _names(environment: dict[str, _Binding]) -> dict[int, str]:
        return {cast("int", binding.term.value): name for name, binding in environment.items()
                if binding.term.kind == "var"}

    def _context(self, environment: dict[str, _Binding], facts: tuple[_Binding, ...], names: dict[int, str],
                 *, branch_facts: list[str] | None = None) -> str:
        checker = self.elaborator
        chunks: list[str] = []

        def entry(label: str, value: _Term | None = None) -> None:
            self._write(chunks, ", " if chunks else "Context: ")
            self._write(chunks, label)
            if value is not None:
                self._term(chunks, value, names)

        for name, binding in environment.items():
            entry(f"{name}: ", binding.type)
            if binding.term.kind != "var":
                self._write(chunks, " = ")
                self._term(chunks, binding.term, names)
        for fact in checker.active_facts:
            entry("branch fact ")
            first = len(chunks)
            self._term(chunks, fact, names)
            if branch_facts is not None:
                branch_facts.append("".join(chunks[first:]))
        for proof in facts:
            entry("hypothesis ", proof.type)
        for name, (mode, owner, fields) in checker.local_borrows.items():
            entry(f"{name}: {mode} loan of {'.'.join((owner, *fields))}")
        for name, owner in checker.slice_views.items():
            entry(f"{name}: view of {owner}")
        for name in sorted(checker.uninitialized_out_params):
            entry(f"{name}: awaiting initialization")
        if checker.current_return_type is not None:
            entry("return ", checker.current_return_type)
        return "".join(chunks) or _EMPTY

    def assertion_error(self, failure: HoldFastError, expected: _Term, environment: dict[str, _Binding],
                        facts: tuple[_Binding, ...]) -> HoldFastError:
        self.remaining -= len(_CONTEXT_LIMIT)
        names = self._names(environment)
        chunks: list[str] = []
        try:
            self._term(chunks, expected, names)
        except HoldFastError:
            return failure
        try:
            branches = [] if (self.elaborator.assertion_inspection is not None
                              and len(self.elaborator.active_facts) <= MAX_BRANCH_FACTS) else None
            context = self._context(environment, facts, names, branch_facts=branches)
        except HoldFastError:
            context = _CONTEXT_LIMIT
            branches = None
        goal = "".join(chunks)
        comparison = (tuple(branches) if branches is not None
                      and len(goal.encode("utf-8")) + sum(len(fact.encode("utf-8")) for fact in branches)
                      <= MAX_ASSERTION_COMPARISON_BYTES else None)
        error = AssertionGoalError(failure, AssertionGoal(goal, context), comparison)
        if failure.kind == "type":
            checker = self.elaborator
            try:
                if (equation := checker._extract_equality(expected)) is not None:
                    left, right = (checker.whnf(operand) for operand in equation[1:])
                    if left.kind == right.kind and left.kind in {"nat", "int", "bool", "char"} and left.value != right.value:
                        error.refuted_values = str(left.value), str(right.value)
            except HoldFastError:
                # Normalization has the same bound as elaboration. An open goal survives exhaustion.
                pass
        if failure.source_span is not None and clause_observer.get() is not None:
            observe_clause(self.elaborator, error, "assertion", {"span": list(failure.source_span)},
                           expected, environment, extra=tuple(f.type for f in facts))
        return error

    def _resolved_types(self) -> None:
        checker = self.elaborator
        for start, (index, record, names) in self.pending_types.items():
            # Backtracking can discard a meta and reuse its index for another judgment.
            if index < len(checker.metas) and checker.metas[index] is record and record.solution is not None:
                chunks: list[str] = []
                self._term(chunks, record.solution, names)
                self.observations[start] = ("".join(chunks), self.observations[start][1])
        self.pending_types.clear()

    def refusal(self, declarations: list[Node]) -> OpenGoalsError:
        checker = self.elaborator
        stopped: HoldFastError | None = None
        try:
            for declaration in declarations:
                checker.declaration(declaration)
                self._resolved_types()
        except HoldFastError as error:
            stopped = error
        source = checker.protocol.source
        goals: list[HoleGoal] = []
        for start, node in sorted(checker.protocol.holes.items()):
            end = cast("list[int]", node["span"])[1]
            site = checker.protocol.sites.at(start)
            status = "unresolved"
            if start in self.observations:
                expected, context = self.observations[start]
            else:
                expected, context = None, _UNREACHED
                if stopped is not None and stopped.kind in {"unsupported", "limit", "timeout"}:
                    status = stopped.kind
            goals.append(HoleGoal(source[start:end].decode("ascii"), site.line, site.column, status, expected, context))
        return OpenGoalsError(tuple(goals), stopped)
