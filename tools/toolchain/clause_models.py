# SPDX-License-Identifier: Apache-2.0
"""Search failed elaborator obligations without trusting search, the solver or its model."""

import itertools
import subprocess
from collections.abc import Iterator
from pathlib import Path
from typing import cast

from toolchain import smt_trial
from toolchain.ast import HoldFastError
from toolchain.elaborate_holes import FailedClause, HoleInspection, WordClause
from toolchain.elaborate_types import _BOOL, _NAT, _int_term, _Term, _term
from toolchain.hashing import file_sha256

type Object = dict[str, object]
_MAX_VARIABLES = 8
_COMPARISONS = {"lt": "<", "le": "<=", "gt": ">", "ge": ">=", "eq": "==", "ne": "!="}


def _predicate(clause: FailedClause | WordClause, term: _Term) -> _Term:
    checker = clause.checker
    equation = checker._extract_equality(term)
    if equation is not None and equation[0] == _BOOL and checker.whnf(equation[2]) == _term("bool", value=1):
        return equation[1]
    return term


def residual(clause: FailedClause | WordClause) -> tuple[str, list[str]]:
    """Use the same resolved binders and term printer as hole inspection."""
    checker = clause.checker
    renderer = HoleInspection(checker)
    names = {**checker.parameter_names, **renderer._names(clause.environment)}

    def render(term: _Term) -> str:
        chunks: list[str] = []
        if checker._parse_cmp_fact_shape(term) is not None:
            operator, operands = checker.spine(term)
            renderer._term(chunks, operator, names)
            renderer._args(chunks, [checker.whnf(operand) for operand in operands], names)
            return "".join(chunks)
        renderer._term(chunks, term, names)
        return "".join(chunks)

    goal = render(_predicate(clause, clause.goal))
    if clause.arithmetic is not None:
        op, spec, right = clause.arithmetic
        rhs = render(right)
        if op in {"/", "%"}:
            required = f"{rhs} != 0"
            if op == "/" and spec.signed:
                required += f" && ({goal} != {spec.min_val} || {rhs} != -1)"
            goal = required
        else:
            goal = f"{spec.min_val} <= ({goal} {op} {rhs}) <= {spec.max_val}"
    hypotheses = [render(_predicate(clause, fact)) for fact in clause.hypotheses]
    return goal, list(dict.fromkeys(hypotheses))


def _query(solver: Path, script: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run([str(solver), "-in", "-smt2"], input=script, text=True, encoding="utf-8",
                          capture_output=True, timeout=3, check=False)


class UnsupportedModelError(ValueError):
    """A free variable falls outside the supported scalar domain."""


class _Model:
    def __init__(self, clause: FailedClause | WordClause) -> None:
        self.clause = clause
        self.checker = checker = clause.checker
        self.goal = clause.goal
        terms = [clause.goal, *clause.hypotheses]
        if clause.arithmetic is not None:
            terms.append(clause.arithmetic[2])
        self.terms = terms
        self.ids = sorted({variable for t in terms for variable in checker.free(t)})
        if len(self.ids) > _MAX_VARIABLES:
            raise UnsupportedModelError("too many variables")
        self.domains: list[tuple[int, int]] = []
        self.names: list[str] = []
        names = {**checker.parameter_names, **HoleInspection._names(clause.environment)}
        for variable in self.ids:
            ty = checker.whnf(checker.types[variable])
            if ty == _NAT:
                self.domains.append((0, checker.natural_limit()))
            elif ty == _BOOL:
                self.domains.append((0, 1))
            elif spec := checker._int_spec(ty):
                self.domains.append((spec.min_val, spec.max_val))
            else:
                raise UnsupportedModelError("non-scalar variable")
            name = names.get(variable, f"#{variable}")
            self.names.append(name if name not in self.names else f"#{variable}")

    def validate(self, values: tuple[int, ...]) -> Object | None:
        """Replay every premise and the negated goal on typed terms, independently of candidate generation."""
        if len(values) != len(self.ids):
            return None
        checker = self.checker
        bindings: dict[int, _Term] = {}
        for var, value, (lo, hi) in zip(self.ids, values, self.domains, strict=True):
            if type(value) is not int or not lo <= value <= hi:
                return None
            ty = checker.whnf(checker.types[var])
            spec = checker._int_spec(ty)
            bindings[var] = (_int_term(spec, value) if spec else _term("bool" if ty == _BOOL else "nat", value=value))

        def evaluate(term: _Term) -> _Term:
            for var, actual in bindings.items():
                term = checker.substitute(term, var, actual)
            return checker.whnf(term)

        def truth(term: _Term) -> bool | None:
            if (equation := checker._extract_equality(term)) is not None:
                left, right = evaluate(equation[1]), evaluate(equation[2])
                if left.kind == right.kind and left.kind in {"int", "nat", "bool", "char"}:
                    return left.value == right.value
                return None
            result = evaluate(term)
            return bool(result.value) if result.kind == "bool" else None

        def comparison(term: _Term) -> Object:
            """Project scalar operands only after the complete candidate has passed replay."""
            predicate = _predicate(self.clause, term)
            if (shape := checker._parse_cmp_fact_shape(predicate)) is not None:
                relation, _, lhs, rhs = shape
                symbol = _COMPARISONS[relation]
            elif (equation := checker._extract_equality(predicate)) is not None:
                _, lhs, rhs = equation
                symbol = "=="
            else:
                head, args = checker.spine(predicate)
                if head.kind != "const" or head.value not in {"eq_bool", "ne_bool"} or len(args) != 2:
                    return {}
                lhs, rhs = args
                symbol = "==" if head.value == "eq_bool" else "!="
            left, right = evaluate(lhs), evaluate(rhs)
            if left.kind != right.kind or left.kind not in {"int", "nat", "bool", "char"}:
                return {}

            def operand(term: _Term) -> str:
                reduced = checker.whnf(term)
                chunks: list[str] = []
                if reduced.kind == "int":
                    renderer._write(chunks, f"{reduced.value}{reduced.args[0].value}")
                else:
                    renderer._term(chunks, reduced, names)
                return "".join(chunks)

            return {"expression": f"{operand(lhs)} {symbol} {operand(rhs)}", "operator": symbol,
                    "left": bool(left.value) if left.kind == "bool" else left.value,
                    "right": bool(right.value) if right.kind == "bool" else right.value}

        if any(truth(fact) is not True for fact in self.clause.hypotheses):
            return None
        observed: Object = {"goal": False}
        if self.clause.arithmetic is None:
            if truth(self.goal) is not False:
                return None
        else:
            op, spec, rhs = self.clause.arithmetic
            left, right = evaluate(self.goal), evaluate(rhs)
            if left.kind != "int" or right.kind != "int":
                return None
            a, b = cast("int", left.value), cast("int", right.value)
            observed.update(left=a, right=b, operator=op, type=spec.name, minimum=spec.min_val, maximum=spec.max_val)
            if op in {"/", "%"}:
                if b and not (op == "/" and spec.signed and a == spec.min_val and b == -1):
                    return None
                if b:
                    observed["mathematical_result"] = -a
            else:
                result = {"+": a + b, "-": a - b, "*": a * b}[op]
                if spec.min_val <= result <= spec.max_val:
                    return None
                observed["mathematical_result"] = result
        try:
            renderer = HoleInspection(checker, budget=16_384)
            names = dict(zip(self.ids, self.names, strict=True))
            if self.clause.arithmetic is None:
                observed.update(comparison(self.goal))
            comparisons: list[Object] = []
            observed["hypotheses"] = comparisons
            for fact in self.clause.hypotheses[:8]:
                if detail := comparison(fact):
                    detail["result"] = True
                    if detail not in comparisons:
                        comparisons.append(detail)
        except (HoldFastError, RecursionError):
            # Operand display shares the remaining replay budget. Keep the validated witness on exhaustion.
            pass
        return {"values": dict(zip(self.names, values, strict=True)), "observed": observed}

    def candidates(self) -> Iterator[tuple[int, ...]]:
        # Probe the authored cut points and both neighbors before the type boundaries.
        pending = self.terms.copy()
        points: list[int] = [0, 1, -1]
        for _ in range(128):
            if not pending:
                break
            term = pending.pop()
            if term.kind in {"nat", "int"}:
                value = cast("int", term.value)
                points.extend((value, value - 1, value + 1))
            else:
                pending.extend(term.args)
        return itertools.product(*(dict.fromkeys(v for v in (*points, lo, hi) if lo <= v <= hi)
                                   for lo, hi in self.domains))

    def _linear(self, term: _Term) -> Object:
        cmp = self.checker._parse_cmp_fact(_predicate(self.clause, term))
        if cmp is None or cmp[0] not in {"le", "lt", "ge", "gt"}:
            raise ValueError("unsupported comparison")
        op, _, left, right = cmp
        if op in {"gt", "ge"}:
            left, right = right, left
        const = int(op in {"lt", "gt"})
        terms: list[list[int]] = []
        for operand, sign in ((left, 1), (right, -1)):
            atom = self.checker.whnf(operand)
            if atom.kind == "var":
                terms.append([self.ids.index(cast("int", atom.value)), sign])
            elif atom.kind in {"int", "nat"}:
                const += sign * cast("int", atom.value)
            else:
                raise ValueError("unsupported operand")
        return {"terms": terms, "const": const}

    def smt(self) -> tuple[Object | None, str]:
        """Query only the linear scalar fragment of the trial. Never import a proof from model search."""
        if not self.ids or self.clause.arithmetic is not None:
            return None, "unsupported-smt-fragment"
        solver = smt_trial._resolve_tool_path("z3", None)
        if solver is None:
            return None, "solver-unavailable"
        digest = file_sha256(solver)
        if digest != smt_trial.PINNED_SMT_TOOLS["z3"]["expected_sha256"]:
            return None, "solver-mismatch"
        premises = [self._linear(fact) for fact in self.clause.hypotheses]
        for idx, (lo, hi) in enumerate(self.domains):
            premises.append({"terms": [[idx, -1]], "const": lo})
            premises.append({"terms": [[idx, 1]], "const": -hi})
        query = {"kind": "QFLIA", "premises": premises, "goal": self._linear(self.goal)}
        script = smt_trial.emit_smtlib2(query, include_get_proof=False)
        symbols = [f"x{i}" for i in range(len(self.ids))]
        script += "(get-value (" + " ".join(symbols) + "))\n"
        reply = _query(solver, script)
        if reply.returncode or len(reply.stdout) > 16384:
            return None, "incomplete"
        forms = smt_trial._parse_sexps(reply.stdout)
        if len(forms) != 2 or forms[0] != "sat" or not isinstance(forms[1], list) or len(forms[1]) != len(symbols):
            return None, "incomplete"
        values = []
        for symbol, pair in zip(symbols, forms[1], strict=True):
            if not isinstance(pair, list) or len(pair) != 2 or pair[0] != symbol:
                return None, "invalid-model"
            number = pair[1]
            if isinstance(number, list) and len(number) == 2 and number[0] == "-":
                number = "-" + str(number[1])
            values.append(int(str(number)))
        witness = self.validate(tuple(values))
        if witness is None:
            return None, "invalid-model"
        return {**witness, "producer": "z3", "solver_sha256": digest}, "refuted"


def search(clause: FailedClause, *, max_models: int, smt: bool) -> tuple[Object | None, str]:
    if clause.error.kind == "limit" or max_models == 0:
        return None, "budget-exhausted"
    try:
        model = _Model(clause)
        if smt and model.ids:
            return model.smt()
        for index, assignment in enumerate(model.candidates()):
            if index >= max_models:
                return None, "budget-exhausted"
            witness = model.validate(assignment)
            if witness is not None:
                return {**witness, "producer": "evaluation"}, "refuted"
    except subprocess.TimeoutExpired:
        return None, "timeout"
    except HoldFastError as error:
        return None, "budget-exhausted" if error.budget_exhausted else "incomplete"
    except (OSError, ValueError, RecursionError):
        return None, "incomplete"
    return None, "incomplete"
