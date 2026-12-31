# SPDX-License-Identifier: Apache-2.0
"""Reify [located arithmetic obligations](../../docs/assurance/source-theory.md) for kernel replay."""

import json
import math
import subprocess
from dataclasses import replace
from itertools import islice, product
from pathlib import Path
from typing import cast

from toolchain import (
    clause_models,
    elaborate,
    gallina_module_name,
    math_inspection,
    parser,
    proofenv,
    rocq_cache,
    solver_ledger,
    source_theory,
)
from toolchain.ast import HoldFastError
from toolchain.elaborate_holes import FailedClause, WordClause, clause_observer, word_observer
from toolchain.elaborate_types import _INT_SPECS, _NAT, _IntSpec, _Term
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import unique_object

type Object = dict[str, object]
type Clause = FailedClause | WordClause

_OP = {"+": "Plus", "-": "Minus", "*": "Times", "/": "Quotient", "%": "Remainder"}
_WORD_OP = dict(zip(("add", "sub", "mul", "div", "rem"), _OP.values(), strict=True))
_CMP = {"le": "AtMostValue", "lt": "Less", "eq": "Equal", "ne": "Equal", "ge": "AtMostValue", "gt": "Less"}


class _UnsupportedError(ValueError):
    """No faithful projection into this fragment."""


def _sort(spec: _IntSpec | None) -> str:
    if spec is None:
        return "Natural"
    return f"(Word {str(spec.signed).lower()} {spec.bits - 1}%nat)"


def _items(values: list[str]) -> str:
    return "[" + "; ".join(values) + "]"


class _Projection:
    def __init__(self, clause: Clause) -> None:
        self.checker = checker = clause.checker
        checker.reset_budget()
        self.clause = clause
        self.model = model = clause_models._Model(clause)
        self.sorts: dict[int, _IntSpec | None] = {}
        for variable in model.ids:
            ty = checker.whnf(checker.types[variable])
            spec = checker._int_spec(ty)
            if spec is None and ty != _NAT:
                raise _UnsupportedError("expected natural or word variable")
            self.sorts[variable] = spec
        # The normalization limit is never a semantic bound on Nat.
        self.intervals: list[tuple[int, int | None]] = [
            (spec.min_val, spec.max_val) if spec else (0, None) for spec in self.sorts.values()
        ]
        self.prefix: list[str] = []
        self.tail: list[str] = []
        for predicate in dict.fromkeys(clause_models._predicate(clause, p) for p in clause.hypotheses):
            projected = self.predicate(predicate)
            if not self.tail and self._restrict(predicate):
                self.prefix.append(projected)
            else:
                self.tail.append(projected)
        if clause.arithmetic is not None:
            symbol, spec, right = clause.arithmetic
            args = f"{self.expr(clause.goal, spec)} {self.expr(right, spec)}"
            self.goal = f"(Defined (Apply box {_sort(spec)} {_OP[symbol]} {args}))"
        else:
            self.goal = self.predicate(clause_models._predicate(clause, clause.goal))

    def _restrict(self, term: _Term) -> bool:
        """Propose only initial, total cuts. Rocq proves their sufficiency."""
        shape = self.checker._parse_cmp_fact_shape(term)
        if shape is None:
            return False
        op, spec, left, right = shape
        if op not in {"lt", "le", "gt", "ge", "eq"}:
            return False
        if op in {"gt", "ge"}:
            left, right = right, left
        var, literal = (left, right) if left.kind == "var" else (right, left)
        if var.kind != "var" or literal.kind != ("nat" if spec is None else "int"):
            return False
        index = self.model.ids.index(cast("int", var.value))
        bound = cast("int", literal.value)
        strict = int(op in {"lt", "gt"})
        lo, hi = self.intervals[index]
        if op == "eq" or var is right:
            lo = max(lo, bound + strict)
        if op == "eq" or var is left:
            hi = bound - strict if hi is None else min(hi, bound - strict)
        self.intervals[index] = (lo, hi)
        return True

    def expr(self, term: _Term, spec: _IntSpec | None) -> str:
        checker = self.checker
        term = checker.resolve(term)
        ty = _sort(spec)
        if term.kind == "var":
            variable = cast("int", term.value)
            if self.sorts.get(variable) != spec or variable not in self.sorts:
                raise _UnsupportedError("variable type mismatch")
            return f"(Slot box {ty} {self.model.ids.index(variable)}%nat eq_refl)"
        if (spec is None and term.kind == "nat") or (
            spec is not None and term.kind == "int" and term.args == (spec.const,)
        ):
            if type(term.value) is not int:
                raise _UnsupportedError("non-integral literal")
            return f"(Literal box {ty} ({term.value}))"
        head, args = checker.spine(term)
        if head.kind == "const" and isinstance(head.value, str):
            name = head.value
            if len(args) == 2:
                if spec is None:
                    op = "SaturatingMinus" if name == "Nat.SaturatingSub" else _OP.get(name)
                else:
                    op = next((op for key, op in _WORD_OP.items() if name == f"int_{key}_{spec.name}"), None)
                if op is not None:
                    return f"(Apply box {ty} {op} {self.expr(args[0], spec)} {self.expr(args[1], spec)})"
            if len(args) == 1:
                for src in _INT_SPECS.values():
                    conversion = f"int_from_{src.name}_{spec.name}" if spec else f"int_to_nat_{src.name}"
                    if name == conversion and (spec is not None or not src.signed):
                        return f"(Convert box {_sort(src)} {ty} {self.expr(args[0], src)})"
            if name in checker.definitions and (expanded := checker.whnf(term)) != term:
                return self.expr(expanded, spec)
        raise _UnsupportedError("unsupported scalar expression")

    def predicate(self, term: _Term) -> str:
        checker = self.checker
        if comparison := checker._parse_cmp_fact_shape(term):
            op, spec, left, right = comparison
            if op in {"ge", "gt"}:
                left, right = right, left
            atom = f"(Compare {_CMP[op]} {self.expr(left, spec)} {self.expr(right, spec)})"
            return f"(Neg {atom})" if op == "ne" else atom
        if equality := checker._extract_equality(term):
            ty, left, right = equality
            spec = checker._int_spec(ty)
            if spec is not None or ty == _NAT:
                return f"(Compare Equal {self.expr(left, spec)} {self.expr(right, spec)})"
        head, args = checker.spine(term)
        if term.kind == "bool":
            return "(Defined (Literal box Natural 0))" if term.value else "(Neg (Defined (Literal box Natural 0)))"
        if head.kind == "const":
            if head.value == "!" and len(args) == 1:
                return f"(Neg {self.predicate(args[0])})"
            if head.value in {"&&", "==>", "||"} and len(args) == 2:
                a, b = map(self.predicate, args)
                if head.value == "||":
                    return f"(When (Neg {a}) {b})"
                return f"({'Both' if head.value == '&&' else 'When'} {a} {b})"
        raise _UnsupportedError("unsupported scoped predicate")

    def select(self, budget: int) -> tuple[str, tuple[int, ...] | None]:
        size = math.prod(max(0, hi - lo + 1) if hi is not None else budget + 1 for lo, hi in self.intervals)
        finite = all(hi is not None for _, hi in self.intervals)
        complete = finite and 0 < size <= budget
        if not budget or (isinstance(self.clause, WordClause) and not complete):
            return "exhausted", None
        if isinstance(self.clause, FailedClause):
            if complete:
                candidates = product(*(range(lo, hi + 1) for lo, hi in self.intervals if hi is not None))
            else:
                candidates = self.model.candidates()
            for row in islice(candidates, budget):
                self.checker.reset_budget()
                try:
                    witness = self.model.validate(row)
                except HoldFastError as exc:
                    if exc.budget_exhausted:
                        return "exhausted", None
                    raise
                if witness is not None:
                    return "refuted", row
        return ("proved" if complete else "exhausted"), None

    def emit(self, i: int, row: tuple[int, ...] | None) -> tuple[str, str]:
        columns = []
        for index, (spec, (lo, hi)) in enumerate(zip(self.sorts.values(), self.intervals, strict=True)):
            if spec is not None and (lo, hi) == (spec.min_val, spec.max_val):
                columns.append(f"full {str(spec.signed).lower()} {spec.bits - 1}%nat")
            else:
                upper = hi
                if hi is None:
                    if row is None:
                        raise ValueError("unbounded positive natural replay")
                    upper = row[index]
                columns.append(f"Column {_sort(spec)} ({lo}) ({upper})")
        module = f"Clause{i}"
        unit = [
            f"Module {module}.",
            f"Definition box := {_items(columns)} : list column.",
            f"Definition cuts := {_items(self.prefix)} : list (formula box).",
            f"Definition remaining := {_items(self.tail)} : list (formula box).",
            f"Definition goal := {self.goal} : formula box.",
        ]
        if row is None:
            unit.extend((
                "Lemma bound : Scope.bounds cuts.",
                "Proof. unfold Scope.bounds, cuts, box. try unfold full. Scope.check_bounds. Qed.",
                "Theorem verdict : Scope.satisfied (cuts ++ remaining) goal.",
                "Proof. apply (proj1 (Scope.coverage cuts remaining goal bound)). vm_compute. reflexivity. Qed.",
            ))
        else:
            unit.extend((
                f"Definition point := {_items(list(map(str, row)))} : list Z.",
                "Lemma evidence : Scope.witness (cuts ++ remaining) goal point = true.",
                "Proof. vm_compute. reflexivity. Qed.",
                "Theorem verdict : ~ Scope.satisfied (cuts ++ remaining) goal.",
                "Proof. exact (Scope.rejects _ _ _ evidence). Qed.",
            ))
        unit.append(f"End {module}.")
        return "\n".join(unit), f"{module}.verdict"


def _collect(source: bytes, syntax: object) -> tuple[list[Clause], str, str]:
    words: list[WordClause] = []
    failures: list[FailedClause] = []
    with clause_observer.set(failures), word_observer.set(words):
        try:
            checked = elaborate.elaborate(source, syntax, require_word_proofs=True)
        except HoldFastError as exc:
            if not failures or failures[0].error is not exc or exc.budget_exhausted:
                raise
            clause = failures[0]
            clause.checker.reset_budget()
            facts = (b.type for b in clause.environment.values() if clause.checker._is_prop_type(b.type))
            return [replace(clause, hypotheses=tuple(dict.fromkeys((*clause.hypotheses, *facts))))], "", ""
    if not words or solver_ledger.word_exports(checked.gallina) != [word.export for word in words]:
        raise _UnsupportedError("expected one or more supported binary word equations and no other word exports")
    if any(f"Lemma {word.export} : {word.statement}." not in checked.gallina for word in words):
        raise ValueError("word equation statement changed during generation")
    return list(words), checked.gallina, gallina_module_name(checked.module)


def _obligation(clause: Clause, source: bytes, budget: int, i: int) -> tuple[Object, str, str]:
    start, end = clause.span
    entry: Object = {"span": [start, end], "source": source[start:end].decode("utf-8")}
    if isinstance(clause, WordClause):
        entry.update(role="representability", export=clause.export, statement=clause.statement)
    else:
        entry.update(role=clause.role, operation=clause.operation)
    try:
        projection = _Projection(clause)
        status, row = projection.select(budget)
        model = projection.model
        clause.checker.reset_budget()
        goal, facts = clause_models.residual(clause)
        entry.update(status=status, goal=goal, hypotheses=facts, variables=[
            {"id": var, "name": name, "type": spec.name if spec else "Nat", "bounds": bounds}
            for var, spec, name, bounds in zip(model.ids, projection.sorts.values(), model.names,
                                               projection.intervals, strict=True)
        ])
        if status == "exhausted":
            return entry, "", ""
        if row is not None:
            entry["countervaluation"] = dict(zip(model.names, row, strict=True))
        unit, subject = projection.emit(i, row)
        entry.update(reification=unit, subject=subject)
    except (_UnsupportedError, clause_models.UnsupportedModelError) as exc:
        return {**entry, "status": "unsupported", "reason": str(exc)}, "", ""
    return entry, unit, subject


def replay(root: Path, compiled: parser.Build, source: bytes, budget: int, check: Path | None = None) -> Object:
    if not 0 <= budget <= 4096:
        raise ValueError("valuation budget must be between 0 and 4096")
    producer = math_inspection.producer_identity(root, compiled)["version"]
    syntax = parser.parse_source(compiled, source, surface=True)
    clauses, gallina, module = _collect(source, syntax)
    entries: list[Object] = []
    body = ["From Stdlib Require Import List ZArith Lia.",
            "Require Import source_width source_width_decide source_width_scope.",
            "Import ListNotations Width.", "Open Scope Z_scope."]
    refs: list[str] = []
    for i, clause in enumerate(clauses):
        entry, unit, subject = _obligation(clause, source, budget, i)
        entries.append(entry)
        if unit:
            body.append(unit)
            refs.append(subject)
    complete = len(refs) == len(clauses)
    report: Object = {
        "schema": "holdfast-source-refinement/1", "source_sha256": sha256_bytes(source), "producer": producer,
        "max_models": budget, "scope": "word-equations" if gallina else "residual-clause",
        "obligations": entries, "complete": complete, "accepted": complete and all(e["status"] == "proved" for e in entries),
    }
    groups = source_theory._groups("arithmetic")
    stems, statements = groups["arithmetic"]
    base = root / "tools/rocq"
    units = [(f"{stem}.v", (base / f"{stem}.v").read_bytes()) for stem in stems]
    source_theory._review(groups, {name: sha256_bytes(data) for name, data in units})
    if gallina:
        units.append(("Emitted.v", gallina.encode()))
        if refs:
            refs.extend(f"Emitted.{module}.{name}" for name in solver_ledger.word_exports(gallina))
    units.append(("Obligations.v", ("\n".join(body) + "\n").encode()))
    for name, data in units:
        if solver_ledger.ledger(data.decode()):
            raise ValueError(f"unexpected trust in {name}")
    report.update(units={name: sha256_bytes(data) for name, data in units},
                  rocq_sha256=source_theory._executable(proofenv.rocq_command()),
                  rocqchk_sha256=source_theory._executable(proofenv.rocqchk_command()),
                  audited=[*statements, *refs] if refs else [])
    if check is not None:
        previous = json.loads(check.read_bytes(), object_pairs_hook=unique_object)
        if json.dumps(report, sort_keys=True) != json.dumps(previous, sort_keys=True):
            raise ValueError("changed source refinement inputs, budget, or evidence")
    if refs:
        try:
            assumptions, _, _ = rocq_cache.verify_gallina_units(
                units, audit_imports=[Path(name).stem for name, _ in units], theorem_refs=[*statements, *refs],
                module_name="SourceRefinement", prefix="holdfast-refinement-", use_cache=False,
            )
        except subprocess.CalledProcessError as exc:
            raise ValueError(f"source refinement audit failed: {exc.stderr}") from exc
        if assumptions:
            raise ValueError(f"unexpected source refinement assumptions: {assumptions}")
    if (any((base / name).read_bytes() != data for name, data in units[:len(stems)])
            or producer != math_inspection.producer_identity(root, compiled)["version"]
            or report["rocq_sha256"] != source_theory._executable(proofenv.rocq_command())
            or report["rocqchk_sha256"] != source_theory._executable(proofenv.rocqchk_command())):
        raise ValueError("refinement inputs changed during replay")
    return report
