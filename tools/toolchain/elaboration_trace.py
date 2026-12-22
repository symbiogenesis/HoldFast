# SPDX-License-Identifier: Apache-2.0
"""Bounded unfolding observations for the [mathematical elaborator](../../docs/tooling/elaboration-prototype.md)."""

from __future__ import annotations

import sys
from copy import deepcopy
from dataclasses import dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING, cast

from toolchain.ast import HoldFastError
from toolchain.elaborate_types import MAX_REDUCTIONS, MAX_WORK, CheckedElaboration, Node
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import json_digest

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator
    from toolchain.elaborate_types import _Term
    from toolchain.parser import Build

MAX_ROWS = 256
MAX_DEFINITIONS = 1024
MAX_NAME_LENGTH = 256
MAX_TERM_NODES = 50_000
MAX_EXPANDED_NODES = (1 << 63) - 1


@dataclass(slots=True)
class _Declaration:
    kind: str
    span: tuple[int, int]
    name: str | None
    complete: bool = False
    definitions: dict[str, int] = field(default_factory=dict)
    terms: dict[str, object] | None = None


def _term_sharing(roots: tuple[_Term, ...], *, node_limit: int) -> dict[str, int] | None:
    """Count expanded occurrences, existing identities and exact structural classes in one DAG walk."""
    identities: dict[int, tuple[int, int]] = {}
    classes: dict[tuple[str, str | int, tuple[int, ...]], int] = {}
    pending = [(term, False) for term in roots]
    while pending:
        term, children_seen = pending.pop()
        identity = id(term)
        if identity in identities:
            continue
        if not children_seen:
            if len(identities) + len(pending) >= node_limit:
                return None
            pending.append((term, True))
            pending.extend((child, False) for child in term.args)
            continue
        children = [identities[id(child)] for child in term.args]
        expanded = min(MAX_EXPANDED_NODES + 1, 1 + sum(count for _, count in children))
        key = (term.kind, term.value, tuple(structure for structure, _ in children))
        structural_id = classes.setdefault(key, len(classes))
        identities[identity] = structural_id, expanded
        if len(identities) > node_limit:
            return None
    expanded = sum(identities[id(root)][1] for root in roots)
    return {"tree_nodes": min(expanded, MAX_EXPANDED_NODES),
            "tree_nodes_capped": expanded > MAX_EXPANDED_NODES,
            "identity_nodes": len(identities), "structural_nodes": len(classes)}


def _effects(checker: _Elaborator) -> dict[str, object]:
    """Observe inference, binder, proof and emission effects independently of table identities."""
    return {
        "metas": tuple((meta.type, meta.scope, meta.solution) for meta in checker.metas),
        "unsolved": checker._unsolved_metas,
        "trail": tuple(checker._meta_trail),
        "capacities": tuple(checker.pending_text_builder_capacities),
        "bindings": (checker.serial, checker.types.copy()),
        "facts": (tuple(checker.active_facts), tuple(checker.active_index_equations)),
        "freeze checks": (checker.freeze_check_bytes, tuple(checker.freeze_checks)),
        "zero binders": frozenset(checker.checked_zero_type_codomains.values()),
        "proofs": (tuple(checker.inline_assertions), checker.word_proofs.copy(), checker.used_domain_solver_in_proof),
        "output": tuple(checker.output),
        "lints": checker.semantic_lints.copy(),
    }


@dataclass
class Shadow:
    """Use ordinary normalization and independent full snapshots as the continuation."""

    reference: bool = False
    memo_hits: int = 0
    unifications: int = 0
    rollbacks: int = 0
    budget_saves: int = 0
    extra_work: int = 0
    extra_reductions: int = 0

    def _mismatch(self, checker: _Elaborator, operation: str, reason: str) -> RuntimeError:
        site = checker.site
        span = site.get("span") if site is not None else None
        return RuntimeError(f"elaboration shadow mismatch at {operation} in {checker.module_name} "
                            f"span {span} after {self.unifications} speculative attempts: {reason}")

    def _compare(self, checker: _Elaborator, operation: str, fast: dict[str, object]) -> None:
        for key, value in _effects(checker).items():
            if fast[key] != value:
                raise self._mismatch(checker, operation, f"changed {key}")

    def recheck(self, checker: _Elaborator, term: _Term, cached: tuple[_Term, _Term]) -> _Term:
        before = _effects(checker)
        work, reductions = checker.work, checker.reductions
        # Start cold, retaining sharing only within the reference operation.
        # Re-expanding a DAG as a tree can exhaust the entire declaration.
        warm, checker.whnf_cache = checker.whnf_cache, {}
        # A paid lookup may legitimately use up the last unit of a lint
        # probe. Bound the independent recomputation by one fresh allowance.
        checker.work, checker.reductions = MAX_WORK, MAX_REDUCTIONS
        self.reference = True
        try:
            result = checker._whnf_core(term)
        except HoldFastError as error:
            raise self._mismatch(checker, "normalization",
                                 f"{term.kind} at {work} work and {reductions} reductions "
                                 f"hid {error.kind}: {error}") from error
        finally:
            spent = MAX_WORK - checker.work
            reduced = MAX_REDUCTIONS - checker.reductions
            checker.work, checker.reductions = work, reductions
            checker.whnf_cache = warm
            self.reference = False
        if cached[0] is not term or result != cached[1]:
            raise self._mismatch(checker, "normalization", "input identity or weak head changed")
        self._compare(checker, "normalization", before)
        self.memo_hits += 1
        self.extra_work += spent
        self.extra_reductions += reduced
        if spent > work or reduced > reductions:
            self.budget_saves += 1
        # Intern the identical reference result at its existing identity.
        return cached[1]

    def unify(self, checker: _Elaborator, left: _Term, right: _Term) -> bool:
        # Copy large tables of immutable terms and bindings in bulk. Keep
        # independent containers, mutable inference records and proof state.
        branch = deepcopy(checker, {
            id(checker.unfolding_trace): None,
            id(checker.whnf_cache): checker.whnf_cache.copy(),
            id(checker.types): checker.types.copy(),
            id(checker.definitions): dict(checker.definitions),
            id(checker.globals): dict(checker.globals),
            id(checker.constants): dict(checker.constants),
            id(checker._meta_trail): checker._meta_trail.copy(),
        })
        fast = branch._unification_error(left, right)
        self.unifications += 1
        # Save the records themselves too. Outer scopes can still hold them.
        saved = [(meta, meta.scope, meta.solution) for meta in checker.metas]
        trail = checker._meta_trail.copy()
        capacities = checker.pending_text_builder_capacities.copy()
        ordinary: HoldFastError | None = None
        checker.whnf_cache = {}
        checker._bool_facts_cache = {}
        self.reference = True
        try:
            checker.unify(left, right)
        except HoldFastError as error:
            ordinary = error
            self.rollbacks += 1
            changed = len(checker.metas) != len(saved) or checker._meta_trail != trail
            checker.metas[:] = [meta for meta, _, _ in saved]
            for meta, scope, solution in saved:
                meta.scope = scope
                meta.solution = solution
            checker._meta_trail[:] = trail
            checker.pending_text_builder_capacities[:] = capacities
            checker._unsolved_metas = sum(meta.solution is None for meta in checker.metas)
            if changed and (branch.whnf_cache or branch._bool_facts_cache):
                raise self._mismatch(checker, "rollback", "retained speculative cache entries") from error
        finally:
            self.reference = False
        if (vars(fast) if fast else None) != (vars(ordinary) if ordinary else None):
            raise self._mismatch(checker, "unification", f"diagnostics differ ({fast!s} vs {ordinary!s})")
        self._compare(checker, "unification", _effects(branch))
        if (branch.globals != checker.globals or branch.definitions != checker.definitions
                or branch.constants != checker.constants):
            raise self._mismatch(checker, "unification", "changed the declaration environment")
        self.extra_work += branch.work - checker.work
        self.extra_reductions += branch.reductions - checker.reductions
        checker.work, checker.reductions = branch.work, branch.reductions
        checker.whnf_cache = branch.whnf_cache
        checker._bool_facts_cache = branch._bool_facts_cache
        if ordinary is not None and ordinary.kind != "type":
            raise ordinary
        return ordinary is None

    def counts(self) -> dict[str, int]:
        return {"memo_hits": self.memo_hits, "unifications": self.unifications, "rollbacks": self.rollbacks,
                "budget_saves": self.budget_saves, "extra_work": self.extra_work,
                "extra_reductions": self.extra_reductions}


class Recorder:
    def __init__(self, *, measure_terms: bool = False, shadow: bool = False, max_rows: int = MAX_ROWS,
                 max_definitions: int = MAX_DEFINITIONS) -> None:
        if not 1 <= max_rows <= MAX_ROWS or not 1 <= max_definitions <= MAX_DEFINITIONS:
            raise ValueError("unfolding trace limits exceed the supported range")
        self.measure_terms = measure_terms
        self.shadow = Shadow() if shadow else None
        self.max_rows = max_rows
        self.max_definitions = max_definitions
        self.rows: list[_Declaration] = []
        self.current: _Declaration | None = None
        self.definition_count = 0
        self.dropped_declarations = 0
        self.dropped_unfoldings = 0
        self.remaining_term_nodes = MAX_TERM_NODES

    def start(self, declaration: Node) -> None:
        self.current = None
        if len(self.rows) >= self.max_rows:
            self.dropped_declarations += 1
            return
        start, end = cast("list[int]", declaration["span"])
        kind = cast("str", declaration["kind"])
        raw_name = declaration.get("name")
        name = raw_name.get("text") if isinstance(raw_name, dict) else None
        retained_name = name if isinstance(name, str) and len(name) <= MAX_NAME_LENGTH else None
        self.current = _Declaration(kind, (start, end), retained_name)
        self.rows.append(self.current)

    def finish(self) -> None:
        if self.current is not None:
            self.current.complete = True
        self.current = None

    def unfold(self, name: str) -> None:
        current = self.current
        if current is None or len(name) > MAX_NAME_LENGTH:
            self.dropped_unfoldings += 1
            return
        if name not in current.definitions:
            if self.definition_count >= self.max_definitions:
                self.dropped_unfoldings += 1
                return
            self.definition_count += 1
            current.definitions[name] = 0
        current.definitions[name] += 1

    def terms(self, signature: _Term, body: _Term) -> None:
        if not self.measure_terms or self.current is None:
            return
        sharing = _term_sharing((signature, body), node_limit=self.remaining_term_nodes)
        if sharing is None:
            self.current.terms = {"complete": False}
            self.remaining_term_nodes = 0
            return
        self.current.terms = {"complete": True, **sharing}
        self.remaining_term_nodes -= sharing["identity_nodes"]

    def document(self) -> dict[str, object]:
        return {
            "complete": self.dropped_declarations == 0 and self.dropped_unfoldings == 0 and all(
                row.complete and (row.terms is None or row.terms["complete"] is True) for row in self.rows),
            "dropped_declarations": self.dropped_declarations,
            "dropped_unfoldings": self.dropped_unfoldings,
            "declarations": [
                {"kind": row.kind, "span": list(row.span), "name": row.name, "complete": row.complete,
                 "unfolded_definitions": dict(sorted(row.definitions.items())), "term_sharing": row.terms}
                for row in self.rows
            ],
        }


def producer_identity(compiled: Build) -> dict[str, str]:
    from toolchain.elaborate import FRONTEND_SOURCES

    toolchain = Path(__file__).parent
    return {
        "frontend_sha256": json_digest({name: file_sha256(toolchain / name) for name in FRONTEND_SOURCES}),
        "parser_sha256": file_sha256(compiled.executable),
        "python": sys.version,
    }


def diagnostic(error: HoldFastError) -> dict[str, str | int]:
    return {"kind": error.kind, "line": error.line, "column": error.column, "message": error.message[:1024]}


def report(compiled: Build, source: bytes, *, infer_grades: bool, measure_terms: bool,
           shadow: bool = False) -> dict[str, object]:
    from toolchain import elaborate, parser

    recorder = Recorder(measure_terms=measure_terms, shadow=shadow)
    producer = producer_identity(compiled)
    result: dict[str, object] = {
        "schema": 1, "source_sha256": sha256_bytes(source), "source_bytes": len(source),
        "producer": producer, "infer_grades": infer_grades, "measure_terms": measure_terms,
        "syntax_sha256": None, "gallina_sha256": None, "accepted": False, "diagnostic": None,
    }
    try:
        syntax = parser.parse_source(compiled, source, surface=True)
        result["syntax_sha256"] = sha256_bytes(CheckedElaboration.encode_syntax(syntax))
        baseline = None
        expected = None
        if shadow:
            try:
                baseline = elaborate.elaborate(source, syntax, infer_grades=infer_grades)
            except HoldFastError as failure:
                expected = failure
        try:
            checked, _ = elaborate._checked_elaboration(source, syntax, infer_grades=infer_grades,
                                                        unfolding_trace=recorder)
        except HoldFastError as failure:
            if shadow and (expected is None or vars(expected) != vars(failure)):
                raise RuntimeError("elaboration shadow changed the module diagnostic") from failure
            raise
        if shadow and baseline != checked:
            if baseline is None:
                raise RuntimeError(f"elaboration shadow accepted a refused module: {expected}")
            if baseline.gallina != checked.gallina:
                offset = next((i for i, (a, b) in enumerate(zip(baseline.gallina, checked.gallina, strict=False))
                               if a != b), min(len(baseline.gallina), len(checked.gallina)))
                raise RuntimeError(f"elaboration shadow changed Gallina at character {offset}: "
                                   f"{baseline.gallina[offset:offset + 64]!r} vs {checked.gallina[offset:offset + 64]!r}")
            raise RuntimeError("elaboration shadow changed source, binding, runtime or proof metadata")
        result.update(module=checked.module, gallina_sha256=sha256_bytes(checked.gallina.encode("utf-8")),
                      accepted=True)
    except HoldFastError as error:
        result["diagnostic"] = diagnostic(error)
    if recorder.shadow is not None:
        result["shadow"] = recorder.shadow.counts()
    if producer_identity(compiled) != producer:
        raise ValueError("elaboration trace producer changed during recording")
    return {**result, **recorder.document()}
