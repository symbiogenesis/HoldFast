# SPDX-License-Identifier: Apache-2.0
"""Bounded engines build axiom-free Gallina for independent Rocq replay.

- VersionedEGraph tracks branch versions and reconstructs shortest paths by edge count.
- NatDifferenceLogicProver handles Peano comparisons, guarded offsets and unreachable branches.
- NatAffineProver combines bounds, including products by natural factors, with checked weights.
- NatModularProver proves congruence by reducing polynomial differences to exact multiples.
- FixedWidthIntOrderProver proves order and contradictions for signed and unsigned words
  (u8 through i64 and usize).
"""

from collections import defaultdict, deque
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from math import gcd
from typing import TYPE_CHECKING, cast

from toolchain.ast import HoldFastError
from toolchain.elaborate_types import (
    _BOOL,
    _CHAR,
    _INT_SPECS,
    _NAT,
    _SORT,
    _UNIT,
    _app,
    _apps,
    _Binding,
    _constant,
    _int_term,
    _IntSpec,
    _Term,
    _term,
    _UnionInfo,
)
from toolchain.nat_laws import arithmetic_facts, natural_bounds, natural_laws

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator

MAX_EGRAPH_NODES = 1024
MAX_EGRAPH_MERGES = 512
MAX_EXPLAIN_STEPS = 128
MAX_INT_ORDER_STEPS = 256
MAX_POLY_VARS = 32
MAX_POLY_TERMS = 64
MAX_POLY_DEGREE = 8
MAX_POLY_DEPTH = 32
MAX_POLY_CONST = 256
MAX_MODULAR_NODES = 128
MAX_AC_LEAVES = 8
MAX_PRECHECKER_STEPS = 128
MAX_PRECHECKER_ATOMS = 5
MAX_FINITE_CASE_VARS = 4
MAX_FINITE_CASE_COMBINATIONS = 64
MAX_FINITE_UNION_CTORS = 16
MAX_NAT_AFFINE_PAIRS = 256
_MAX_AFFINE_ATOMS = 16
_MAX_AFFINE_INPUTS = 32
_MAX_AFFINE_BITS = 64
_MAX_AFFINE_LITERAL = 256
_MAX_AFFINE_CUTS = 8
_MAX_AFFINE_CUT_DIVISOR = 256


@dataclass(frozen=True)
class _ProofEdge:
    dst: int
    eq_type: _Term | None
    proof: _Term | None
    reverse: bool = False


class VersionedEGraph:
    """Trail-backed versioned e-graph for branch-scoped proof reconstruction."""

    def __init__(self, elaborator: _Elaborator) -> None:
        self.elab = elaborator
        self.nodes: list[_Term] = []
        self.term_to_id: dict[_Term, int] = {}
        self.union_parent: list[int] = []
        self.class_members: dict[int, list[int]] = {}
        self.parents_of_class: dict[int, list[int]] = {}
        self.signature_table: dict[tuple[object, ...], int] = {}
        self.proof_edges: dict[int, list[_ProofEdge]] = defaultdict(list)
        self.merge_count = 0

        self._undo_trail: list[tuple[object, ...]] = []
        self._versions: list[tuple[int, int, int]] = []

    def push_version(self) -> int:
        """Start a nested e-graph scope whose merges and nodes roll back on pop."""
        self._versions.append((len(self.nodes), len(self._undo_trail), self.merge_count))
        return len(self._versions)

    def pop_version(self) -> None:
        """Roll back every node, union, signature entry, and proof edge in the top version."""
        if not self._versions:
            raise ValueError("cannot pop from empty VersionedEGraph version stack")
        node_count, trail_length, previous_merge_count = self._versions.pop()
        self.merge_count = previous_merge_count
        while len(self._undo_trail) > trail_length:
            entry = self._undo_trail.pop()
            kind = entry[0]
            if kind == "proof_edge":
                _, lhs_id, rhs_id = cast("tuple[str, int, int]", entry)
                self.proof_edges[lhs_id].pop()
                self.proof_edges[rhs_id].pop()
            elif kind == "signature":
                _, key, previous_id = cast("tuple[str, tuple[object, ...], int | None]", entry)
                if previous_id is None:
                    self.signature_table.pop(key, None)
                else:
                    self.signature_table[key] = previous_id
            elif kind == "parent_node":
                _, class_root = cast("tuple[str, int]", entry)
                self.parents_of_class[class_root].pop()
            elif kind == "class_parents":
                _, kept_root, merged_root, merged_parents = cast("tuple[str, int, int, list[int]]", entry)
                if merged_parents:
                    del self.parents_of_class[kept_root][-len(merged_parents) :]
                self.parents_of_class[merged_root] = merged_parents
            elif kind == "class_members":
                _, kept_root, merged_root, merged_members = cast("tuple[str, int, int, list[int]]", entry)
                if merged_members:
                    del self.class_members[kept_root][-len(merged_members) :]
                self.class_members[merged_root] = merged_members
            elif kind == "union_parent":
                _, merged_root, previous_parent = cast("tuple[str, int, int]", entry)
                self.union_parent[merged_root] = previous_parent
        while len(self.nodes) > node_count:
            node_id = len(self.nodes) - 1
            term = self.nodes.pop()
            self.term_to_id.pop(term, None)
            self.union_parent.pop()
            self.class_members.pop(node_id, None)
            self.parents_of_class.pop(node_id, None)
            self.proof_edges.pop(node_id, None)

    def find(self, node_id: int) -> int:
        parent_id = self.union_parent[node_id]
        return node_id if parent_id == node_id else self.find(parent_id)

    def _decompose_slotted(
        self, term: _Term,
    ) -> tuple[object, tuple[_Term, ...], Callable[[Sequence[_Term]], _Term]] | None:
        """Decompose ``lam``/``pi``/``let`` into an alpha-canonical slotted template and bound-free holes."""
        if term.kind not in {"lam", "pi", "let"}:
            return None
        holes: list[_Term] = []

        def const_rebuilder(node: _Term) -> Callable[[Sequence[_Term]], _Term]:
            return lambda _hs: node

        def hole_rebuilder(idx: int) -> Callable[[Sequence[_Term]], _Term]:
            return lambda hs: hs[idx]

        def walk(
            cur: _Term, bound: dict[int, int], *, allow_hole: bool,
        ) -> tuple[object, Callable[[Sequence[_Term]], _Term]] | None:
            cur = self.elab.resolve(cur)
            if cur.kind in {"meta", "fix"}:
                return None
            if cur.kind == "var":
                vid = cast("int", cur.value)
                if vid in bound:
                    return ("$slot", bound[vid]), const_rebuilder(cur)
                if allow_hole and bound:
                    idx = len(holes)
                    holes.append(cur)
                    return ("$hole", idx), hole_rebuilder(idx)
                return ("var", vid), const_rebuilder(cur)
            if allow_hole and bound and cur.kind not in {"sort", "pi"} and not (self.elab.free(cur) & bound.keys()):
                idx = len(holes)
                holes.append(cur)
                return ("$hole", idx), hole_rebuilder(idx)
            if cur.kind in {"lam", "pi"}:
                vid = cast("int", cur.value)
                dom = walk(cur.args[0], bound, allow_hole=False)
                if dom is None:
                    return None
                inner_bound = {**bound, vid: len(bound)}
                body = walk(cur.args[1], inner_bound, allow_hole=(cur.kind == "lam"))
                if body is None:
                    return None
                dom_k, dom_r = dom
                body_k, body_r = body
                kind = cur.kind

                def rebuild_binder(
                    hs: Sequence[_Term],
                    *,
                    _k: str = kind,
                    _v: int = vid,
                    _dr: Callable[[Sequence[_Term]], _Term] = dom_r,
                    _br: Callable[[Sequence[_Term]], _Term] = body_r,
                ) -> _Term:
                    return _term(_k, _dr(hs), _br(hs), value=_v)

                return ("binder", kind, dom_k, body_k), rebuild_binder
            if cur.kind == "let":
                vid = cast("int", cur.value)
                dom = walk(cur.args[0], bound, allow_hole=False)
                val = walk(cur.args[1], bound, allow_hole=bool(bound))
                inner_bound = {**bound, vid: len(bound)}
                body = walk(cur.args[2], inner_bound, allow_hole=True)
                if dom is None or val is None or body is None:
                    return None
                dom_k, dom_r = dom
                val_k, val_r = val
                body_k, body_r = body

                def rebuild_let(
                    hs: Sequence[_Term],
                    *,
                    _v: int = vid,
                    _dr: Callable[[Sequence[_Term]], _Term] = dom_r,
                    _vr: Callable[[Sequence[_Term]], _Term] = val_r,
                    _br: Callable[[Sequence[_Term]], _Term] = body_r,
                ) -> _Term:
                    return _term("let", _dr(hs), _vr(hs), _br(hs), value=_v)

                return ("binder", "let", dom_k, val_k, body_k), rebuild_let
            if cur.kind == "app":
                head, args = self.elab.spine(cur)
                head_res = walk(head, bound, allow_hole=False)
                if head_res is None:
                    return None
                arg_res = [walk(arg, bound, allow_hole=bool(bound)) for arg in args]
                if any(item is None for item in arg_res):
                    return None
                head_k, head_r = head_res
                resolved_args = [cast("tuple[object, Callable[[Sequence[_Term]], _Term]]", a) for a in arg_res]
                arg_keys = tuple(ak for ak, _ in resolved_args)
                arg_rs = tuple(ar for _, ar in resolved_args)

                def rebuild_app(
                    hs: Sequence[_Term],
                    *,
                    _hr: Callable[[Sequence[_Term]], _Term] = head_r,
                    _ars: tuple[Callable[[Sequence[_Term]], _Term], ...] = arg_rs,
                ) -> _Term:
                    return _apps(_hr(hs), *(ar(hs) for ar in _ars))

                return ("app", head_k, arg_keys), rebuild_app
            if not cur.args:
                return ("leaf", cur.kind, cur.value), const_rebuilder(cur)
            child_res = [walk(arg, bound, allow_hole=bool(bound)) for arg in cur.args]
            if any(item is None for item in child_res):
                return None
            resolved_children = [cast("tuple[object, Callable[[Sequence[_Term]], _Term]]", c) for c in child_res]
            child_keys = tuple(ck for ck, _ in resolved_children)
            child_rs = tuple(cr for _, cr in resolved_children)
            kind = cur.kind
            val = cur.value

            def rebuild_node(
                hs: Sequence[_Term],
                *,
                _k: str = kind,
                _v: str | int = val,
                _crs: tuple[Callable[[Sequence[_Term]], _Term], ...] = child_rs,
            ) -> _Term:
                return _Term(_k, _v, tuple(cr(hs) for cr in _crs))

            return ("node", kind, val, child_keys), rebuild_node

        walked = walk(term, {}, allow_hole=False)
        if walked is None:
            return None
        template_key, rebuild_fn = walked
        return ("slotted", template_key), tuple(holes), rebuild_fn

    def _decompose(self, term: _Term) -> tuple[object, tuple[_Term, ...]] | None:
        if term.kind == "app":
            head, args = self.elab.spine(term)
            if args and head.kind not in {"pi", "lam", "let", "fix", "meta"}:
                return ("app", head), tuple(args)
            return None
        if term.kind in {"lam", "pi", "let"}:
            slotted = self._decompose_slotted(term)
            if slotted is not None:
                return slotted[0], slotted[1]
            return None
        if term.kind not in {"fix", "meta"} and term.args:
            return (term.kind, term.value), term.args
        return None

    def _record_signature(self, key: tuple[object, ...], node_id: int) -> None:
        previous_id = self.signature_table.get(key)
        if previous_id == node_id:
            return
        self._undo_trail.append(("signature", key, previous_id))
        self.signature_table[key] = node_id

    def _add_proof_edge(
        self, lhs_id: int, rhs_id: int, eq_type: _Term | None, proof: _Term | None,
    ) -> None:
        self.proof_edges[lhs_id].append(_ProofEdge(rhs_id, eq_type, proof, False))
        self.proof_edges[rhs_id].append(_ProofEdge(lhs_id, eq_type, proof, True))
        self._undo_trail.append(("proof_edge", lhs_id, rhs_id))

    def intern(self, term: _Term) -> int | None:
        """Intern ``term`` (and first-order subterms), discovering congruences."""
        resolved = self.elab.resolve(term)
        if resolved in self.term_to_id:
            return self.term_to_id[resolved]
        if len(self.nodes) >= MAX_EGRAPH_NODES:
            return None

        decomposition = self._decompose(resolved)
        child_ids: list[int] = []
        if decomposition is not None:
            op_key, children = decomposition
            if isinstance(op_key, tuple) and op_key[0] == "app":
                head_term = cast("_Term", op_key[1])
                if self.intern(head_term) is None:
                    return None
            for child in children:
                child_id = self.intern(child)
                if child_id is None:
                    return None
                child_ids.append(child_id)
        if resolved in self.term_to_id:
            return self.term_to_id[resolved]
        if len(self.nodes) >= MAX_EGRAPH_NODES:
            return None

        node_id = len(self.nodes)
        self.nodes.append(resolved)
        self.term_to_id[resolved] = node_id
        self.union_parent.append(node_id)
        self.class_members[node_id] = [node_id]
        self.parents_of_class[node_id] = []

        if decomposition is not None:
            op_key, _ = decomposition
            seen_roots: set[int] = set()
            child_roots: list[int] = []
            for child_id in child_ids:
                child_root = self.find(child_id)
                child_roots.append(child_root)
                if child_root not in seen_roots:
                    seen_roots.add(child_root)
                    self.parents_of_class[child_root].append(node_id)
                    self._undo_trail.append(("parent_node", child_root))
            signature = (op_key, tuple(child_roots))
            existing_id = self.signature_table.get(signature)
            if existing_id is not None:
                self._merge_worklist([(node_id, existing_id, None, None)])
            else:
                self._record_signature(signature, node_id)
        return node_id

    def assert_equality(self, eq_type: _Term, lhs: _Term, rhs: _Term, proof: _Term) -> bool:
        """Record ``proof : Eq eq_type lhs rhs`` and close under congruence."""
        lhs_id = self.intern(lhs)
        rhs_id = self.intern(rhs)
        if lhs_id is None or rhs_id is None:
            return False
        if self.find(lhs_id) == self.find(rhs_id):
            return True
        return self._merge_worklist([(lhs_id, rhs_id, eq_type, proof)])

    def _merge_worklist(
        self, initial: list[tuple[int, int, _Term | None, _Term | None]],
    ) -> bool:
        pending = deque(initial)
        while pending:
            lhs_id, rhs_id, eq_type, proof = pending.popleft()
            kept_root = self.find(lhs_id)
            merged_root = self.find(rhs_id)
            if kept_root == merged_root:
                continue
            if self.merge_count >= MAX_EGRAPH_MERGES:
                return False
            self.merge_count += 1
            self._add_proof_edge(lhs_id, rhs_id, eq_type, proof)
            if len(self.class_members[kept_root]) < len(self.class_members[merged_root]):
                kept_root, merged_root = merged_root, kept_root
            self._undo_trail.append(("union_parent", merged_root, self.union_parent[merged_root]))
            self.union_parent[merged_root] = kept_root
            merged_members = self.class_members.pop(merged_root)
            self.class_members[kept_root].extend(merged_members)
            self._undo_trail.append(("class_members", kept_root, merged_root, merged_members))

            merged_parents = self.parents_of_class.pop(merged_root, [])
            self.parents_of_class[kept_root].extend(merged_parents)
            self._undo_trail.append(("class_parents", kept_root, merged_root, merged_parents))

            for parent_id in merged_parents:
                decomposition = self._decompose(self.nodes[parent_id])
                if decomposition is None:
                    continue
                op_key, children = decomposition
                signature = (op_key, tuple(self.find(self.term_to_id[self.elab.resolve(c)]) for c in children))
                existing_id = self.signature_table.get(signature)
                if existing_id is not None and self.find(existing_id) != self.find(parent_id):
                    pending.append((parent_id, existing_id, None, None))
                else:
                    self._record_signature(signature, parent_id)
        return True

    def equivalent(self, lhs: _Term, rhs: _Term) -> bool:
        """Return whether ``lhs`` and ``rhs`` sit in the same e-class."""
        self.push_version()
        try:
            lhs_id = self.intern(lhs)
            rhs_id = self.intern(rhs)
            return lhs_id is not None and rhs_id is not None and self.find(lhs_id) == self.find(rhs_id)
        finally:
            self.pop_version()

    def explain(self, goal_type: _Term, lhs: _Term, rhs: _Term) -> _Term | None:
        """Synthesize an axiom-free Gallina proof of ``Eq goal_type lhs rhs`` if equivalent."""
        self.push_version()
        try:
            return self._explain_pair(goal_type, lhs, rhs, set())
        finally:
            self.pop_version()

    @staticmethod
    def _uses_prelude_lemma(term: _Term) -> bool:
        stack = [term]
        while stack:
            cur = stack.pop()
            if cur.kind == "const" and isinstance(cur.value, str) and cur.value.startswith("holdfast_"):
                return True
            stack.extend(cur.args)
        return False

    def _explain_pair(
        self,
        goal_type: _Term,
        lhs: _Term,
        rhs: _Term,
        visited_pairs: set[tuple[int, int]],
    ) -> _Term | None:
        resolved_lhs = self.elab.resolve(lhs)
        resolved_rhs = self.elab.resolve(rhs)
        if resolved_lhs == resolved_rhs:
            return _apps(_constant("Refl"), goal_type, resolved_lhs)
        lhs_id = self.intern(resolved_lhs)
        rhs_id = self.intern(resolved_rhs)
        if lhs_id is None or rhs_id is None or self.find(lhs_id) != self.find(rhs_id):
            return None
        pair_key = (min(lhs_id, rhs_id), max(lhs_id, rhs_id))
        if pair_key in visited_pairs:
            return None
        visited_pairs.add(pair_key)
        try:
            # BFS counts edges. A congruence edge may require several subproofs.
            queue = deque([lhs_id])
            predecessors: dict[int, tuple[int, _ProofEdge] | None] = {lhs_id: None}
            remaining_steps = MAX_EXPLAIN_STEPS
            while queue and rhs_id not in predecessors:
                current_id = queue.popleft()
                for edge in self.proof_edges[current_id]:
                    remaining_steps -= 1
                    if remaining_steps < 0:
                        return None
                    if edge.dst not in predecessors:
                        predecessors[edge.dst] = (current_id, edge)
                        queue.append(edge.dst)
                        if edge.dst == rhs_id:
                            break
            if rhs_id not in predecessors:
                return None
            path: list[tuple[int, _ProofEdge]] = []
            cursor = rhs_id
            while cursor != lhs_id:
                entry = predecessors[cursor]
                if entry is None:
                    return None
                parent_id, edge = entry
                path.append((parent_id, edge))
                cursor = parent_id
            path.reverse()

            step_terms: list[tuple[_Term, _Term, _Term]] = []
            for src_id, edge in path:
                source_term = self.nodes[src_id]
                target_term = self.nodes[edge.dst]
                if edge.proof is not None and edge.eq_type is not None:
                    saved = self.elab.snapshot_metas()
                    if not self.elab._try_unify(edge.eq_type, goal_type):
                        self.elab.restore_metas(saved)
                        return None
                    step_proof = (
                        _apps(_constant("Symm"), goal_type, target_term, source_term, edge.proof)
                        if edge.reverse
                        else edge.proof
                    )
                else:
                    step_proof = self._explain_congruence(goal_type, source_term, target_term, visited_pairs)
                    if step_proof is None:
                        return None
                step_terms.append((source_term, target_term, step_proof))

            if not step_terms:
                return _apps(_constant("Refl"), goal_type, resolved_lhs)
            start_term, end_term, chain_proof = step_terms[0]
            for _, next_term, next_proof in step_terms[1:]:
                chain_proof = _apps(
                    _constant("Trans"), goal_type, start_term, end_term, next_term, chain_proof, next_proof,
                )
                end_term = next_term

            if not self._uses_prelude_lemma(chain_proof):
                saved_metas = self.elab.snapshot_metas()
                try:
                    inferred = self.elab.infer(chain_proof)
                    expected = _apps(_constant("Eq"), goal_type, resolved_lhs, resolved_rhs)
                    if not self.elab.convertible(inferred, expected):
                        self.elab.restore_metas(saved_metas)
                        return None
                except HoldFastError:
                    self.elab.restore_metas(saved_metas)
                    return None
            return chain_proof
        finally:
            visited_pairs.discard(pair_key)

    def _synthesize_congruence_chain(
        self,
        goal_type: _Term,
        l_args: tuple[_Term, ...],
        r_args: tuple[_Term, ...],
        rebuild: Callable[[Sequence[_Term]], _Term],
        visited_pairs: set[tuple[int, int]],
    ) -> _Term | None:
        current_args = list(l_args)
        acc_start: _Term | None = None
        acc_curr: _Term | None = None
        acc_proof: _Term | None = None

        for idx, (a_i, b_i) in enumerate(zip(l_args, r_args, strict=True)):
            if a_i == b_i:
                continue
            saved = self.elab.snapshot_metas()
            try:
                arg_ty = self.elab.infer(a_i)
                arg_ty_b = self.elab.infer(b_i)
                if not self.elab.convertible(arg_ty, arg_ty_b):
                    self.elab.restore_metas(saved)
                    return None
                if not self.elab._try_unify(self.elab.infer(arg_ty), _SORT):
                    self.elab.restore_metas(saved)
                    return None
            except HoldFastError:
                self.elab.restore_metas(saved)
                return None

            sub_p = self._explain_pair(arg_ty, a_i, b_i, visited_pairs)
            if sub_p is None:
                self.elab.restore_metas(saved)
                return None

            z = self.elab.fresh(arg_ty)
            z_id = cast("int", z.value)
            ctx_args = [*current_args[:idx], z, *current_args[idx + 1 :]]
            ctx_term = rebuild(ctx_args)
            try:
                ctx_ty = self.elab.infer(ctx_term)
                if z_id in self.elab.free(ctx_ty):
                    self.elab.restore_metas(saved)
                    return None
                if not self.elab._try_unify(self.elab.infer(ctx_ty), _SORT):
                    self.elab.restore_metas(saved)
                    return None
                if not self.elab._try_unify(ctx_ty, goal_type):
                    self.elab.restore_metas(saved)
                    return None
            except HoldFastError:
                self.elab.restore_metas(saved)
                return None

            lam = _term("lam", arg_ty, ctx_term, value=z_id)
            step_p = _apps(_constant("Congr"), arg_ty, goal_type, a_i, b_i, lam, sub_p)
            before_term = rebuild(current_args)
            current_args[idx] = b_i
            after_term = rebuild(current_args)
            if acc_proof is None or acc_start is None or acc_curr is None:
                acc_start = before_term
                acc_curr = after_term
                acc_proof = step_p
            else:
                acc_proof = _apps(
                    _constant("Trans"), goal_type, acc_start, acc_curr, after_term, acc_proof, step_p,
                )
                acc_curr = after_term
        return acc_proof

    def _explain_congruence(
        self,
        goal_type: _Term,
        lhs: _Term,
        rhs: _Term,
        visited_pairs: set[tuple[int, int]],
    ) -> _Term | None:
        if lhs == rhs:
            return _apps(_constant("Refl"), goal_type, lhs)
        if lhs.kind in {"lam", "pi", "let"} and rhs.kind == lhs.kind:
            sl_l = self._decompose_slotted(lhs)
            sl_r = self._decompose_slotted(rhs)
            if sl_l is None or sl_r is None or sl_l[0] != sl_r[0] or len(sl_l[1]) != len(sl_r[1]):
                return None
            if sl_l[1] == sl_r[1]:
                return _apps(_constant("Refl"), goal_type, lhs) if self.elab.convertible(lhs, rhs) else None
            return self._synthesize_congruence_chain(goal_type, sl_l[1], sl_r[1], sl_l[2], visited_pairs)
        decomp_l = self._decompose(lhs)
        decomp_r = self._decompose(rhs)
        if decomp_l is None or decomp_r is None or decomp_l[0] != decomp_r[0]:
            return None
        op_key, l_args = decomp_l
        _, r_args = decomp_r
        if len(l_args) != len(r_args):
            return None

        is_app = isinstance(op_key, tuple) and op_key[0] == "app"
        head_term = cast("_Term", op_key[1]) if is_app else None

        def rebuild(args_seq: Sequence[_Term]) -> _Term:
            if is_app and head_term is not None:
                return _apps(head_term, *args_seq)
            return _Term(lhs.kind, lhs.value, tuple(args_seq))

        return self._synthesize_congruence_chain(goal_type, l_args, r_args, rebuild, visited_pairs)

    def saturate_equalizer(self, max_rounds: int = 4) -> None:
        """Apply bounded Mizar-style algebraic properties, reductions, and Nat polynomial merges."""
        truth = _term("bool", value=1)
        false_t = _term("bool", value=0)
        refl_true = _apps(_constant("Refl"), _BOOL, truth)
        comm_specs: dict[str, tuple[_Term, str, _IntSpec | None]] = {
            "&&": (_BOOL, "holdfast_and_comm", None),
            "||": (_BOOL, "holdfast_or_comm", None),
            "eq_bool": (_BOOL, "holdfast_eq_bool_comm", None),
            "<==>": (_BOOL, "holdfast_eq_bool_comm", None),
            "ne_bool": (_BOOL, "holdfast_ne_bool_comm", None),
            "eq_nat": (_BOOL, "holdfast_eq_nat_comm", None),
            "ne_nat": (_BOOL, "holdfast_ne_nat_comm", None),
        }
        ac_specs: dict[str, tuple[_IntSpec, str, str]] = {}
        for spec in _INT_SPECS.values():
            comm_specs[f"int_eq_{spec.name}"] = (_BOOL, "holdfast_int_eq_comm", spec)
            comm_specs[f"int_ne_{spec.name}"] = (_BOOL, "holdfast_int_ne_comm", spec)
            comm_specs[f"int_add_{spec.name}"] = (spec.const, "holdfast_int_add_comm", spec)
            comm_specs[f"int_and_{spec.name}"] = (spec.const, "holdfast_int_and_comm", spec)
            comm_specs[f"int_or_{spec.name}"] = (spec.const, "holdfast_int_or_comm", spec)
            comm_specs[f"int_xor_{spec.name}"] = (spec.const, "holdfast_int_xor_comm", spec)
            ac_specs[f"int_add_{spec.name}"] = (spec, "holdfast_int_add_comm", "holdfast_int_add_assoc")
            ac_specs[f"int_and_{spec.name}"] = (spec, "holdfast_int_and_comm", "holdfast_int_and_assoc")
            ac_specs[f"int_or_{spec.name}"] = (spec, "holdfast_int_or_comm", "holdfast_int_or_assoc")
            ac_specs[f"int_xor_{spec.name}"] = (spec, "holdfast_int_xor_comm", "holdfast_int_xor_assoc")

        polynomial_prover = NatPolynomialEqualityProver(self.elab)

        for _ in range(max_rounds):
            before_merges = self.merge_count
            snapshot_count = len(self.nodes)
            comm_seen: dict[tuple[str, int, int], tuple[int, _Term, _Term, _Term]] = {}
            ac_buckets: dict[tuple[str, tuple[int, ...]], list[int]] = defaultdict(list)
            nat_candidates: list[int] = []

            for node_id in range(snapshot_count):
                if self.merge_count >= MAX_EGRAPH_MERGES or len(self.nodes) >= MAX_EGRAPH_NODES:
                    break
                node = self.nodes[node_id]
                if node.kind == "nat":
                    nat_candidates.append(node_id)
                    continue
                head, args = self.elab.spine(node)
                if head.kind != "const" or not isinstance(head.value, str):
                    continue
                cname = head.value

                # 1. Involutiveness: !!b == b and ~~x == x
                if cname == "!" and len(args) == 1:
                    inner = self.elab.resolve(args[0])
                    inner_head, inner_args = self.elab.spine(inner)
                    if inner_head == _constant("!") and len(inner_args) == 1:
                        self.assert_equality(
                            _BOOL, node, inner_args[0],
                            _app(_constant("holdfast_not_involutive"), inner_args[0]),
                        )
                    continue
                if cname.startswith("int_not_") and len(args) == 1:
                    spec = _INT_SPECS.get(cname[len("int_not_") :])
                    if spec is not None:
                        inner = self.elab.resolve(args[0])
                        inner_head, inner_args = self.elab.spine(inner)
                        if inner_head == head and len(inner_args) == 1:
                            self.assert_equality(
                                spec.const,
                                node,
                                inner_args[0],
                                _apps(
                                    _constant("holdfast_int_not_involutive"), _term("nat", value=spec.tag), inner_args[0],
                                ),
                            )
                    continue

                if cname == "Seq_Take" and len(args) == 3:
                    inner = self.elab.resolve(args[1])
                    inner_head, inner_args = self.elab.spine(inner)
                    if inner_head == head and len(inner_args) == 3:
                        outer_count_id = self.term_to_id.get(self.elab.resolve(args[2]))
                        inner_count_id = self.term_to_id.get(self.elab.resolve(inner_args[2]))
                        if (outer_count_id is not None and inner_count_id is not None
                                and self.find(outer_count_id) == self.find(inner_count_id)):
                            idempotence_proof = _apps(
                                _constant("holdfast_Seq_take_idempotent"),
                                inner_args[0], inner_args[2], inner_args[1],
                            )
                            if args[2] == inner_args[2]:
                                self.assert_equality(
                                    _apps(_constant("Seq"), args[0]), node, inner, idempotence_proof,
                                )
                            elif (count_proof := self.explain(_NAT, args[2], inner_args[2])) is not None:
                                sequence_type = _apps(_constant("Seq"), args[0])
                                z = self.elab.fresh(_NAT)
                                lam = _term("lam", _NAT, _apps(head, args[0], inner, z), value=cast("int", z.value))
                                congruence_proof = _apps(
                                    _constant("Congr"), _NAT, sequence_type, args[2], inner_args[2], lam, count_proof,
                                )
                                self.assert_equality(
                                    sequence_type,
                                    node,
                                    inner,
                                    _apps(
                                        _constant("Trans"), sequence_type, node,
                                        _apps(head, args[0], inner, inner_args[2]),
                                        inner, congruence_proof, idempotence_proof,
                                    ),
                                )
                    continue

                if cname == "Succ" and len(args) == 1:
                    nat_candidates.append(node_id)
                    if (arg_id := self.term_to_id.get(self.elab.resolve(args[0]))) is not None:
                        nat_candidates.append(arg_id)
                    continue

                if len(args) != 2:
                    continue

                if cname in {"+", "*"}:
                    nat_candidates.append(node_id)
                    nat_candidates.extend(
                        arg_id for arg in args
                        if (arg_id := self.term_to_id.get(self.elab.resolve(arg))) is not None
                    )
                elif cname in {"eq_nat", "ne_nat", "<", "<=", ">", ">="}:
                    nat_candidates.extend(
                        arg_id for arg in args
                        if (arg_id := self.term_to_id.get(self.elab.resolve(arg))) is not None
                    )

                lhs = self.elab.resolve(args[0])
                rhs = self.elab.resolve(args[1])
                lhs_id = self.term_to_id.get(lhs)
                rhs_id = self.term_to_id.get(rhs)
                if lhs_id is None or rhs_id is None:
                    continue
                lhs_root = self.find(lhs_id)
                rhs_root = self.find(rhs_id)

                # 2. Boolean reductions & idempotence
                if cname == "&&":
                    self._saturate_bool_and(node, lhs, rhs, lhs_root, rhs_root, truth, false_t)
                elif cname == "||":
                    self._saturate_bool_or(node, lhs, rhs, lhs_root, rhs_root, truth, false_t)

                # 3. Fixed-width integer reductions & idempotence
                if cname.startswith("int_"):
                    self._saturate_int_binary(node, head, cname, lhs, rhs, lhs_root, rhs_root, refl_true)

                # 4. Commutativity (zero speculative nodes: only merge when swapped partner exists)
                if (comm_spec := comm_specs.get(cname)) is not None:
                    eq_type, comm_lemma, int_spec = comm_spec
                    canonical_key = (cname, min(lhs_root, rhs_root), max(lhs_root, rhs_root))
                    previous = comm_seen.get(canonical_key)
                    if previous is None:
                        comm_seen[canonical_key] = (node_id, head, lhs, rhs)
                    else:
                        previous_id, _, previous_lhs, previous_rhs = previous
                        if self.find(previous_id) != self.find(node_id):
                            previous_lhs_root = self.find(self.term_to_id[previous_lhs])
                            previous_rhs_root = self.find(self.term_to_id[previous_rhs])
                            if lhs_root == previous_rhs_root and rhs_root == previous_lhs_root:
                                swapped = _apps(head, rhs, lhs)
                                comm_proof = (
                                    _apps(_constant(comm_lemma), _term("nat", value=int_spec.tag), lhs, rhs)
                                    if int_spec is not None
                                    else _apps(_constant(comm_lemma), lhs, rhs)
                                )
                                self.assert_equality(eq_type, node, swapped, comm_proof)

                # 5. AC grouping for associative-commutative integer operators
                if cname in ac_specs:
                    leaves = self._flatten_ac(head, node)
                    if 3 <= len(leaves) <= MAX_AC_LEAVES:
                        leaf_roots: list[int] = []
                        all_interned = True
                        for leaf in leaves:
                            leaf_id = self.term_to_id.get(self.elab.resolve(leaf))
                            if leaf_id is None:
                                all_interned = False
                                break
                            leaf_roots.append(self.find(leaf_id))
                        if all_interned:
                            ac_buckets[(cname, tuple(sorted(leaf_roots)))].append(node_id)

            # Merge AC buckets that share the same sorted multiset of argument e-class roots
            for (cname, _), group in ac_buckets.items():
                if len(group) < 2 or self.merge_count >= MAX_EGRAPH_MERGES:
                    continue
                int_spec, comm_lemma, assoc_lemma = ac_specs[cname]
                representative_id = group[0]
                rep_node = self.nodes[representative_id]
                rep_canon, rep_proof = self._ac_canonicalize(
                    _constant(cname), int_spec, comm_lemma, assoc_lemma, rep_node,
                )
                if rep_proof is None:
                    continue
                for other_id in group[1:]:
                    if self.find(other_id) == self.find(representative_id):
                        continue
                    other_node = self.nodes[other_id]
                    other_canon, other_proof = self._ac_canonicalize(
                        _constant(cname), int_spec, comm_lemma, assoc_lemma, other_node,
                    )
                    if other_proof is None or rep_canon != other_canon:
                        continue
                    equality_proof = _apps(
                        _constant("Trans"),
                        int_spec.const,
                        rep_node,
                        rep_canon,
                        other_node,
                        rep_proof,
                        _apps(_constant("Symm"), int_spec.const, other_node, other_canon, other_proof),
                    )
                    self.assert_equality(int_spec.const, rep_node, other_node, equality_proof)

            # 6. Reflective Nat polynomial equivalence modulo e-graph classes
            if nat_candidates and self.merge_count < MAX_EGRAPH_MERGES:
                poly_buckets: dict[tuple[tuple[tuple[int, ...], int], ...], list[int]] = defaultdict(list)
                seen_nat: set[int] = set()
                for node_id in nat_candidates:
                    if node_id in seen_nat:
                        continue
                    seen_nat.add(node_id)
                    polynomial_key = polynomial_prover.polynomial_key(self, self.nodes[node_id])
                    if polynomial_key is not None:
                        poly_buckets[polynomial_key].append(node_id)
                for group in poly_buckets.values():
                    if len(group) < 2 or self.merge_count >= MAX_EGRAPH_MERGES:
                        continue
                    representative_id = group[0]
                    rep_node = self.nodes[representative_id]
                    for other_id in group[1:]:
                        if self.find(other_id) == self.find(representative_id):
                            continue
                        other_node = self.nodes[other_id]
                        if (polynomial_proof := polynomial_prover.prove_equal_mod_egraph(
                            self, rep_node, other_node,
                        )) is not None:
                            self.assert_equality(_NAT, rep_node, other_node, polynomial_proof)

            if self.merge_count == before_merges:
                break

    def _saturate_bool_and(
        self, node: _Term, a: _Term, b: _Term, lhs_root: int, rhs_root: int, truth: _Term, false_t: _Term,
    ) -> None:
        tid_true = self.term_to_id.get(truth)
        tid_false = self.term_to_id.get(false_t)
        true_root = self.find(tid_true) if tid_true is not None else -1
        false_root = self.find(tid_false) if tid_false is not None else -1
        if lhs_root == rhs_root:
            if a == b:
                self.assert_equality(_BOOL, node, a, _app(_constant("holdfast_and_idem"), a))
            elif (p_ab := self.explain(_BOOL, a, b)) is not None:
                z = self.elab.fresh(_BOOL)
                lam = _term("lam", _BOOL, _apps(_constant("&&"), a, z), value=cast("int", z.value))
                step = _apps(_constant("Congr"), _BOOL, _BOOL, a, b, lam, p_ab)
                p_idem = _app(_constant("holdfast_and_idem"), a)
                self.assert_equality(
                    _BOOL,
                    node,
                    a,
                    _apps(_constant("Trans"), _BOOL, node, _apps(_constant("&&"), a, a), a, _apps(_constant("Symm"), _BOOL, _apps(_constant("&&"), a, a), node, step), p_idem),
                )
        elif b == truth or rhs_root == true_root:
            if b == truth:
                self.assert_equality(_BOOL, node, a, _app(_constant("holdfast_bool_and_true_r"), a))
            elif (p_bt := self.explain(_BOOL, b, truth)) is not None:
                z = self.elab.fresh(_BOOL)
                lam = _term("lam", _BOOL, _apps(_constant("&&"), a, z), value=cast("int", z.value))
                step = _apps(_constant("Congr"), _BOOL, _BOOL, b, truth, lam, p_bt)
                self.assert_equality(
                    _BOOL,
                    node,
                    a,
                    _apps(_constant("Trans"), _BOOL, node, _apps(_constant("&&"), a, truth), a, step, _app(_constant("holdfast_bool_and_true_r"), a)),
                )
        elif a == truth or lhs_root == true_root:
            if a == truth:
                self.assert_equality(
                    _BOOL,
                    node,
                    b,
                    _apps(_constant("Trans"), _BOOL, node, _apps(_constant("&&"), b, truth), b, _apps(_constant("holdfast_and_comm"), a, b), _app(_constant("holdfast_bool_and_true_r"), b)),
                )
        elif b == false_t or rhs_root == false_root:
            if b == false_t:
                self.assert_equality(_BOOL, node, false_t, _app(_constant("holdfast_bool_and_false_r"), a))
        elif a == false_t or lhs_root == false_root:
            if a == false_t:
                self.assert_equality(
                    _BOOL,
                    node,
                    false_t,
                    _apps(_constant("Trans"), _BOOL, node, _apps(_constant("&&"), b, false_t), false_t, _apps(_constant("holdfast_and_comm"), a, b), _app(_constant("holdfast_bool_and_false_r"), b)),
                )
        else:
            bh, ba = self.elab.spine(b)
            if bh == _constant("!") and len(ba) == 1:
                neg_id = self.term_to_id.get(self.elab.resolve(ba[0]))
                if neg_id is not None and self.find(neg_id) == lhs_root and a == ba[0]:
                    self.assert_equality(_BOOL, node, false_t, _app(_constant("holdfast_bool_and_not_r"), a))
            ah, aa = self.elab.spine(a)
            if ah == _constant("!") and len(aa) == 1:
                neg_id = self.term_to_id.get(self.elab.resolve(aa[0]))
                if neg_id is not None and self.find(neg_id) == rhs_root and b == aa[0]:
                    self.assert_equality(
                        _BOOL,
                        node,
                        false_t,
                        _apps(_constant("Trans"), _BOOL, node, _apps(_constant("&&"), b, a), false_t, _apps(_constant("holdfast_and_comm"), a, b), _app(_constant("holdfast_bool_and_not_r"), b)),
                    )

    def _saturate_bool_or(
        self, node: _Term, a: _Term, b: _Term, lhs_root: int, rhs_root: int, truth: _Term, false_t: _Term,
    ) -> None:
        tid_true = self.term_to_id.get(truth)
        tid_false = self.term_to_id.get(false_t)
        true_root = self.find(tid_true) if tid_true is not None else -1
        false_root = self.find(tid_false) if tid_false is not None else -1
        if lhs_root == rhs_root:
            if a == b:
                self.assert_equality(_BOOL, node, a, _app(_constant("holdfast_or_idem"), a))
            elif (p_ab := self.explain(_BOOL, a, b)) is not None:
                z = self.elab.fresh(_BOOL)
                lam = _term("lam", _BOOL, _apps(_constant("||"), a, z), value=cast("int", z.value))
                step = _apps(_constant("Congr"), _BOOL, _BOOL, a, b, lam, p_ab)
                p_idem = _app(_constant("holdfast_or_idem"), a)
                self.assert_equality(
                    _BOOL,
                    node,
                    a,
                    _apps(_constant("Trans"), _BOOL, node, _apps(_constant("||"), a, a), a, _apps(_constant("Symm"), _BOOL, _apps(_constant("||"), a, a), node, step), p_idem),
                )
        elif b == false_t or rhs_root == false_root:
            if b == false_t:
                self.assert_equality(_BOOL, node, a, _app(_constant("holdfast_bool_or_false_r"), a))
            elif (p_bf := self.explain(_BOOL, b, false_t)) is not None:
                z = self.elab.fresh(_BOOL)
                lam = _term("lam", _BOOL, _apps(_constant("||"), a, z), value=cast("int", z.value))
                step = _apps(_constant("Congr"), _BOOL, _BOOL, b, false_t, lam, p_bf)
                self.assert_equality(
                    _BOOL,
                    node,
                    a,
                    _apps(_constant("Trans"), _BOOL, node, _apps(_constant("||"), a, false_t), a, step, _app(_constant("holdfast_bool_or_false_r"), a)),
                )
        elif a == false_t or lhs_root == false_root:
            if a == false_t:
                self.assert_equality(
                    _BOOL,
                    node,
                    b,
                    _apps(_constant("Trans"), _BOOL, node, _apps(_constant("||"), b, false_t), b, _apps(_constant("holdfast_or_comm"), a, b), _app(_constant("holdfast_bool_or_false_r"), b)),
                )
        elif b == truth or rhs_root == true_root:
            if b == truth:
                self.assert_equality(_BOOL, node, truth, _app(_constant("holdfast_bool_or_true_r"), a))
        elif a == truth or lhs_root == true_root:
            if a == truth:
                self.assert_equality(
                    _BOOL,
                    node,
                    truth,
                    _apps(_constant("Trans"), _BOOL, node, _apps(_constant("||"), b, truth), truth, _apps(_constant("holdfast_or_comm"), a, b), _app(_constant("holdfast_bool_or_true_r"), b)),
                )
        else:
            bh, ba = self.elab.spine(b)
            if bh == _constant("!") and len(ba) == 1:
                neg_id = self.term_to_id.get(self.elab.resolve(ba[0]))
                if neg_id is not None and self.find(neg_id) == lhs_root and a == ba[0]:
                    self.assert_equality(_BOOL, node, truth, _app(_constant("holdfast_bool_or_not_r"), a))
            ah, aa = self.elab.spine(a)
            if ah == _constant("!") and len(aa) == 1:
                neg_id = self.term_to_id.get(self.elab.resolve(aa[0]))
                if neg_id is not None and self.find(neg_id) == rhs_root and b == aa[0]:
                    self.assert_equality(
                        _BOOL,
                        node,
                        truth,
                        _apps(_constant("Trans"), _BOOL, node, _apps(_constant("||"), b, a), truth, _apps(_constant("holdfast_or_comm"), a, b), _app(_constant("holdfast_bool_or_not_r"), b)),
                    )

    def _saturate_int_binary(
        self, node: _Term, head: _Term, cname: str, a: _Term, b: _Term,
        lhs_root: int, rhs_root: int, refl_true: _Term,
    ) -> None:
        if "_" not in cname[4:]:
            return
        prefix, spec_name = cname.rsplit("_", 1)
        spec = _INT_SPECS.get(spec_name)
        if spec is None:
            return
        op = prefix[4:]
        tag = _term("nat", value=spec.tag)
        zero_t = _int_term(spec, 0)

        if lhs_root == rhs_root:
            if op in {"and", "or"}:
                lemma = f"holdfast_int_{op}_idem"
                if a == b:
                    self.assert_equality(spec.const, node, a, _apps(_constant(lemma), tag, a))
                elif (p_ab := self.explain(spec.const, a, b)) is not None:
                    z = self.elab.fresh(spec.const)
                    lam = _term("lam", spec.const, _apps(head, a, z), value=cast("int", z.value))
                    step = _apps(_constant("Congr"), spec.const, spec.const, a, b, lam, p_ab)
                    self.assert_equality(
                        spec.const,
                        node,
                        a,
                        _apps(
                            _constant("Trans"),
                            spec.const,
                            node,
                            _apps(head, a, a),
                            a,
                            _apps(_constant("Symm"), spec.const, _apps(head, a, a), node, step),
                            _apps(_constant(lemma), tag, a),
                        ),
                    )
            elif op == "xor":
                p_self = _apps(_constant("holdfast_int_xor_self"), tag, a, zero_t, refl_true)
                if a == b:
                    self.assert_equality(spec.const, node, zero_t, p_self)
                elif (p_ab := self.explain(spec.const, a, b)) is not None:
                    z = self.elab.fresh(spec.const)
                    lam = _term("lam", spec.const, _apps(head, a, z), value=cast("int", z.value))
                    step = _apps(_constant("Congr"), spec.const, spec.const, a, b, lam, p_ab)
                    self.assert_equality(
                        spec.const,
                        node,
                        zero_t,
                        _apps(
                            _constant("Trans"),
                            spec.const,
                            node,
                            _apps(head, a, a),
                            zero_t,
                            _apps(_constant("Symm"), spec.const, _apps(head, a, a), node, step),
                            p_self,
                        ),
                    )
            return

        if op not in {"add", "xor", "and", "or"}:
            return
        zero_id = self.term_to_id.get(zero_t)
        zero_root = self.find(zero_id) if zero_id is not None else -1
        if b.kind == "int" and b.value == 0:
            res = zero_t if op == "and" else a
            self.assert_equality(spec.const, node, res, _apps(_constant(f"holdfast_int_{op}_zero_r"), tag, a, b, refl_true))
        elif rhs_root == zero_root and (p_bz := self.explain(spec.const, b, zero_t)) is not None:
            res = zero_t if op == "and" else a
            z = self.elab.fresh(spec.const)
            lam = _term("lam", spec.const, _apps(head, a, z), value=cast("int", z.value))
            step = _apps(_constant("Congr"), spec.const, spec.const, b, zero_t, lam, p_bz)
            self.assert_equality(
                spec.const,
                node,
                res,
                _apps(
                    _constant("Trans"),
                    spec.const,
                    node,
                    _apps(head, a, zero_t),
                    res,
                    step,
                    _apps(_constant(f"holdfast_int_{op}_zero_r"), tag, a, zero_t, refl_true),
                ),
            )
        elif a.kind == "int" and a.value == 0:
            res = zero_t if op == "and" else b
            self.assert_equality(spec.const, node, res, _apps(_constant(f"holdfast_int_{op}_zero_l"), tag, a, b, refl_true))
        elif lhs_root == zero_root and (p_az := self.explain(spec.const, a, zero_t)) is not None:
            res = zero_t if op == "and" else b
            z = self.elab.fresh(spec.const)
            lam = _term("lam", spec.const, _apps(head, z, b), value=cast("int", z.value))
            step = _apps(_constant("Congr"), spec.const, spec.const, a, zero_t, lam, p_az)
            self.assert_equality(
                spec.const,
                node,
                res,
                _apps(
                    _constant("Trans"),
                    spec.const,
                    node,
                    _apps(head, zero_t, b),
                    res,
                    step,
                    _apps(_constant(f"holdfast_int_{op}_zero_l"), tag, zero_t, b, refl_true),
                ),
            )

    def _flatten_ac(self, op_head: _Term, term: _Term, depth: int = 0) -> list[_Term]:
        if depth > MAX_AC_LEAVES:
            return [term]
        resolved = self.elab.resolve(term)
        h, args = self.elab.spine(resolved)
        if h == op_head and len(args) == 2:
            left = self._flatten_ac(op_head, args[0], depth + 1)
            right = self._flatten_ac(op_head, args[1], depth + 1)
            return [*left, *right]
        return [resolved]

    def _ac_canonicalize(
        self,
        op_head: _Term,
        spec: _IntSpec,
        comm_lemma: str,
        assoc_lemma: str,
        term: _Term,
    ) -> tuple[_Term, _Term | None]:
        """Normalize an AC expression to a right-associated, root-sorted chain with proof."""
        ty = spec.const
        tag = _term("nat", value=spec.tag)
        comm_c = _constant(comm_lemma)
        assoc_c = _constant(assoc_lemma)

        def congr_l(l1: _Term, l2: _Term, r: _Term, p: _Term) -> _Term:
            z = self.elab.fresh(ty)
            lam = _term("lam", ty, _apps(op_head, z, r), value=cast("int", z.value))
            return _apps(_constant("Congr"), ty, ty, l1, l2, lam, p)

        def congr_r(left: _Term, r1: _Term, r2: _Term, p: _Term) -> _Term:
            z = self.elab.fresh(ty)
            lam = _term("lam", ty, _apps(op_head, left, z), value=cast("int", z.value))
            return _apps(_constant("Congr"), ty, ty, r1, r2, lam, p)

        def trans(a: _Term, b: _Term, c: _Term, p1: _Term | None, p2: _Term | None) -> tuple[_Term, _Term | None]:
            if p1 is None:
                return c, p2
            if p2 is None:
                return b, p1
            return c, _apps(_constant("Trans"), ty, a, b, c, p1, p2)

        def canon_leaf(leaf: _Term) -> tuple[_Term, _Term | None]:
            res = self.elab.resolve(leaf)
            node_id = self.term_to_id.get(res)
            if node_id is None:
                return res, None
            root = self.find(node_id)
            rep = self.nodes[root]
            if res == rep:
                return res, None
            p = self.explain(ty, res, rep)
            return (rep, p) if p is not None else (res, None)

        def right_assoc(cur: _Term) -> tuple[_Term, _Term | None]:
            cur = self.elab.resolve(cur)
            h, args = self.elab.spine(cur)
            if h != op_head or len(args) != 2:
                return canon_leaf(cur)
            l_cur, r_cur = args
            l_right, p_l = right_assoc(l_cur)
            r_right, p_r = right_assoc(r_cur)
            mid_term = _apps(op_head, l_right, r_right)
            p_acc: _Term | None = None
            if p_l is not None:
                p_acc = congr_l(l_cur, l_right, r_cur, p_l)
            if p_r is not None:
                step_r = congr_r(l_right, r_cur, r_right, p_r)
                _, p_acc = trans(cur, _apps(op_head, l_right, r_cur), mid_term, p_acc, step_r)
            lh, la = self.elab.spine(l_right)
            if lh == op_head and len(la) == 2:
                x, y = la
                step_assoc = _apps(assoc_c, tag, x, y, r_right)
                shifted_inner, p_inner = right_assoc(_apps(op_head, y, r_right))
                res_t = _apps(op_head, x, shifted_inner)
                p_tail = step_assoc if p_inner is None else _apps(
                    _constant("Trans"),
                    ty,
                    mid_term,
                    _apps(op_head, x, _apps(op_head, y, r_right)),
                    res_t,
                    step_assoc,
                    congr_r(x, _apps(op_head, y, r_right), shifted_inner, p_inner),
                )
                _, p_acc = trans(cur, mid_term, res_t, p_acc, p_tail)
                return res_t, p_acc
            return mid_term, p_acc

        def leaf_key(leaf: _Term) -> tuple[int, str]:
            node_id = self.term_to_id.get(leaf)
            return (self.find(node_id) if node_id is not None else -1, repr(leaf))

        def insert_sorted(x: _Term, chain: _Term) -> tuple[_Term, _Term | None]:
            ch, ca = self.elab.spine(chain)
            if ch != op_head or len(ca) != 2:
                if leaf_key(x) <= leaf_key(chain):
                    return _apps(op_head, x, chain), None
                return _apps(op_head, chain, x), _apps(comm_c, tag, x, chain)
            y, ys = ca
            if leaf_key(x) <= leaf_key(y):
                return _apps(op_head, x, chain), None
            # x + (y + ys) == (x + y) + ys == (y + x) + ys == y + (x + ys)
            start = _apps(op_head, x, chain)
            l_assoc = _apps(op_head, _apps(op_head, x, y), ys)
            l_swapped = _apps(op_head, _apps(op_head, y, x), ys)
            r_mid = _apps(op_head, y, _apps(op_head, x, ys))
            p1 = _apps(_constant("Symm"), ty, l_assoc, start, _apps(assoc_c, tag, x, y, ys))
            p2 = congr_l(_apps(op_head, x, y), _apps(op_head, y, x), ys, _apps(comm_c, tag, x, y))
            p3 = _apps(assoc_c, tag, y, x, ys)
            p12 = _apps(_constant("Trans"), ty, start, l_assoc, l_swapped, p1, p2)
            p123 = _apps(_constant("Trans"), ty, start, l_swapped, r_mid, p12, p3)
            inner_sorted, p_ins = insert_sorted(x, ys)
            if p_ins is None:
                return r_mid, p123
            final_t = _apps(op_head, y, inner_sorted)
            p4 = congr_r(y, _apps(op_head, x, ys), inner_sorted, p_ins)
            return final_t, _apps(_constant("Trans"), ty, start, r_mid, final_t, p123, p4)

        def sort_right_chain(chain: _Term) -> tuple[_Term, _Term | None]:
            ch, ca = self.elab.spine(chain)
            if ch != op_head or len(ca) != 2:
                return chain, None
            x, rest = ca
            rest_sorted, p_rest = sort_right_chain(rest)
            mid = _apps(op_head, x, rest_sorted)
            p_lift = congr_r(x, rest, rest_sorted, p_rest) if p_rest is not None else None
            inserted, p_ins = insert_sorted(x, rest_sorted)
            return trans(chain, mid, inserted, p_lift, p_ins)

        try:
            ra_term, p_ra = right_assoc(term)
            sorted_term, p_sort = sort_right_chain(ra_term)
            final_term, p_all = trans(term, ra_term, sorted_term, p_ra, p_sort)
            return final_term, p_all if p_all is not None else _apps(_constant("Refl"), ty, term)
        except HoldFastError:
            return term, None


class _OrderGraphSearch:
    """Shared bounded BFS graph composer for natural-difference and fixed-int order provers."""

    @staticmethod
    def index_by_source[E](edges: list[E], source_of: Callable[[E], _Term]) -> defaultdict[_Term, list[E]]:
        outgoing_edges: defaultdict[_Term, list[E]] = defaultdict(list)
        for edge in edges:
            outgoing_edges[source_of(edge)].append(edge)
        return outgoing_edges

    @staticmethod
    def search[E](
        outgoing_edges: defaultdict[_Term, list[E]],
        starts: tuple[_Term, ...] | list[_Term],
        budget: list[int],
        *,
        max_hops: int | None,
        compose: Callable[[E, E], E | None],
        target_of: Callable[[E], _Term],
        record_better: Callable[[dict[_Term, object], E], bool],
        check: Callable[[E], _Term | None],
    ) -> _Term | None:
        for start in starts:
            best_by_target: dict[_Term, object] = {}
            queue: deque[tuple[E, int]] = deque()
            for edge in outgoing_edges.get(start, ()):
                if (proof := check(edge)) is not None:
                    return proof
                if record_better(best_by_target, edge):
                    queue.append((edge, 1))
            while queue:
                current, hops = queue.popleft()
                if max_hops is not None and hops >= max_hops:
                    continue
                for next_edge in outgoing_edges.get(target_of(current), ()):
                    budget[0] -= 1
                    if budget[0] < 0:
                        return None
                    composed = compose(current, next_edge)
                    if composed is None:
                        continue
                    if (proof := check(composed)) is not None:
                        return proof
                    if record_better(best_by_target, composed):
                        queue.append((composed, hops + 1))
        return None


@dataclass(frozen=True)
class _NatDifferenceEdge:
    src: _Term
    dst: _Term
    weight: int  # Represents src + weight <= dst when weight >= 0, or src <= dst + (-weight) when weight < 0.
    proof: _Term


class NatDifferenceLogicProver:
    """Bounded proof-producing difference-logic reconstructor over Peano ``nat``."""

    def __init__(self, elaborator: _Elaborator) -> None:
        self.elab = elaborator

    def _decompose_nat(self, term: _Term) -> tuple[_Term, int]:
        w = self.elab.whnf(term)
        if w.kind == "nat":
            return _term("nat", value=0), cast("int", w.value)
        head, args = self.elab.spine(w)
        if head == _constant("Succ") and len(args) == 1:
            base, off = self._decompose_nat(args[0])
            return base, off + 1
        if head == _constant("+") and len(args) == 2:
            l_w = self.elab.whnf(args[0])
            r_w = self.elab.whnf(args[1])
            if r_w.kind == "nat":
                base, off = self._decompose_nat(l_w)
                return base, off + cast("int", r_w.value)
            if l_w.kind == "nat":
                base, off = self._decompose_nat(r_w)
                return base, off + cast("int", l_w.value)
        return w, 0

    def _canonical_nat_edge(
        self,
        raw_lhs: _Term,
        raw_rhs: _Term,
        strict: bool,
        witness: _Term,
        is_ltb_term: bool,
    ) -> _NatDifferenceEdge | None:
        truth = _term("bool", value=1)
        lhs_w = self.elab.whnf(raw_lhs)
        rhs_w = self.elab.whnf(raw_rhs)
        u, kl = self._decompose_nat(lhs_w)
        v, kr = self._decompose_nat(rhs_w)
        if strict:
            kl += 1
        delta = kl - kr

        # Step 1: normalize witness to Nat.leb <lhs_expr> <rhs_expr> = true where lhs_expr, rhs_expr are canonical.
        cur_p = witness
        lh_head, lh_args = self.elab.spine(lhs_w)
        rh_head, rh_args = self.elab.spine(rhs_w)

        if is_ltb_term:
            if (
                lh_head == _constant("+")
                and len(lh_args) == 2
                and self.elab.whnf(lh_args[1]).kind == "nat"
                and self.elab.whnf(lh_args[0]) == u
            ):
                c = cast("int", self.elab.whnf(lh_args[1]).value)
                cur_p = _apps(
                    _constant("holdfast_nat_leb_add_succ_of_ltb"),
                    u,
                    _term("nat", value=c),
                    rhs_w,
                    cur_p,
                )
            elif lhs_w == u:
                cur_p = _apps(_constant("holdfast_nat_leb_succ_of_ltb"), u, rhs_w, cur_p)
            else:
                return None
        elif lh_head == _constant("Succ") and len(lh_args) == 1 and self.elab.whnf(lh_args[0]) == u:
            cur_p = _apps(_constant("holdfast_nat_leb_add1_of_succ"), u, rhs_w, cur_p)
        elif (
            lh_head == _constant("+")
            and len(lh_args) == 2
            and self.elab.whnf(lh_args[0]).kind == "nat"
            and self.elab.whnf(lh_args[1]) == u
            and u != _term("nat", value=0)
        ):
            c = cast("int", self.elab.whnf(lh_args[0]).value)
            cur_p = _apps(_constant("holdfast_nat_leb_add_comm_left"), _term("nat", value=c), u, rhs_w, cur_p)

        if rh_head == _constant("Succ") and len(rh_args) == 1 and self.elab.whnf(rh_args[0]) == v:
            cur_p = _apps(
                _constant("holdfast_nat_leb_r_add1_of_succ"),
                _apps(_constant("+"), u, _term("nat", value=kl)) if kl > 0 else u,
                v,
                cur_p,
            )
        elif (
            rh_head == _constant("+")
            and len(rh_args) == 2
            and self.elab.whnf(rh_args[0]).kind == "nat"
            and self.elab.whnf(rh_args[1]) == v
            and v != _term("nat", value=0)
        ):
            c = cast("int", self.elab.whnf(rh_args[0]).value)
            cur_p = _apps(
                _constant("holdfast_nat_leb_add_comm_right"),
                _apps(_constant("+"), u, _term("nat", value=kl)) if kl > 0 else u,
                _term("nat", value=c),
                v,
                cur_p,
            )

        # Ensure cur_p has type Nat.leb (u + kl) (v + kr) = true (or without +0 when 0)
        if kl > 0 and kr > 0:
            if delta >= 0:
                refl_mk = _apps(_constant("Refl"), _BOOL, truth)
                cur_p = _apps(
                    _constant("holdfast_nat_leb_offset_cancel"),
                    u,
                    v,
                    _term("nat", value=kl),
                    _term("nat", value=kr),
                    cur_p,
                    refl_mk,
                )
            else:
                return None

        return _NatDifferenceEdge(u, v, delta, cur_p)

    def _harvest_edges(
        self, environment: dict[str, _Binding], facts: tuple[_Binding, ...],
    ) -> list[_NatDifferenceEdge]:
        scoped = self.elab._expand_fact_bindings((*facts, *environment.values()))
        edges: list[_NatDifferenceEdge] = []
        nodes: set[_Term] = set()
        for fact in scoped:
            ext = self.elab._extract_equality(fact.type)
            if ext is None:
                continue
            eq_ty, lhs, rhs = ext
            eq_ty_w = self.elab.whnf(eq_ty)
            if eq_ty_w == _NAT:
                p_lr = _apps(_constant("holdfast_nat_leb_of_eq"), lhs, rhs, fact.term)
                sym = _apps(_constant("Symm"), _NAT, lhs, rhs, fact.term)
                p_rl = _apps(_constant("holdfast_nat_leb_of_eq"), rhs, lhs, sym)
                if (e1 := self._canonical_nat_edge(lhs, rhs, False, p_lr, False)) is not None:
                    edges.append(e1)
                    nodes.update((e1.src, e1.dst))
                if (e2 := self._canonical_nat_edge(rhs, lhs, False, p_rl, False)) is not None:
                    edges.append(e2)
                    nodes.update((e2.src, e2.dst))
                continue
            if eq_ty_w != _BOOL:
                continue
            rhs_w = self.elab.whnf(rhs)
            if rhs_w.kind != "bool":
                continue
            truth_val = bool(rhs_w.value)
            head, args = self.elab.spine(self.elab.resolve(lhs))
            if len(args) != 2:
                continue
            if head == _constant("eq_nat") and truth_val:
                p_lr = _apps(_constant("holdfast_nat_leb_of_eqb"), args[0], args[1], fact.term)
                if (e1 := self._canonical_nat_edge(args[0], args[1], False, p_lr, False)) is not None:
                    edges.append(e1)
                    nodes.update((e1.src, e1.dst))
                continue
            if head in {_constant("<="), _constant("<"), _constant(">="), _constant(">")}:
                if head in {_constant("<="), _constant("<")}:
                    a, b, strict, is_ltb = args[0], args[1], head == _constant("<"), head == _constant("<")
                else:
                    a, b, strict, is_ltb = args[1], args[0], head == _constant(">"), head == _constant(">")
                witness = fact.term
                if not truth_val:
                    lemma = "holdfast_nat_leb_of_ltb_false" if strict else "holdfast_nat_ltb_of_leb_false"
                    witness = _apps(_constant(lemma), a, b, witness)
                    a, b, strict, is_ltb = b, a, not strict, not strict
                if (edge := self._canonical_nat_edge(a, b, strict, witness, is_ltb)) is not None:
                    edges.append(edge)
                    nodes.update((edge.src, edge.dst))
        zero = _term("nat", value=0)
        edges.extend(
            _NatDifferenceEdge(zero, node, 0, _app(_constant("holdfast_nat_zero_leb"), node))
            for node in sorted(nodes, key=repr)
            if node != zero
        )
        return edges

    def _compose_edges(self, e1: _NatDifferenceEdge, e2: _NatDifferenceEdge) -> _NatDifferenceEdge | None:
        if e1.dst != e2.src:
            return None
        truth = _term("bool", value=1)
        refl = _apps(_constant("Refl"), _BOOL, truth)
        u, w, v = e1.src, e1.dst, e2.dst
        w1, w2 = e1.weight, e2.weight
        if w1 == 0 and w2 == 0:
            p = _apps(_constant("holdfast_nat_leb_trans"), u, w, v, e1.proof, e2.proof)
            return _NatDifferenceEdge(u, v, 0, p)
        if w1 >= 0 and w2 >= 0:
            p1 = _app(_apps(_constant("holdfast_nat_leb_add0_r"), u, w), e1.proof) if w1 == 0 else e1.proof
            p2 = _app(_apps(_constant("holdfast_nat_leb_add0_r"), w, v), e2.proof) if w2 == 0 else e2.proof
            p = _apps(
                _constant("holdfast_nat_leb_shift_trans"),
                u, w, v, _term("nat", value=w1), _term("nat", value=w2), p1, p2,
            )
            return _NatDifferenceEdge(u, v, w1 + w2, p)
        if w1 >= 0 and w2 < 0:
            k, m = w1, -w2
            p1 = _app(_apps(_constant("holdfast_nat_leb_add0_r"), u, w), e1.proof) if k == 0 else e1.proof
            if k >= m:
                p = _apps(
                    _constant("holdfast_nat_leb_shift_cancel_r"),
                    u, w, v, _term("nat", value=k), _term("nat", value=m), p1, e2.proof, refl,
                )
                if k == m:
                    p = _app(_apps(_constant("holdfast_nat_leb_drop0_r"), u, v), p)
                return _NatDifferenceEdge(u, v, k - m, p)
            p = _apps(
                _constant("holdfast_nat_leb_shift_cancel_l"),
                u, w, v, _term("nat", value=k), _term("nat", value=m), p1, e2.proof, refl,
            )
            return _NatDifferenceEdge(u, v, k - m, p)
        if w1 < 0 and w2 >= 0:
            m, k = -w1, w2
            p2 = _app(_apps(_constant("holdfast_nat_leb_add0_r"), w, v), e2.proof) if k == 0 else e2.proof
            if k >= m:
                p = _apps(
                    _constant("holdfast_nat_leb_cancel_shift_r"),
                    u, w, v, _term("nat", value=m), _term("nat", value=k), e1.proof, p2, refl,
                )
                if k == m:
                    p = _app(_apps(_constant("holdfast_nat_leb_drop0_r"), u, v), p)
                return _NatDifferenceEdge(u, v, k - m, p)
            p = _apps(
                _constant("holdfast_nat_leb_cancel_shift_l"),
                u, w, v, _term("nat", value=m), _term("nat", value=k), e1.proof, p2, refl,
            )
            return _NatDifferenceEdge(u, v, k - m, p)
        m1, m2 = -w1, -w2
        p = _apps(
            _constant("holdfast_nat_leb_neg_trans"),
            u, w, v, _term("nat", value=m1), _term("nat", value=m2), e1.proof, e2.proof,
        )
        return _NatDifferenceEdge(u, v, -(m1 + m2), p)

    def _finish_goal(
        self,
        edge: _NatDifferenceEdge,
        raw_lhs: _Term,
        raw_rhs: _Term,
        strict: bool,
        is_ltb_term: bool,
    ) -> _Term | None:
        u, kl = self._decompose_nat(raw_lhs)
        v, kr = self._decompose_nat(raw_rhs)
        if edge.src != u or edge.dst != v:
            return None
        req_kl = kl + (1 if strict else 0)
        req_delta = req_kl - kr
        if edge.weight < req_delta:
            return None
        truth = _term("bool", value=1)
        refl = _apps(_constant("Refl"), _BOOL, truth)
        if kr == 0:
            if edge.weight > req_kl:
                p = _apps(
                    _constant("holdfast_nat_leb_weaken_l"),
                    u, v, _term("nat", value=edge.weight), _term("nat", value=req_kl), refl, edge.proof,
                )
                if req_kl == 0:
                    p = _app(_apps(_constant("holdfast_nat_leb_drop0_r"), u, v), p)
            elif edge.weight == req_kl:
                p = edge.proof
            else:
                return None
        elif edge.weight >= 0:
            p = _apps(
                _constant("holdfast_nat_leb_weaken_r"),
                u, v, _term("nat", value=edge.weight), _term("nat", value=kr),
                _app(_apps(_constant("holdfast_nat_leb_add0_r"), u, v), edge.proof) if edge.weight == 0 else edge.proof,
            )
            if req_kl > 0:
                return None
        else:
            m = -edge.weight
            if m > kr or req_kl > 0:
                return None
            p = _apps(
                _constant("holdfast_nat_leb_weaken_neg"),
                u, v, _term("nat", value=m), _term("nat", value=kr), refl, edge.proof,
            )

        # Restore raw Succ, commuted additions or < from canonical <=.
        rhs_w = self.elab.whnf(raw_rhs)
        rh_head, rh_args = self.elab.spine(rhs_w)
        cur_rhs = _apps(_constant("+"), v, _term("nat", value=kr)) if kr > 0 else v
        if rh_head == _constant("Succ") and len(rh_args) == 1 and kr == 1:
            cur_lhs = _apps(_constant("+"), u, _term("nat", value=req_kl)) if req_kl > 0 else u
            p = _apps(_constant("holdfast_nat_leb_r_succ_of_add1"), cur_lhs, v, p)
            cur_rhs = rhs_w
        elif (
            rh_head == _constant("+")
            and len(rh_args) == 2
            and self.elab.whnf(rh_args[0]).kind == "nat"
            and self.elab.whnf(rh_args[1]) == v
            and v != _term("nat", value=0)
        ):
            cur_lhs = _apps(_constant("+"), u, _term("nat", value=req_kl)) if req_kl > 0 else u
            p = _apps(_constant("holdfast_nat_leb_add_comm_goal_right"), cur_lhs, _term("nat", value=kr), v, p)
            cur_rhs = rhs_w

        lhs_w = self.elab.whnf(raw_lhs)
        lh_head, lh_args = self.elab.spine(lhs_w)
        if is_ltb_term:
            if kl == 0:
                p = _apps(_constant("holdfast_nat_ltb_of_leb_add1"), u, cur_rhs, p)
            elif (
                lh_head == _constant("+")
                and len(lh_args) == 2
                and self.elab.whnf(lh_args[1]).kind == "nat"
                and self.elab.whnf(lh_args[0]) == u
            ):
                p = _apps(
                    _constant("holdfast_nat_ltb_of_leb_add_succ"),
                    u,
                    _term("nat", value=kl),
                    cur_rhs,
                    p,
                )
            else:
                return None
        elif lh_head == _constant("Succ") and len(lh_args) == 1 and req_kl == 1:
            p = _apps(_constant("holdfast_nat_leb_l_succ_of_add1"), u, cur_rhs, p)
        elif (
            lh_head == _constant("+")
            and len(lh_args) == 2
            and self.elab.whnf(lh_args[0]).kind == "nat"
            and self.elab.whnf(lh_args[1]) == u
            and u != _term("nat", value=0)
        ):
            p = _apps(_constant("holdfast_nat_leb_add_comm_goal_left"), _term("nat", value=req_kl), u, cur_rhs, p)

        return p

    @staticmethod
    def _record_better(best: dict[_Term, object], edge: _NatDifferenceEdge) -> bool:
        prev = cast("_NatDifferenceEdge | None", best.get(edge.dst))
        if prev is None or edge.weight > prev.weight:
            best[edge.dst] = edge
            return True
        return False

    def find_contradiction(
        self, goal: _Term, environment: dict[str, _Binding], facts: tuple[_Binding, ...], max_joins: int,
    ) -> _Term | None:
        """Prove goal from a positive-weight cycle a + k <= a with k >= 1."""
        edges = self._harvest_edges(environment, facts)
        if not edges:
            return None
        truth = _term("bool", value=1)
        refl = _apps(_constant("Refl"), _BOOL, truth)
        outgoing_edges = _OrderGraphSearch.index_by_source(edges, lambda e: e.src)
        zero = _term("nat", value=0)
        starts = sorted((n for n in outgoing_edges if n != zero), key=repr)
        if zero in outgoing_edges:
            starts.append(zero)

        def _check(edge: _NatDifferenceEdge) -> _Term | None:
            if edge.src == edge.dst and edge.weight >= 1:
                return _apps(
                    _constant("holdfast_nat_leb_add_contra"),
                    goal,
                    edge.src,
                    _term("nat", value=edge.weight),
                    refl,
                    edge.proof,
                )
            return None

        return _OrderGraphSearch.search(
            outgoing_edges,
            starts,
            [max_joins],
            max_hops=len(outgoing_edges),
            compose=self._compose_edges,
            target_of=lambda e: e.dst,
            record_better=self._record_better,
            check=_check,
        )

    def prove(
        self,
        goal: _Term,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
        max_joins: int,
    ) -> _Term | None:
        """Prove a ``Nat`` comparison assertion via weighted difference-logic chaining."""
        ext = self.elab._extract_equality(goal)
        if ext is None or self.elab.whnf(ext[0]) != _BOOL or ext[2] != _term("bool", value=1):
            return None
        head, args = self.elab.spine(self.elab.resolve(ext[1]))
        if len(args) != 2 or head not in {_constant("<="), _constant("<"), _constant(">="), _constant(">")}:
            return None
        if head in {_constant("<="), _constant("<")}:
            raw_lhs, raw_rhs, strict, is_ltb = args[0], args[1], head == _constant("<"), head == _constant("<")
        else:
            raw_lhs, raw_rhs, strict, is_ltb = args[1], args[0], head == _constant(">"), head == _constant(">")

        edges = self._harvest_edges(environment, facts)
        if not edges:
            return None
        u, _ = self._decompose_nat(raw_lhs)
        refl_u = _NatDifferenceEdge(u, u, 0, _app(_constant("holdfast_nat_leb_refl"), u))
        if (direct := self._finish_goal(refl_u, raw_lhs, raw_rhs, strict, is_ltb)) is not None:
            return direct
        outgoing_edges = _OrderGraphSearch.index_by_source(edges, lambda e: e.src)
        return _OrderGraphSearch.search(
            outgoing_edges,
            [u],
            [max_joins],
            max_hops=len(outgoing_edges),
            compose=self._compose_edges,
            target_of=lambda e: e.dst,
            record_better=self._record_better,
            check=lambda edge: self._finish_goal(edge, raw_lhs, raw_rhs, strict, is_ltb),
        )


class NatAffineSearchLimitError(Exception):
    """The affine search stopped before finding a certificate."""


@dataclass(frozen=True)
class _AffineInput:
    left: _Term
    right: _Term
    reflected_left: _Term
    reflected_right: _Term
    proof: _Term


@dataclass(frozen=True)
class _AffineRow:
    # Index -1 represents the constant term. The row states that the form is <= 0.
    coefficients: dict[int, int]
    weights: dict[int, int]


def _linear_combination(
    left: dict[int, int], right: dict[int, int], left_weight: int, right_weight: int,
) -> dict[int, int]:
    return {
        index: value
        for index in left.keys() | right.keys()
        if (value := left_weight * left.get(index, 0) + right_weight * right.get(index, 0))
    }


class NatAffineProver:
    """Find exact nonnegative combinations by bounded Fourier–Motzkin elimination."""

    def __init__(self, elaborator: _Elaborator) -> None:
        self.elab = elaborator
        self.atoms: dict[_Term, int] = {}
        self.inputs: list[_AffineInput] = []
        self.rows: list[_AffineRow] = []
        self._pairs = 0
        self._cuts = 0
        self._cut_available = False
        self._env_cache: _Term | None = None
        self._has_products = False

    def _reflect(self, term: _Term, depth: int = 0) -> tuple[_Term, dict[int, int]]:
        self.elab.tick()
        if depth > MAX_POLY_DEPTH:
            raise NatAffineSearchLimitError("expression depth")
        term = self.elab.resolve(term)
        if term.kind == "nat" and (value := cast("int", term.value)) <= _MAX_AFFINE_LITERAL:
            return _app(_constant("holdfast_npe_const"), term), ({-1: value} if value else {})
        head, args = self.elab.spine(term)
        if head == _constant("Succ") and len(args) == 1:
            return self._reflect(_apps(_constant("+"), _term("nat", value=1), args[0]), depth)
        if head in {_constant("+"), _constant("*")} and len(args) == 2:
            left, a = self._reflect(args[0], depth + 1)
            right, b = self._reflect(args[1], depth + 1)
            if head == _constant("+"):
                return _apps(_constant("holdfast_npe_add"), left, right), _linear_combination(a, b, 1, 1)
            if all(index == -1 for index in a):
                return _apps(_constant("holdfast_npe_mul"), left, right), _linear_combination({}, b, 0, a.get(-1, 0))
            if all(index == -1 for index in b):
                return _apps(_constant("holdfast_npe_mul"), left, right), _linear_combination({}, a, 0, b.get(-1, 0))
            self._has_products = True
        if term not in self.atoms:
            if len(self.atoms) == _MAX_AFFINE_ATOMS:
                raise NatAffineSearchLimitError("number of symbolic terms")
            self.atoms[term] = len(self.atoms)
        index = self.atoms[term]
        return _app(_constant("holdfast_npe_var"), _term("nat", value=index)), {index: 1}

    def _operand(self, term: _Term) -> _Term:
        # In a postcondition, result is the application of the definition
        # being checked. Sealed imports have no body in this environment.
        head, _ = self.elab.spine(term)
        if head.kind == "const" and head.value in self.elab.definitions:
            return self.elab.whnf(term)
        return term

    def _add_input(self, left: _Term, right: _Term, proof: _Term) -> None:
        left, right = self._operand(left), self._operand(right)
        if left == right:
            return
        lhs, a = self._reflect(left)
        rhs, b = self._reflect(right)
        coefficients = _linear_combination(a, b, 1, -1)
        if any(abs(value).bit_length() > _MAX_AFFINE_BITS for value in coefficients.values()):
            raise NatAffineSearchLimitError("coefficient size")
        if not coefficients or (len(coefficients) == 1 and coefficients.get(-1, 0) < 0):
            return
        if len(self.inputs) == _MAX_AFFINE_INPUTS:
            raise NatAffineSearchLimitError("number of inequalities")
        self.rows.append(_AffineRow(coefficients, {len(self.inputs): 1}))
        self.inputs.append(_AffineInput(left, right, lhs, rhs, proof))

    def _add_bounds(self, facts: tuple[_Binding, ...]) -> None:
        for lower, upper, strict, proof in natural_bounds(self.elab, facts):
            if strict:
                witness = _apps(_constant("holdfast_nat_leb_succ_of_ltb"), lower, upper, proof)
                self._add_input(_apps(_constant("+"), lower, _term("nat", value=1)), upper, witness)
            else:
                self._add_input(lower, upper, proof)

    @staticmethod
    def _contradicts(row: _AffineRow) -> bool:
        return len(row.coefficients) == 1 and row.coefficients.get(-1, 0) > 0

    @staticmethod
    def _combine_balanced(terms: Sequence[_AffineInput]) -> _AffineInput:
        current = list(terms)
        while len(current) > 1:
            nxt = [NatAffineProver._add(current[idx], current[idx + 1]) for idx in range(0, len(current) - 1, 2)]
            if len(current) % 2:
                nxt.append(current[-1])
            current = nxt
        return current[0]

    def _build_term_from_coeffs(
        self, var_terms: Sequence[tuple[int, int]], const_val: int,
    ) -> tuple[_Term, _Term]:
        atom_list = tuple(self.atoms)
        pieces = [
            (atom_list[var_idx], _app(_constant("holdfast_npe_var"), _term("nat", value=var_idx)))
            if coeff == 1
            else (
                _apps(_constant("*"), scalar := _term("nat", value=coeff), atom_list[var_idx]),
                _apps(
                    _constant("holdfast_npe_mul"),
                    _app(_constant("holdfast_npe_const"), scalar),
                    _app(_constant("holdfast_npe_var"), _term("nat", value=var_idx)),
                ),
            )
            for var_idx, coeff in sorted(var_terms)
        ]
        if const_val > 0:
            c_t = _term("nat", value=const_val)
            pieces.append((c_t, _app(_constant("holdfast_npe_const"), c_t)))
        if not pieces:
            zero = _term("nat", value=0)
            return zero, _app(_constant("holdfast_npe_const"), zero)
        while len(pieces) > 1:
            nxt: list[tuple[_Term, _Term]] = []
            for idx in range(0, len(pieces) - 1, 2):
                lt, lr = pieces[idx]
                rt, rr = pieces[idx + 1]
                nxt.append((_apps(_constant("+"), lt, rt), _apps(_constant("holdfast_npe_add"), lr, rr)))
            if len(pieces) % 2:
                nxt.append(pieces[-1])
            pieces = nxt
        return pieces[0]

    def _try_div_cut(self, row: _AffineRow, *, use_cuts: bool) -> _AffineRow | None:
        const_c = row.coefficients.get(-1, 0)
        if not const_c or (not use_cuts and self._cut_available):
            return None
        var_coeffs = [(var, coeff) for var, coeff in row.coefficients.items() if var != -1 and coeff != 0]
        if not var_coeffs:
            return None
        g = gcd(*(abs(coeff) for _, coeff in var_coeffs))
        if g < 2 or g > _MAX_AFFINE_CUT_DIVISOR or const_c % g == 0:
            return None
        if self._cuts >= _MAX_AFFINE_CUTS or len(self.inputs) >= _MAX_AFFINE_INPUTS:
            return None
        if any(weight > _MAX_AFFINE_LITERAL for weight in row.weights.values()):
            return None
        new_coeffs = {var: coeff // g for var, coeff in var_coeffs}
        new_const = (const_c + g - 1) // g
        if new_const != 0:
            new_coeffs[-1] = new_const
        if abs(new_const) > _MAX_AFFINE_LITERAL or any(abs(c) > _MAX_AFFINE_LITERAL for c in new_coeffs.values()):
            return None
        if not use_cuts:
            # A second elimination pass can first diverge only at a cut
            # already available on a row of the rational pass.
            self._cut_available = True
            return None
        combined = self._combine_balanced([
            self._scale(weight, self.inputs[index]) for index, weight in sorted(row.weights.items())
        ])
        pos_vars = [(var, coeff) for var, coeff in new_coeffs.items() if var != -1 and coeff > 0]
        neg_vars = [(var, -coeff) for var, coeff in new_coeffs.items() if var != -1 and coeff < 0]
        pos_const = max(0, new_const)
        neg_const = -new_const if new_const < 0 else 0
        lhs_term, lhs_refl = self._build_term_from_coeffs(pos_vars, pos_const)
        rhs_term, rhs_refl = self._build_term_from_coeffs(neg_vars, neg_const)
        if self._env_cache is None:
            self._env_cache = NatPolynomialEqualityProver._build_env(tuple(self.atoms))
        cut_proof = _apps(
            _constant("holdfast_affine_div_cut"),
            self._env_cache,
            _term("nat", value=g),
            combined.reflected_left,
            combined.reflected_right,
            lhs_refl,
            rhs_refl,
            _apps(_constant("Refl"), _BOOL, _term("bool", value=1)),
            combined.proof,
        )
        new_index = len(self.inputs)
        self.inputs.append(_AffineInput(lhs_term, rhs_term, lhs_refl, rhs_refl, cut_proof))
        self._cuts += 1
        return _AffineRow(new_coeffs, {new_index: 1})

    def _search(
        self, inputs: Sequence[_AffineRow], columns: int, *, use_cuts: bool | None,
    ) -> dict[int, int] | None:
        def reduce_row(row: _AffineRow) -> _AffineRow:
            # Polynomial columns are monomials, outside the affine cut checker's input language.
            if use_cuts is None:
                return row
            return self._try_div_cut(row, use_cuts=use_cuts) or row

        rows: list[_AffineRow] = []
        for row in inputs:
            if self._contradicts(row):
                return row.weights
            rows.append(reduce_row(row))

        def retain(row: _AffineRow, remaining: dict[tuple[tuple[int, int], ...], _AffineRow]) -> None:
            key = tuple(sorted((var, coeff) for var, coeff in row.coefficients.items() if var != -1))
            previous = remaining.get(key)
            if previous is None or row.coefficients.get(-1, 0) > previous.coefficients.get(-1, 0):
                remaining[key] = row

        for index in range(columns):
            positive: list[tuple[int, _AffineRow]] = []
            negative: list[tuple[int, _AffineRow]] = []
            remaining: dict[tuple[tuple[int, int], ...], _AffineRow] = {}

            for row in rows:
                coefficient = row.coefficients.get(index, 0)
                if coefficient > 0:
                    positive.append((coefficient, row))
                elif coefficient < 0:
                    negative.append((-coefficient, row))
                else:
                    retain(row, remaining)
            for a, left in positive:
                for b, right in negative:
                    if self._pairs >= MAX_NAT_AFFINE_PAIRS:
                        raise NatAffineSearchLimitError(f"{MAX_NAT_AFFINE_PAIRS} pair combinations")
                    self._pairs += 1
                    divisor = gcd(a, b)
                    l_weight, r_weight = b // divisor, a // divisor
                    coefficients = _linear_combination(left.coefficients, right.coefficients, l_weight, r_weight)
                    weights = _linear_combination(left.weights, right.weights, l_weight, r_weight)
                    if any(abs(value).bit_length() > _MAX_AFFINE_BITS for value in coefficients.values()):
                        raise NatAffineSearchLimitError("coefficient size")
                    if any(weight > _MAX_AFFINE_LITERAL for weight in weights.values()):
                        raise NatAffineSearchLimitError("certificate weight")
                    merged = _AffineRow(coefficients, weights)
                    if self._contradicts(merged):
                        return weights
                    if any(var != -1 for var in coefficients):
                        retain(reduce_row(merged), remaining)
            rows = list(remaining.values())
        return None

    @staticmethod
    def _scale(weight: int, source: _AffineInput) -> _AffineInput:
        if weight == 1:
            return source
        scalar = _term("nat", value=weight)
        factor = _app(_constant("holdfast_npe_const"), scalar)
        return _AffineInput(
            _apps(_constant("*"), scalar, source.left),
            _apps(_constant("*"), scalar, source.right),
            _apps(_constant("holdfast_npe_mul"), factor, source.reflected_left),
            _apps(_constant("holdfast_npe_mul"), factor, source.reflected_right),
            _apps(_constant("holdfast_affine_scale"), scalar, source.left, source.right, source.proof),
        )

    @staticmethod
    def _add(left: _AffineInput, right: _AffineInput) -> _AffineInput:
        return _AffineInput(
            _apps(_constant("+"), left.left, right.left),
            _apps(_constant("+"), left.right, right.right),
            _apps(_constant("holdfast_npe_add"), left.reflected_left, right.reflected_left),
            _apps(_constant("holdfast_npe_add"), left.reflected_right, right.reflected_right),
            _apps(_constant("holdfast_affine_add"), left.left, left.right, right.left, right.right, left.proof, right.proof),
        )

    def _polynomial_contradiction(self, sources: Sequence[_AffineInput]) -> _Term | None:
        """Search over monomials, then prove the resulting polynomial identity by reflection."""
        normalizer = NatPolynomialEqualityProver(self.elab)
        atoms: list[_Term] = []
        indices: dict[_Term, int] = {}
        columns: dict[tuple[int, ...], int] = {}
        inputs: list[_AffineInput] = []
        rows: list[_AffineRow] = []

        def product(monomial: tuple[int, ...]) -> _Term:
            term = atoms[monomial[0]]
            for index in monomial[1:]:
                term = _apps(_constant("*"), term, atoms[index])
            return term

        def insert(left: _Term, right: _Term, proof: _Term) -> None:
            self.elab.tick()
            a = normalizer._reflect(left, atoms, indices)
            b = normalizer._reflect(right, atoms, indices)
            if a is None or b is None:
                raise NatAffineSearchLimitError("polynomial size")
            coefficients: dict[int, int] = {}
            for mono in sorted(a[1].keys() | b[1].keys()):
                value = a[1].get(mono, 0) - b[1].get(mono, 0)
                if value:
                    index = columns.setdefault(mono, len(columns)) if mono else -1
                    coefficients[index] = value
            if not coefficients:
                return
            if len(columns) > _MAX_AFFINE_ATOMS or len(inputs) >= _MAX_AFFINE_INPUTS:
                raise NatAffineSearchLimitError("polynomial inequalities")
            if any(abs(c) > MAX_POLY_CONST for c in coefficients.values()):
                raise NatAffineSearchLimitError("polynomial coefficient")
            rows.append(_AffineRow(coefficients, {len(inputs): 1}))
            inputs.append(_AffineInput(left, right, a[0], b[0], proof))

        for source in sources:
            insert(source.left, source.right, source.proof)

        # Multiply a premise by the missing factors of a target monomial.
        # For a*c <= b*d this can introduce b*c as the intermediate bound.
        monomials = tuple(columns)
        targets = [m for m in monomials if len(m) >= 2]
        for source, row in tuple(zip(inputs, rows, strict=True)):
            factors: set[tuple[int, ...]] = set()
            for index in row.coefficients:
                if index == -1:
                    continue
                for target in targets:
                    rest = list(target)
                    for variable in monomials[index]:
                        if variable not in rest:
                            break
                        rest.remove(variable)
                    else:
                        if rest:
                            factors.add(tuple(rest))
            for factor in sorted(factors):
                scale = product(factor)
                insert(_apps(_constant("*"), scale, source.left), _apps(_constant("*"), scale, source.right),
                       _apps(_constant("holdfast_affine_scale"), scale, source.left, source.right, source.proof))
        for monomial in tuple(columns):
            term = product(monomial)
            insert(_term("nat", value=0), term, _app(_constant("holdfast_nat_zero_leb"), term))

        weights = self._search(rows, len(columns), use_cuts=None)
        if weights is None:
            return None
        gap = sum(weight * rows[index].coefficients.get(-1, 0) for index, weight in weights.items())
        if not 0 < gap <= MAX_POLY_CONST:
            raise NatAffineSearchLimitError("polynomial gap")
        combined = self._combine_balanced([
            self._scale(weight, inputs[index]) for index, weight in sorted(weights.items())
        ])
        # The kernel checks right + gap == left, left <= right and 1 <= gap.
        # Neither the monomial ordering nor the search result is trusted.
        k = _term("nat", value=gap)
        shifted = _apps(_constant("+"), combined.right, k)
        equality = normalizer.prove_equal(shifted, combined.left)
        if equality is None:
            return None
        bound = _apps(_constant("holdfast_nat_leb_trans"), shifted, combined.left, combined.right,
                      _apps(_constant("holdfast_nat_leb_of_eq"), shifted, combined.left, equality), combined.proof)
        return _apps(_constant("holdfast_nat_leb_add_contra_aux"), combined.right, k,
                     _apps(_constant("Refl"), _BOOL, _term("bool", value=1)), bound)

    def _prove_order(
        self, lhs: _Term, rhs: _Term, strict: bool, facts: tuple[_Binding, ...],
    ) -> _Term | None:
        operator = _constant("<" if strict else "<=")
        false_goal = _apps(_constant("Eq"), _BOOL, _apps(operator, lhs, rhs), _term("bool", value=0))
        assumed = self.elab.fresh(false_goal)
        self._add_bounds((_Binding(assumed, false_goal), *facts))
        operands = [lhs, rhs, *(term for row in self.inputs for term in (row.left, row.right))]
        self._add_bounds(natural_laws(self.elab, operands, facts))
        source_count = len(self.inputs)
        zero = _term("nat", value=0)
        for atom in tuple(self.atoms):
            self._add_input(zero, atom, _app(_constant("holdfast_nat_zero_leb"), atom))
        weights = self._search(self.rows, len(self.atoms), use_cuts=False)
        if weights is None and self._cut_available:
            weights = self._search(self.rows, len(self.atoms), use_cuts=True)
        if weights is None:
            if not self._has_products:
                return None
            contradiction = self._polynomial_contradiction(self.inputs[:source_count])
            if contradiction is None:
                return None
        else:
            combined = self._combine_balanced([
                self._scale(weight, self.inputs[index]) for index, weight in sorted(weights.items())
            ])
            env = self._env_cache or NatPolynomialEqualityProver._build_env(tuple(self.atoms))
            checked = _apps(_constant("Refl"), _BOOL, _term("bool", value=1))
            contradiction = _apps(
                _constant("holdfast_affine_contra"), env, combined.reflected_left, combined.reflected_right,
                checked, combined.proof,
            )
        refute = _constant("holdfast_affine_ltb_refute" if strict else "holdfast_affine_leb_refute")
        return _apps(refute, lhs, rhs, _term("lam", false_goal, contradiction, value=assumed.value))

    def prove(self, goal: _Term, facts: tuple[_Binding, ...]) -> _Term | None:
        """Use only the supplied, already expanded premises for this goal."""
        equality = self.elab._extract_equality(goal)
        if equality is None:
            return None
        kind, lhs, rhs = equality
        strict = unequal = False
        if kind == _BOOL and rhs == _term("bool", value=1):
            head, args = self.elab.spine(lhs)
            if len(args) != 2 or head not in {
                _constant("<"), _constant("<="), _constant(">"), _constant(">="), _constant("ne_nat"),
            }:
                return None
            lhs, rhs = args
            if head in {_constant(">"), _constant(">=")}:
                lhs, rhs = rhs, lhs
            unequal = head == _constant("ne_nat")
            strict = unequal or head in {_constant("<"), _constant(">")}
        elif kind != _NAT:
            return None
        lhs, rhs = self._operand(lhs), self._operand(rhs)
        scoped = tuple({fact.type: fact for fact in facts}.values())
        if kind == _NAT and (proof := NatModularProver(self.elab).prove(lhs, rhs, scoped)) is not None:
            return proof
        forward = self._prove_order(lhs, rhs, strict, scoped)
        if kind == _BOOL:
            if not unequal:
                return forward
            if forward is not None:
                return _apps(_constant("holdfast_nat_ne_of_ltb"), lhs, rhs, forward)
        elif forward is None:
            return None
        # Use fresh rows for the reverse implication. A negated goal must
        # never become a premise of the other half of antisymmetry.
        reverse = NatAffineProver(self.elab)
        reverse._pairs = self._pairs
        reverse._cuts = self._cuts
        backward = reverse._prove_order(rhs, lhs, strict, scoped)
        if backward is None:
            return None
        if forward is not None:
            return _apps(_constant("holdfast_nat_leb_antisym"), lhs, rhs, forward, backward)
        return _apps(_constant("Trans"), _BOOL, _apps(_constant("ne_nat"), lhs, rhs),
                     _apps(_constant("ne_nat"), rhs, lhs), _term("bool", value=1),
                     _apps(_constant("holdfast_ne_nat_comm"), lhs, rhs),
                     _apps(_constant("holdfast_nat_ne_of_ltb"), rhs, lhs, backward))


@dataclass(frozen=True)
class _IntOrderEdge:
    src: _Term
    dst: _Term
    strict: bool
    proof: _Term


class FixedWidthIntOrderProver:
    """Bounded proof-producing order and contradiction prover for fixed-width integers."""

    def __init__(self, elaborator: _Elaborator) -> None:
        self.elab = elaborator

    def _int_literal_value(self, term: _Term, spec: _IntSpec) -> int | None:
        resolved = self.elab.resolve(term)
        if (
            resolved.kind == "int"
            and len(resolved.args) == 1
            and resolved.args[0] == spec.const
            and isinstance(resolved.value, int)
            and spec.min_val <= resolved.value <= spec.max_val
        ):
            return resolved.value
        return None

    def _widening_source(self, term: _Term, dst_spec: _IntSpec) -> tuple[_IntSpec, _Term] | None:
        if dst_spec.signed:
            return None
        head, args = self.elab.spine(self.elab.resolve(term))
        if head.kind != "const" or not isinstance(head.value, str) or len(args) != 1:
            return None
        cname = head.value
        suffix = f"_{dst_spec.name}"
        if not cname.startswith("int_from_") or not cname.endswith(suffix):
            return None
        src_spec = _INT_SPECS.get(cname[len("int_from_") : -len(suffix)])
        if src_spec is None or src_spec.signed or src_spec.bits > dst_spec.bits:
            return None
        return src_spec, self.elab.resolve(args[0])

    def _harvest_facts(
        self, spec: _IntSpec, scoped: tuple[_Binding, ...],
    ) -> tuple[list[_IntOrderEdge], set[_Term], list[tuple[_Term, _Term, _Term]], list[tuple[_Term, _Term, _Term]]]:
        tag = _term("nat", value=spec.tag)
        edges: list[_IntOrderEdge] = []
        nodes: set[_Term] = set()
        eq_facts: list[tuple[_Term, _Term, _Term]] = []
        diseqs: list[tuple[_Term, _Term, _Term]] = []
        for fact in scoped:
            ext = self.elab._extract_equality(fact.type)
            if ext is None:
                continue
            eq_ty, lhs, rhs = ext
            eq_ty_w = self.elab.whnf(eq_ty)
            if eq_ty_w == spec.const:
                lhs_r, rhs_r = self.elab.resolve(lhs), self.elab.resolve(rhs)
                eq_p = _apps(_constant("holdfast_int_eq_of_eq"), tag, lhs_r, rhs_r, fact.term)
                edges.append(_IntOrderEdge(lhs_r, rhs_r, False, _apps(_constant("holdfast_int_eq_imp_le"), tag, lhs_r, rhs_r, eq_p)))
                edges.append(_IntOrderEdge(rhs_r, lhs_r, False, _apps(_constant("holdfast_int_eq_imp_le_sym"), tag, lhs_r, rhs_r, eq_p)))
                eq_facts.append((lhs_r, rhs_r, fact.term))
                nodes.update((lhs_r, rhs_r))
                continue
            if eq_ty_w != _BOOL:
                continue
            lhs_w, rhs_w = self.elab.whnf(lhs), self.elab.whnf(rhs)
            if rhs_w.kind == "bool":
                bool_expr, truth_val, bool_proof = lhs, bool(rhs_w.value), fact.term
            elif lhs_w.kind == "bool":
                bool_expr, truth_val, bool_proof = rhs, bool(lhs_w.value), _apps(_constant("Symm"), _BOOL, lhs, rhs, fact.term)
            else:
                continue
            while True:
                head, args = self.elab.spine(self.elab.resolve(bool_expr))
                if head == _constant("!") and len(args) == 1:
                    lemma = "holdfast_not_true_to_false" if truth_val else "holdfast_not_false_to_true"
                    bool_proof = _apps(_constant(lemma), args[0], bool_proof)
                    bool_expr = args[0]
                    truth_val = not truth_val
                    continue
                break
            if head.kind != "const" or not isinstance(head.value, str) or len(args) != 2:
                continue
            cname = head.value
            if not cname.endswith(f"_{spec.name}") or not cname.startswith("int_"):
                continue
            op = cname[4 : -len(spec.name) - 1]
            a, b = self.elab.resolve(args[0]), self.elab.resolve(args[1])
            nodes.update((a, b))
            if op == "eq":
                if truth_val:
                    edges.append(_IntOrderEdge(a, b, False, _apps(_constant("holdfast_int_eq_imp_le"), tag, a, b, bool_proof)))
                    edges.append(_IntOrderEdge(b, a, False, _apps(_constant("holdfast_int_eq_imp_le_sym"), tag, a, b, bool_proof)))
                    eq_facts.append((a, b, _apps(_constant("holdfast_int_eq_true"), tag, a, b, bool_proof)))
                else:
                    diseqs.append((a, b, bool_proof))
            elif op == "ne":
                if truth_val:
                    diseqs.append((a, b, _apps(_constant("holdfast_int_ne_false"), tag, a, b, bool_proof)))
                else:
                    eq_true = _apps(_constant("holdfast_not_false_to_true"), _apps(_constant(f"int_eq_{spec.name}"), a, b), bool_proof)
                    edges.append(_IntOrderEdge(a, b, False, _apps(_constant("holdfast_int_eq_imp_le"), tag, a, b, eq_true)))
                    edges.append(_IntOrderEdge(b, a, False, _apps(_constant("holdfast_int_eq_imp_le_sym"), tag, a, b, eq_true)))
                    eq_facts.append((a, b, _apps(_constant("holdfast_int_eq_true"), tag, a, b, eq_true)))
            elif op == "le":
                if truth_val:
                    edges.append(_IntOrderEdge(a, b, False, bool_proof))
                else:
                    edges.append(_IntOrderEdge(b, a, True, _apps(_constant("holdfast_int_lt_of_le_false"), tag, a, b, bool_proof)))
            elif op == "lt":
                if truth_val:
                    edges.append(_IntOrderEdge(a, b, True, bool_proof))
                else:
                    edges.append(_IntOrderEdge(b, a, False, _apps(_constant("holdfast_int_le_of_lt_false"), tag, a, b, bool_proof)))
            elif op == "ge":
                if truth_val:
                    edges.append(_IntOrderEdge(b, a, False, bool_proof))
                else:
                    edges.append(_IntOrderEdge(a, b, True, _apps(_constant("holdfast_int_lt_of_le_false"), tag, b, a, bool_proof)))
            elif op == "gt":
                if truth_val:
                    edges.append(_IntOrderEdge(b, a, True, bool_proof))
                else:
                    edges.append(_IntOrderEdge(a, b, False, _apps(_constant("holdfast_int_le_of_lt_false"), tag, b, a, bool_proof)))
        return edges, nodes, eq_facts, diseqs

    def _add_widening_edges(
        self,
        spec: _IntSpec,
        scoped: tuple[_Binding, ...],
        edges: list[_IntOrderEdge],
        nodes: set[_Term],
        visited: frozenset[str],
    ) -> None:
        if spec.signed:
            return
        tag = _term("nat", value=spec.tag)
        refl_false = _apps(_constant("Refl"), _BOOL, _term("bool", value=0))
        refl_true = _apps(_constant("Refl"), _BOOL, _term("bool", value=1))
        widening_srcs: dict[str, _IntSpec] = {}
        for node in nodes:
            if (w := self._widening_source(node, spec)) is not None:
                src_spec, _ = w
                if src_spec.name != spec.name and src_spec.name not in visited:
                    widening_srcs[src_spec.name] = src_spec
        for src_spec in sorted(widening_srcs.values(), key=lambda s: s.tag):
            src_edges, _, _ = self._harvest_core(
                src_spec,
                scoped,
                include_literals=False,
                include_boundaries=False,
                visited=visited | {spec.name},
            )
            src_tag = _term("nat", value=src_spec.tag)
            from_const = _constant(f"int_from_{src_spec.name}_{spec.name}")
            for edge in src_edges:
                lemma = "holdfast_int_from_lt_mono" if edge.strict else "holdfast_int_from_le_mono"
                dst_src = _app(from_const, edge.src)
                dst_dst = _app(from_const, edge.dst)
                proof = _apps(
                    _constant(lemma), src_tag, tag, edge.src, edge.dst,
                    refl_false, refl_false, refl_true, edge.proof,
                )
                edges.append(_IntOrderEdge(dst_src, dst_dst, edge.strict, proof))
                nodes.update((dst_src, dst_dst))
        widenings = {node: w for node in nodes if (w := self._widening_source(node, spec)) is not None}
        for node in sorted(widenings, key=repr):
            src_spec, inner = widenings[node]
            src_tag = _term("nat", value=src_spec.tag)
            max_as_dst = _int_term(spec, src_spec.max_val)
            edges.append(_IntOrderEdge(
                node,
                max_as_dst,
                False,
                _apps(_constant("holdfast_int_from_le_max"), src_tag, tag, inner, refl_false, refl_false, refl_true),
            ))
            nodes.add(max_as_dst)
            if (val := self._int_literal_value(inner, src_spec)) is not None:
                lit_dst = _int_term(spec, val)
                edges.append(_IntOrderEdge(node, lit_dst, False, refl_true))
                edges.append(_IntOrderEdge(lit_dst, node, False, refl_true))
                nodes.add(lit_dst)

    def _add_literal_edges(self, spec: _IntSpec, edges: list[_IntOrderEdge], nodes: set[_Term]) -> None:
        literals_by_val: dict[int, _Term] = {}
        for node in nodes:
            if (val := self._int_literal_value(node, spec)) is not None:
                literals_by_val.setdefault(val, node)
        if len(literals_by_val) < 2:
            return
        sorted_lits = [literals_by_val[v] for v in sorted(literals_by_val)]
        refl_true = _apps(_constant("Refl"), _BOOL, _term("bool", value=1))
        edges.extend(
            _IntOrderEdge(sorted_lits[idx], sorted_lits[idx + 1], True, refl_true)
            for idx in range(len(sorted_lits) - 1)
        )

    def _add_boundary_edges(
        self,
        spec: _IntSpec,
        edges: list[_IntOrderEdge],
        nodes: set[_Term],
        *,
        for_contradiction: bool,
    ) -> None:
        tag = _term("nat", value=spec.tag)
        min_lit = _int_term(spec, spec.min_val)
        max_lit = _int_term(spec, spec.max_val)
        emit_min = not for_contradiction or any(e.dst == min_lit for e in edges)
        emit_max = not for_contradiction or any(e.src == max_lit for e in edges)
        if not (emit_min or emit_max):
            return
        for node in sorted(nodes, key=repr):
            if emit_min and node != min_lit:
                min_proof = (
                    _app(_constant("holdfast_usize_zero_le"), node)
                    if spec.name == "usize"
                    else _apps(_constant("holdfast_int_min_le"), tag, node)
                )
                edges.append(_IntOrderEdge(min_lit, node, False, min_proof))
            if emit_max and node != max_lit:
                edges.append(_IntOrderEdge(node, max_lit, False, _apps(_constant("holdfast_int_le_max"), tag, node)))

    def _harvest_core(
        self,
        spec: _IntSpec,
        scoped: tuple[_Binding, ...],
        extra_nodes: tuple[_Term, ...] = (),
        *,
        include_literals: bool = True,
        include_boundaries: bool = True,
        for_contradiction: bool = False,
        visited: frozenset[str] = frozenset(),
    ) -> tuple[list[_IntOrderEdge], list[tuple[_Term, _Term, _Term]], list[tuple[_Term, _Term, _Term]]]:
        edges, nodes, eq_facts, diseqs = self._harvest_facts(spec, scoped)
        for node in extra_nodes:
            nodes.add(self.elab.resolve(node))
        if not nodes:
            return edges, eq_facts, diseqs
        self._add_widening_edges(spec, scoped, edges, nodes, visited)
        if include_literals:
            self._add_literal_edges(spec, edges, nodes)
        if include_boundaries:
            self._add_boundary_edges(spec, edges, nodes, for_contradiction=for_contradiction)
        return edges, eq_facts, diseqs

    def _harvest(
        self,
        spec: _IntSpec,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
        extra_nodes: tuple[_Term, ...] = (),
    ) -> list[_IntOrderEdge]:
        scoped = self.elab._expand_fact_bindings((*facts, *environment.values()))
        edges, _, _ = self._harvest_core(spec, scoped, extra_nodes)
        return edges

    @staticmethod
    def _compose(tag: _Term, e1: _IntOrderEdge, e2: _IntOrderEdge) -> _IntOrderEdge:
        if not e1.strict and not e2.strict:
            lemma = "holdfast_int_le_trans"
        elif e1.strict and not e2.strict:
            lemma = "holdfast_int_lt_le_trans"
        elif not e1.strict and e2.strict:
            lemma = "holdfast_int_le_lt_trans"
        else:
            lemma = "holdfast_int_lt_trans"
        proof = _apps(_constant(lemma), tag, e1.src, e1.dst, e2.dst, e1.proof, e2.proof)
        return _IntOrderEdge(e1.src, e2.dst, e1.strict or e2.strict, proof)

    @staticmethod
    def _record_better(seen: dict[_Term, object], edge: _IntOrderEdge) -> bool:
        prev = cast("bool | None", seen.get(edge.dst))
        if prev is None or (edge.strict and not prev):
            seen[edge.dst] = edge.strict
            return True
        return False

    def _reach_le(
        self,
        outgoing_edges: defaultdict[_Term, list[_IntOrderEdge]],
        src: _Term,
        dst: _Term,
        budget: list[int],
        tag: _Term,
    ) -> _Term | None:
        if self.elab.convertible(src, dst):
            return _apps(_constant("holdfast_int_le_refl"), tag, src)
        if budget[0] < 0:
            return None

        def _check(edge: _IntOrderEdge) -> _Term | None:
            if edge.dst == dst:
                return (
                    _apps(_constant("holdfast_int_lt_imp_le"), tag, src, dst, edge.proof)
                    if edge.strict
                    else edge.proof
                )
            return None

        return _OrderGraphSearch.search(
            outgoing_edges,
            [src],
            budget,
            max_hops=None,
            compose=lambda cur, nxt: self._compose(tag, cur, nxt),
            target_of=lambda e: e.dst,
            record_better=self._record_better,
            check=_check,
        )

    def prove(
        self,
        goal: _Term,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
        max_steps: int = MAX_INT_ORDER_STEPS,
    ) -> _Term | None:
        """Prove a fixed-width integer comparison assertion via transitive order certificates."""
        ext = self.elab._extract_equality(goal)
        if ext is None or self.elab.whnf(ext[0]) != _BOOL or ext[2] != _term("bool", value=1):
            return None
        head, args = self.elab.spine(self.elab.resolve(ext[1]))
        if head.kind != "const" or not isinstance(head.value, str) or len(args) != 2:
            return None
        cname = head.value
        if not cname.startswith("int_"):
            return None
        prefix, spec_name = cname.rsplit("_", 1)
        spec = _INT_SPECS.get(spec_name)
        op = prefix[4:]
        if spec is None or op not in {"le", "lt", "ge", "gt"}:
            return None
        tag = _term("nat", value=spec.tag)
        if op in {"le", "lt"}:
            lhs, rhs, need_strict = self.elab.resolve(args[0]), self.elab.resolve(args[1]), op == "lt"
        else:
            lhs, rhs, need_strict = self.elab.resolve(args[1]), self.elab.resolve(args[0]), op == "gt"

        if not need_strict and self.elab.convertible(lhs, rhs):
            return _apps(_constant("holdfast_int_le_refl"), tag, lhs)
        if max_steps < 0:
            return None

        edges = self._harvest(spec, environment, facts, extra_nodes=(lhs, rhs))
        if not edges:
            return None
        outgoing_edges = _OrderGraphSearch.index_by_source(edges, lambda e: e.src)

        def _check(edge: _IntOrderEdge) -> _Term | None:
            if edge.dst == rhs and (edge.strict or not need_strict):
                return (
                    edge.proof
                    if (need_strict or not edge.strict)
                    else _apps(_constant("holdfast_int_lt_imp_le"), tag, lhs, rhs, edge.proof)
                )
            return None

        return _OrderGraphSearch.search(
            outgoing_edges,
            [lhs],
            [max_steps],
            max_hops=None,
            compose=lambda cur, nxt: self._compose(tag, cur, nxt),
            target_of=lambda e: e.dst,
            record_better=self._record_better,
            check=_check,
        )

    def find_contradiction(
        self,
        goal: _Term,
        environment: dict[str, _Binding],
        facts: tuple[_Binding, ...],
        max_steps: int = MAX_INT_ORDER_STEPS,
    ) -> _Term | None:
        """Prove goal from x < x or a == b / a != b contradictions on any integer type."""
        if max_steps <= 0:
            return None
        scoped = self.elab._expand_fact_bindings((*facts, *environment.values()))
        for spec in _INT_SPECS.values():
            edges, eq_facts, diseqs = self._harvest_core(spec, scoped, for_contradiction=True)
            tag = _term("nat", value=spec.tag)
            for u, v, hne in diseqs:
                if self.elab.convertible(u, v):
                    eq_uv = _apps(_constant("Refl"), spec.const, u)
                    return _apps(_constant("holdfast_int_eq_contra"), goal, tag, u, v, eq_uv, hne)
                for a, b, heq in eq_facts:
                    if a == u and b == v:
                        return _apps(_constant("holdfast_int_eq_contra"), goal, tag, u, v, heq, hne)
                    if a == v and b == u:
                        sym = _apps(_constant("Symm"), spec.const, a, b, heq)
                        return _apps(_constant("holdfast_int_eq_contra"), goal, tag, u, v, sym, hne)
            if not edges:
                continue
            outgoing_edges = _OrderGraphSearch.index_by_source(edges, lambda e: e.src)
            destinations = {e.dst for e in edges}
            starts = sorted((node for node in outgoing_edges if node in destinations), key=repr)
            budget = [max_steps]

            def _check(edge: _IntOrderEdge, tag: _Term = tag) -> _Term | None:
                if edge.src == edge.dst and edge.strict:
                    return _apps(
                        _constant("holdfast_int_lt_le_contra"),
                        goal, tag, edge.src, edge.src, edge.proof,
                        _apps(_constant("holdfast_int_le_refl"), tag, edge.src),
                    )
                return None

            res = _OrderGraphSearch.search(
                outgoing_edges,
                starts,
                budget,
                max_hops=None,
                compose=lambda cur, nxt, tag=tag: self._compose(tag, cur, nxt),
                target_of=lambda e: e.dst,
                record_better=self._record_better,
                check=_check,
            )
            if res is not None:
                return res
            if diseqs and budget[0] > 0:
                for u, v, hne in diseqs:
                    p_uv = self._reach_le(outgoing_edges, u, v, budget, tag)
                    if p_uv is None:
                        continue
                    p_vu = self._reach_le(outgoing_edges, v, u, budget, tag)
                    if p_vu is not None:
                        eq_uv = _apps(_constant("holdfast_int_le_antisym"), tag, u, v, p_uv, p_vu)
                        return _apps(_constant("holdfast_int_eq_contra"), goal, tag, u, v, eq_uv, hne)
        return None


def compose_equalities(value_type: _Term, operands: list[_Term], proofs: list[_Term]) -> _Term:
    """Keep proof depth logarithmic even for a long flat list of steps."""
    def path(start: int, stop: int) -> _Term:
        if stop == start + 1:
            return proofs[start]
        mid = (start + stop) // 2
        return _apps(_constant("Trans"), value_type, operands[start], operands[mid], operands[stop],
                     path(start, mid), path(mid, stop))

    return path(0, len(proofs))


def compose_order_chain(
    value_type: _Term, operands: list[_Term], operators: list[str], proofs: list[_Term],
) -> _Term:
    """Compose checked links in source order, reversing a descending path as a whole."""
    spec = _INT_SPECS.get(value_type.value) if value_type.kind == "const" and isinstance(value_type.value, str) else None
    tag = _term("nat", value=spec.tag) if spec is not None else None
    descending = any(op in {">", ">="} for op in operators)

    def link(index: int) -> _IntOrderEdge:
        a, b = operands[index], operands[index + 1]
        op, proof = operators[index], proofs[index]
        if descending:
            if op == "==":
                proof = _apps(_constant("Symm"), value_type, a, b, proof)
            a, b = b, a
        if value_type == _CHAR:
            code = _constant("char_to_nat")
            if op == "==":
                proof = _apps(_constant("Congr"), _CHAR, _NAT, a, b, code, proof)
            a, b = _app(code, a), _app(code, b)
        if op == "==":
            if tag is None:
                proof = _apps(_constant("holdfast_nat_leb_of_eq"), a, b, proof)
            else:
                eq = _apps(_constant("holdfast_int_eq_of_eq"), tag, a, b, proof)
                proof = _apps(_constant("holdfast_int_eq_imp_le"), tag, a, b, eq)
        return _IntOrderEdge(a, b, op in {"<", ">"}, proof)

    def path(start: int, stop: int) -> _IntOrderEdge:
        if stop == start + 1:
            return link(start)
        mid = (start + stop) // 2
        left, right = path(start, mid), path(mid, stop)
        if descending:
            left, right = right, left
        if tag is not None:
            return FixedWidthIntOrderProver._compose(tag, left, right)

        # Nat.ltb a b reduces to Nat.leb (S a) b. If only the second
        # link is strict, lifting both ends of the first reduces back to it.
        strict = left.strict or right.strict
        a = _app(_constant("Succ"), left.src) if strict else left.src
        b = _app(_constant("Succ"), right.src) if right.strict else right.src
        trans = _constant("holdfast_nat_leb_trans")
        first = left.proof
        if left.strict and right.strict:
            first = _apps(trans, a, left.dst, b, first, _app(_constant("holdfast_nat_leb_succ_self"), left.dst))
        proof = _apps(trans, a, b, right.dst, first, right.proof)
        return _IntOrderEdge(left.src, right.dst, strict, proof)

    return path(0, len(operators)).proof


type _Poly = dict[tuple[int, ...], int]
type _BooleanSkeleton = tuple[object, ...]


class NatPolynomialEqualityProver:
    """Reflective ``Nat`` semiring polynomial normalizer and e-graph bridge."""

    def __init__(self, elaborator: _Elaborator) -> None:
        self.elab = elaborator

    @staticmethod
    def _poly_add(p1: _Poly, p2: _Poly) -> _Poly | None:
        res = dict(p1)
        for mono, coeff in p2.items():
            nxt = res.get(mono, 0) + coeff
            if nxt > 0:
                res[mono] = nxt
            if len(res) > MAX_POLY_TERMS:
                return None
        return res

    @staticmethod
    def _poly_mul(p1: _Poly, p2: _Poly) -> _Poly | None:
        res: _Poly = {}
        for m1, c1 in p1.items():
            for m2, c2 in p2.items():
                mono = tuple(sorted((*m1, *m2)))
                if len(mono) > MAX_POLY_DEGREE:
                    return None
                res[mono] = res.get(mono, 0) + c1 * c2
                if len(res) > MAX_POLY_TERMS:
                    return None
        return res

    def _collect_rep_map(self, egraph: VersionedEGraph, terms: Sequence[_Term]) -> dict[int, _Term]:
        rep_map: dict[int, _Term] = {}
        seen_roots: set[int] = set()

        def visit(t: _Term, depth: int = 0) -> None:
            if depth > MAX_POLY_DEPTH:
                return
            r = self.elab.resolve(t)
            if r.kind == "nat":
                return
            h, args = self.elab.spine(r)
            if h == _constant("Succ") and len(args) == 1:
                visit(args[0], depth + 1)
                return
            if h in {_constant("+"), _constant("*")} and len(args) == 2:
                visit(args[0], depth + 1)
                visit(args[1], depth + 1)
                return
            node_id = egraph.term_to_id.get(r)
            if node_id is None:
                return
            root = egraph.find(node_id)
            if root in seen_roots:
                return
            seen_roots.add(root)
            # Prefer small Nat literals for folding, e.g. a == 2 gives a + a == 4.
            chosen = r
            for member_id in egraph.class_members.get(root, ()):
                m_node = egraph.nodes[member_id]
                if m_node.kind == "nat" and cast("int", m_node.value) <= MAX_POLY_CONST:
                    chosen = m_node
                    break
            rep_map[root] = chosen

        for term in terms:
            visit(term)
        return rep_map

    def _reflect(
        self,
        term: _Term,
        atoms: list[_Term],
        atom_idx: dict[_Term, int],
        *,
        egraph: VersionedEGraph | None = None,
        rep_map: dict[int, _Term] | None = None,
        depth: int = 0,
    ) -> tuple[_Term, _Poly] | None:
        if depth > MAX_POLY_DEPTH:
            return None
        r = self.elab.resolve(term)
        if r.kind == "nat":
            val = cast("int", r.value)
            if val <= MAX_POLY_CONST:
                poly: _Poly = {(): val} if val > 0 else {}
                return _app(_constant("holdfast_npe_const"), r), poly
        else:
            h, args = self.elab.spine(r)
            if h == _constant("Succ") and len(args) == 1:
                inner = self._reflect(args[0], atoms, atom_idx, egraph=egraph, rep_map=rep_map, depth=depth + 1)
                if inner is None:
                    return None
                ast_x, poly_x = inner
                poly_s = self._poly_add({(): 1}, poly_x)
                if poly_s is None:
                    return None
                return _apps(_constant("holdfast_npe_add"), _app(_constant("holdfast_npe_const"), _term("nat", value=1)), ast_x), poly_s
            if h == _constant("+") and len(args) == 2:
                left = self._reflect(args[0], atoms, atom_idx, egraph=egraph, rep_map=rep_map, depth=depth + 1)
                right = self._reflect(args[1], atoms, atom_idx, egraph=egraph, rep_map=rep_map, depth=depth + 1)
                if left is None or right is None:
                    return None
                poly_sum = self._poly_add(left[1], right[1])
                if poly_sum is None:
                    return None
                return _apps(_constant("holdfast_npe_add"), left[0], right[0]), poly_sum
            if h == _constant("*") and len(args) == 2:
                left = self._reflect(args[0], atoms, atom_idx, egraph=egraph, rep_map=rep_map, depth=depth + 1)
                right = self._reflect(args[1], atoms, atom_idx, egraph=egraph, rep_map=rep_map, depth=depth + 1)
                if left is None or right is None:
                    return None
                poly_prod = self._poly_mul(left[1], right[1])
                if poly_prod is None:
                    return None
                return _apps(_constant("holdfast_npe_mul"), left[0], right[0]), poly_prod

        key_term = r
        if egraph is not None and rep_map is not None:
            node_id = egraph.term_to_id.get(r)
            if node_id is not None:
                key_term = rep_map.get(egraph.find(node_id), r)
        if key_term.kind == "nat" and cast("int", key_term.value) <= MAX_POLY_CONST:
            val = cast("int", key_term.value)
            poly_lit: _Poly = {(): val} if val > 0 else {}
            return _app(_constant("holdfast_npe_const"), key_term), poly_lit
        idx = atom_idx.get(key_term)
        if idx is None:
            if len(atoms) >= MAX_POLY_VARS:
                return None
            idx = len(atoms)
            atoms.append(key_term)
            atom_idx[key_term] = idx
        return _app(_constant("holdfast_npe_var"), _term("nat", value=idx)), {(idx,): 1}

    def polynomial_key(
        self, egraph: VersionedEGraph, term: _Term,
    ) -> tuple[tuple[tuple[int, ...], int], ...] | None:
        """Return a canonical polynomial key modulo current e-graph roots."""
        r = self.elab.resolve(term)
        rep_map = self._collect_rep_map(egraph, (r,))
        atoms: list[_Term] = []
        atom_idx: dict[_Term, int] = {}
        reflected = self._reflect(r, atoms, atom_idx, egraph=egraph, rep_map=rep_map)
        if reflected is None:
            return None
        _, poly = reflected
        remapped: dict[tuple[int, ...], int] = {}
        for mono, coeff in poly.items():
            mapped_mono: list[int] = []
            for var_idx in mono:
                atom = atoms[var_idx]
                node_id = egraph.term_to_id.get(atom)
                mapped_mono.append(egraph.find(node_id) if node_id is not None else -(var_idx + 1))
            key_m = tuple(sorted(mapped_mono))
            remapped[key_m] = remapped.get(key_m, 0) + coeff
        return tuple(sorted(remapped.items()))

    @staticmethod
    def _build_env(atoms: Sequence[_Term]) -> _Term:
        env = _app(_constant("Seq_Empty"), _NAT)
        for atom in reversed(atoms):
            env = _apps(_constant("Seq_Cons"), _NAT, atom, env)
        return env

    def prove_equal(self, lhs: _Term, rhs: _Term) -> _Term | None:
        """Synthesize an axiom-free reflective proof of ``Eq nat lhs rhs`` if equal as polynomials."""
        lhs_r = self.elab.resolve(lhs)
        rhs_r = self.elab.resolve(rhs)
        if lhs_r == rhs_r:
            return _apps(_constant("Refl"), _NAT, lhs_r)
        atoms: list[_Term] = []
        atom_idx: dict[_Term, int] = {}
        left = self._reflect(lhs_r, atoms, atom_idx)
        right = self._reflect(rhs_r, atoms, atom_idx)
        if left is None or right is None or left[1] != right[1]:
            return None
        env = self._build_env(atoms)
        refl_true = _apps(_constant("Refl"), _BOOL, _term("bool", value=1))
        return _apps(_constant("holdfast_npoly_sound"), env, left[0], right[0], refl_true)

    def _rewrite_nat_atoms(
        self,
        egraph: VersionedEGraph,
        term: _Term,
        rep_map: dict[int, _Term],
        depth: int = 0,
    ) -> tuple[_Term, _Term | None]:
        if depth > MAX_POLY_DEPTH:
            return term, None
        r = self.elab.resolve(term)
        if r.kind == "nat":
            return r, None
        h, args = self.elab.spine(r)
        if h == _constant("Succ") and len(args) == 1:
            a_canon, p_a = self._rewrite_nat_atoms(egraph, args[0], rep_map, depth + 1)
            if p_a is None:
                return r, None
            z = self.elab.fresh(_NAT)
            lam = _term("lam", _NAT, _app(h, z), value=cast("int", z.value))
            return _app(h, a_canon), _apps(_constant("Congr"), _NAT, _NAT, args[0], a_canon, lam, p_a)
        if h in {_constant("+"), _constant("*")} and len(args) == 2:
            l_canon, p_l = self._rewrite_nat_atoms(egraph, args[0], rep_map, depth + 1)
            r_canon, p_r = self._rewrite_nat_atoms(egraph, args[1], rep_map, depth + 1)
            if p_l is None and p_r is None:
                return r, None
            mid = _apps(h, l_canon, args[1])
            final_t = _apps(h, l_canon, r_canon)
            p_acc: _Term | None = None
            if p_l is not None:
                z = self.elab.fresh(_NAT)
                lam = _term("lam", _NAT, _apps(h, z, args[1]), value=cast("int", z.value))
                p_acc = _apps(_constant("Congr"), _NAT, _NAT, args[0], l_canon, lam, p_l)
            if p_r is not None:
                z = self.elab.fresh(_NAT)
                lam = _term("lam", _NAT, _apps(h, l_canon, z), value=cast("int", z.value))
                step_r = _apps(_constant("Congr"), _NAT, _NAT, args[1], r_canon, lam, p_r)
                p_acc = step_r if p_acc is None else _apps(_constant("Trans"), _NAT, r, mid, final_t, p_acc, step_r)
            return final_t, p_acc
        node_id = egraph.term_to_id.get(r)
        if node_id is None:
            return r, None
        rep = rep_map.get(egraph.find(node_id))
        if rep is None or rep == r:
            return r, None
        p = egraph.explain(_NAT, r, rep)
        return (rep, p) if p is not None else (r, None)

    def prove_equal_mod_egraph(
        self, egraph: VersionedEGraph, lhs: _Term, rhs: _Term,
    ) -> _Term | None:
        """Equate ``lhs`` and ``rhs`` as ``Nat`` polynomials modulo e-graph equivalence classes."""
        lhs_r = self.elab.resolve(lhs)
        rhs_r = self.elab.resolve(rhs)
        if lhs_r == rhs_r:
            return _apps(_constant("Refl"), _NAT, lhs_r)
        rep_map = self._collect_rep_map(egraph, (lhs_r, rhs_r))
        atoms: list[_Term] = []
        atom_idx: dict[_Term, int] = {}
        left = self._reflect(lhs_r, atoms, atom_idx, egraph=egraph, rep_map=rep_map)
        right = self._reflect(rhs_r, atoms, atom_idx, egraph=egraph, rep_map=rep_map)
        if left is None or right is None or left[1] != right[1]:
            return None
        lhs_canon, p_l = self._rewrite_nat_atoms(egraph, lhs_r, rep_map)
        rhs_canon, p_r = self._rewrite_nat_atoms(egraph, rhs_r, rep_map)
        p_poly = self.prove_equal(lhs_canon, rhs_canon)
        if p_poly is None:
            return None
        acc_p = p_poly
        if p_l is not None:
            acc_p = _apps(_constant("Trans"), _NAT, lhs_r, lhs_canon, rhs_canon, p_l, acc_p)
        if p_r is not None:
            p_r_sym = _apps(_constant("Symm"), _NAT, rhs_r, rhs_canon, p_r)
            acc_p = _apps(_constant("Trans"), _NAT, lhs_r, rhs_canon, rhs_r, acc_p, p_r_sym)
        return acc_p


class NatModularProver:
    """Reduce remainder equalities to polynomial identities checked by Rocq."""

    def __init__(self, elaborator: _Elaborator) -> None:
        self.elab = elaborator
        self.nodes = 0
        self.steps = 0
        self.rewrites: dict[_Term, tuple[_Term, _Term]] = {}

    def _remainder(self, term: _Term) -> tuple[_Term, _Term] | None:
        head, args = self.elab.spine(self.elab.resolve(term))
        if head == _constant("%") and len(args) == 2:
            return args[0], args[1]
        return None

    def _collect_rewrites(self, d: _Term, facts: tuple[_Binding, ...]) -> None:
        for kind, lhs, target, evidence in arithmetic_facts(self.elab, facts):
            if kind != _NAT:
                continue
            rhs, proof = target, evidence
            a, b = self._remainder(lhs), self._remainder(rhs)
            if b is not None and b[1] == d and (a is None or a[1] != d):
                proof = _apps(_constant("Symm"), _NAT, lhs, rhs, proof)
                a, b, rhs = b, a, lhs
            if a is None or a[1] != d:
                continue
            if b is not None and b[1] == d:
                self.rewrites[a[0]] = b[0], proof
            else:
                self.rewrites[a[0]] = rhs, _apps(_constant("holdfast_nat_mod_lift"), a[0], rhs, d, proof)

    def _normalize(self, term: _Term, d: _Term, depth: int = 0) -> tuple[_Term, _Term] | None:
        """Return x and a proof of term % d == x % d. Apply premises once to avoid cycles."""
        self.elab.tick()
        self.nodes += 1
        if self.nodes > MAX_MODULAR_NODES or depth > MAX_POLY_DEPTH:
            return None
        if term in self.rewrites:
            return self.rewrites[term]
        head, args = self.elab.spine(term)
        if head == _constant("%") and len(args) == 2:
            if args[1] == d:
                collapse = _apps(_constant("holdfast_nat_mod_mod"), args[0], d)
            elif (multiple := self._balance(args[1], _term("nat", value=0), d)) is not None:
                collapse = _apps(_constant("holdfast_nat_mod_nested"), *args, d, multiple)
            else:
                return term, _apps(_constant("Refl"), _NAT, _apps(head, term, d))
            reduced = self._normalize(args[0], d, depth + 1)
            if reduced is None:
                return None
            x, proof = reduced
            return x, _apps(_constant("Trans"), _NAT, _apps(head, term, d), _apps(head, args[0], d),
                            _apps(head, x, d), collapse, proof)
        if head == _constant("Succ") and len(args) == 1:
            head, args = _constant("+"), [_term("nat", value=1), args[0]]
        if head in {_constant("+"), _constant("*")} and len(args) == 2:
            left = self._normalize(args[0], d, depth + 1)
            right = self._normalize(args[1], d, depth + 1)
            if left is None or right is None:
                return None
            if (left[0], right[0]) != (args[0], args[1]):
                lemma = "holdfast_nat_mod_add" if head == _constant("+") else "holdfast_nat_mod_mul"
                return _apps(head, left[0], right[0]), _apps(
                    _constant(lemma), *args, left[0], right[0], d, left[1], right[1],
                )
        return term, _apps(_constant("Refl"), _NAT, _apps(_constant("%"), term, d))

    def _divide(self, delta: _Poly, divisor: _Poly) -> _Poly | None:
        """Try exact division over signed coefficients in graded lexicographic order."""
        if not divisor or len(delta) > MAX_POLY_TERMS:
            return None

        def leading(poly: _Poly) -> tuple[int, ...]:
            return max(poly, key=lambda mono: (len(mono), mono))

        first = leading(divisor)
        quotient: _Poly = {}
        while delta:
            self.elab.tick()
            self.steps += 1
            if self.steps > MAX_POLY_TERMS or len(delta) > MAX_POLY_TERMS:
                return None
            top = leading(delta)
            scale, rest = divmod(delta[top], divisor[first])
            if rest or abs(scale) > MAX_POLY_CONST:
                return None
            variables = list(top)
            for var in first:
                if var not in variables:
                    return None
                variables.remove(var)
            quotient[tuple(variables)] = scale
            for mono, coefficient in divisor.items():
                key = tuple(sorted((*variables, *mono)))
                value = delta.get(key, 0) - coefficient * scale
                if value:
                    delta[key] = value
                else:
                    delta.pop(key, None)
        return quotient

    @staticmethod
    def _sum(parts: list[_Term]) -> _Term:
        if not parts:
            return _term("nat", value=0)
        if len(parts) == 1:
            return parts[0]
        mid = len(parts) // 2
        return _apps(_constant("+"), NatModularProver._sum(parts[:mid]), NatModularProver._sum(parts[mid:]))

    def _balance(self, a: _Term, b: _Term, d: _Term) -> _Term | None:
        if a == b:
            return _apps(_constant("Refl"), _NAT, _apps(_constant("%"), a, d))
        # Rewritten subterms and divisors may contain shared expressions that
        # normalization did not traverse. Bound their expanded size before reflection.
        pending = [a, b, d]
        for _ in range(MAX_MODULAR_NODES):
            if not pending:
                break
            self.elab.tick()
            head, args = self.elab.spine(self.elab.resolve(pending.pop()))
            if head in {_constant("+"), _constant("*"), _constant("Succ")}:
                pending.extend(args)
        if pending:
            return None
        normalizer = NatPolynomialEqualityProver(self.elab)
        atoms: list[_Term] = []
        indices: dict[_Term, int] = {}
        lhs, rhs, divisor = (normalizer._reflect(t, atoms, indices) for t in (a, b, d))
        if lhs is None or rhs is None or divisor is None:
            return None
        if any(value > MAX_POLY_CONST for _, poly in (lhs, rhs, divisor) for value in poly.values()):
            return None
        delta = {key: diff for key in lhs[1].keys() | rhs[1].keys()
                 if (diff := lhs[1].get(key, 0) - rhs[1].get(key, 0))}
        quotient = self._divide(delta, divisor[1])
        if quotient is None:
            return None
        # Move negative terms across the equality to keep both witnesses natural.
        left: list[_Term] = []
        right: list[_Term] = []
        for mono, coefficient in quotient.items():
            product = _term("nat", value=abs(coefficient))
            for index in mono:
                product = _apps(_constant("*"), product, atoms[index])
            (left if coefficient < 0 else right).append(product)
        k, offset = self._sum(left), self._sum(right)
        proof = normalizer.prove_equal(
            _apps(_constant("+"), a, _apps(_constant("*"), k, d)),
            _apps(_constant("+"), b, _apps(_constant("*"), offset, d)),
        )
        if proof is None:
            return None
        return _apps(_constant("holdfast_nat_mod_balance"), a, b, d, k, offset, proof)

    def _small(self, b: _Term, d: _Term, facts: tuple[_Binding, ...]) -> _Term | None:
        if self.elab.whnf(_apps(_constant("<"), b, d)) == _term("bool", value=1):
            return _apps(_constant("Refl"), _BOOL, _term("bool", value=1))
        for low, high, strict, proof in natural_bounds(self.elab, facts):
            if high != d:
                continue
            if (strict and low == b) or (not strict and low == _apps(_constant("Succ"), b)):
                return proof
            if not strict and low == _apps(_constant("+"), b, _term("nat", value=1)):
                return _apps(_constant("holdfast_nat_ltb_of_leb_add1"), b, d, proof)
            if b == _term("nat", value=0) and low == _term("nat", value=1) and not strict:
                return proof
        return None

    def prove(self, lhs: _Term, rhs: _Term, facts: tuple[_Binding, ...]) -> _Term | None:
        left, right = self._remainder(lhs), self._remainder(rhs)
        if left is None:
            if right is None or (reverse := self.prove(rhs, lhs, facts)) is None:
                return None
            return _apps(_constant("Symm"), _NAT, rhs, lhs, reverse)
        a, d = left
        facts = facts[:MAX_MODULAR_NODES]
        mod = _constant("%")
        if right is not None and right[1] == d:
            b = right[0]
            endpoint = _apps(_constant("Refl"), _NAT, rhs)
        elif (bound := self._small(rhs, d, facts)) is not None:
            b = rhs
            endpoint = _apps(_constant("holdfast_nat_mod_small"), b, d, bound)
        else:
            return None
        self._collect_rewrites(d, facts)
        x, y = self._normalize(a, d), self._normalize(b, d)
        if x is None or y is None or (balance := self._balance(x[0], y[0], d)) is None:
            return None
        rx, ry, rb = _apps(mod, x[0], d), _apps(mod, y[0], d), _apps(mod, b, d)
        start = _apps(_constant("Trans"), _NAT, lhs, rx, ry, x[1], balance)
        end = _apps(_constant("Trans"), _NAT, ry, rb, rhs, _apps(_constant("Symm"), _NAT, rb, ry, y[1]), endpoint)
        return _apps(_constant("Trans"), _NAT, lhs, ry, rhs, start, end)


class PropositionalPrechecker:
    """Mizar-style proof-producing propositional forward-chainer and bounded tableau."""

    def __init__(self, elaborator: _Elaborator) -> None:
        self.elab = elaborator

    def _goal_supports_contra(self, goal: _Term) -> bool:
        try:
            return self.elab._is_prop_type(goal) or self.elab.sort(goal) <= 0
        except HoldFastError:
            return False

    @staticmethod
    def _parse_skeleton(term: _Term, resolve: Callable[[_Term], _Term], spine: Callable[[_Term], tuple[_Term, list[_Term]]],
                    depth: int = 0) -> _BooleanSkeleton:
        t = resolve(term)
        if depth > 24:
            return ("atom", t)
        if t.kind == "bool":
            return ("lit", bool(t.value))
        h, args = spine(t)
        if h == _constant("!") and len(args) == 1:
            return ("not", PropositionalPrechecker._parse_skeleton(args[0], resolve, spine, depth + 1))
        if h == _constant("&&") and len(args) == 2:
            return (
                "and",
                PropositionalPrechecker._parse_skeleton(args[0], resolve, spine, depth + 1),
                PropositionalPrechecker._parse_skeleton(args[1], resolve, spine, depth + 1),
            )
        if h == _constant("||") and len(args) == 2:
            return (
                "or",
                PropositionalPrechecker._parse_skeleton(args[0], resolve, spine, depth + 1),
                PropositionalPrechecker._parse_skeleton(args[1], resolve, spine, depth + 1),
            )
        if h == _constant("==>") and len(args) == 2:
            return (
                "imp",
                PropositionalPrechecker._parse_skeleton(args[0], resolve, spine, depth + 1),
                PropositionalPrechecker._parse_skeleton(args[1], resolve, spine, depth + 1),
            )
        if h in {_constant("eq_bool"), _constant("<==>")} and len(args) == 2:
            return (
                "iff",
                PropositionalPrechecker._parse_skeleton(args[0], resolve, spine, depth + 1),
                PropositionalPrechecker._parse_skeleton(args[1], resolve, spine, depth + 1),
            )
        if h == _constant("ne_bool") and len(args) == 2:
            return (
                "xor",
                PropositionalPrechecker._parse_skeleton(args[0], resolve, spine, depth + 1),
                PropositionalPrechecker._parse_skeleton(args[1], resolve, spine, depth + 1),
            )
        return ("atom", t)

    @staticmethod
    def _skeleton_atoms(skeleton: _BooleanSkeleton, out: list[_Term], seen: set[_Term]) -> None:
        tag = skeleton[0]
        if tag == "atom":
            atom = cast("_Term", skeleton[1])
            if atom not in seen:
                seen.add(atom)
                out.append(atom)
        elif tag == "not":
            PropositionalPrechecker._skeleton_atoms(cast("_BooleanSkeleton", skeleton[1]), out, seen)
        elif tag in {"and", "or", "imp", "iff", "xor"}:
            PropositionalPrechecker._skeleton_atoms(cast("_BooleanSkeleton", skeleton[1]), out, seen)
            PropositionalPrechecker._skeleton_atoms(cast("_BooleanSkeleton", skeleton[2]), out, seen)

    @staticmethod
    def _evaluate_skeleton(skeleton: _BooleanSkeleton, assign: dict[_Term, bool]) -> bool | None:
        tag = skeleton[0]
        if tag == "lit":
            return cast("bool", skeleton[1])
        if tag == "atom":
            return assign.get(cast("_Term", skeleton[1]))
        if tag == "not":
            v = PropositionalPrechecker._evaluate_skeleton(cast("_BooleanSkeleton", skeleton[1]), assign)
            return None if v is None else (not v)
        lv = PropositionalPrechecker._evaluate_skeleton(cast("_BooleanSkeleton", skeleton[1]), assign)
        rv = PropositionalPrechecker._evaluate_skeleton(cast("_BooleanSkeleton", skeleton[2]), assign)
        if tag == "and":
            if lv is False or rv is False:
                return False
            return True if (lv is True and rv is True) else None
        if tag == "or":
            if lv is True or rv is True:
                return True
            return False if (lv is False and rv is False) else None
        if tag == "imp":
            if lv is False or rv is True:
                return True
            return False if (lv is True and rv is False) else None
        if lv is None or rv is None:
            return None
        if tag == "iff":
            return lv == rv
        return lv != rv

    @staticmethod
    def _rebuild_skeleton(skeleton: _BooleanSkeleton, subst: dict[_Term, _Term]) -> _Term:
        tag = skeleton[0]
        if tag == "lit":
            return _term("bool", value=int(cast("bool", skeleton[1])))
        if tag == "atom":
            atom = cast("_Term", skeleton[1])
            return subst.get(atom, atom)
        if tag == "not":
            return _app(_constant("!"), PropositionalPrechecker._rebuild_skeleton(cast("_BooleanSkeleton", skeleton[1]), subst))
        left = PropositionalPrechecker._rebuild_skeleton(cast("_BooleanSkeleton", skeleton[1]), subst)
        right = PropositionalPrechecker._rebuild_skeleton(cast("_BooleanSkeleton", skeleton[2]), subst)
        op = {
            "and": "&&",
            "or": "||",
            "imp": "==>",
            "iff": "eq_bool",
            "xor": "ne_bool",
        }[cast("str", tag)]
        return _apps(_constant(op), left, right)

    def _prove_tableau(
        self,
        goal: _Term,
        goal_skeleton: _BooleanSkeleton | None,
        goal_target: bool | None,
        hyps: list[tuple[_BooleanSkeleton, _Term, bool]],
    ) -> _Term | None:
        if not self._goal_supports_contra(goal):
            return None
        atoms: list[_Term] = []
        seen_atoms: set[_Term] = set()
        if goal_skeleton is not None:
            self._skeleton_atoms(goal_skeleton, atoms, seen_atoms)
        if len(atoms) > MAX_PRECHECKER_ATOMS:
            return None

        # Select relevant hypotheses without exceeding MAX_PRECHECKER_ATOMS.
        selected: list[tuple[_BooleanSkeleton, _Term, bool]] = []
        if goal_skeleton is not None:
            hyp_info = []
            for hs, hp, hexp in hyps:
                ha: list[_Term] = []
                self._skeleton_atoms(hs, ha, set())
                hyp_info.append((hs, hp, hexp, ha))
            changed = True
            while changed:
                changed = False
                for hs, hp, hexp, ha in hyp_info:
                    if any(hp is shp for _, shp, _ in selected):
                        continue
                    if not ha or any(a in seen_atoms for a in ha):
                        new_atoms = [a for a in ha if a not in seen_atoms]
                        if len(atoms) + len(new_atoms) <= MAX_PRECHECKER_ATOMS:
                            atoms.extend(new_atoms)
                            seen_atoms.update(new_atoms)
                            selected.append((hs, hp, hexp))
                            changed = True
        else:
            for hs, hp, hexp in hyps:
                ha = []
                self._skeleton_atoms(hs, ha, set())
                new_atoms = [a for a in ha if a not in seen_atoms]
                if len(atoms) + len(new_atoms) <= MAX_PRECHECKER_ATOMS:
                    atoms.extend(new_atoms)
                    seen_atoms.update(new_atoms)
                    selected.append((hs, hp, hexp))

        if not atoms and goal_skeleton is None and not selected:
            return None

        # Fast truth-table validity check before constructing any Gallina term.
        n_atoms = len(atoms)
        for mask in range(1 << n_atoms):
            assign = {atoms[i]: bool((mask >> i) & 1) for i in range(n_atoms)}
            if all(self._evaluate_skeleton(hs, assign) == hexp for hs, _, hexp in selected):
                if goal_skeleton is None or goal_target is None:
                    return None
                if self._evaluate_skeleton(goal_skeleton, assign) != goal_target:
                    return None

        def solve(
            idx: int,
            assign: dict[_Term, bool],
            subst: dict[_Term, _Term],
            cur_hyps: list[tuple[_BooleanSkeleton, _Term, bool]],
        ) -> _Term | None:
            cur_goal = (
                _apps(_constant("Eq"), _BOOL, self._rebuild_skeleton(goal_skeleton, subst), _term("bool", value=int(goal_target)))
                if goal_skeleton is not None and goal_target is not None
                else goal
            )
            for hs, hp, hexp in cur_hyps:
                val = self._evaluate_skeleton(hs, assign)
                if val is not None and val != hexp:
                    lemma = "holdfast_false_true_elim" if hexp else "holdfast_false_elim"
                    return _apps(_constant(lemma), cur_goal, hp)
            if goal_skeleton is not None and goal_target is not None:
                gval = self._evaluate_skeleton(goal_skeleton, assign)
                if gval is not None and gval == goal_target:
                    return _apps(_constant("Refl"), _BOOL, _term("bool", value=int(goal_target)))
            if idx >= n_atoms:
                return None

            atom = atoms[idx]
            b_var = self.elab.fresh(_BOOL)
            b_id = cast("int", b_var.value)
            true_t = _term("bool", value=1)
            false_t = _term("bool", value=0)
            eq_true_t = _apps(_constant("Eq"), _BOOL, atom, true_t)
            eq_false_t = _apps(_constant("Eq"), _BOOL, atom, false_t)
            h_true = self.elab.fresh(eq_true_t)
            h_false = self.elab.fresh(eq_false_t)
            h_true_id = cast("int", h_true.value)
            h_false_id = cast("int", h_false.value)

            goal_b = cur_goal
            if goal_skeleton is not None and goal_target is not None:
                g_expr_b = self._rebuild_skeleton(goal_skeleton, {**subst, atom: b_var})
                goal_b = _apps(_constant("Eq"), _BOOL, g_expr_b, _term("bool", value=int(goal_target)))

            def specialize_hyps(repl: _Term, eq_proof: _Term) -> list[tuple[_BooleanSkeleton, _Term, bool]]:
                next_hyps: list[tuple[_BooleanSkeleton, _Term, bool]] = []
                for hs, hp, hexp in cur_hyps:
                    ha: list[_Term] = []
                    self._skeleton_atoms(hs, ha, set())
                    if atom not in ha:
                        next_hyps.append((hs, hp, hexp))
                        continue
                    h_orig = self._rebuild_skeleton(hs, {})
                    h_b = self._rebuild_skeleton(hs, {atom: b_var})
                    h_new = self._rebuild_skeleton(hs, {atom: repl})
                    lam = _term("lam", _BOOL, h_b, value=b_id)
                    p_congr = _apps(_constant("Congr"), _BOOL, _BOOL, atom, repl, lam, eq_proof)
                    p_sym = _apps(_constant("Symm"), _BOOL, h_orig, h_new, p_congr)
                    p_new = _apps(_constant("Trans"), _BOOL, h_new, h_orig, _term("bool", value=int(hexp)), p_sym, hp)
                    new_skeleton = self._parse_skeleton(h_new, self.elab.resolve, self.elab.spine)
                    next_hyps.append((new_skeleton, p_new, hexp))
                return next_hyps

            true_proof = solve(
                idx + 1, {**assign, atom: True}, {**subst, atom: true_t},
                specialize_hyps(true_t, h_true),
            )
            if true_proof is None:
                return None
            false_proof = solve(
                idx + 1, {**assign, atom: False}, {**subst, atom: false_t},
                specialize_hyps(false_t, h_false),
            )
            if false_proof is None:
                return None

            if h_true_id not in self.elab.free(true_proof) and h_false_id not in self.elab.free(false_proof):
                motive_lam = _term("lam", _BOOL, goal_b, value=b_id)
                return _term("bool_match", motive_lam, atom, true_proof, false_proof)
            eq_b_t = _apps(_constant("Eq"), _BOOL, atom, b_var)
            motive_lam = _term("lam", _BOOL, self.elab.pi(eq_b_t, goal_b), value=b_id)
            true_lambda = _term("lam", eq_true_t, true_proof, value=h_true_id)
            false_lambda = _term("lam", eq_false_t, false_proof, value=h_false_id)
            match_t = _term("bool_match", motive_lam, atom, true_lambda, false_lambda)
            return _app(match_t, _apps(_constant("Refl"), _BOOL, atom))

        return solve(0, {}, {}, selected)

    def prove(self, goal: _Term, facts: tuple[_Binding, ...]) -> _Term | None:
        """Discharge propositional entailments, tautologies, or equality/disequality contradictions."""
        pos: dict[_Term, _Term] = {}
        neg: dict[_Term, _Term] = {}
        eq_facts: list[tuple[_Term, _Term, _Term, _Term]] = []
        raw_hyps: list[tuple[_BooleanSkeleton, _Term, bool]] = []
        contra: list[tuple[_Term, _Term, _Term]] = []
        can_contra = self._goal_supports_contra(goal)

        def record_pos(t: _Term, p: _Term, depth: int = 0) -> None:
            if depth > 16 or contra:
                return
            t = self.elab.resolve(t)
            if t == _term("bool", value=0):
                contra.append((t, p, _apps(_constant("Refl"), _BOOL, t)))
                return
            if t in neg:
                contra.append((t, p, neg[t]))
                return
            if t in pos:
                return
            pos[t] = p
            h, args = self.elab.spine(t)
            if h == _constant("&&") and len(args) == 2:
                record_pos(args[0], _apps(_constant("holdfast_and_left"), args[0], args[1], p), depth + 1)
                record_pos(args[1], _apps(_constant("holdfast_and_right"), args[0], args[1], p), depth + 1)
            elif h == _constant("!") and len(args) == 1:
                record_neg(args[0], _apps(_constant("holdfast_not_true_to_false"), args[0], p), depth + 1)
            elif h == _constant("ne_nat") and len(args) == 2:
                record_neg(_apps(_constant("eq_nat"), args[0], args[1]), _apps(_constant("holdfast_ne_nat_false"), args[0], args[1], p), depth + 1)
            elif h == _constant("ne_bool") and len(args) == 2:
                record_neg(_apps(_constant("eq_bool"), args[0], args[1]), _apps(_constant("holdfast_ne_bool_false"), args[0], args[1], p), depth + 1)
            elif h == _constant("eq_nat") and len(args) == 2:
                eq_facts.append((_NAT, args[0], args[1], _apps(_constant("holdfast_nat_eq_of_eqb"), args[0], args[1], p)))
            elif h in {_constant("eq_bool"), _constant("<==>")} and len(args) == 2:
                eq_facts.append((_BOOL, args[0], args[1], _apps(_constant("holdfast_eq_bool_true"), args[0], args[1], p)))
            elif h.kind == "const" and isinstance(h.value, str) and len(args) == 2:
                if h.value.startswith("int_ne_") and (spec := _INT_SPECS.get(h.value[len("int_ne_") :])) is not None:
                    record_neg(
                        _apps(_constant(f"int_eq_{spec.name}"), args[0], args[1]),
                        _apps(_constant("holdfast_int_ne_false"), _term("nat", value=spec.tag), args[0], args[1], p),
                        depth + 1,
                    )
                elif h.value.startswith("int_eq_") and (spec := _INT_SPECS.get(h.value[len("int_eq_") :])) is not None:
                    eq_facts.append((
                        spec.const,
                        args[0],
                        args[1],
                        _apps(_constant("holdfast_int_eq_true"), _term("nat", value=spec.tag), args[0], args[1], p),
                    ))

        def record_neg(t: _Term, p: _Term, depth: int = 0) -> None:
            if depth > 16 or contra:
                return
            t = self.elab.resolve(t)
            if t == _term("bool", value=1):
                contra.append((t, _apps(_constant("Refl"), _BOOL, t), p))
                return
            if t in pos:
                contra.append((t, pos[t], p))
                return
            if t in neg:
                return
            neg[t] = p
            h, args = self.elab.spine(t)
            if h == _constant("||") and len(args) == 2:
                record_neg(args[0], _apps(_constant("holdfast_or_false_l"), args[0], args[1], p), depth + 1)
                record_neg(args[1], _apps(_constant("holdfast_or_false_r"), args[0], args[1], p), depth + 1)
            elif h == _constant("!") and len(args) == 1:
                record_pos(args[0], _apps(_constant("holdfast_not_false_to_true"), args[0], p), depth + 1)
            elif h == _constant("==>") and len(args) == 2:
                record_pos(args[0], _apps(_constant("holdfast_implies_false_l"), args[0], args[1], p), depth + 1)
                record_neg(args[1], _apps(_constant("holdfast_implies_false_r"), args[0], args[1], p), depth + 1)

        truth = _term("bool", value=1)
        false_t = _term("bool", value=0)

        for fact in facts:
            ft_w = self.elab.whnf(fact.type)
            if ft_w.kind == "pi" and cast("int", ft_w.value) not in self.elab.free(ft_w.args[1]):
                dom_eq = self.elab._extract_equality(ft_w.args[0])
                cod_eq = self.elab._extract_equality(ft_w.args[1])
                if (
                    dom_eq is not None
                    and cod_eq is not None
                    and self.elab.whnf(dom_eq[0]) == _BOOL
                    and self.elab.whnf(cod_eq[0]) == _BOOL
                    and self.elab.whnf(dom_eq[2]) == truth
                    and self.elab.whnf(cod_eq[2]) == truth
                ):
                    a_t = self.elab.resolve(dom_eq[1])
                    b_t = self.elab.resolve(cod_eq[1])
                    imp_expr = _apps(_constant("==>"), a_t, b_t)
                    imp_p = _apps(_constant("holdfast_implies_of_pi"), a_t, b_t, fact.term)
                    record_pos(imp_expr, imp_p)
                    raw_hyps.append((self._parse_skeleton(imp_expr, self.elab.resolve, self.elab.spine), imp_p, True))
                continue
            ext = self.elab._extract_equality(fact.type)
            if ext is None:
                continue
            eq_ty, u, v = ext
            eq_ty_w = self.elab.whnf(eq_ty)
            if eq_ty_w != _BOOL:
                eq_facts.append((eq_ty, u, v, fact.term))
                u_r = self.elab.resolve(u)
                v_r = self.elab.resolve(v)
                if eq_ty_w == _NAT:
                    record_pos(_apps(_constant("eq_nat"), u_r, v_r), _apps(_constant("holdfast_nat_eqb_of_eq"), u_r, v_r, fact.term))
                elif (spec := self.elab._int_spec(eq_ty_w)) is not None:
                    record_pos(
                        _apps(_constant(f"int_eq_{spec.name}"), u_r, v_r),
                        _apps(_constant("holdfast_int_eq_of_eq"), _term("nat", value=spec.tag), u_r, v_r, fact.term),
                    )
                continue
            eq_facts.append((_BOOL, u, v, fact.term))
            uw = self.elab.whnf(u)
            vw = self.elab.whnf(v)
            if vw == truth:
                record_pos(u, fact.term)
                raw_hyps.append((self._parse_skeleton(u, self.elab.resolve, self.elab.spine), fact.term, True))
            elif uw == truth:
                sym_p = _apps(_constant("Symm"), _BOOL, u, v, fact.term)
                record_pos(v, sym_p)
                raw_hyps.append((self._parse_skeleton(v, self.elab.resolve, self.elab.spine), sym_p, True))
            elif vw == false_t:
                record_neg(u, fact.term)
                raw_hyps.append((self._parse_skeleton(u, self.elab.resolve, self.elab.spine), fact.term, False))
            elif uw == false_t:
                sym_p = _apps(_constant("Symm"), _BOOL, u, v, fact.term)
                record_neg(v, sym_p)
                raw_hyps.append((self._parse_skeleton(v, self.elab.resolve, self.elab.spine), sym_p, False))
            else:
                ur = self.elab.resolve(u)
                vr = self.elab.resolve(v)
                eqb_p = _apps(_constant("holdfast_eq_bool_of_eq"), ur, vr, fact.term)
                record_pos(_apps(_constant("eq_bool"), ur, vr), eqb_p)
                raw_hyps.append((self._parse_skeleton(_apps(_constant("eq_bool"), ur, vr), self.elab.resolve, self.elab.spine), eqb_p, True))

        # Phase 1: Bounded unit-propagation natural deduction.
        steps = 0
        changed = True
        while changed and not contra and steps < MAX_PRECHECKER_STEPS:
            changed = False
            for t, p in list(pos.items()):
                if contra or steps >= MAX_PRECHECKER_STEPS:
                    break
                h, args = self.elab.spine(t)
                if h == _constant("==>") and len(args) == 2:
                    a, b = self.elab.resolve(args[0]), self.elab.resolve(args[1])
                    if a in pos and b not in pos:
                        record_pos(b, _apps(_constant("holdfast_implies_mp"), a, b, p, pos[a]))
                        changed = True
                        steps += 1
                    if b in neg and a not in neg:
                        record_neg(a, _apps(_constant("holdfast_implies_mt"), a, b, p, neg[b]))
                        changed = True
                        steps += 1
                elif h == _constant("||") and len(args) == 2:
                    a, b = self.elab.resolve(args[0]), self.elab.resolve(args[1])
                    if a in neg and b not in pos:
                        record_pos(b, _apps(_constant("holdfast_or_elim_l"), a, b, p, neg[a]))
                        changed = True
                        steps += 1
                    if b in neg and a not in pos:
                        record_pos(a, _apps(_constant("holdfast_or_elim_r"), a, b, p, neg[b]))
                        changed = True
                        steps += 1
                elif h in {_constant("eq_bool"), _constant("<==>")} and len(args) == 2:
                    a, b = self.elab.resolve(args[0]), self.elab.resolve(args[1])
                    eq_ab = _apps(_constant("holdfast_eq_bool_true"), a, b, p)
                    if a in pos and b not in pos:
                        record_pos(b, _apps(_constant("Trans"), _BOOL, b, a, truth, _apps(_constant("Symm"), _BOOL, a, b, eq_ab), pos[a]))
                        changed = True
                        steps += 1
                    if b in pos and a not in pos:
                        record_pos(a, _apps(_constant("Trans"), _BOOL, a, b, truth, eq_ab, pos[b]))
                        changed = True
                        steps += 1
                    if a in neg and b not in neg:
                        record_neg(b, _apps(_constant("Trans"), _BOOL, b, a, false_t, _apps(_constant("Symm"), _BOOL, a, b, eq_ab), neg[a]))
                        changed = True
                        steps += 1
                    if b in neg and a not in neg:
                        record_neg(a, _apps(_constant("Trans"), _BOOL, a, b, false_t, eq_ab, neg[b]))
                        changed = True
                        steps += 1
            for t, p in list(neg.items()):
                if contra or steps >= MAX_PRECHECKER_STEPS:
                    break
                h, args = self.elab.spine(t)
                if h == _constant("&&") and len(args) == 2:
                    a, b = self.elab.resolve(args[0]), self.elab.resolve(args[1])
                    if a in pos and b not in neg:
                        record_neg(b, _apps(_constant("holdfast_and_false_elim_l"), a, b, p, pos[a]))
                        changed = True
                        steps += 1
                    if b in pos and a not in neg:
                        record_neg(a, _apps(_constant("holdfast_and_false_elim_r"), a, b, p, pos[b]))
                        changed = True
                        steps += 1

        if contra and can_contra:
            ct, pt, pf = contra[0]
            return _apps(_constant("holdfast_bool_contra"), goal, ct, pt, pf)

        # Check Equalizer-coupled equality/disequality contradiction.
        if can_contra and eq_facts:
            diseqs = [
                (t, neg_p)
                for t, neg_p in neg.items()
                if (sp := self.elab.spine(t))[0].kind == "const"
                and isinstance(sp[0].value, str)
                and len(sp[1]) == 2
                and (sp[0].value in {"eq_nat", "eq_bool", "<==>"} or sp[0].value.startswith("int_eq_"))
            ]
            literals = dict.fromkeys(term for ty, u, v, _ in eq_facts if ty == _NAT for term in (u, v) if term.kind == "nat")
            if diseqs or len(literals) > 1:
                egraph = VersionedEGraph(self.elab)
                for eq_ty, u, v, p in eq_facts:
                    egraph.assert_equality(eq_ty, u, v, p)
                # A guard equating two arguments can force different observations
                # to coincide. Reconstruct the equality before eliminating it.
                representatives: dict[int, _Term] = {}
                for term in literals:
                    node = egraph.term_to_id.get(term)
                    if node is None:
                        continue
                    other = representatives.setdefault(egraph.find(node), term)
                    if term != other and (eq_p := egraph.explain(_NAT, term, other)) is not None:
                        return _apps(_constant("holdfast_nat_eq_contra"), goal, term, other, eq_p,
                                     _apps(_constant("Refl"), _BOOL, false_t))
                for t, _ in diseqs:
                    _, args = self.elab.spine(t)
                    egraph.intern(args[0])
                    egraph.intern(args[1])
                if diseqs:
                    egraph.saturate_equalizer()
                polynomial_prover = NatPolynomialEqualityProver(self.elab)
                for t, neg_p in diseqs:
                    dh, da = self.elab.spine(t)
                    u, v = da[0], da[1]
                    if dh == _constant("eq_nat"):
                        eq_p = egraph.explain(_NAT, u, v) or polynomial_prover.prove_equal_mod_egraph(egraph, u, v)
                        if eq_p is not None:
                            return _apps(_constant("holdfast_nat_eq_contra"), goal, u, v, eq_p, neg_p)
                    elif dh in {_constant("eq_bool"), _constant("<==>")}:
                        if (eq_p := egraph.explain(_BOOL, u, v)) is not None:
                            pos_p = _apps(_constant("holdfast_eq_bool_of_eq"), u, v, eq_p)
                            return _apps(_constant("holdfast_bool_contra"), goal, t, pos_p, neg_p)
                    elif isinstance(dh.value, str) and dh.value.startswith("int_eq_"):
                        spec = _INT_SPECS.get(dh.value[len("int_eq_") :])
                        if spec is not None and (eq_p := egraph.explain(spec.const, u, v)) is not None:
                            return _apps(
                                _constant("holdfast_int_eq_contra"), goal, _term("nat", value=spec.tag), u, v, eq_p, neg_p,
                            )

        def build_goal_direct(expr: _Term, want_true: bool, depth: int = 0) -> _Term | None:
            if depth > 16:
                return None
            r = self.elab.resolve(expr)
            if want_true:
                if r == truth:
                    return _apps(_constant("Refl"), _BOOL, truth)
                if r in pos:
                    return pos[r]
                h, args = self.elab.spine(r)
                if h == _constant("&&") and len(args) == 2:
                    pa = build_goal_direct(args[0], True, depth + 1)
                    pb = build_goal_direct(args[1], True, depth + 1)
                    if pa is not None and pb is not None:
                        return _apps(_constant("holdfast_and_intro"), args[0], args[1], pa, pb)
                if h == _constant("||") and len(args) == 2:
                    if (pa := build_goal_direct(args[0], True, depth + 1)) is not None:
                        return _apps(_constant("holdfast_or_intro_l"), args[0], args[1], pa)
                    if (pb := build_goal_direct(args[1], True, depth + 1)) is not None:
                        return _apps(_constant("holdfast_or_intro_r"), args[0], args[1], pb)
                if h == _constant("!") and len(args) == 1 and (na := build_goal_direct(args[0], False, depth + 1)) is not None:
                    return _apps(_constant("holdfast_not_intro"), args[0], na)
                if h == _constant("==>") and len(args) == 2:
                    if (na := build_goal_direct(args[0], False, depth + 1)) is not None:
                        return _apps(_constant("holdfast_implies_of_false"), args[0], args[1], na)
                    if (pb := build_goal_direct(args[1], True, depth + 1)) is not None:
                        return _apps(_constant("holdfast_implies_of_true"), args[0], args[1], pb)
                if h in {_constant("eq_bool"), _constant("<==>")} and len(args) == 2:
                    a_r, b_r = self.elab.resolve(args[0]), self.elab.resolve(args[1])
                    if a_r in pos and b_r in pos:
                        eq_p = _apps(_constant("Trans"), _BOOL, a_r, truth, b_r, pos[a_r], _apps(_constant("Symm"), _BOOL, b_r, truth, pos[b_r]))
                        return _apps(_constant("holdfast_eq_bool_of_eq"), a_r, b_r, eq_p)
                    if a_r in neg and b_r in neg:
                        eq_p = _apps(_constant("Trans"), _BOOL, a_r, false_t, b_r, neg[a_r], _apps(_constant("Symm"), _BOOL, b_r, false_t, neg[b_r]))
                        return _apps(_constant("holdfast_eq_bool_of_eq"), a_r, b_r, eq_p)
                return None
            if r == false_t:
                return _apps(_constant("Refl"), _BOOL, false_t)
            if r in neg:
                return neg[r]
            h, args = self.elab.spine(r)
            if h == _constant("!") and len(args) == 1 and (pa := build_goal_direct(args[0], True, depth + 1)) is not None:
                z = self.elab.fresh(_BOOL)
                lam = _term("lam", _BOOL, _app(_constant("!"), z), value=cast("int", z.value))
                return _apps(
                    _constant("Trans"),
                    _BOOL,
                    r,
                    _app(_constant("!"), truth),
                    false_t,
                    _apps(_constant("Congr"), _BOOL, _BOOL, args[0], truth, lam, pa),
                    _apps(_constant("Refl"), _BOOL, false_t),
                )
            return None

        goal_eq = self.elab._extract_equality(goal)
        if goal_eq is not None and self.elab.whnf(goal_eq[0]) == _BOOL:
            gl = self.elab.resolve(goal_eq[1])
            gr = self.elab.resolve(goal_eq[2])
            if gr in {truth, false_t}:
                want_true = gr == truth
                if (direct := build_goal_direct(gl, want_true)) is not None:
                    return direct
                skeleton = self._parse_skeleton(gl, self.elab.resolve, self.elab.spine)
                return self._prove_tableau(goal, skeleton, want_true, raw_hyps)
            if gl in {truth, false_t}:
                want_true = gl == truth
                if (direct := build_goal_direct(gr, want_true)) is not None:
                    return _apps(_constant("Symm"), _BOOL, gr, gl, direct)
                flipped = _apps(_constant("Eq"), _BOOL, gr, gl)
                skeleton = self._parse_skeleton(gr, self.elab.resolve, self.elab.spine)
                if (tab := self._prove_tableau(flipped, skeleton, want_true, raw_hyps)) is not None:
                    return _apps(_constant("Symm"), _BOOL, gr, gl, tab)
                return None
            # Propositional equivalence between two bool expressions (e.g. De Morgan).
            eqb_expr = _apps(_constant("eq_bool"), gl, gr)
            eqb_goal = _apps(_constant("Eq"), _BOOL, eqb_expr, truth)
            skeleton = self._parse_skeleton(eqb_expr, self.elab.resolve, self.elab.spine)
            if (tab := self._prove_tableau(eqb_goal, skeleton, True, raw_hyps)) is not None:
                return _apps(_constant("holdfast_eq_bool_true"), gl, gr, tab)
            return None

        # Non-boolean goal: check if boolean hypotheses are unsatisfiable via bounded tableau.
        if raw_hyps:
            return self._prove_tableau(goal, None, None, raw_hyps)
        return None


class FiniteDomainCaseProver:
    """Stateless, proof-producing case splitter over Booleans and monomorphic nullary unions.

    Inspired by Rattle/AnTT's ``grind_qf``, this prover exhaustively splits a bounded
    set of finite-domain variables (requiring at least one nullary union so pure-Boolean
    goals remain on :class:`PropositionalPrechecker`) and discharges every leaf by
    conversion, contradiction, or HoldFast's existing bounded decision engines.
    """

    def __init__(self, elaborator: _Elaborator) -> None:
        self.elab = elaborator

    def _goal_supports_split(self, goal: _Term) -> bool:
        try:
            return self.elab._is_prop_type(goal) or self.elab.sort(goal) <= 0
        except HoldFastError:
            return False

    def _finite_domain(self, var_type: _Term) -> tuple[str, _UnionInfo | None, int] | None:
        resolved = self.elab.resolve(var_type)
        # Check union type constant BEFORE whnf so the nominal carrier is not unfolded.
        if resolved.kind == "const" and isinstance(resolved.value, str):
            uinfo = self.elab.unions_by_type.get(resolved.value)
            if uinfo is not None:
                if (
                    not uinfo.generic_vars
                    and uinfo.index_var is None
                    and 1 <= len(uinfo.constructors) <= MAX_FINITE_UNION_CTORS
                    and all(not ctor.fields for ctor in uinfo.constructors)
                ):
                    return ("union", uinfo, len(uinfo.constructors))
                return None
        if resolved == _BOOL or self.elab.whnf(resolved) == _BOOL:
            return ("bool", None, 2)
        return None

    @staticmethod
    def _union_suffix_inj(uinfo: _UnionInfo, from_idx: int, inner: _Term) -> _Term:
        acc = inner
        for j in range(from_idx - 1, -1, -1):
            acc = _term("inr", uinfo.constructors[j].payload_type, uinfo.suffix_types[j + 1], acc)
        return acc

    @classmethod
    def _union_ctor_inj(cls, uinfo: _UnionInfo, ctor_idx: int, payload: _Term) -> _Term:
        num_ctors = len(uinfo.constructors)
        base = (
            _term("inl", uinfo.constructors[ctor_idx].payload_type, uinfo.suffix_types[ctor_idx + 1], payload)
            if ctor_idx < num_ctors - 1
            else payload
        )
        return cls._union_suffix_inj(uinfo, ctor_idx, base)

    def _union_ctor_tag(self, uinfo: _UnionInfo, term: _Term) -> int | None:
        cur = self.elab._expand_union_ctor(self.elab.whnf(term))
        num_ctors = len(uinfo.constructors)
        if num_ctors == 1:
            return 0 if cur == _term("unit") or cur.kind == "unit" else None
        idx = 0
        while idx < num_ctors - 1:
            if cur.kind == "inl":
                return idx
            if cur.kind == "inr":
                cur = self.elab._expand_union_ctor(self.elab.whnf(cur.args[2]))
                idx += 1
                continue
            return None
        return num_ctors - 1 if cur == _term("unit") or cur.kind == "unit" else None

    def _build_union_match(
        self,
        uinfo: _UnionInfo,
        scrutinee: _Term,
        motive_fn: Callable[[_Term], _Term],
        leaf_bodies: Sequence[tuple[_Term, _Term]],
    ) -> _Term:
        """Build a pure Gallina ``sum_match``/``unit_match`` over a nullary union."""
        num_ctors = len(uinfo.constructors)
        u_type = _constant(uinfo.type_const)
        if num_ctors == 1:
            pvar, body = leaf_bodies[0]
            return _term("unit_match", _term("lam", u_type, motive_fn(pvar), value=pvar.value), scrutinee, body)

        sum_vars = [self.elab.fresh(uinfo.suffix_types[i]) for i in range(1, num_ctors - 1)]
        acc_var, acc_body = leaf_bodies[-1]
        for i in range(num_ctors - 2, -1, -1):
            pvar_i, body_i = leaf_bodies[i]
            left_lam = _term("lam", uinfo.constructors[i].payload_type, body_i, value=pvar_i.value)
            right_lam = _term("lam", uinfo.suffix_types[i + 1], acc_body, value=acc_var.value)
            if i == 0:
                cur_scrut = scrutinee
                cur_scrut_var = self.elab.fresh(u_type)
                cur_scrut_type = u_type
                motive_ret = motive_fn(cur_scrut_var)
            else:
                cur_scrut = sum_vars[i - 1]
                cur_scrut_var = cur_scrut
                cur_scrut_type = uinfo.suffix_types[i]
                motive_ret = motive_fn(self._union_suffix_inj(uinfo, i, cur_scrut_var))
            motive_lam = _term("lam", cur_scrut_type, motive_ret, value=cur_scrut_var.value)
            acc_body = _term("sum_match", motive_lam, cur_scrut, left_lam, right_lam)
            if i > 0:
                acc_var = sum_vars[i - 1]
        return acc_body

    def _union_eq_contra(self, goal: _Term, eq_type: _Term, lhs: _Term, rhs: _Term, eq_proof: _Term) -> _Term | None:
        resolved = self.elab.resolve(eq_type)
        if resolved.kind != "const" or not isinstance(resolved.value, str):
            return None
        uinfo = self.elab.unions_by_type.get(resolved.value)
        if (
            uinfo is None
            or uinfo.generic_vars
            or uinfo.index_var is not None
            or len(uinfo.constructors) < 2
            or not all(not ctor.fields for ctor in uinfo.constructors)
        ):
            return None
        tag_l = self._union_ctor_tag(uinfo, lhs)
        tag_r = self._union_ctor_tag(uinfo, rhs)
        if tag_l is None or tag_r is None or tag_l == tag_r:
            return None
        u_type = _constant(uinfo.type_const)
        x_var = self.elab.fresh(u_type)
        disc_leaves = [
            (self.elab.fresh(_UNIT), _term("bool", value=1 if idx == tag_l else 0))
            for idx in range(len(uinfo.constructors))
        ]
        disc_body = self._build_union_match(uinfo, x_var, lambda _t: _BOOL, disc_leaves)
        disc_lam = _term("lam", u_type, disc_body, value=x_var.value)
        congr = _apps(_constant("Congr"), u_type, _BOOL, lhs, rhs, disc_lam, eq_proof)
        return _apps(_constant("holdfast_false_elim"), goal, congr)

    def _specialize_facts(
        self,
        var_id: int,
        var_term: _Term,
        var_type: _Term,
        repl: _Term,
        eq_proof: _Term,
        cur_facts: tuple[_Binding, ...],
    ) -> tuple[_Binding, ...]:
        specialized: list[_Binding] = []
        for fact in cur_facts:
            if var_id not in self.elab.free(fact.type):
                specialized.append(fact)
                continue
            ext = self.elab._extract_equality(fact.type)
            if ext is None:
                continue
            eq_ty, lhs, rhs = ext
            if var_id in self.elab.free(eq_ty):
                continue
            saved = self.elab.snapshot_metas()
            if not self.elab._try_unify(self.elab.infer(eq_ty), _SORT):
                self.elab.restore_metas(saved)
                continue
            self.elab.restore_metas(saved)
            new_lhs = self.elab.substitute(lhs, var_id, repl)
            new_rhs = self.elab.substitute(rhs, var_id, repl)
            new_type = _apps(_constant("Eq"), eq_ty, new_lhs, new_rhs)
            proof = fact.term
            if var_id in self.elab.free(lhs):
                x_l = self.elab.fresh(var_type)
                lam_l = _term("lam", var_type, self.elab.substitute(lhs, var_id, x_l), value=x_l.value)
                c_l = _apps(_constant("Congr"), var_type, eq_ty, var_term, repl, lam_l, eq_proof)
                sym_l = _apps(_constant("Symm"), eq_ty, lhs, new_lhs, c_l)
                proof = _apps(_constant("Trans"), eq_ty, new_lhs, lhs, rhs, sym_l, proof)
            if var_id in self.elab.free(rhs):
                x_r = self.elab.fresh(var_type)
                lam_r = _term("lam", var_type, self.elab.substitute(rhs, var_id, x_r), value=x_r.value)
                c_r = _apps(_constant("Congr"), var_type, eq_ty, var_term, repl, lam_r, eq_proof)
                proof = _apps(_constant("Trans"), eq_ty, new_lhs, rhs, new_rhs, proof, c_r)
            specialized.append(_Binding(proof, new_type))
        return tuple(specialized)

    def _discharge_leaf(self, cur_goal: _Term, cur_facts: tuple[_Binding, ...]) -> _Term | None:
        truth = _term("bool", value=1)
        false_t = _term("bool", value=0)
        derived_facts: list[_Binding] = list(cur_facts)
        for fact in reversed(cur_facts):
            if fact.type == cur_goal:
                return fact.term
        for fact in reversed(cur_facts):
            ext = self.elab._extract_equality(fact.type)
            if ext is None:
                continue
            eq_ty, u, v = ext
            if self.elab.whnf(eq_ty) == _BOOL:
                uw = self.elab.whnf(u)
                vw = self.elab.whnf(v)
                if uw == false_t and vw == truth:
                    return _apps(_constant("holdfast_false_true_elim"), cur_goal, fact.term)
                if uw == truth and vw == false_t:
                    return _apps(_constant("holdfast_false_elim"), cur_goal, fact.term)
                # Extract reduced boolean equality predicates (eq_nat, eq_bool, int_eq_*) into Eq facts.
                bool_expr: _Term | None = None
                bool_proof: _Term | None = None
                if vw == truth:
                    bool_expr, bool_proof = uw, fact.term
                elif uw == truth:
                    bool_expr = vw
                    bool_proof = _apps(_constant("Symm"), _BOOL, u, v, fact.term)
                if bool_expr is not None and bool_proof is not None:
                    bh, ba = self.elab.spine(bool_expr)
                    if bh == _constant("eq_nat") and len(ba) == 2:
                        derived_facts.append(_Binding(
                            _apps(_constant("holdfast_nat_eq_of_eqb"), ba[0], ba[1], bool_proof),
                            _apps(_constant("Eq"), _NAT, ba[0], ba[1]),
                        ))
                    elif bh in {_constant("eq_bool"), _constant("<==>")} and len(ba) == 2:
                        derived_facts.append(_Binding(
                            _apps(_constant("holdfast_eq_bool_true"), ba[0], ba[1], bool_proof),
                            _apps(_constant("Eq"), _BOOL, ba[0], ba[1]),
                        ))
                    elif (
                        bh.kind == "const"
                        and isinstance(bh.value, str)
                        and bh.value.startswith("int_eq_")
                        and len(ba) == 2
                        and (spec := _INT_SPECS.get(bh.value[len("int_eq_") :])) is not None
                    ):
                        derived_facts.append(_Binding(
                            _apps(_constant("holdfast_int_eq_true"), _term("nat", value=spec.tag), ba[0], ba[1], bool_proof),
                            _apps(_constant("Eq"), spec.const, ba[0], ba[1]),
                        ))
            elif (contra := self._union_eq_contra(cur_goal, eq_ty, u, v, fact.term)) is not None:
                return contra

        all_facts = tuple(derived_facts)
        for fact in reversed(all_facts):
            if fact.type == cur_goal:
                return fact.term

        goal_eq = self.elab._extract_equality(cur_goal)
        if goal_eq is not None:
            g_ty, lhs, rhs = goal_eq
            lw = self.elab._expand_union_ctor(self.elab.whnf(lhs))
            rw = self.elab._expand_union_ctor(self.elab.whnf(rhs))
            if lw == rw:
                return _apps(_constant("Refl"), g_ty, lhs)
            saved = self.elab.snapshot_metas()
            if self.elab._try_unify(lhs, rhs) or self.elab._try_unify(lw, rw):
                return _apps(_constant("Refl"), g_ty, lhs)
            self.elab.restore_metas(saved)
            for fact in reversed(all_facts):
                f_ext = self.elab._extract_equality(fact.type)
                if f_ext is None:
                    continue
                f_ty, f_l, f_r = f_ext
                saved = self.elab.snapshot_metas()
                if self.elab._try_unify(f_ty, g_ty) and self.elab._try_unify(f_l, lhs) and self.elab._try_unify(f_r, rhs):
                    return fact.term
                self.elab.restore_metas(saved)
                saved = self.elab.snapshot_metas()
                if self.elab._try_unify(f_ty, g_ty) and self.elab._try_unify(f_r, lhs) and self.elab._try_unify(f_l, rhs):
                    return _apps(_constant("Symm"), g_ty, f_l, f_r, fact.term)
                self.elab.restore_metas(saved)

        for fact in reversed(all_facts):
            saved = self.elab.snapshot_metas()
            if self.elab._try_unify(fact.type, cur_goal):
                return fact.term
            self.elab.restore_metas(saved)

        for prover_call in (
            lambda: PropositionalPrechecker(self.elab).prove(cur_goal, all_facts),
            lambda: NatDifferenceLogicProver(self.elab).prove(cur_goal, {}, all_facts, 64),
            lambda: FixedWidthIntOrderProver(self.elab).prove(cur_goal, {}, all_facts),
            lambda: NatAffineProver(self.elab).prove(cur_goal, all_facts),
        ):
            saved = self.elab.snapshot_metas()
            try:
                witness = prover_call()
            except (HoldFastError, NatAffineSearchLimitError):
                self.elab.restore_metas(saved)
                continue
            if witness is not None:
                return witness
            self.elab.restore_metas(saved)
        return None

    def _candidate_vars(
        self, goal: _Term, facts: tuple[_Binding, ...],
    ) -> list[tuple[int, _Term, _Term, str, _UnionInfo | None, int]]:
        goal_vars = self.elab.free(goal)
        seen: set[int] = set(goal_vars)
        ordered: list[int] = sorted(goal_vars)
        # Include finite variables from equality hypotheses mentioning goal vars (or chained equalities).
        changed = True
        while changed:
            changed = False
            for fact in facts:
                ext = self.elab._extract_equality(fact.type)
                if ext is None:
                    continue
                fvars = self.elab.free(fact.type)
                if fvars & seen:
                    for vid in sorted(fvars):
                        if vid not in seen:
                            seen.add(vid)
                            ordered.append(vid)
                            changed = True
        candidates: list[tuple[int, _Term, _Term, str, _UnionInfo | None, int]] = []
        for vid in ordered:
            vtype = self.elab.types.get(vid)
            if vtype is None:
                continue
            dom = self._finite_domain(vtype)
            if dom is None:
                continue
            kind, uinfo, card = dom
            candidates.append((vid, _term("var", value=vid), vtype, kind, uinfo, card))
        return candidates

    def _solve(
        self,
        candidates: Sequence[tuple[int, _Term, _Term, str, _UnionInfo | None, int]],
        idx: int,
        cur_goal: _Term,
        cur_facts: tuple[_Binding, ...],
    ) -> _Term | None:
        if (leaf := self._discharge_leaf(cur_goal, cur_facts)) is not None:
            return leaf
        if idx >= len(candidates):
            return None

        vid, vterm, _vtype, kind, uinfo, _card = candidates[idx]
        if kind == "bool":
            b_var = self.elab.fresh(_BOOL)
            truth = _term("bool", value=1)
            false_t = _term("bool", value=0)
            eq_t = _apps(_constant("Eq"), _BOOL, vterm, truth)
            eq_f = _apps(_constant("Eq"), _BOOL, vterm, false_t)
            h_t = self.elab.fresh(eq_t)
            h_f = self.elab.fresh(eq_f)
            h_t_id = cast("int", h_t.value)
            h_f_id = cast("int", h_f.value)

            true_proof = self._solve(
                candidates,
                idx + 1,
                self.elab.substitute(cur_goal, vid, truth),
                self._specialize_facts(vid, vterm, _BOOL, truth, h_t, cur_facts),
            )
            if true_proof is None:
                return None
            false_proof = self._solve(
                candidates,
                idx + 1,
                self.elab.substitute(cur_goal, vid, false_t),
                self._specialize_facts(vid, vterm, _BOOL, false_t, h_f, cur_facts),
            )
            if false_proof is None:
                return None

            goal_b = self.elab.substitute(cur_goal, vid, b_var)
            if h_t_id not in self.elab.free(true_proof) and h_f_id not in self.elab.free(false_proof):
                motive_lam = _term("lam", _BOOL, goal_b, value=b_var.value)
                return _term("bool_match", motive_lam, vterm, true_proof, false_proof)
            eq_b = _apps(_constant("Eq"), _BOOL, vterm, b_var)
            motive_lam = _term("lam", _BOOL, self.elab.pi(eq_b, goal_b), value=b_var.value)
            true_lambda = _term("lam", eq_t, true_proof, value=h_t_id)
            false_lambda = _term("lam", eq_f, false_proof, value=h_f_id)
            match_t = _term("bool_match", motive_lam, vterm, true_lambda, false_lambda)
            return _app(match_t, _apps(_constant("Refl"), _BOOL, vterm))

        if uinfo is None:
            return None
        u_type = _constant(uinfo.type_const)
        branch_proofs: list[_Term] = []
        branch_eq_vars: list[_Term] = []
        branch_eq_types: list[_Term] = []
        branch_repls: list[_Term] = []
        for ctor_idx in range(len(uinfo.constructors)):
            repl = self._union_ctor_inj(uinfo, ctor_idx, _term("unit"))
            eq_ty_c = _apps(_constant("Eq"), u_type, vterm, repl)
            h_c = self.elab.fresh(eq_ty_c)
            proof_c = self._solve(
                candidates,
                idx + 1,
                self.elab.substitute(cur_goal, vid, repl),
                self._specialize_facts(vid, vterm, u_type, repl, h_c, cur_facts),
            )
            if proof_c is None:
                return None
            branch_proofs.append(proof_c)
            branch_eq_vars.append(h_c)
            branch_eq_types.append(eq_ty_c)
            branch_repls.append(repl)

        needs_convoy = any(
            cast("int", h_c.value) in self.elab.free(p_c)
            for h_c, p_c in zip(branch_eq_vars, branch_proofs, strict=True)
        )

        def motive_fn(expr_val: _Term) -> _Term:
            goal_val = self.elab.substitute(cur_goal, vid, expr_val)
            if needs_convoy:
                return self.elab.pi(_apps(_constant("Eq"), u_type, vterm, expr_val), goal_val)
            return goal_val

        leaf_bodies: list[tuple[_Term, _Term]] = []
        for ctor_idx, (p_c, h_c, eq_ty_c) in enumerate(
            zip(branch_proofs, branch_eq_vars, branch_eq_types, strict=True)
        ):
            pvar = self.elab.fresh(_UNIT)
            inner = (
                _term("lam", eq_ty_c, p_c, value=h_c.value)
                if needs_convoy
                else p_c
            )
            if len(uinfo.constructors) == 1:
                leaf_bodies.append((pvar, inner))
            else:
                unit_motive = _term(
                    "lam", _UNIT, motive_fn(self._union_ctor_inj(uinfo, ctor_idx, pvar)), value=pvar.value,
                )
                leaf_bodies.append((pvar, _term("unit_match", unit_motive, pvar, inner)))

        match_t = self._build_union_match(uinfo, vterm, motive_fn, leaf_bodies)
        if needs_convoy:
            return _app(match_t, _apps(_constant("Refl"), u_type, vterm))
        return match_t

    def prove(self, goal: _Term, facts: tuple[_Binding, ...]) -> _Term | None:
        """Prove ``goal`` by exhaustive bounded case splitting over nullary unions and Booleans."""
        if not self._goal_supports_split(goal):
            return None
        candidates = self._candidate_vars(goal, facts)
        if not candidates or len(candidates) > MAX_FINITE_CASE_VARS:
            return None
        if not any(kind == "union" for _, _, _, kind, _, _ in candidates):
            return None
        total = 1
        for _, _, _, _, _, card in candidates:
            total *= card
            if total > MAX_FINITE_CASE_COMBINATIONS:
                return None
        return self._solve(candidates, 0, goal, facts)
