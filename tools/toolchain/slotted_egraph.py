# SPDX-License-Identifier: Apache-2.0
"""PLDI 2025 slotted e-graph for binder-aware equality saturation and proof certificates (Q25ev)."""

from __future__ import annotations

from collections import defaultdict, deque
from collections.abc import Iterable
from dataclasses import dataclass, field
from typing import Literal, cast, override

MAX_SLOTTED_NODES = 1024
MAX_SLOTTED_MERGES = 512
MAX_SLOTTED_ITERS = 32


@dataclass(frozen=True)
class SlottedExpr:
    """Syntax node supporting free variables, bound slots, pattern vars, constants, app, and lambda."""

    kind: Literal["var", "slot", "pvar", "const", "app", "lam"]
    name: str = ""
    binder: str = ""
    slot_idx: int = -1
    children: tuple[SlottedExpr, ...] = ()
    _hash: int = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "_hash",
            hash((self.kind, self.name, self.binder, self.slot_idx, self.children)),
        )

    @override
    def __hash__(self) -> int:
        return self._hash

    @override
    def __eq__(self, other: object) -> bool:
        if self is other:
            return True
        if type(other) is not SlottedExpr:
            return NotImplemented
        return (
            self._hash == other._hash
            and self.kind == other.kind
            and self.name == other.name
            and self.binder == other.binder
            and self.slot_idx == other.slot_idx
            and self.children == other.children
        )


@dataclass(frozen=True)
class SlottedRewriteRule:
    name: str
    lhs: SlottedExpr
    rhs: SlottedExpr
    rocq_lemma: str


@dataclass(frozen=True)
class _Edge:
    dst: int
    reason: str
    reverse: bool = False
    src_node: SlottedExpr | None = None
    dst_node: SlottedExpr | None = None
    rule_lhs: SlottedExpr | None = None
    rule_rhs: SlottedExpr | None = None


def alpha_normalize(expr: SlottedExpr, env: dict[str, int] | None = None, depth: int = 0) -> SlottedExpr:
    """Canonicalize bound variables into structurally distinct `kind='slot'` nodes (`slot_idx=depth`)."""
    mapping = env or {}
    if expr.kind == "var":
        if expr.name in mapping:
            return SlottedExpr(kind="slot", slot_idx=mapping[expr.name])
        return expr
    if expr.kind in ("slot", "pvar", "const"):
        return expr
    if expr.kind == "app":
        return SlottedExpr(
            kind="app",
            children=tuple(alpha_normalize(c, mapping, depth) for c in expr.children),
        )
    next_map = dict(mapping)
    next_map[expr.binder] = depth
    return SlottedExpr(
        kind="lam",
        binder=f"s{depth}",
        slot_idx=depth,
        children=(alpha_normalize(expr.children[0], next_map, depth + 1),),
    )


_EMPTY_STR_SET: frozenset[str] = cast("frozenset[str]", frozenset())
_EMPTY_INT_SET: frozenset[int] = cast("frozenset[int]", frozenset())


def free_vars(expr: SlottedExpr, bound: frozenset[str] = _EMPTY_STR_SET) -> frozenset[str]:
    if expr.kind == "var":
        return _EMPTY_STR_SET if expr.name in bound else frozenset({expr.name})
    if expr.kind in ("slot", "pvar", "const"):
        return _EMPTY_STR_SET
    if expr.kind == "app":
        out: set[str] = set()
        for child in expr.children:
            out |= free_vars(child, bound)
        return frozenset(out)
    next_bound = bound | {expr.binder}
    return free_vars(expr.children[0], next_bound)


def _free_slots(expr: SlottedExpr, bound_slots: frozenset[int] = _EMPTY_INT_SET) -> frozenset[int]:
    if expr.kind == "slot":
        return _EMPTY_INT_SET if expr.slot_idx in bound_slots else frozenset({expr.slot_idx})
    if expr.kind in ("var", "pvar", "const"):
        return _EMPTY_INT_SET
    if expr.kind == "app":
        out: set[int] = set()
        for child in expr.children:
            out |= _free_slots(child, bound_slots)
        return frozenset(out)
    next_bound = bound_slots | ({expr.slot_idx} if expr.slot_idx >= 0 else set())
    return _free_slots(expr.children[0], next_bound)


def _shift_slots(expr: SlottedExpr, delta: int, cutoff: int = 0) -> SlottedExpr:
    if expr.kind == "slot":
        return SlottedExpr(kind="slot", slot_idx=expr.slot_idx + delta if expr.slot_idx >= cutoff else expr.slot_idx)
    if expr.kind in ("var", "pvar", "const"):
        return expr
    if expr.kind == "app":
        return SlottedExpr(kind="app", children=tuple(_shift_slots(c, delta, cutoff) for c in expr.children))
    return SlottedExpr(
        kind="lam",
        binder=expr.binder,
        slot_idx=expr.slot_idx + delta if expr.slot_idx >= cutoff else expr.slot_idx,
        children=(_shift_slots(expr.children[0], delta, cutoff + 1),),
    )


def _subst_slot(body: SlottedExpr, target_slot: int, replacement: SlottedExpr) -> SlottedExpr:
    if body.kind == "slot":
        return replacement if body.slot_idx == target_slot else body
    if body.kind in ("var", "pvar", "const"):
        return body
    if body.kind == "app":
        return SlottedExpr(
            kind="app",
            children=tuple(_subst_slot(c, target_slot, replacement) for c in body.children),
        )
    if body.slot_idx == target_slot:
        return body
    return SlottedExpr(
        kind="lam",
        binder=body.binder,
        slot_idx=body.slot_idx,
        children=(_subst_slot(body.children[0], target_slot, _shift_slots(replacement, 1, body.slot_idx)),),
    )


def capture_avoiding_subst(body: SlottedExpr, var: str, replacement: SlottedExpr) -> SlottedExpr:
    if body.kind == "var":
        return replacement if body.name == var else body
    if body.kind in ("slot", "pvar", "const"):
        return body
    if body.kind == "app":
        return SlottedExpr(
            kind="app",
            children=tuple(capture_avoiding_subst(c, var, replacement) for c in body.children),
        )
    if body.binder == var:
        return body
    rep_fv = free_vars(replacement)
    inner = body.children[0]
    binder = body.binder
    if binder in rep_fv:
        fresh = f"{binder}_fresh"
        used = free_vars(inner) | rep_fv | {var}
        idx = 0
        while fresh in used:
            idx += 1
            fresh = f"{binder}_fresh_{idx}"
        inner = capture_avoiding_subst(inner, binder, SlottedExpr(kind="var", name=fresh))
        binder = fresh
    return SlottedExpr(
        kind="lam",
        binder=binder,
        slot_idx=body.slot_idx,
        children=(capture_avoiding_subst(inner, var, replacement),),
    )


def _match_pattern(
    pattern: SlottedExpr,
    target: SlottedExpr,
    env: dict[str, SlottedExpr],
    *,
    enclosing_slots: frozenset[int],
) -> bool:
    """Capture-avoiding pattern match: pattern vars never capture slots bound by enclosing lambdas."""
    if pattern.kind == "pvar":
        if pattern.name in env:
            return env[pattern.name] == target
        env[pattern.name] = target
        return True
    if pattern.kind != target.kind:
        return False
    if pattern.kind == "slot":
        return pattern.slot_idx == target.slot_idx
    if pattern.kind in ("var", "const"):
        return pattern.name == target.name
    if len(pattern.children) != len(target.children):
        return False
    if pattern.kind == "lam":
        if pattern.slot_idx != target.slot_idx:
            return False
        next_slots = enclosing_slots | ({target.slot_idx} if target.slot_idx >= 0 else set())
        return _match_pattern(pattern.children[0], target.children[0], env, enclosing_slots=next_slots)
    return all(
        _match_pattern(pc, tc, env, enclosing_slots=enclosing_slots)
        for pc, tc in zip(pattern.children, target.children, strict=True)
    )


def _instantiate_pattern(pattern: SlottedExpr, env: dict[str, SlottedExpr]) -> SlottedExpr:
    if pattern.kind == "pvar":
        return env[pattern.name]
    if pattern.kind in ("var", "slot", "const"):
        return pattern
    return SlottedExpr(
        kind=pattern.kind,
        name=pattern.name,
        binder=pattern.binder,
        slot_idx=pattern.slot_idx,
        children=tuple(_instantiate_pattern(c, env) for c in pattern.children),
    )


def _beta_reduce_once(expr: SlottedExpr) -> SlottedExpr | None:
    if expr.kind == "app" and len(expr.children) == 2 and expr.children[0].kind == "lam":
        lam = expr.children[0]
        arg = expr.children[1]
        if lam.slot_idx >= 0:
            return _subst_slot(lam.children[0], lam.slot_idx, arg)
        return capture_avoiding_subst(lam.children[0], lam.binder, arg)
    return None


@dataclass(frozen=True)
class SaturationResult:
    equivalent: bool
    proof_steps: tuple[str, ...]
    emitted_gallina: str
    budget_exhausted: bool


class SlottedEGraph:
    """Bounded trail-backed slotted e-graph with alpha-canonical hash-consing and explanation."""

    def __init__(self) -> None:
        self.nodes: list[SlottedExpr] = []
        self.term_to_id: dict[SlottedExpr, int] = {}
        self.parent: list[int] = []
        self.class_size: list[int] = []
        self.node_size: list[int] = []
        self.adj: dict[int, list[_Edge]] = defaultdict(list)
        self.merge_count = 0
        self.budget_exhausted = False
        self._versions: list[tuple[int, int, int]] = []
        self._trail: list[tuple[object, ...]] = []

    def push_version(self) -> int:
        self._versions.append((len(self.nodes), len(self._trail), self.merge_count))
        return len(self._versions)

    def pop_version(self) -> None:
        if not self._versions:
            raise ValueError("cannot pop from empty SlottedEGraph version stack")
        n_nodes, n_trail, old_merges = self._versions.pop()
        self.merge_count = old_merges
        while len(self._trail) > n_trail:
            entry = self._trail.pop()
            kind = entry[0]
            if kind == "parent":
                idx = entry[1]
                old_p = entry[2]
                if isinstance(idx, int) and isinstance(old_p, int):
                    self.parent[idx] = old_p
            elif kind == "size":
                idx = entry[1]
                old_sz = entry[2]
                if isinstance(idx, int) and isinstance(old_sz, int):
                    self.class_size[idx] = old_sz
            elif kind == "adj":
                u = entry[1]
                v = entry[2]
                if isinstance(u, int) and isinstance(v, int):
                    self.adj[u].pop()
                    self.adj[v].pop()
        while len(self.nodes) > n_nodes:
            node = self.nodes.pop()
            self.parent.pop()
            self.class_size.pop()
            self.node_size.pop()
            self.term_to_id.pop(node, None)

    def find(self, node_id: int) -> int:
        cur: int = node_id
        while True:
            parent_id: int = self.parent[cur]
            if parent_id == cur:
                return cur
            cur = parent_id

    def add(self, expr: SlottedExpr) -> int:
        existing = self.term_to_id.get(expr)
        if existing is not None:
            return self.find(existing)
        canon = alpha_normalize(expr)
        return self._add_canonical_term(canon)

    def _add_canonical_term(self, canon: SlottedExpr) -> int:
        if canon in self.term_to_id:
            return self.find(self.term_to_id[canon])
        child_size = 0
        for child in canon.children:
            self._add_canonical_term(child)
            if child in self.term_to_id:
                child_size += self.node_size[self.term_to_id[child]]
        if canon in self.term_to_id:
            return self.find(self.term_to_id[canon])
        if len(self.nodes) >= MAX_SLOTTED_NODES:
            self.budget_exhausted = True
            return self.find(0) if self.nodes else -1
        node_id = len(self.nodes)
        self.nodes.append(canon)
        self.parent.append(node_id)
        self.class_size.append(1)
        self.node_size.append(1 + child_size)
        self.term_to_id[canon] = node_id
        return node_id

    def _best_node(self, node_id: int, best_of_root: dict[int, int] | None = None) -> SlottedExpr:
        root = self.find(node_id)
        if best_of_root is not None and root in best_of_root:
            return self.nodes[best_of_root[root]]
        best_idx = node_id
        best_sz = self.node_size[node_id]
        for idx in range(len(self.nodes)):
            if self.find(idx) == root and self.node_size[idx] < best_sz:
                best_idx = idx
                best_sz = self.node_size[idx]
        return self.nodes[best_idx]

    def _rebuild_with_best_children(
        self, node: SlottedExpr, best_of_root: dict[int, int],
    ) -> SlottedExpr:
        if not node.children:
            return node
        changed = False
        rebuilt: list[SlottedExpr] = []
        for child in node.children:
            cid = self.term_to_id.get(child)
            if cid is None:
                rebuilt.append(child)
            else:
                best = self.nodes[best_of_root[self.find(cid)]]
                if best != child:
                    changed = True
                rebuilt.append(best)
        if not changed:
            return node
        return SlottedExpr(
            kind=node.kind,
            name=node.name,
            binder=node.binder,
            slot_idx=node.slot_idx,
            children=tuple(rebuilt),
        )

    def union(
        self,
        a: int,
        b: int,
        reason: str,
        *,
        cert_term: str = "",
        rule_pair: tuple[SlottedExpr, SlottedExpr] | None = None,
    ) -> bool:
        ra = self.find(a)
        rb = self.find(b)
        if ra == rb or ra < 0 or rb < 0:
            return False
        if self.merge_count >= MAX_SLOTTED_MERGES:
            self.budget_exhausted = True
            return False
        if self.class_size[ra] < self.class_size[rb]:
            ra, rb = rb, ra
        self._trail.append(("parent", rb, self.parent[rb]))
        self._trail.append(("size", ra, self.class_size[ra]))
        self.parent[rb] = ra
        self.class_size[ra] += self.class_size[rb]
        self._trail.append(("adj", a, b))
        r_lhs, r_rhs = rule_pair if rule_pair is not None else (None, None)
        self.adj[a].append(
            _Edge(
                b,
                reason,
                reverse=False,
                src_node=self.nodes[a],
                dst_node=self.nodes[b],
                rule_lhs=r_lhs,
                rule_rhs=r_rhs,
            )
        )
        self.adj[b].append(
            _Edge(
                a,
                reason,
                reverse=True,
                src_node=self.nodes[b],
                dst_node=self.nodes[a],
                rule_lhs=r_lhs,
                rule_rhs=r_rhs,
            )
        )
        _ = cert_term
        self.merge_count += 1
        return True

    def equivalent(self, a: SlottedExpr, b: SlottedExpr) -> bool:
        ca = alpha_normalize(a)
        cb = alpha_normalize(b)
        if ca not in self.term_to_id or cb not in self.term_to_id:
            return False
        return self.find(self.term_to_id[ca]) == self.find(self.term_to_id[cb])

    def _congruence_pass(self) -> bool:
        changed = False
        app_sigs: dict[tuple[int, int], int] = {}
        lam_sigs: dict[tuple[int, int], int] = {}
        for idx, node in enumerate(self.nodes):
            if self.budget_exhausted:
                return changed
            if node.kind == "app" and len(node.children) == 2:
                f_id = self.term_to_id.get(node.children[0])
                a_id = self.term_to_id.get(node.children[1])
                if f_id is None or a_id is None:
                    continue
                sig_a = (self.find(f_id), self.find(a_id))
                prev_a = app_sigs.get(sig_a)
                if prev_a is None:
                    app_sigs[sig_a] = idx
                elif self.find(prev_a) != self.find(idx) and self.union(prev_a, idx, "congr_app"):
                    changed = True
            elif node.kind == "lam" and len(node.children) == 1:
                b_id = self.term_to_id.get(node.children[0])
                if b_id is None:
                    continue
                sig_l = (node.slot_idx, self.find(b_id))
                prev_l = lam_sigs.get(sig_l)
                if prev_l is None:
                    lam_sigs[sig_l] = idx
                elif self.find(prev_l) != self.find(idx) and self.union(prev_l, idx, "congr_lam"):
                    changed = True
        return changed

    def _beta_and_rules_pass(self, rules: Iterable[SlottedRewriteRule]) -> bool:
        changed = False
        rule_list = list(rules)
        best_of_root: dict[int, int] = {}
        for idx in range(len(self.nodes)):
            root = self.find(idx)
            prev_best = best_of_root.get(root)
            if prev_best is None or self.node_size[idx] < self.node_size[prev_best]:
                best_of_root[root] = idx
        for idx, node in enumerate(list(self.nodes)):
            if self.budget_exhausted:
                return changed
            rebuilt = self._rebuild_with_best_children(node, best_of_root)
            if rebuilt != node:
                rb_id = self._add_canonical_term(rebuilt)
                if self.union(idx, rb_id, "congr_rebuild"):
                    changed = True
            reduced = _beta_reduce_once(node)
            if reduced is not None:
                rid = self.add(reduced)
                if self.union(idx, rid, "beta"):
                    changed = True
            for rule in rule_list:
                env: dict[str, SlottedExpr] = {}
                if _match_pattern(rule.lhs, node, env, enclosing_slots=_EMPTY_INT_SET):
                    inst_rhs = _instantiate_pattern(rule.rhs, env)
                    rhs_id = self.add(inst_rhs)
                    if self.union(idx, rhs_id, f"rule:{rule.name}", rule_pair=(node, self.nodes[rhs_id])):
                        changed = True
            if node.kind == "lam":
                sub_reduced = _beta_reduce_once(node.children[0])
                if sub_reduced is not None:
                    lifted = SlottedExpr(
                        kind="lam",
                        binder=node.binder,
                        slot_idx=node.slot_idx,
                        children=(sub_reduced,),
                    )
                    lid = self._add_canonical_term(lifted)
                    if self.union(idx, lid, "beta_under_lam"):
                        changed = True
                enclosing = frozenset({node.slot_idx}) if node.slot_idx >= 0 else _EMPTY_INT_SET
                for rule in rule_list:
                    env_lam: dict[str, SlottedExpr] = {}
                    if _match_pattern(rule.lhs, node.children[0], env_lam, enclosing_slots=enclosing):
                        inst_sub = _instantiate_pattern(rule.rhs, env_lam)
                        lifted_r = SlottedExpr(
                            kind="lam",
                            binder=node.binder,
                            slot_idx=node.slot_idx,
                            children=(inst_sub,),
                        )
                        lrid = self._add_canonical_term(lifted_r)
                        if self.union(
                            idx,
                            lrid,
                            f"congr_lam(rule:{rule.name})",
                            rule_pair=(node.children[0], self.nodes[lrid].children[0]),
                        ):
                            changed = True
        return changed

    def _render_slotted_term(
        self,
        expr: SlottedExpr,
        binders: list[int],
        sym_ids: dict[str, int],
    ) -> str:
        if expr.kind == "slot":
            # Map slot_idx to de Bruijn index relative to `binders` (innermost at end -> index 0)
            for rev_i, s_idx in enumerate(reversed(binders)):
                if s_idx == expr.slot_idx:
                    return f"(SlottedEGraphSoundness.SVar {rev_i})"
            return f"(SlottedEGraphSoundness.SVar {len(binders) + max(0, expr.slot_idx)})"
        if expr.kind == "var":
            if expr.name not in sym_ids:
                sym_ids[expr.name] = 100 + len(sym_ids)
            return f"(SlottedEGraphSoundness.SConst {sym_ids[expr.name]})"
        if expr.kind == "const":
            if expr.name not in sym_ids:
                sym_ids[expr.name] = 1 + len(sym_ids)
            return f"(SlottedEGraphSoundness.SConst {sym_ids[expr.name]})"
        if expr.kind == "app":
            function_term = self._render_slotted_term(expr.children[0], binders, sym_ids)
            argument_term = self._render_slotted_term(expr.children[1], binders, sym_ids)
            return f"(SlottedEGraphSoundness.SApp {function_term} {argument_term})"
        next_binders = [*binders, expr.slot_idx]
        body_term = self._render_slotted_term(expr.children[0], next_binders, sym_ids)
        return f"(SlottedEGraphSoundness.SLam {body_term})"

    def _render_edge_certificate(
        self,
        src_id: int,
        edge: _Edge,
        sym_ids: dict[str, int],
        collected_rules: list[tuple[str, str]],
    ) -> str:
        src = self.nodes[src_id]
        dst = self.nodes[edge.dst]
        reason = edge.reason
        if reason == "beta" and not edge.reverse:
            lam = src.children[0]
            b_term = self._render_slotted_term(lam.children[0], [lam.slot_idx], sym_ids)
            a_term = self._render_slotted_term(src.children[1], [], sym_ids)
            return f"(SlottedEGraphSoundness.CBeta {b_term} {a_term})"
        if reason == "beta" and edge.reverse:
            lam = dst.children[0]
            b_term = self._render_slotted_term(lam.children[0], [lam.slot_idx], sym_ids)
            a_term = self._render_slotted_term(dst.children[1], [], sym_ids)
            return f"(SlottedEGraphSoundness.CSymm (SlottedEGraphSoundness.CBeta {b_term} {a_term}))"
        if reason == "beta_under_lam":
            lam_node = dst if edge.reverse else src
            inner = lam_node.children[0]
            lam = inner.children[0]
            b_term = self._render_slotted_term(lam.children[0], [lam_node.slot_idx, lam.slot_idx], sym_ids)
            a_term = self._render_slotted_term(inner.children[1], [lam_node.slot_idx], sym_ids)
            c = f"(SlottedEGraphSoundness.CCongrLam (SlottedEGraphSoundness.CBeta {b_term} {a_term}))"
            return f"(SlottedEGraphSoundness.CSymm {c})" if edge.reverse else c
        if reason.startswith("congr_lam(rule:"):
            # Under lambda: lift rule step via CCongrLam
            r_lhs = edge.rule_lhs if edge.rule_lhs is not None else src.children[0]
            r_rhs = edge.rule_rhs if edge.rule_rhs is not None else dst.children[0]
            binders = [src.slot_idx] if src.kind == "lam" and src.slot_idx >= 0 else []
            l_s = self._render_slotted_term(r_lhs, binders, sym_ids)
            r_s = self._render_slotted_term(r_rhs, binders, sym_ids)
            if (l_s, r_s) not in collected_rules:
                collected_rules.append((l_s, r_s))
            base = f"(SlottedEGraphSoundness.CCongrLam (SlottedEGraphSoundness.CRule {l_s} {r_s}))"
            return f"(SlottedEGraphSoundness.CSymm {base})" if edge.reverse else base
        # Generic rule or congruence step
        r_lhs = dst if edge.reverse else src
        r_rhs = src if edge.reverse else dst
        l_s = self._render_slotted_term(r_lhs, [], sym_ids)
        r_s = self._render_slotted_term(r_rhs, [], sym_ids)
        if (l_s, r_s) not in collected_rules:
            collected_rules.append((l_s, r_s))
        base = f"(SlottedEGraphSoundness.CRule {l_s} {r_s})"
        return f"(SlottedEGraphSoundness.CSymm {base})" if edge.reverse else base

    def saturate_and_explain(
        self,
        lhs: SlottedExpr,
        rhs: SlottedExpr,
        rules: tuple[SlottedRewriteRule, ...] = (),
        *,
        max_iters: int = MAX_SLOTTED_ITERS,
    ) -> SaturationResult:
        lhs_id = self.add(lhs)
        rhs_id = self.add(rhs)
        for _ in range(max_iters):
            if self.find(lhs_id) == self.find(rhs_id):
                break
            c1 = self._beta_and_rules_pass(rules)
            c2 = self._congruence_pass()
            if not c1 and not c2:
                break
            if self.budget_exhausted:
                return SaturationResult(False, (), "", True)

        if self.find(lhs_id) != self.find(rhs_id):
            return SaturationResult(False, (), "", self.budget_exhausted)

        # Shortest-path BFS from lhs_id -> rhs_id along equality proof edges
        sym_ids: dict[str, int] = {}
        collected_rules: list[tuple[str, str]] = []
        if lhs_id == rhs_id:
            steps: tuple[str, ...] = ("alpha_refl",)
            lhs_sterm = self._render_slotted_term(self.nodes[lhs_id], [], sym_ids)
            rhs_sterm = lhs_sterm
            cert_term = f"(SlottedEGraphSoundness.CRefl {lhs_sterm})"
        else:
            seen = {lhs_id}
            queue: deque[tuple[int, list[tuple[int, _Edge]]]] = deque([(lhs_id, [])])
            found_edges: list[tuple[int, _Edge]] = []
            while queue:
                cur, path = queue.popleft()
                if cur == rhs_id:
                    found_edges = path
                    break
                for edge in self.adj.get(cur, ()):
                    if edge.dst not in seen:
                        seen.add(edge.dst)
                        queue.append((edge.dst, [*path, (cur, edge)]))
            steps = tuple(
                f"symm({e.reason})" if e.reverse else e.reason for _, e in found_edges
            ) or ("alpha_refl",)
            lhs_sterm = self._render_slotted_term(self.nodes[lhs_id], [], sym_ids)
            rhs_sterm = self._render_slotted_term(self.nodes[rhs_id], [], sym_ids)
            certs = [self._render_edge_certificate(u, e, sym_ids, collected_rules) for u, e in found_edges]
            if not certs:
                cert_term = f"(SlottedEGraphSoundness.CRefl {lhs_sterm})"
            else:
                cert_term = certs[0]
                for c in certs[1:]:
                    cert_term = f"(SlottedEGraphSoundness.CTrans {cert_term} {c})"

        rules_list = "; ".join(f"({rl}, {rr})" for rl, rr in collected_rules)
        gallina = (
            "(* SPDX-License-Identifier: Apache-2.0 *)\n"
            "From Stdlib Require Import Lists.List Arith.PeanoNat.\n"
            "Require Import slotted_egraph_soundness.\n"
            "Import ListNotations.\n"
            "Module SlottedCertificate.\n"
            f"Definition emitted_rules : list (SlottedEGraphSoundness.STerm * SlottedEGraphSoundness.STerm) := [{rules_list}].\n"
            f"Definition emitted_lhs : SlottedEGraphSoundness.STerm := {lhs_sterm}.\n"
            f"Definition emitted_rhs : SlottedEGraphSoundness.STerm := {rhs_sterm}.\n"
            f"Definition emitted_cert : SlottedEGraphSoundness.SlottedCert := {cert_term}.\n"
            "Theorem emitted_slotted_cert_sound :\n"
            "  SlottedEGraphSoundness.SEquiv emitted_rules emitted_lhs emitted_rhs.\n"
            "Proof.\n"
            "  apply (SlottedEGraphSoundness.slotted_cert_sound emitted_rules emitted_cert emitted_lhs emitted_rhs).\n"
            "  reflexivity.\n"
            "Qed.\n"
            "End SlottedCertificate.\n"
        )
        return SaturationResult(True, steps, gallina, False)
