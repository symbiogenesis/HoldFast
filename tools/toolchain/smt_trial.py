# SPDX-License-Identifier: Apache-2.0
"""Q25fe clean-room reflective SMT certificate trial and offline replay driver.

Freezes representative quantifier-free obligations from committed HoldFast
sources, synthesizes untrusted certificates (Farkas LIA, EUF congruence, and
LRAT-style RUP clausal refutations), binds each obligation in a schema-1 JSON
record, and replays all discharged theorems offline with search disabled under
Rocq 9.3.0 (`Print Assumptions` + `rocqchk`).

Contract owners:
- [Certificate-producing SMT](../../docs/assurance/verification-strategy.md#certificate-producing-smt)
- [SMT solver trial](../../docs/assurance/workflow-contract.md#smt-solver-trial)
- [Q25fe](../../PLAN.md#q25fe)
- [Reflective checker](../rocq/smt_reflect.v)
"""

from __future__ import annotations

import argparse
import json
import math
import shutil
import subprocess
import sys
import tempfile
import time
from collections import defaultdict, deque
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Final, cast

from toolchain import corpus, proofenv, rocq_cache, solver_ledger
from toolchain.hashing import file_sha256, sha256_bytes

SMT_REFLECT_V: Final = Path("tools/rocq/smt_reflect.v")
FIRST_SLICE_HF: Final = Path("examples/first_slice.hf")
COPY_SERVICE_HF: Final = Path("examples/copy_service.hf")

SMT_REFLECT_THEOREMS: Final[tuple[str, ...]] = (
    "width_bounds_sound",
    "width_bounds_lin_sound",
    "check_farkas_cert_sound",
    "farkas_refuses_satisfiable_goal",
    "check_congruence_cert_sound",
    "check_rup_cert_sound",
    "rup_refuses_satisfiable_cnf",
    "check_qf_cert_sound",
)

WIDTH_RANGES: Final[dict[str, tuple[int, int]]] = {
    "W_u8": (0, 255),
    "W_u16": (0, 65535),
    "W_u32": (0, 4294967295),
    "W_u64": (0, 18446744073709551615),
    "W_usize": (0, 18446744073709551615),
    "W_i8": (-128, 127),
    "W_i16": (-32768, 32767),
    "W_i32": (-2147483648, 2147483647),
    "W_i64": (-9223372036854775808, 9223372036854775807),
}

_PROHIBITED_LICENSE_TOKENS: Final[tuple[str, ...]] = (
    "cecill-c",
    "cecill",
    "smtcoq",
    "gpl",
    "agpl",
    "lgpl",
    "cln",
    "glpk",
)

_SUPPORTED_CERT_KINDS: Final[frozenset[str]] = frozenset({
    "CertFarkas",
    "CertCongruence",
    "CertRup",
})


class SearchTimeoutError(RuntimeError):
    """Raised when untrusted certificate search exhausts its step budget."""


def _canonical_json_bytes(payload: object) -> bytes:
    return json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")


def _canonical_sha256(payload: object) -> str:
    return sha256_bytes(_canonical_json_bytes(payload))


def _locate_line(text: str, needle: str, rel_path: str) -> int:
    for lineno, line in enumerate(text.splitlines(), start=1):
        if needle in line:
            return lineno
    raise ValueError(f"frozen obligation anchor {needle!r} not found in {rel_path}")


def _z_lit(val: int) -> str:
    return f"({val})" if val < 0 else str(val)


def _gallina_list(items: Sequence[str]) -> str:
    if not items:
        return "[]"
    return "[" + "; ".join(items) + "]"


def _gallina_lin_expr(expr: Mapping[str, object]) -> str:
    const = int(cast("int", expr["const"]))
    terms = cast("list[list[int]]", expr["terms"])
    term_strs = [f"({var_id}%nat, {_z_lit(coeff)})" for var_id, coeff in terms]
    return f"(mkLinExpr {_z_lit(const)} {_gallina_list(term_strs)})"


def _gallina_euf_term(term: Mapping[str, object]) -> str:
    kind = str(term["kind"])
    if kind == "EVar":
        return f"(EVar {int(cast('int', term['id']))}%nat)"
    if kind == "EConst":
        return f"(EConst {_z_lit(int(cast('int', term['val'])))})"
    if kind == "EApp":
        fn = int(cast("int", term["fn"]))
        args = cast("list[dict[str, object]]", term["args"])
        return f"(EApp {fn}%nat {_gallina_list([_gallina_euf_term(a) for a in args])})"
    raise ValueError(f"unsupported EUFTerm kind: {kind!r}")


def _gallina_euf_atom(atom: Mapping[str, object]) -> str:
    lhs = _gallina_euf_term(cast("dict[str, object]", atom["lhs"]))
    rhs = _gallina_euf_term(cast("dict[str, object]", atom["rhs"]))
    return f"(mkEUFAtom {lhs} {rhs})"


def _gallina_congr_cert(cert: Mapping[str, object]) -> str:
    kind = str(cert["kind"])
    if kind == "CRefl":
        return f"(CRefl {_gallina_euf_term(cast('dict[str, object]', cert['term']))})"
    if kind == "CAssump":
        return f"(CAssump {int(cast('int', cert['idx']))}%nat)"
    if kind == "CSymm":
        return f"(CSymm {_gallina_congr_cert(cast('dict[str, object]', cert['sub']))})"
    if kind == "CTrans":
        c1 = _gallina_congr_cert(cast("dict[str, object]", cert["c1"]))
        c2 = _gallina_congr_cert(cast("dict[str, object]", cert["c2"]))
        return f"(CTrans {c1} {c2})"
    if kind == "CCongr":
        fn = int(cast("int", cert["fn"]))
        subs = cast("list[dict[str, object]]", cert["subs"])
        return f"(CCongr {fn}%nat {_gallina_list([_gallina_congr_cert(s) for s in subs])})"
    raise ValueError(f"unsupported CongruenceCert kind: {kind!r}")


def _gallina_clause(clause: Sequence[Sequence[object]]) -> str:
    lits = [f"({int(cast('int', v))}%nat, {'true' if bool(b) else 'false'})" for v, b in clause]
    return _gallina_list(lits)


def _gallina_rup_step(step: Mapping[str, object]) -> str:
    cid = int(cast("int", step["id"]))
    clause = cast("list[list[object]]", step["clause"])
    hints = [f"{int(h)}%nat" for h in cast("list[int]", step["hints"])]
    return f"(mkRupStep {cid}%nat {_gallina_clause(clause)} {_gallina_list(hints)})"


def _gallina_obligation(obl: Mapping[str, object]) -> str:
    kind = str(obl["kind"])
    if kind == "QFLIA":
        premises = [_gallina_lin_expr(p) for p in cast("list[dict[str, object]]", obl["premises"])]
        goal = _gallina_lin_expr(cast("dict[str, object]", obl["goal"]))
        return f"(QFLIA {_gallina_list(premises)} {goal})"
    if kind == "QFEUF":
        premises = [_gallina_euf_atom(p) for p in cast("list[dict[str, object]]", obl["premises"])]
        goal = _gallina_euf_atom(cast("dict[str, object]", obl["goal"]))
        return f"(QFEUF {_gallina_list(premises)} {goal})"
    if kind == "QFSAT":
        clauses = [_gallina_clause(c) for c in cast("list[list[list[object]]]", obl["cnf"])]
        return f"(QFSAT {_gallina_list(clauses)})"
    raise ValueError(f"unsupported QFObligation kind: {kind!r}")


def _gallina_cert(cert: Mapping[str, object]) -> str:
    kind = str(cert["kind"])
    if kind == "CertFarkas":
        weights = [_z_lit(int(w)) for w in cast("list[int]", cert["weights"])]
        return f"(CertFarkas {_gallina_list(weights)})"
    if kind == "CertCongruence":
        return f"(CertCongruence {_gallina_congr_cert(cast('dict[str, object]', cert['proof']))})"
    if kind == "CertRup":
        steps = [_gallina_rup_step(s) for s in cast("list[dict[str, object]]", cert["steps"])]
        return f"(CertRup {_gallina_list(steps)})"
    raise ValueError(f"unsupported QFCert kind: {kind!r}")


# =====================================================================
# Untrusted Certificate Synthesizers (Outside Kernel TCB)
# =====================================================================


def synthesize_farkas_cert(
    premises: Sequence[Mapping[str, object]],
    goal: Mapping[str, object],
    *,
    max_steps: int = 256,
) -> dict[str, object] | None:
    """Synthesize nonnegative integer Farkas weights via bounded Fourier-Motzkin."""
    steps = 0

    def bump() -> None:
        nonlocal steps
        steps += 1
        if steps > max_steps:
            raise SearchTimeoutError(f"Farkas search exceeded max_steps={max_steps}")

    def negate_ineq(iq: Mapping[str, object]) -> tuple[int, dict[int, int]]:
        const = 1 - int(cast("int", iq["const"]))
        coeffs: dict[int, int] = {}
        for var_id, coeff in cast("list[list[int]]", iq["terms"]):
            if coeff != 0:
                coeffs[var_id] = coeffs.get(var_id, 0) - coeff
        return const, {k: v for k, v in coeffs.items() if v != 0}

    def to_row(iq: Mapping[str, object]) -> tuple[int, dict[int, int]]:
        const = int(cast("int", iq["const"]))
        coeffs: dict[int, int] = {}
        for var_id, coeff in cast("list[list[int]]", iq["terms"]):
            if coeff != 0:
                coeffs[var_id] = coeffs.get(var_id, 0) + coeff
        return const, {k: v for k, v in coeffs.items() if v != 0}

    n_ineqs = len(premises) + 1
    rows: list[tuple[int, dict[int, int], list[int]]] = []
    for idx, prem in enumerate(premises):
        bump()
        c, m = to_row(prem)
        w = [0] * n_ineqs
        w[idx] = 1
        if not m and c > 0:
            return {"kind": "CertFarkas", "weights": w}
        rows.append((c, m, w))

    bump()
    gc, gm = negate_ineq(goal)
    gw = [0] * n_ineqs
    gw[-1] = 1
    if not gm and gc > 0:
        return {"kind": "CertFarkas", "weights": gw}
    rows.append((gc, gm, gw))

    all_vars = sorted({v for _, coeffs, _ in rows for v in coeffs})
    for var in all_vars:
        pos = [(c, m, w) for c, m, w in rows if m.get(var, 0) > 0]
        neg = [(c, m, w) for c, m, w in rows if m.get(var, 0) < 0]
        zero = [(c, m, w) for c, m, w in rows if m.get(var, 0) == 0]
        next_rows: list[tuple[int, dict[int, int], list[int]]] = list(zero)
        for cp, mp, wp in pos:
            ap = mp[var]
            for cn, mn, wn in neg:
                bump()
                bn = -mn[var]
                g = math.gcd(ap, bn)
                mult_p = bn // g
                mult_n = ap // g
                new_c = mult_p * cp + mult_n * cn
                new_m: dict[int, int] = {}
                for k in set(mp) | set(mn):
                    val = mult_p * mp.get(k, 0) + mult_n * mn.get(k, 0)
                    if val != 0:
                        new_m[k] = val
                new_w = [mult_p * a + mult_n * b for a, b in zip(wp, wn, strict=True)]
                if not new_m and new_c > 0:
                    return {"kind": "CertFarkas", "weights": new_w}
                next_rows.append((new_c, new_m, new_w))
        rows = next_rows
    return None


def _term_key(term: Mapping[str, object]) -> tuple[object, ...]:
    kind = str(term["kind"])
    if kind == "EVar":
        return ("EVar", int(cast("int", term["id"])))
    if kind == "EConst":
        return ("EConst", int(cast("int", term["val"])))
    if kind == "EApp":
        args = tuple(_term_key(a) for a in cast("list[dict[str, object]]", term["args"]))
        return ("EApp", int(cast("int", term["fn"])), args)
    raise ValueError(f"unsupported EUFTerm kind: {kind!r}")


def _collect_subterms(term: dict[str, object], seen: dict[tuple[object, ...], dict[str, object]]) -> None:
    key = _term_key(term)
    if key in seen:
        return
    if term["kind"] == "EApp":
        for arg in cast("list[dict[str, object]]", term["args"]):
            _collect_subterms(arg, seen)
    seen[key] = term


def synthesize_congruence_cert(
    premises: Sequence[dict[str, object]],
    goal: Mapping[str, object],
    *,
    max_steps: int = 256,
) -> dict[str, object] | None:
    """Synthesize an explicit Refl/Assump/Symm/Trans/Congr proof tree."""
    steps = 0

    def bump() -> None:
        nonlocal steps
        steps += 1
        if steps > max_steps:
            raise SearchTimeoutError(f"Congruence search exceeded max_steps={max_steps}")

    terms_by_key: dict[tuple[object, ...], dict[str, object]] = {}
    for prem in premises:
        _collect_subterms(cast("dict[str, object]", prem["lhs"]), terms_by_key)
        _collect_subterms(cast("dict[str, object]", prem["rhs"]), terms_by_key)
    goal_lhs = cast("dict[str, object]", goal["lhs"])
    goal_rhs = cast("dict[str, object]", goal["rhs"])
    _collect_subterms(goal_lhs, terms_by_key)
    _collect_subterms(goal_rhs, terms_by_key)

    adj: dict[tuple[object, ...], list[tuple[tuple[object, ...], dict[str, object]]]] = defaultdict(list)
    for idx, prem in enumerate(premises):
        bump()
        lk = _term_key(cast("dict[str, object]", prem["lhs"]))
        rk = _term_key(cast("dict[str, object]", prem["rhs"]))
        adj[lk].append((rk, {"kind": "CAssump", "idx": idx}))
        adj[rk].append((lk, {"kind": "CSymm", "sub": {"kind": "CAssump", "idx": idx}}))

    parent: dict[tuple[object, ...], tuple[object, ...]] = {k: k for k in terms_by_key}

    def find(x: tuple[object, ...]) -> tuple[object, ...]:
        while parent[x] != x:
            x = parent[x]
        return x

    for prem in premises:
        lk = find(_term_key(cast("dict[str, object]", prem["lhs"])))
        rk = find(_term_key(cast("dict[str, object]", prem["rhs"])))
        if lk != rk:
            parent[rk] = lk

    app_keys = [k for k, t in terms_by_key.items() if t["kind"] == "EApp"]
    changed = True
    while changed:
        changed = False
        for i, k1 in enumerate(app_keys):
            t1 = terms_by_key[k1]
            args1 = cast("list[dict[str, object]]", t1["args"])
            for k2 in app_keys[i + 1 :]:
                bump()
                t2 = terms_by_key[k2]
                if t1["fn"] != t2["fn"]:
                    continue
                args2 = cast("list[dict[str, object]]", t2["args"])
                if len(args1) != len(args2):
                    continue
                if find(k1) == find(k2):
                    continue
                if all(find(_term_key(a)) == find(_term_key(b)) for a, b in zip(args1, args2, strict=True)):
                    parent[find(k2)] = find(k1)
                    changed = True

    def explain(src: tuple[object, ...], dst: tuple[object, ...], active: set[tuple[tuple[object, ...], tuple[object, ...]]]) -> dict[str, object] | None:
        bump()
        if src == dst:
            return {"kind": "CRefl", "term": terms_by_key[src]}
        if find(src) != find(dst):
            return None
        pair = (src, dst)
        if pair in active:
            return None
        active.add(pair)
        try:
            q: deque[tuple[tuple[object, ...], list[dict[str, object]]]] = deque([(src, [])])
            visited: set[tuple[object, ...]] = {src}
            while q:
                cur, path = q.popleft()
                for nxt, edge_cert in adj[cur]:
                    if nxt == dst:
                        return _chain_trans([*path, edge_cert])
                    if nxt not in visited:
                        visited.add(nxt)
                        q.append((nxt, [*path, edge_cert]))
                cur_t = terms_by_key[cur]
                if cur_t["kind"] == "EApp":
                    cur_args = cast("list[dict[str, object]]", cur_t["args"])
                    for cand_k in app_keys:
                        if cand_k in visited:
                            continue
                        cand_t = terms_by_key[cand_k]
                        if cand_t["fn"] != cur_t["fn"]:
                            continue
                        cand_args = cast("list[dict[str, object]]", cand_t["args"])
                        if len(cand_args) != len(cur_args):
                            continue
                        if all(find(_term_key(a)) == find(_term_key(b)) for a, b in zip(cur_args, cand_args, strict=True)):
                            sub_certs: list[dict[str, object]] = []
                            ok = True
                            for a, b in zip(cur_args, cand_args, strict=True):
                                sub_p = explain(_term_key(a), _term_key(b), active)
                                if sub_p is None:
                                    ok = False
                                    break
                                sub_certs.append(sub_p)
                            if ok:
                                congr_cert: dict[str, object] = {
                                    "kind": "CCongr",
                                    "fn": int(cast("int", cur_t["fn"])),
                                    "subs": sub_certs,
                                }
                                if cand_k == dst:
                                    return _chain_trans([*path, congr_cert])
                                visited.add(cand_k)
                                q.append((cand_k, [*path, congr_cert]))
            return None
        finally:
            active.remove(pair)

    proof = explain(_term_key(goal_lhs), _term_key(goal_rhs), set())
    if proof is None:
        return None
    return {"kind": "CertCongruence", "proof": proof}


def _chain_trans(certs: Sequence[dict[str, object]]) -> dict[str, object]:
    acc = certs[0]
    for nxt in certs[1:]:
        acc = {"kind": "CTrans", "c1": acc, "c2": nxt}
    return acc


def synthesize_rup_cert(
    cnf: Sequence[Sequence[tuple[int, bool]]],
    *,
    max_steps: int = 1024,
) -> dict[str, object] | None:
    """Synthesize an LRAT-style RUP refutation via DPLL unit-propagation extraction."""
    steps_budget = 0

    def bump() -> None:
        nonlocal steps_budget
        steps_budget += 1
        if steps_budget > max_steps:
            raise SearchTimeoutError(f"RUP search exceeded max_steps={max_steps}")

    db: list[tuple[int, list[tuple[int, bool]]]] = [
        (idx, [(int(v), bool(b)) for v, b in clause])
        for idx, clause in enumerate(cnf, start=1)
    ]
    next_id = len(db) + 1
    cert_steps: list[dict[str, object]] = []
    all_vars = sorted({v for _, cl in db for v, _ in cl})

    def propagate(assumptions: Sequence[tuple[int, bool]]) -> tuple[dict[int, bool], list[int] | None]:
        assign: dict[int, bool] = {}
        hints: list[int] = []
        for var, pol in assumptions:
            prev = assign.get(var)
            if prev is not None and prev != pol:
                return assign, hints
            assign[var] = pol

        changed = True
        while changed:
            changed = False
            for cid, clause in db:
                bump()
                sat = False
                unassigned: list[tuple[int, bool]] = []
                for lit_v, lit_b in clause:
                    val = assign.get(lit_v)
                    if val is None:
                        unassigned.append((lit_v, lit_b))
                    elif val == lit_b:
                        sat = True
                        break
                if sat:
                    continue
                if not unassigned:
                    hints.append(cid)
                    return assign, hints
                if len(unassigned) == 1:
                    uv, ub = unassigned[0]
                    assign[uv] = ub
                    hints.append(cid)
                    changed = True
        return assign, None

    def refute(assumptions: list[tuple[int, bool]]) -> int | None:
        nonlocal next_id
        assign, conflict_hints = propagate(assumptions)
        if conflict_hints is not None:
            learned = [(v, not b) for v, b in assumptions]
            cid = next_id
            next_id += 1
            db.append((cid, learned))
            cert_steps.append({
                "id": cid,
                "clause": [[v, b] for v, b in learned],
                "hints": conflict_hints,
            })
            return cid

        branch_var: int | None = None
        for v in all_vars:
            if v not in assign:
                branch_var = v
                break
        if branch_var is None:
            return None

        pos_id = refute([*assumptions, (branch_var, True)])
        if pos_id is None:
            return None

        # With pos_id added, assumptions now propagate (branch_var, False) (or fail immediately).
        _, neg_hints = propagate(assumptions)
        if neg_hints is not None:
            learned = [(v, not b) for v, b in assumptions]
            cid = next_id
            next_id += 1
            db.append((cid, learned))
            cert_steps.append({
                "id": cid,
                "clause": [[v, b] for v, b in learned],
                "hints": neg_hints,
            })
            return cid

        neg_id = refute([*assumptions, (branch_var, False)])
        if neg_id is None:
            return None

        _, final_hints = propagate(assumptions)
        if final_hints is None:
            return None
        learned = [(v, not b) for v, b in assumptions]
        cid = next_id
        next_id += 1
        db.append((cid, learned))
        cert_steps.append({
            "id": cid,
            "clause": [[v, b] for v, b in learned],
            "hints": final_hints,
        })
        return cid

    if refute([]) is None:
        return None
    if not cert_steps or cert_steps[-1]["clause"] != []:
        return None
    return {"kind": "CertRup", "steps": cert_steps}


# =====================================================================
# Python Reference Certificate Checkers (Mirroring SmtReflect)
# =====================================================================


def _check_farkas_py(premises: Sequence[Mapping[str, object]], goal: Mapping[str, object], weights: Sequence[int]) -> bool:
    if len(weights) != len(premises) + 1:
        return False
    neg_goal: dict[str, object] = {
        "const": 1 - int(cast("int", goal["const"])),
        "terms": [[v, -c] for v, c in cast("list[list[int]]", goal["terms"])],
    }
    const_sum = 0
    coeff_sum: dict[int, int] = defaultdict(int)
    for iq, w in zip([*premises, neg_goal], weights, strict=True):
        if w < 0:
            return False
        const_sum += w * int(cast("int", iq["const"]))
        for v, c in cast("list[list[int]]", iq["terms"]):
            coeff_sum[v] += w * c
    return const_sum > 0 and all(val == 0 for val in coeff_sum.values())


def _infer_congr_py(premises: Sequence[Mapping[str, object]], cert: Mapping[str, object]) -> tuple[dict[str, object], dict[str, object]] | None:
    kind = cert.get("kind")
    if kind == "CRefl":
        t = cast("dict[str, object]", cert["term"])
        return t, t
    if kind == "CAssump":
        idx = int(cast("int", cert["idx"]))
        if idx < 0 or idx >= len(premises):
            return None
        prem = premises[idx]
        return cast("dict[str, object]", prem["lhs"]), cast("dict[str, object]", prem["rhs"])
    if kind == "CSymm":
        sub = _infer_congr_py(premises, cast("dict[str, object]", cert["sub"]))
        return None if sub is None else (sub[1], sub[0])
    if kind == "CTrans":
        p1 = _infer_congr_py(premises, cast("dict[str, object]", cert["c1"]))
        p2 = _infer_congr_py(premises, cast("dict[str, object]", cert["c2"]))
        if p1 is None or p2 is None or _term_key(p1[1]) != _term_key(p2[0]):
            return None
        return p1[0], p2[1]
    if kind == "CCongr":
        fn = int(cast("int", cert["fn"]))
        ls: list[dict[str, object]] = []
        rs: list[dict[str, object]] = []
        for sub_c in cast("list[dict[str, object]]", cert["subs"]):
            res = _infer_congr_py(premises, sub_c)
            if res is None:
                return None
            ls.append(res[0])
            rs.append(res[1])
        return {"kind": "EApp", "fn": fn, "args": ls}, {"kind": "EApp", "fn": fn, "args": rs}
    return None


def _check_congr_py(premises: Sequence[Mapping[str, object]], goal: Mapping[str, object], proof: Mapping[str, object]) -> bool:
    res = _infer_congr_py(premises, proof)
    if res is None:
        return False
    return (
        _term_key(res[0]) == _term_key(cast("dict[str, object]", goal["lhs"]))
        and _term_key(res[1]) == _term_key(cast("dict[str, object]", goal["rhs"]))
    )


def _check_rup_py(cnf: Sequence[Sequence[Sequence[object]]], steps: Sequence[Mapping[str, object]]) -> bool:
    db: dict[int, list[tuple[int, bool]]] = {
        idx: [(int(cast("int", v)), bool(b)) for v, b in cl]
        for idx, cl in enumerate(cnf, start=1)
    }
    derived_empty = False
    for step in steps:
        cid = int(cast("int", step["id"]))
        clause = [(int(cast("int", v)), bool(b)) for v, b in cast("list[list[object]]", step["clause"])]
        hints = [int(h) for h in cast("list[int]", step["hints"])]
        forced = {(v, not b) for v, b in clause}
        conflict = False
        for hid in hints:
            hcl = db.get(hid)
            if hcl is None:
                return False
            rem = [lit for lit in hcl if (lit[0], not lit[1]) not in forced]
            if not rem:
                conflict = True
                break
            if len(rem) == 1:
                forced.add(rem[0])
            else:
                return False
        if not conflict:
            return False
        db[cid] = clause
        if not clause:
            derived_empty = True
    return derived_empty


def check_qf_cert_py(obl: Mapping[str, object], cert: Mapping[str, object]) -> bool:
    """Mirror `SmtReflect.check_qf_cert` in Python for pre-replay refusal diagnostics."""
    okind = obl.get("kind")
    ckind = cert.get("kind")
    if okind == "QFLIA" and ckind == "CertFarkas":
        return _check_farkas_py(
            cast("list[dict[str, object]]", obl["premises"]),
            cast("dict[str, object]", obl["goal"]),
            cast("list[int]", cert["weights"]),
        )
    if okind == "QFEUF" and ckind == "CertCongruence":
        return _check_congr_py(
            cast("list[dict[str, object]]", obl["premises"]),
            cast("dict[str, object]", obl["goal"]),
            cast("dict[str, object]", cert["proof"]),
        )
    if okind == "QFSAT" and ckind == "CertRup":
        return _check_rup_py(
            cast("list[list[list[object]]]", obl["cnf"]),
            cast("list[dict[str, object]]", cert["steps"]),
        )
    return False


# =====================================================================
# Frozen Release Obligations & Fixed-Width Bit-Blasted Encoding
# =====================================================================


def _bitblast_u8_payload_bound() -> tuple[list[list[tuple[int, bool]]], dict[str, object]]:
    """Bit-blast `payload_len : u8 <= 4 -> 4 + payload_len <= 8` into Tseitin CNF.

    Variables:
    - 0..7: `x_0..x_7` (`payload_len` bits, LSB to MSB)
    - 8..16: `s_0..s_8` (`4 + payload_len` bits)
    - 17..22: `c_3..c_8` (half-adder carries from bit 2 upward)
    - 23..25: `g_2, g_1, g_0` (`s_3 /\\ s_2`, `s_3 /\\ s_1`, `s_3 /\\ s_0`)
    """
    clauses: list[list[tuple[int, bool]]] = [[(bit, False)] for bit in (7, 6, 5, 4, 3)]
    # x <= 4: bits 7..3 are 0, and if x_2 = 1 then x_1 = 0 and x_0 = 0
    clauses.append([(2, False), (1, False)])
    clauses.append([(2, False), (0, False)])

    # s_0 = x_0, s_1 = x_1
    for i, s_var in ((0, 8), (1, 9)):
        clauses.append([(s_var, False), (i, True)])
        clauses.append([(s_var, True), (i, False)])

    # Half-adder at bit 2 with constant 1: s_2 = ~x_2, c_3 = x_2
    clauses.append([(10, False), (2, False)])
    clauses.append([(10, True), (2, True)])
    clauses.append([(17, False), (2, True)])
    clauses.append([(17, True), (2, False)])

    # Half-adders at bits 3..7: s_k = x_k XOR c_k, c_{k+1} = x_k AND c_k
    for bit, s_var, c_in, c_out in (
        (3, 11, 17, 18),
        (4, 12, 18, 19),
        (5, 13, 19, 20),
        (6, 14, 20, 21),
        (7, 15, 21, 22),
    ):
        # XOR: s = x ^ c
        clauses.append([(s_var, False), (bit, False), (c_in, False)])
        clauses.append([(s_var, False), (bit, True), (c_in, True)])
        clauses.append([(s_var, True), (bit, False), (c_in, True)])
        clauses.append([(s_var, True), (bit, True), (c_in, False)])
        # AND: c_out = x & c_in
        clauses.append([(c_out, False), (bit, True)])
        clauses.append([(c_out, False), (c_in, True)])
        clauses.append([(c_out, True), (bit, False), (c_in, False)])

    # s_8 = c_8
    clauses.append([(16, False), (22, True)])
    clauses.append([(16, True), (22, False)])

    # Negated goal ~(s <= 8), i.e., s >= 9:
    # g_k = s_3 & s_k for k in (2, 1, 0)
    for s_bit, g_var in ((10, 23), (9, 24), (8, 25)):
        clauses.append([(g_var, False), (11, True)])
        clauses.append([(g_var, False), (s_bit, True)])
        clauses.append([(g_var, True), (11, False), (s_bit, False)])

    clauses.append([
        (16, True),
        (15, True),
        (14, True),
        (13, True),
        (12, True),
        (23, True),
        (24, True),
        (25, True),
    ])

    meta: dict[str, object] = {
        "var_count": 26,
        "clause_count": len(clauses),
        "equivalent_bound": "payload_len : u8 <= 4 -> 4 + payload_len <= 8",
    }
    return clauses, meta


def _dependency_context(root: Path) -> dict[str, dict[str, object]]:
    """Compute exact semantic dependency snapshots hashed into `dependency_sha256`."""
    first_slice_src = (root / FIRST_SLICE_HF).read_text(encoding="utf-8")
    copy_service_src = (root / COPY_SERVICE_HF).read_text(encoding="utf-8")
    _locate_line(first_slice_src, "requires dst.Length >= 8", str(FIRST_SLICE_HF))
    _locate_line(copy_service_src, "public const u32 CAPACITY = 64u32;", str(COPY_SERVICE_HF))
    return {
        "first_slice": {
            "source_path": FIRST_SLICE_HF.as_posix(),
            "header_bytes": 4,
            "min_dst_bytes": 8,
            "min_pkt_bytes": 4,
            "max_payload_bytes": 4,
            "width_ranges": WIDTH_RANGES,
        },
        "copy_service": {
            "source_path": COPY_SERVICE_HF.as_posix(),
            "CAPACITY": 64,
            "META_STRIDE": 16,
            "META_BYTES": 1024,
            "MAX_PAYLOAD": 4096,
            "width_ranges": WIDTH_RANGES,
        },
    }


def _freeze_obligations(root: Path) -> tuple[list[dict[str, object]], list[dict[str, object]], dict[str, object]]:
    first_path = root / FIRST_SLICE_HF
    copy_path = root / COPY_SERVICE_HF
    first_text = first_path.read_text(encoding="utf-8")
    copy_text = copy_path.read_text(encoding="utf-8")
    first_sha = file_sha256(first_path)
    copy_sha = file_sha256(copy_path)
    checker_sha = file_sha256(root / SMT_REFLECT_V)
    deps = _dependency_context(root)
    first_dep_sha = _canonical_sha256(deps["first_slice"])
    copy_dep_sha = _canonical_sha256(deps["copy_service"])

    raw_specs: list[dict[str, object]] = [
        {
            "obligation_id": "first_slice.framing_payload_bound",
            "source_path": FIRST_SLICE_HF.as_posix(),
            "source_line": _locate_line(first_text, "requires payloadLen <= 4", str(FIRST_SLICE_HF)),
            "source_sha256": first_sha,
            "dependency_sha256": first_dep_sha,
            "width_bounds": [
                {"var": 0, "name": "payload_len", "width": "W_u8", "lo": 0, "hi": 255},
            ],
            "obligation": {
                "kind": "QFLIA",
                "premises": [
                    {"const": -4, "terms": [[0, 1]]},
                    {"const": 0, "terms": [[0, -1]]},
                ],
                "goal": {"const": -4, "terms": [[0, 1]]},
            },
            "summary": "payload_len <= 4 -> 4 + payload_len <= 8",
        },
        {
            "obligation_id": "first_slice.framing_dst_bound",
            "source_path": FIRST_SLICE_HF.as_posix(),
            "source_line": _locate_line(first_text, "requires 4 + payloadLen <= dst.Length", str(FIRST_SLICE_HF)),
            "source_sha256": first_sha,
            "dependency_sha256": first_dep_sha,
            "width_bounds": [
                {"var": 0, "name": "dst_len", "width": "W_usize", "lo": 0, "hi": WIDTH_RANGES["W_usize"][1]},
                {"var": 1, "name": "pkt_len", "width": "W_usize", "lo": 0, "hi": WIDTH_RANGES["W_usize"][1]},
                {"var": 2, "name": "payload_len", "width": "W_usize", "lo": 0, "hi": WIDTH_RANGES["W_usize"][1]},
            ],
            "obligation": {
                "kind": "QFLIA",
                "premises": [
                    {"const": 8, "terms": [[0, -1]]},
                    {"const": 4, "terms": [[1, -1]]},
                    {"const": -4, "terms": [[2, 1]]},
                ],
                "goal": {"const": 4, "terms": [[2, 1], [0, -1]]},
            },
            "summary": "dst_len >= 8, pkt_len >= 4, payload_len <= 4 -> 4 + payload_len <= 8 <= dst_len",
        },
        {
            "obligation_id": "first_slice.framing_pkt_ge_4",
            "source_path": FIRST_SLICE_HF.as_posix(),
            "source_line": _locate_line(first_text, "requires pkt.Length >= 4", str(FIRST_SLICE_HF)),
            "source_sha256": first_sha,
            "dependency_sha256": first_dep_sha,
            "width_bounds": [
                {"var": 0, "name": "pkt_len", "width": "W_usize", "lo": 0, "hi": WIDTH_RANGES["W_usize"][1]},
                {"var": 1, "name": "payload_len", "width": "W_usize", "lo": 0, "hi": WIDTH_RANGES["W_usize"][1]},
            ],
            "obligation": {
                "kind": "QFLIA",
                "premises": [
                    {"const": 0, "terms": [[1, -1]]},
                    {"const": 4, "terms": [[1, 1], [0, -1]]},
                ],
                "goal": {"const": 4, "terms": [[0, -1]]},
            },
            "summary": "0 <= payload_len, 4 + payload_len <= pkt_len -> pkt_len >= 4",
        },
        {
            "obligation_id": "copy_service.ring_occupancy_capacity",
            "source_path": COPY_SERVICE_HF.as_posix(),
            "source_line": _locate_line(copy_text, "if (occ >= CAPACITY)", str(COPY_SERVICE_HF)),
            "source_sha256": copy_sha,
            "dependency_sha256": copy_dep_sha,
            "width_bounds": [
                {"var": 0, "name": "occ", "width": "W_u32", "lo": 0, "hi": WIDTH_RANGES["W_u32"][1]},
            ],
            "obligation": {
                "kind": "QFLIA",
                "premises": [
                    {"const": 0, "terms": [[0, -1]]},
                    {"const": -63, "terms": [[0, 1]]},
                ],
                "goal": {"const": -64, "terms": [[0, 1]]},
            },
            "summary": "0 <= occ < 64 -> occ + 1 <= 64 (and 0 <= occ <= 64)",
        },
        {
            "obligation_id": "copy_service.slot_meta_bounds",
            "source_path": COPY_SERVICE_HF.as_posix(),
            "source_line": _locate_line(copy_text, "let metaOff = usize.From(slotIdx) * META_STRIDE;", str(COPY_SERVICE_HF)),
            "source_sha256": copy_sha,
            "dependency_sha256": copy_dep_sha,
            "width_bounds": [
                {"var": 0, "name": "slot_idx", "width": "W_u32", "lo": 0, "hi": WIDTH_RANGES["W_u32"][1]},
            ],
            "obligation": {
                "kind": "QFLIA",
                "premises": [
                    {"const": 0, "terms": [[0, -1]]},
                    {"const": -63, "terms": [[0, 1]]},
                ],
                "goal": {"const": -1008, "terms": [[0, 16]]},
            },
            "summary": "0 <= slot_idx < 64 -> slot_idx * 16 + 16 <= 1024",
        },
        {
            "obligation_id": "copy_service.payload_len_bound",
            "source_path": COPY_SERVICE_HF.as_posix(),
            "source_line": _locate_line(copy_text, "if (length > MAX_PAYLOAD || length > extent || length > src.Length)", str(COPY_SERVICE_HF)),
            "source_sha256": copy_sha,
            "dependency_sha256": copy_dep_sha,
            "width_bounds": [
                {"var": 0, "name": "len", "width": "W_usize", "lo": 0, "hi": WIDTH_RANGES["W_usize"][1]},
                {"var": 1, "name": "limit", "width": "W_usize", "lo": 0, "hi": WIDTH_RANGES["W_usize"][1]},
            ],
            "obligation": {
                "kind": "QFLIA",
                "premises": [
                    {"const": 0, "terms": [[0, -1]]},
                    {"const": 0, "terms": [[0, 1], [1, -1]]},
                    {"const": -4096, "terms": [[1, 1]]},
                ],
                "goal": {"const": -4096, "terms": [[0, 1]]},
            },
            "summary": "0 <= len <= limit <= 4096 -> len <= 4096",
        },
        {
            "obligation_id": "first_slice.frame_preservation_congruence",
            "source_path": FIRST_SLICE_HF.as_posix(),
            "source_line": _locate_line(first_text, "&& dst[frameIdx] == old(dst[frameIdx])", str(FIRST_SLICE_HF)),
            "source_sha256": first_sha,
            "dependency_sha256": first_dep_sha,
            "width_bounds": [
                {"var": 2, "name": "frameIdx1", "width": "W_usize", "lo": 0, "hi": WIDTH_RANGES["W_usize"][1]},
                {"var": 3, "name": "frameIdx2", "width": "W_usize", "lo": 0, "hi": WIDTH_RANGES["W_usize"][1]},
            ],
            "obligation": {
                "kind": "QFEUF",
                "premises": [
                    {"lhs": {"kind": "EVar", "id": 2}, "rhs": {"kind": "EVar", "id": 3}},
                    {
                        "lhs": {"kind": "EApp", "fn": 0, "args": [{"kind": "EVar", "id": 0}, {"kind": "EVar", "id": 2}]},
                        "rhs": {"kind": "EApp", "fn": 0, "args": [{"kind": "EVar", "id": 1}, {"kind": "EVar", "id": 2}]},
                    },
                ],
                "goal": {
                    "lhs": {"kind": "EApp", "fn": 0, "args": [{"kind": "EVar", "id": 0}, {"kind": "EVar", "id": 3}]},
                    "rhs": {"kind": "EApp", "fn": 0, "args": [{"kind": "EVar", "id": 1}, {"kind": "EVar", "id": 3}]},
                },
            },
            "summary": "frameIdx1 = frameIdx2, read(dst, frameIdx1) = read(old_dst, frameIdx1) -> read(dst, frameIdx2) = read(old_dst, frameIdx2)",
        },
        {
            "obligation_id": "copy_service.staged_frame_congruence",
            "source_path": COPY_SERVICE_HF.as_posix(),
            "source_line": _locate_line(copy_text, "&& dst[frameIdx] == old(dst[frameIdx])", str(COPY_SERVICE_HF)),
            "source_sha256": copy_sha,
            "dependency_sha256": copy_dep_sha,
            "width_bounds": [
                {"var": 2, "name": "frameIdx1", "width": "W_usize", "lo": 0, "hi": WIDTH_RANGES["W_usize"][1]},
                {"var": 3, "name": "frameIdx2", "width": "W_usize", "lo": 0, "hi": WIDTH_RANGES["W_usize"][1]},
            ],
            "obligation": {
                "kind": "QFEUF",
                "premises": [
                    {"lhs": {"kind": "EVar", "id": 2}, "rhs": {"kind": "EVar", "id": 3}},
                    {
                        "lhs": {
                            "kind": "EApp",
                            "fn": 0,
                            "args": [
                                {"kind": "EVar", "id": 0},
                                {"kind": "EApp", "fn": 1, "args": [{"kind": "EVar", "id": 2}]},
                            ],
                        },
                        "rhs": {
                            "kind": "EApp",
                            "fn": 0,
                            "args": [
                                {"kind": "EVar", "id": 1},
                                {"kind": "EApp", "fn": 1, "args": [{"kind": "EVar", "id": 2}]},
                            ],
                        },
                    },
                ],
                "goal": {
                    "lhs": {
                        "kind": "EApp",
                        "fn": 0,
                        "args": [
                            {"kind": "EVar", "id": 0},
                            {"kind": "EApp", "fn": 1, "args": [{"kind": "EVar", "id": 3}]},
                        ],
                    },
                    "rhs": {
                        "kind": "EApp",
                        "fn": 0,
                        "args": [
                            {"kind": "EVar", "id": 1},
                            {"kind": "EApp", "fn": 1, "args": [{"kind": "EVar", "id": 3}]},
                        ],
                    },
                },
            },
            "summary": "frameIdx1 = frameIdx2 -> read(dst, slot_off(frameIdx2)) = read(old_dst, slot_off(frameIdx2))",
        },
    ]

    bb_cnf, bb_meta = _bitblast_u8_payload_bound()
    raw_specs.append({
        "obligation_id": "first_slice.framing_payload_bitblast_u8",
        "source_path": FIRST_SLICE_HF.as_posix(),
        "source_line": _locate_line(first_text, "requires payloadLen <= 4", str(FIRST_SLICE_HF)),
        "source_sha256": first_sha,
        "dependency_sha256": first_dep_sha,
        "width_bounds": [
            {"var": 0, "name": "payload_len", "width": "W_u8", "lo": 0, "hi": 255},
        ],
        "obligation": {
            "kind": "QFSAT",
            "cnf": [[[v, b] for v, b in cl] for cl in bb_cnf],
        },
        "summary": "bit-blasted u8 residual: payload_len <= 4 -> 4 + payload_len <= 8",
    })

    records: list[dict[str, object]] = []
    for spec in raw_specs:
        obl = cast("dict[str, object]", spec["obligation"])
        kind = str(obl["kind"])
        if kind == "QFLIA":
            cert = synthesize_farkas_cert(
                cast("list[dict[str, object]]", obl["premises"]),
                cast("dict[str, object]", obl["goal"]),
            )
        elif kind == "QFEUF":
            cert = synthesize_congruence_cert(
                cast("list[dict[str, object]]", obl["premises"]),
                cast("dict[str, object]", obl["goal"]),
            )
        elif kind == "QFSAT":
            cert = synthesize_rup_cert(bb_cnf)
        else:
            raise ValueError(f"unsupported obligation kind: {kind!r}")
        if cert is None or not check_qf_cert_py(obl, cert):
            raise RuntimeError(f"failed to synthesize valid certificate for {spec['obligation_id']}")

        encoding_sha = _canonical_sha256({
            "obligation": obl,
            "width_bounds": spec["width_bounds"],
        })
        cert_bytes = len(_canonical_json_bytes(cert))
        records.append({
            "schema": 1,
            "obligation_id": spec["obligation_id"],
            "source_path": spec["source_path"],
            "source_line": spec["source_line"],
            "source_sha256": spec["source_sha256"],
            "dependency_sha256": spec["dependency_sha256"],
            "encoding_sha256": encoding_sha,
            "width_bounds": spec["width_bounds"],
            "obligation": obl,
            "certificate": cert,
            "certificate_bytes": cert_bytes,
            "checker_unit_sha256": checker_sha,
            "summary": spec["summary"],
        })

    out_of_fragment: list[dict[str, object]] = [
        {
            "obligation_id": "first_slice.quantified_frame_forall",
            "source_path": FIRST_SLICE_HF.as_posix(),
            "source_line": _locate_line(first_text, "ensures (forall (usize i) =>", str(FIRST_SLICE_HF)),
            "source_sha256": first_sha,
            "out_of_fragment_reason": "quantified_universal_span_invariant",
            "status": "out_of_fragment",
        },
        {
            "obligation_id": "copy_service.wrapping_stride_arithmetic",
            "source_path": COPY_SERVICE_HF.as_posix(),
            "source_line": _locate_line(copy_text, "let raw = (produced.WrappingSub(consumed)) & 0xFFu32;", str(COPY_SERVICE_HF)),
            "source_sha256": copy_sha,
            "out_of_fragment_reason": "nonlinear_multiplication_and_bitwise_wrapping",
            "status": "out_of_fragment",
        },
    ]
    return records, out_of_fragment, bb_meta


# =====================================================================
# External Solver Probing & License Metadata Screening
# =====================================================================


def _probe_external_solver(name: str) -> dict[str, object]:
    resolved = shutil.which(name)
    if resolved is None:
        return {
            "solver": name,
            "available": False,
            "path": None,
            "status": "unavailable",
            "version": None,
        }
    version_text: str | None = None
    try:
        proc = subprocess.run(
            [resolved, "--version"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=5,
        )
        raw = (proc.stdout or proc.stderr).strip().splitlines()
        if proc.returncode == 0 and raw:
            version_text = raw[0].strip()
    except (OSError, subprocess.SubprocessError):
        version_text = None
    return {
        "solver": name,
        "available": True,
        "path": resolved,
        "status": "probed_unpinned",
        "version": version_text,
    }


def probe_external_solvers() -> dict[str, dict[str, object]]:
    """Probe optional host SMT executables honestly without fabricating runs."""
    return {
        name: _probe_external_solver(name)
        for name in ("cvc5", "z3", "carcara", "ethos")
    }


def audit_solver_license_metadata(metadata: Mapping[str, object]) -> list[str]:
    """Refuse CeCILL-C (`SMTCoq`) and GPL/LGPL/AGPL (`CLN`/`GLPK`) closures."""
    serialized = json.dumps(metadata, sort_keys=True).lower()
    return [
        f"prohibited license or excluded dependency token: {token}"
        for token in _PROHIBITED_LICENSE_TOKENS
        if token in serialized
    ]


# =====================================================================
# Standalone Rocq 9.3.0 Search-Off Replay & Cold/Warm Timing
# =====================================================================


def _sanitize_ident(raw: str) -> str:
    return "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in raw)


def _emit_replay_gallina(
    records: Sequence[Mapping[str, object]],
    *,
    module_name: str = "SmtReplay",
) -> tuple[str, list[str]]:
    lines = [
        "(* SPDX-License-Identifier: Apache-2.0 *)",
        "From Stdlib Require Import Lists.List ZArith.ZArith.",
        "Import ListNotations.",
        "Require Import smt_reflect.",
        "Import SmtReflect.",
        "",
        "Open Scope Z_scope.",
        "",
        f"Module {module_name}.",
        "",
    ]
    theorems: list[str] = []
    for rec in records:
        ident = _sanitize_ident(str(rec["obligation_id"]))
        obl = cast("dict[str, object]", rec["obligation"])
        cert = cast("dict[str, object]", rec["certificate"])
        kind = str(obl["kind"])
        obl_g = _gallina_obligation(obl)
        cert_g = _gallina_cert(cert)

        if kind == "QFLIA":
            lemma_name = f"replay_{ident}"
            theorems.append(lemma_name)
            premises_g = _gallina_list([_gallina_lin_expr(p) for p in cast("list[dict[str, object]]", obl["premises"])])
            goal_g = _gallina_lin_expr(cast("dict[str, object]", obl["goal"]))
            weights_g = _gallina_list([_z_lit(int(w)) for w in cast("list[int]", cert["weights"])])
            lines.extend([
                f"Theorem {lemma_name} : forall env,",
                f"  Forall (eval_ineq env) {premises_g} ->",
                f"  eval_ineq env {goal_g}.",
                "Proof.",
                f"  intros env Hprem. eapply check_farkas_cert_sound with (cert := {weights_g}); [| exact Hprem].",
                "  vm_compute. reflexivity.",
                "Qed.",
                "",
            ])
        elif kind == "QFEUF":
            lemma_name = f"replay_{ident}"
            theorems.append(lemma_name)
            premises_g = _gallina_list([_gallina_euf_atom(p) for p in cast("list[dict[str, object]]", obl["premises"])])
            goal_g = _gallina_euf_atom(cast("dict[str, object]", obl["goal"]))
            proof_g = _gallina_congr_cert(cast("dict[str, object]", cert["proof"]))
            lines.extend([
                f"Theorem {lemma_name} : forall venv fenv,",
                f"  Forall (eval_euf_atom venv fenv) {premises_g} ->",
                f"  eval_euf_atom venv fenv {goal_g}.",
                "Proof.",
                f"  intros venv fenv Hprem. eapply check_congruence_cert_sound with (cert := {proof_g}); [| exact Hprem].",
                "  vm_compute. reflexivity.",
                "Qed.",
                "",
            ])
        elif kind == "QFSAT":
            lemma_name = f"replay_{ident}"
            theorems.append(lemma_name)
            clauses_g = _gallina_list([_gallina_clause(c) for c in cast("list[list[list[object]]]", obl["cnf"])])
            steps_g = _gallina_list([_gallina_rup_step(s) for s in cast("list[dict[str, object]]", cert["steps"])])
            lines.extend([
                f"Theorem {lemma_name} : forall rho,",
                f"  eval_cnf rho {clauses_g} = true -> False.",
                "Proof.",
                f"  intros rho Hcnf. eapply check_rup_cert_sound with (cert := {steps_g}); [| exact Hcnf].",
                "  vm_compute. reflexivity.",
                "Qed.",
                "",
            ])
        else:
            raise ValueError(f"unsupported obligation kind: {kind!r}")

        unified_name = f"replay_qf_{ident}"
        theorems.append(unified_name)
        lines.extend([
            f"Theorem {unified_name} : forall zenv fenv benv,",
            f"  eval_qf_obligation zenv fenv benv {obl_g}.",
            "Proof.",
            f"  intros zenv fenv benv. eapply check_qf_cert_sound with (cert := {cert_g}).",
            "  vm_compute. reflexivity.",
            "Qed.",
            "",
        ])

    lines.extend([f"End {module_name}.", ""])
    return "\n".join(lines), theorems


def _compile_and_audit_replay_unit(
    work_dir: Path,
    unit_stem: str,
    records: Sequence[Mapping[str, object]],
    *,
    module_name: str,
    active_compiler: Sequence[str],
    compile_cache: Path,
) -> tuple[list[str], int]:
    replay_src, replay_theorems = _emit_replay_gallina(records, module_name=module_name)
    solver_ledger.check_kernel_profile(replay_src)
    if solver_ledger.ledger(replay_src):
        raise ValueError(f"generated {module_name} unit must declare zero solver axioms")
    replay_bytes = replay_src.encode("utf-8")
    all_refs = [f"SmtReflect.{t}" for t in SMT_REFLECT_THEOREMS] + [f"{module_name}.{t}" for t in replay_theorems]
    audit_lines = [f"Require Import smt_reflect {unit_stem}."]
    audit_lines.extend(f"Print Assumptions {ref}." for ref in all_refs)
    audit_bytes = ("\n".join(audit_lines) + "\n").encode("utf-8")
    rep_proc = rocq_cache.compile_cached_unit(
        work_dir,
        f"{unit_stem}.v",
        replay_bytes,
        compiler=active_compiler,
        cache_dir=compile_cache,
    )
    if rep_proc.returncode != 0:
        detail = (rep_proc.stderr or rep_proc.stdout).strip()
        raise RuntimeError(f"{unit_stem} compilation failed: {detail}")
    aud_proc = rocq_cache.compile_cached_unit(
        work_dir,
        f"Audit{unit_stem}.v",
        audit_bytes,
        compiler=active_compiler,
        cache_dir=compile_cache,
    )
    if aud_proc.returncode != 0:
        detail = (aud_proc.stderr or aud_proc.stdout).strip()
        raise RuntimeError(f"Audit{unit_stem} compilation failed: {detail}")
    solver_ledger.audit(aud_proc.stdout, len(all_refs), module_name, ())
    return replay_theorems, len(replay_bytes)


def _run_rocq_replay_timed(
    root: Path,
    records: Sequence[Mapping[str, object]],
    *,
    compiler: Sequence[str] | None = None,
    use_persistent_cache: bool = False,
) -> dict[str, object]:
    smt_reflect_path = root / SMT_REFLECT_V
    smt_reflect_src = smt_reflect_path.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(smt_reflect_src)
    if solver_ledger.ledger(smt_reflect_src):
        raise ValueError("tools/rocq/smt_reflect.v must declare zero solver axioms")

    active_compiler = [*proofenv.rocq_command(), "-q"] if compiler is None else list(compiler)
    solver_ledger.check_prover_flags(active_compiler)
    smt_reflect_bytes = smt_reflect_src.encode("utf-8")

    def execute_once(support_cache: Path, compile_cache: Path, chk_cache: Path) -> tuple[float, list[str], list[str], int]:
        with tempfile.TemporaryDirectory(prefix="holdfast-smt-replay-") as tmp:
            work_dir = Path(tmp)
            t0 = time.perf_counter()
            rocq_cache.materialize_units(
                work_dir,
                [("smt_reflect.v", smt_reflect_bytes)],
                compiler=active_compiler,
                cache_dir=support_cache,
            )
            replay_theorems, replay_len = _compile_and_audit_replay_unit(
                work_dir,
                "ReplaySmtObligations",
                records,
                module_name="SmtReplay",
                active_compiler=active_compiler,
                compile_cache=compile_cache,
            )
            axioms = rocq_cache.check_kernel(
                work_dir,
                ["smt_reflect", "ReplaySmtObligations"],
                allowed_axioms=(),
                cache_dir=chk_cache,
            )
            elapsed = time.perf_counter() - t0
            return elapsed, axioms, replay_theorems, replay_len

    with tempfile.TemporaryDirectory(prefix="holdfast-smt-cache-") as cache_root_str:
        cache_root = Path(cache_root_str)
        s_cache = rocq_cache.support_cache_root() or (cache_root / "support")
        if use_persistent_cache:
            c_cache = rocq_cache.compile_cache_root() or (cache_root / "compile")
            k_cache = rocq_cache.rocqchk_cache_root() or (cache_root / "rocqchk")
            cold_seconds, cold_axioms, replay_theorems, replay_len = execute_once(s_cache, c_cache, k_cache)
            warm_seconds = cold_seconds
            warm_axioms = cold_axioms
        else:
            c_cache = cache_root / "compile"
            k_cache = cache_root / "rocqchk"
            cold_seconds, cold_axioms, replay_theorems, replay_len = execute_once(s_cache, c_cache, k_cache)
            warm_seconds, warm_axioms, _, _ = execute_once(s_cache, c_cache, k_cache)

    return {
        "replayed": True,
        "search_disabled": True,
        "zero_axioms": not cold_axioms and not warm_axioms,
        "reported_axioms": cold_axioms,
        "cold_replay_seconds": round(cold_seconds, 6),
        "warm_replay_seconds": round(warm_seconds, 6),
        "audited_smt_reflect_theorems": list(SMT_REFLECT_THEOREMS),
        "audited_replay_theorems": replay_theorems,
        "replay_gallina_bytes": replay_len,
    }


def _run_batched_rocq_replay_timed(
    root: Path,
    records: Sequence[Mapping[str, object]],
    farkas_rec: Mapping[str, object],
    rup_rec: Mapping[str, object],
    *,
    compiler: Sequence[str] | None = None,
) -> tuple[dict[str, object], tuple[float, float], tuple[float, float]]:
    """Run full, Farkas-only, and RUP-only replay in one cold+warm Rocq/rocqchk session."""
    smt_reflect_path = root / SMT_REFLECT_V
    smt_reflect_src = smt_reflect_path.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(smt_reflect_src)
    if solver_ledger.ledger(smt_reflect_src):
        raise ValueError("tools/rocq/smt_reflect.v must declare zero solver axioms")

    active_compiler = [*proofenv.rocq_command(), "-q"] if compiler is None else list(compiler)
    solver_ledger.check_prover_flags(active_compiler)
    smt_reflect_bytes = smt_reflect_src.encode("utf-8")

    def execute_pass(
        support_cache: Path, compile_cache: Path, chk_cache: Path,
    ) -> tuple[list[str], float, float, float, list[str], int]:
        with tempfile.TemporaryDirectory(prefix="holdfast-smt-batch-") as tmp:
            work_dir = Path(tmp)
            t_start = time.perf_counter()
            rocq_cache.materialize_units(
                work_dir,
                [("smt_reflect.v", smt_reflect_bytes)],
                compiler=active_compiler,
                cache_dir=support_cache,
            )
            t_mat = time.perf_counter() - t_start

            t_full0 = time.perf_counter()
            replay_theorems, replay_len = _compile_and_audit_replay_unit(
                work_dir,
                "ReplaySmtObligations",
                records,
                module_name="SmtReplay",
                active_compiler=active_compiler,
                compile_cache=compile_cache,
            )
            t_full = time.perf_counter() - t_full0

            t_farkas0 = time.perf_counter()
            _compile_and_audit_replay_unit(
                work_dir,
                "ReplaySmtFarkas",
                [farkas_rec],
                module_name="SmtReplayFarkas",
                active_compiler=active_compiler,
                compile_cache=compile_cache,
            )
            t_farkas = time.perf_counter() - t_farkas0

            t_rup0 = time.perf_counter()
            _compile_and_audit_replay_unit(
                work_dir,
                "ReplaySmtRup",
                [rup_rec],
                module_name="SmtReplayRup",
                active_compiler=active_compiler,
                compile_cache=compile_cache,
            )
            t_rup = time.perf_counter() - t_rup0

            t_chk0 = time.perf_counter()
            axioms = rocq_cache.check_kernel(
                work_dir,
                ["smt_reflect", "ReplaySmtObligations", "ReplaySmtFarkas", "ReplaySmtRup"],
                allowed_axioms=(),
                cache_dir=chk_cache,
            )
            t_chk = time.perf_counter() - t_chk0

            full_seconds = max(1e-6, t_mat + t_full + t_chk)
            farkas_seconds = max(1e-6, t_farkas + t_chk)
            rup_seconds = max(1e-6, t_rup + t_chk)
            return axioms, full_seconds, farkas_seconds, rup_seconds, replay_theorems, replay_len

    with tempfile.TemporaryDirectory(prefix="holdfast-smt-cache-") as cache_root_str:
        cache_root = Path(cache_root_str)
        s_cache = rocq_cache.support_cache_root() or (cache_root / "support")
        c_cache = cache_root / "compile"
        k_cache = cache_root / "rocqchk"
        cold_axioms, cold_full, cold_farkas, cold_rup, replay_theorems, replay_len = execute_pass(
            s_cache, c_cache, k_cache,
        )
        warm_axioms, warm_full, warm_farkas, warm_rup, _, _ = execute_pass(
            s_cache, c_cache, k_cache,
        )

    rocq_replay: dict[str, object] = {
        "replayed": True,
        "search_disabled": True,
        "zero_axioms": not cold_axioms and not warm_axioms,
        "reported_axioms": cold_axioms,
        "cold_replay_seconds": round(cold_full, 6),
        "warm_replay_seconds": round(warm_full, 6),
        "audited_smt_reflect_theorems": list(SMT_REFLECT_THEOREMS),
        "audited_replay_theorems": replay_theorems,
        "replay_gallina_bytes": replay_len,
    }
    return rocq_replay, (round(cold_farkas, 6), round(warm_farkas, 6)), (round(cold_rup, 6), round(warm_rup, 6))


def _measure_single_obligation_replay(
    root: Path,
    rec: Mapping[str, object],
    *,
    compiler: Sequence[str] | None = None,
) -> tuple[float, float]:
    timed = _run_rocq_replay_timed(root, [rec], compiler=compiler)
    return (
        float(cast("float", timed["cold_replay_seconds"])),
        float(cast("float", timed["warm_replay_seconds"])),
    )


# =====================================================================
# Bundle Verification & 6 Negative Controls
# =====================================================================


def _validate_record_bindings(
    root: Path,
    rec: Mapping[str, object],
    expected_deps: Mapping[str, Mapping[str, object]],
) -> list[str]:
    reasons: list[str] = []
    if rec.get("schema") != 1:
        reasons.append(f"unexpected schema version: {rec.get('schema')!r}")

    source_path_rel = str(rec.get("source_path", ""))
    source_path = root / source_path_rel
    if not source_path_rel or not source_path.is_file():
        reasons.append(f"missing source_path: {source_path_rel!r}")
    elif file_sha256(source_path) != rec.get("source_sha256"):
        reasons.append("source_sha256 mismatch")

    checker_path = root / SMT_REFLECT_V
    if not checker_path.is_file() or file_sha256(checker_path) != rec.get("checker_unit_sha256"):
        reasons.append("checker_unit_sha256 mismatch")

    dep_key = "first_slice" if source_path_rel == FIRST_SLICE_HF.as_posix() else (
        "copy_service" if source_path_rel == COPY_SERVICE_HF.as_posix() else ""
    )
    if not dep_key or _canonical_sha256(expected_deps[dep_key]) != rec.get("dependency_sha256"):
        reasons.append("dependency_sha256 mismatch")

    obl = rec.get("obligation")
    width_bounds = rec.get("width_bounds")
    cert = rec.get("certificate")
    if not isinstance(obl, dict) or not isinstance(width_bounds, list) or not isinstance(cert, dict):
        reasons.append("malformed obligation, width_bounds, or certificate")
        return reasons

    for entry in width_bounds:
        if not isinstance(entry, dict):
            reasons.append("malformed width_bounds entry")
            break
        wname = str(entry.get("width", ""))
        if wname not in WIDTH_RANGES:
            reasons.append(f"unknown IntWidth: {wname!r}")
            break
        expected_lo, expected_hi = WIDTH_RANGES[wname]
        if entry.get("lo") != expected_lo or entry.get("hi") != expected_hi:
            reasons.append(f"altered width range for {wname}")
            break

    expected_enc_sha = _canonical_sha256({"obligation": obl, "width_bounds": width_bounds})
    if expected_enc_sha != rec.get("encoding_sha256"):
        reasons.append("encoding_sha256 mismatch")

    if cert.get("kind") not in _SUPPORTED_CERT_KINDS:
        reasons.append(f"unsupported certificate rule/kind: {cert.get('kind')!r}")

    if len(_canonical_json_bytes(cert)) != rec.get("certificate_bytes"):
        reasons.append("certificate_bytes mismatch")

    if not reasons and not check_qf_cert_py(obl, cert):
        reasons.append("certificate failed reflective checker")

    return reasons


def replay_retained_bundle(
    root: Path,
    bundle_path: Path,
    *,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Replay a schema-1 retained SMT certificate bundle with search strictly off."""
    payload = json.loads(bundle_path.read_text(encoding="utf-8"))
    if not isinstance(payload, dict):
        raise TypeError("retained SMT bundle must be a JSON object")
    if payload.get("schema") != 1:
        return {
            "accepted": False,
            "search_disabled": True,
            "open_obligations": [],
            "refusal_reasons": {"bundle": [f"unsupported bundle schema: {payload.get('schema')!r}"]},
        }

    license_findings = audit_solver_license_metadata(
        cast("Mapping[str, object]", payload.get("license_metadata", {})),
    )
    raw_records = payload.get("obligations")
    if not isinstance(raw_records, list) or not raw_records:
        return {
            "accepted": False,
            "search_disabled": True,
            "open_obligations": [],
            "refusal_reasons": {"bundle": ["bundle contains no obligation records"]},
        }

    expected_deps = _dependency_context(root)
    open_obligations: list[str] = []
    refusal_reasons: dict[str, list[str]] = {}
    valid_records: list[dict[str, object]] = []

    for item in raw_records:
        if not isinstance(item, dict):
            open_obligations.append("<malformed>")
            refusal_reasons["<malformed>"] = ["non-object obligation record"]
            continue
        oid = str(item.get("obligation_id", "<unnamed>"))
        reasons = list(license_findings)
        reasons.extend(_validate_record_bindings(root, item, expected_deps))
        if reasons:
            open_obligations.append(oid)
            refusal_reasons[oid] = reasons
        else:
            valid_records.append(item)

    if open_obligations:
        return {
            "accepted": False,
            "search_disabled": True,
            "replayed_count": 0,
            "open_obligations": open_obligations,
            "refusal_reasons": refusal_reasons,
            "zero_axioms": False,
        }

    if replay_rocq:
        try:
            rocq_info = _run_rocq_replay_timed(root, valid_records, use_persistent_cache=True)
        except (RuntimeError, ValueError, subprocess.SubprocessError) as err:
            oids = [str(r["obligation_id"]) for r in valid_records]
            return {
                "accepted": False,
                "search_disabled": True,
                "replayed_count": 0,
                "open_obligations": oids,
                "refusal_reasons": {oid: [str(err)] for oid in oids},
                "zero_axioms": False,
            }
        return {
            "accepted": True,
            "search_disabled": True,
            "replayed_count": len(valid_records),
            "open_obligations": [],
            "refusal_reasons": {},
            **rocq_info,
        }

    return {
        "accepted": True,
        "search_disabled": True,
        "replayed_count": len(valid_records),
        "open_obligations": [],
        "refusal_reasons": {},
        "replayed": False,
        "zero_axioms": None,
    }


def _run_negative_controls(
    root: Path,
    records: Sequence[Mapping[str, object]],
    *,
    replay_rocq: bool,
) -> dict[str, dict[str, object]]:
    base_rec = dict(records[0])
    base_id = str(base_rec["obligation_id"])
    expected_deps = _dependency_context(root)

    # 1. false_neighbor_goal: payload_len <= 4 cannot prove payload_len <= 3
    false_premises: list[dict[str, object]] = [
        {"const": -4, "terms": [[0, 1]]},
        {"const": 0, "terms": [[0, -1]]},
    ]
    false_goal: dict[str, object] = {"const": -3, "terms": [[0, 1]]}
    false_obl: dict[str, object] = {
        "kind": "QFLIA",
        "premises": false_premises,
        "goal": false_goal,
    }
    synth_false = synthesize_farkas_cert(false_premises, false_goal)
    old_cert_on_false = check_qf_cert_py(false_obl, cast("dict[str, object]", base_rec["certificate"]))
    rocq_refused_false = True
    if replay_rocq:
        bad_rec = dict(base_rec)
        bad_rec["obligation"] = false_obl
        try:
            _run_rocq_replay_timed(root, [bad_rec])
            rocq_refused_false = False
        except (RuntimeError, ValueError):
            rocq_refused_false = True
    neg_false: dict[str, object] = {
        "refused": synth_false is None and not old_cert_on_false and rocq_refused_false,
        "obligation_open": True,
        "obligation_id": base_id,
        "reason": "satisfiable_false_neighbor_goal",
    }

    # 2. altered_bound_or_width: alter width from W_u8 to W_u16 & alter bound constant
    altered_rec = json.loads(json.dumps(base_rec))
    altered_rec["width_bounds"][0]["width"] = "W_u16"
    altered_rec["obligation"]["goal"]["const"] = -3
    altered_reasons = _validate_record_bindings(root, altered_rec, expected_deps)
    neg_altered: dict[str, object] = {
        "refused": bool(altered_reasons),
        "obligation_open": True,
        "obligation_id": base_id,
        "reasons": altered_reasons,
    }

    # 3. changed_dependency_same_goal_text: mutate dependency snapshot while keeping goal identical
    stale_dep_rec = json.loads(json.dumps(base_rec))
    stale_dep_rec["dependency_sha256"] = _canonical_sha256({"mutated_min_dst_bytes": 16})
    stale_reasons = _validate_record_bindings(root, stale_dep_rec, expected_deps)
    neg_changed_dep: dict[str, object] = {
        "refused": bool(stale_reasons),
        "obligation_open": True,
        "obligation_id": base_id,
        "reasons": stale_reasons,
    }

    # 4. unsupported_rule_or_hole: unknown rule and Admitted hole in Gallina
    hole_rec = json.loads(json.dumps(base_rec))
    hole_rec["certificate"] = {"kind": "CertMagicOracle", "rule": "unsafe_hole"}
    hole_reasons = _validate_record_bindings(root, hole_rec, expected_deps)
    admitted_rejected = False
    try:
        solver_ledger.ledger("Theorem hole : False. Proof. Admitted.")
    except ValueError:
        admitted_rejected = True
    neg_unsupported: dict[str, object] = {
        "refused": bool(hole_reasons) and admitted_rejected,
        "obligation_open": True,
        "obligation_id": base_id,
        "reasons": hole_reasons,
        "admitted_rejected": admitted_rejected,
    }

    # 5. timed_out_search: max_steps=0 leaves obligation open without fabricating certificate
    timed_out = False
    try:
        synthesize_farkas_cert(
            cast("list[dict[str, object]]", cast("dict[str, object]", base_rec["obligation"])["premises"]),
            cast("dict[str, object]", cast("dict[str, object]", base_rec["obligation"])["goal"]),
            max_steps=0,
        )
    except SearchTimeoutError:
        timed_out = True
    neg_timeout: dict[str, object] = {
        "refused": timed_out,
        "obligation_open": True,
        "obligation_id": base_id,
        "status": "timed_out" if timed_out else "unexpected_success",
    }

    # 6. prohibited_license_metadata: CeCILL-C SMTCoq and GPL CLN/GLPK must be refused
    smtcoq_findings = audit_solver_license_metadata({"checker": "SMTCoq", "license": "CeCILL-C"})
    gpl_findings = audit_solver_license_metadata({"solver": "cvc5", "optional_deps": ["CLN", "GLPK"], "license": "GPL-3.0"})
    neg_license: dict[str, object] = {
        "refused": bool(smtcoq_findings) and bool(gpl_findings),
        "obligation_open": True,
        "smtcoq_findings": smtcoq_findings,
        "gpl_findings": gpl_findings,
    }

    controls: dict[str, dict[str, object]] = {
        "false_neighbor_goal": neg_false,
        "altered_bound_or_width": neg_altered,
        "changed_dependency_same_goal_text": neg_changed_dep,
        "unsupported_rule_or_hole": neg_unsupported,
        "timed_out_search": neg_timeout,
        "prohibited_license_metadata": neg_license,
    }
    for name, outcome in controls.items():
        if not outcome.get("refused"):
            raise RuntimeError(f"negative control {name!r} failed to refuse: {outcome}")
    return controls


def qualify_smt_trial(root: Path, *, replay_rocq: bool = True) -> dict[str, object]:
    """Run the Q25fe reflective SMT trial, negative controls, and Rocq replay."""
    records, out_of_fragment, bb_meta = _freeze_obligations(root)
    external_solvers = probe_external_solvers()

    license_metadata: dict[str, object] = {
        "checker": "HoldFast SmtReflect",
        "checker_license": "Apache-2.0",
        "host_driver_license": "Apache-2.0",
        "excluded_closures": ["SMTCoq (CeCILL-C)", "CLN (GPL)", "GLPK (GPL)"],
        "planned_upstream_pins": [
            "cvc5 (BSD-3-Clause, CLN/GLPK disabled)",
            "Carcara (Apache-2.0)",
            "Ethos (BSD-3-Clause)",
        ],
    }
    clean_meta = {
        "checker": license_metadata["checker"],
        "license": "Apache-2.0",
        "optional_deps": [],
    }
    if audit_solver_license_metadata(clean_meta):
        raise RuntimeError("clean-room Apache-2.0 metadata unexpectedly tripped license audit")

    farkas_rec = next(r for r in records if r["obligation_id"] == "first_slice.framing_payload_bound")
    rup_rec = next(r for r in records if r["obligation_id"] == "first_slice.framing_payload_bitblast_u8")
    if replay_rocq:
        rocq_replay, (farkas_cold, farkas_warm), (rup_cold, rup_warm) = _run_batched_rocq_replay_timed(
            root, records, farkas_rec, rup_rec,
        )
    else:
        farkas_cold = 0.0
        farkas_warm = 0.0
        rup_cold = 0.0
        rup_warm = 0.0
        rocq_replay = {
            "replayed": False,
            "search_disabled": True,
            "zero_axioms": None,
            "reported_axioms": [],
            "cold_replay_seconds": 0.0,
            "warm_replay_seconds": 0.0,
            "audited_smt_reflect_theorems": list(SMT_REFLECT_THEOREMS),
            "audited_replay_theorems": [],
            "replay_gallina_bytes": 0,
        }

    bitblast_comparison: dict[str, object] = {
        "equivalent_bound": bb_meta["equivalent_bound"],
        "farkas_lia": {
            "obligation_id": farkas_rec["obligation_id"],
            "certificate_bytes": farkas_rec["certificate_bytes"],
            "cold_replay_seconds": farkas_cold,
            "warm_replay_seconds": farkas_warm,
        },
        "bitblast_rup": {
            "obligation_id": rup_rec["obligation_id"],
            "var_count": bb_meta["var_count"],
            "clause_count": bb_meta["clause_count"],
            "certificate_bytes": rup_rec["certificate_bytes"],
            "cold_replay_seconds": rup_cold,
            "warm_replay_seconds": rup_warm,
        },
    }

    negative_controls = _run_negative_controls(root, records, replay_rocq=replay_rocq)

    return {
        "schema": 1,
        "trial": "Q25fe",
        "decision": "pending-external-solver-pin",
        "production_admission": False,
        "external_blockers": [
            "Pin upstream GPL-free BSD-3-Clause cvc5 executable (CLN/GLPK disabled)",
            "Pin upstream Apache-2.0 Carcara Alethe elaborator/checker binary",
            "Pin upstream BSD-3-Clause Ethos CPC checker binary",
        ],
        "checker_unit": SMT_REFLECT_V.as_posix(),
        "checker_unit_sha256": file_sha256(root / SMT_REFLECT_V),
        "license_metadata": clean_meta,
        "license_policy": license_metadata,
        "external_solvers": external_solvers,
        "obligations": records,
        "out_of_fragment": out_of_fragment,
        "counts": {
            "discharged_in_fragment": len(records),
            "out_of_fragment": len(out_of_fragment),
            "negative_controls_refused": len(negative_controls),
        },
        "bitblast_comparison": bitblast_comparison,
        "rocq_replay": rocq_replay,
        "negative_controls": negative_controls,
    }


def main(argv: list[str] | None = None) -> int:
    """CLI entry point for Q25fe reflective SMT trial qualification and bundle replay."""
    ap = argparse.ArgumentParser(description="Q25fe reflective SMT certificate trial and offline replay")
    ap.add_argument("--no-rocq", action="store_true", help="Skip live Rocq 9.3.0 / rocqchk replay")
    ap.add_argument("--output", type=Path, default=None, help="Write JSON trial report / retained bundle to PATH")
    ap.add_argument("--verify-bundle", type=Path, default=None, help="Offline-replay a retained schema-1 JSON bundle")
    args = ap.parse_args(argv)

    root = corpus.find_root()
    replay_rocq = not args.no_rocq
    if args.verify_bundle is not None:
        result: dict[str, object] = replay_retained_bundle(root, args.verify_bundle, replay_rocq=replay_rocq)
        exit_code = 0 if result.get("accepted") is True else 1
    else:
        result = qualify_smt_trial(root, replay_rocq=replay_rocq)
        exit_code = 0

    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8", newline="\n")
    sys.stdout.write(rendered)
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
