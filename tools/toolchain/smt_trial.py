# SPDX-License-Identifier: Apache-2.0
"""Q25fe clean-room reflective SMT certificate trial and offline replay driver.

Freezes representative quantifier-free obligations from committed HoldFast
sources, synthesizes untrusted certificates (Farkas LIA, EUF congruence, and
LRAT-style RUP clausal refutations), binds each obligation in a schema-1 JSON
record, and replays all discharged theorems offline with search disabled under
Rocq (`Print Assumptions` + `rocqchk`).

Contract owners:
- [Certificate-producing SMT](../../docs/assurance/verification-strategy.md#certificate-producing-smt)
- [SMT solver trial](../../docs/assurance/workflow-contract.md#smt-solver-trial)
- [Q25fe](../../docs/assurance/completion-log.md#q25fe-trial-certificate-producing-smt-on-release-obligations)
- [Reflective checker](../rocq/smt_reflect.v)
"""

from __future__ import annotations

import argparse
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import defaultdict, deque
from collections.abc import Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Final, cast

from toolchain import corpus, proofenv, rocq_cache, solver_ledger
from toolchain.hashing import file_sha256, inner_worker_budget, sha256_bytes

SMT_REFLECT_V: Final = Path("tools/rocq/smt_reflect.v")
FIRST_SLICE_HF: Final = Path("examples/first_slice.hf")
COPY_SERVICE_HF: Final = Path("examples/copy_service.hf")

DEFAULT_WSL_SMT_BIN_DIR: Final = Path("/root/build/tools/smt/bin")
DEFAULT_WSL_Z3_BIN_DIR: Final = Path("/root/z3-5.3.3/bin")
DEFAULT_WSL_CPC_EO: Final = Path("/root/build/tools/smt/cvc5-proof-defs/proofs/eo/cpc/Cpc.eo")
DEFAULT_WSL_RARE_FILE: Final = Path("/root/build/tools/smt/cvc5-1.4.2-qf.rare")

PINNED_SMT_TOOLS: Final[dict[str, dict[str, str]]] = {
    "cvc5": {
        "version": "1.4.2",
        "license": "BSD-3-Clause",
        "expected_sha256": "1808ca9bfefec9dd4a857452a3b020d433bb1907894fe00aa7999338a22ae01d",
    },
    "carcara": {
        "version": "1.1.0",
        "license": "Apache-2.0",
        "expected_sha256": "4f94a271b9235da2fdf840689ef82ec9f2f209600e81be8d6a4efead53fbe33b",
    },
    "ethos": {
        "version": "0.2.5",
        "license": "BSD-3-Clause",
        "expected_sha256": "982e9afd04686abdb3456797939b5a02e0b7b3728a63a9e9ae9a8980f8be9152",
    },
    "z3": {
        "version": "5.3.3",
        "license": "MIT",
        "expected_sha256": "7b0f9d01672be3bcc973de8081d38df7156b019231f7681d3e1e7f5cfdbac29c",
    },
}

SMT_REFLECT_THEOREMS: Final[tuple[str, ...]] = (
    "width_bounds_sound",
    "width_bounds_lin_sound",
    "check_farkas_cert_sound",
    "farkas_refuses_satisfiable_goal",
    "check_congruence_cert_sound",
    "check_rup_cert_sound",
    "rup_refuses_satisfiable_cnf",
    "check_theory_lemma_sound",
    "check_cdcl_cert_sound",
    "check_bv_rup_cert_sound",
    "bv_rup_refuses_satisfiable_pred",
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
    "CertCdcl",
    "CertBvRup",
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


def _gallina_theory_atom(atom: Mapping[str, object]) -> str:
    kind = str(atom["kind"])
    if kind == "AtomLin":
        return f"(AtomLin {_gallina_lin_expr(cast('dict[str, object]', atom['ineq']))})"
    if kind == "AtomEq":
        return f"(AtomEq {_gallina_euf_atom(cast('dict[str, object]', atom['atom']))})"
    raise ValueError(f"unsupported TheoryAtom kind: {kind!r}")


def _gallina_theory_witness(witness: Mapping[str, object]) -> str:
    kind = str(witness["kind"])
    if kind == "TWFarkas":
        weights = [_z_lit(int(w)) for w in cast("list[int]", witness["weights"])]
        return f"(TWFarkas {_gallina_list(weights)})"
    if kind == "TWEuf":
        pos = int(cast("int", witness["target_pos"]))
        proof = _gallina_congr_cert(cast("dict[str, object]", witness["proof"]))
        return f"(TWEuf {pos}%nat {proof})"
    raise ValueError(f"unsupported TheoryWitness kind: {kind!r}")


def _gallina_cdcl_cert(cert: Mapping[str, object]) -> str:
    lemmas = []
    for lm in cast("list[dict[str, object]]", cert["lemmas"]):
        cl_g = _gallina_clause(cast("list[list[object]]", lm["clause"]))
        wit_g = _gallina_theory_witness(cast("dict[str, object]", lm["witness"]))
        lemmas.append(f"(mkTheoryLemma {cl_g} {wit_g})")
    steps = [_gallina_rup_step(s) for s in cast("list[dict[str, object]]", cert["rup"])]
    return f"(mkCdclCert {_gallina_list(lemmas)} {_gallina_list(steps)})"


def _gallina_bv_expr(expr: Mapping[str, object]) -> str:
    kind = str(expr["kind"])
    if kind == "BVVar":
        return f"(BVVar {int(cast('int', expr['id']))}%nat)"
    if kind == "BVConst":
        return f"(BVConst {int(cast('int', expr['val']))}%N)"
    if kind in {"BVAdd", "BVSub", "BVAnd", "BVOr", "BVXor"}:
        e1 = _gallina_bv_expr(cast("dict[str, object]", expr["e1"]))
        e2 = _gallina_bv_expr(cast("dict[str, object]", expr["e2"]))
        return f"({kind} {e1} {e2})"
    raise ValueError(f"unsupported BVExpr kind: {kind!r}")


def _gallina_bv_pred(pred: Mapping[str, object]) -> str:
    kind = str(pred["kind"])
    if kind in {"BVUle", "BVUlt", "BVEq"}:
        e1 = _gallina_bv_expr(cast("dict[str, object]", pred["e1"]))
        e2 = _gallina_bv_expr(cast("dict[str, object]", pred["e2"]))
        return f"({kind} {e1} {e2})"
    if kind == "BVNot":
        return f"(BVNot {_gallina_bv_pred(cast('dict[str, object]', pred['sub']))})"
    if kind in {"BVImp", "BVConj"}:
        p1 = _gallina_bv_pred(cast("dict[str, object]", pred["p1"]))
        p2 = _gallina_bv_pred(cast("dict[str, object]", pred["p2"]))
        return f"({kind} {p1} {p2})"
    raise ValueError(f"unsupported BVPred kind: {kind!r}")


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
    if kind == "QFCdcl":
        atoms = [_gallina_theory_atom(a) for a in cast("list[dict[str, object]]", obl["atoms"])]
        clauses = [_gallina_clause(c) for c in cast("list[list[list[object]]]", obl["clauses"])]
        return f"(QFCdcl {_gallina_list(atoms)} {_gallina_list(clauses)})"
    if kind == "QFBV":
        width = int(cast("int", obl["width"]))
        pred = _gallina_bv_pred(cast("dict[str, object]", obl["pred"]))
        return f"(QFBV {width}%nat {pred})"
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
    if kind == "CertCdcl":
        return f"(CertCdcl {_gallina_cdcl_cert(cert)})"
    if kind == "CertBvRup":
        steps = [_gallina_rup_step(s) for s in cast("list[dict[str, object]]", cert["steps"])]
        return f"(CertBvRup {_gallina_list(steps)})"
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


def _prune_rup_hints(
    db: Sequence[tuple[int, Sequence[tuple[int, bool]]]],
    assumptions: Sequence[tuple[int, bool]],
    conflict_cid: int,
    raw_hints: Sequence[int],
    reasons: Mapping[int, tuple[int, tuple[int, ...]]],
) -> list[int]:
    """Prune forward-recorded unit-propagation hints down to the conflict cone."""
    db_map = dict(db)
    assumed_vars = {var for var, _ in assumptions}
    needed_cids: set[int] = {conflict_cid}
    queue: deque[int] = deque()
    for var, _ in db_map[conflict_cid]:
        if var not in assumed_vars and var in reasons:
            queue.append(var)
    seen_vars: set[int] = set()
    while queue:
        var = queue.popleft()
        if var in seen_vars or var not in reasons:
            continue
        seen_vars.add(var)
        cid, deps = reasons[var]
        needed_cids.add(cid)
        for dep in deps:
            if dep not in assumed_vars and dep not in seen_vars and dep in reasons:
                queue.append(dep)
    pruned: list[int] = []
    emitted: set[int] = set()
    for cid in raw_hints:
        if cid in needed_cids and cid not in emitted:
            pruned.append(cid)
            emitted.add(cid)
    return pruned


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
        reasons: dict[int, tuple[int, tuple[int, ...]]] = {}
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
                    return assign, _prune_rup_hints(db, assumptions, cid, hints, reasons)
                if len(unassigned) == 1:
                    uv, ub = unassigned[0]
                    assign[uv] = ub
                    reasons[uv] = (cid, tuple(lv for lv, _ in clause if lv != uv))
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


def synthesize_cdcl_cert(
    atoms: Sequence[Mapping[str, object]],
    clauses: Sequence[Sequence[Sequence[object]]],
    *,
    max_steps: int = 2048,
) -> dict[str, object] | None:
    """Synthesize pairwise/implication Farkas and EUF theory lemmas + RUP refutation."""
    lin_indices = [idx for idx, atom in enumerate(atoms) if atom.get("kind") == "AtomLin"]
    euf_indices = [idx for idx, atom in enumerate(atoms) if atom.get("kind") == "AtomEq"]
    lemmas: list[dict[str, object]] = []
    lemma_clauses: list[list[tuple[int, bool]]] = []

    def try_farkas_lemma(clause: list[tuple[int, bool]]) -> None:
        ineqs: list[dict[str, object]] = []
        for var_id, pos in clause:
            ineq = cast("dict[str, object]", atoms[var_id]["ineq"])
            if pos:
                ineqs.append({
                    "const": 1 - int(cast("int", ineq["const"])),
                    "terms": [[v, -c] for v, c in cast("list[list[int]]", ineq["terms"])],
                })
            else:
                ineqs.append(ineq)
        zero_goal: dict[str, object] = {"const": 0, "terms": []}
        # Check unsatisfiability of `ineqs` cleanly: synthesize_farkas_cert(ineqs[:-1], negated(ineqs[-1])).
        if not ineqs:
            return
        last = ineqs[-1]
        neg_last: dict[str, object] = {
            "const": 1 - int(cast("int", last["const"])),
            "terms": [[v, -c] for v, c in cast("list[list[int]]", last["terms"])],
        }
        fc = synthesize_farkas_cert(ineqs[:-1], neg_last, max_steps=64)
        if fc is None:
            _ = zero_goal
            return
        weights = cast("list[int]", fc["weights"])
        if _check_farkas_refutation_py(ineqs, weights):
            lemma_clauses.append(clause)
            lemmas.append({
                "clause": [[v, b] for v, b in clause],
                "witness": {"kind": "TWFarkas", "weights": weights},
            })

    # Try pairwise 2-literal theory lemmas across linear atoms (subsumptions & trichotomies).
    for i_idx, v1 in enumerate(lin_indices):
        for v2 in lin_indices[i_idx + 1 :]:
            for p1, p2 in ((True, True), (False, True), (True, False), (False, False)):
                try_farkas_lemma([(v1, p1), (v2, p2)])

    for target_v in euf_indices:
        prems = [cast("dict[str, object]", atoms[v]["atom"]) for v in euf_indices if v != target_v]
        goal = cast("dict[str, object]", atoms[target_v]["atom"])
        cc = synthesize_congruence_cert(prems, goal, max_steps=64)
        if cc is not None:
            clause = [(v, False) for v in euf_indices if v != target_v] + [(target_v, True)]
            target_pos = len(clause) - 1
            lemma_clauses.append(clause)
            lemmas.append({
                "clause": [[v, b] for v, b in clause],
                "witness": {"kind": "TWEuf", "target_pos": target_pos, "proof": cc["proof"]},
            })

    base_cnf = [[(int(cast("int", v)), bool(b)) for v, b in cl] for cl in clauses]
    rup = synthesize_rup_cert([*base_cnf, *lemma_clauses], max_steps=max_steps)
    if rup is None:
        return None
    return {
        "kind": "CertCdcl",
        "lemmas": lemmas,
        "rup": rup["steps"],
    }


def _bitblast_max_bv_var_expr(expr: Mapping[str, object]) -> int:
    kind = str(expr["kind"])
    if kind == "BVVar":
        return int(cast("int", expr["id"])) + 1
    if kind == "BVConst":
        return 0
    if kind in {"BVAdd", "BVSub", "BVAnd", "BVOr", "BVXor"}:
        return max(
            _bitblast_max_bv_var_expr(cast("dict[str, object]", expr["e1"])),
            _bitblast_max_bv_var_expr(cast("dict[str, object]", expr["e2"])),
        )
    raise ValueError(f"unsupported BVExpr kind: {kind!r}")


def _bitblast_max_bv_var_pred(pred: Mapping[str, object]) -> int:
    kind = str(pred["kind"])
    if kind in {"BVUle", "BVUlt", "BVEq"}:
        return max(
            _bitblast_max_bv_var_expr(cast("dict[str, object]", pred["e1"])),
            _bitblast_max_bv_var_expr(cast("dict[str, object]", pred["e2"])),
        )
    if kind == "BVNot":
        return _bitblast_max_bv_var_pred(cast("dict[str, object]", pred["sub"]))
    if kind in {"BVImp", "BVConj"}:
        return max(
            _bitblast_max_bv_var_pred(cast("dict[str, object]", pred["p1"])),
            _bitblast_max_bv_var_pred(cast("dict[str, object]", pred["p2"])),
        )
    raise ValueError(f"unsupported BVPred kind: {kind!r}")


def bitblast_neg_bv_py(width: int, pred: Mapping[str, object]) -> tuple[list[list[tuple[int, bool]]], int]:
    """Mirror `SmtReflect.bitblast_neg_bv` clause-for-clause in Python."""
    nxt = width * _bitblast_max_bv_var_pred(pred)
    cnf: list[list[tuple[int, bool]]] = []

    def emit_const(b: bool) -> int:
        nonlocal nxt
        v = nxt
        nxt += 1
        cnf.append([(v, b)])
        return v

    def emit_not(a: int) -> int:
        nonlocal nxt
        v = nxt
        nxt += 1
        cnf.append([(v, False), (a, False)])
        cnf.append([(v, True), (a, True)])
        return v

    def emit_and(a: int, b: int) -> int:
        nonlocal nxt
        v = nxt
        nxt += 1
        cnf.append([(v, False), (a, True)])
        cnf.append([(v, False), (b, True)])
        cnf.append([(v, True), (a, False), (b, False)])
        return v

    def emit_or(a: int, b: int) -> int:
        nonlocal nxt
        v = nxt
        nxt += 1
        cnf.append([(v, True), (a, False)])
        cnf.append([(v, True), (b, False)])
        cnf.append([(v, False), (a, True), (b, True)])
        return v

    def emit_xor(a: int, b: int) -> int:
        nonlocal nxt
        v = nxt
        nxt += 1
        cnf.append([(v, False), (a, False), (b, False)])
        cnf.append([(v, False), (a, True), (b, True)])
        cnf.append([(v, True), (a, False), (b, True)])
        cnf.append([(v, True), (a, True), (b, False)])
        return v

    def bb_ripple(xs: list[int], ys: list[int], cin: int) -> tuple[list[int], int]:
        ss: list[int] = []
        for x, y in zip(xs, ys, strict=True):
            t1 = emit_xor(x, y)
            s = emit_xor(t1, cin)
            p1 = emit_and(x, y)
            p2 = emit_and(cin, t1)
            cin = emit_or(p1, p2)
            ss.append(s)
        return ss, cin

    def bb_ule(xs: list[int], ys: list[int]) -> int:
        n_xs = [emit_not(x) for x in xs]
        cone = emit_const(True)
        _, cout = bb_ripple(ys, n_xs, cone)
        return cout

    def bb_eq(xs: list[int], ys: list[int]) -> int:
        eq_bits = [emit_not(emit_xor(x, y)) for x, y in zip(xs, ys, strict=True)]
        acc = emit_const(True)
        for eb in eq_bits:
            acc = emit_and(acc, eb)
        return acc

    def bb_expr(expr: Mapping[str, object]) -> list[int]:
        kind = str(expr["kind"])
        if kind == "BVVar":
            base_v = int(cast("int", expr["id"])) * width
            return [base_v + k for k in range(width)]
        if kind == "BVConst":
            val = int(cast("int", expr["val"]))
            ws: list[int] = []
            for _ in range(width):
                ws.append(emit_const((val & 1) == 1))
                val >>= 1
            return ws
        ws1 = bb_expr(cast("dict[str, object]", expr["e1"]))
        ws2 = bb_expr(cast("dict[str, object]", expr["e2"]))
        if kind == "BVAdd":
            czero = emit_const(False)
            ss, _ = bb_ripple(ws1, ws2, czero)
            return ss
        if kind == "BVSub":
            nws2 = [emit_not(w_i) for w_i in ws2]
            cone = emit_const(True)
            ds, _ = bb_ripple(ws1, nws2, cone)
            return ds
        if kind == "BVAnd":
            return [emit_and(a, b) for a, b in zip(ws1, ws2, strict=True)]
        if kind == "BVOr":
            return [emit_or(a, b) for a, b in zip(ws1, ws2, strict=True)]
        if kind == "BVXor":
            return [emit_xor(a, b) for a, b in zip(ws1, ws2, strict=True)]
        raise ValueError(f"unsupported BVExpr kind: {kind!r}")

    def bb_pred(p: Mapping[str, object]) -> int:
        kind = str(p["kind"])
        if kind == "BVUle":
            return bb_ule(
                bb_expr(cast("dict[str, object]", p["e1"])),
                bb_expr(cast("dict[str, object]", p["e2"])),
            )
        if kind == "BVUlt":
            ge_w = bb_ule(
                bb_expr(cast("dict[str, object]", p["e2"])),
                bb_expr(cast("dict[str, object]", p["e1"])),
            )
            return emit_not(ge_w)
        if kind == "BVEq":
            return bb_eq(
                bb_expr(cast("dict[str, object]", p["e1"])),
                bb_expr(cast("dict[str, object]", p["e2"])),
            )
        if kind == "BVNot":
            return emit_not(bb_pred(cast("dict[str, object]", p["sub"])))
        if kind == "BVImp":
            v1 = bb_pred(cast("dict[str, object]", p["p1"]))
            v2 = bb_pred(cast("dict[str, object]", p["p2"]))
            return emit_or(emit_not(v1), v2)
        if kind == "BVConj":
            v1 = bb_pred(cast("dict[str, object]", p["p1"]))
            v2 = bb_pred(cast("dict[str, object]", p["p2"]))
            return emit_and(v1, v2)
        raise ValueError(f"unsupported BVPred kind: {kind!r}")

    out_v = bb_pred(pred)
    cnf.append([(out_v, False)])
    return cnf, nxt


def synthesize_bv_rup_cert(
    width: int,
    pred: Mapping[str, object],
    *,
    max_steps: int = 262144,
) -> dict[str, object] | None:
    """Bit-blast a fixed-width QFBV obligation and synthesize its pruned RUP certificate."""
    cnf, _ = bitblast_neg_bv_py(width, pred)
    rup = synthesize_rup_cert(cnf, max_steps=max_steps)
    if rup is None:
        return None
    return {"kind": "CertBvRup", "steps": rup["steps"]}


# =====================================================================
# Python Reference Certificate Checkers (Mirroring SmtReflect)
# =====================================================================


def _check_farkas_refutation_py(ineqs: Sequence[Mapping[str, object]], weights: Sequence[int]) -> bool:
    if len(weights) != len(ineqs):
        return False
    const_sum = 0
    coeff_sum: dict[int, int] = defaultdict(int)
    for iq, w in zip(ineqs, weights, strict=True):
        if w < 0:
            return False
        const_sum += w * int(cast("int", iq["const"]))
        for v, c in cast("list[list[int]]", iq["terms"]):
            coeff_sum[v] += w * c
    return const_sum > 0 and all(val == 0 for val in coeff_sum.values())


def _check_farkas_py(premises: Sequence[Mapping[str, object]], goal: Mapping[str, object], weights: Sequence[int]) -> bool:
    if len(weights) != len(premises) + 1:
        return False
    neg_goal: dict[str, object] = {
        "const": 1 - int(cast("int", goal["const"])),
        "terms": [[v, -c] for v, c in cast("list[list[int]]", goal["terms"])],
    }
    return _check_farkas_refutation_py([*premises, neg_goal], weights)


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


def _check_cdcl_py(
    atoms: Sequence[Mapping[str, object]],
    clauses: Sequence[Sequence[Sequence[object]]],
    cert: Mapping[str, object],
) -> bool:
    lemma_clauses: list[list[list[object]]] = []
    for lm in cast("list[dict[str, object]]", cert["lemmas"]):
        cl = cast("list[list[object]]", lm["clause"])
        wit = cast("dict[str, object]", lm["witness"])
        wkind = wit.get("kind")
        if wkind == "TWFarkas":
            ineqs: list[dict[str, object]] = []
            for v_obj, pos_obj in cl:
                vid = int(cast("int", v_obj))
                if vid < 0 or vid >= len(atoms) or atoms[vid].get("kind") != "AtomLin":
                    return False
                iq = cast("dict[str, object]", atoms[vid]["ineq"])
                if bool(pos_obj):
                    ineqs.append({
                        "const": 1 - int(cast("int", iq["const"])),
                        "terms": [[v, -c] for v, c in cast("list[list[int]]", iq["terms"])],
                    })
                else:
                    ineqs.append(iq)
            if not _check_farkas_refutation_py(ineqs, cast("list[int]", wit["weights"])):
                return False
        elif wkind == "TWEuf":
            target_pos = int(cast("int", wit["target_pos"]))
            prems: list[dict[str, object]] = []
            goal_atom: dict[str, object] | None = None
            for idx, (v_obj, pos_obj) in enumerate(cl):
                vid = int(cast("int", v_obj))
                if vid < 0 or vid >= len(atoms) or atoms[vid].get("kind") != "AtomEq":
                    return False
                atom_eq = cast("dict[str, object]", atoms[vid]["atom"])
                if idx == target_pos:
                    if not bool(pos_obj) or goal_atom is not None:
                        return False
                    goal_atom = atom_eq
                else:
                    if bool(pos_obj):
                        return False
                    prems.append(atom_eq)
            if goal_atom is None or not _check_congr_py(prems, goal_atom, cast("dict[str, object]", wit["proof"])):
                return False
        else:
            return False
        lemma_clauses.append(cl)
    return _check_rup_py([*clauses, *lemma_clauses], cast("list[dict[str, object]]", cert["rup"]))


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
    if okind == "QFCdcl" and ckind == "CertCdcl":
        return _check_cdcl_py(
            cast("list[dict[str, object]]", obl["atoms"]),
            cast("list[list[list[object]]]", obl["clauses"]),
            cert,
        )
    if okind == "QFBV" and ckind == "CertBvRup":
        cnf, _ = bitblast_neg_bv_py(
            int(cast("int", obl["width"])),
            cast("dict[str, object]", obl["pred"]),
        )
        raw_cnf: list[list[list[object]]] = [[[v, b] for v, b in cl] for cl in cnf]
        return _check_rup_py(raw_cnf, cast("list[dict[str, object]]", cert["steps"]))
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


SLOT_INDEX_BOUND: Final = "copy_service.slot_index_mask_bound"


def slot_index_obligation(mask: int, capacity: int) -> dict[str, object]:
    """Encode the unsigned strict guard as a non-strict bit-vector bound."""
    maximum = WIDTH_RANGES["W_u32"][1]
    if not (0 <= mask <= maximum and 1 <= capacity <= maximum):
        raise ValueError("SlotIndex needs a u32 mask and a positive u32 capacity")
    return {
        "kind": "QFBV",
        "width": 32,
        "pred": {
            "kind": "BVUle",
            "e1": {
                "kind": "BVAnd",
                "e1": {"kind": "BVVar", "id": 0},
                "e2": {"kind": "BVConst", "val": mask},
            },
            "e2": {"kind": "BVConst", "val": capacity - 1},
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
        {
            "obligation_id": "copy_service.wrapping_ring_occupancy_mask",
            "source_path": COPY_SERVICE_HF.as_posix(),
            "source_line": _locate_line(copy_text, "let raw = (produced.WrappingSub(consumed)) & 0xFFu32;", str(COPY_SERVICE_HF)),
            "source_sha256": copy_sha,
            "dependency_sha256": copy_dep_sha,
            "width_bounds": [
                {"var": 0, "name": "produced", "width": "W_u32", "lo": 0, "hi": WIDTH_RANGES["W_u32"][1]},
                {"var": 1, "name": "consumed", "width": "W_u32", "lo": 0, "hi": WIDTH_RANGES["W_u32"][1]},
            ],
            "obligation": {
                "kind": "QFBV",
                "width": 32,
                "pred": {
                    "kind": "BVUle",
                    "e1": {
                        "kind": "BVAnd",
                        "e1": {
                            "kind": "BVSub",
                            "e1": {"kind": "BVVar", "id": 0},
                            "e2": {"kind": "BVVar", "id": 1},
                        },
                        "e2": {"kind": "BVConst", "val": 255},
                    },
                    "e2": {"kind": "BVConst", "val": 255},
                },
            },
            "summary": "((produced - consumed) & 0xFFu32) <= 255u32 across all 32-bit wrapping differences",
        },
        {
            "obligation_id": SLOT_INDEX_BOUND,
            "source_path": COPY_SERVICE_HF.as_posix(),
            "source_line": _locate_line(copy_text, "let raw = index & 63u32;", str(COPY_SERVICE_HF)),
            "source_sha256": copy_sha,
            "dependency_sha256": copy_dep_sha,
            "width_bounds": [
                {"var": 0, "name": "index", "width": "W_u32", "lo": 0, "hi": WIDTH_RANGES["W_u32"][1]},
            ],
            "obligation": slot_index_obligation(63, 64),
            "summary": "(index & 63u32) <= 63u32 (< CAPACITY=64) across all 32-bit slot indices",
        },
        {
            "obligation_id": "copy_service.payload_limit_case_split",
            "source_path": COPY_SERVICE_HF.as_posix(),
            "source_line": _locate_line(copy_text, "public usize PayloadLimit(u32 op)", str(COPY_SERVICE_HF)),
            "source_sha256": copy_sha,
            "dependency_sha256": copy_dep_sha,
            "width_bounds": [
                {"var": 0, "name": "op", "width": "W_u32", "lo": 0, "hi": WIDTH_RANGES["W_u32"][1]},
                {"var": 1, "name": "limit", "width": "W_usize", "lo": 0, "hi": WIDTH_RANGES["W_usize"][1]},
            ],
            "obligation": {
                "kind": "QFCdcl",
                "atoms": [
                    {"kind": "AtomLin", "ineq": {"const": 0, "terms": [[0, 1]]}},      # 0: op <= 0
                    {"kind": "AtomLin", "ineq": {"const": 0, "terms": [[0, -1]]}},     # 1: 0 <= op
                    {"kind": "AtomLin", "ineq": {"const": 1, "terms": [[0, 1]]}},      # 2: op <= -1
                    {"kind": "AtomLin", "ineq": {"const": 1, "terms": [[0, -1]]}},     # 3: 1 <= op
                    {"kind": "AtomLin", "ineq": {"const": -64, "terms": [[1, 1]]}},    # 4: limit <= 64
                    {"kind": "AtomLin", "ineq": {"const": -4096, "terms": [[1, 1]]}},  # 5: limit <= 4096
                ],
                "clauses": [
                    [[0, False], [1, False], [4, True]],
                    [[2, False], [5, True]],
                    [[3, False], [5, True]],
                    [[5, False]],
                ],
            },
            "summary": "PayloadLimit branch split: (op == 0 => limit <= 64) /\\ (op != 0 => limit <= 4096) -> limit <= 4096",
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
        elif kind == "QFCdcl":
            cert = synthesize_cdcl_cert(
                cast("list[dict[str, object]]", obl["atoms"]),
                cast("list[list[list[object]]]", obl["clauses"]),
            )
        elif kind == "QFBV":
            cert = synthesize_bv_rup_cert(
                int(cast("int", obl["width"])),
                cast("dict[str, object]", obl["pred"]),
            )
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
            "source_line": _locate_line(first_text, "ensures (forall (usize i) when i >= 8", str(FIRST_SLICE_HF)),
            "source_sha256": first_sha,
            "out_of_fragment_reason": "quantified_universal_span_invariant",
            "status": "out_of_fragment",
        },
        {
            "obligation_id": "copy_service.nonlinear_staging_stride_product",
            "source_path": COPY_SERVICE_HF.as_posix(),
            "source_line": _locate_line(copy_text, "let stageOff = usize.From(slotIdx) * STAGE_STRIDE;", str(COPY_SERVICE_HF)),
            "source_sha256": copy_sha,
            "out_of_fragment_reason": "nonlinear_variable_stride_product",
            "status": "out_of_fragment",
        },
    ]
    return records, out_of_fragment, bb_meta


# =====================================================================
# External Solver Probing, GPL-Free Audit, & SMT-LIB2 / Alethe / CPC Drivers
# =====================================================================


def _resolve_tool_path(name: str, smt_bin_dir: Path | None) -> Path | None:
    candidates: list[Path] = []
    if smt_bin_dir is not None:
        candidates.append(smt_bin_dir / name)
    env_dir = os.environ.get("HOLDFAST_SMT_BIN_DIR")
    if env_dir is not None and env_dir != "":
        candidates.append(Path(env_dir) / name)
    if sys.platform != "win32":
        candidates.append(DEFAULT_WSL_SMT_BIN_DIR / name)
        if name == "z3":
            candidates.append(DEFAULT_WSL_Z3_BIN_DIR / name)
    for cand in candidates:
        if cand.is_file():
            return cand.resolve()
    which_hit = shutil.which(name)
    return Path(which_hit).resolve() if which_hit is not None else None


def _audit_cvc5_build(cvc5_path: Path) -> dict[str, object]:
    """Verify cvc5 was built with CLN/GLPK/CoCoA/Normaliz disabled and zero GPL linkage."""
    cfg_proc = subprocess.run(
        [str(cvc5_path), "--show-config"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
        timeout=10,
    )
    cfg_text = f"{cfg_proc.stdout}\n{cfg_proc.stderr}"
    flags: dict[str, str] = {}
    for key in ("cln", "glpk", "cocoa", "normaliz", "gmp", "poly"):
        match = re.search(rf"(?im)^\s*{key}\s*:\s*(\S+)", cfg_text)
        if match:
            flags[key] = match.group(1).lower()

    gpl_disabled = all(flags.get(k) == "no" for k in ("cln", "glpk", "cocoa", "normaliz"))
    shared_libs: list[str] = []
    gpl_shared_libs: list[str] = []
    if sys.platform != "win32":
        ldd_proc = subprocess.run(
            ["ldd", str(cvc5_path)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=10,
        )
        if ldd_proc.returncode == 0:
            for line in ldd_proc.stdout.splitlines():
                tok = line.strip().split("=>")[0].strip().split()[0] if line.strip() else ""
                if tok:
                    shared_libs.append(tok)
                    low = tok.lower()
                    if any(bad in low for bad in ("cln", "glpk", "cocoa", "normaliz")):
                        gpl_shared_libs.append(tok)

    return {
        "gpl_free_verified": cfg_proc.returncode == 0 and gpl_disabled and not gpl_shared_libs,
        "config_flags": flags,
        "shared_libs": shared_libs,
        "gpl_shared_libs": gpl_shared_libs,
    }


def _probe_external_solver(name: str, smt_bin_dir: Path | None = None) -> dict[str, object]:
    resolved_path = _resolve_tool_path(name, smt_bin_dir)
    pin = PINNED_SMT_TOOLS.get(name, {})
    if resolved_path is None:
        return {
            "solver": name,
            "available": False,
            "path": None,
            "status": "unavailable",
            "version": None,
            "license": pin.get("license"),
            "sha256": None,
            "expected_sha256": pin.get("expected_sha256"),
            "pin_matched": False,
        }
    resolved = str(resolved_path)
    actual_sha = file_sha256(resolved_path)
    expected_sha = pin.get("expected_sha256")
    pin_matched = expected_sha is not None and actual_sha == expected_sha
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

    info: dict[str, object] = {
        "solver": name,
        "available": True,
        "path": resolved,
        "status": "pinned" if pin_matched else "probed_unpinned",
        "version": version_text,
        "license": pin.get("license"),
        "sha256": actual_sha,
        "expected_sha256": expected_sha,
        "pin_matched": pin_matched,
    }
    if name == "cvc5":
        info["gpl_free_audit"] = _audit_cvc5_build(resolved_path)
    elif name == "carcara":
        rare_path = resolved_path.parent.parent / "cvc5-1.4.2-qf.rare"
        if not rare_path.is_file() and sys.platform != "win32" and DEFAULT_WSL_RARE_FILE.is_file():
            rare_path = DEFAULT_WSL_RARE_FILE
        info["rare_file"] = str(rare_path) if rare_path.is_file() else None
        info["rare_file_sha256"] = file_sha256(rare_path) if rare_path.is_file() else None
    elif name == "ethos":
        cpc_path = resolved_path.parent.parent / "cvc5-proof-defs" / "proofs" / "eo" / "cpc" / "Cpc.eo"
        if not cpc_path.is_file() and sys.platform != "win32" and DEFAULT_WSL_CPC_EO.is_file():
            cpc_path = DEFAULT_WSL_CPC_EO
        info["cpc_file"] = str(cpc_path) if cpc_path.is_file() else None
        info["cpc_file_sha256"] = file_sha256(cpc_path) if cpc_path.is_file() else None
    return info


def probe_external_solvers(smt_bin_dir: Path | None = None) -> dict[str, dict[str, object]]:
    """Probe pinned or host SMT executables without fabricating runs."""
    return {
        name: _probe_external_solver(name, smt_bin_dir=smt_bin_dir)
        for name in ("cvc5", "carcara", "ethos", "z3")
    }


def _smt_int(val: int) -> str:
    return f"(- {-val})" if val < 0 else str(val)


def _smt_lin_expr(iq: Mapping[str, object]) -> str:
    const = int(cast("int", iq["const"]))
    terms = cast("list[list[int]]", iq["terms"])
    parts: list[str] = []
    if const != 0 or not terms:
        parts.append(_smt_int(const))
    for vid, coeff in terms:
        if coeff == 1:
            parts.append(f"x{vid}")
        elif coeff == -1:
            parts.append(f"(- x{vid})")
        else:
            parts.append(f"(* {_smt_int(coeff)} x{vid})")
    sum_s = parts[0] if len(parts) == 1 else f"(+ {' '.join(parts)})"
    return f"(<= {sum_s} 0)"


def _smt_euf_term(term: Mapping[str, object]) -> str:
    kind = str(term["kind"])
    if kind == "EVar":
        return f"x{int(cast('int', term['id']))}"
    if kind == "EConst":
        return f"c{int(cast('int', term['val']))}"
    if kind == "EApp":
        fn = int(cast("int", term["fn"]))
        args = " ".join(_smt_euf_term(a) for a in cast("list[dict[str, object]]", term["args"]))
        return f"(f{fn} {args})" if args else f"f{fn}"
    raise ValueError(f"unsupported EUFTerm kind: {kind!r}")


def _smt_bv_expr(expr: Mapping[str, object], width: int) -> str:
    kind = str(expr["kind"])
    if kind == "BVVar":
        return f"x{int(cast('int', expr['id']))}"
    if kind == "BVConst":
        mask = (1 << width) - 1
        val = int(cast("int", expr["val"])) & mask
        if width % 4 == 0:
            return f"#x{val:0{width // 4}x}"
        return f"#b{val:0{width}b}"
    e1 = _smt_bv_expr(cast("dict[str, object]", expr["e1"]), width)
    e2 = _smt_bv_expr(cast("dict[str, object]", expr["e2"]), width)
    op = {"BVAdd": "bvadd", "BVSub": "bvsub", "BVAnd": "bvand", "BVOr": "bvor", "BVXor": "bvxor"}[kind]
    return f"({op} {e1} {e2})"


def _smt_bv_pred(pred: Mapping[str, object], width: int) -> str:
    kind = str(pred["kind"])
    if kind in {"BVUle", "BVUlt", "BVEq"}:
        e1 = _smt_bv_expr(cast("dict[str, object]", pred["e1"]), width)
        e2 = _smt_bv_expr(cast("dict[str, object]", pred["e2"]), width)
        op = {"BVUle": "bvule", "BVUlt": "bvult", "BVEq": "="}[kind]
        return f"({op} {e1} {e2})"
    if kind == "BVNot":
        return f"(not {_smt_bv_pred(cast('dict[str, object]', pred['sub']), width)})"
    if kind in {"BVImp", "BVConj"}:
        p1 = _smt_bv_pred(cast("dict[str, object]", pred["p1"]), width)
        p2 = _smt_bv_pred(cast("dict[str, object]", pred["p2"]), width)
        op = "=>" if kind == "BVImp" else "and"
        return f"({op} {p1} {p2})"
    raise ValueError(f"unsupported BVPred kind: {kind!r}")


def emit_smtlib2(obl: Mapping[str, object], *, include_get_proof: bool = True) -> str:
    """Render an internal QFObligation as a valid SMT-LIB2 refutation script."""
    kind = str(obl["kind"])
    lines: list[str] = []
    if kind == "QFLIA":
        lines.append("(set-logic QF_LIA)")
        premises = cast("list[dict[str, object]]", obl["premises"])
        goal = cast("dict[str, object]", obl["goal"])
        var_ids = sorted({int(vid) for iq in [*premises, goal] for vid, _ in cast("list[list[int]]", iq["terms"])})
        lines.extend(f"(declare-fun x{vid} () Int)" for vid in var_ids)
        lines.extend(f"(assert {_smt_lin_expr(prem)})" for prem in premises)
        lines.append(f"(assert (not {_smt_lin_expr(goal)}))")
    elif kind == "QFEUF":
        lines.append("(set-logic QF_UF)")
        lines.append("(declare-sort U 0)")
        premises = cast("list[dict[str, object]]", obl["premises"])
        goal = cast("dict[str, object]", obl["goal"])
        vars_seen: set[int] = set()
        consts_seen: set[int] = set()
        fns_seen: dict[int, int] = {}

        def walk_euf(t: Mapping[str, object]) -> None:
            tkind = str(t["kind"])
            if tkind == "EVar":
                vars_seen.add(int(cast("int", t["id"])))
            elif tkind == "EConst":
                consts_seen.add(int(cast("int", t["val"])))
            elif tkind == "EApp":
                args = cast("list[dict[str, object]]", t["args"])
                fns_seen[int(cast("int", t["fn"]))] = len(args)
                for a in args:
                    walk_euf(a)

        for atom in [*premises, goal]:
            walk_euf(cast("dict[str, object]", atom["lhs"]))
            walk_euf(cast("dict[str, object]", atom["rhs"]))
        for fn_id, arity in sorted(fns_seen.items()):
            sorts = " ".join(["U"] * arity)
            lines.append(f"(declare-fun f{fn_id} ({sorts}) U)")
        lines.extend(f"(declare-fun x{vid} () U)" for vid in sorted(vars_seen))
        lines.extend(f"(declare-fun c{cid} () U)" for cid in sorted(consts_seen))
        lines.extend(
            f"(assert (= {_smt_euf_term(cast('dict[str, object]', prem['lhs']))} "
            f"{_smt_euf_term(cast('dict[str, object]', prem['rhs']))}))"
            for prem in premises
        )
        lines.append(
            f"(assert (not (= {_smt_euf_term(cast('dict[str, object]', goal['lhs']))} "
            f"{_smt_euf_term(cast('dict[str, object]', goal['rhs']))})))"
        )
    elif kind == "QFSAT":
        lines.append("(set-logic QF_UF)")
        cnf = cast("list[list[list[object]]]", obl["cnf"])
        bvars = sorted({int(cast("int", v)) for cl in cnf for v, _ in cl})
        lines.extend(f"(declare-fun b{vid} () Bool)" for vid in bvars)
        for cl in cnf:
            if not cl:
                lines.append("(assert false)")
            elif len(cl) == 1:
                v, b = cl[0]
                lit_s = f"b{v}" if bool(b) else f"(not b{v})"
                lines.append(f"(assert {lit_s})")
            else:
                lits = [f"b{v}" if bool(b) else f"(not b{v})" for v, b in cl]
                lines.append(f"(assert (or {' '.join(lits)}))")
    elif kind == "QFCdcl":
        atoms = cast("list[dict[str, object]]", obl["atoms"])
        clauses = cast("list[list[list[object]]]", obl["clauses"])
        has_eq = any(a.get("kind") == "AtomEq" for a in atoms)
        lines.append(f"(set-logic {'QF_UFLIA' if has_eq else 'QF_LIA'})")
        var_ids = sorted({
            int(vid)
            for a in atoms
            if a.get("kind") == "AtomLin"
            for vid, _ in cast("list[list[int]]", cast("dict[str, object]", a["ineq"])["terms"])
        })
        lines.extend(f"(declare-fun x{vid} () Int)" for vid in var_ids)
        atom_strs: list[str] = []
        for a in atoms:
            if a.get("kind") == "AtomLin":
                atom_strs.append(_smt_lin_expr(cast("dict[str, object]", a["ineq"])))
            else:
                ea = cast("dict[str, object]", a["atom"])
                atom_strs.append(
                    f"(= {_smt_euf_term(cast('dict[str, object]', ea['lhs']))} "
                    f"{_smt_euf_term(cast('dict[str, object]', ea['rhs']))})"
                )
        for cl in clauses:
            if not cl:
                lines.append("(assert false)")
            elif len(cl) == 1:
                v, b = cl[0]
                as_s = atom_strs[int(cast("int", v))]
                lines.append(f"(assert {as_s if bool(b) else f'(not {as_s})'})")
            else:
                lits = [
                    atom_strs[int(cast("int", v))] if bool(b) else f"(not {atom_strs[int(cast('int', v))]})"
                    for v, b in cl
                ]
                lines.append(f"(assert (or {' '.join(lits)}))")
    elif kind == "QFBV":
        width = int(cast("int", obl["width"]))
        pred = cast("dict[str, object]", obl["pred"])
        n_vars = _bitblast_max_bv_var_pred(pred)
        lines.append("(set-logic QF_BV)")
        lines.extend(f"(declare-fun x{vid} () (_ BitVec {width}))" for vid in range(n_vars))
        lines.append(f"(assert (not {_smt_bv_pred(pred, width)}))")
    else:
        raise ValueError(f"unsupported QFObligation kind for SMT-LIB2: {kind!r}")
    lines.append("(check-sat)")
    if include_get_proof:
        lines.append("(get-proof)")
    return "\n".join(lines) + "\n"


def _parse_sexps(text: str) -> list[object]:
    """Parse SMT-LIB2 / Alethe S-expressions iteratively without recursion limits."""
    root: list[object] = []
    stack: list[list[object]] = [root]
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif ch == ";":
            nl = text.find("\n", i)
            i = n if nl == -1 else nl + 1
        elif ch == "(":
            lst: list[object] = []
            stack[-1].append(lst)
            stack.append(lst)
            i += 1
        elif ch == ")":
            if len(stack) > 1:
                stack.pop()
            i += 1
        elif ch == '"':
            j = i + 1
            while j < n:
                if text[j] == '"' and (j + 1 >= n or text[j + 1] != '"'):
                    break
                if text[j] == '"' and text[j + 1] == '"':
                    j += 2
                else:
                    j += 1
            stack[-1].append(text[i : j + 1])
            i = j + 1
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in '();"':
                j += 1
            stack[-1].append(text[i:j])
            i = j
    return root


def _alethe_proof_summary(proof_text: str) -> dict[str, object]:
    """Parse Alethe proof steps and count distinct proof rules."""
    parsed = _parse_sexps(proof_text)
    cmds = cast("list[object]", parsed[0]) if parsed and isinstance(parsed[0], list) and any(
        isinstance(el, list) and el and el[0] in ("assume", "step", "anchor") for el in parsed[0]
    ) else parsed
    assumes = 0
    steps = 0
    rule_counts: dict[str, int] = defaultdict(int)
    for item in cmds:
        if not isinstance(item, list) or not item:
            continue
        head = item[0]
        if head == "assume":
            assumes += 1
        elif head == "step":
            steps += 1
            for idx, tok in enumerate(item):
                if tok == ":rule" and idx + 1 < len(item):
                    rule = str(item[idx + 1])
                    rule_counts[rule] += 1
                    break
    return {
        "alethe_assumes": assumes,
        "alethe_steps": steps,
        "alethe_bytes": len(proof_text.encode("utf-8")),
        "alethe_rules": dict(sorted(rule_counts.items())),
    }


def run_external_solvers_on_obligations(
    records: Sequence[Mapping[str, object]],
    external_solvers: Mapping[str, Mapping[str, object]],
) -> dict[str, object]:
    """Execute pinned cvc5 + Carcara (Alethe), cvc5 + Ethos (CPC), and Z3 on frozen obligations."""
    cvc5_info = external_solvers["cvc5"]
    carcara_info = external_solvers["carcara"]
    ethos_info = external_solvers["ethos"]
    z3_info = external_solvers["z3"]
    if not all(info.get("available") for info in (cvc5_info, carcara_info, ethos_info, z3_info)):
        return {
            "executed": False,
            "reason": "pinned_external_solvers_unavailable",
            "per_obligation": {},
        }

    cvc5_bin = str(cvc5_info["path"])
    carcara_bin = str(carcara_info["path"])
    rare_file = str(carcara_info.get("rare_file") or "")
    ethos_bin = str(ethos_info["path"])
    cpc_file = str(ethos_info.get("cpc_file") or "")
    z3_bin = str(z3_info["path"])
    if not rare_file or not cpc_file:
        return {
            "executed": False,
            "reason": "missing_rare_or_cpc_signature_file",
            "per_obligation": {},
        }

    per_obligation: dict[str, dict[str, object]] = {}
    with tempfile.TemporaryDirectory(prefix="holdfast-smt-ext-") as tmp_str:
        tmp_dir = Path(tmp_str)

        def run_one(item: tuple[int, Mapping[str, object]]) -> tuple[str, dict[str, object]]:
            idx, rec = item
            oid = str(rec["obligation_id"])
            obl = cast("dict[str, object]", rec["obligation"])
            okind = str(obl["kind"])
            smt2_src = emit_smtlib2(obl)
            smt2_path = tmp_dir / f"obl_{idx}.smt2"
            smt2_path.write_text(smt2_src, encoding="utf-8", newline="\n")

            # 1. cvc5 Alethe + Carcara check & elaborate
            t_c5a0 = time.perf_counter()
            p_c5a = subprocess.run(
                [
                    cvc5_bin,
                    "--produce-proofs",
                    "--proof-format=alethe",
                    "--proof-alethe-res-pivots",
                    "--proof-granularity=dsl-rewrite",
                    str(smt2_path),
                ],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
                timeout=30,
            )
            t_c5a = time.perf_counter() - t_c5a0
            al_lines = p_c5a.stdout.splitlines()
            if p_c5a.returncode != 0 or not al_lines or al_lines[0].strip() != "unsat":
                raise RuntimeError(f"cvc5 Alethe failed on {oid}: {p_c5a.stdout} {p_c5a.stderr}")
            alethe_txt = "\n".join(al_lines[1:]) + "\n"
            al_path = tmp_dir / f"obl_{idx}.alethe"
            al_path.write_text(alethe_txt, encoding="utf-8", newline="\n")
            al_summary = _alethe_proof_summary(alethe_txt)

            t_chk0 = time.perf_counter()
            p_chk = subprocess.run(
                [carcara_bin, "check", "--rare-file", rare_file, str(al_path), str(smt2_path)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
                timeout=30,
            )
            t_chk = time.perf_counter() - t_chk0
            chk_status = p_chk.stdout.strip().splitlines()[0].strip() if p_chk.stdout.strip() else "error"

            t_el0 = time.perf_counter()
            p_el = subprocess.run(
                [carcara_bin, "elaborate", "--rare-file", rare_file, str(al_path), str(smt2_path)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
                timeout=30,
            )
            t_el = time.perf_counter() - t_el0
            el_lines = p_el.stdout.strip().splitlines()
            el_status = el_lines[0].strip() if el_lines else "error"
            hole_free = p_el.returncode == 0 and el_status == "valid"

            if okind != "QFBV" and not (p_chk.returncode == 0 and chk_status == "valid" and hole_free):
                raise RuntimeError(
                    f"Carcara failed on non-BV obligation {oid}: check=({p_chk.returncode},{chk_status}) "
                    f"elaborate=({p_el.returncode},{el_status},{p_el.stderr.strip()})"
                )

            # 2. cvc5 CPC + Ethos check
            t_c5c0 = time.perf_counter()
            p_c5c = subprocess.run(
                [
                    cvc5_bin,
                    "--produce-proofs",
                    "--proof-format=cpc",
                    "--proof-granularity=dsl-rewrite",
                    str(smt2_path),
                ],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
                timeout=30,
            )
            t_c5c = time.perf_counter() - t_c5c0
            cpc_lines_raw = p_c5c.stdout.splitlines()
            if p_c5c.returncode != 0 or not cpc_lines_raw or cpc_lines_raw[0].strip() != "unsat":
                raise RuntimeError(f"cvc5 CPC failed on {oid}: {p_c5c.stdout} {p_c5c.stderr}")
            cpc_body = "\n".join(ln for ln in cpc_lines_raw[1:] if ln.strip() not in ("(", ")")) + "\n"
            eo_path = tmp_dir / f"obl_{idx}.eo"
            eo_path.write_text(cpc_body, encoding="utf-8", newline="\n")

            t_eth0 = time.perf_counter()
            p_eth = subprocess.run(
                [ethos_bin, f"--include={cpc_file}", str(eo_path)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
                timeout=30,
            )
            t_eth = time.perf_counter() - t_eth0
            ethos_status = p_eth.stdout.strip()
            if p_eth.returncode != 0 or ethos_status != "correct":
                raise RuntimeError(f"Ethos CPC failed on {oid}: rc={p_eth.returncode} out={ethos_status!r} err={p_eth.stderr!r}")

            # 3. Z3 independent check (without get-proof)
            z3_smt2_path = tmp_dir / f"obl_{idx}_z3.smt2"
            z3_smt2_path.write_text(emit_smtlib2(obl, include_get_proof=False), encoding="utf-8", newline="\n")
            t_z30 = time.perf_counter()
            p_z3 = subprocess.run(
                [z3_bin, str(z3_smt2_path)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
                timeout=30,
            )
            t_z3 = time.perf_counter() - t_z30
            z3_status = p_z3.stdout.strip().splitlines()[0].strip() if p_z3.stdout.strip() else "error"
            if p_z3.returncode != 0 or z3_status != "unsat":
                raise RuntimeError(f"Z3 failed on {oid}: rc={p_z3.returncode} out={p_z3.stdout!r}")

            return oid, {
                "kind": okind,
                "cvc5_status": "unsat",
                "z3_status": z3_status,
                "ethos_status": ethos_status,
                "cpc_bytes": len(cpc_body.encode("utf-8")),
                "carcara_check_status": chk_status,
                "carcara_elaborate_status": el_status,
                "carcara_hole_free": hole_free,
                "carcara_error": (p_el.stderr or p_chk.stderr).strip() or None if not hole_free else None,
                "cvc5_alethe_seconds": round(t_c5a, 6),
                "carcara_check_seconds": round(t_chk, 6),
                "carcara_elaborate_seconds": round(t_el, 6),
                "cvc5_cpc_seconds": round(t_c5c, 6),
                "ethos_seconds": round(t_eth, 6),
                "z3_seconds": round(t_z3, 6),
                **al_summary,
            }

        indexed_records = list(enumerate(records))
        workers = min(len(indexed_records), inner_worker_budget(6))
        if workers > 1:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                results = list(pool.map(run_one, indexed_records))
        else:
            results = [run_one(item) for item in indexed_records]
        per_obligation = dict(results)

    ethos_passed = sum(1 for item in per_obligation.values() if item["ethos_status"] == "correct")
    carcara_passed = sum(1 for item in per_obligation.values() if item["carcara_hole_free"] is True)
    z3_passed = sum(1 for item in per_obligation.values() if item["z3_status"] == "unsat")
    return {
        "executed": True,
        "total_obligations": len(per_obligation),
        "z3_unsat_count": z3_passed,
        "ethos_correct_count": ethos_passed,
        "carcara_valid_hole_free_count": carcara_passed,
        "carcara_bv_gap_count": len(per_obligation) - carcara_passed,
        "per_obligation": per_obligation,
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
# Standalone Rocq Search-Off Replay & Cold/Warm Timing
# =====================================================================


def _sanitize_ident(raw: str) -> str:
    return "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in raw)


def _emit_replay_gallina(
    records: Sequence[Mapping[str, object]],
    *,
    module_name: str = "SmtReplay",
) -> tuple[str, list[str]]:
    lines = [
        # REUSE-IgnoreStart
        "(* SPDX-License-Identifier: Apache-2.0 *)",
        # REUSE-IgnoreEnd
        "From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.",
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
            unified_proof = f"  intros zenv fenv benv nenv. exact ({lemma_name} zenv)."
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
            unified_proof = f"  intros zenv fenv benv nenv. exact ({lemma_name} zenv fenv)."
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
            unified_proof = f"  intros zenv fenv benv nenv. exact ({lemma_name} benv)."
        elif kind == "QFCdcl":
            lemma_name = f"replay_{ident}"
            theorems.append(lemma_name)
            atoms_g = _gallina_list([_gallina_theory_atom(a) for a in cast("list[dict[str, object]]", obl["atoms"])])
            clauses_g = _gallina_list([_gallina_clause(c) for c in cast("list[list[list[object]]]", obl["clauses"])])
            cdcl_g = _gallina_cdcl_cert(cert)
            lines.extend([
                f"Theorem {lemma_name} : forall zenv fenv benv,",
                f"  eval_cnf (cdcl_rho zenv fenv benv {atoms_g}) {clauses_g} = true -> False.",
                "Proof.",
                f"  intros zenv fenv benv Hcnf. eapply check_cdcl_cert_sound with (cert := {cdcl_g}); [| exact Hcnf].",
                "  vm_compute. reflexivity.",
                "Qed.",
                "",
            ])
            unified_proof = f"  intros zenv fenv benv nenv. exact ({lemma_name} zenv fenv benv)."
        elif kind == "QFBV":
            lemma_name = f"replay_{ident}"
            theorems.append(lemma_name)
            width = int(cast("int", obl["width"]))
            pred_g = _gallina_bv_pred(cast("dict[str, object]", obl["pred"]))
            steps_g = _gallina_list([_gallina_rup_step(s) for s in cast("list[dict[str, object]]", cert["steps"])])
            lines.extend([
                f"Theorem {lemma_name} : forall nenv,",
                f"  eval_bv_pred {width}%nat nenv {pred_g} = true.",
                "Proof.",
                f"  intros nenv. eapply check_bv_rup_cert_sound with (cert := {steps_g}).",
                "  vm_compute. reflexivity.",
                "Qed.",
                "",
            ])
            unified_proof = f"  intros zenv fenv benv nenv. exact ({lemma_name} nenv)."
        else:
            raise ValueError(f"unsupported obligation kind: {kind!r}")

        unified_name = f"replay_qf_{ident}"
        theorems.append(unified_name)
        lines.extend([
            f"Theorem {unified_name} : forall zenv fenv benv nenv,",
            f"  eval_qf_obligation zenv fenv benv nenv {obl_g}.",
            "Proof.",
            unified_proof,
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


def replay_slot_index(root: Path, mask: int, capacity: int) -> dict[str, object]:
    """Check a single mask certificate against a freshly encoded source obligation."""
    obligation = slot_index_obligation(mask, capacity)
    cert = synthesize_bv_rup_cert(32, cast("dict[str, object]", obligation["pred"]))
    if cert is None or not check_qf_cert_py(obligation, cert):
        raise ValueError("SlotIndex certificate did not check against the current mask and capacity")
    records = [{"obligation_id": SLOT_INDEX_BOUND, "obligation": obligation, "certificate": cert}]
    unit, names = _emit_replay_gallina(records)
    compiler = proofenv.rocq_command()
    tools = {"rocq": rocq_cache.compiler_sha256(compiler),
             "rocqchk": rocq_cache.compiler_sha256(proofenv.rocqchk_command())}
    if not all(tools.values()):
        raise ValueError("missing SlotIndex proof tool identity")
    audit = _run_rocq_replay_timed(root, records, compiler=[*compiler, "-q"], use_persistent_cache=True)
    if not (audit["replayed"] and audit["zero_axioms"] and audit["search_disabled"]
            and audit["audited_replay_theorems"] == names):
        raise ValueError("incomplete SlotIndex proof replay")
    return {"certificate": cert, "certificate_sha256": _canonical_sha256(cert),
            "gallina_sha256": sha256_bytes(unit.encode()), "theorems": names,
            "tools": tools, "search_disabled_during_replay": True, "axioms": []}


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


def _verify_counterexample_with_solvers(
    false_obl: Mapping[str, object],
    external_solvers: Mapping[str, Mapping[str, object]],
) -> dict[str, object]:
    """Ask available external solvers to refute a false neighbor goal and confirm its model."""
    cvc5_info = external_solvers.get("cvc5", {})
    z3_info = external_solvers.get("z3", {})
    if not (cvc5_info.get("available") and z3_info.get("available")):
        return {"executed": False}

    cvc5_bin = str(cvc5_info["path"])
    z3_bin = str(z3_info["path"])
    base_smt2 = emit_smtlib2(false_obl, include_get_proof=False)
    model_smt2 = base_smt2 + "(get-model)\n"

    with tempfile.TemporaryDirectory(prefix="holdfast-smt-cex-") as tmp:
        smt_path = Path(tmp) / "false_goal.smt2"
        smt_path.write_text(model_smt2, encoding="utf-8", newline="\n")
        p_c5 = subprocess.run([cvc5_bin, str(smt_path)], capture_output=True, text=True, encoding="utf-8", check=False, timeout=15)
        p_z3 = subprocess.run([z3_bin, str(smt_path)], capture_output=True, text=True, encoding="utf-8", check=False, timeout=15)

    c5_lines = [ln.strip() for ln in p_c5.stdout.splitlines() if ln.strip()]
    z3_lines = [ln.strip() for ln in p_z3.stdout.splitlines() if ln.strip()]
    c5_status = c5_lines[0] if c5_lines else "error"
    z3_status = z3_lines[0] if z3_lines else "error"

    env: dict[int, int] = {}
    for form in _parse_sexps("\n".join(z3_lines[1:])):
        if isinstance(form, list):
            for item in form:
                if isinstance(item, list) and len(item) >= 5 and item[0] == "define-fun":
                    name = str(item[1])
                    if name.startswith("x") and name[1:].isdigit():
                        raw_val = item[4]
                        if isinstance(raw_val, list) and len(raw_val) == 2 and raw_val[0] == "-":
                            env[int(name[1:])] = -int(str(raw_val[1]))
                        else:
                            env[int(name[1:])] = int(str(raw_val))

    premises = cast("list[dict[str, object]]", false_obl["premises"])
    goal = cast("dict[str, object]", false_obl["goal"])
    premises_hold = all(
        int(cast("int", iq["const"])) + sum(coeff * env.get(var, 0) for var, coeff in cast("list[list[int]]", iq["terms"])) <= 0
        for iq in premises
    )
    goal_holds = (
        int(cast("int", goal["const"])) + sum(coeff * env.get(var, 0) for var, coeff in cast("list[list[int]]", goal["terms"])) <= 0
    )
    return {
        "executed": True,
        "cvc5_status": c5_status,
        "z3_status": z3_status,
        "z3_model": {f"x{k}": v for k, v in sorted(env.items())},
        "confirmed": c5_status == "sat" and z3_status == "sat" and bool(env) and premises_hold and not goal_holds,
    }


def _run_negative_controls(
    root: Path,
    records: Sequence[Mapping[str, object]],
    *,
    replay_rocq: bool,
    external_solvers: Mapping[str, Mapping[str, object]] | None = None,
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
    false_bv_pred: dict[str, object] = {
        "kind": "BVUle",
        "e1": {"kind": "BVVar", "id": 0},
        "e2": {"kind": "BVConst", "val": 2},
    }
    synth_false_bv = synthesize_bv_rup_cert(2, false_bv_pred, max_steps=4096)
    rocq_refused_false = True
    if replay_rocq:
        bad_rec = dict(base_rec)
        bad_rec["obligation"] = false_obl
        try:
            _run_rocq_replay_timed(root, [bad_rec])
            rocq_refused_false = False
        except (RuntimeError, ValueError):
            rocq_refused_false = True
    ext_cex = _verify_counterexample_with_solvers(false_obl, external_solvers or {})
    cex_ok = (not ext_cex.get("executed")) or bool(ext_cex.get("confirmed"))
    neg_false: dict[str, object] = {
        "refused": synth_false is None and synth_false_bv is None and not old_cert_on_false and rocq_refused_false and cex_ok,
        "obligation_open": True,
        "obligation_id": base_id,
        "reason": "satisfiable_false_neighbor_goal",
        "external_counterexample": ext_cex,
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
    bv_timed_out = False
    try:
        synthesize_bv_rup_cert(
            8,
            {"kind": "BVUle", "e1": {"kind": "BVVar", "id": 0}, "e2": {"kind": "BVConst", "val": 254}},
            max_steps=0,
        )
    except SearchTimeoutError:
        bv_timed_out = True
    neg_timeout: dict[str, object] = {
        "refused": timed_out and bv_timed_out,
        "obligation_open": True,
        "obligation_id": base_id,
        "status": "timed_out" if (timed_out and bv_timed_out) else "unexpected_success",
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


def qualify_smt_trial(
    root: Path,
    *,
    replay_rocq: bool = True,
    smt_bin_dir: Path | None = None,
) -> dict[str, object]:
    """Run the Q25fe reflective + external SMT trial, negative controls, and Rocq replay."""
    records, out_of_fragment, bb_meta = _freeze_obligations(root)
    external_solvers = probe_external_solvers(smt_bin_dir=smt_bin_dir)

    cvc5_info = external_solvers.get("cvc5", {})
    if cvc5_info.get("available"):
        gpl_audit = cast("dict[str, object]", cvc5_info.get("gpl_free_audit", {}))
        if not gpl_audit.get("gpl_free_verified"):
            raise RuntimeError(f"cvc5 binary failed GPL-free CLN/GLPK build audit: {gpl_audit}")

    all_external_available = all(
        bool(external_solvers[s].get("available"))
        for s in ("cvc5", "carcara", "ethos", "z3")
    )
    if all_external_available:
        external_trial = run_external_solvers_on_obligations(records, external_solvers)
    else:
        external_trial = {
            "executed": False,
            "reason": "external_solvers_unavailable_on_host",
            "total_obligations": 0,
            "z3_unsat_count": 0,
            "ethos_correct_count": 0,
            "carcara_valid_hole_free_count": 0,
            "carcara_bv_gap_count": 0,
            "per_obligation": {},
        }

    license_metadata: dict[str, object] = {
        "checker": "HoldFast SmtReflect",
        "checker_license": "Apache-2.0",
        "host_driver_license": "Apache-2.0",
        "excluded_closures": ["SMTCoq (CeCILL-C)", "CLN (GPL)", "GLPK (GPL)"],
        "pinned_trial_solvers": {
            "cvc5": "BSD-3-Clause (CLN/GLPK disabled)",
            "ethos": "BSD-3-Clause",
            "carcara": "Apache-2.0 (Q25fe Linux trial)",
            "z3": "MIT (baseline oracle only)",
        },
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

    negative_controls = _run_negative_controls(
        root, records, replay_rocq=replay_rocq, external_solvers=external_solvers,
    )

    external_totals: dict[str, float] = {}
    if external_trial.get("executed"):
        per_obl = cast("dict[str, dict[str, object]]", external_trial["per_obligation"])
        for metric in (
            "cvc5_alethe_seconds",
            "carcara_check_seconds",
            "carcara_elaborate_seconds",
            "cvc5_cpc_seconds",
            "ethos_seconds",
            "z3_seconds",
        ):
            external_totals[metric] = round(
                sum(float(cast("float", item[metric])) for item in per_obl.values()),
                6,
            )

    baseline_comparison: dict[str, object] = {
        "smt_reflect_cold_replay_seconds": rocq_replay["cold_replay_seconds"],
        "smt_reflect_warm_replay_seconds": rocq_replay["warm_replay_seconds"],
        "external_totals": external_totals,
        "by_kind": {
            kind: sum(1 for rec in records if cast("dict[str, object]", rec["obligation"])["kind"] == kind)
            for kind in ("QFLIA", "QFEUF", "QFSAT", "QFCdcl", "QFBV")
        },
    }

    all_pins_matched = all(
        bool(external_solvers[s].get("available")) and bool(external_solvers[s].get("pin_matched"))
        for s in ("cvc5", "carcara", "ethos", "z3")
    )
    if all_external_available and all_pins_matched:
        decision = "qualified-wsl-trial-defer-q25ff-packaging"
        blockers = [
            "Carcara 1.1.0 lacks QF_BV `bv_bitblast_step_const` elaboration (Ethos 0.2.5 CPC checks 12/12 including QF_BV)",
            "Carcara 1.1.0 Cargo dev build links `rug`/`gmp-mpfr-sys` (LGPL-3.0); Ethos CPC and CLN/GLPK-free cvc5 remain pure BSD-3-Clause",
            "Cross-platform Q25ff packaging and live HoldFast.Elaborate -> SmtReflect obligation emission remain deferred",
        ]
    elif all_external_available:
        decision = "qualified-wsl-trial-unpinned-override"
        blockers = ["External solver directory passed via override does not match locked WSL SHAs"]
    else:
        decision = "pending-external-solver-pin"
        blockers = [
            "Pin upstream GPL-free BSD-3-Clause cvc5 executable (CLN/GLPK disabled)",
            "Pin upstream Apache-2.0 Carcara Alethe elaborator/checker binary",
            "Pin upstream BSD-3-Clause Ethos CPC checker binary",
        ]

    return {
        "schema": 1,
        "trial": "Q25fe",
        "decision": decision,
        "production_admission": False,
        "external_blockers": blockers,
        "checker_unit": SMT_REFLECT_V.as_posix(),
        "checker_unit_sha256": file_sha256(root / SMT_REFLECT_V),
        "license_metadata": clean_meta,
        "license_policy": license_metadata,
        "external_solvers": external_solvers,
        "external_trial": external_trial,
        "baseline_comparison": baseline_comparison,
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
    ap.add_argument("--no-rocq", dest="replay_rocq", action="store_false", help="Skip live Rocq / rocqchk replay")
    ap.add_argument("--output", type=Path, default=None, help="Write JSON trial report / retained bundle to PATH")
    ap.add_argument("--verify-bundle", type=Path, default=None, help="Offline-replay a retained schema-1 JSON bundle")
    ap.add_argument(
        "--smt-bin-dir",
        type=Path,
        default=None,
        help="Optional directory containing cvc5, carcara, ethos, and z3 binaries",
    )
    args = ap.parse_args(argv)

    root = corpus.find_root()
    if args.verify_bundle is not None:
        result: dict[str, object] = replay_retained_bundle(root, args.verify_bundle, replay_rocq=args.replay_rocq)
        exit_code = 0 if result.get("accepted") is True else 1
    else:
        result = qualify_smt_trial(root, replay_rocq=args.replay_rocq, smt_bin_dir=args.smt_bin_dir)
        exit_code = 0

    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8", newline="\n")
    sys.stdout.write(rendered)
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
