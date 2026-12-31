# SPDX-License-Identifier: Apache-2.0
"""Rocq certificate emission, persistent top-level replay session, and replay caching."""

from __future__ import annotations

import atexit
import json
import re
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Callable, Sequence
from contextlib import ExitStack, suppress
from contextvars import ContextVar
from pathlib import Path
from typing import TextIO, cast

from filelock import FileLock, Timeout

from toolchain import proofenv, rocq_cache
from toolchain.ast import HoldFastError
from toolchain.atomic import publish_report
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.graded_domains import (
    _MAX_BOUND_COMPARISONS,
    CustomDomainSpec,
    GAdd,
    GExpr,
    GJoin,
    GLit,
    GMul,
    GradeDomain,
    GVar,
    _bound_alternative_count,
    _domain_spec,
    _format_grade_atom,
    _to_rocq_bound_expr,
    _to_rocq_gexpr,
)
from toolchain.graded_lowerer import _CoreLowerer, _Definition
from toolchain.hashing import file_sha256_many, sha256_bytes

SUPPORT_FILES = ("graded_pure.v", "graded_domains.v", "graded_domain_exprs.v", "graded_core.v", "graded_core_source.v")
REPLAY_DEADLINE: ContextVar[float | None] = ContextVar("graded_replay_deadline", default=None)


def _remaining_timeout(compiler: list[str]) -> float:
    """Return the remaining caller budget, or the lock APIs' indefinite timeout."""
    deadline = REPLAY_DEADLINE.get()
    if deadline is None:
        return -1
    budget = deadline - time.monotonic()
    if budget <= 0:
        raise subprocess.TimeoutExpired(compiler, 0)
    return budget


# ---------------------------------------------------------------------------
# Section 6: Certificate Emission, Rocq Execution & Error Decoding
# ---------------------------------------------------------------------------


_CERT_HEADER = (
    "From Corelib Require Import Init.Datatypes.\n"
    "From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.\n"
    "Require Import graded_pure graded_domains graded_domain_exprs graded_core graded_core_source.\n"
    "Import ListNotations GradedDomains GradedDomainExprs GradedCore GradedCoreSource.\n"
)


_MODAL_NONZERO_SPECS: dict[GradeDomain, tuple[str, str, str, str]] = {
    GradeDomain.PRESENCE: ("Presence", "gexpr_nonzero_presenceb", "gexpr_nonzero_presence_sound", "false"),
    GradeDomain.LINEAR: ("LinearBase", "gexpr_nonzero_linearb", "gexpr_nonzero_linear_sound", "LZero"),
    GradeDomain.AFFINE: ("AffineBase", "gexpr_nonzero_affineb", "gexpr_nonzero_affine_sound", "AZero"),
    GradeDomain.SECURITY: ("SecurityBase", "gexpr_nonzero_securityb", "gexpr_nonzero_security_sound", "Lo"),
}


def _certificate(
    protocol: _SurfaceSyntaxDecoder,
    definitions: list[_Definition],
    source_hash: str,
    domain: GradeDomain | CustomDomainSpec,
    provider_receipts: list[str] | None = None,
) -> str:
    spec = _domain_spec(domain)
    d_name = spec.rocq_domain
    checker_name = spec.checker_name
    base_dom = spec.base_domain
    subgraded = spec.subgraded

    lines = [
        _CERT_HEADER.rstrip("\n"),
        f"(* Source SHA256: {source_hash} *)",
    ]
    if provider_receipts is not None and provider_receipts:
        lines.extend(provider_receipts)

    lines.extend([
        f"Definition _D : JoinDomain := {d_name}.",
        f"Definition accepted (r : result (list (list (grade {d_name}))) (grade_error {d_name})) : bool :=",
        "  match r with Ok _ => true | Err _ => false end.",
        f"Fixpoint _vec_add_opt (xs ys : list (grade {d_name})) : list (grade {d_name}) :=",
        "  match xs, ys with",
        "  | [], _ => ys",
        "  | _, [] => xs",
        f"  | x :: xs', y :: ys' => (@add {d_name} x y) :: _vec_add_opt xs' ys'",
        "  end.",
        f"Fixpoint _check_top_comp (uids : list nat) (acts exps : list (grade {d_name})) : result unit (grade_error {d_name}) :=",
        "  match uids, acts, exps with",
        "  | [], _, _ => Ok tt",
        "  | u :: us, a :: acs, e :: exs =>",
        f"      if (@allowsb {d_name} a e) then _check_top_comp us acs exs",
        "      else Err (ErrBinderCompMismatch u a e)",
        "  | _, _, _ => Ok tt",
        "  end.",
        f"Fixpoint _check_top_type (uids : list nat) (acts : list (grade {d_name})) (ann_rows : list (list (grade {d_name})))",
        f"    (acc : list (grade {d_name})) (exps : list (option (grade {d_name}))) : result unit (grade_error {d_name}) :=",
        "  match uids, acts, exps with",
        "  | [], _, _ => Ok tt",
        "  | u :: us, a :: acs, Some e :: exs =>",
        f"      let tot := @add {d_name} a (hd (@zero {d_name}) acc) in",
        "      let next_acc := _vec_add_opt (tl acc) (hd [] ann_rows) in",
        f"      if (@allowsb {d_name} tot e) then _check_top_type us acs (tl ann_rows) next_acc exs",
        "      else Err (ErrBinderTypeMismatch u tot e)",
        "  | _ :: us, _ :: acs, None :: exs =>",
        "      let next_acc := _vec_add_opt (tl acc) (hd [] ann_rows) in",
        "      _check_top_type us acs (tl ann_rows) next_acc exs",
        "  | _, _, _ => Ok tt",
        "  end.",
        f"Definition _check_open_with_top (uids : list nat) (exps_s : list (grade {d_name})) (exps_r : list (option (grade {d_name})))",
        f"    (res : result (list (list (grade {d_name}))) (grade_error {d_name})) : result (list (list (grade {d_name}))) (grade_error {d_name}) :=",
        "  match res with",
        "  | Err e => Err e",
        "  | Ok rows =>",
        "      let comp := hd [] rows in",
        "      let typ := hd [] (tl rows) in",
        "      let anns := tl (tl (tl rows)) in",
        "      match _check_top_comp uids comp exps_s with",
        "      | Err e => Err e",
        "      | Ok tt =>",
        "          match _check_top_type uids typ anns [] exps_r with",
        "          | Err e => Err e",
        "          | Ok tt => Ok [[]; []; []]",
        "          end",
        "      end",
        "  end.",
        f"Fixpoint _apply_top_checks_aux (specs : list (list nat * list (grade {d_name}) * list (option (grade {d_name}))))",
        f"    (reps : list (result (list (list (grade {d_name}))) (grade_error {d_name})))",
        f"    : list (result (list (list (grade {d_name}))) (grade_error {d_name})) :=",
        "  match specs, reps with",
        "  | (uids, es, er) :: srest, r :: rrest => _check_open_with_top uids es er r :: _apply_top_checks_aux srest rrest",
        "  | _, _ => []",
        "  end.",
    ])

    all_non_core = all(defn.context != "core" for defn in definitions)
    closed_reports: list[str] = []
    open_reports: list[str] = []
    top_specs: list[str] = []
    symbolic_checks: list[str] = []
    symbolic_sum_demands: list[str] = []

    for defn in definitions:
        num = defn.index
        lines.append(f"Definition source_closed_term_{num} : cterm {d_name} := {defn.closed_term_gallina}.")
        lines.append(f"Definition source_closed_type_{num} : cty {d_name} := {defn.closed_expected_gallina}.")
        lines.append(f"Definition source_open_env_{num} : cenv {d_name} := {defn.open_env_gallina}.")
        lines.append(f"Definition source_open_term_{num} : cterm {d_name} := {defn.open_body_gallina}.")
        lines.append(f"Definition source_open_type_{num} : cty {d_name} := {defn.open_ret_gallina}.")
        open_call = f"({checker_name} (D := {d_name}) source_open_env_{num} source_open_term_{num} source_open_type_{num})"
        open_reports.append(open_call)
        if defn.context == "core":
            closed_reports.append(
                f"({checker_name} (D := {d_name}) [] source_closed_term_{num} source_closed_type_{num})"
            )
        else:
            uids_str = "[" + "; ".join(str(u) for u in defn.open_uids_db) + "]"
            es_str = "[" + "; ".join(defn.open_expected_s) + "]"
            er_str = "[" + "; ".join(
                f"Some ({er})" if er is not None else "None"
                for er in defn.open_expected_r
            ) + "]"
            top_specs.append(f"({uids_str}, {es_str}, {er_str})")
            if not all_non_core:
                closed_reports.append(
                    f"(_check_open_with_top {uids_str} {es_str} {er_str} {open_call})"
                )
        for demand, span in defn.symbolic_sum_demands:
            if domain in (GradeDomain.EXACT, GradeDomain.BOUND):
                symbolic_sum_demands.append(_to_rocq_bound_expr(demand))
            elif isinstance(domain, GradeDomain) and domain in _MODAL_NONZERO_SPECS:
                modal_dom, _, _, _ = _MODAL_NONZERO_SPECS[domain]
                symbolic_sum_demands.append(_to_rocq_gexpr(demand, domain, modal_dom))
            else:
                label = domain.name if isinstance(domain, CustomDomainSpec) else domain.value
                raise protocol.error(
                    "unsupported", f"symbolic sum matching in {label} requires nonzero demand evidence",
                    {"span": list(span)},
                )
        if isinstance(domain, CustomDomainSpec) and (defn.symbolic_gvars or defn.symbolic_obligations):
            raise protocol.error(
                "unsupported", f"symbolic grade replay requires a built-in domain, got '{domain.name}'", defn.source,
            )
        for act_g, exp_g, _, uid, demand_kind, exact_only in defn.symbolic_obligations:
            if domain == GradeDomain.BOUND:
                comparisons = _bound_alternative_count(act_g) * _bound_alternative_count(exp_g)
                if comparisons > _MAX_BOUND_COMPARISONS:
                    binder = defn.binders.get(uid)
                    subject = f"binder '{binder.name}'" if binder is not None else f"definition '{defn.name}'"
                    error = protocol.error(
                        "grade",
                        f"{subject} has an unresolved symbolic bounded {demand_kind} demand: "
                        f"branch comparison budget of {_MAX_BOUND_COMPARISONS} polynomial pairs exceeded",
                        defn.source if binder is None else {"span": binder.span},
                    )
                    error.budget_exhausted = True
                    raise error
                if comparisons > 1:
                    demand = _to_rocq_bound_expr(act_g)
                    allowance = _to_rocq_bound_expr(exp_g)
                    if exact_only:
                        symbolic_checks.append(
                            f"(bound_expr_allowsb {demand} {allowance} && bound_expr_allowsb {allowance} {demand})"
                        )
                    else:
                        symbolic_checks.append(f"(bound_expr_allowsb {demand} {allowance})")
                    continue
            use_sub = subgraded and not exact_only
            g_dom = base_dom if use_sub else d_name
            g_act = _to_rocq_gexpr(act_g, domain, g_dom)
            g_exp = _to_rocq_gexpr(exp_g, domain, g_dom)
            if use_sub:
                symbolic_checks.append(f"(@gexpr_allowsb {base_dom} {g_act} {g_exp})")
            else:
                symbolic_checks.append(f"(@gexpr_eqb {d_name} {g_act} {g_exp})")

    if all_non_core:
        specs_lit = f"[{'; '.join(top_specs)}]"
        lines.extend([
            f"Definition source_reports : list (result (list (list (grade {d_name}))) (grade_error {d_name})) :=",
            f"  [{'; '.join(open_reports)}].",
            f"Definition source_checks : list (result (list (list (grade {d_name}))) (grade_error {d_name})) :=",
            f"  _apply_top_checks_aux {specs_lit} source_reports.",
            f"Definition source_symbolic : list bool := [{'; '.join(symbolic_checks)}].",
            "Set Printing Width 100000.",
            "Set Printing Depth 100000.",
            f"Eval vm_compute in (let r := source_reports in [_apply_top_checks_aux {specs_lit} r; r]).",
            "Eval vm_compute in source_symbolic.",
        ])
    else:
        lines.extend([
            f"Definition source_checks : list (result (list (list (grade {d_name}))) (grade_error {d_name})) :=",
            f"  [{'; '.join(closed_reports)}].",
            f"Definition source_reports : list (result (list (list (grade {d_name}))) (grade_error {d_name})) :=",
            f"  [{'; '.join(open_reports)}].",
            f"Definition source_symbolic : list bool := [{'; '.join(symbolic_checks)}].",
            "Set Printing Width 100000.",
            "Set Printing Depth 100000.",
            "Eval vm_compute in source_checks.",
            "Eval vm_compute in source_reports.",
            "Eval vm_compute in source_symbolic.",
        ])
    if symbolic_sum_demands:
        if isinstance(domain, GradeDomain) and domain in _MODAL_NONZERO_SPECS:
            modal_dom, nonzero_b, _, _ = _MODAL_NONZERO_SPECS[domain]
            lines.extend([
                f"Definition source_sum_demands : list (GradeExpr {modal_dom}) := [{'; '.join(symbolic_sum_demands)}].",
                f"Eval vm_compute in map {nonzero_b} source_sum_demands.",
            ])
        else:
            lines.extend([
                f"Definition source_sum_demands : list BoundExpr := [{'; '.join(symbolic_sum_demands)}].",
                "Eval vm_compute in map bound_expr_positiveb source_sum_demands.",
            ])
    symbolic_proof = "Proof. vm_compute. reflexivity. Qed." if symbolic_checks else "Proof. reflexivity. Qed."
    lines.extend([
        "Example source_symbolic_ok : forallb (fun b => b) source_symbolic = true.",
        symbolic_proof,
    ])
    if symbolic_sum_demands:
        if isinstance(domain, GradeDomain) and domain in _MODAL_NONZERO_SPECS:
            modal_dom, nonzero_b, nonzero_thm, zero_lit = _MODAL_NONZERO_SPECS[domain]
            lines.extend([
                f"Example source_sum_demands_ok : forallb {nonzero_b} source_sum_demands = true.",
                "Proof. vm_compute. reflexivity. Qed.",
                "Theorem source_sum_demands_positive : forall demand,",
                f"  In demand source_sum_demands -> forall rho, eval_gexpr (D := {modal_dom}) rho demand <> {zero_lit}.",
                "Proof.",
                f"  intros demand H. apply {nonzero_thm}.",
                "  pose proof source_sum_demands_ok as Hchecked.",
                "  apply forallb_forall with (x := demand) in Hchecked; assumption.",
                "Qed.",
            ])
        else:
            lines.extend([
                "Example source_sum_demands_ok : forallb bound_expr_positiveb source_sum_demands = true.",
                "Proof. vm_compute. reflexivity. Qed.",
                "Theorem source_sum_demands_positive : forall demand,",
                "  In demand source_sum_demands -> forall rho, 0 < eval_bound_expr rho demand.",
                "Proof.",
                "  intros demand H. apply bound_expr_positive_sound.",
                "  pose proof source_sum_demands_ok as Hchecked.",
                "  apply forallb_forall with (x := demand) in Hchecked; assumption.",
                "Qed.",
            ])
    return "\n".join(lines) + "\n"


def _run_rocq(compiler: list[str], directory: Path, unit: str) -> subprocess.CompletedProcess[str]:
    command = [*compiler, "-q", unit]
    deadline = REPLAY_DEADLINE.get()
    budget = 30.0 if deadline is None else min(30.0, deadline - time.monotonic())
    if budget <= 0:
        raise subprocess.TimeoutExpired(command, 0)
    return subprocess.run(command, cwd=directory, capture_output=True,
                          text=True, encoding="utf-8", check=False, timeout=budget)


def _tokenize_gallina_value(text: str) -> list[str]:
    tokens: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif ch in "()[];":
            tokens.append(ch)
            i += 1
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in "()[];":
                j += 1
            tokens.append(text[i:j])
            i = j
    return tokens


def _parse_gallina_value(tokens: list[str], pos: int) -> tuple[object, int]:
    tok = tokens[pos]
    if tok == "[":
        items: list[object] = []
        pos += 1
        while pos < len(tokens) and tokens[pos] != "]":
            if tokens[pos] == ";":
                pos += 1
                continue
            elems: list[object] = []
            while pos < len(tokens) and tokens[pos] not in (";", "]"):
                elem, pos = _parse_gallina_value(tokens, pos)
                elems.append(elem)
            items.append(elems[0] if len(elems) == 1 else tuple(elems))
        return items, pos + 1
    if tok == "(":
        parts: list[object] = []
        pos += 1
        while pos < len(tokens) and tokens[pos] != ")":
            item, pos = _parse_gallina_value(tokens, pos)
            parts.append(item)
        return tuple(parts), pos + 1
    if tok.isdigit():
        return int(tok), pos + 1
    if tok == "true":
        return True, pos + 1
    if tok == "false":
        return False, pos + 1
    return tok, pos + 1


def _extract_vm_evals(stdout: str) -> list[object]:
    """Parse each `= <value> : <type>` block printed by `Eval vm_compute in ...`."""
    results: list[object] = []
    pattern = re.compile(r"(?m)^\s*=\s*(.*?)\s*:\s*list\s+", re.DOTALL)
    for match in pattern.finditer(stdout):
        tokens = _tokenize_gallina_value(match.group(1))
        if tokens:
            parsed, _ = _parse_gallina_value(tokens, 0)
            results.append(parsed)
    return results




def _format_grade_display(val: object, domain: GradeDomain | CustomDomainSpec) -> str:
    if isinstance(val, bool):
        if domain == GradeDomain.PRESENCE:
            return "1" if val else "0"
        return "true" if val else "false"
    return str(val)


def _symbolic_relation(
    actual: GExpr, expected: GExpr, domain: GradeDomain | CustomDomainSpec, exact_only: bool,
) -> str:
    """Show the rejected relation without expanding products or branch alternatives."""
    spec = _domain_spec(domain)
    remaining = 64

    def show(expr: GExpr, *, factor: bool = False) -> str:
        nonlocal remaining
        remaining -= 1
        if remaining < 0:
            raise ValueError("grade display budget exceeded")
        if isinstance(expr, GVar):
            return expr.name
        if isinstance(expr, GLit):
            return _format_grade_display(expr.value, domain)
        if isinstance(expr, GJoin):
            return f"max({show(expr.lhs)}, {show(expr.rhs)})"
        if isinstance(expr, GAdd):
            text = f"{show(expr.lhs)} + {show(expr.rhs)}"
            return f"({text})" if factor else text
        if isinstance(expr, GMul):
            if isinstance(expr.lhs, GLit) and str(expr.lhs.value) == spec.one:
                return show(expr.rhs, factor=factor)
            if isinstance(expr.rhs, GLit) and str(expr.rhs.value) == spec.one:
                return show(expr.lhs, factor=factor)
            return f"{show(expr.lhs, factor=True)} * {show(expr.rhs, factor=True)}"
        raise ValueError("unresolved grade expression")

    relation = "<=" if spec.subgraded and not exact_only else "="
    try:
        text = f" (required {show(actual)} {relation} {show(expected)})"
    except ValueError:
        return ""
    return text if len(text.encode("utf-8")) <= 512 else ""


def _unwrap_result_item(item: object) -> tuple[str, object]:
    # item can be ('Ok', rows) or ('Err', err_tuple)
    if isinstance(item, tuple) and len(item) >= 2:
        tag = item[0]
        if tag in ("Ok", "Err"):
            return str(tag), item[1]
    raise RuntimeError(f"unexpected Rocq result shape: {item!r}")


def _raise_decoded_grade_error(
    protocol: _SurfaceSyntaxDecoder,
    defn: _Definition,
    err_obj: object,
    domain: GradeDomain | CustomDomainSpec,
) -> None:
    order = domain.name if isinstance(domain, CustomDomainSpec) else _domain_spec(domain).label
    err_tuple = err_obj if isinstance(err_obj, tuple) else (err_obj,)
    ctor = str(err_tuple[0])

    if ctor == "ErrBinderCompMismatch" and len(err_tuple) >= 4:
        binder_uid = cast("int", err_tuple[1])
        actual_s = _format_grade_display(err_tuple[2], domain)
        expected_s = _format_grade_display(err_tuple[3], domain)
        meta = defn.binders.get(binder_uid)
        if meta is not None:
            raise protocol.error(
                "grade",
                f"binder '{meta.name}' fails {order} computation demand (expected {expected_s}, got {actual_s})",
                {"span": meta.span},
            )
        raise protocol.error(
            "grade",
            f"term fails {order} computation demand (expected {expected_s}, got {actual_s})",
            defn.source,
        )

    if ctor == "ErrBinderTypeMismatch" and len(err_tuple) >= 4:
        binder_uid = cast("int", err_tuple[1])
        actual_r = _format_grade_display(err_tuple[2], domain)
        expected_r = _format_grade_display(err_tuple[3], domain)
        meta = defn.binders.get(binder_uid)
        if meta is not None:
            raise protocol.error(
                "grade",
                f"binder '{meta.name}' fails {order} type-use demand (expected {expected_r}, got {actual_r})",
                {"span": meta.span},
            )
        raise protocol.error(
            "grade",
            f"term fails {order} type-use demand (expected {expected_r}, got {actual_r})",
            defn.source,
        )

    if ctor == "ErrMotiveMismatch":
        raise protocol.error(
            "grade",
            f"term fails {order} computation demand, modal motive specialization mismatch ({err_obj})",
            defn.source,
        )
    if ctor == "ErrTypeMismatch":
        if isinstance(err_obj, tuple) and len(err_obj) >= 3:
            act_t, exp_t = err_obj[1], err_obj[2]
            if (isinstance(act_t, tuple) and isinstance(exp_t, tuple)
                    and act_t and exp_t and act_t[0] == "CPi" and exp_t[0] == "CPi"
                    and len(act_t) >= 4 and len(exp_t) >= 4 and act_t[2] != exp_t[2]):
                raise protocol.error(
                    "grade",
                    f"callback fails {order} computation demand (expected {exp_t[2]}, got {act_t[2]}) / differs from the declared dependent type ({err_obj})",
                    defn.source,
                )
            if (isinstance(act_t, tuple) and isinstance(exp_t, tuple)
                    and act_t and exp_t and act_t[0] == "CBox" and exp_t[0] == "CBox"
                    and len(act_t) >= 2 and len(exp_t) >= 2 and act_t[1] != exp_t[1]):
                raise protocol.error(
                    "grade",
                    f"box grade fails {order} computation demand and differs from the declared dependent type (expected {exp_t[1]}, got {act_t[1]})",
                    defn.source,
                )
            if (isinstance(act_t, tuple) and isinstance(exp_t, tuple)
                    and act_t and exp_t and act_t[0] == "CUniv" and exp_t[0] == "CUniv"):
                raise protocol.error(
                    "grade",
                    f"inferred graded type differs from the declared dependent type / fails {order} computation demand or natural-index checking ({err_obj})",
                    defn.source,
                )
            if (isinstance(act_t, tuple) and isinstance(exp_t, tuple)
                    and act_t and exp_t and act_t[0] == "CVec" and exp_t[0] == "CVec"):
                raise protocol.error(
                    "grade",
                    f"inferred graded type differs from the declared dependent type / fails {order} computation demand or natural-index checking ({err_obj})",
                    defn.source,
                )
        raise protocol.error(
            "grade",
            f"inferred graded type differs from the declared dependent type ({err_obj})",
            defn.source,
        )
    if ctor == "ErrSubgradeFailed":
        raise protocol.error(
            "grade",
            f"inferred graded type differs from the declared dependent type (subgrade failed: {err_obj})",
            defn.source,
        )
    if ctor == "ErrUniverseLevel" and len(err_tuple) >= 3:
        raise protocol.error(
            "grade",
            f"universe level mismatch in polymorphic application (expected Type<{err_tuple[2]}>, got Type<{err_tuple[1]}>)",
            defn.source,
        )
    if ctor == "ErrBranchMismatch":
        # [branch_vec](../rocq/graded_core.v#branch_vec) carries the demand row on failure.
        tag = err_tuple[1] if len(err_tuple) > 1 else None
        reason = {
            0: "computation demand",
            1: "type-use demand",
            2: "computation demand",
            3: "natural-index demand",
            4: "computation demand (zero match demand)",
            5: "record field demand count",
            6: "record field binder count",
        }.get(tag, "demand")
        raise protocol.error(
            "grade",
            f"term fails {order} {reason} in branch checking ({err_obj})",
            defn.source,
        )
    raise protocol.error(
        "grade",
        f"term fails {order} computation demand or natural-index checking ({err_obj})",
        defn.source,
    )


def _verdict(lowerer: _CoreLowerer, replay: subprocess.CompletedProcess[str]) -> list[list[list[object]]]:
    evals = _extract_vm_evals(replay.stdout)
    sum_spans = [span for defn in lowerer.definitions for _, span in defn.symbolic_sum_demands]
    all_non_core = all(defn.context != "core" for defn in lowerer.definitions)
    if all_non_core:
        if (
            len(evals) < 2
            or not isinstance(evals[0], list)
            or len(evals[0]) != 2
            or (sum_spans and len(evals) < 3)
        ):
            raise RuntimeError(f"graded core replay gave incomplete verdict: {replay.stderr.strip()}")
        pair = cast("list[list[object]]", evals[0])
        closed_eval = pair[0]
        open_eval = pair[1]
        symbolic_eval = cast("list[object]", evals[1])
        sum_eval = cast("list[object]", evals[2]) if sum_spans else []
    else:
        if len(evals) < 2 or (sum_spans and len(evals) < 4):
            raise RuntimeError(f"graded core replay gave incomplete verdict: {replay.stderr.strip()}")
        closed_eval = cast("list[object]", evals[0])
        open_eval = cast("list[object]", evals[1])
        symbolic_eval = cast("list[object]", evals[2]) if len(evals) >= 3 else []
        sum_eval = cast("list[object]", evals[3]) if sum_spans else []

    for defn, closed_item in zip(lowerer.definitions, closed_eval, strict=True):
        tag, payload = _unwrap_result_item(closed_item)
        if tag == "Err":
            _raise_decoded_grade_error(lowerer.protocol, defn, payload, defn.domain)

    parsed_rows: list[list[list[object]]] = []
    for defn, open_item in zip(lowerer.definitions, open_eval, strict=True):
        tag, payload = _unwrap_result_item(open_item)
        if tag == "Err":
            _raise_decoded_grade_error(lowerer.protocol, defn, payload, defn.domain)
        raw_rows = cast("list[list[object]]", payload)
        parsed_rows.append([[_format_grade_atom(v) for v in row] for row in raw_rows])

    for span, positive in zip(sum_spans, sum_eval, strict=True):
        if positive is False:
            raise lowerer.protocol.error(
                "grade", "sum match demand must be nonzero for every grade assignment", {"span": list(span)},
            )

    symbolic_binders = (
        (defn, obligation)
        for defn in lowerer.definitions
        for obligation in defn.symbolic_obligations
    )
    for (defn, obligation), sym_ok in zip(symbolic_binders, symbolic_eval, strict=True):
        if sym_ok is False:
            actual, expected, name, uid, demand_kind, exact_only = obligation
            order = defn.domain.name if isinstance(defn.domain, CustomDomainSpec) else _domain_spec(defn.domain).label
            binder = defn.binders.get(uid)
            subject = f"binder '{name}'" if binder is not None else f"definition '{defn.name}'"
            relation = _symbolic_relation(actual, expected, defn.domain, exact_only)
            raise lowerer.protocol.error(
                "grade",
                f"{subject} fails symbolic {order} {demand_kind} demand verification{relation}",
                defn.source if binder is None else {"span": binder.span},
            )

    if replay.returncode:
        raise RuntimeError(f"graded core certificate failed: {replay.stderr.strip()}")
    return parsed_rows


def _rocq_top_command(compiler: list[str]) -> list[str] | None:
    if len(compiler) >= 2 and Path(compiler[-2]).name == "rocq" and compiler[-1] == "c":
        return [*compiler[:-1], "top", "-q"]
    return None


def _format_rocq_row_literal(row: list[object], domain: GradeDomain | CustomDomainSpec) -> str:
    presence = _domain_spec(domain).domain == GradeDomain.PRESENCE

    def fmt(val: object) -> str:
        if isinstance(val, int) and presence:
            return "true" if val > 0 else "false"
        if isinstance(val, bool):
            return "true" if val else "false"
        return str(val)
    return "[" + "; ".join(fmt(v) for v in row) + "]"


def _pinned_theorems(lowerer: _CoreLowerer, rows: list[list[list[object]]]) -> str:
    domain = lowerer.domain
    spec = _domain_spec(domain)
    d_name = spec.rocq_domain
    soundness_theorem = spec.soundness_theorem
    pinned_items = [
        "Ok [" + "; ".join(_format_rocq_row_literal(subrow, domain) for subrow in defn_rows) + "]"
        for defn_rows in rows
    ]
    pinned_open = "; ".join(pinned_items)
    pinned_closed = "; ".join("Ok [[]; []; []]" for _ in rows)
    # Acceptance and soundness consume the checked row equalities without
    # evaluating the source checker again.
    if all(defn.context != "core" for defn in lowerer.definitions):
        pinned_theorems = (
            f"Example source_rows_match : source_reports = [{pinned_open}].\n"
            "Proof. vm_compute. reflexivity. Qed.\n"
            f"Example source_checks_match : source_checks = [{pinned_closed}].\n"
            "Proof. unfold source_checks. rewrite source_rows_match. vm_compute. reflexivity. Qed.\n"
            "Example source_checks_ok : forallb accepted source_checks = true.\n"
            "Proof. rewrite source_checks_match. reflexivity. Qed.\n"
            "Example source_replays : forallb accepted source_reports = true.\n"
            "Proof. rewrite source_rows_match. reflexivity. Qed.\n"
        )
    else:
        pinned_theorems = (
            f"Example source_checks_match : source_checks = [{pinned_closed}].\n"
            "Proof. vm_compute. reflexivity. Qed.\n"
            f"Example source_rows_match : source_reports = [{pinned_open}].\n"
            "Proof. vm_compute. reflexivity. Qed.\n"
            "Example source_checks_ok : forallb accepted source_checks = true.\n"
            "Proof. rewrite source_checks_match. reflexivity. Qed.\n"
            "Example source_replays : forallb accepted source_reports = true.\n"
            "Proof. rewrite source_rows_match. reflexivity. Qed.\n"
        )
    last_defn = lowerer.definitions[-1]
    last_idx = last_defn.index
    if last_defn.context == "core":
        is_sub = spec.subgraded
        pinned_theorems += (
            f"Theorem source_closed_sound : exists j exp_row,\n"
            f"  CEnvWf (D := {d_name}) [] /\\\n"
            f"  CoreDerives [] source_closed_term_{last_idx} j /\\\n"
            f"  CTypeDemand [] source_closed_type_{last_idx} exp_row /\\\n"
            f"  {'Subty [] (cresult_type j) source_closed_type_' + str(last_idx) if is_sub else 'cty_alpha_eq (cresult_type j) source_closed_type_' + str(last_idx)} /\\\n"
            f"  [[]; []; []] = ccomp_demand j :: ctype_demand_row j :: exp_row :: map (@ctype_uses {d_name}) [].\n"
            f"Proof. apply {soundness_theorem}.\n"
            "  exact (f_equal (fun rows => last rows (Ok [])) source_checks_match).\n"
            "Qed.\n"
        )
    else:
        pinned_theorems += (
            f"Theorem source_closed_sound : exists j exp_row,\n"
            f"  CEnvWf (D := {d_name}) source_open_env_{last_idx} /\\\n"
            f"  CoreDerives source_open_env_{last_idx} source_open_term_{last_idx} j /\\\n"
            f"  CTypeDemand source_open_env_{last_idx} source_open_type_{last_idx} exp_row.\n"
            f"Proof.\n"
            f"  destruct ({soundness_theorem} {d_name} source_open_env_{last_idx} source_open_term_{last_idx} source_open_type_{last_idx}\n"
            f"    {pinned_items[-1].replace('Ok ', '', 1)}) as [j [exp_row [Hwf [Hd [Ht _]]]]].\n"
            "  - exact (f_equal (fun rows => last rows (Ok [])) source_rows_match).\n"
            f"  - exists j, exp_row. repeat split; assumption.\n"
            f"Qed.\n"
        )
    if (graph := lowerer.capture_graph) is not None:
        direct_rows = (*graph.captures[graph.parameter_count:], graph.result)
        rocq_rows = [
            _format_rocq_row_literal(
                [row.get(i, 0) for i in reversed(range(length))], domain,
            )
            for length, row in enumerate(direct_rows, start=graph.parameter_count)
        ]
        pinned_theorems += (
            f"Example source_capture_rows_match :\n"
            f"  source_capture_rows source_open_env_{last_idx} source_open_term_{last_idx}\n"
            f"  = Ok [{'; '.join(rocq_rows)}].\n"
            "Proof. vm_compute. reflexivity. Qed.\n"
        )
    return pinned_theorems


class _PersistentRocqSession:
    """Long-lived ``rocq top -q`` worker keeping graded support units loaded across declarations."""

    def __init__(self, top_cmd: list[str], directory: Path) -> None:
        self._top_cmd = list(top_cmd)
        self._directory = directory
        self._cond = threading.Condition()
        self._lock = threading.Lock()
        self._out_lines: list[str] = []
        self._err_lines: list[str] = []
        self._stdout_eof = False
        self._closed = False
        self._seq = 0
        self._proc = subprocess.Popen(
            self._top_cmd,
            cwd=directory,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
        )
        if self._proc.stdin is None or self._proc.stdout is None or self._proc.stderr is None:
            self.close()
            raise RuntimeError("failed to open rocq top stdio pipes")
        self._stdin = self._proc.stdin
        self._stdout = self._proc.stdout
        self._stderr = self._proc.stderr
        self._out_thread = threading.Thread(
            target=self._drain, args=(self._stdout, self._out_lines, True), daemon=True,
        )
        self._err_thread = threading.Thread(
            target=self._drain, args=(self._stderr, self._err_lines, False), daemon=True,
        )
        self._out_thread.start()
        self._err_thread.start()
        try:
            self._load_prelude()
        except BaseException:
            self.close()
            raise

    def _load_prelude(self) -> None:
        self._stdin.write(_CERT_HEADER + "Eval vm_compute in (tt, 0).\n")
        self._stdin.flush()
        self._wait_sentinel(0, 0)
        with self._cond:
            init_err = "".join(self._err_lines)
        if "Error:" in init_err:
            raise RuntimeError(f"graded support prelude failed to load: {init_err.strip()}")

    @property
    def is_alive(self) -> bool:
        return not self._closed and self._proc.poll() is None

    def _drain(self, stream: TextIO, lines: list[str], is_stdout: bool) -> None:
        try:
            with suppress(ValueError, OSError):
                while line := stream.readline():
                    with self._cond:
                        lines.append(line)
                        self._cond.notify_all()
        finally:
            with self._cond:
                if is_stdout:
                    self._stdout_eof = True
                self._cond.notify_all()

    @staticmethod
    def _remaining(top_cmd: list[str]) -> float:
        deadline = REPLAY_DEADLINE.get()
        budget = 30.0 if deadline is None else min(30.0, deadline - time.monotonic())
        if budget <= 0:
            raise subprocess.TimeoutExpired(top_cmd, 0)
        return budget

    def _wait_sentinel(self, out_start: int, marker: int) -> None:
        expected_output = f"     = (tt, {marker})"
        budget = self._remaining(self._top_cmd)
        deadline_ts = time.monotonic() + budget
        with self._cond:
            scan_idx = out_start
            while not self._closed:
                while scan_idx < len(self._out_lines):
                    if expected_output in self._out_lines[scan_idx]:
                        return
                    scan_idx += 1
                if self._stdout_eof:
                    raise RuntimeError("rocq top exited unexpectedly during graded replay")
                rem = deadline_ts - time.monotonic()
                if rem <= 0:
                    raise subprocess.TimeoutExpired(self._top_cmd, budget)
                self._cond.wait(timeout=rem)
            raise RuntimeError("persistent rocq top session was closed")

    def _close_module(self, mod_name: str, marker: int) -> bool:
        if self._proc.poll() is not None:
            return False
        with self._cond:
            out_start = len(self._out_lines)
            err_start = len(self._err_lines)
        self._stdin.write(f"Abort All.\nEnd {mod_name}.\nEval vm_compute in (tt, {marker}).\n")
        self._stdin.flush()
        self._wait_sentinel(out_start, marker)
        with self._cond:
            phase_err = "".join(self._err_lines[err_start:])
        healthy = self._proc.poll() is None and "Error:" not in phase_err
        if not healthy:
            self.close()
        return healthy

    def check_refusal(self, certificate: str) -> tuple[int, str]:
        with self._lock:
            if not self.is_alive:
                raise RuntimeError("persistent rocq top session is not running")
            if not certificate.startswith(_CERT_HEADER):
                raise ValueError("certificate missing expected support header")
            body = certificate[len(_CERT_HEADER) :]
            self._seq += 1
            seq = self._seq
            mod_name = f"_HFRefusal_{seq}"
            try:
                with self._cond:
                    out_start = len(self._out_lines)
                    err_start = len(self._err_lines)
                self._stdin.write(
                    f"Module {mod_name}.\n{body}\nAbort All.\nEnd {mod_name}.\n"
                    f"Eval vm_compute in (tt, {2 * seq}).\n"
                )
                self._stdin.flush()
                self._wait_sentinel(out_start, 2 * seq)
                with self._cond:
                    phase_err = "".join(self._err_lines[err_start:])
                rc = 1 if (self._proc.poll() is not None or "Error:" in phase_err) else 0
                probe = f"_HFCheck_{seq}"
                with self._cond:
                    p_out = len(self._out_lines)
                    p_err = len(self._err_lines)
                self._stdin.write(
                    f"Module {probe}. End {probe}.\nEval vm_compute in (tt, {2 * seq + 1}).\n"
                )
                self._stdin.flush()
                self._wait_sentinel(p_out, 2 * seq + 1)
                with self._cond:
                    probe_err = "".join(self._err_lines[p_err:])
                if self._proc.poll() is not None or "Error:" in probe_err:
                    self.close()
            except BaseException:
                self.close()
                raise
            return rc, phase_err

    def replay(self, lowerer: _CoreLowerer, certificate: str) -> tuple[list[list[object]], str]:
        with self._lock:
            if not self.is_alive:
                raise RuntimeError("persistent rocq top session is not running")
            if not certificate.startswith(_CERT_HEADER):
                raise ValueError("certificate missing expected support header")
            body = certificate[len(_CERT_HEADER) :]
            self._seq += 1
            seq = self._seq
            mod_name = f"_HFReplay_{seq}"
            try:
                return self._run_replay_round(lowerer, certificate, body, mod_name, seq)
            except HoldFastError:
                raise
            except BaseException:
                self.close()
                raise

    def _run_replay_round(
        self,
        lowerer: _CoreLowerer,
        certificate: str,
        body: str,
        mod_name: str,
        seq: int,
    ) -> tuple[list[list[object]], str]:
        with self._cond:
            out_start = len(self._out_lines)
            err_start = len(self._err_lines)
        self._stdin.write(
            f"Module {mod_name}.\n{body}\n"
            f"Eval vm_compute in (tt, {2 * seq}).\n"
        )
        self._stdin.flush()
        self._wait_sentinel(out_start, 2 * seq)
        with self._cond:
            phase1_out = "".join(self._out_lines[out_start:])
            phase1_err = "".join(self._err_lines[err_start:])
        rc = 0 if self._proc.poll() is None else int(self._proc.returncode)
        if rc == 0 and "Error:" in phase1_err:
            rc = 1
        try:
            rows = _verdict(
                lowerer,
                subprocess.CompletedProcess(self._top_cmd, rc, phase1_out, phase1_err),
            )
        except HoldFastError:
            if not self._close_module(mod_name, 2 * seq + 1):
                self.close()
            raise
        if self._proc.poll() is not None:
            raise RuntimeError("graded source prover exited before row pin")
        pinned = _pinned_theorems(lowerer, rows)
        with self._cond:
            out2_start = len(self._out_lines)
            err2_start = len(self._err_lines)
        self._stdin.write(
            f"{pinned}Check source_rows_match.\nEnd {mod_name}.\n"
            f"Eval vm_compute in (tt, {2 * seq + 1}).\n"
        )
        self._stdin.flush()
        self._wait_sentinel(out2_start, 2 * seq + 1)
        with self._cond:
            phase2_out = "".join(self._out_lines[out2_start:])
            phase2_err = "".join(self._err_lines[err2_start:])
        if (
            self._proc.poll() is not None
            or "Error:" in phase2_err
            or "source_rows_match\n     : source_reports =" not in phase2_out
        ):
            raise RuntimeError(f"graded demand certificate failed: {phase2_err.strip()}")
        return rows[-1], certificate + pinned

    def close(self) -> None:
        with self._cond:
            if self._closed:
                return
            self._closed = True
            self._cond.notify_all()
        if self._proc.poll() is None:
            with suppress(OSError):
                self._stdin.write("Quit.\n")
                self._stdin.flush()
            with suppress(OSError, subprocess.SubprocessError):
                self._proc.wait(timeout=1)
        if self._proc.poll() is None:
            with suppress(OSError):
                self._proc.kill()
            with suppress(OSError, subprocess.SubprocessError):
                self._proc.wait(timeout=2)
        with suppress(OSError):
            self._stdin.close()
        with suppress(OSError):
            self._stdout.close()
        with suppress(OSError):
            self._stderr.close()


class SharedReplayContext:
    """Reusable Rocq support and replay session for one source, package, or command process."""

    def __init__(self, stack: ExitStack, *, prefix: str = "holdfast-graded-pkg-",
                 compiler: list[str] | None = None, use_cache: bool = False) -> None:
        self._stack = stack
        self._prefix = prefix
        self._compiler = compiler
        self._use_cache = use_cache
        self._directory: Path | None = None
        self._hashes: dict[str, str] = {}
        self.session: _PersistentRocqSession | None = None

    def _close_session(self) -> None:
        if self.session is not None:
            self.session.close()
            self.session = None

    def _prepare(self, root: Path) -> tuple[list[str], Path, dict[str, str]]:
        compiler = self._compiler if self._compiler is not None else proofenv.rocq_command()
        self._compiler = compiler
        if self._directory is None:
            with ExitStack() as preparing:
                directory = Path(preparing.enter_context(tempfile.TemporaryDirectory(prefix=self._prefix)))
                self._hashes = rocq_cache.materialize_repo_units(root, directory, SUPPORT_FILES, compiler=compiler)
                self._stack.enter_context(preparing.pop_all())
                self._stack.callback(self._close_session)
                self._directory = directory
        return compiler, self._directory, dict(self._hashes)

    def _session_for(self, top_cmd: list[str], directory: Path) -> _PersistentRocqSession:
        if self.session is None or not self.session.is_alive:
            self._close_session()
            self.session = _PersistentRocqSession(top_cmd, directory)
        return self.session

    def replay(
        self, root: Path, lowerer: _CoreLowerer, certificate: str, *, batch_only: bool = False,
    ) -> tuple[dict[str, str], list[list[object]], str]:
        compiler = self._compiler if self._compiler is not None else proofenv.rocq_command()
        self._compiler = compiler
        _remaining_timeout(compiler)
        if batch_only or not self._use_cache or not _replay_cache_allowed():
            return self._replay_live(root, lowerer, certificate, batch_only)
        support_hashes = _support_hashes(root)
        cache_info = _replay_cache_key(compiler, support_hashes, lowerer, certificate)
        if cache_info is None:
            return self._replay_live(root, lowerer, certificate, batch_only)
        cache_root, replay_key = cache_info
        entry = cache_root / replay_key
        cached = _read_replay_cache(entry, replay_key)
        _remaining_timeout(compiler)
        if cached is not None:
            return support_hashes, cached[0], cached[1]

        cache_root.mkdir(parents=True, exist_ok=True)
        lock = FileLock(cache_root / f"{replay_key}.lock")
        try:
            lock.acquire(timeout=_remaining_timeout(compiler))
        except Timeout as error:
            raise subprocess.TimeoutExpired(compiler, 0) from error
        try:
            cached = _read_replay_cache(entry, replay_key)
            _remaining_timeout(compiler)
            if cached is not None:
                return support_hashes, cached[0], cached[1]
            if self._directory is not None and self._hashes != support_hashes:
                self._close_session()
                self._directory = None
            hashes, demand, checked = self._replay_live(root, lowerer, certificate, batch_only)
            _remaining_timeout(compiler)
            if hashes != support_hashes:
                raise RuntimeError("graded replay support changed while preparing its proof")
            if entry.is_symlink():
                raise ValueError(f"graded replay cache entry is a symlink: {entry}")
            entry.mkdir(exist_ok=True)
            publish_report(entry / "receipt.json", {
                "key": replay_key, "demand": demand, "checked": checked,
                "checked_sha256": sha256_bytes(checked.encode("utf-8")),
            })
            return hashes, demand, checked
        finally:
            lock.release()

    def _replay_live(
        self, root: Path, lowerer: _CoreLowerer, certificate: str, batch_only: bool,
    ) -> tuple[dict[str, str], list[list[object]], str]:
        compiler, directory, hashes = self._prepare(root)
        top_cmd = (None if batch_only or not certificate.startswith(_CERT_HEADER)
                   else _active_rocq_top_command()(compiler))
        if top_cmd is None:
            demand, checked = _active_replay()(compiler, directory, lowerer, certificate)
        else:
            try:
                demand, checked = self._session_for(top_cmd, directory).replay(lowerer, certificate)
            except HoldFastError:
                if self.session is not None and not self.session.is_alive:
                    self._close_session()
                raise
            except Exception as error:
                self._close_session()
                if not self._use_cache or isinstance(error, subprocess.TimeoutExpired):
                    raise
                demand, checked = _active_replay()(compiler, directory, lowerer, certificate)
        return hashes, demand, checked


_CHECK_SESSION_LOCK = threading.RLock()
_CHECK_SESSION_STACK = ExitStack()
_CHECK_SESSION: tuple[tuple[Path, tuple[str, ...]], SharedReplayContext] | None = None


def _close_check_session() -> None:
    global _CHECK_SESSION  # noqa: PLW0603
    with _CHECK_SESSION_LOCK, suppress(Exception):
        _CHECK_SESSION = None
        _CHECK_SESSION_STACK.close()


atexit.register(_close_check_session)


def _default_replay_context(
    root: Path, compiler: list[str] | None = None, *, prefix: str = "holdfast-graded-source-",
) -> SharedReplayContext:
    global _CHECK_SESSION  # noqa: PLW0603
    active_compiler = compiler if compiler is not None else proofenv.rocq_command()
    key = root.resolve(), tuple(active_compiler)
    with _CHECK_SESSION_LOCK:
        if _CHECK_SESSION is None or _CHECK_SESSION[0] != key:
            _close_check_session()
            _CHECK_SESSION = key, SharedReplayContext(
                _CHECK_SESSION_STACK, prefix=prefix, compiler=active_compiler, use_cache=True,
            )
        return _CHECK_SESSION[1]


def _replay_check(
    root: Path, compiler: list[str], lowerer: _CoreLowerer, certificate: str,
) -> tuple[dict[str, str], list[list[object]], str]:
    if not _CHECK_SESSION_LOCK.acquire(timeout=_remaining_timeout(compiler)):
        raise subprocess.TimeoutExpired(compiler, 0)
    try:
        return _default_replay_context(root, compiler).replay(root, lowerer, certificate)
    finally:
        _CHECK_SESSION_LOCK.release()


def check_certificate_refusal(
    root: Path,
    directory: Path,
    certificate: str,
    *,
    compiler: list[str] | None = None,
    unit_name: str = "SourceProof.v",
) -> tuple[int, str]:
    """Run a tampered graded certificate live in Rocq via the shared persistent session or fallback compiler."""
    active_compiler = compiler if compiler is not None else proofenv.rocq_command()
    top_cmd = (
        _active_rocq_top_command()(active_compiler)
        if certificate.startswith(_CERT_HEADER) and rocq_cache.unpatched_subprocess()
        else None
    )
    if top_cmd is not None:
        if not _CHECK_SESSION_LOCK.acquire(timeout=_remaining_timeout(active_compiler)):
            raise subprocess.TimeoutExpired(active_compiler, 0)
        context: SharedReplayContext | None = None
        try:
            context = _default_replay_context(root, active_compiler)
            _, session_dir, _ = context._prepare(root)
            return context._session_for(top_cmd, session_dir).check_refusal(certificate)
        except subprocess.TimeoutExpired:
            if context is not None:
                context._close_session()
            raise
        except Exception:
            if context is not None:
                context._close_session()
        finally:
            _CHECK_SESSION_LOCK.release()
    (directory / unit_name).write_text(certificate, encoding="utf-8")
    refused = subprocess.run(
        [*active_compiler, unit_name], cwd=directory, capture_output=True, text=True, encoding="utf-8",
        check=False, timeout=30,
    )
    return refused.returncode, refused.stderr


def _replay(compiler: list[str], directory: Path, lowerer: _CoreLowerer,
            certificate: str) -> tuple[list[list[object]], str]:
    (directory / "SourceReplay.v").write_text(certificate, encoding="utf-8", newline="\n")
    rows = _verdict(lowerer, _run_rocq(compiler, directory, "SourceReplay.v"))
    pinned_theorems = _pinned_theorems(lowerer, rows)
    report = directory / "SourceReport.v"
    report.write_text(
        "From Stdlib Require Import Lists.List.\n"
        "Require Import graded_domains graded_domain_exprs graded_core graded_core_source SourceReplay.\n"
        "Import ListNotations GradedDomains GradedDomainExprs GradedCore GradedCoreSource.\n"
        + pinned_theorems,
        encoding="utf-8",
        newline="\n",
    )
    verified = _run_rocq(compiler, directory, report.name)
    if verified.returncode:
        raise RuntimeError(f"graded demand certificate failed: {verified.stderr.strip()}")
    return rows[-1], certificate + pinned_theorems


_ORIG_ROCQ_TOP_COMMAND_ID = id(_rocq_top_command)
_ORIG_SESSION_REPLAY_ID = id(_PersistentRocqSession.replay)
_ORIG_REPLAY_ID = id(_replay)


def _active_rocq_top_command() -> Callable[[list[str]], list[str] | None]:
    gs = sys.modules.get("toolchain.graded_source")
    if gs is not None:
        patched = getattr(gs, "_rocq_top_command", None)
        if callable(patched) and id(patched) != _ORIG_ROCQ_TOP_COMMAND_ID:
            return cast("Callable[[list[str]], list[str] | None]", patched)
    return _rocq_top_command


def _active_replay() -> Callable[[list[str], Path, _CoreLowerer, str], tuple[list[list[object]], str]]:
    gs = sys.modules.get("toolchain.graded_source")
    if gs is not None:
        patched = getattr(gs, "_replay", None)
        if callable(patched) and id(patched) != _ORIG_REPLAY_ID:
            return cast("Callable[[list[str], Path, _CoreLowerer, str], tuple[list[list[object]], str]]", patched)
    return _replay


def _replay_cache_allowed() -> bool:
    gs = sys.modules.get("toolchain.graded_source")
    gs_top = getattr(gs, "_rocq_top_command", _rocq_top_command) if gs is not None else _rocq_top_command
    gs_replay = getattr(gs, "_replay", _replay) if gs is not None else _replay
    return (
        rocq_cache.unpatched_subprocess()
        and id(_rocq_top_command) == _ORIG_ROCQ_TOP_COMMAND_ID
        and id(gs_top) == _ORIG_ROCQ_TOP_COMMAND_ID
        and id(_PersistentRocqSession.replay) == _ORIG_SESSION_REPLAY_ID
        and id(_replay) == _ORIG_REPLAY_ID
        and id(gs_replay) == _ORIG_REPLAY_ID
    )


def _capture_graph_fingerprint(lowerer: _CoreLowerer) -> dict[str, object] | None:
    graph = lowerer.capture_graph
    if graph is None:
        return None
    direct_rows = (*graph.captures[graph.parameter_count:], graph.result)
    return {
        "parameter_count": graph.parameter_count,
        "rows": [[[idx, row[idx]] for idx in sorted(row)] for row in direct_rows],
    }


def _support_hashes(root: Path) -> dict[str, str]:
    paths = [root / "tools" / "rocq" / name for name in SUPPORT_FILES]
    digests = file_sha256_many(paths)
    return {name: digests[path] for name, path in zip(SUPPORT_FILES, paths, strict=True)}


def _replay_cache_key(
    compiler: Sequence[str],
    support_hashes: dict[str, str],
    lowerer: _CoreLowerer,
    certificate: str,
) -> tuple[Path, str] | None:
    cache_root = rocq_cache.graded_replay_cache_root()
    comp_digest = rocq_cache.compiler_sha256(compiler)
    if cache_root is None or comp_digest is None:
        return None
    last_defn = lowerer.definitions[-1]
    domain = lowerer.domain
    dom_id: dict[str, object] = (
        {"custom": True, "name": domain.name, "projection": domain.projection.value}
        if isinstance(domain, CustomDomainSpec)
        else {"custom": False, "value": domain.value}
    )
    identity = json.dumps(
        {
            "schema": 1,
            "compiler_sha256": comp_digest,
            "compiler_args": list(compiler[1:]),
            "support": support_hashes,
            "certificate_sha256": sha256_bytes(certificate.encode("utf-8")),
            "capture": _capture_graph_fingerprint(lowerer),
            "last_context": last_defn.context,
            "last_index": last_defn.index,
            "domain": dom_id,
        },
        separators=(",", ":"),
        sort_keys=True,
    )
    return cache_root, sha256_bytes(identity.encode("utf-8"))


def _read_replay_cache(entry: Path, key: str) -> tuple[list[list[object]], str] | None:
    receipt_path = entry / "receipt.json"
    if not receipt_path.is_file():
        return None
    try:
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError):
        return None
    if not isinstance(receipt, dict) or receipt.get("key") != key:
        return None
    demand = receipt.get("demand")
    checked = receipt.get("checked")
    checked_digest = receipt.get("checked_sha256")
    if (
        not isinstance(demand, list)
        or not isinstance(checked, str)
        or not isinstance(checked_digest, str)
        or sha256_bytes(checked.encode("utf-8")) != checked_digest
    ):
        return None
    return cast("list[list[object]]", demand), checked
