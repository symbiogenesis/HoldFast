# SPDX-License-Identifier: Apache-2.0
"""Track typed holes, inline assertions, budget residuals and copy-guard, cleanup and post-match
loan conflicts by generation. Replay saved proofs in Rocq 9.3.0 with search disabled
and evaluate refactors against opaque providers.
"""

from __future__ import annotations

import contextlib
import json
import re
import subprocess
import tempfile
import threading
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Literal, cast
from unittest.mock import patch

from toolchain import (
    elaborate,
    elaborate_proofs,
    elaborate_types,
    loans,
    parser,
    proof_certificates,
    proofenv,
    rocq_cache,
    solver_ledger,
)
from toolchain.ast import HoldFastError, position
from toolchain.elaborate_holes import AssertionGoalError, OpenGoalsError
from toolchain.elaborate_types import CheckedElaboration, Node
from toolchain.hashing import file_sha256, sha256_bytes

type GoalKind = Literal["hole", "assertion", "loan-conflict", "obligation"]
type GoalStatus = Literal[
    "discharged",
    "unresolved",
    "pending-budget-exhausted",
    "stale-withdrawn",
    "refused",
]

_BUDGET_LOCK = threading.RLock()
_TOOLCHAIN_INPUTS: tuple[str, ...] = (
    "elaborate.py",
    "elaborate_types.py",
    "elaborate_proofs.py",
    "elaborate_holes.py",
    "elaborate_borrows.py",
    "elaborate_declarations.py",
    "elaborate_statements.py",
    "elaborate_intrinsics.py",
    "elaborate_solver.py",
    "proof_certificates.py",
    "slotted_egraph.py",
    "loans.py",
    "rocq_cache.py",
    "solver_ledger.py",
    "diagnostic_session.py",
)

_SITE_CREATED_RE = re.compile(r"created at line (\d+), column (\d+)")
_SITE_LIVE_USE_RE = re.compile(r"next live use at line (\d+), column (\d+)")
_SITE_PROPOSED_END_RE = re.compile(r"proposed loan end at line (\d+), column (\d+)")
_OUT_PARAM_RE = re.compile(r"'out' parameters? ([^;.\n]+?)(?: is| are) initialized")
_ENSURES_DEF_RE = re.compile(
    r"^Definition ((?:holdfast(?:_m[0-9a-f]+(?:_[0-9a-f]+)?)?_d\d+_[A-Za-z_][A-Za-z0-9_]*)"
    r"_ensures_\d+)\s*(?:\(|:)",
    flags=re.MULTILINE,
)
_ASSERT_EXPORT_RE = re.compile(
    r"^holdfast(?:_m[0-9a-f]+(?:_[0-9a-f]+)?)?_assert_(\d+)_(\d+)_(\d+)$"
)
_DECL_EXPORT_RE = re.compile(
    r"^holdfast(?:_m([0-9a-f]+(?:_[0-9a-f]+)?))?_d\d+_([A-Za-z_][A-Za-z0-9_]*)$"
)
_VAR_BINDER_RE = re.compile(r"\bholdfast_v\d+\b")
_DEFINITION_HEADER_RE = re.compile(r"^Definition ([A-Za-z0-9_']+)\s*:", flags=re.MULTILINE)
_MODULE_HEADER_RE = re.compile(r"^Module ([A-Za-z0-9_'.]+)\.", flags=re.MULTILINE)
_OPAQUE_RE = re.compile(r"^Opaque ([A-Za-z0-9_']+)\.", flags=re.MULTILINE)

_LOAN_CONFLICT_KEYWORDS: tuple[str, ...] = (
    "loan",
    "borrow",
    "suspended",
    "restored",
    "restores",
    "disjoint",
    "view",
    "slice",
    "copyprefix",
    "span.length",
    "span index",
    "span indexed",
    "span.canread",
    "span.canwrite",
    "span.restore",
    "'?'",
    "'out' parameter",
    "unexamined result",
    "invariant",
    "escaped",
    "moved",
    "cleanup",
    "preparation",
)


@dataclass(frozen=True)
class SearchBudget:
    """Frozen elaboration and proof-search limits for a diagnostic session."""

    max_work: int = 200_000
    max_reductions: int = 20_000
    max_explain_steps: int = 128
    max_nat_bound_joins: int = 256
    max_nat_affine_pairs: int = proof_certificates.MAX_NAT_AFFINE_PAIRS


@dataclass(frozen=True)
class GoalRecord:
    """One contextual diagnostic or proof obligation bound to a session generation."""

    goal_id: str
    kind: GoalKind
    line: int
    column: int
    span: tuple[int, int]
    proposition: str
    local_facts: tuple[str, ...]
    status: GoalStatus
    generation: int
    binding_sha256: str
    conflict_spans: tuple[tuple[int, int], ...] = ()
    hit_limit: str | None = None


@dataclass(frozen=True)
class CertificateRecord:
    """Replayable, kernel-checked proof certificate bound to exact semantic inputs."""

    goal_id: str
    module: str
    proposition_sha256: str
    consumed_facts_sha256: str
    closure_sha256: str
    producer_sha256: str
    gallina_unit: str
    checked_theorems: tuple[str, ...]
    status: GoalStatus = "discharged"


@dataclass(frozen=True)
class SessionResult:
    """Snapshot of session diagnostics, goals, certificates, and replay counters."""

    generation: int
    status: GoalStatus
    closure_sha256: str
    goals: tuple[GoalRecord, ...]
    diagnostics: tuple[str, ...]
    certificates: tuple[CertificateRecord, ...]
    replayed_count: int = 0
    rediscovered_count: int = 0
    dropped_stale_replies: int = 0


def _compute_closure_sha256(
    source: bytes, dependencies: Mapping[str, bytes] | None = None,
) -> str:
    deps = (
        [[name, sha256_bytes(content)] for name, content in sorted(dependencies.items())]
        if dependencies is not None
        else []
    )
    payload = json.dumps(
        {
            "source_sha256": sha256_bytes(source),
            "dependencies": deps,
        },
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    return sha256_bytes(payload)


def producer_digest(root: Path) -> str:
    """Return a deterministic digest of the elaboration and Rocq checking toolchain."""
    toolchain_dir = root / "tools" / "toolchain"
    items: dict[str, str] = {"rocq_version": proofenv.ROCQ_VERSION}
    for name in _TOOLCHAIN_INPUTS:
        candidate = toolchain_dir / name
        if candidate.is_file():
            items[name] = file_sha256(candidate)
    return sha256_bytes(
        json.dumps(items, sort_keys=True, separators=(",", ":")).encode("utf-8")
    )


def _line_col_to_offset(source: bytes, line: int, column: int) -> int:
    """Convert 1-based line and UTF-8 column to a byte offset in ``source``."""
    text = source.decode("utf-8", errors="replace")
    cur_line = 1
    idx = 0
    n = len(text)
    while idx < n and cur_line < line:
        ch = text[idx]
        if ch == "\r":
            if idx + 1 < n and text[idx + 1] == "\n":
                idx += 2
            else:
                idx += 1
            cur_line += 1
        elif ch == "\n":
            idx += 1
            cur_line += 1
        else:
            idx += 1
    col_offset = max(0, column - 1)
    line_end = idx
    while line_end < n and text[line_end] not in "\r\n":
        line_end += 1
    char_pos = min(idx + col_offset, line_end)
    return len(text[:char_pos].encode("utf-8"))


def _span_tuple(node: Mapping[str, object]) -> tuple[int, int]:
    raw = node.get("span")
    if isinstance(raw, list) and len(raw) == 2 and isinstance(raw[0], int) and isinstance(raw[1], int):
        return (raw[0], raw[1])
    return (0, 0)


def _node_text(source: bytes, span: tuple[int, int]) -> str:
    start, end = span
    if 0 <= start <= end <= len(source):
        return source[start:end].decode("utf-8", errors="replace").strip()
    return ""


def _walk_nodes(node: object) -> list[Node]:
    collected: list[Node] = []
    stack: list[object] = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, dict):
            typed = cast("Node", cur)
            collected.append(typed)
            stack.extend(value for value in typed.values() if isinstance(value, (dict, list)))
        elif isinstance(cur, list):
            stack.extend(item for item in cur if isinstance(item, (dict, list)))
    return collected


def _find_hole_spans(parsed: object) -> list[tuple[int, int]]:
    spans: list[tuple[int, int]] = []
    for node in _walk_nodes(parsed):
        if node.get("kind") == "hole":
            span = _span_tuple(node)
            if span != (0, 0):
                spans.append(span)
    spans.sort()
    return spans


def _find_smallest_span(parsed: object, offset: int) -> tuple[int, int]:
    best: tuple[int, int] | None = None
    for node in _walk_nodes(parsed):
        if "kind" not in node:
            continue
        start, end = _span_tuple(node)
        if start <= offset <= end and end > start and (best is None or (end - start) < (best[1] - best[0])):
            best = (start, end)
    return best if best is not None else (offset, offset)


def _unwrap_ast_root(parsed: object) -> Node | None:
    if not isinstance(parsed, dict):
        return None
    inner = parsed.get("ast")
    if isinstance(inner, dict):
        return cast("Node", inner)
    return cast("Node", parsed)


def _ast_module_name(parsed: object, default: str = "") -> str:
    root = _unwrap_ast_root(parsed)
    if root is not None:
        name_node = root.get("name")
        if isinstance(name_node, dict):
            text = name_node.get("text")
            if isinstance(text, str):
                return text
    return default


def _find_enclosing_callable(parsed: object, offset: int) -> Node | None:
    root = _unwrap_ast_root(parsed)
    if root is None:
        return None
    decls = root.get("declarations")
    if not isinstance(decls, list):
        return None
    for raw_decl in decls:
        if not isinstance(raw_decl, dict):
            continue
        decl = cast("Node", raw_decl)
        if decl.get("kind") in {"function", "definition", "theorem", "lemma"}:
            start, end = _span_tuple(decl)
            if start <= offset <= end:
                return decl
    return None


def _decl_name(decl: Node) -> str:
    name_obj = decl.get("name")
    if isinstance(name_obj, dict):
        text = name_obj.get("text")
        if isinstance(text, str):
            return text
    return "<anonymous>"


def _parse_context_entries(context: str) -> tuple[str, ...]:
    text = context.strip()
    if not text or text == "Empty local context":
        return ()
    text = text.removeprefix("Context: ")
    entries: list[str] = []
    buf: list[str] = []
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch in "([{":
            depth += 1
            buf.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            buf.append(ch)
        elif depth == 0 and ch == "," and i + 1 < n and text[i + 1] == " ":
            item = "".join(buf).strip()
            if item:
                entries.append(item)
            buf.clear()
            i += 2
            continue
        else:
            buf.append(ch)
        i += 1
    tail = "".join(buf).strip()
    if tail:
        entries.append(tail)
    return tuple(entries)


def _extract_callable_context(callable_node: Node | None, offset: int, source: bytes) -> tuple[str, ...]:
    if callable_node is None:
        return ()
    facts: list[str] = []
    params = callable_node.get("parameters")
    if isinstance(params, list):
        for raw_param in params:
            if not isinstance(raw_param, dict):
                continue
            pnode = cast("Node", raw_param)
            pname = _decl_name(pnode)
            ptype = pnode.get("type")
            if isinstance(ptype, dict):
                ptext = _node_text(source, _span_tuple(cast("Node", ptype)))
                facts.append(f"{pname}: {ptext}")
    contracts = callable_node.get("contracts")
    if isinstance(contracts, list):
        for raw_contract in contracts:
            if not isinstance(raw_contract, dict):
                continue
            cnode = cast("Node", raw_contract)
            if cnode.get("role") == "requires":
                val = cnode.get("value")
                if isinstance(val, dict):
                    facts.append(f"requires {_node_text(source, _span_tuple(cast('Node', val)))}")
    body = callable_node.get("body")
    if isinstance(body, dict):
        _collect_branch_facts(cast("Node", body), offset, source, facts)
    return tuple(facts)


def _collect_branch_facts(node: Node, offset: int, source: bytes, facts: list[str]) -> None:
    start, end = _span_tuple(node)
    if not (start <= offset <= end):
        return
    kind = node.get("kind")
    if kind == "if":
        cond = node.get("condition")
        cond_text = _node_text(source, _span_tuple(cast("Node", cond))) if isinstance(cond, dict) else ""
        then_node = node.get("then")
        else_node = node.get("else")
        if isinstance(then_node, dict):
            t_start, t_end = _span_tuple(cast("Node", then_node))
            if t_start <= offset <= t_end:
                if cond_text:
                    facts.append(f"branch fact {cond_text}")
                _collect_branch_facts(cast("Node", then_node), offset, source, facts)
                return
        if isinstance(else_node, dict):
            e_start, e_end = _span_tuple(cast("Node", else_node))
            if e_start <= offset <= e_end:
                if cond_text:
                    facts.append(f"branch fact !({cond_text})")
                _collect_branch_facts(cast("Node", else_node), offset, source, facts)
                return
    for val in node.values():
        if isinstance(val, dict):
            vnode = cast("Node", val)
            if "kind" in vnode:
                _collect_branch_facts(vnode, offset, source, facts)
        elif isinstance(val, list):
            for item in val:
                if isinstance(item, dict) and "kind" in item:
                    _collect_branch_facts(cast("Node", item), offset, source, facts)


def _stable_goal_id(kind: GoalKind, module_name: str, label: str, line: int, column: int) -> str:
    return f"{module_name}:{kind}:{label}:{line}:{column}"


def _is_loan_or_resource_error(error: HoldFastError) -> bool:
    lowered = error.message.lower()
    return any(keyword in lowered for keyword in _LOAN_CONFLICT_KEYWORDS)


def _collect_view_and_guard_spans(
    callable_node: Node,
    source: bytes,
    primary_span: tuple[int, int],
    message: str,
) -> tuple[list[tuple[int, int]], list[str]]:
    spans: list[tuple[int, int]] = []
    obligations: list[str] = []
    lowered_msg = message.lower()
    out_match = _OUT_PARAM_RE.search(message)
    if out_match is not None:
        raw_params = out_match.group(1)
        param_names = [tok.strip().strip("'\"") for tok in raw_params.split(",") if tok.strip()]
        params = callable_node.get("parameters")
        if isinstance(params, list):
            for raw_p in params:
                if isinstance(raw_p, dict):
                    pnode = cast("Node", raw_p)
                    pname = _decl_name(pnode)
                    if pname in param_names:
                        pspan = _span_tuple(pnode)
                        if pspan not in {(0, 0), primary_span}:
                            spans.append(pspan)
        obligations.extend(
            f"exit obligation: initialize 'out' parameter '{pname}' before early exit"
            for pname in param_names
        )
    if "unexamined result" in lowered_msg:
        obligations.append("exit obligation: match, propagate with '?', or return Result before exit")
    if "invariant" in lowered_msg and ("lifted" in lowered_msg or "unclosed" in lowered_msg):
        obligations.append("exit obligation: close lifted invariant on all exit paths")
    if "view" in lowered_msg or "slice" in lowered_msg or "disjoint" in lowered_msg or "suspended" in lowered_msg:
        obligations.append("exit obligation: restore borrowed view before parent update or exit")
    if "copyprefix" in lowered_msg or "span index" in lowered_msg or "span indexed" in lowered_msg:
        obligations.append(
            "copy-guard obligation: prove index/count bounds within dst.Length and src.Length and disjointness"
        )
    # Find earlier view/slice bindings or guard clauses inside the enclosing callable.
    for node in _walk_nodes(callable_node):
        nkind = node.get("kind")
        nspan = _span_tuple(node)
        if nspan in {(0, 0), primary_span} or nspan[0] > primary_span[0]:
            continue
        if nkind in {"let", "var"}:
            ntext = _node_text(source, nspan)
            if (
                ".Slice(" in ntext
                or ".ReadOnly(" in ntext
                or "in " in ntext
                or "Ok(" in ntext
                or "Ready(" in ntext
            ):
                spans.append(nspan)
        elif nkind == "if" and ("copyprefix" in lowered_msg or "span index" in lowered_msg or "span indexed" in lowered_msg):
            cond = node.get("condition")
            if isinstance(cond, dict):
                cspan = _span_tuple(cast("Node", cond))
                if cspan != (0, 0):
                    spans.append(cspan)
    return spans, obligations


def _analyze_loan_diagnostic(
    parsed: object,
    source: bytes,
    error: HoldFastError,
    callable_node: Node | None,
) -> tuple[tuple[tuple[int, int], ...], tuple[str, ...]]:
    offset = _line_col_to_offset(source, error.line, error.column)
    primary_span = _find_smallest_span(parsed, offset)
    conflict_spans: list[tuple[int, int]] = []
    if primary_span != (0, 0):
        conflict_spans.append(primary_span)

    def add_span(span: tuple[int, int]) -> None:
        if span != (0, 0) and span not in conflict_spans:
            conflict_spans.append(span)

    for pattern in (_SITE_CREATED_RE, _SITE_LIVE_USE_RE, _SITE_PROPOSED_END_RE):
        for match in pattern.finditer(error.message):
            ref_offset = _line_col_to_offset(source, int(match.group(1)), int(match.group(2)))
            add_span(_find_smallest_span(parsed, ref_offset))

    obligations: list[str] = []
    if callable_node is not None:
        fn_name = _decl_name(callable_node)
        with contextlib.suppress(loans.AnalysisRefusalError, ValueError, TypeError):
            if isinstance(parsed, dict):
                lowered = loans.lower_function(parsed, fn_name)
                report = loans.analyze(lowered.owners, lowered.graph)
                for path in report.paths:
                    for issue in path.issues:
                        for node_id in (
                            issue.origin_node,
                            issue.conflict_node,
                            issue.node,
                            issue.live_use_node,
                            issue.proposed_end_node,
                        ):
                            if node_id is not None and node_id in lowered.node_sites:
                                add_span(_span_tuple(lowered.node_sites[node_id]))
                    for rest in path.restorations:
                        place_text = rest.place.owner + "".join(
                            "[*]" if seg == "*" else f".{seg}" for seg in rest.place.fields
                        )
                        obligations.append(
                            f"exit restoration: restore loan '{rest.loan}' of '{place_text}' "
                            f"to '{rest.parent}' on {path.outcome or 'exit'}"
                        )
                    obligations.extend(
                        f"exit obligation ({ob.kind}): {', '.join(ob.resources)}"
                        for ob in path.obligations
                        if ob.kind in {
                            "restoration",
                            "returned-loan-restoration",
                            "returned-loan-lifetime",
                            "unclosed-invariant",
                        }
                    )
        extra_spans, extra_obs = _collect_view_and_guard_spans(
            callable_node, source, primary_span, error.message
        )
        for sp in extra_spans:
            add_span(sp)
        for ob_text in extra_obs:
            if ob_text not in obligations:
                obligations.append(ob_text)

    # Deduplicate obligations while preserving order.
    dedup_obs = tuple(dict.fromkeys(obligations))
    return tuple(conflict_spans), dedup_obs


def _extract_check_blocks(statements_part: str) -> dict[str, str]:
    """Extract canonical ``Set Printing All`` ``Check @target`` text per target."""
    blocks: dict[str, str] = {}
    current_name: str | None = None
    current_lines: list[str] = []
    for raw_line in statements_part.splitlines():
        line = raw_line.rstrip()
        if line and not line[0].isspace() and current_name is None:
            current_name = line.lstrip("@").strip()
            current_lines = [line]
        elif current_name is not None:
            if not line.strip():
                blocks[current_name] = "\n".join(current_lines)
                current_name = None
                current_lines = []
            elif not line[0].isspace() and " : " not in line and not line.startswith("     "):
                blocks[current_name] = "\n".join(current_lines)
                current_name = line.lstrip("@").strip()
                current_lines = [line]
            else:
                current_lines.append(line)
    if current_name is not None and current_lines:
        blocks[current_name] = "\n".join(current_lines)
    return blocks


def _run_rocq_audit(
    gallina: str,
    module_name: str,
    targets: Sequence[str],
    *,
    check_kernel: bool = True,
) -> dict[str, str]:
    """Compile and kernel-audit ``gallina`` in Rocq 9.3.0 without proof search."""
    entries = solver_ledger.ledger(gallina)
    if entries:
        raise ValueError(
            f"emitted Gallina relies on {len(entries)} solver-trust axiom(s): {entries[0].axiom}"
        )
    if not targets:
        raise ValueError("Rocq verification requires at least one target export")
    audit_script = solver_ledger.build_audit_script(f"Import {module_name}.", targets)
    compiler = [*proofenv.rocq_command(), "-q"]
    solver_ledger.check_prover_flags(compiler)
    with tempfile.TemporaryDirectory(prefix="holdfast-diag-rocq-") as tmp:
        directory = Path(tmp)
        unit_text, used_prelude = rocq_cache.use_cached_prelude(
            gallina + "\n" + audit_script, directory, compiler=compiler
        )
        unit_path = directory / "Unit.v"
        unit_path.write_text(unit_text, encoding="utf-8", newline="\n")
        compiled = subprocess.run(
            [*compiler, unit_path.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=180,
        )
        if compiled.returncode != 0:
            detail = (compiled.stderr or compiled.stdout).strip()
            raise RuntimeError(f"Rocq verification failed: {detail}")
        _, canonical_digest = solver_ledger.parse_full_audit(
            compiled.stdout, len(targets), module_name, ()
        )
        marker_matches = list(solver_ledger._STATEMENT_MARKER_RE.finditer(compiled.stdout))
        statements_part = (
            compiled.stdout[marker_matches[0].end() :].lstrip("\r\n")
            if marker_matches
            else ""
        )
        raw_blocks = _extract_check_blocks(statements_part)
        per_target: dict[str, str] = {}
        for target in targets:
            qualified = f"{module_name}.{target}"
            block = raw_blocks.get(qualified) or raw_blocks.get(target)
            per_target[target] = (
                sha256_bytes(block.encode("utf-8")) if block is not None else canonical_digest
            )
        if check_kernel:
            units = ["HoldFastPrelude", "Unit"] if used_prelude else ["Unit"]
            rocq_cache.check_kernel(directory, units, allowed_axioms=())
        return per_target


def _parse_gallina_definitions(gallina: str) -> dict[str, tuple[str, str]]:
    """Return ``{def_name: (type_str, body_str)}`` for top-level Gallina ``Definition``s."""
    defs: dict[str, tuple[str, str]] = {}
    matches = list(_DEFINITION_HEADER_RE.finditer(gallina))
    for idx, match in enumerate(matches):
        name = match.group(1)
        start = match.end()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(gallina)
        chunk = gallina[start:end].strip()
        # Trim trailing End Module / Opaque lines after the terminating period.
        sep_idx = chunk.find(" :=\n")
        if sep_idx == -1:
            sep_idx = chunk.find(" := ")
        if sep_idx == -1:
            continue
        type_str = chunk[:sep_idx].strip()
        rest = chunk[sep_idx + 3 :].strip()
        # Find the terminating '.' at top level outside strings/comments.
        dot_pos = _find_gallina_command_end(rest)
        if dot_pos == -1:
            continue
        body_str = rest[:dot_pos].strip()
        defs[name] = (type_str, body_str)
    return defs


def _find_gallina_command_end(text: str) -> int:
    depth = 0
    in_string = False
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if in_string:
            if ch == '"' and i + 1 < n and text[i + 1] == '"':
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            i += 1
            continue
        if text.startswith("(*", i):
            depth += 1
            i += 2
            continue
        if depth > 0:
            if text.startswith("*)", i):
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if ch == "." and (i + 1 == n or text[i + 1].isspace()):
            return i
        i += 1
    return -1


def _alpha_normalize_gallina(term: str) -> str:
    """Normalize local ``holdfast_v*`` binders for comparison."""
    seen: dict[str, int] = {}

    def replace_var(match: re.Match[str]) -> str:
        tok = match.group(0)
        idx = seen.get(tok)
        if idx is None:
            idx = len(seen)
            seen[tok] = idx
        return f"v#{idx}"

    return _VAR_BINDER_RE.sub(replace_var, term)


class DiagnosticSession:
    """Generation-tracked diagnostic and search-off certificate-replay session."""

    def __init__(self, *, budget: SearchBudget | None = None) -> None:
        self._lock = threading.RLock()
        self.generation: int = 0
        self.budget: SearchBudget = budget if budget is not None else SearchBudget()
        self.source: bytes = b""
        self.dependencies: dict[str, bytes] = {}
        self.closure_sha256: str = _compute_closure_sha256(b"", None)
        self._goals: list[GoalRecord] = []
        self._certificates: list[CertificateRecord] = []
        self._diagnostics: list[str] = []
        self._status: GoalStatus = "unresolved"
        self._replayed_count: int = 0
        self._rediscovered_count: int = 0
        self._dropped_stale_replies: int = 0
        self._last_root: Path | None = None
        self._verified_certificates: dict[tuple[str, str, tuple[str, ...]], dict[str, str]] = {}

    @property
    def goals(self) -> tuple[GoalRecord, ...]:
        return tuple(self._goals)

    @property
    def certificates(self) -> tuple[CertificateRecord, ...]:
        return tuple(self._certificates)

    @property
    def diagnostics(self) -> tuple[str, ...]:
        return tuple(self._diagnostics)

    @property
    def status(self) -> GoalStatus:
        return self._status

    @property
    def replayed_count(self) -> int:
        return self._replayed_count

    @property
    def rediscovered_count(self) -> int:
        return self._rediscovered_count

    @property
    def dropped_stale_replies(self) -> int:
        return self._dropped_stale_replies

    def update_document(
        self,
        source: bytes,
        *,
        dependencies: Mapping[str, bytes] | None = None,
        budget: SearchBudget | None = None,
    ) -> int:
        """Advance generation monotonically and withdraw stale retained verdicts."""
        with self._lock:
            self.generation += 1
            self.source = bytes(source)
            self.dependencies = (
                {name: bytes(content) for name, content in dependencies.items()}
                if dependencies is not None
                else {}
            )
            if budget is not None:
                self.budget = budget
            new_closure = _compute_closure_sha256(self.source, self.dependencies)
            closure_changed = new_closure != self.closure_sha256
            self.closure_sha256 = new_closure
            if closure_changed:
                self._goals = [
                    replace(goal, status="stale-withdrawn")
                    if goal.status == "discharged" or goal.binding_sha256 != new_closure
                    else goal
                    for goal in self._goals
                ]
                self._certificates = [
                    replace(cert, status="stale-withdrawn")
                    if cert.status == "discharged" or cert.closure_sha256 != new_closure
                    else cert
                    for cert in self._certificates
                ]
                if self._status == "discharged":
                    self._status = "stale-withdrawn"
                self._diagnostics = [
                    "stale-withdrawn: source or dependency closure changed before recheck"
                ]
            return self.generation

    def _snapshot(self) -> SessionResult:
        return SessionResult(
            generation=self.generation,
            status=self._status,
            closure_sha256=self.closure_sha256,
            goals=tuple(self._goals),
            diagnostics=tuple(self._diagnostics),
            certificates=tuple(self._certificates),
            replayed_count=self._replayed_count,
            rediscovered_count=self._rediscovered_count,
            dropped_stale_replies=self._dropped_stale_replies,
        )

    def _elaborate_current(
        self, root: Path,
    ) -> tuple[object, dict[str, CheckedElaboration], str]:
        with parser.cached_build(root) as compiled:
            parsed_main = parser.parse_source(compiled, self.source, surface=True)
            parsed_deps = [
                (dep_bytes, parser.parse_source(compiled, dep_bytes, surface=True))
                for _, dep_bytes in sorted(self.dependencies.items())
            ]
        with _BUDGET_LOCK, contextlib.ExitStack() as stack:
            stack.enter_context(patch.object(elaborate, "MAX_WORK", self.budget.max_work))
            stack.enter_context(patch.object(elaborate, "MAX_REDUCTIONS", self.budget.max_reductions))
            stack.enter_context(patch.object(elaborate_types, "MAX_WORK", self.budget.max_work))
            stack.enter_context(patch.object(elaborate_types, "MAX_REDUCTIONS", self.budget.max_reductions))
            stack.enter_context(
                patch.object(proof_certificates, "MAX_EXPLAIN_STEPS", self.budget.max_explain_steps)
            )
            stack.enter_context(
                patch.object(elaborate_proofs, "_MAX_NAT_BOUND_JOINS", self.budget.max_nat_bound_joins)
            )
            stack.enter_context(
                patch.object(proof_certificates, "MAX_NAT_AFFINE_PAIRS", self.budget.max_nat_affine_pairs)
            )
            if parsed_deps:
                modules = elaborate.elaborate_package([*parsed_deps, (self.source, parsed_main)])
                return parsed_main, modules, _ast_module_name(parsed_main)
            checked = elaborate.elaborate(self.source, parsed_main)
            return parsed_main, {checked.module: checked}, checked.module

    def _handle_open_goals(
        self,
        open_err: OpenGoalsError,
        parsed_main: object,
        module_label: str,
        gen: int,
        closure: str,
    ) -> SessionResult:
        hole_spans = _find_hole_spans(parsed_main)
        goals: list[GoalRecord] = []
        diagnostics: list[str] = []
        for idx, hole in enumerate(open_err.goals):
            span = hole_spans[idx] if idx < len(hole_spans) else _find_smallest_span(
                parsed_main, _line_col_to_offset(self.source, hole.line, hole.column)
            )
            if hole.status == "limit":
                gstatus: GoalStatus = "pending-budget-exhausted"
                hit_limit = (
                    open_err.stopped.message if open_err.stopped is not None else "diagnostic budget exhausted"
                )
            elif hole.status == "unsupported":
                gstatus = "refused"
                hit_limit = None
            else:
                gstatus = "unresolved"
                hit_limit = None
            proposition = hole.expected if hole.expected is not None else "expected type unavailable"
            goals.append(
                GoalRecord(
                    goal_id=_stable_goal_id("hole", module_label, f"{hole.name}#{idx}", hole.line, hole.column),
                    kind="hole",
                    line=hole.line,
                    column=hole.column,
                    span=span,
                    proposition=proposition,
                    local_facts=_parse_context_entries(hole.context),
                    status=gstatus,
                    generation=gen,
                    binding_sha256=closure,
                    conflict_spans=(),
                    hit_limit=hit_limit,
                )
            )
            diagnostics.append(hole.describe())
        if isinstance(open_err.stopped, AssertionGoalError):
            stopped = open_err.stopped
            a_goal = self._goal_from_assertion_error(stopped, parsed_main, module_label, gen, closure)
            goals.insert(0, a_goal)
            diagnostics.insert(0, stopped.message)
        elif open_err.stopped is not None:
            diagnostics.insert(0, open_err.stopped.message)
        status: GoalStatus = (
            "pending-budget-exhausted"
            if any(g.status == "pending-budget-exhausted" for g in goals)
            else "unresolved"
        )
        self._goals = goals
        self._certificates = []
        self._diagnostics = diagnostics
        self._status = status
        return self._snapshot()

    def _goal_from_assertion_error(
        self,
        err: AssertionGoalError,
        parsed_main: object,
        module_label: str,
        gen: int,
        closure: str,
    ) -> GoalRecord:
        offset = _line_col_to_offset(self.source, err.line, err.column)
        span = _find_smallest_span(parsed_main, offset)
        is_limit = err.kind == "limit"
        return GoalRecord(
            goal_id=_stable_goal_id("assertion", module_label, "assert", err.line, err.column),
            kind="assertion",
            line=err.line,
            column=err.column,
            span=span,
            proposition=err.goal.expected,
            local_facts=_parse_context_entries(err.goal.context),
            status="pending-budget-exhausted" if is_limit else "unresolved",
            generation=gen,
            binding_sha256=closure,
            conflict_spans=(),
            hit_limit=err.message if is_limit else None,
        )

    def _handle_failure(
        self,
        error: HoldFastError,
        parsed_main: object,
        module_label: str,
        gen: int,
        closure: str,
    ) -> SessionResult:
        cause = error.__cause__
        if isinstance(error, OpenGoalsError):
            return self._handle_open_goals(error, parsed_main, module_label, gen, closure)
        if isinstance(cause, OpenGoalsError):
            return self._handle_open_goals(cause, parsed_main, module_label, gen, closure)
        if isinstance(error, AssertionGoalError):
            goal = self._goal_from_assertion_error(error, parsed_main, module_label, gen, closure)
            self._goals = [goal]
            self._certificates = []
            self._diagnostics = [error.message]
            self._status = goal.status
            return self._snapshot()
        if isinstance(cause, AssertionGoalError):
            goal = self._goal_from_assertion_error(cause, parsed_main, module_label, gen, closure)
            self._goals = [goal]
            self._certificates = []
            self._diagnostics = [error.message]
            self._status = goal.status
            return self._snapshot()

        offset = _line_col_to_offset(self.source, error.line, error.column)
        span = _find_smallest_span(parsed_main, offset)
        callable_node = _find_enclosing_callable(parsed_main, offset)
        if error.kind == "limit":
            ctx_facts = _extract_callable_context(callable_node, offset, self.source)
            src_snippet = _node_text(self.source, span) or error.message
            gkind: GoalKind = "assertion" if "assert" in src_snippet else "obligation"
            goal = GoalRecord(
                goal_id=_stable_goal_id(gkind, module_label, "limit", error.line, error.column),
                kind=gkind,
                line=error.line,
                column=error.column,
                span=span,
                proposition=src_snippet,
                local_facts=ctx_facts,
                status="pending-budget-exhausted",
                generation=gen,
                binding_sha256=closure,
                conflict_spans=(),
                hit_limit=error.message,
            )
            self._goals = [goal]
            self._certificates = []
            self._diagnostics = [error.message]
            self._status = "pending-budget-exhausted"
            return self._snapshot()

        if _is_loan_or_resource_error(error):
            conflict_spans, obligations = _analyze_loan_diagnostic(
                parsed_main, self.source, error, callable_node
            )
            ctx_facts = _extract_callable_context(callable_node, offset, self.source)
            src_op = _node_text(self.source, span)
            prop = f"{src_op}: {error.message}" if src_op else error.message
            goal = GoalRecord(
                goal_id=_stable_goal_id("loan-conflict", module_label, "loan", error.line, error.column),
                kind="loan-conflict",
                line=error.line,
                column=error.column,
                span=span,
                proposition=prop,
                local_facts=(*ctx_facts, *obligations),
                status="refused",
                generation=gen,
                binding_sha256=closure,
                conflict_spans=conflict_spans,
                hit_limit=None,
            )
            self._goals = [goal]
            self._certificates = []
            self._diagnostics = [prop, *obligations]
            self._status = "refused"
            return self._snapshot()

        goal = GoalRecord(
            goal_id=_stable_goal_id("obligation", module_label, error.kind, error.line, error.column),
            kind="obligation",
            line=error.line,
            column=error.column,
            span=span,
            proposition=error.message,
            local_facts=_extract_callable_context(callable_node, offset, self.source),
            status="refused",
            generation=gen,
            binding_sha256=closure,
            conflict_spans=(),
            hit_limit=None,
        )
        self._goals = [goal]
        self._certificates = []
        self._diagnostics = [error.message]
        self._status = "refused"
        return self._snapshot()

    def _collect_discharged_goals(
        self,
        root: Path,
        parsed_main: object,
        checked: CheckedElaboration,
        gen: int,
        closure: str,
        *,
        replay_rocq: bool,
    ) -> tuple[list[GoalRecord], list[CertificateRecord]]:
        gallina = checked.gallina
        mod_match = _MODULE_HEADER_RE.search(gallina)
        gallina_module = mod_match.group(1) if mod_match is not None else elaborate.gallina_module_name(checked.module)
        entries = solver_ledger.ledger(gallina)
        if entries:
            raise ValueError(
                f"emitted Gallina contains {len(entries)} solver-trust axiom(s): {entries[0].axiom}"
            )
        all_exports = solver_ledger.math_exports(gallina)
        ensures_exports = _ENSURES_DEF_RE.findall(gallina)
        gallina_defs = _parse_gallina_definitions(gallina)

        # Restrict exports to the current module when dependencies were bundled.
        main_prefix = (
            f"holdfast_m{checked.module.encode('ascii').hex()}_"
            if self.dependencies
            else "holdfast_"
        )
        assert_targets: list[tuple[str, int, int]] = []
        decl_targets: dict[str, str] = {}
        ensures_targets: dict[str, str] = {}
        for exp in all_exports:
            if not exp.startswith(main_prefix):
                continue
            am = _ASSERT_EXPORT_RE.match(exp)
            if am is not None:
                assert_targets.append((exp, int(am.group(1)), int(am.group(2))))
                continue
            dm = _DECL_EXPORT_RE.match(exp)
            if dm is not None:
                decl_targets[dm.group(2)] = exp
        for exp in ensures_exports:
            if exp.startswith(main_prefix):
                base_name = exp.rsplit("_ensures_", 1)[0]
                dm = _DECL_EXPORT_RE.match(base_name)
                if dm is not None:
                    ensures_targets[exp] = dm.group(2)

        decl_info: dict[str, tuple[str, Node, int, int, tuple[int, int]]] = {}
        ast_root = _unwrap_ast_root(parsed_main)
        if ast_root is not None:
            decls = ast_root.get("declarations")
            if isinstance(decls, list):
                for raw_decl in decls:
                    if not isinstance(raw_decl, dict):
                        continue
                    dnode = cast("Node", raw_decl)
                    dkind = str(dnode.get("kind", ""))
                    if dkind in {"theorem", "lemma", "function", "definition", "property"}:
                        dname = _decl_name(dnode)
                        dspan = _span_tuple(dnode)
                        dsite = position(self.source[: dspan[0]].decode("utf-8", errors="replace"))
                        decl_info[dname] = (dkind, dnode, dsite.line, dsite.column, dspan)

        selected: list[tuple[str, GoalKind, str, int, int, tuple[int, int], Node | None]] = []
        for exp, start, end in assert_targets:
            asite = position(self.source[:start].decode("utf-8", errors="replace"))
            enclosing = _find_enclosing_callable(parsed_main, start)
            selected.append((exp, "assertion", f"assert:{start}:{end}", asite.line, asite.column, (start, end), enclosing))
        for dname, (dkind, dnode, line, col, dspan) in decl_info.items():
            if dkind in {"theorem", "lemma", "property"} and dname in decl_targets:
                selected.append((decl_targets[dname], "obligation", dname, line, col, dspan, dnode))
        for exp, dname in ensures_targets.items():
            if dname in decl_info:
                _, dnode, line, col, dspan = decl_info[dname]
                selected.append((exp, "obligation", f"{dname}:ensures", line, col, dspan, dnode))
        if not selected:
            for dname, (_dkind, dnode, line, col, dspan) in decl_info.items():
                if dname in decl_targets:
                    selected.append((decl_targets[dname], "obligation", dname, line, col, dspan, dnode))

        checked_names = [item[0] for item in selected]
        prop_hashes: dict[str, str] = {}
        if checked_names and replay_rocq:
            prop_hashes = _run_rocq_audit(gallina, gallina_module, checked_names, check_kernel=True)

        prod_sha = producer_digest(root)
        dep_contracts = [
            [name, sha256_bytes(content)] for name, content in sorted(self.dependencies.items())
        ]
        goals: list[GoalRecord] = []
        certificates: list[CertificateRecord] = []
        for exp, gkind, label, line, col, span, ctx_node in selected:
            offset = span[0]
            local_facts = _extract_callable_context(ctx_node, offset, self.source)
            type_str = gallina_defs[exp][0] if exp in gallina_defs else _node_text(self.source, span)
            prop_sha = prop_hashes.get(exp) or sha256_bytes(type_str.encode("utf-8"))
            consumed_payload = json.dumps(
                {
                    "local_facts": list(local_facts),
                    "type": type_str,
                    "dependencies": dep_contracts,
                },
                sort_keys=True,
                separators=(",", ":"),
            ).encode("utf-8")
            consumed_sha = sha256_bytes(consumed_payload)
            gid = _stable_goal_id(gkind, checked.module, label, line, col)
            goals.append(
                GoalRecord(
                    goal_id=gid,
                    kind=gkind,
                    line=line,
                    column=col,
                    span=span,
                    proposition=_node_text(self.source, span) or type_str,
                    local_facts=local_facts,
                    status="discharged",
                    generation=gen,
                    binding_sha256=closure,
                    conflict_spans=(),
                    hit_limit=None,
                )
            )
            certificates.append(
                CertificateRecord(
                    goal_id=gid,
                    module=gallina_module,
                    proposition_sha256=prop_sha,
                    consumed_facts_sha256=consumed_sha,
                    closure_sha256=closure,
                    producer_sha256=prod_sha,
                    gallina_unit=gallina,
                    checked_theorems=(exp,),
                    status="discharged",
                )
            )
        return goals, certificates

    def check_current(self, root: Path, *, replay_rocq: bool = True) -> SessionResult:
        """Elaborate the current document under frozen limits and optionally check in Rocq."""
        with self._lock:
            self._last_root = root
            worker = DiagnosticSession(budget=self.budget)
            worker.generation = self.generation
            worker.source = self.source
            worker.dependencies = self.dependencies.copy()
            worker.closure_sha256 = self.closure_sha256

        result = worker._check_current(root, replay_rocq=replay_rocq)
        with self._lock:
            self.submit_worker_result(replace(
                result,
                replayed_count=self._replayed_count,
                rediscovered_count=self._rediscovered_count + result.rediscovered_count,
            ))
            return self._snapshot()

    def _check_current(self, root: Path, *, replay_rocq: bool) -> SessionResult:
        gen = self.generation
        closure = self.closure_sha256
        parsed_main: object = {}
        try:
            with parser.cached_build(root) as compiled:
                parsed_main = parser.parse_source(compiled, self.source, surface=True)
        except HoldFastError as parse_err:
            return self._handle_failure(parse_err, parsed_main, "<parse>", gen, closure)

        module_label = _ast_module_name(parsed_main, "<module>")

        try:
            parsed_main, modules, main_name = self._elaborate_current(root)
        except HoldFastError as err:
            return self._handle_failure(err, parsed_main, module_label, gen, closure)

        checked = modules[main_name]
        try:
            goals, certificates = self._collect_discharged_goals(
                root, parsed_main, checked, gen, closure, replay_rocq=replay_rocq
            )
        except (ValueError, RuntimeError, subprocess.SubprocessError) as audit_err:
            self._goals = [
                GoalRecord(
                    goal_id=_stable_goal_id("obligation", checked.module, "audit", 1, 1),
                    kind="obligation",
                    line=1,
                    column=1,
                    span=(0, 0),
                    proposition=str(audit_err),
                    local_facts=(),
                    status="refused",
                    generation=gen,
                    binding_sha256=closure,
                )
            ]
            self._certificates = []
            self._diagnostics = [str(audit_err)]
            self._status = "refused"
            return self._snapshot()

        if replay_rocq:
            self._rediscovered_count += len(certificates)
        self._goals = goals
        self._certificates = certificates
        self._diagnostics = []
        self._status = "discharged"
        return self._snapshot()

    def submit_worker_result(self, result: SessionResult) -> bool:
        """Accept a worker result only when its generation and closure match the active state."""
        with self._lock:
            if result.generation != self.generation or result.closure_sha256 != self.closure_sha256:
                self._dropped_stale_replies += 1
                return False
            self._goals = list(result.goals)
            self._certificates = list(result.certificates)
            self._diagnostics = list(result.diagnostics)
            self._status = result.status
            self._replayed_count = result.replayed_count
            self._rediscovered_count = result.rediscovered_count
            return True

    def replay_saved_certificate(
        self,
        certificate: CertificateRecord,
        current_source: bytes,
        *,
        dependencies: Mapping[str, bytes] | None = None,
    ) -> tuple[bool, str]:
        """Replay a saved certificate in Rocq 9.3.0 with proof search disabled."""
        current_closure = _compute_closure_sha256(current_source, dependencies)
        if current_closure != certificate.closure_sha256:
            return (
                False,
                f"stale-withdrawn: closure digest mismatch "
                f"(saved {certificate.closure_sha256[:12]}, current {current_closure[:12]})",
            )
        if self._last_root is not None:
            current_prod = producer_digest(self._last_root)
            if current_prod != certificate.producer_sha256:
                return (
                    False,
                    f"stale-withdrawn: producer digest mismatch "
                    f"(saved {certificate.producer_sha256[:12]}, current {current_prod[:12]})",
                )
        for retained in self._certificates:
            if (
                retained.goal_id == certificate.goal_id
                and retained.closure_sha256 == current_closure
                and retained.consumed_facts_sha256 != certificate.consumed_facts_sha256
            ):
                return (False, "stale-withdrawn: consumed facts digest changed")

        cert_key = (
            sha256_bytes(certificate.gallina_unit.encode("utf-8")),
            certificate.module,
            tuple(certificate.checked_theorems),
        )
        cached_hashes = self._verified_certificates.get(cert_key)
        if cached_hashes is None:
            try:
                replayed_hashes = _run_rocq_audit(
                    certificate.gallina_unit,
                    certificate.module,
                    certificate.checked_theorems,
                    check_kernel=True,
                )
            except (ValueError, RuntimeError, subprocess.SubprocessError) as err:
                return (False, f"kernel replay refused: {err}")
            self._verified_certificates[cert_key] = replayed_hashes
        else:
            replayed_hashes = cached_hashes

        first_target = certificate.checked_theorems[0]
        if replayed_hashes.get(first_target) != certificate.proposition_sha256:
            return (False, "stale-withdrawn: replayed canonical statement digest mismatch")

        with self._lock:
            self._replayed_count += 1
        return (
            True,
            f"replayed {len(certificate.checked_theorems)} theorem(s) with search off "
            "(rocqchk verified, 0 axioms)",
        )

    def force_replay_raw(
        self,
        certificate: CertificateRecord,
        mutated_proposition: str,
        *,
        target: str | None = None,
    ) -> tuple[bool, str]:
        """Attempt raw Rocq 9.3.0 typechecking of a saved proof witness against a mutated proposition."""
        chosen = target if target is not None else certificate.checked_theorems[0]
        probe = (
            f"\nImport {certificate.module}.\n"
            f"Example holdfast_force_replay_check : ({mutated_proposition}) := "
            f"{certificate.module}.{chosen}.\n"
        )
        compiler = [*proofenv.rocq_command(), "-q"]
        solver_ledger.check_prover_flags(compiler)
        with tempfile.TemporaryDirectory(prefix="holdfast-force-replay-") as tmp:
            directory = Path(tmp)
            unit_text, used_prelude = rocq_cache.use_cached_prelude(
                certificate.gallina_unit + probe, directory, compiler=compiler
            )
            unit_path = directory / "ForceReplay.v"
            unit_path.write_text(unit_text, encoding="utf-8", newline="\n")
            res = subprocess.run(
                [*compiler, unit_path.name],
                cwd=directory,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
                timeout=180,
            )
            if res.returncode != 0:
                detail = (res.stderr or res.stdout).strip()
                return (False, detail)
            units = ["HoldFastPrelude", "ForceReplay"] if used_prelude else ["ForceReplay"]
            rocq_cache.check_kernel(directory, units, allowed_axioms=())
            return (True, "accepted")

    def evaluate_private_refactor(
        self,
        root: Path,
        baseline_provider: bytes,
        candidate_provider: bytes,
        client_source: bytes,
    ) -> dict[str, object]:
        """Measure unchanged opaque client replay vs proof rediscovery across a provider refactor."""
        with parser.cached_build(root) as compiled:
            parsed_base = parser.parse_source(compiled, baseline_provider, surface=True)
            parsed_cand = parser.parse_source(compiled, candidate_provider, surface=True)
            parsed_client = parser.parse_source(compiled, client_source, surface=True)

        provider_name = _ast_module_name(parsed_base)
        client_name = _ast_module_name(parsed_client)
        base_pkgs = elaborate.elaborate_package(
            [(baseline_provider, parsed_base), (client_source, parsed_client)]
        )
        base_client_gallina = base_pkgs[client_name].gallina
        base_prov_defs = _parse_gallina_definitions(base_pkgs[provider_name].gallina)
        base_client_defs = _parse_gallina_definitions(base_client_gallina)

        base_prefix = f"holdfast_m{provider_name.encode('ascii').hex()}_"
        client_prefix = f"holdfast_m{client_name.encode('ascii').hex()}_"

        try:
            cand_pkgs = elaborate.elaborate_package(
                [(candidate_provider, parsed_cand), (client_source, parsed_client)]
            )
        except HoldFastError as err:
            return {
                "provider_module": provider_name,
                "client_module": client_name,
                "opaque_provider_symbols": [],
                "replayed_goals": [],
                "rediscovered_goals": [],
                "refused_goals": [err.message],
                "replayed_count": 0,
                "rediscovered_count": 0,
                "refused_count": 1,
                "rocqchk_verified": False,
            }

        cand_client_gallina = cand_pkgs[client_name].gallina
        cand_prov_defs = _parse_gallina_definitions(cand_pkgs[provider_name].gallina)
        cand_client_defs = _parse_gallina_definitions(cand_client_gallina)
        opaque_syms = sorted(
            sym for sym in _OPAQUE_RE.findall(cand_client_gallina) if sym.startswith(base_prefix)
        )

        # Match emitted names by suffix to ignore private declaration index shifts in proof diffs.
        def by_suffix(defs: Mapping[str, tuple[str, str]], prefix: str) -> dict[str, str]:
            mapping: dict[str, str] = {}
            for full_name in defs:
                if not full_name.startswith(prefix):
                    continue
                tail = full_name[len(prefix) :]
                if tail.startswith("d") and "_" in tail:
                    _, sym_suffix = tail.split("_", 1)
                    mapping[sym_suffix] = full_name
            return mapping

        base_prov_map = by_suffix(base_prov_defs, base_prefix)
        cand_prov_map = by_suffix(cand_prov_defs, base_prefix)
        symbol_remap: dict[str, str] = {
            base_id: cand_prov_map[suffix]
            for suffix, base_id in base_prov_map.items()
            if suffix in cand_prov_map
        }
        base_cli_map = by_suffix(base_client_defs, client_prefix)
        cand_cli_map = by_suffix(cand_client_defs, client_prefix)
        for suffix, base_id in base_cli_map.items():
            if suffix in cand_cli_map:
                symbol_remap[base_id] = cand_cli_map[suffix]

        # Identify client proof exports (asserts, lemmas/theorems, ensures, or client defs).
        client_proof_decls: set[str] = set()
        cli_root = _unwrap_ast_root(parsed_client)
        if cli_root is not None:
            cli_decls = cli_root.get("declarations")
            if isinstance(cli_decls, list):
                for raw_d in cli_decls:
                    if isinstance(raw_d, dict):
                        dnode = cast("Node", raw_d)
                        if dnode.get("kind") in {"theorem", "lemma", "property"}:
                            client_proof_decls.add(_decl_name(dnode))

        proof_goals: list[tuple[str, str, str]] = []
        fallback_goals: list[tuple[str, str, str]] = []
        assert_re = re.compile(rf"^{re.escape(client_prefix)}assert_(\d+_\d+)_\d+$")
        for full_name in cand_client_defs:
            if not full_name.startswith(client_prefix):
                continue
            am = assert_re.match(full_name)
            if am is not None:
                # Match corresponding baseline assert by source span.
                span_key = am.group(1)
                base_matches = [
                    bn for bn in base_client_defs
                    if bn.startswith(f"{client_prefix}assert_{span_key}_")
                ]
                if base_matches:
                    proof_goals.append((f"assert:{span_key}", base_matches[0], full_name))
                continue
            tail = full_name[len(client_prefix) :]
            if tail.startswith("d") and "_" in tail:
                _, suffix = tail.split("_", 1)
                if suffix in base_cli_map and full_name not in cand_prov_defs:
                    entry = (suffix, base_cli_map[suffix], full_name)
                    if suffix in client_proof_decls or "_ensures_" in suffix:
                        proof_goals.append(entry)
                    else:
                        fallback_goals.append(entry)
        client_goals = proof_goals or fallback_goals

        cand_mod_match = _MODULE_HEADER_RE.search(cand_client_gallina)
        cand_mod_name = cand_mod_match.group(1) if cand_mod_match is not None else client_name

        # Replay baseline proof bodies against the candidate interface, remapping only provider/client indices.
        end_marker = f"\n\nEnd {cand_mod_name}."
        end_idx = cand_client_gallina.rfind(end_marker)
        prefix_body = cand_client_gallina[:end_idx] if end_idx != -1 else cand_client_gallina

        replayed_goals: list[str] = []
        rediscovered_goals: list[str] = []
        refused_goals: list[str] = []

        compiler = [*proofenv.rocq_command(), "-q"]
        solver_ledger.check_prover_flags(compiler)
        rocqchk_ok = True
        pending_units: list[str] = []

        with tempfile.TemporaryDirectory(prefix="holdfast-refactor-eval-") as tmp:
            directory = Path(tmp)
            any_used_prelude = False

            def replay_goal(stem: str, gallina: str, proof_name: str) -> bool:
                nonlocal any_used_prelude
                unit_text, used_prelude = rocq_cache.use_cached_prelude(
                    f"{gallina}\nPrint Assumptions {cand_mod_name}.{proof_name}.\n",
                    directory,
                    compiler=compiler,
                )
                target = directory / f"{stem}.v"
                target.write_text(unit_text, encoding="utf-8", newline="\n")
                res = subprocess.run(
                    [*compiler, target.name],
                    cwd=directory,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    check=False,
                    timeout=180,
                )
                if res.returncode != 0:
                    return False
                try:
                    solver_ledger.audit(res.stdout, 1, cand_mod_name, ())
                except (ValueError, RuntimeError):
                    return False
                pending_units.append(stem)
                any_used_prelude = any_used_prelude or used_prelude
                return True

            remap_patterns = [
                (re.compile(rf"\b{re.escape(old_sym)}\b"), symbol_remap[old_sym])
                for old_sym in sorted(symbol_remap, key=len, reverse=True)
            ]
            for idx, (label, base_name, cand_name) in enumerate(client_goals):
                _, remapped_body = base_client_defs[base_name]
                cand_type, cand_body = cand_client_defs[cand_name]
                for pattern, replacement in remap_patterns:
                    remapped_body = pattern.sub(replacement, remapped_body)
                unchanged = remapped_body == cand_body or (
                    _alpha_normalize_gallina(remapped_body) == _alpha_normalize_gallina(cand_body)
                )
                if unchanged:
                    replay_def_name = f"holdfast_opaque_replay_{idx}"
                    replay_unit = (
                        f"{prefix_body}\n\n"
                        f"Definition {replay_def_name} : {cand_type} :=\n  {remapped_body}.\n"
                        f"{end_marker}"
                    )
                    if replay_goal(f"Replay_{idx}", replay_unit, replay_def_name):
                        replayed_goals.append(label)
                        continue
                if replay_goal(f"Cand_{idx}", cand_client_gallina, cand_name):
                    rediscovered_goals.append(label)
                else:
                    rocqchk_ok = False
                    refused_goals.append(label)

            if pending_units:
                units = ["HoldFastPrelude", *pending_units] if any_used_prelude else pending_units
                try:
                    rocq_cache.check_kernel(directory, units, allowed_axioms=())
                except (ValueError, RuntimeError):
                    rocqchk_ok = False

        self._replayed_count += len(replayed_goals)
        self._rediscovered_count += len(rediscovered_goals)
        return {
            "provider_module": provider_name,
            "client_module": client_name,
            "opaque_provider_symbols": opaque_syms,
            "replayed_goals": replayed_goals,
            "rediscovered_goals": rediscovered_goals,
            "refused_goals": refused_goals,
            "replayed_count": len(replayed_goals),
            "rediscovered_count": len(rediscovered_goals),
            "refused_count": len(refused_goals),
            "rocqchk_verified": rocqchk_ok,
        }
