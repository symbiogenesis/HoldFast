# SPDX-License-Identifier: Apache-2.0
"""Q25cg bounded CoqEAL/Trocq representation-proof transfer trial over copy-service rings.

Contract owners:
- [Representation-transfer comparison](../../docs/assurance/workflow-contract.md#representation-transfer-comparison)
- [Surface quotients and Trocq transfer](../../docs/extensions/quotients-relational-sessions.md#surface-quotients-adaptt-and-trocq-transfer)
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Final

from toolchain import proofenv, quotient_transfer, rocq_cache, solver_ledger

PROOF_TRANSFER_TRIAL_V: Final = Path("tools/rocq/proof_transfer_trial.v")
QUOTIENT_TRANSFER_V: Final = Path("tools/rocq/quotient_transfer.v")
ROCQ_LOCK_PATH: Final = Path("tools/opam/rocq.lock")

PROOF_TRANSFER_THEOREMS: Final[tuple[str, ...]] = (
    "list_client_fifo",
    "list_client_count",
    "list_client_full_refusal",
    "native_transfer_fifo",
    "native_transfer_count",
    "native_transfer_full_refusal",
    "cast_preserves_ring_wf",
    "trocq_transfer_fifo",
    "trocq_transfer_count",
    "trocq_transfer_full_refusal",
    "trocq_r4_equiv_fifo",
    "insufficient_class_refused",
    "broken_relation_counterexample",
)

UPSTREAM_COMPARISON: Final[tuple[dict[str, object], ...]] = (
    {
        "candidate": "CoqEAL",
        "version": "2.0.3",
        "license": "CeCILL-B / MIT",
        "required_closure": "MathComp + Hierarchy-Builder + ParamCoq",
        "external_plugins": True,
        "locked_rocq_compatible": False,
        "disposition": "declined",
    },
    {
        "candidate": "Trocq",
        "version": "0.2.0 / TOPLAS 2025",
        "license": "MIT",
        "required_closure": "Coq-Elpi + Hierarchy-Builder plugin",
        "external_plugins": True,
        "locked_rocq_compatible": False,
        "disposition": "declined",
    },
    {
        "candidate": "HoldFast QuotientTransfer",
        "version": "in-tree (Q25cg/Q25ep)",
        "license": "Apache-2.0",
        "required_closure": f"Rocq {proofenv.ROCQ_VERSION} + rocq-stdlib 9.2.0 (minimal CIC, zero plugins/axioms)",
        "external_plugins": False,
        "locked_rocq_compatible": True,
        "disposition": "adopted",
    },
)

TRIAL_DISPOSITION: Final[dict[str, str]] = {
    "verdict": "keep_native_baseline_and_adopt_in_tree_quotient_transfer",
    "summary": (
        "Keep the native explicit-relation baseline in the package trial and adopt "
        "HoldFast's zero-axiom in-tree QuotientTransfer (R0-R4) for parametric transfer; "
        "decline pulling CoqEAL or Trocq-Elpi plugins into the locked Rocq TCB."
    ),
}

_EXCLUDED_PLUGIN_TOKENS: Final[tuple[str, ...]] = (
    "elpi",
    "hierarchy-builder",
    "mathcomp",
    "paramcoq",
    "coqeal",
    "trocq",
)

_QUOTED_PKG_RE: Final = re.compile(r'"([^"]+)"')


def _strip_rocq_comments(text: str) -> str:
    """Strip nested `(* ... *)` Rocq comments for LOC measurement."""
    out: list[str] = []
    depth = 0
    idx = 0
    length = len(text)
    while idx < length:
        if text[idx : idx + 2] == "(*":
            depth += 1
            idx += 2
        elif text[idx : idx + 2] == "*)" and depth > 0:
            depth -= 1
            idx += 2
        else:
            if depth == 0 or text[idx] == "\n":
                out.append(text[idx])
            idx += 1
    return "".join(out)


def _count_noncomment_rocq_lines(text: str) -> int:
    """Count non-empty Rocq lines outside `(* ... *)` comments."""
    cleaned = _strip_rocq_comments(text)
    return sum(1 for line in cleaned.splitlines() if line.strip())


def _extract_marked_section(text: str, tag: str) -> str:
    begin = f"(* BEGIN: {tag} *)"
    end = f"(* END: {tag} *)"
    start_idx = text.find(begin)
    end_idx = text.find(end)
    if start_idx == -1 or end_idx == -1 or end_idx <= start_idx:
        raise ValueError(f"missing marked Rocq section {tag!r}")
    return text[start_idx + len(begin) : end_idx]


def audit_rocq_lock(lock_text: str) -> dict[str, object]:
    """Verify the locked Rocq minimal CIC opam closure contains zero transfer plugins."""
    installed = re.search(r"^installed:\s*\[([^]]*)\]", lock_text, re.MULTILINE)
    if installed is None:
        raise ValueError("Rocq lock is missing its installed package list")
    packages = _QUOTED_PKG_RE.findall(installed[1])
    rocq_core = next((pkg for pkg in packages if pkg.startswith("rocq-core.")), "")
    rocq_stdlib = next((pkg for pkg in packages if pkg.startswith("rocq-stdlib.")), "")
    plugin_hits = [
        pkg
        for pkg in _QUOTED_PKG_RE.findall(lock_text)
        if any(tok in pkg.lower() for tok in _EXCLUDED_PLUGIN_TOKENS)
    ]
    return {
        "rocq_core": rocq_core,
        "rocq_stdlib": rocq_stdlib,
        "package_count": len(packages),
        "external_transfer_plugins": plugin_hits,
        "minimal_cic_closure_clean": rocq_core == f"rocq-core.{proofenv.ROCQ_VERSION}" and not plugin_hits,
    }


def run_proof_transfer_trial(root: Path, *, replay_rocq: bool = True) -> dict[str, object]:
    """Run the Q25cg representation-proof transfer trial and return measurements."""
    trial_path = root / PROOF_TRANSFER_TRIAL_V
    quot_path = root / QUOTIENT_TRANSFER_V
    lock_path = root / ROCQ_LOCK_PATH

    trial_text = trial_path.read_text(encoding="utf-8")
    quot_text = quot_path.read_text(encoding="utf-8")
    lock_text = lock_path.read_text(encoding="utf-8")

    if "graded_cbv_span_carrier" in trial_text or "graded_cbv_span_carrier" in quot_text:
        raise ValueError("proof_transfer_trial.v must not import graded_cbv_span_carrier")

    solver_ledger.check_kernel_profile(trial_text)
    solver_ledger.check_kernel_profile(quot_text)
    if solver_ledger.ledger(trial_text):
        raise ValueError("proof_transfer_trial.v must declare zero solver axioms")
    if solver_ledger.ledger(quot_text):
        raise ValueError("quotient_transfer.v must declare zero solver axioms")

    native_section = _extract_marked_section(trial_text, "native_baseline")
    trocq_section = _extract_marked_section(trial_text, "trocq_candidate")

    elab = quotient_transfer.QuotientElaborator()
    emitted_verdict = elab.check_quotient_and_transfer(
        quotient=quotient_transfer.QuotientDecl(
            "RingParity", "nat", "mod2_eq", sym_proved=True, trans_proved=True,
        ),
        operations=(
            quotient_transfer.LiftedOperation("RingStep", "RingParity", "RingParity", True),
        ),
        witness=quotient_transfer.TransferWitness("nat", "RingParity", "ring_rel", "R4"),
        polarity="covariant",
        needs_eq=True,
    )
    if not emitted_verdict.accepted:
        raise ValueError(f"QuotientElaborator refused trial witness: {emitted_verdict.errors}")

    lock_audit = audit_rocq_lock(lock_text)
    if not lock_audit["minimal_cic_closure_clean"]:
        raise ValueError(f"unexpected Rocq lock closure: {lock_audit}")

    measurements: dict[str, object] = {
        "total_trial_loc": _count_noncomment_rocq_lines(trial_text),
        "native_baseline_loc": _count_noncomment_rocq_lines(native_section),
        "trocq_candidate_loc": _count_noncomment_rocq_lines(trocq_section),
        "trial_v_bytes": len(trial_text.encode("utf-8")),
        "quotient_transfer_v_bytes": len(quot_text.encode("utf-8")),
        "generated_gallina_bytes": len(emitted_verdict.emitted_gallina.encode("utf-8")),
        "theorem_count": len(PROOF_TRANSFER_THEOREMS),
    }

    if replay_rocq:
        reported_axioms, compile_ns, chk_ns = rocq_cache.verify_gallina_units(
            [
                ("quotient_transfer.v", quot_text.encode("utf-8")),
                ("proof_transfer_trial.v", trial_text.encode("utf-8")),
            ],
            audit_imports=("proof_transfer_trial",),
            theorem_refs=[f"ProofTransferTrial.{name}" for name in PROOF_TRANSFER_THEOREMS],
            module_name="ProofTransferTrial",
            audit_filename="AuditProofTransferTrial.v",
            prefix="holdfast-proof-transfer-",
        )
        rocq_audit: dict[str, object] = {
            "replayed": True,
            "reported_axioms": reported_axioms,
            "zero_axioms": not reported_axioms,
            "compile_ns": compile_ns,
            "chk_ns": chk_ns,
            "compile_ms": round(compile_ns / 1_000_000.0, 3),
            "rocqchk_ms": round(chk_ns / 1_000_000.0, 3),
            "audited_theorems": list(PROOF_TRANSFER_THEOREMS),
        }
    else:
        rocq_audit = {
            "replayed": False,
            "reported_axioms": [],
            "zero_axioms": None,
            "compile_ns": 0,
            "chk_ns": 0,
            "compile_ms": 0.0,
            "rocqchk_ms": 0.0,
            "audited_theorems": list(PROOF_TRANSFER_THEOREMS),
        }

    return {
        "trial": "Q25cg",
        "measurements": measurements,
        "rocq_audit": rocq_audit,
        "lock_audit": lock_audit,
        "upstream_comparison": [dict(row) for row in UPSTREAM_COMPARISON],
        "disposition": dict(TRIAL_DISPOSITION),
    }
