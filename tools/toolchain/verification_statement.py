# SPDX-License-Identifier: Apache-2.0
"""Render and diff verification statements with field-level provenance labels."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Literal, cast

from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

Provenance = Literal["receipt", "sidecar-bound", "sidecar-unbound"]
PROVENANCE_RANK: dict[str, int] = {
    "sidecar-unbound": 0,
    "sidecar-bound": 1,
    "receipt": 2,
}
SCHEMA = "holdfast-verification-statement/1"


def _load_json_object(path: Path, label: str) -> tuple[bytes, dict[str, object]]:
    raw = path.read_bytes()
    data = json.loads(raw.decode("utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"{label} {path} must be a JSON object")
    return raw, cast("dict[str, object]", data)


def _bind_sidecar(
    receipt: dict[str, object],
    digest_key: str,
    sidecar_path: Path | None,
    label: str,
) -> tuple[dict[str, object] | None, Provenance | None, str | None]:
    if sidecar_path is None:
        return None, None, None
    raw, parsed = _load_json_object(sidecar_path, label)
    actual_sha = sha256_bytes(raw)
    expected = receipt.get(digest_key)
    if isinstance(expected, str) and expected:
        if actual_sha != expected:
            raise ValueError(
                f"bound sidecar {label} digest mismatch: receipt commits {expected}, file has {actual_sha}",
            )
        return parsed, "sidecar-bound", actual_sha
    return parsed, "sidecar-unbound", actual_sha


def _extract_dual_kernel(
    receipt: dict[str, object],
    sidecar: dict[str, object] | None,
    sidecar_prov: Provenance | None,
) -> tuple[dict[str, object], Provenance]:
    if sidecar is not None and sidecar_prov is not None:
        rocq_ok = bool(sidecar.get("rocqchk_ok", sidecar.get("rocq_ok", False)))
        minicic_ok = bool(sidecar.get("minicic_ok", sidecar.get("accepted", False)))
        agreed = bool(sidecar.get("agreed", rocq_ok and minicic_ok))
        return {"rocqchk_ok": rocq_ok, "minicic_ok": minicic_ok, "agreed": agreed}, sidecar_prov
    raw_dk = receipt.get("dual_kernel")
    if isinstance(raw_dk, dict):
        rocq_ok = bool(raw_dk.get("rocqchk_ok", False))
        minicic_ok = bool(raw_dk.get("minicic_ok", False))
        agreed = bool(raw_dk.get("agreed", rocq_ok and minicic_ok))
        return {"rocqchk_ok": rocq_ok, "minicic_ok": minicic_ok, "agreed": agreed}, "receipt"
    return {"rocqchk_ok": False, "minicic_ok": False, "agreed": False}, "receipt"


def render_statement(
    receipt_path: Path,
    *,
    spec_closure_path: Path | None = None,
    obligations_path: Path | None = None,
    dual_kernel_path: Path | None = None,
    unbound_notes_path: Path | None = None,
    passive: bool = False,
) -> dict[str, object]:
    """Build a verification statement from a receipt and optional bound/unbound sidecars."""
    receipt_bytes, receipt = _load_json_object(receipt_path, "receipt")
    tainted = bool(receipt.get("tainted", False))
    taint_reasons = sorted(str(r) for r in cast("list[object]", receipt.get("taint_reasons", [])))
    if receipt.get("elaboration_sandbox") in {"unsandboxed", "disabled"} and "unsandboxed_elaboration" not in taint_reasons:
        taint_reasons.append("unsandboxed_elaboration")
        taint_reasons.sort()
        tainted = True
    if not passive:
        if receipt.get("accepted") is False or receipt.get("status") in {"refused", "failed"}:
            raise ValueError("refused/failed receipt rejected (pass --passive to render)")
        if tainted:
            raise ValueError(f"tainted receipt rejected ({', '.join(taint_reasons)}); pass --passive to render")

    assumptions = sorted({str(a) for a in cast("list[object]", receipt.get("assumptions", []))})
    subject = str(receipt.get("subject", receipt.get("module", receipt.get("package", receipt_path.stem))))
    claim = str(receipt.get("claim", receipt.get("endpoint", receipt.get("preset", "source-verified"))))

    provenance: dict[str, Provenance] = {
        "subject": "receipt",
        "claim": "receipt",
        "assumptions": "receipt",
        "tainted": "receipt",
        "taint_reasons": "receipt",
    }

    spec_data, spec_prov, spec_file_sha = _bind_sidecar(
        receipt, "spec_closure_sha256", spec_closure_path, "spec_closure",
    )
    ob_data, ob_prov, _ = _bind_sidecar(
        receipt, "obligations_sha256", obligations_path, "obligations",
    )
    dk_data, dk_prov, _ = _bind_sidecar(
        receipt, "dual_kernel_sha256", dual_kernel_path, "dual_kernel",
    )

    dual_kernel, final_dk_prov = _extract_dual_kernel(receipt, dk_data, dk_prov)
    provenance["dual_kernel"] = final_dk_prov

    spec_summary: dict[str, object] | None = None
    if spec_data is not None and spec_prov is not None:
        provenance["spec_closure"] = spec_prov
        spec_summary = {
            "module": spec_data.get("module"),
            "spec_closure_sha256": spec_data.get("spec_closure_sha256", spec_file_sha),
            "file_sha256": spec_file_sha,
        }
    elif isinstance(receipt.get("spec_closure_sha256"), str):
        provenance["spec_closure"] = "receipt"
        spec_summary = {
            "spec_closure_sha256": receipt["spec_closure_sha256"],
        }

    obligations_summary: dict[str, object] | None = None
    if ob_data is not None and ob_prov is not None:
        provenance["obligations_summary"] = ob_prov
        obligations_summary = cast("dict[str, object]", ob_data.get("summary", ob_data))

    unbound_notes: str | None = None
    if unbound_notes_path is not None:
        unbound_notes = unbound_notes_path.read_text(encoding="utf-8")
        provenance["unbound_notes"] = "sidecar-unbound"

    core = {
        "schema": SCHEMA,
        "receipt_sha256": sha256_bytes(receipt_bytes),
        "subject": subject,
        "claim": claim,
        "assumptions": assumptions,
        "tainted": tainted,
        "taint_reasons": taint_reasons,
        "dual_kernel": dual_kernel,
        "spec_closure": spec_summary,
        "obligations_summary": obligations_summary,
        "unbound_notes": unbound_notes,
        "field_provenance": provenance,
    }
    return {
        **core,
        "statement_sha256": sha256_bytes(canonical_bytes(core)),
    }


def format_markdown(statement: dict[str, object]) -> str:
    """Render a one-page Markdown verification statement with provenance badges."""
    prov = cast("dict[str, str]", statement.get("field_provenance", {}))
    tainted = bool(statement.get("tainted", False))
    lines: list[str] = [f"# Verification Statement: `{statement.get('subject', '<unknown>')}`", ""]
    if tainted:
        reasons = ", ".join(cast("list[str]", statement.get("taint_reasons", []))) or "unspecified"
        lines.extend([f"> **[TAINTED]** Receipt carries taint reasons: `{reasons}`", ""])

    def tag(field: str) -> str:
        label = prov.get(field, "sidecar-unbound")
        return f"[{label}][UNBOUND]" if label == "sidecar-unbound" else f"[{label}]"

    lines.append(f"- **Claim** {tag('claim')}: `{statement.get('claim', '')}`")
    lines.append(f"- **Receipt SHA-256** [receipt]: `{statement.get('receipt_sha256', '')}`")
    lines.append(f"- **Statement SHA-256**: `{statement.get('statement_sha256', '')}`")

    assumptions = cast("list[str]", statement.get("assumptions", []))
    lines.append(
        f"- **Assumptions** {tag('assumptions')}: "
        + (", ".join(f"`{a}`" for a in assumptions) if assumptions else "none"),
    )

    dk = cast("dict[str, object]", statement.get("dual_kernel", {}))
    lines.append(
        f"- **Dual-kernel replay** {tag('dual_kernel')}: "
        f"`agreed={dk.get('agreed', False)}` (`rocqchk={dk.get('rocqchk_ok', False)}`, "
        f"`minicic={dk.get('minicic_ok', False)}`)",
    )

    spec_closure = statement.get("spec_closure")
    if isinstance(spec_closure, dict):
        lines.append(
            f"- **Golden spec closure** {tag('spec_closure')}: "
            f"`{spec_closure.get('spec_closure_sha256', '')}`",
        )
    ob_sum = statement.get("obligations_summary")
    if isinstance(ob_sum, dict):
        lines.append(
            f"- **Obligations summary** {tag('obligations_summary')}: "
            f"`total={ob_sum.get('total', '?')}, unproven={ob_sum.get('unproven', '?')}`",
        )
    notes = statement.get("unbound_notes")
    if isinstance(notes, str):
        lines.append(f"- **Notes** {tag('unbound_notes')}: {notes.strip()}")
    return "\n".join(lines) + "\n"


def diff_statements(base: dict[str, object], head: dict[str, object]) -> dict[str, object]:
    """Compare two verification statements and flag assurance/provenance regressions."""
    regressions: list[str] = []

    base_tainted = bool(base.get("tainted", False))
    head_tainted = bool(head.get("tainted", False))
    if not base_tainted and head_tainted:
        regressions.append("statement became tainted")

    base_taints = set(cast("list[str]", base.get("taint_reasons", [])))
    head_taints = set(cast("list[str]", head.get("taint_reasons", [])))
    added_taints = sorted(head_taints - base_taints)
    if added_taints:
        regressions.append(f"added taint reasons: {', '.join(added_taints)}")

    base_assumptions = set(cast("list[str]", base.get("assumptions", [])))
    head_assumptions = set(cast("list[str]", head.get("assumptions", [])))
    added_assumptions = sorted(head_assumptions - base_assumptions)
    if added_assumptions:
        regressions.append(f"added assumptions: {', '.join(added_assumptions)}")

    base_dk = cast("dict[str, object]", base.get("dual_kernel", {}))
    head_dk = cast("dict[str, object]", head.get("dual_kernel", {}))
    if bool(base_dk.get("agreed")) and not bool(head_dk.get("agreed")):
        regressions.append("dual-kernel agreement lost")

    base_prov = cast("dict[str, str]", base.get("field_provenance", {}))
    head_prov = cast("dict[str, str]", head.get("field_provenance", {}))
    for field in sorted(set(base_prov) & set(head_prov)):
        b_label = base_prov[field]
        h_label = head_prov[field]
        if PROVENANCE_RANK.get(h_label, -1) < PROVENANCE_RANK.get(b_label, -1):
            regressions.append(f"provenance downgraded for {field}: {b_label} -> {h_label}")

    base_sc = base.get("spec_closure")
    head_sc = head.get("spec_closure")
    base_sc_sha = base_sc.get("spec_closure_sha256") if isinstance(base_sc, dict) else None
    head_sc_sha = head_sc.get("spec_closure_sha256") if isinstance(head_sc, dict) else None
    spec_closure_changed = base_sc_sha != head_sc_sha

    return {
        "schema": 1,
        "status": "regressed" if regressions else "ok",
        "accepted": not regressions,
        "has_regressions": bool(regressions),
        "regressions": regressions,
        "spec_closure_changed": spec_closure_changed,
        "added_assumptions": added_assumptions,
        "added_taints": added_taints,
        "base_statement_sha256": base.get("statement_sha256"),
        "head_statement_sha256": head.get("statement_sha256"),
    }
