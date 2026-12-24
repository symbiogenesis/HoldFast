# SPDX-License-Identifier: Apache-2.0
"""Per-declaration verification evidence ledger and monotonic CI ratchet."""

from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from typing import TYPE_CHECKING, cast

from toolchain.hashing import sha256_bytes
from toolchain.surface_syntax import strip_spans

if TYPE_CHECKING:
    from toolchain.parser import Json

TIERS: tuple[str, ...] = (
    "uncontracted",
    "deferred",
    "assumed",
    "runtime_checked",
    "proven_conditional",
    "proven",
)
TIER_RANK: dict[str, int] = {tier: idx for idx, tier in enumerate(TIERS)}
SCHEMA = "holdfast-obligations/1"

_CONTRACT_DECL_KINDS = frozenset({"function", "lemma", "theorem", "definition"})


def sanitize_text(text: str) -> str:
    """Escape ASCII control and Unicode bidi/invisible formatting characters."""
    escaped: list[str] = []
    for character in text:
        code_point = ord(character)
        if character == "\n":
            escaped.append("\\n")
        elif character == "\r":
            escaped.append("\\r")
        elif character == "\t":
            escaped.append("\\t")
        elif (
            code_point < 0x20
            or code_point == 0x7F
            or 0x200B <= code_point <= 0x200F
            or 0x202A <= code_point <= 0x202E
            or code_point == 0x2060
            or 0x2066 <= code_point <= 0x2069
            or code_point == 0xFEFF
        ):
            escaped.append(f"\\u{{{code_point:x}}}")
        else:
            escaped.append(character)
    return "".join(escaped)


def _ast_decl_name(node: Mapping[str, object]) -> str | None:
    name = node.get("name")
    if isinstance(name, dict) and isinstance(text := name.get("text"), str):
        return text
    if isinstance(name, str) and name:
        return name
    return None


def declarations(ast: Mapping[str, Json]) -> Iterator[tuple[str, dict[str, Json]]]:
    """Yield callable and proof declarations, qualifying methods by their owner."""
    items = ast.get("declarations")
    if not isinstance(items, list):
        return
    for item in items:
        if not isinstance(item, dict) or (name := _ast_decl_name(item)) is None:
            continue
        kind = item.get("kind")
        if kind in ("record", "distinct"):
            for method, member in declarations(item):
                yield f"{name}.{method}", member
        elif isinstance(kind, str) and kind in _CONTRACT_DECL_KINDS:
            yield name, item


def _has_specification_contract(node: Mapping[str, object]) -> bool:
    kind = str(node.get("kind", ""))
    if kind in {"lemma", "theorem"}:
        return True
    contracts = node.get("contracts")
    if not isinstance(contracts, list):
        return False
    for item in contracts:
        if not isinstance(item, dict):
            continue
        role = item.get("role") if item.get("kind") == "contract" else item.get("kind")
        if role in {"requires", "ensures", "restores"}:
            return True
    return False


def _map_claim_status(raw_status: str, conditions: set[str]) -> str:
    if raw_status in TIER_RANK:
        tier = raw_status
    elif raw_status == "established":
        tier = "proven_conditional" if conditions else "proven"
    elif raw_status == "checked-on-success":
        tier = "runtime_checked"
    elif raw_status == "conditional":
        tier = "proven_conditional"
    elif raw_status == "unestablished":
        tier = "deferred"
    else:
        raise ValueError(f"unsupported claim status {raw_status!r}")
    if tier == "proven" and conditions:
        return "proven_conditional"
    return tier


def _extract_receipt_conditions(receipt: Mapping[str, object]) -> set[str]:
    conditions: set[str] = set()
    if receipt.get("tainted") is True:
        reasons = receipt.get("taint_reasons")
        if isinstance(reasons, list) and reasons:
            for reason in reasons:
                conditions.add(f"taint:{reason}")
        else:
            conditions.add("taint:unspecified")
    if receipt.get("elaboration_sandbox") in {"unsandboxed", "disabled"}:
        conditions.add("sandbox:unsandboxed")
    warnings = receipt.get("spec_warnings")
    if isinstance(warnings, list):
        for warning in warnings:
            conditions.add(f"spec_warning:{warning}")
    for key in ("assumptions", "external_assumptions"):
        assumptions = receipt.get(key)
        if isinstance(assumptions, list):
            for assumption in assumptions:
                conditions.add(f"assumption:{assumption}")
    open_goals = receipt.get("open_goals")
    if isinstance(open_goals, int) and open_goals > 0:
        conditions.add(f"open_goals:{open_goals}")
    endpoint = receipt.get("endpoint")
    if isinstance(endpoint, str) and endpoint and endpoint not in {"production-qualified", "production-qualified-image"}:
        conditions.add(f"endpoint:{endpoint}")
    return conditions


def _record_item(
    items_by_id: dict[str, dict[str, object]],
    item_id: str,
    tier: str,
    conditions: set[str],
    *,
    source_ref: str | None = None,
    evidence_ref: str | None = None,
) -> None:
    existing = items_by_id.get(item_id)
    if existing is None:
        items_by_id[item_id] = {
            "id": item_id,
            "tier": tier,
            "conditions": sorted(conditions),
            "sources": [source_ref] if source_ref is not None else [],
            "evidence": [evidence_ref] if evidence_ref is not None else [],
        }
        return
    cur_tier = cast("str", existing["tier"])
    if TIER_RANK[tier] > TIER_RANK[cur_tier]:
        existing["tier"] = tier
        existing["conditions"] = sorted(conditions)
    elif TIER_RANK[tier] == TIER_RANK[cur_tier] and tier == cur_tier:
        merged = set(cast("list[str]", existing["conditions"]))
        if len(conditions) < len(merged) or not merged:
            existing["conditions"] = sorted(conditions)
    if source_ref is not None and source_ref not in cast("list[str]", existing["sources"]):
        cast("list[str]", existing["sources"]).append(source_ref)
    if evidence_ref is not None and evidence_ref not in cast("list[str]", existing["evidence"]):
        cast("list[str]", existing["evidence"]).append(evidence_ref)


def build_ledger(
    scope: str,
    *,
    sources: Sequence[tuple[str, bytes, Mapping[str, Json]]] = (),
    receipts: Sequence[tuple[str, Mapping[str, object]]] = (),
    audit_assumptions: bool = False,
) -> dict[str, object]:
    """Build a deterministic per-declaration evidence ledger."""
    if not scope.strip():
        raise ValueError("scope must be a non-empty string")
    items_by_id: dict[str, dict[str, object]] = {}
    source_records: list[dict[str, str]] = []

    for label, raw_bytes, parsed_tree in sources:
        source_records.append({"kind": "source", "label": label, "sha256": sha256_bytes(raw_bytes)})
        raw_ast = parsed_tree.get("ast")
        if not isinstance(raw_ast, dict):
            raise TypeError(f"source {label!r} missing AST")
        ast_node = strip_spans(raw_ast)
        if not isinstance(ast_node, dict):
            raise TypeError(f"source {label!r} stripped AST must be a mapping")
        module = _ast_decl_name(ast_node) or "<unknown>"
        for name, declaration in declarations(ast_node):
            item_id = f"{module}::{name}"
            tier = "deferred" if _has_specification_contract(declaration) else "uncontracted"
            _record_item(items_by_id, item_id, tier, set(), source_ref=label)

    for label, receipt in receipts:
        source_records.append({"kind": "receipt", "label": label})
        receipt_conditions = _extract_receipt_conditions(receipt)
        claims = receipt.get("claims")
        if isinstance(claims, list):
            # Group multiple clauses on the same declaration; weakest clause governs unless single item
            claims_by_declaration: dict[str, list[tuple[str, set[str]]]] = {}
            for claim in claims:
                if not isinstance(claim, dict):
                    continue
                module_name = str(claim.get("module", "")).strip()
                declaration_name = str(claim.get("declaration", "")).strip()
                if not module_name or not declaration_name:
                    continue
                item_id = f"{module_name}::{declaration_name}"
                conditions = set(receipt_conditions)
                claim_assumptions = claim.get("assumptions")
                if isinstance(claim_assumptions, list):
                    for assumption in claim_assumptions:
                        conditions.add(f"assumption:{assumption}")
                endpoint = claim.get("endpoint")
                if isinstance(endpoint, str) and endpoint and endpoint not in {
                    "production-qualified",
                    "production-qualified-image",
                }:
                    conditions.add(f"endpoint:{endpoint}")
                tier = _map_claim_status(str(claim.get("status", "unestablished")), conditions)
                claims_by_declaration.setdefault(item_id, []).append((tier, conditions))
            for item_id, rows in claims_by_declaration.items():
                weakest_tier, _ = min(rows, key=lambda pair: TIER_RANK[pair[0]])
                merged_conditions: set[str] = set()
                for _, claim_conditions in rows:
                    merged_conditions.update(claim_conditions)
                if weakest_tier == "proven" and merged_conditions:
                    weakest_tier = "proven_conditional"
                _record_item(items_by_id, item_id, weakest_tier, merged_conditions, evidence_ref=label)

        raw_items = receipt.get("items")
        if isinstance(raw_items, list):
            for entry in raw_items:
                if not isinstance(entry, dict):
                    continue
                item_id = str(entry.get("id", "")).strip()
                if not item_id:
                    continue
                conditions = set(receipt_conditions)
                entry_conditions = entry.get("conditions")
                if isinstance(entry_conditions, list):
                    for condition in entry_conditions:
                        conditions.add(str(condition))
                tier = _map_claim_status(str(entry.get("tier", entry.get("status", "deferred"))), conditions)
                _record_item(items_by_id, item_id, tier, conditions, evidence_ref=label)

    # Apply --audit-assumptions downgrade after selecting strongest proof per item
    ordered_items: list[dict[str, object]] = []
    tier_counts: dict[str, int] = dict.fromkeys(TIERS, 0)
    for item_id in sorted(items_by_id):
        row = dict(items_by_id[item_id])
        tier = cast("str", row["tier"])
        if audit_assumptions and tier == "proven_conditional":
            tier = "assumed"
            row["tier"] = tier
        row["conditions"] = sorted(cast("list[str]", row["conditions"]))
        row["sources"] = sorted(cast("list[str]", row["sources"]))
        row["evidence"] = sorted(cast("list[str]", row["evidence"]))
        tier_counts[tier] += 1
        ordered_items.append(row)

    total = len(ordered_items)
    unproven = total - tier_counts["proven"]
    return {
        "schema": SCHEMA,
        "scope": scope,
        "audit_assumptions": audit_assumptions,
        "sources": source_records,
        "summary": {
            "total": total,
            "unproven": unproven,
            "tiers": tier_counts,
        },
        "items": ordered_items,
    }


def format_text(ledger: dict[str, object]) -> str:
    """Render a sanitized human-readable obligation ledger."""
    lines: list[str] = [
        f"scope: {sanitize_text(str(ledger.get('scope', '')))} "
        f"(audit_assumptions={bool(ledger.get('audit_assumptions', False))})",
    ]
    items = cast("list[dict[str, object]]", ledger.get("items", []))
    for item in items:
        tier = sanitize_text(str(item["tier"]))
        item_id = sanitize_text(str(item["id"]))
        conditions = cast("list[str]", item.get("conditions", []))
        suffix = f" [{', '.join(sanitize_text(condition) for condition in conditions)}]" if conditions else ""
        lines.append(f"{tier} {item_id}{suffix}")
    summary = cast("dict[str, object]", ledger.get("summary", {}))
    tiers = cast("dict[str, int]", summary.get("tiers", {}))
    counts = ", ".join(f"{tier}={tiers.get(tier, 0)}" for tier in TIERS)
    lines.append(f"summary: total={summary.get('total', 0)}, unproven={summary.get('unproven', 0)} ({counts})")
    return "\n".join(lines) + "\n"


def compare_ratchet(baseline: dict[str, object], current: dict[str, object]) -> tuple[int, dict[str, object]]:
    """Compare current ledger against baseline. Returns (exit_code, report) with 0=ok, 1=regressed, 2=incomparable."""
    for label, doc in (("baseline", baseline), ("current", current)):
        if doc.get("schema") != SCHEMA:
            return 2, {"schema": 1, "status": "error", "error": f"{label} has invalid schema {doc.get('schema')!r}"}
    if baseline.get("scope") != current.get("scope"):
        return 2, {
            "schema": 1,
            "status": "error",
            "error": f"scope mismatch: baseline {baseline.get('scope')!r} vs current {current.get('scope')!r}",
        }
    if bool(baseline.get("audit_assumptions")) != bool(current.get("audit_assumptions")):
        return 2, {
            "schema": 1,
            "status": "error",
            "error": "audit_assumptions mismatch between baseline and current ledgers",
        }

    baseline_items = {str(item["id"]): item for item in cast("list[dict[str, object]]", baseline.get("items", []))}
    current_items = {str(item["id"]): item for item in cast("list[dict[str, object]]", current.get("items", []))}
    regressions: list[dict[str, object]] = []

    for item_id in sorted(baseline_items):
        baseline_item = baseline_items[item_id]
        if item_id not in current_items:
            regressions.append({"id": item_id, "kind": "missing_item", "baseline_tier": baseline_item["tier"]})
            continue
        current_item = current_items[item_id]
        baseline_tier = str(baseline_item["tier"])
        current_tier = str(current_item["tier"])
        if TIER_RANK[current_tier] < TIER_RANK[baseline_tier]:
            regressions.append({
                "id": item_id,
                "kind": "tier_regression",
                "baseline_tier": baseline_tier,
                "current_tier": current_tier,
            })
        elif current_tier in {"proven_conditional", "assumed"}:
            baseline_conditions = set(cast("list[str]", baseline_item.get("conditions", [])))
            current_conditions = set(cast("list[str]", current_item.get("conditions", [])))
            added = sorted(current_conditions - baseline_conditions)
            if added:
                regressions.append({
                    "id": item_id,
                    "kind": "added_conditions",
                    "tier": current_tier,
                    "added_conditions": added,
                })

    b_summary = cast("dict[str, int]", baseline["summary"])
    c_summary = cast("dict[str, int]", current["summary"])
    b_unproven = int(b_summary["unproven"])
    c_unproven = int(c_summary["unproven"])
    if c_unproven > b_unproven:
        regressions.append({
            "id": "<summary>",
            "kind": "unproven_growth",
            "baseline_unproven": b_unproven,
            "current_unproven": c_unproven,
        })

    passed = not regressions
    return (0 if passed else 1), {
        "schema": 1,
        "status": "passed" if passed else "regressed",
        "accepted": passed,
        "scope": current["scope"],
        "regressions": regressions,
        "ledger": current,
    }
