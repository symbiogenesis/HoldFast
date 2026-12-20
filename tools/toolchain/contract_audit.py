# SPDX-License-Identifier: Apache-2.0
"""Read-only [contract audit](../../docs/tooling/authoring-tools.md#compiler-commands-and-publication)."""

import json
import subprocess
import sys
from collections.abc import Sequence
from pathlib import Path
from typing import cast

from filelock import Timeout

from toolchain import (
    HoldFastError,
    assurance_presets,
    contract_diff,
    elaborate,
    gallina_module_name,
    obligations,
    parser,
    proofenv,
    rocq_cache,
    solver_ledger,
    spec_closure,
    statement_review,
)
from toolchain.ast import position
from toolchain.hashing import sha256_bytes
from toolchain.package_navigation import Navigation
from toolchain.protocol_json import MAX_BODY_BYTES, decode_message
from toolchain.source_file import SourceFile, ensure_unchanged, read_source
from toolchain.surface_syntax import strip_spans

SCHEMA = "holdfast-contract-audit/1"
type Tree = dict[str, parser.Json]
type Report = dict[str, object]


def _freeze_view(tree: Tree) -> Tree:
    """Keep public members and their owner's contracts, excluding executable method bodies."""
    ast = cast("Tree", strip_spans(tree["ast"]))
    for owner in cast("Sequence[Tree]", ast["declarations"]):
        if owner["kind"] not in {"record", "distinct", "interface", "impl"}:
            continue
        members = cast("Sequence[Tree]", owner["declarations"])
        for member in members:
            if member["kind"] in {"function", "lemma", "theorem"}:
                member["body"] = None
        # Methods can be public even when the record is private. Its invariants
        # and default effects are part of those public call boundaries.
        if owner["kind"] in {"record", "distinct"} and any(
            "public" in cast("list[parser.Json]", member["modifiers"]) for member in members
        ):
            modifiers = cast("list[parser.Json]", owner["modifiers"])
            if "public" not in modifiers:
                modifiers.append("public")
    return {"ast": ast}


def _freeze(old: SourceFile, old_tree: Tree, new: SourceFile, new_tree: Tree) -> None:
    """Compare authored contracts before trying to elaborate either implementation."""
    before_tree, after_tree = _freeze_view(old_tree), _freeze_view(new_tree)
    diff = contract_diff.compare(old.data, before_tree, new.data, after_tree)
    changes = cast("dict[str, Report]", diff["changed"])
    drift = [f"{name} removed" for name in cast("Report", diff["removed"])]
    drift.extend(f"{name} ({', '.join(fields)})" for name, fields in changes.items())
    if diff["resolution"]:
        drift.append("module resolution")
    before = spec_closure.extract_closure(old.data, before_tree)
    after = spec_closure.extract_closure(new.data, after_tree)
    helpers = cast("Report", after["transitive_helpers"])
    drift.extend(f"specification helper {key}" for key, value in cast("Report", before["transitive_helpers"]).items()
                 if helpers.get(key) != value)
    if drift:
        raise ValueError("frozen contract changed: " + ", ".join(drift))


def _obligation_targets(tree: Tree) -> dict[str, list[str]]:
    """Map authored guarantees to required proof suffixes on the resolved declaration."""
    targets: dict[str, list[str]] = {}
    for name, decl in obligations.declarations(cast("Tree", tree["ast"])):
        if name in targets:
            raise ValueError(f"ambiguous declaration in obligations: {name}")
        count = sum(c.get("role") == "ensures" for c in cast("Sequence[Tree]", decl["contracts"]))
        suffixes = [f"_ensures_{i}" for i in range(count)]
        if decl["kind"] in {"lemma", "theorem"} and suffixes:
            suffixes[0] = ""
        targets[name] = suffixes
    return targets


def _ledger(module: str, source: SourceFile, tree: Tree, targets: dict[str, list[str]], label: str) -> Report:
    """Use the same tiers for a frozen proof requirement and its checked candidate."""
    claims = [{"module": module, "declaration": name, "status": "established"}
              for name, suffixes in targets.items() if suffixes]
    return obligations.build_ledger(
        module, sources=[(str(source.path), source.data, tree)], receipts=[(label, {"claims": claims})],
    )


def _read_ratchet(snapshot: SourceFile) -> Report:
    ledger = decode_message(snapshot.data)
    if ledger.get("schema") == SCHEMA:
        if ledger.get("accepted") is not True or not isinstance(ledger.get("ledger"), dict):
            raise ValueError("expected a successful baseline audit")
        ledger = cast("Report", ledger["ledger"])
    rows = ledger.get("items")
    if (ledger.get("schema") != obligations.SCHEMA or not isinstance(rows, list)
            or ledger.get("audit_assumptions") is not False):
        raise ValueError("expected a module obligations ledger with the default audit policy")
    counts = dict.fromkeys(obligations.TIERS, 0)
    seen: set[str] = set()
    for row in rows:
        if not isinstance(row, dict):
            raise TypeError("invalid ratchet item")
        name, tier, conditions = row.get("id"), row.get("tier"), row.get("conditions")
        if (not isinstance(name, str) or not name or name in seen
                or not isinstance(tier, str) or tier not in counts
                or not isinstance(conditions, list) or any(not isinstance(c, str) for c in conditions)):
            raise ValueError("invalid or duplicate ratchet item")
        seen.add(name)
        counts[tier] += 1
    summary = {"total": len(rows), "unproven": len(rows) - counts["proven"], "tiers": counts}
    if ledger.get("summary") != summary:
        raise ValueError("ratchet summary differs from its items")
    return ledger


def _ratchet(baseline: Report, current: Report) -> None:
    code, report = obligations.compare_ratchet(baseline, current)
    if code:
        reasons = report.get("error", report.get("regressions"))
        raise ValueError(f"obligations ratchet refused: {json.dumps(reasons, sort_keys=True)}")


def _replay(module: str, gallina: str, exports: list[str]) -> None:
    version = subprocess.run([*proofenv.rocq_command(), "--version"], capture_output=True,
                             text=True, encoding="utf-8", check=True, timeout=30)
    if ".".join(map(str, solver_ledger.check_prover_version(version.stdout))) != proofenv.ROCQ_VERSION:
        raise ValueError("audit compiler differs from the locked Rocq version")
    rocq_module = gallina_module_name(module)
    body = "\n".join(f"Print Assumptions {rocq_module}.{name}." for name in exports)
    rocq_cache.replay_gallina("ContractAudit", gallina, body, expected_reports=len(exports),
                              audit_module=rocq_module, entries=())


def _audit(root: Path, source: SourceFile, frozen: SourceFile | None, ratchet: SourceFile | None,
           show: str | None = None) -> Report:
    old_tree = None
    with parser.cached_build(root) as compiled:
        tree = parser.parse_source(compiled, source.data, surface=True)
        if frozen is not None:
            try:
                old_tree = parser.parse_source(compiled, frozen.data, surface=True)
            except HoldFastError as exc:
                raise ValueError(f"{frozen.path}:{exc.line}:{exc.column}: {exc.message}") from exc
            _freeze(frozen, old_tree, source, tree)

    # The ordinary elaborator refuses holes before emitting any proof term.
    navigation = Navigation()
    checked, resolved = elaborate._checked_elaboration(source.data, tree, navigation=navigation)
    module = checked.module
    domains = assurance_presets.empty_public_caller_domains(module, module, source.data, checked)
    if domains:
        name, offset = min(domains.items(), key=lambda pair: pair[1])
        site = position(source.data[:offset].decode("utf-8"))
        raise HoldFastError("HOLDFAST116", site.line, site.column, f"public caller domain is empty for '{name}'")
    if entries := solver_ledger.ledger(checked.gallina):
        entry = entries[0]
        raise HoldFastError("solver-trust", entry.line, entry.column, f"{entry.export}: {entry.reason}")

    exports = solver_ledger.math_exports(checked.gallina) + solver_ledger.word_exports(checked.gallina)
    targets = _obligation_targets(tree)
    available = set(exports)
    emitted = {name: symbol for symbol, name in resolved.callable_source_names.items()}
    for name, suffixes in targets.items():
        if emitted.get(name) not in available or any(emitted[name] + suffix not in available for suffix in suffixes):
            raise ValueError(f"missing declaration or proof exports for {name}")
    review = statement_review.inspect({module: checked}, navigation, show, standalone=emitted)
    _replay(module, checked.gallina, exports)
    digest = sha256_bytes(checked.gallina.encode("utf-8"))
    current = _ledger(module, source, tree, targets, f"rocqchk:{digest}")
    compared: dict[str, str] = {}
    if frozen is not None and old_tree is not None:
        required = _ledger(module, frozen, old_tree, _obligation_targets(old_tree), "frozen requirements")
        _ratchet(required, current)
        compared["freeze_contracts"] = sha256_bytes(frozen.data)
    if ratchet is not None:
        _ratchet(_read_ratchet(ratchet), current)
        compared["ratchet"] = sha256_bytes(ratchet.data)
    for snapshot in (source, frozen, ratchet):
        if snapshot is not None:
            ensure_unchanged(snapshot)
    return {
        "schema": SCHEMA, "accepted": True, "module": module, "source_sha256": checked.source_sha256,
        "gallina_sha256": digest, "assumption_exports": exports, "solver_trusted": [], "axioms": [],
        "open_holes": 0, "kernel_replayed": True, "rocq_version": proofenv.ROCQ_VERSION,
        "endpoint": "standalone-mathematical-elaboration",
        "ratchet": "passed" if compared else "initialized", "baselines": compared, "ledger": current,
        **({"statement_review": review} if review is not None else {}),
    }


def run(root: Path, source: Path, *, frozen: Path | None, ratchet: Path | None, show: str | None = None) -> int:
    """Report successful audits as reusable JSON. A refusal publishes no receipt."""
    try:
        report = _audit(root, read_source(source), read_source(frozen) if frozen is not None else None,
                        read_source(ratchet, max_bytes=MAX_BODY_BYTES) if ratchet is not None else None, show)
    except HoldFastError as err:
        print(f"{source}:{err.line}:{err.column}: {err.kind}: {err.message}", file=sys.stderr)
        return 1
    except (AssertionError, OSError, RuntimeError, TypeError, ValueError, Timeout, subprocess.SubprocessError) as err:
        print(f"FAIL holdfast audit: {err}", file=sys.stderr)
        return 1
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0
