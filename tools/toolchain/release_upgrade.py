# SPDX-License-Identifier: Apache-2.0
"""Publish [upgrade reviews](../../docs/language/first-release.md#offline-upgrade-reviews) from checked locks."""

from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

type Object = dict[str, object]

SIGNATURES = "signatures.json"
DIFF = "api-diff.json"
GUIDE = "UPGRADE.md"
FILES = (SIGNATURES, DIFF, GUIDE)


def _guide(report: Object, digest: str, *, replay_rocq: bool) -> bytes:
    before = "@".join(cast("list[str]", report["baseline_root"]))
    after = "@".join(cast("list[str]", report["candidate_root"]))
    diff = cast("Object", report["contract_diff"])
    caller = cast("Object", report["client_replay"])
    ledger = cast("Object", report["assumption_ledger"])
    lines = [
        f"# Upgrade from `{before}` to `{after}`", "",
        f"**{report['verdict']}**" if replay_rocq else "**Diagnostic build. Kernel replay was skipped.**",
        "",
        "This review covers the selected source contracts and caller obligations. "
        "ABI, deployed behavior and other callers need separate checks.", "",
        "## Public changes", "",
    ]
    actions: list[str] = []
    for field, label, advice in (
        ("removed_public", "Removed", "Migrate uses of removed exports or retain an adapter."),
        ("added_public", "Added", "Check open imports for ambiguity."),
        ("changed_public", "Changed", "Compare the changed fields and replay dependent proofs."),
        ("resolution_changes", "Resolution changed", "Recheck imports and instance selection."),
    ):
        items = cast("dict[str, Object]", diff[field])
        if items:
            actions.append(advice)
        for name in sorted(items):
            fields = f" ({', '.join(sorted(items[name]))})" if field == "changed_public" else ""
            lines.append(f"- {label} `{name}`{fields}")
    if not actions:
        lines.append("No public declaration or resolution changes.")
    for module, delta in sorted(cast("dict[str, Object]", diff["modules"]).items()):
        comparison = cast("Object", delta.get("semantic", {}))
        lines.extend(
            f"- `{module}.{clause['declaration']}` {clause['role']} – {clause['verdict']}"
            for clause in cast("list[Object]", comparison.get("clauses", [])) if clause["index"] is None
        )
    lines.extend(("", "## Frozen caller", "",
                  f"`{caller['client_module']}` at SHA-256 `{caller['client_source_sha256']}`", ""))
    for side in ("baseline", "candidate"):
        status = {True: "passed", False: "failed", None: "skipped"}[cast("bool | None", caller[f"{side}_client_replayed"])]
        lines.append(f"- {side.capitalize()} replay {status} with lock `{report[f'{side}_lock_sha256']}`")
    for name, positions in sorted(cast("dict[str, list[int]]", caller["uncovered_prior_postconditions"]).items()):
        lines.append(f"- Missing proof coverage for `{name}` ensures {positions}")
    lines.extend(("", "## Trust changes", ""))
    changes: list[str] = []
    for kind in ("added", "removed"):
        for item in cast("list[Object]", ledger[f"{kind}_assumptions"]):
            path = " -> ".join(cast("list[str]", item["dependency_path"]))
            changes.append(f"{kind.capitalize()} via {path} ({item['reason']})")
        changes.extend(f"{kind.capitalize()} kernel assumption {name}"
                       for name in cast("list[str]", caller[f"{kind}_kernel_assumptions"]))
    if ledger["unchanged_signature_trust_expanded"]:
        lines.extend(("Trust expanded behind an unchanged signature.", ""))
    # Keep free-form diagnostics and premise provenance inside indented code blocks.
    lines.extend(f"    {line}" for item in changes for line in item.splitlines())
    if not changes:
        lines.append("No new or removed assumptions detected.")
    if changes:
        actions.append("Review changed premises and dependency paths before accepting this lock.")
    requirements = [item for item in cast("list[Object]", ledger["candidate"])
                    if item.get("kind") == "external" or item.get("binding")]
    if requirements:
        lines.extend(("", "### Candidate foreign grant requirements", ""))
        for item in requirements:
            path = " -> ".join(cast("list[str]", item["dependency_path"]))
            if not (instance := item.get("instance")):
                raise ValueError(f"missing owning instance for foreign premise via {path}")
            description = f"{path} at instance {instance} ({item['reason']})"
            lines.extend(f"    {line}" for line in description.splitlines())
        actions.append("Review `coverage.foreign_requirements` for every path, including external premises. "
                       "Recheck `foreign_grants` with `check-assurance WORKSPACE LOCK --policy FILE --replay` "
                       "after relocking, even when only the package instance changed.")
    failures = [str(reason) for key in ("breaking_reasons", "incomplete_reasons")
                for reason in cast("list[str]", report[key])]
    if failures:
        lines.extend(("", "## Findings", ""))
        lines.extend(f"    {line}" for item in failures for line in item.splitlines())
    lines.extend(("", "## Migration", ""))
    if diff["requires_changes"]:
        actions.append("Check that every prior legal call still meets the new preconditions.")
    if diff["ensures_changes"] or diff["restores_changes"]:
        actions.append("Reprove callers that rely on the previous result or restoration guarantees.")
    if diff["effects_changes"]:
        actions.append("Check caller effect bounds and prohibitions against the new footprint.")
    if report["verdict"] == "breaking-contract-change":
        actions.append("Version this as a breaking change or restore the previous contract.")
    actions.append("Keep the previous sources and lock until the replacement passes the required checks.")
    lines.extend(f"- {action}" for action in actions)
    lines.extend(("", f"[Public signatures]({SIGNATURES}) · [Full comparison]({DIFF})", "",
                  f"Comparison SHA-256 `{digest}`", ""))
    return "\n".join(lines).encode()


def render(report: Object, *, replay_rocq: bool) -> dict[str, bytes]:
    """Bind both interfaces and the migration guide to one freshly computed package comparison."""
    if report["refusal_reasons"]:
        raise ValueError("invalid upgrade inputs: " + " | ".join(cast("list[str]", report["refusal_reasons"])))
    caller = cast("Object", report["client_replay"])
    if not caller["client_source_sha256"]:
        raise ValueError("an upgrade review requires a frozen caller")
    if replay_rocq and (not report["kernel_replayed"] or not caller["baseline_client_replayed"]):
        raise ValueError("the baseline caller must pass kernel replay")
    diff = cast("Object", report["contract_diff"])
    if cast("Object", diff.get("theorem_matches", {})).get("status") == "replay-failed":
        raise ValueError("requested theorem matching failed kernel replay")
    signatures = {"schema": 1, **cast("Object", report["api_signatures"])}
    if cast("Object", signatures["baseline"])["producer"] != cast("Object", signatures["candidate"])["producer"]:
        raise ValueError("upgrade locks have different compiler identities")
    inventory = canonical_bytes(signatures) + b"\n"
    comparison = {key: value for key, value in report.items() if key != "api_signatures"}
    comparison["signatures_sha256"] = sha256_bytes(inventory)
    if not replay_rocq:
        comparison["endpoint"] = "diagnostic-only"
    delta = canonical_bytes(comparison) + b"\n"
    return {SIGNATURES: inventory, DIFF: delta, GUIDE: _guide(report, sha256_bytes(delta), replay_rocq=replay_rocq)}


def publish_or_verify(report: Object, directory: Path, *, verify: bool) -> None:
    """Publish a fresh directory or compare every retained file to regenerated bytes."""
    files = render(report, replay_rocq=True)
    directory = directory.absolute()
    if directory.resolve() != directory:
        raise ValueError("upgrade directory follows a filesystem alias")
    if verify:
        if {path.name for path in directory.iterdir()} != files.keys():
            raise ValueError("upgrade file inventory differs from the expected review")
        for name, data in files.items():
            path = directory / name
            if (path.is_symlink() or not path.is_file() or path.stat().st_size != len(data)
                    or path.read_bytes() != data):
                raise ValueError(f"upgrade file differs from checked inputs: {name}")
        return
    if directory.exists():
        raise ValueError("publish an upgrade review to a new directory")
    with TemporaryDirectory(dir=directory.parent, prefix=".upgrade-") as temporary:
        staging = Path(temporary)
        for name, data in files.items():
            (staging / name).write_bytes(data)
        staging.rename(directory)
