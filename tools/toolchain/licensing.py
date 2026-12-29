# SPDX-License-Identifier: Apache-2.0
"""Bind MarkGuard to HoldFast's tracked corpus and embedded Octicons notice."""

import re
from collections.abc import Mapping
from pathlib import Path
from typing import TYPE_CHECKING

from toolchain import corpus, markguard_pin

if TYPE_CHECKING:
    import markguard

_ICON_FILE = "docs/github.svg"
_MIT_PREFIX = "Copyright" + " (c) "
BINARY_ASSETS = frozenset({"docs/playground-preview.png"})


def validate(policy: markguard.Policy) -> None:
    """Keep the required HoldFast profile and the corpus's binary scope in sync."""
    if (policy.mode != "reuse" or policy.declaration != "COPYRIGHT.md"
            or policy.default != "Apache-2.0" or set(policy.binary) != BINARY_ASSETS
            or set(policy.texts) != {"Apache-2.0", "CC-BY-4.0", "MIT"}
            or policy.expected(_ICON_FILE).license != "MIT"):
        raise ValueError("expected HoldFast's root REUSE policy, license texts and binary assets")


def _policy(root: Path, loaded: corpus.Corpus) -> markguard.Policy:
    if "licensing.toml" not in loaded.indexed:
        raise ValueError("the repository policy must be tracked")
    markguard_pin.activate()
    import markguard

    policy = markguard.load(root)
    validate(policy)
    return policy


def marks_findings(
    root: Path,
    loaded: corpus.Corpus,
    *,
    text_cache: Mapping[str, str] | None = None,
    strict: bool = True,
) -> list[str]:
    """Check declarations against the same text snapshot used by the hygiene checks."""
    if drift := loaded.indexed.symmetric_difference(loaded.tracked):
        return [f"{path}: missing or unmerged licensing input" for path in sorted(drift)]
    try:
        policy = _policy(root, loaded)
    except (OSError, ValueError) as exc:
        return [f"licensing.toml: {exc}"]
    import markguard.policy

    docs = {doc.name: doc.raw for doc in loaded.docs}
    cache = {**text_cache, **docs} if text_cache is not None else docs
    result = markguard.scan_marks(root, policy, loaded.tracked, cache=cache, strict=strict)
    problems = result.faults + result.rulings
    example = f"<!-- REUSE-IgnoreStart -->\n\n```text\n# {markguard.policy.TAG}: Apache-2.0\n```\n\n<!-- REUSE-IgnoreEnd -->"
    if example not in docs.get("COPYRIGHT.md", ""):
        problems.append("COPYRIGHT.md: missing the canonical Apache-2.0 example in a REUSE ignore block")
    return problems


def _octicon_findings(root: Path, mit_text: str) -> list[str]:
    from markguard.policy import HOLDER, TAG

    try:
        svg = (root / _ICON_FILE).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as err:
        return [f"{_ICON_FILE}: cannot read the MIT-licensed SVG: {err}"]
    header, open_comment, content = svg.partition("<!--\n")
    notice, close_comment, artwork = content.partition("-->")
    _, _, license_notice = notice.strip().partition("\n\n")
    if (
        not open_comment
        or not close_comment
        or re.fullmatch(r"\s*<svg\b[^>]*>.*</svg>\s*", artwork, re.DOTALL) is None
    ):
        return [f"{_ICON_FILE}: expected MIT notice comment before the SVG artwork"]
    title, _, body = mit_text.partition("\n\n")
    copyright_line, _, terms = body.partition("\n\n")
    holder = copyright_line.removeprefix(_MIT_PREFIX)
    if (
        title != "MIT License"
        or not copyright_line.startswith(_MIT_PREFIX)
        or not holder
        or not terms.strip()
        or f"<!-- {TAG}: MIT -->" not in header.splitlines()
        or f"<!-- {HOLDER}: {holder} -->" not in header.splitlines()
        or license_notice.split() != mit_text.split()
    ):
        return [f"{_ICON_FILE}: SVG MIT copyright and license notice must match LICENSES/MIT.txt"]
    return []


def findings(root: Path, loaded: corpus.Corpus, *, strict: bool = True) -> list[str]:
    """Check assignments and bind the tracked MIT text to the distributed SVG."""
    try:
        policy = _policy(root, loaded)
    except (OSError, ValueError) as exc:
        return [f"licensing.toml: {exc}"]
    import markguard

    result = markguard.scan_manifest(root, policy, loaded.tracked, indexed=loaded.indexed, strict=strict)
    if _ICON_FILE not in loaded.indexed:
        result.faults.append(f"{_ICON_FILE}: MIT-licensed SVG must be in a tracked file")
    elif "MIT" in result.texts:
        result.faults.extend(_octicon_findings(root, result.texts["MIT"]))
    return result.faults
