# SPDX-License-Identifier: Apache-2.0
"""Audit immutable GitHub Actions references, composite children, and runner labels."""

import re
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import quote

from toolchain.dependency_audit import OSV, Finding, get_bytes, github_refs, github_release, osv

_SHA = re.compile(r"[0-9a-f]{40}\Z")
_VERSION = re.compile(r"v?\d+\.\d+\.\d+\Z")
_USES = re.compile(r"^\s*(?:-\s*)?uses:\s*['\"]?([^\s'\"#]+)['\"]?([^\n]*)$", re.MULTILINE)
_LABEL = re.compile(r"\b(?:ubuntu|windows|macos)-(?:latest|[0-9]+(?:\.[0-9]+)?)(?:-arm)?\b")
_RUNTIME = re.compile(r"^\s+using:\s*['\"]?([\w-]+)", re.MULTILINE)
_API = "https://api.github.com/repos"
_IMAGES = "https://github.com/actions/runner-images#available-images"


@dataclass(frozen=True)
class Action:
    name: str
    directory: str
    pin: str
    version: str
    owner: str


def _scan(text: str, owner: str) -> list[Action]:
    actions = []
    for match in _USES.finditer(text):
        target, _, pin = match[1].partition("@")
        if target.startswith(("./", "$/")):
            continue
        org, slash, name = target.partition("/")
        repo, _, directory = name.partition("/")
        if (not slash or not re.fullmatch(r"[\w.-]+/[\w.-]+", f"{org}/{repo}")
                or target.startswith("docker://")):
            actions.append(Action(target, "", pin, "", owner))
            continue
        version = match[2].partition("#")[2].strip().split()
        tag = version[0] if version and _VERSION.fullmatch(version[0]) else ""
        actions.append(Action(f"{org}/{repo}", directory, pin, tag, owner))
    return actions


def _commit(action: str, tag: str) -> str:
    refs = github_refs(action)
    ref = f"refs/tags/{tag}"
    sha = refs.get(ref + "^{}", refs.get(ref, ""))
    if _SHA.fullmatch(sha):
        return sha
    raise ValueError(f"cannot resolve {action} {tag} to a full commit")


def _definition(action: Action, pin: str) -> str:
    if action.directory == ".github/workflows" or action.directory.startswith(".github/workflows/"):
        path = quote(action.directory, safe="/")
        return get_bytes(f"https://raw.githubusercontent.com/{action.name}/{pin}/{path}").decode("utf-8")
    directory = quote(action.directory.strip("/"), safe="/")
    prefix = f"https://raw.githubusercontent.com/{action.name}/{pin}/"
    if directory:
        prefix += directory + "/"
    try:
        return get_bytes(prefix + "action.yml").decode("utf-8")
    except ValueError as error:
        if not str(error).endswith("HTTP 404"):
            raise
    return get_bytes(prefix + "action.yaml").decode("utf-8")


def _license(action: str, pin: str) -> bytes:
    for name in ("LICENSE", "LICENSE.md", "LICENSE.txt", "COPYING"):
        try:
            return get_bytes(f"https://raw.githubusercontent.com/{action}/{pin}/{name}")
        except ValueError as error:
            if not str(error).endswith("HTTP 404"):
                raise
    raise ValueError(f"could not verify {action}'s license at {pin}")


def _update(root: Path, action: Action, tag: str, pin: str) -> None:
    path = root / action.owner
    text = path.read_text(encoding="utf-8")
    target = action.name + (f"/{action.directory}" if action.directory else "")

    def replace(match: re.Match[str]) -> str:
        if match[1] != f"{target}@{action.pin}":
            return match[0]
        new = match[0].replace(f"{target}@{action.pin}", f"{target}@{pin}", 1)
        return new.replace(f"# {action.version}", f"# {tag}", 1)

    changed = _USES.sub(replace, text)
    if changed == text:
        raise ValueError(f"action reference in {action.owner} moved during audit")
    notices = root / "THIRD-PARTY.md"
    original = notices.read_text(encoding="utf-8")
    updated = original.replace(f"{action.name}` {action.version} at `{action.pin}`",
                               f"{action.name}` {tag} at `{pin}`").replace(
                                   f"/{action.name}/blob/{action.pin}/", f"/{action.name}/blob/{pin}/")
    path.write_text(changed, encoding="utf-8", newline="\n")
    if updated != original:
        notices.write_text(updated, encoding="utf-8", newline="\n")


def _new_action(root: Path, action: Action, tag: str, selected: str, definition: str) -> str:
    candidate = _definition(action, selected)
    if _RUNTIME.findall(candidate) != _RUNTIME.findall(definition):
        return "Hosted-runner requirements changed in the new action definition."
    if _scan(candidate, "") != _scan(definition, ""):
        return "The new action changes its own action closure. Review the new nested pins first."
    if _license(action.name, action.pin) != _license(action.name, selected):
        return "The upstream license bytes changed and require a notice review."
    if osv("GitHub Actions", [(action.name, tag)])[(action.name, tag)]:
        return "OSV reports advisories against the candidate."
    _update(root, action, tag, selected)
    return ""


def _review_action(root: Path, action: Action, *, apply: bool) -> tuple[Finding, list[Action]]:
    category = "ci" if action.owner.startswith(".github/") else "ci-composite"
    source = f"https://github.com/{action.name}/releases"
    if not _SHA.fullmatch(action.pin) or not action.version:
        return Finding(category, action.name, action.pin, "", "manual", action.owner,
                       "Review the moving reference or unlabelled commit and record its immutable release identity."), []
    definition = _definition(action, action.pin)
    children = _scan(definition, f"{action.name}@{action.pin}")
    if _commit(action.name, action.version) != action.pin:
        return Finding(category, action.name, action.pin, action.version, "security", source,
                       f"The pinned commit and its annotated release disagree in {action.owner}."), children
    tag, source = github_release(action.name)
    if not _VERSION.fullmatch(tag):
        raise ValueError(f"{action.name} did not provide a stable versioned release")
    if tag == action.version:
        return Finding(category, action.name, action.version, tag, "current", source, action.owner), children
    current_version = tuple(map(int, action.version.lstrip("v").split(".")))
    latest_version = tuple(map(int, tag.lstrip("v").split(".")))
    if latest_version <= current_version:
        return Finding(category, action.name, action.version, tag, "manual", source,
                       f"The newest stable release is at or below the selected release in {action.owner}."), children
    detail = action.owner
    status = "outdated"
    same_major = latest_version[0] == current_version[0]
    if apply and category == "ci" and same_major:
        selected = _commit(action.name, tag)
        reason = _new_action(root, action, tag, selected, definition)
        status = "manual" if reason else "applied"
        detail = f"{action.owner}. {reason}" if reason else f"{action.owner} pins {selected}."
    elif apply:
        status = "manual"
        detail += ". Review the parent action or qualify the new major release."
    return Finding(category, action.name, action.version, tag, status, source, detail), children


def _advisories(actions: list[Action], findings: list[Finding]) -> None:
    pins = sorted({(action.name, action.version) for action in actions if action.version})
    results = osv("GitHub Actions", pins)
    findings.append(Finding("ci", "OSV advisories", str(len(results)), "", "current", OSV,
                            "Checked the versioned action pins and their composite children."))
    for (name, version), ids in results.items():
        findings.extend(Finding("ci", name, version, "", "security", f"https://osv.dev/vulnerability/{item}")
                        for item in ids)


def review(root: Path, *, apply: bool) -> list[Finding]:
    """Compare workflow and local composite pins with upstream and check their advisories."""
    paths = sorted({*root.glob(".github/workflows/*.yml"), *root.glob(".github/workflows/*.yaml"),
                    *root.glob(".github/actions/**/action.y*ml")})
    findings: list[Finding] = []
    pending: list[Action] = []
    labels: set[str] = set()
    for path in paths:
        text = path.read_text(encoding="utf-8")
        pending.extend(_scan(text, path.relative_to(root).as_posix()))
        labels.update(_LABEL.findall(text))
    if labels:
        try:
            images = get_bytes("https://raw.githubusercontent.com/actions/runner-images/main/README.md").decode("utf-8")
            published = set(_LABEL.findall(images))
            findings.extend(Finding("ci", "GitHub runner image", label, "", "ambient" if label in published else "manual",
                                    _IMAGES, "GitHub updates the image behind this label." if label in published
                                    else "The current standard hosted image list does not contain this label.")
                            for label in sorted(labels))
        except ValueError as error:
            findings.append(Finding("ci", "GitHub runner images", ", ".join(sorted(labels)), "", "error",
                                    _IMAGES, str(error)))
    seen: set[Action] = set()
    visited: set[tuple[str, str, str]] = set()
    while pending:
        action = pending.pop(0)
        if action in seen:
            continue
        seen.add(action)
        if len(seen) > 128:
            findings.append(Finding("ci", "action closure", "", "", "error", _API,
                                    "The action graph exceeded the audit limit."))
            break
        try:
            finding, children = _review_action(root, action, apply=apply)
        except (OSError, ValueError) as error:
            finding = Finding("ci", action.name, action.pin, "", "error", action.owner, str(error))
            children = []
        findings.append(finding)
        key = (action.name, action.directory, action.pin)
        if key not in visited:
            visited.add(key)
            pending.extend(children)
    try:
        _advisories(list(seen), findings)
    except ValueError as error:
        findings.append(Finding("ci", "OSV", "", "", "error", OSV, str(error)))
    return findings
