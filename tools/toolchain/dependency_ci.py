# SPDX-License-Identifier: Apache-2.0
"""Audit immutable action references, their runtime inputs, and hosted runners."""

import json
import re
from collections import defaultdict
from dataclasses import dataclass, replace
from pathlib import Path, PurePosixPath
from urllib.parse import quote

from toolchain.dependency_audit import (
    OSV,
    Finding,
    get_bytes,
    get_json,
    github_refs,
    github_release,
    osv,
)
from toolchain.hashing import sha256_bytes

_SHA = re.compile(r"[0-9a-f]{40}\Z")
_VERSION = re.compile(r"v?\d+\.\d+\.\d+\Z")
_USES = re.compile(r"^\s*(?:-\s*)?uses:\s*['\"]?([^\s'\"#]+)['\"]?([^\n]*)$", re.MULTILINE)
_LABEL = re.compile(r"\b(?:ubuntu|windows|macos)-(?:latest|[0-9]+(?:\.[0-9]+)?)(?:-arm)?\b")
_RUNTIME = re.compile(r"^\s+using:\s*['\"]?([\w-]+)", re.MULTILINE)
_SHELL = re.compile(r"^[ \t]+shell:[ \t]*['\"]?([\w.-]+)", re.MULTILINE)
_PAGES_TAR = re.compile(r"^[ \t]+tar[ \t]+\\[ \t]*$", re.MULTILINE)
_NODE = re.compile(r"node\d+\Z")
_NPM_NAME = re.compile(r"(?:@[\w.-]+/)?[\w.-]+\Z", re.ASCII)
_NPM_VERSION = re.compile(r"\d+\.\d+\.\d+(?:-[\w.-]+)?(?:\+[\w.-]+)?\Z", re.ASCII)
_API = "https://api.github.com/repos"
_IMAGES = "https://github.com/actions/runner-images#available-images"
_RAW = "https://raw.githubusercontent.com"
_NPM_CATEGORY = "ci/npm"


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
        return get_bytes(f"{_RAW}/{action.name}/{pin}/{path}").decode("utf-8")
    directory = quote(action.directory.strip("/"), safe="/")
    prefix = f"{_RAW}/{action.name}/{pin}/"
    if directory:
        prefix += directory + "/"
    try:
        return get_bytes(prefix + "action.yml").decode("utf-8")
    except ValueError as error:
        if not str(error).endswith("HTTP 404"):
            raise
    return get_bytes(prefix + "action.yaml").decode("utf-8")


def _npm_paths(source: str) -> dict[tuple[str, str], set[str]]:
    lock = get_json(source)
    packages = lock.get("packages")
    if lock.get("lockfileVersion") not in (2, 3) or not isinstance(packages, dict) \
            or not isinstance(packages.get(""), dict):
        raise ValueError(f"{source} does not contain a supported npm package lock")
    versions: dict[tuple[str, str], set[str]] = defaultdict(set)
    for path, entry in packages.items():
        if path == "":
            continue
        if not isinstance(path, str) or not isinstance(entry, dict):
            raise ValueError(f"{source} has an invalid package entry")  # noqa: TRY004
        if entry.get("dev") is True:
            continue
        _, marker, installed_name = ("/" + path).rpartition("/node_modules/")
        name, version = entry.get("name", installed_name), entry.get("version")
        resolved = entry.get("resolved")
        registry = isinstance(resolved, str) and resolved.startswith("https://registry.npmjs.org/")
        if (not marker or not isinstance(name, str) or not _NPM_NAME.fullmatch(name)
                or not isinstance(version, str) or not _NPM_VERSION.fullmatch(version)
                or not (registry or (entry.get("inBundle") is True and resolved is None))):
            raise ValueError(f"{source} has an unsupported production package entry at {path}")
        versions[name, version].add(path)
    return versions


def _npm_lock(source: str) -> set[tuple[str, str]]:
    return set(_npm_paths(source))


# Match the full installation path. Nested packages can have a different version at the root.
_MODULE = re.compile(r"(?<![\w.-])node_modules/(?:@[\w.-]+/)?[\w.-]+(?:/node_modules/(?:@[\w.-]+/)?[\w.-]+)*(?![\w.-])")
_ENTRY = re.compile(r"""  (pre|main|post):[ \t]*(['"]?)([^\s'"]+)\2[ \t]*(?:#.*)?""")


def _entry_paths(definition: str) -> dict[str, list[str]]:
    result: dict[str, list[str]] = defaultdict(list)
    in_runs = False
    for line in definition.splitlines():
        if line and not line.startswith((" ", "#")):
            in_runs = line.rstrip() == "runs:"
        if not in_runs or not re.match(r"\s+(?:pre|main|post):", line):
            continue
        match = _ENTRY.fullmatch(line)
        if not match:
            raise ValueError("unsupported Node action entry point syntax")
        phase, name = match[1], match[3]
        path = PurePosixPath(name)
        if (path.is_absolute() or ".." in path.parts or not re.fullmatch(r"[\w./-]+\.[cm]?js", name)
                or any(phase in steps for steps in result.values())):
            raise ValueError(f"unrecognized or duplicate action entry point for {phase}")
        result[path.as_posix()].append(phase)
    if not any("main" in steps for steps in result.values()):
        raise ValueError("Node action lacks a readable main entry point")
    return result


def _bundle_paths(source: str) -> tuple[str, set[str], str]:
    body = get_bytes(source, limit=16_000_000)
    script = body.decode("utf-8")
    paths = {match[0] for match in _MODULE.finditer(script)}
    detail = "bundle"
    if directive := re.search(r"(?m)^//# sourceMappingURL=(\S+)\s*\Z", script):
        if directive[1] != source.rsplit("/", 1)[1] + ".map":
            raise ValueError(f"{source} has an unsupported source map reference")
        raw = get_bytes(f"{source}.map", limit=32_000_000)
        mapping = json.loads(raw)
        sources = mapping.get("sources") if isinstance(mapping, dict) else None
        if not isinstance(sources, list) or not all(isinstance(entry, str) for entry in sources):
            raise ValueError(f"{source}.map has an invalid source list")
        paths.update(match[0] for entry in sources for match in _MODULE.finditer(entry))
        detail = f"bundle or source map (map SHA-256 {sha256_bytes(raw)})"
    return sha256_bytes(body), paths, detail


def _bundle_evidence(action: Action, definition: str, paths: dict[tuple[str, str], set[str]],
                     findings: list[Finding]) -> dict[tuple[str, str], str]:
    prefix = _npm_source(action, action.pin).rsplit("/", 1)[0]
    markers: dict[tuple[str, str], list[str]] = defaultdict(list)
    for entry, phases in _entry_paths(definition).items():
        source = f"{prefix}/{entry}"
        digest, modules, detail = _bundle_paths(source)
        label = "/".join(phases)
        findings.append(Finding("ci/bundle", f"{action.name} {label}", digest, "", "current", source,
                                f"SHA-256 of pinned {entry}. Static markers from {detail}."))
        for version, locations in paths.items():
            if matches := sorted(locations & modules):
                markers[version].append(f"{label} path {', '.join(matches)}")
    return {version: ", ".join(markers[version]) or "path unresolved" for version in paths}


def _npm_source(action: Action, pin: str) -> str:
    prefix = f"{_RAW}/{action.name}/{pin}"
    directory = quote(action.directory.strip("/"), safe="/")
    return f"{prefix}/{directory}/package-lock.json" if directory else f"{prefix}/package-lock.json"


def _npm_security(source: str) -> set[tuple[str, str]]:
    matches = osv("npm", sorted(_npm_lock(source)))
    return {(name, identifier) for (name, _), identifiers in matches.items() for identifier in identifiers}


def _runtime_findings(actions: list[Action], shells: set[str]) -> list[Finding]:
    findings: list[Finding] = []
    owners: dict[tuple[str, str], set[str]] = defaultdict(set)
    for action in actions:
        if not _SHA.fullmatch(action.pin):
            continue
        source = _npm_source(action, action.pin)
        try:
            definition = _definition(action, action.pin)
            shells.update(_SHELL.findall(definition))
            attribution = f"{action.name}@{action.pin}"
            if action.name == "actions/upload-pages-artifact" and _PAGES_TAR.search(definition):
                findings.append(Finding("ci", "GitHub runner tar", "tar", "", "ambient", _IMAGES,
                                        f"The runner supplies tar for {attribution}."))
            runtimes = sorted({runtime for runtime in _RUNTIME.findall(definition) if _NODE.fullmatch(runtime)})
            if not runtimes:
                continue
            findings.append(Finding("ci", "GitHub Actions Node.js runtime", ", ".join(runtimes), "", "ambient",
                                    _IMAGES, f"GitHub provides the Node runtime for {attribution}."))
            versions = _npm_paths(source)
            try:
                markers = _bundle_evidence(action, definition, versions, findings)
            except (OSError, ValueError) as error:
                findings.append(Finding("ci/bundle", action.name, action.pin, "", "error", source, str(error)))
                markers = {}
            for version in versions:
                owners[version].add(f"{attribution} ({markers.get(version, 'bundle evidence unavailable')})")
            findings.append(Finding(_NPM_CATEGORY, action.name, action.version, "", "current", source,
                                    f"Read {len(versions)} exact production versions from the action's source lock."))
        except (OSError, ValueError) as error:
            findings.append(Finding(_NPM_CATEGORY, action.name, action.version, "", "error", source, str(error)))
    findings.extend(Finding("ci", "GitHub runner shell", shell, "", "ambient", _IMAGES,
                            "The workflow or action selects the shell supplied by the runner.")
                    for shell in sorted(shells))
    if owners:
        try:
            matches = osv("npm", sorted(owners))
        except ValueError as error:
            findings.append(Finding(_NPM_CATEGORY, "OSV advisories", "", "", "error", OSV, str(error)))
        else:
            findings.append(Finding(_NPM_CATEGORY, "OSV advisories", str(len(matches)), "", "current", OSV,
                                    "Checked the production dependency versions in the actions' pinned source locks."))
            for (name, version), identifiers in matches.items():
                detail = "Production source lock for " + ", ".join(sorted(owners[name, version])) + "."
                detail += " Static paths cannot establish execution or applicability."
                findings.extend(Finding(_NPM_CATEGORY, name, version, "", "security",
                                        f"https://osv.dev/vulnerability/{identifier}", detail)
                                for identifier in identifiers)
    return findings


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
    if any(_NODE.fullmatch(runtime) for runtime in _RUNTIME.findall(candidate)):
        try:
            existing = _npm_security(_npm_source(action, action.pin))
            introduced = _npm_security(_npm_source(action, selected)) - existing
        except ValueError as error:
            return f"Could not check the candidate's production npm lock: {error}"
        if introduced:
            identifiers = ", ".join(f"{name} ({identifier})" for name, identifier in sorted(introduced))
            return f"The candidate production npm lock adds OSV advisories: {identifiers}."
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
    shells: set[str] = set()
    for path in paths:
        text = path.read_text(encoding="utf-8")
        pending.extend(_scan(text, path.relative_to(root).as_posix()))
        labels.update(_LABEL.findall(text))
        shells.update(_SHELL.findall(text))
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
    effective: dict[tuple[str, str, str], Action] = {}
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
        if finding.status == "applied":
            action = replace(action, pin=_commit(action.name, finding.latest), version=finding.latest)
        effective[action.name, action.directory, action.pin] = action
    try:
        _advisories(list(effective.values()), findings)
    except ValueError as error:
        findings.append(Finding("ci", "OSV", "", "", "error", OSV, str(error)))
    return [*findings, *_runtime_findings(list(effective.values()), shells)]
