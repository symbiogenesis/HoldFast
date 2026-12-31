# SPDX-License-Identifier: Apache-2.0
"""Build the [library reference](../../docs/tooling/authoring-tools.md#offline-library-reference) from one locked graph."""

import json
import tomllib
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from html import escape
from pathlib import Path
from string import Template
from tempfile import TemporaryDirectory
from typing import cast

from toolchain import (
    assurance_presets,
    contract_diff,
    corpus,
    package_evidence,
    packages,
    parser,
    release_upgrade,
    solver_ledger,
)
from toolchain.ast import HoldFastError
from toolchain.atomic import atomic_path
from toolchain.documentation import DocumentationSource
from toolchain.elaborate import elaborate_package
from toolchain.elaborate_holes import FailedClause, clause_observer
from toolchain.elaborate_types import CheckedElaboration
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes
from toolchain.signature_fields import search_fields
from toolchain.source import SourceIndex
from toolchain.source_file import ensure_unchanged, read_source

WORKSPACE = "examples/math-packages"
LOCK = "reference/guide.lock.json"
PAGE = "reference/index.html"
SEARCH = "reference/search.mjs"
INDEX = "reference/search.json"
STARTER_LOCK = "examples/settings.lock.json"
SIGNATURES = "reference/signatures.json"
UPGRADE = "reference/finite-maps"
MAP_LOCKS = {"v1": f"{UPGRADE}/baseline.lock", "v2": f"{UPGRADE}/candidate.lock"}
FILES = (LOCK, PAGE, SEARCH, INDEX, STARTER_LOCK, SIGNATURES, *MAP_LOCKS.values(),
         *(f"{UPGRADE}/{name}" for name in release_upgrade.FILES))
_TASKS = {"Look up a key", "Fill a buffer", "Decode bytes", "Find a proof"}
_GUIDES = {"ownership", "contracts", "proofs", "errors", "traps"}


@dataclass(frozen=True)
class ReleaseSignatures:
    """The current invocation's public interface projection and lock for freshness checks."""

    workspace: str
    raw_lock: bytes
    signatures: dict[str, object]


@dataclass(frozen=True)
class Entry:
    module: str
    kind: str
    summary: str
    source: str
    path: str
    start: int
    search: dict[str, object]


def _entries(closure: packages.Closure, outputs: Mapping[str, CheckedElaboration]) -> dict[str, Entry]:
    entries: dict[str, Entry] = {}
    for package, row in sorted(cast("dict[str, dict[str, object]]", closure.lock["packages"]).items()):
        for module, path in sorted(cast("dict[str, str]", row["modules"]).items()):
            source = closure.sources[module]
            docs = DocumentationSource(source)
            ast = json.loads(outputs[module].syntax)["ast"]
            declarations, _ = contract_diff.public_interface(ast)
            for name, node in declarations.items():
                key = f"{module}.{name}"
                start, end = cast("Sequence[int]", node["span"])
                doc = docs.at_offset(start)
                if not doc or not doc.text.strip() or key in entries:
                    raise ValueError(f"missing documentation or ambiguous export for {key}")
                entries[key] = Entry(module, str(node["kind"]), doc.text, source[start:end].decode(),
                                     f"{package}/{row['revision']}/{path}", start, {
                                         "package": package, "revision": row["revision"], "instance": row["instance"],
                                         "source_sha256": outputs[module].source_sha256, "span": [start, end],
                                         **search_fields(source, node),
                                     })
    return entries


def _links(catalog: dict[str, object], entries: Mapping[str, Entry]) -> dict[str, set[str]]:
    if set(catalog) != {"exports", "tasks", "laws", "related", "refusal", "guides"}:
        raise ValueError("incomplete library reference catalog")
    exports = cast("dict[str, list[str]]", catalog["exports"])
    names = [f"{module}.{name}" for module, items in exports.items() for name in items]
    if len(set(names)) != len(names) or set(names) != entries.keys():
        raise ValueError(f"reference export mismatch: {sorted(set(names) ^ entries.keys())}")
    tasks = cast("dict[str, str]", catalog["tasks"])
    if tasks.keys() != _TASKS or not set(tasks.values()) <= entries.keys():
        raise ValueError("missing task or invalid task destination")
    links = {key: set[str]() for key in entries}
    for section in ("laws", "related"):
        for key, targets in cast("dict[str, list[str]]", catalog[section]).items():
            if key not in entries or not isinstance(targets, list) or not targets:
                raise ValueError(f"missing export or links for {key}")
            for target in targets:
                if (target not in entries or target == key
                        or (section == "laws" and entries[target].kind not in {"lemma", "theorem"})):
                    raise ValueError(f"stale {section} link from {key} to {target}")
                links[key].add(target)
                links[target].add(key)
    return links


def _refusal(root: Path, spec: dict[str, str], entries: Mapping[str, Entry], closure: packages.Closure,
             outputs: Mapping[str, CheckedElaboration]) -> str:
    """Replay one edit to the selected caller against its original providers, in memory."""
    if (spec.keys() != {"example", "remove", "at", "kind", "provider", "requirement"}
            or not all(isinstance(value, str) and value.strip() for value in spec.values())):
        raise ValueError("incomplete refusal example")
    name = spec["example"]
    entry = entries.get(name)
    provider = entries.get(spec["provider"])
    if (entry is None or entry.source.splitlines().count(spec["remove"]) != 1
            or entry.source.count(spec["at"]) != 1 or provider is None
            or provider.source.count(spec["requirement"]) != 1):
        raise ValueError(f"stale refusal example for {name}")
    module = entry.module
    original = closure.sources[module]
    change = entry.start + entry.source.encode().index(spec["remove"].encode())
    edited = original[:change] + original[change + len(spec["remove"].encode()):]
    callee = spec["at"].encode()
    site = entry.start + entry.source.replace(spec["remove"], "", 1).encode().index(callee)
    line, column = SourceIndex(edited).line_col(site)
    requirement = spec["requirement"].encode()
    start = provider.start + provider.source.encode().index(requirement)
    expected = (provider.module, closure.sources[provider.module], start, start + len(requirement))
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, edited, surface=True)
    modules = [(edited, parsed) if key == module else (source, json.loads(outputs[key].syntax))
               for key, source in closure.sources.items()]
    failures: list[FailedClause] = []
    try:
        with clause_observer.set(failures):
            elaborate_package(modules, scopes=closure.scopes, linked_proofs=True,
                              require_word_proofs=True, output_limit=packages.MAX_GENERATED_BYTES)
    except HoldFastError as error:
        clause = failures[0] if len(failures) == 1 else None
        if (error.source_module != module or error.source_bytes != edited or error.kind != spec["kind"]
                or (error.line, error.column) != (line, column) or clause is None
                or clause.error is not error.__cause__ or clause.error.budget_exhausted):
            raise ValueError(f"wrong example refusal for {name} at {error.line}:{error.column}: {error}") from error
        if clause.role != "precondition" or clause.span != (site, site + len(callee)):
            raise ValueError(f"wrong example refusal for {name}: got {clause.role} at {clause.span}, "
                             f"expected a precondition at {(site, site + len(callee))}") from error
        if clause.provider_requirement() != expected:
            raise ValueError(f"wrong example refusal for {name}: expected the locked requirement "
                             f"of {spec['provider']} at {expected[2:]}") from error
        return (f'<p><strong>Checked refusal</strong> Removing <code>{escape(spec["remove"].strip())}</code> '
                f'leaves an unproved precondition at <code>{escape(spec["at"])}</code> on line {line}. '
                f'<a href="#{escape(spec["provider"])}">{escape(spec["provider"])}</a> requires '
                f'<code>{escape(spec["requirement"].removeprefix("requires "))}</code>.</p>')
    raise ValueError(f"expected example refusal for {name}, but the edited caller passed")


def _guides(specs: dict[str, dict[str, str]], entries: Mapping[str, Entry],
            refusal: str) -> dict[str, dict[str, str]]:
    """Keep each [quick guide](../../docs/tooling/authoring-tools.md#quick-guides) within one terminal screen."""
    if specs.keys() != _GUIDES:
        raise ValueError("incomplete quick guide inventory")
    guides = {}
    for name, spec in specs.items():
        if (not isinstance(spec, dict) or spec.keys() != {"title", "lesson", "example"}
                or not all(isinstance(value, str) and value.strip() for value in spec.values())
                or spec["example"] not in entries or (name == "contracts" and spec["example"] != refusal)):
            raise ValueError(f"invalid quick guide for {name}")
        source = entries[spec["example"]].source
        text = "\n\n".join((spec["title"], spec["lesson"], spec["example"], source))
        lines = text.split("\n")
        if len(lines) > 22 or any(len(line) > 96 or not line.isprintable() for line in lines):
            raise ValueError(f"quick guide exceeds display limits for {name}")
        guides[name] = {**spec, "source": source}
    return guides


def _render(entries: Mapping[str, Entry], tasks: dict[str, str], links: Mapping[str, set[str]],
            guides: dict[str, dict[str, str]],
            refusal: dict[str, str], lock_digest: str, *, replay_rocq: bool) -> dict[str, bytes]:
    def link(key: str, label: str) -> str:
        return f'<a href="#{escape(key)}">{escape(label)}</a>'

    cards = []
    rows = []
    index: dict[str, list[str]] = {}
    for key, entry in sorted(entries.items()):
        module = entry.module
        index.setdefault(module, []).append(link(key, key.removeprefix(module + ".")))
        related = " · ".join(link(target, target) for target in sorted(links[key]))
        signature, block, body = entry.source.partition("\n{")
        if entry.kind == "union":
            signature, block = entry.source, ""
        signature = signature.removesuffix("\nproof")
        rows.append({
            "id": key, "module": module, "kind": entry.kind, "summary": entry.summary,
            "path": entry.path, "header": signature, **entry.search,
        })
        code = f"<pre><code>{escape(signature)}</code></pre>"
        if block:
            label = "Proof" if entry.kind in {"theorem", "lemma"} else "Implementation"
            code += f"<details><summary>{label}</summary><pre><code>{escape('{' + body)}</code></pre></details>"
        cards.append(
            f'<article id="{escape(key)}"><small>{escape(entry.kind)} · {escape(str(entry.search["package"]))}'
            f'@{escape(str(entry.search["revision"]))} · math-2 · rocq-gallina</small>'
            f'<h2>{link(key, key)}</h2><p>{escape(entry.summary)}</p>'
            f'<code>import {escape(module)};</code>{code}'
            + refusal.get(key, "")
            + (f"<p>Related declarations · {related}</p>" if related else "")
            + f'<a href="../{WORKSPACE}/{escape(entry.path)}">Open {escape(entry.path)}</a></article>'
        )
    template = Template(Path(__file__).with_name("offline_reference.html").read_text(encoding="utf-8"))
    data = canonical_bytes({
        "schema": 1, "lock_sha256": lock_digest, "kernel_replayed": replay_rocq, "declarations": rows,
        "guides": guides,
    }) + b"\n"
    engine = Path(__file__).with_name("offline_search.mjs").read_text(encoding="utf-8")
    engine = engine.replace("INDEX_SHA256", sha256_bytes(data))
    page = template.substitute(
        count=len(entries), digest=lock_digest,
        engine=engine, library=data.decode("ascii").replace("<", r"\u003c"),
        verdict="Rocq and rocqchk passed" if replay_rocq else "Diagnostic build · kernel replay skipped",
        tasks="".join(link(key, label) for label, key in tasks.items()),
        guides="\n".join(
            f'<details name="guide"><summary>{escape(item["title"])}</summary>'
            f'<p>{escape(item["lesson"])}</p>{link(item["example"], item["example"])}'
            f'<pre><code>{escape(item["source"])}</code></pre></details>'
            for item in guides.values()
        ),
        modules="".join(f'<section><h3>{escape(module)}</h3>{"".join(items)}</section>'
                        for module, items in index.items()),
        articles="\n".join(cards),
    ).encode()
    return {PAGE: page, INDEX: data, SEARCH: engine.encode()}


def _upgrade(root: Path, artifacts: Path, *, replay_rocq: bool) -> dict[str, bytes]:
    workspace = artifacts / WORKSPACE
    caller = parser.read_source(workspace / "roster/v1/Shifts.hf")
    report = package_evidence.compare_locked_packages(
        root, workspace, artifacts / MAP_LOCKS["v1"], workspace, artifacts / MAP_LOCKS["v2"],
        client_source=caller, client_module="Roster.Shifts", replay_rocq=replay_rocq, review_api=True,
    )
    files = release_upgrade.render(report, replay_rocq=replay_rocq)
    if report["baseline_root"] != ["finite-maps", "v1"] or report["candidate_root"] != ["finite-maps", "v2"]:
        raise ValueError("wrong finite-maps upgrade selection")
    replay = cast("dict[str, object]", report["client_replay"])
    if (replay["candidate_client_error"] or replay["baseline_client_error"]
            or report["trust_violations"] or replay["added_kernel_assumptions"]):
        raise ValueError("the roster upgrade must preserve the frozen caller without expanding trust")
    return {f"{UPGRADE}/{name}": data for name, data in files.items()}


def render(
    root: Path, artifacts: Path, *, replay_rocq: bool, releases: Mapping[str, ReleaseSignatures] | None = None,
) -> dict[str, bytes]:
    """Reconstruct a page only after checking the imports, examples and reviewed catalog."""
    workspace, lock = artifacts / WORKSPACE, artifacts / LOCK
    raw, closure, outputs = packages.checked_modules(root, workspace, lock, linked_proofs=True)
    starter = artifacts / STARTER_LOCK
    starter_bytes, _, name, revision = packages.read_lock(starter)
    if (name, revision) != ("settings", "v1"):
        raise ValueError("lookup exercise requires settings@v1")
    packages.recheck_locked_inputs(root, workspace, starter, starter_bytes)
    catalog_path = workspace / "guide/v1/catalog.toml"
    if closure.lock["root"] != ["guide", "v1"] or catalog_path.resolve() not in closure.files:
        raise ValueError("reference needs the locked guide@v1 catalog")
    data = catalog_path.read_bytes()
    guide = cast("dict[str, dict[str, object]]", closure.lock["packages"])["guide"]
    if sha256_bytes(data) != cast("dict[str, str]", guide["files"])["catalog.toml"]:
        raise ValueError("stale reference catalog")
    catalog = tomllib.loads(data.decode())
    entries = _entries(closure, outputs)
    links = _links(catalog, entries)
    spec = catalog["refusal"]
    refusal = _refusal(root, spec, entries, closure, outputs)
    if any(solver_ledger.ledger(output.gallina) for output in outputs.values()):
        raise ValueError("reference package has unproved obligations")
    if replay_rocq:
        errors, _ = assurance_presets._replay_outputs_in_rocq(outputs, use_cache=False)
        if errors:
            raise ValueError("reference kernel replay failed: " + "; ".join(errors))
    guides = _guides(catalog["guides"], entries, spec["example"])
    reference = _render(entries, catalog["tasks"], links, guides, {spec["example"]: refusal},
                        sha256_bytes(raw), replay_rocq=replay_rocq)
    packages.recheck_locked_inputs(root, workspace, lock, raw)
    inventory = {LOCK: package_evidence.public_signatures(raw, closure, outputs)}
    for path, release in (releases or {}).items():
        packages.recheck_locked_inputs(root, artifacts / release.workspace, artifacts / path, release.raw_lock)
        inventory[path] = release.signatures
    return {
        **reference, SIGNATURES: canonical_bytes({"schema": 1, "locks": inventory}) + b"\n",
        **_upgrade(root, artifacts, replay_rocq=replay_rocq),
    }


def publish(
    root: Path, artifacts: Path, *, replay_rocq: bool, releases: Mapping[str, ReleaseSignatures] | None = None,
) -> None:
    if any((artifacts / rel).resolve() != artifacts.resolve() / rel for rel in FILES):
        raise ValueError("reference destination follows a filesystem alias")
    (artifacts / UPGRADE).mkdir(parents=True, exist_ok=True)
    packages.lock_package(root, artifacts / WORKSPACE, "guide", "v1", artifacts / LOCK)
    packages.lock_package(root, artifacts / WORKSPACE, "settings", "v1", artifacts / STARTER_LOCK)
    for revision, rel in MAP_LOCKS.items():
        packages.lock_package(root, artifacts / WORKSPACE, "finite-maps", revision, artifacts / rel)
    for path, data in render(root, artifacts, replay_rocq=replay_rocq, releases=releases).items():
        with atomic_path(artifacts / path) as pending:
            pending.write_bytes(data)


def build(root: Path, destination: Path, *, replay_rocq: bool) -> dict[str, object]:
    """Publish just the checked reference, its example closures and the lookup lesson."""
    target = destination.absolute()

    def check_target() -> None:
        if target.exists() or target.is_symlink() or target.resolve() != target:
            raise ValueError("reference output requires a new directory and an unaliased path")

    check_target()
    inputs = {root / "examples" / name for name in ("lookup.md", "lookup.c", "lookup.cases.toml")}
    for package, revision in (("guide", "v1"), ("roster", "v1"), ("finite-maps", "v2")):
        inputs.update(packages.resolve(root / WORKSPACE, package, revision, {}).files)
    tracked = corpus.read_index(root).indexed
    sources = {}
    for path in sorted(inputs):
        name = path.relative_to(root).as_posix()
        if name not in tracked or path.resolve() != path:
            raise ValueError(f"reference needs an unaliased, tracked example: {name}")
        sources[name] = read_source(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=target.parent) as directory:
        staging = Path(directory) / "library"
        for name, source in sources.items():
            copied = staging / name
            copied.parent.mkdir(parents=True, exist_ok=True)
            copied.write_bytes(source.data)
        publish(root, staging, replay_rocq=replay_rocq)
        for source in sources.values():
            ensure_unchanged(source)
        check_target()
        staging.rename(target)
    return {
        "status": "published", "kernel_replayed": replay_rocq,
        "endpoint": "source-verified" if replay_rocq else "diagnostic-only",
        "page": str(destination / PAGE), "search": str(destination / SEARCH),
    }
