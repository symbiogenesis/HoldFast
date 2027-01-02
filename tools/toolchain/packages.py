# SPDX-License-Identifier: Apache-2.0
"""Resolve and build the declared, offline mathematical package closure."""

import json
import re
import shlex
import sys
import tomllib
from collections.abc import Callable, Mapping, Sequence
from contextlib import nullcontext
from dataclasses import dataclass, field
from pathlib import Path
from typing import cast

from toolchain import borrow_origins, mathematical, mathematical_authoring, parser, rocq_cache
from toolchain.ast import MAX_SOURCE_BYTES
from toolchain.atomic import atomic_path
from toolchain.authoring import OPT_IN_MATHEMATICAL_LINTS, Finding
from toolchain.content_mapping import MappedModule, map_input
from toolchain.elaborate import FRONTEND_SOURCES, ProviderReplay, _Elaborator, elaborate_package
from toolchain.elaborate_types import (
    PROOF_PRELUDE,
    CheckedElaboration,
    GallinaOrigin,
    Node,
    PackagePolicy,
    PackageScope,
)
from toolchain.graded_source import SUPPORT_FILES
from toolchain.hashing import file_sha256, file_sha256_many
from toolchain.hashing import sha256_bytes as _sha
from toolchain.jsonutil import unique_object
from toolchain.package_navigation import Navigation

type Object = dict[str, object]
type SyntaxCache = dict[str, tuple[parser.Build, bytes, Mapping[str, object]]]

MANIFEST = "holdfast-package.toml"
WORKSPACE_MANIFEST = "holdfast-workspace.toml"
NAME = re.compile(r"[a-z][a-z0-9-]{0,63}")
REVISION = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,63}")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
FILE_PART = re.compile(r"[A-Za-z0-9_-][A-Za-z0-9_.-]*")
MAX_PACKAGES = 64
MAX_FILES = 256
MAX_MAPPINGS = 32
MAX_INPUT_BYTES = 1024 * 1024
MAX_CLOSURE_BYTES = 16 * MAX_INPUT_BYTES
MAX_GENERATED_BYTES = 32 * MAX_INPUT_BYTES

PRODUCER_INPUTS = (
    *(f"toolchain/{name}" for name in FRONTEND_SOURCES),
    *(f"rocq/{name}" for name in SUPPORT_FILES),
    "run.py", "pyproject.toml", "uv.lock", "opam/rocq.lock", "opam/menhir.lock", "toolchain/atomic.py",
    "toolchain/cli/__init__.py", "toolchain/cli/holdfast_parser.py", "toolchain/packages.py", "toolchain/commands.py", "toolchain/pyversion.py",
    "toolchain/toolenv.py", "toolchain/corpus.py", "toolchain/env.py", "toolchain/proofenv.py",
    "toolchain/mathematical.py", "toolchain/mathematical_authoring.py", "toolchain/content_mapping.py",
    "toolchain/freehold_inputs.py",
)


def _encode(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("ascii")


def _token(raw: object, pattern: re.Pattern[str], what: str) -> str:
    if not isinstance(raw, str) or not pattern.fullmatch(raw):
        raise ValueError(f"invalid package {what}: {raw!r}")
    return raw


def _object(raw: object, what: str) -> Object:
    if not isinstance(raw, dict):
        raise TypeError(f"expected {what} table")
    return cast("Object", raw)


def _read(path: Path, limit: int) -> bytes:
    if not path.is_file():
        raise ValueError(f"incomplete build: missing file {path}")
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"package file exceeds {limit} bytes: {path}")
    return data


def _path(base: Path, name: object) -> Path:
    if not isinstance(name, str) or not all(FILE_PART.fullmatch(part) for part in name.split("/")):
        raise ValueError(f"invalid package-relative path: {name!r}")
    location = base / name
    if location.resolve() != location:
        raise ValueError(f"package path follows a filesystem alias: {name}")
    return location


def workspace_roots(workspace: Path, manifest: bytes) -> tuple[Path, ...]:
    """Read the explicit roots for a [package workspace](../../docs/tooling/elaboration-prototype.md#locked-mathematical-packages)."""
    if len(manifest) > MAX_SOURCE_BYTES:
        raise ValueError("workspace manifest exceeds the byte limit")
    doc = tomllib.loads(manifest.decode("utf-8"))
    roots = doc.get("roots")
    if doc.keys() != {"roots"} or not isinstance(roots, list) or not 1 <= len(roots) <= MAX_PACKAGES:
        raise ValueError(f"workspace requires a list of 1 to {MAX_PACKAGES} roots")
    base = workspace.resolve(strict=True)
    paths = tuple(_path(base, root) for root in roots)
    if len(set(paths)) != len(paths):
        raise ValueError("duplicate package workspace root")
    for path in paths:
        if not path.is_dir():
            raise ValueError(f"incomplete build: missing workspace directory {path}")
    return paths


def package_path(lock: Mapping[str, object], name: str) -> str:
    """Return a checked package's workspace-relative POSIX path for portable references."""
    row = _object(_object(lock["packages"], "packages")[name], "package")
    suffix = name if row.get("direct") else f"{name}/{row['revision']}"
    if "workspace" not in lock:
        return suffix
    workspace = _object(lock["workspace"], "workspace")
    locations = _object(workspace["locations"], "package locations")
    return f"{locations[name]}/{suffix}"


def package_directory(workspace: Path, lock: Mapping[str, object], name: str) -> Path:
    return _path(workspace.resolve(strict=True), package_path(lock, name))


def manifest_location(path: Path, manifest: Mapping[str, object]) -> tuple[Path, str, str]:
    """Identify the root, name and revision of a direct or revision-specific manifest."""
    name = _token(manifest.get("name"), NAME, "name")
    revision = _token(manifest.get("revision"), REVISION, "revision")
    directory = path.parent
    if directory.name == name:
        return directory.parent, name, revision
    if directory.parent.name == name and directory.name == revision:
        return directory.parent.parent, name, revision
    raise ValueError(f"{path} must be under its declared package name and optional revision")


def package_selections(workspace: Path) -> list[tuple[str, str]]:
    """Enumerate direct and revision-specific packages in the workspace's declared roots."""
    workspace = workspace.resolve(strict=True)
    config = _path(workspace, WORKSPACE_MANIFEST)
    roots = (workspace,)
    if config.exists(follow_symlinks=False):
        roots = workspace_roots(workspace, _read(config, MAX_SOURCE_BYTES))
    selections: set[tuple[str, str]] = set()
    for root in roots:
        for pattern in (f"*/{MANIFEST}", f"*/*/{MANIFEST}"):
            for path in root.glob(pattern):
                raw = _read(_path(root, path.relative_to(root).as_posix()), MAX_SOURCE_BYTES)
                folder, name, revision = manifest_location(path, tomllib.loads(raw.decode("utf-8")))
                if folder != root or (name, revision) in selections:
                    raise ValueError(f"invalid or duplicate package location for {name}@{revision}: {path}")
                selections.add((name, revision))
    if len(roots) > 1:
        for name in sorted({name for name, _ in selections}):
            _package_root(roots, name)
    return sorted(selections)


def _package_base(root: Path, name: str, revision: str, pinned: Object | None) -> Path:
    """Bind the selected layout without reading other revisions during a locked build."""
    directory = _path(root, name)
    nested = _path(directory, revision)
    use_direct = not _path(nested, MANIFEST).exists(follow_symlinks=False)
    if pinned is not None and use_direct != pinned.get("direct", False):
        raise ValueError(f"stale package lock: location for {name} changed")
    if pinned is None and not use_direct:
        direct = _path(directory, MANIFEST)
        if direct.is_file() and tomllib.loads(_read(direct, MAX_SOURCE_BYTES).decode("utf-8")).get("revision") == revision:
            raise ValueError(f"ambiguous package {name}@{revision} in two directories")
    return directory if use_direct else nested


def _package_root(roots: tuple[Path, ...], name: str) -> Path:
    matches = [root for root in roots if _path(root, name).is_dir()]
    if not matches:
        raise ValueError(f"incomplete build: missing package {name} in declared roots")
    if len(matches) != 1:
        raise ValueError(f"ambiguous package {name} in multiple workspace roots")
    return matches[0]


def _producer(root: Path, compiled: parser.Build) -> Object:
    tools = root / "tools"
    paths = [tools / name for name in PRODUCER_INPUTS]
    python_exe = Path(sys.executable)
    digests = file_sha256_many([*paths, python_exe, compiled.executable])
    sources = {name: digests[path] for name, path in zip(PRODUCER_INPUTS, paths, strict=True)}
    return {"python": sys.version, "python_sha256": digests[python_exe],
            "frontend_sha256": _sha(_encode(sources)), "parser_inputs": compiled.receipt["inputs"],
            "parser_toolchain": compiled.receipt["toolchain"], "parser_sha256": digests[compiled.executable],
            "parser_runtime_sha256": parser.runtime_digest(compiled)}


def _recheck_parser(root: Path, compiled: parser.Build) -> None:
    outputs = _object(compiled.receipt["generated_sha256"], "parser outputs")
    if (parser._inputs(root) != compiled.receipt["inputs"] or parser._cached_toolchain(root) != compiled.receipt["toolchain"]
            or file_sha256(compiled.executable) != outputs["holdfast-parser"]):
        raise ValueError("stale package inputs: parser sources, tools or generated executable changed")


@dataclass
class Closure:
    lock: Object
    sources: dict[str, bytes]
    scopes: dict[str, PackageScope]
    files: set[Path]
    mappings: dict[str, MappedModule] = field(default_factory=dict)


def module_names(entry: Mapping[str, object]) -> set[str]:
    return _object(entry["modules"], "modules").keys() | _object(entry.get("mappings", {}), "mappings").keys()


@dataclass
class Inspection:
    """Collect views from the ordinary checked package build."""

    module: str | None
    asts: dict[str, Node] = field(default_factory=dict)
    layouts: dict[str, Sequence[Sequence[int]]] = field(default_factory=dict)
    origins: dict[str, list[GallinaOrigin]] = field(default_factory=dict)
    contexts: dict[str, _Elaborator] = field(default_factory=dict)


def _parse_policy(raw: object, path: Path) -> tuple[Object, PackagePolicy]:
    table = _object(raw, "policy")
    allowed = {"forbid_calls", "forbid_effects", "require_explicit_effects"}
    if unknown := set(table) - allowed:
        raise ValueError(f"unsupported policy key(s) {sorted(unknown)} in {path}")
    forbid_calls: list[str] = []
    if "forbid_calls" in table:
        raw_calls = table["forbid_calls"]
        if not isinstance(raw_calls, list):
            raise TypeError(f"expected policy.forbid_calls list in {path}")
        for item in raw_calls:
            spec = _token(item, MODULE, "policy forbid_calls entry")
            if "." not in spec:
                raise ValueError(f"policy forbid_calls entry must be module-qualified: {spec!r}")
            forbid_calls.append(spec)
    forbid_effects: list[str] = []
    if "forbid_effects" in table:
        raw_effects = table["forbid_effects"]
        if not isinstance(raw_effects, list):
            raise TypeError(f"expected policy.forbid_effects list in {path}")
        for item in raw_effects:
            spec = _token(item, MODULE, "policy forbid_effects entry")
            if "." not in spec:
                raise ValueError(f"policy forbid_effects entry must be module-qualified: {spec!r}")
            forbid_effects.append(spec)
    require_explicit = False
    if "require_explicit_effects" in table:
        raw_req = table["require_explicit_effects"]
        if type(raw_req) is not bool:
            raise TypeError(f"expected boolean policy.require_explicit_effects in {path}")
        require_explicit = raw_req
    sorted_calls = sorted(set(forbid_calls))
    sorted_effects = sorted(set(forbid_effects))
    normalized: Object = {
        "forbid_calls": sorted_calls,
        "forbid_effects": sorted_effects,
        "require_explicit_effects": require_explicit,
    }
    return normalized, PackagePolicy(
        forbid_calls=tuple(sorted_calls),
        forbid_effects=tuple(sorted_effects),
        require_explicit_effects=require_explicit,
    )


def resolve(workspace: Path, root_name: str, root_revision: str, producer: Object, *, locked: Object | None = None) -> Closure:
    workspace = workspace.resolve(strict=True)
    packages: dict[str, Object] = {}
    selected: dict[str, tuple[str, str]] = {}
    active: list[str] = []
    sources: dict[str, bytes] = {}
    mappings: dict[str, MappedModule] = {}
    scopes: dict[str, PackageScope] = {}
    files: set[Path] = set()
    total_bytes = 0
    pinned = _object(locked.get("packages"), "locked packages") if locked is not None else {}
    if locked is not None and _encode(locked.get("producer")) != _encode(producer):
        raise ValueError("stale package lock: compiler or parser changed")

    roots: tuple[Path, ...] = ()
    locations: dict[str, str] = {}
    pinned_locations: Object | None = None
    config = _path(workspace, WORKSPACE_MANIFEST)
    config_digest = None
    configured = config.exists(follow_symlinks=False)
    if locked is not None and configured != ("workspace" in locked):
        raise ValueError("stale package lock: workspace manifest added or removed")
    if configured:
        raw_config = _read(config, MAX_SOURCE_BYTES)
        config_digest = _sha(raw_config)
        if locked is not None:
            layout = _object(locked["workspace"], "workspace")
            if layout.get("manifest_sha256") != config_digest:
                raise ValueError("stale package lock: workspace manifest changed")
            pinned_locations = _object(layout.get("locations"), "package locations")
        roots = workspace_roots(workspace, raw_config)
        files.add(config)
        total_bytes += len(raw_config)

    def visit(name: str, revision: str, required_by: str) -> None:
        nonlocal total_bytes
        _token(name, NAME, "name")
        _token(revision, REVISION, "revision")
        previous = selected.get(name)
        if previous is not None and revision != previous[0]:
            raise ValueError(f"incompatible revisions for {name}: {previous[1]} requires {previous[0]}, {required_by} requires {revision}")
        if name in active:
            raise ValueError("package cycle: " + " -> ".join([*active[active.index(name):], name]))
        if name in packages:
            return
        selected[name] = (revision, required_by)
        if len(selected) > MAX_PACKAGES:
            raise ValueError("package closure exceeds the package limit")
        directory = workspace
        if roots:
            directory = _package_root(roots, name)
            locations[name] = directory.relative_to(workspace).as_posix()
            if pinned_locations is not None and pinned_locations.get(name) != locations[name]:
                raise ValueError(f"stale package lock: location for {name} changed")
        row = _object(pinned.get(name), f"locked package {name}") if locked is not None else {}
        base = _package_base(directory, name, revision, row if locked is not None else None)
        path = _path(base, MANIFEST)
        raw = _read(path, MAX_SOURCE_BYTES)
        manifest_digest = _sha(raw)
        if locked is not None and row.get("manifest_sha256") != manifest_digest:
            raise ValueError(f"stale package lock: manifest for {name}@{revision} changed")
        files.add(path)
        manifest = tomllib.loads(raw.decode("utf-8"))
        if (set(manifest) - {"policy", "mappings"} != {"name", "revision", "edition", "target", "modules", "dependencies", "inputs"}
                or (manifest["name"], manifest["revision"]) != (name, revision)
                or manifest["edition"] != "math-2" or manifest["target"] != "rocq-gallina"):
            raise ValueError(f"unsupported manifest identity, fields, edition or target in {path}")
        parsed_policy: tuple[Object, PackagePolicy] | None = (
            _parse_policy(manifest["policy"], path) if "policy" in manifest else None
        )
        dependencies = {key: _token(val, REVISION, "dependency revision")
                        for key, val in _object(manifest["dependencies"], "dependencies").items()}
        active.append(name)
        for dep, dep_revision in sorted(dependencies.items()):
            visit(dep, dep_revision, f"{name}@{revision}")
        active.pop()
        declared = _object(manifest["modules"], "modules")
        requests = _object(manifest.get("mappings", {}), "mappings")
        if not (declared or requests) or not isinstance(manifest["inputs"], list):
            raise ValueError(f"package {name} needs declared modules and an input list")
        if len(mappings) + len(requests) > MAX_MAPPINGS:
            raise ValueError("package closure exceeds the mapping limit")
        if declared.keys() & requests.keys():
            raise ValueError(f"duplicate mapped module in {name}")
        paths: dict[str, str | None] = {}
        for module in sorted(declared.keys() | requests.keys()):
            _token(module, MODULE, "module name")
            if module == "HoldFast.Numerics" or module in sources:
                raise ValueError(f"duplicate or built-in module path {module}")
        for module, rel in sorted(declared.items()):
            if not isinstance(rel, str) or not rel.endswith(".hf") or rel in paths:
                raise ValueError(f"invalid or duplicate module path in {name}: {rel!r}")
            paths[rel] = module
        for item in manifest["inputs"]:
            if not isinstance(item, str) or item in paths or item == MANIFEST:
                raise ValueError(f"invalid or duplicate build input in {name}")
            paths[item] = None
        selected_inputs: dict[str, tuple[str, str]] = {}
        for module, request in sorted(requests.items()):
            spec = _object(request, "mapping")
            rel = spec.get("input")
            if (spec.keys() != {"input", "decoder"} or not isinstance(rel, str)
                    or not rel.endswith(".json") or rel not in paths or rel in selected_inputs):
                raise ValueError(f"{module}: mapping requires a distinct declared JSON input and decoder")
            selected_inputs[rel] = module, _token(spec["decoder"], NAME, "decoder")
        digests = {}
        receipts: Object = {}
        for rel, declared_module in sorted(paths.items()):
            input_path = _path(base, rel)
            if len(files) >= MAX_FILES:
                raise ValueError("package closure exceeds the file limit")
            files.add(input_path)
            bounded = declared_module is not None or rel in selected_inputs
            body = _read(input_path, MAX_SOURCE_BYTES if bounded else MAX_INPUT_BYTES)
            total_bytes += len(body)
            if total_bytes > MAX_CLOSURE_BYTES:
                raise ValueError("package closure exceeds the input byte budget")
            digests[rel] = _sha(body)
            if declared_module is not None:
                sources[declared_module] = body
            elif rel in selected_inputs:
                module, decoder = selected_inputs[rel]
                if locked is not None and _object(row.get("files"), "locked files").get(rel) != digests[rel]:
                    raise ValueError(f"stale package lock: mapped input {name}@{revision}/{rel} changed")
                mapped = map_input(module, decoder, input_path, body)
                mappings[module] = mapped
                sources[module] = mapped.source
                receipts[module] = {"input": rel, "decoder": decoder, "source_sha256": _sha(mapped.source),
                                    "origins": {key: list(span) for key, span in mapped.origins.items()}}
        entry: Object = {"revision": revision, "manifest_sha256": manifest_digest, "files": digests,
                         "dependencies": dependencies, "modules": declared, "edition": manifest["edition"], "target": "rocq-gallina"}
        if parsed_policy is not None:
            entry["policy"] = parsed_policy[0]
        if receipts:
            entry["mappings"] = receipts
        instance = _sha(_encode([name, entry, {dep: packages[dep]["instance"] for dep in dependencies}]))
        entry["instance"] = instance
        # Moving identical inputs changes the lock but preserves nominal type identity.
        if base.parent == directory:
            entry["direct"] = True
        if locked is not None and _encode(row) != _encode(entry):
            raise ValueError(f"stale package lock: inputs for {name}@{revision} changed")
        packages[name] = entry
        owned = module_names(entry)
        visible = owned.copy()
        for dep in dependencies:
            visible.update(module_names(packages[dep]))
        package_policy = parsed_policy[1] if parsed_policy is not None else None
        for module in sorted(owned):
            scopes[module] = PackageScope(instance, frozenset(visible), manifest["edition"], package_policy)

    visit(root_name, root_revision, "workspace root")
    lock: Object = {"schema": 1, "root": [root_name, root_revision], "packages": packages, "producer": producer}
    if config_digest is not None:
        lock["workspace"] = {"manifest_sha256": config_digest, "locations": locations}
    if locked is not None and _encode(locked) != _encode(lock):
        raise ValueError("stale or malformed package lock inventory")
    if len(_encode(lock)) + 1 > MAX_INPUT_BYTES:
        raise ValueError("package lock exceeds the byte limit")
    return Closure(lock, sources, scopes, files, mappings)


def _publish(destination: Path, value: Object, protected: set[Path]) -> None:
    if destination.resolve() in protected or (destination.exists() and any(destination.samefile(path) for path in protected)):
        raise ValueError("package output aliases a build input")
    with atomic_path(destination) as pending:
        pending.write_bytes(_encode(value) + b"\n")


def lock_package(root: Path, workspace: Path, name: str, revision: str, destination: Path) -> Object:
    with parser.cached_build(root) as compiled:
        closure = resolve(workspace, name, revision, _producer(root, compiled))
        _recheck_parser(root, compiled)
        resolve(workspace, name, revision, _producer(root, compiled), locked=closure.lock)
    _publish(destination, closure.lock, closure.files)
    return {"status": "locked", "lock_sha256": _sha(_encode(closure.lock) + b"\n"),
            "packages": list(_object(closure.lock["packages"], "packages"))}


def read_lock(lock_path: Path) -> tuple[bytes, Object, str, str]:
    raw = _read(lock_path, MAX_INPUT_BYTES)
    lock = _object(json.loads(raw, object_pairs_hook=unique_object), "lock")
    selection = lock.get("root")
    if not isinstance(selection, list) or len(selection) != 2:
        raise ValueError("invalid locked package root")
    name, revision = _token(selection[0], NAME, "name"), _token(selection[1], REVISION, "revision")
    return raw, lock, name, revision


def recheck_locked_inputs(
    root: Path, workspace: Path, lock_path: Path, expected_lock: bytes, *, compiled: parser.Build | None = None,
) -> set[Path]:
    raw, lock, name, revision = read_lock(lock_path)
    if raw != expected_lock:
        raise ValueError("package lock changed during the build")
    with (parser.cached_build(root) if compiled is None else nullcontext(compiled)) as active_parser:
        _recheck_parser(root, active_parser)
        closure = resolve(workspace, name, revision, _producer(root, active_parser), locked=lock)
    if raw != _read(lock_path, MAX_INPUT_BYTES):
        raise ValueError("package lock changed during the build")
    return closure.files


def _authoring_paths(workspace: Path, lock: Object, name: str) -> dict[str, Path]:
    row = _object(_object(lock["packages"], "packages")[name], "root package")
    base = package_directory(workspace, lock, name)
    return {module: _path(base, rel) for module, rel in _object(row["modules"], "root modules").items()}


def _check_authoring(compiled: parser.Build, path: Path, source: bytes, document: mathematical_authoring.Document,
                     checked: CheckedElaboration) -> tuple[Finding, ...]:
    candidate, _ = mathematical_authoring.format_document(compiled, document)
    if candidate != source:
        repair = shlex.join(["python3", "tools/run.py", "holdfast-parser", "fmt", str(path), "--syntax-only"])
        raise ValueError(f"{path}: source differs from canonical mathematical layout; run {repair}")
    checked_findings, _ = mathematical.inspect_checked(source, document.ast, checked)
    return tuple(finding for finding in mathematical_authoring.lint_document(source, document, checked_findings)
                 if finding.code not in OPT_IN_MATHEMATICAL_LINTS)


def _elaborate_sources(
    active_parser: parser.Build, closure: Closure, navigation: Navigation | None, syntax_cache: SyntaxCache | None,
    *, authoring_paths: dict[str, Path] | None = None, linked_proofs: bool = False,
    parsed_modules: Mapping[str, Mapping[str, object]] | None = None,
    observe_borrow_origins: bool = False, inspection: Inspection | None = None, providers: ProviderReplay | None = None,
) -> tuple[dict[str, CheckedElaboration], dict[str, mathematical_authoring.Document]]:
    """Check in-memory sources. The caller validates the lock before publishing any result."""
    modules = []
    documents = {}
    for module, source in closure.sources.items():
        collect_layout = inspection is not None and module in inspection.origins
        cached = syntax_cache.get(module) if syntax_cache is not None else None
        if authoring_paths is not None and module in authoring_paths:
            documents[module] = document = mathematical_authoring.Document.read(active_parser, source)
            parsed = document.parsed
            if collect_layout:
                inspection.layouts[module] = [
                    (token.start, token.start + len(token.spelling)) for token in document.layout_tokens
                ]
        elif collect_layout:
            parsed = parser.parse_source(active_parser, source, layout=True)
            inspection.layouts[module] = cast("Sequence[Sequence[int]]", parsed.pop("layout"))
        elif parsed_modules is not None and module in parsed_modules:
            parsed = dict(parsed_modules[module])
        elif cached is not None and cached[0] is active_parser and cached[1] == source:
            parsed = dict(cached[2])
        else:
            parsed = parser.parse_source(active_parser, source, surface=True)
        ast = _object(parsed["ast"], "parsed source")
        if _object(ast["name"], "module name").get("text") != module:
            raise ValueError(f"manifest module {module} differs from the source declaration")
        if syntax_cache is not None and parsed_modules is None:
            # Retain one parse per module. [Elaboration](elaborate.py#_prepare_module) detaches its own tree.
            syntax_cache[module] = active_parser, source, parsed
        if inspection is not None:
            inspection.asts[module] = ast
        modules.append((source, parsed))
    outputs = elaborate_package(modules, scopes=closure.scopes, require_word_proofs=True,
                                linked_proofs=linked_proofs,
                                output_limit=MAX_GENERATED_BYTES, navigation=navigation,
                                observe_borrow_origins=observe_borrow_origins,
                                inspection_origins=inspection.origins if inspection is not None else None,
                                inspection_contexts=inspection.contexts if inspection is not None else None,
                                _providers=providers)
    return outputs, documents


def checked_modules(
    root: Path,
    workspace: Path,
    lock_path: Path,
    *,
    navigation: Navigation | None = None,
    build_findings: dict[Path, tuple[Finding, ...]] | None = None,
    closure: Closure | None = None,
    linked_proofs: bool = False,
    parsed_modules: Mapping[str, Mapping[str, object]] | None = None,
    syntax_cache: SyntaxCache | None = None,
    observe_borrow_origins: bool = False,
    compiled: parser.Build | None = None,
    inspection: Inspection | None = None,
) -> tuple[bytes, Closure, dict[str, CheckedElaboration]]:
    raw, lock, name, revision = read_lock(lock_path)
    with (parser.cached_build(root) if compiled is None else nullcontext(compiled)) as active_parser:
        if closure is None:
            closure = resolve(workspace, name, revision, _producer(root, active_parser), locked=lock)
        authoring_paths = _authoring_paths(workspace, closure.lock, name) if build_findings is not None else {}
        if inspection is not None:
            if inspection.module is None:
                root_package = _object(_object(closure.lock["packages"], "packages")[name], "root package")
                for module in module_names(root_package):
                    inspection.origins[module] = []
            elif inspection.module in closure.sources:
                inspection.origins[inspection.module] = []
            else:
                raise ValueError(f"unknown module {inspection.module!r} in locked package closure")
        outputs, documents = _elaborate_sources(
            active_parser, closure, navigation, syntax_cache, authoring_paths=authoring_paths,
            linked_proofs=linked_proofs, parsed_modules=parsed_modules, observe_borrow_origins=observe_borrow_origins,
            inspection=inspection,
        )
        findings = {
            path: _check_authoring(active_parser, path, closure.sources[module], documents[module], outputs[module])
            for module, path in authoring_paths.items()
        }
        closure.files.update(recheck_locked_inputs(root, workspace, lock_path, raw, compiled=active_parser))
        if build_findings is not None:
            build_findings.update(findings)
    return raw, closure, outputs


def proof_sources(outputs: Mapping[str, CheckedElaboration]) -> dict[str, str]:
    """Return the exact source files for the linked Gallina closure in build order."""
    sources = {f"{PROOF_PRELUDE}.v": rocq_cache.prelude_source().decode("utf-8")}
    for output in outputs.values():
        unit = output.proof_unit
        if unit is None:
            raise ValueError(f"module '{output.module}' has no linked proof unit")
        path = f"{unit.name}.v"
        if path in sources:
            raise ValueError(f"module '{output.module}' has a conflicting proof unit")
        sources[path] = output.gallina
    return sources


def publish_gallina_bundle(
    destination: Path, binding: str, outputs: Mapping[str, CheckedElaboration],
    protected: set[Path], *, release_receipt: Object | None = None,
) -> None:
    bundle: Object = {
        "schema": 1, "lock_sha256": binding,
        "modules": {module: result.gallina for module, result in outputs.items()},
    }
    if release_receipt is not None:
        bundle["release_effects"] = release_receipt
    _publish(destination, bundle, protected)


def build_package(root: Path, workspace: Path, lock_path: Path, destination: Path | None, *,
                  report_lints: Callable[[Path, tuple[Finding, ...]], None] | None = None,
                  observe_borrow_origins: bool = False, linked_proofs: bool = False) -> Object:
    findings: dict[Path, tuple[Finding, ...]] = {}
    raw, closure, outputs = checked_modules(
        root, workspace, lock_path, build_findings=findings, observe_borrow_origins=observe_borrow_origins,
        linked_proofs=linked_proofs,
    )
    binding = _sha(raw)
    modules: dict[str, Object] = {}
    for module, output in outputs.items():
        info: Object = {
            "instance": closure.scopes[module].instance,
            "source_sha256": output.source_sha256,
            "gallina_sha256": _sha(output.gallina.encode()),
        }
        if output.proof_unit is not None:
            info["file"] = f"{output.proof_unit.name}.v"
            info["dependencies"] = list(output.proof_unit.dependencies)
        if observe_borrow_origins:
            info["borrow_origins"] = borrow_origins.report(output.borrow_origins)
        modules[module] = info
    if destination is not None:
        protected = closure.files | {lock_path.resolve()}
        if linked_proofs:
            files = proof_sources(outputs)
            _publish(destination, {
                "schema": 2, "lock_sha256": binding, "file_order": list(files), "files": files, "modules": modules,
                "prelude_sha256": _sha(files[f"{PROOF_PRELUDE}.v"].encode("utf-8")),
            }, protected)
        else:
            publish_gallina_bundle(destination, binding, outputs, protected)
    if report_lints is not None:
        for path, warnings in findings.items():
            report_lints(path, warnings)
    return {"status": "elaborated", "lock_sha256": binding, "build_order": list(outputs), "modules": modules}
