# SPDX-License-Identifier: Apache-2.0
"""Bounded LSP navigation through the checked mathematical package resolver."""

import sys
from collections.abc import Callable, Mapping, Sequence, Set
from dataclasses import dataclass
from os.path import normpath
from pathlib import Path
from types import MappingProxyType
from typing import cast

from toolchain._isolated_worker import IsolatedBatchWorker, write_batch_reply
from toolchain.ast import HoldFastError
from toolchain.lsp_services import InspectionError, Position
from toolchain.package_navigation import (
    Declaration,
    Navigation,
    Site,
    has_complete_reference_coverage,
)
from toolchain.protocol_json import MAX_BODY_BYTES, decode_message, encode_body
from toolchain.source import SourceSnapshot

type Result = dict[str, object] | list[dict[str, object]] | None
type Lookup = Callable[
    [SourceSnapshot, Position, Mapping[str, SourceSnapshot], Set[str], bool | None], Result,
]
type Symbols = Callable[[str, Mapping[str, SourceSnapshot], Set[str]], Result]

SYMBOL_METHOD = "workspace/symbol"
_WORKER = IsolatedBatchWorker()
_TIMEOUT_SECONDS = 15
_MAX_REFERENCE_LOCATIONS = 256
_MAX_SYMBOL_LOCATIONS = 256
_SYMBOL_KINDS = {"function": 12, "definition": 12, "theorem": 14, "lemma": 14, "constant": 14}


def _local_path(uri: str) -> Path | None:
    if not uri.startswith("file://"):
        return None
    try:
        return Path(normpath(Path.from_uri(uri)))
    except ValueError:
        return None


def lookup(workspace: Path, lock: Path, snapshot: SourceSnapshot, position: Position,
           documents: Mapping[str, SourceSnapshot], desynchronized: Set[str],
           include_declaration: bool | None) -> Result:
    path = _local_path(snapshot.uri)
    if path is None or workspace not in path.parents:
        return None
    request = {"uri": snapshot.uri, "offset": snapshot.position_byte_offset(*position),
               "include_declaration": include_declaration}
    return _request(workspace, lock, request, documents, desynchronized)


def symbols(workspace: Path, lock: Path, query: str, documents: Mapping[str, SourceSnapshot],
            desynchronized: Set[str]) -> Result:
    return _request(workspace, lock, {"query": query}, documents, desynchronized)


def _request(workspace: Path, lock: Path, payload: Mapping[str, object], documents: Mapping[str, SourceSnapshot],
             desynchronized: Set[str]) -> Result:
    overlays = {
        uri: None if uri in desynchronized else document.source_sha256
        for uri, document in documents.items()
    }
    request = encode_body({**payload, "overlays": overlays})
    tools = Path(__file__).resolve().parents[1]
    script = (f"import sys; sys.path.insert(0, {str(tools)!r}); "
              "from toolchain.lsp_workspace import serve_batch; serve_batch()")
    args = [sys.executable, "-I", "-c", script, str(workspace), str(lock)]
    try:
        response = _WORKER.run(
            command=args, key=tuple(args), header=request + b"\n", payload=b"",
            timeout_seconds=_TIMEOUT_SECONDS, max_body_bytes=MAX_BODY_BYTES,
            error_message="Locked package navigation unavailable",
        )
        return cast("Result", decode_message(response)["result"])
    except ValueError as error:
        raise InspectionError("Locked package navigation unavailable") from error


@dataclass(frozen=True)
class _NavigationSnapshot:
    """Only the checked facts needed to answer queries for one locked closure."""

    lock_bytes: bytes
    paths: Mapping[str, Path]
    sources: Mapping[str, bytes]
    source_sha256: Mapping[str, str]
    declarations: Mapping[Site, Declaration]
    references: frozenset[tuple[Site, Site]]
    complete_references: bool


def _build_snapshot(root: Path, workspace: Path, lock: Path) -> _NavigationSnapshot:
    from toolchain import packages

    nav = Navigation()
    lock_bytes, closure, outputs = packages.checked_modules(root, workspace, lock, navigation=nav)
    paths = {}
    for name, raw in packages._object(closure.lock["packages"], "packages").items():
        package = packages._object(raw, "package")
        for module, filename in packages._object(package["modules"], "modules").items():
            paths[module] = workspace / name / str(package["revision"]) / str(filename)
    complete = all(has_complete_reference_coverage(module, output, nav, qualified_imports=True)
                   for module, output in outputs.items())
    return _NavigationSnapshot(lock_bytes, MappingProxyType(paths), MappingProxyType(closure.sources.copy()),
                               MappingProxyType({module: output.source_sha256 for module, output in outputs.items()}),
                               MappingProxyType(nav.declarations.copy()), frozenset(nav.references), complete)


class _WorkspaceSession:
    """One sequential worker rechecks package inputs before sharing navigation facts."""

    def __init__(self, workspace: Path, lock: Path) -> None:
        self.workspace = workspace
        self.lock = lock
        self._snapshot: _NavigationSnapshot | None = None

    def lookup(self, request: dict[str, object]) -> Result:
        from toolchain import packages

        root = Path(__file__).resolve().parents[2]
        snapshot = self._snapshot
        if snapshot is None or packages._read(self.lock, packages.MAX_INPUT_BYTES) != snapshot.lock_bytes:
            snapshot = _build_snapshot(root, self.workspace, self.lock)
            self._snapshot = snapshot
        else:
            packages.recheck_locked_inputs(root, self.workspace, self.lock, snapshot.lock_bytes)
        return _lookup(snapshot, request)


def _locations(snapshot: _NavigationSnapshot, sites: Sequence[tuple[Site, str]]) -> list[dict[str, object]]:
    documents: dict[str, SourceSnapshot] = {}
    locations: list[dict[str, object]] = []
    for site, name in sites:
        source = snapshot.sources[site.module]
        if source[site.start:site.end] != name.encode("utf-8"):
            raise InspectionError("Package navigation differs from its authored source")
        if site.module not in documents:
            documents[site.module] = SourceSnapshot(snapshot.paths[site.module].as_uri(), 0, source.decode("utf-8"), 1)
        document = documents[site.module]
        locations.append({"uri": document.uri, "range": {"start": document.byte_position(site.start),
                                                         "end": document.byte_position(site.end)}})
    return locations


def _symbols(snapshot: _NavigationSnapshot, query: str) -> list[dict[str, object]]:
    folded = query.casefold()
    matches = [(site, declaration) for site, declaration in sorted(snapshot.declarations.items())
               if declaration.emitted is not None and declaration.kind in _SYMBOL_KINDS
               and folded in declaration.name.casefold()]
    if len(matches) > _MAX_SYMBOL_LOCATIONS:
        raise InspectionError("Package symbol result exceeds its location budget")
    locations = _locations(snapshot, [(site, declaration.name) for site, declaration in matches])
    return [{"name": declaration.name, "kind": _SYMBOL_KINDS[declaration.kind],
             "containerName": site.module, "location": location}
            for (site, declaration), location in zip(matches, locations, strict=True)]


def _lookup(snapshot: _NavigationSnapshot, request: dict[str, object]) -> Result:
    from toolchain import packages

    modules = {path: module for module, path in snapshot.paths.items()}
    query = cast("str | None", request.get("query"))
    primary = modules.get(_local_path(cast("str", request["uri"]))) if query is None else None
    if query is None and primary is None:
        return None

    for uri, digest in packages._object(request["overlays"], "open overlays").items():
        module = modules.get(_local_path(uri))
        if module is not None and digest != snapshot.source_sha256[module]:
            raise InspectionError("Open module differs from the locked package source")

    if query is not None:
        return _symbols(snapshot, query)

    include_declaration = request["include_declaration"]
    if include_declaration is not None and not snapshot.complete_references:
        raise InspectionError("Incomplete package value-reference coverage")

    offset = cast("int", request["offset"])
    targets = {target for use, target in snapshot.references if use.module == primary and use.start <= offset < use.end}
    targets.update(site for site in snapshot.declarations if site.module == primary and site.start <= offset < site.end)
    if not targets:
        return None if include_declaration is None else []
    if len(targets) != 1:
        raise InspectionError("Ambiguous package navigation")
    target, = targets
    name = snapshot.declarations[target].name
    if include_declaration is None:
        return _locations(snapshot, [(target, name)])[0]
    sites = {use for use, destination in snapshot.references if destination == target}
    if include_declaration:
        sites.add(target)
    if len(sites) > _MAX_REFERENCE_LOCATIONS:
        raise InspectionError("Package reference result exceeds its location budget")
    return _locations(snapshot, [(site, name) for site in sorted(sites)])


def serve_batch() -> None:
    workspace, lock = map(Path, sys.argv[1:])
    session = _WorkspaceSession(workspace, lock)
    while (body := sys.stdin.buffer.readline(MAX_BODY_BYTES + 2)).endswith(b"\n"):
        try:
            result = session.lookup(decode_message(body[:-1]))
            payload = encode_body({"result": result})
        except (HoldFastError, OSError, RuntimeError, TypeError, ValueError):
            write_batch_reply(sys.stdout.buffer, 1, b"")
        else:
            write_batch_reply(sys.stdout.buffer, 0, payload)
